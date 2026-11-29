/**
 * Cloudflare Worker Entrypoint — Proof-CI / Verify-RSI Edge Auditor
 * Custom Domain: https://proof.wallstreetdebug.com
 */

import { CLIENT_BUNDLE_JS, LLMS_TXT, OG_IMAGE_B64 } from "./generated/assets.ts";
import { auditLeanStaticEdge, computeRSIAudit, sha256Hex } from "./math/proofci.ts";
import type { RSIAuditInput } from "./math/proofci.ts";
import { renderProofCIHtml } from "./ui/template.ts";

export interface WorkerEnv {
  APP_VERSION?: string;
  HUB_URL?: string;
  AUDIT_URL?: string;
  EVOLVE_URL?: string;
  STRIPE_PRO_MONTHLY_URL?: string;
  STRIPE_DESK_MONTHLY_URL?: string;
  GUMROAD_SUBSCRIBE_URL?: string;
  GITHUB_REPO_URL?: string;
  PAGES_URL?: string;
  ORCID_URL?: string;
}

const MAX_BODY_BYTES = 1024 * 1024; // 1 MB bounded payload

const OG_IMAGE_BYTES = Uint8Array.from(atob(OG_IMAGE_B64), (c) => c.charCodeAt(0));

const SITEMAP_XML = `<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
  <url>
    <loc>https://proof.wallstreetdebug.com/</loc>
    <lastmod>2026-11-29</lastmod>
    <changefreq>weekly</changefreq>
    <priority>1.0</priority>
  </url>
</urlset>
`;

const SECURITY_HEADERS: Record<string, string> = {
  "X-Content-Type-Options": "nosniff",
  "X-Frame-Options": "DENY",
  "Referrer-Policy": "strict-origin-when-cross-origin",
  "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
};

const STRICT_CSP =
  "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; connect-src 'self'; frame-ancestors 'none'; base-uri 'self'; form-action 'self'";

const FAVICON_SVG = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><rect width="64" height="64" rx="14" fill="#0c0d10"/><path d="M32 8L52 16v15c0 13-8.5 23-20 27C20.5 54 12 44 12 31V16L32 8z" fill="none" stroke="#10b981" stroke-width="4"/><path d="M23 32l6 6 13-13" fill="none" stroke="#10b981" stroke-width="4.5" stroke-linecap="round" stroke-linejoin="round"/></svg>`;

function finalizeResponse(request: Request, response: Response): Response {
  const url = new URL(request.url);
  const isWorkersDev = url.hostname.endsWith(".workers.dev");
  const isHead = request.method === "HEAD";
  if (!isWorkersDev && !isHead) return response;
  const headers = new Headers(response.headers);
  if (isWorkersDev) {
    headers.set("X-Robots-Tag", "noindex, nofollow");
  }
  return new Response(isHead ? null : response.body, {
    status: response.status,
    statusText: response.statusText,
    headers,
  });
}

function jsonResponse(body: unknown, status = 200): Response {
  return new Response(JSON.stringify(body), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Access-Control-Allow-Origin": "*",
      "Access-Control-Allow-Methods": "GET, HEAD, POST, OPTIONS",
      "Access-Control-Allow-Headers": "Content-Type",
      ...SECURITY_HEADERS,
    },
  });
}

async function readBoundedText(request: Request): Promise<string> {
  const len = request.headers.get("content-length");
  if (len && Number(len) > MAX_BODY_BYTES) throw new Error("PAYLOAD_TOO_LARGE");
  const text = await request.text();
  if (new TextEncoder().encode(text).byteLength > MAX_BODY_BYTES) {
    throw new Error("PAYLOAD_TOO_LARGE");
  }
  return text;
}

export default {
  async fetch(request: Request, env: WorkerEnv): Promise<Response> {
    const resp = await handleRequest(request, env);
    return finalizeResponse(request, resp);
  },
};

async function handleRequest(request: Request, env: WorkerEnv): Promise<Response> {
  const url = new URL(request.url);
  const path = url.pathname;

  if (request.method === "OPTIONS") {
    return new Response(null, {
      status: 204,
      headers: {
        "Access-Control-Allow-Origin": "*",
        "Access-Control-Allow-Methods": "GET, HEAD, POST, OPTIONS",
        "Access-Control-Allow-Headers": "Content-Type",
      },
    });
  }

  const isGetOrHead = request.method === "GET" || request.method === "HEAD";

  if (isGetOrHead && (path === "/" || path === "/index.html")) {
    const html = renderProofCIHtml({
      APP_VERSION: env.APP_VERSION ?? "0.1.0",
      HUB_URL: env.HUB_URL ?? "https://wallstreetdebug.com",
      AUDIT_URL: env.AUDIT_URL ?? "https://audit.wallstreetdebug.com",
      EVOLVE_URL: env.EVOLVE_URL ?? "https://evolve.wallstreetdebug.com",
      STRIPE_PRO_MONTHLY_URL: env.STRIPE_PRO_MONTHLY_URL ?? "https://buy.stripe.com/00w00j4Mu3hn2Gk5pk5c401",
      STRIPE_DESK_MONTHLY_URL: env.STRIPE_DESK_MONTHLY_URL ?? "https://buy.stripe.com/6oUbJ192K4lrft67xs5c402",
      GUMROAD_SUBSCRIBE_URL: env.GUMROAD_SUBSCRIBE_URL ?? "https://fabienpierret.gumroad.com/subscribe",
      GITHUB_REPO_URL: env.GITHUB_REPO_URL ?? "https://github.com/fabien-pierret/proof-ci",
      PAGES_URL: env.PAGES_URL ?? "https://fabien-pierret.github.io/proof-ci/",
      ORCID_URL: env.ORCID_URL ?? "https://orcid.org/0009-0001-1223-2170",
    });
    return new Response(html, {
      status: 200,
      headers: {
        "Content-Type": "text/html; charset=utf-8",
        "Content-Security-Policy": STRICT_CSP,
        ...SECURITY_HEADERS,
      },
    });
  }

  if (isGetOrHead && path === "/app.js") {
    return new Response(CLIENT_BUNDLE_JS, {
      status: 200,
      headers: {
        "Content-Type": "application/javascript; charset=utf-8",
        "Cache-Control": "public, max-age=300",
        ...SECURITY_HEADERS,
      },
    });
  }

  if (isGetOrHead && path === "/favicon.svg") {
    return new Response(FAVICON_SVG, {
      status: 200,
      headers: {
        "Content-Type": "image/svg+xml; charset=utf-8",
        "Cache-Control": "public, max-age=86400",
        ...SECURITY_HEADERS,
      },
    });
  }

  if (isGetOrHead && path === "/og-image.png") {
    return new Response(OG_IMAGE_BYTES, {
      status: 200,
      headers: {
        "Content-Type": "image/png",
        "Cache-Control": "public, max-age=86400",
        ...SECURITY_HEADERS,
      },
    });
  }

  if (isGetOrHead && path === "/sitemap.xml") {
    return new Response(SITEMAP_XML, {
      status: 200,
      headers: {
        "Content-Type": "application/xml; charset=utf-8",
        "Cache-Control": "public, max-age=3600",
        ...SECURITY_HEADERS,
      },
    });
  }

  if (isGetOrHead && path === "/llms.txt") {
    return new Response(LLMS_TXT, {
      status: 200,
      headers: {
        "Content-Type": "text/plain; charset=utf-8",
        ...SECURITY_HEADERS,
      },
    });
  }

  if (isGetOrHead && path === "/robots.txt") {
    return new Response(
      "User-agent: *\nAllow: /\n# AI context: https://proof.wallstreetdebug.com/llms.txt\nSitemap: https://proof.wallstreetdebug.com/sitemap.xml\n",
      {
        status: 200,
        headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "public, max-age=86400", ...SECURITY_HEADERS },
      }
    );
  }

  if (isGetOrHead && path === "/api/health") {
    return jsonResponse({
      service: "proofci-auditor",
      domain: "proof.wallstreetdebug.com",
      version: env.APP_VERSION ?? "0.1.0",
      status: "ok",
      author: "Fabien Pierret",
      orcid: "0009-0001-1223-2170",
      lean4_certificate: {
        toolchain: "leanprover/lean4:v4.36.0",
        public_theorems: 40,
        sorry_count: 0,
        axioms: ["propext", "Classical.choice", "Quot.sound"],
      },
      ecosystem_dois: {
        suite_v1: "10.5281/zenodo.24591062",
        paper1_qdsr: "10.5281/zenodo.24591340",
        paper2_llm_cbd: "10.5281/zenodo.24591378",
        paper3_sips_mia: "10.5281/zenodo.24591422",
        paper4_evolveguard: "10.5281/zenodo.24608677",
        paper5_proofci: "10.5281/zenodo.24614087",
        paper5_proofci_concept: "10.5281/zenodo.24614086",
        paper5_proofci_hal: "hal-05886244v1",
      },
    });
  }

  if (request.method === "POST" && path === "/api/audit/rsi") {
    try {
      const raw = await readBoundedText(request);
      const parsed = JSON.parse(raw) as RSIAuditInput;
      const result = computeRSIAudit(parsed);
      const receipt = await sha256Hex(JSON.stringify(result));
      return jsonResponse({ ...result, receipt_sha256: receipt });
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      return jsonResponse({ error: msg }, msg === "PAYLOAD_TOO_LARGE" ? 413 : 400);
    }
  }

  if (request.method === "POST" && path === "/api/audit/lean-static") {
    try {
      const raw = await readBoundedText(request);
      const parsed = JSON.parse(raw) as { source?: string; expectedAnchor?: string | null };
      if (typeof parsed.source !== "string" || !parsed.source.trim()) {
        return jsonResponse({ error: "source must be a non-empty Lean 4 string" }, 400);
      }
      const result = await auditLeanStaticEdge(parsed.source, parsed.expectedAnchor ?? null);
      const receipt = await sha256Hex(JSON.stringify(result));
      return jsonResponse({ ...result, receipt_sha256: receipt });
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      return jsonResponse({ error: msg }, msg === "PAYLOAD_TOO_LARGE" ? 413 : 400);
    }
  }

  return jsonResponse({ error: "Not found", path }, 404);
}
