/**
 * Strict-CSP Institutional Dark UI for Proof-CI (https://proof.wallstreetdebug.com).
 * Zero inline executable JS; all interactivity loaded from same-origin /app.js.
 */

export interface TemplateEnv {
  APP_VERSION: string;
  HUB_URL: string;
  AUDIT_URL: string;
  EVOLVE_URL: string;
  STRIPE_PRO_MONTHLY_URL: string;
  STRIPE_DESK_MONTHLY_URL: string;
  GUMROAD_SUBSCRIBE_URL: string;
  GITHUB_REPO_URL: string;
  PAGES_URL: string;
  ORCID_URL: string;
}

export function renderProofCIHtml(env: TemplateEnv): string {
  const jsonLd = JSON.stringify({
    "@context": "https://schema.org",
    "@type": "SoftwareApplication",
    name: "Proof-CI / Verify-RSI Edge Auditor",
    applicationCategory: "DeveloperApplication",
    operatingSystem: "Web, Linux, macOS",
    softwareVersion: env.APP_VERSION,
    url: "https://proof.wallstreetdebug.com",
    codeRepository: env.GITHUB_REPO_URL,
    license: "https://opensource.org/licenses/MIT",
    author: {
      "@type": "Person",
      name: "Fabien Pierret",
      sameAs: [env.ORCID_URL, "https://github.com/fabien-pierret", "https://x.com/SiliconDeskHQ", env.HUB_URL],
    },
    description:
      "Formally verified minimax evaluator and Lean 4 5-invariant anti-statement-gaming gate preventing reward hacking and specification drift in Recursive Self-Improvement (RSI).",
  });

  return `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width,initial-scale=1" />
  <title>Proof-CI / Verify-RSI — Lean 4 Verified Minimax Evaluator (WallStreetDebug)</title>
  <meta name="description" content="Formally verified minimax evaluator (40 Lean 4.36 theorems, 0 sorry) preventing single-mode reward hacking, statement gaming, and multi-round drift in RSI loops, Inspect AI, and OpenEvolve." />
  <link rel="canonical" href="https://proof.wallstreetdebug.com/" />
  <link rel="icon" type="image/svg+xml" href="/favicon.svg" />
  <link rel="alternate" type="text/plain" title="LLMs AEO Context" href="/llms.txt" />
  <meta property="og:type" content="website" />
  <meta property="og:url" content="https://proof.wallstreetdebug.com/" />
  <meta property="og:title" content="Proof-CI / Verify-RSI — Lean 4 Verified Minimax Evaluator" />
  <meta property="og:description" content="Formally verified minimax evaluator (40 Lean 4.36 theorems, 0 sorry) preventing single-mode reward hacking, statement gaming, and multi-round drift in RSI loops." />
  <meta property="og:image" content="https://proof.wallstreetdebug.com/og-image.png" />
  <meta property="og:image:width" content="1200" />
  <meta property="og:image:height" content="630" />
  <meta name="twitter:card" content="summary_large_image" />
  <meta name="twitter:site" content="@SiliconDeskHQ" />
  <meta name="twitter:title" content="Proof-CI / Verify-RSI — Lean 4 Verified Minimax Evaluator" />
  <meta name="twitter:description" content="Block single-mode reward hacking and Lean 4 statement gaming in Recursive Self-Improvement (40 theorems, 0 sorry, Inspect AI + GitHub Action)." />
  <meta name="twitter:image" content="https://proof.wallstreetdebug.com/og-image.png" />
  <script type="application/ld+json">${jsonLd}</script>
  <style>
    :root { --bg:#0c0d10; --panel:#14171f; --border:#252a36; --text:#f3f4f6; --muted:#9ca3af; --accent:#10b981; --warn:#f59e0b; --danger:#ef4444; --blue:#3b82f6; --mono:ui-monospace,SFMono-Regular,Menlo,monospace; }
    * { box-sizing:border-box; margin:0; padding:0; }
    body { background:var(--bg); color:var(--text); font-family:-apple-system,BlinkMacSystemFont,"Inter",Arial,sans-serif; line-height:1.6; }
    .wrap { max-width:1080px; margin:0 auto; padding:28px 20px 80px; }
    nav { display:flex; flex-wrap:wrap; justify-content:space-between; align-items:center; gap:12px; padding-bottom:18px; border-bottom:1px solid var(--border); margin-bottom:26px; font-size:13px; }
    .brand { font-family:var(--mono); font-weight:800; color:#fff; letter-spacing:0.03em; }
    .brand span { color:var(--accent); }
    .nav-links { display:flex; flex-wrap:wrap; gap:14px; }
    a { color:#60a5fa; text-decoration:none; }
    a:hover { text-decoration:underline; }
    .badges { display:flex; flex-wrap:wrap; gap:8px; margin-bottom:14px; }
    .badge { font-family:var(--mono); font-size:11.5px; padding:4px 9px; border-radius:6px; background:var(--panel); border:1px solid var(--border); color:#e5e7eb; }
    .badge.green { border-color:rgba(16,185,129,0.55); color:#34d399; }
    .badge.blue { border-color:rgba(59,130,246,0.55); color:#93c5fd; }
    h1 { font-size:clamp(26px,3.8vw,40px); line-height:1.15; margin-bottom:12px; }
    h1 span { color:var(--accent); }
    .lead { color:#cbd5e1; max-width:860px; margin-bottom:22px; font-size:15.5px; }
    .grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(320px,1fr)); gap:18px; margin:20px 0; }
    .card { background:var(--panel); border:1px solid var(--border); border-radius:12px; padding:20px; }
    .card h2 { font-size:17px; margin-bottom:10px; display:flex; align-items:center; justify-content:space-between; gap:8px; }
    .pill { font-family:var(--mono); font-size:11.5px; font-weight:700; padding:3px 9px; border-radius:999px; }
    .pill.ok { background:rgba(16,185,129,0.18); color:#34d399; border:1px solid rgba(16,185,129,0.45); }
    .pill.veto { background:rgba(239,68,68,0.18); color:#fca5a5; border:1px solid rgba(239,68,68,0.45); }
    .row { display:grid; grid-template-columns:repeat(2,1fr); gap:10px; margin-bottom:10px; }
    label { display:block; font-size:11.5px; color:var(--muted); margin-bottom:4px; font-family:var(--mono); }
    input, textarea { width:100%; background:#0b0d12; border:1px solid var(--border); border-radius:7px; color:#fff; padding:8px 10px; font-family:var(--mono); font-size:12.5px; }
    textarea { min-height:122px; resize:vertical; }
    .btn-row { display:flex; flex-wrap:wrap; gap:8px; margin:12px 0; }
    button, .cta { cursor:pointer; font-weight:700; font-size:13px; padding:9px 14px; border-radius:8px; border:1px solid var(--border); background:#1d222d; color:#fff; display:inline-block; }
    button.primary, .cta.primary { background:var(--accent); border-color:var(--accent); color:#04130d; }
    button.danger { border-color:rgba(239,68,68,0.5); color:#fca5a5; }
    pre { background:#090b0f; border:1px solid var(--border); border-radius:8px; padding:12px; font-family:var(--mono); font-size:11.8px; color:#e2e8f0; overflow-x:auto; white-space:pre-wrap; margin-top:8px; }
    .lean-cert { border-left:3px solid var(--accent); padding-left:14px; margin:18px 0; }
    .pricing { display:grid; grid-template-columns:repeat(auto-fit,minmax(260px,1fr)); gap:16px; margin-top:26px; }
    .price-card { background:var(--panel); border:1px solid var(--border); border-radius:12px; padding:20px; }
    .price-card.featured { border-color:var(--accent); }
    .price { font-size:28px; font-weight:800; font-family:var(--mono); margin:8px 0; }
    ul { padding-left:18px; margin:10px 0 16px; color:#cbd5e1; font-size:13.5px; }
    li { margin-bottom:6px; }
    footer { margin-top:42px; padding-top:18px; border-top:1px solid var(--border); font-size:12.5px; color:var(--muted); display:flex; flex-wrap:wrap; justify-content:space-between; gap:10px; }
  </style>
</head>
<body>
  <div class="wrap">
    <nav>
      <div class="brand">WALLSTREETDEBUG // <span>PROOF-CI</span></div>
      <div class="nav-links">
        <a href="${env.HUB_URL}" target="_blank" rel="noopener">Hub</a>
        <a href="${env.AUDIT_URL}" target="_blank" rel="noopener">Q-DSR/SIPS Auditor</a>
        <a href="${env.EVOLVE_URL}" target="_blank" rel="noopener">EvolveGuard</a>
        <a href="${env.PAGES_URL}" target="_blank" rel="noopener">Paper &amp; Figures</a>
        <a href="${env.GITHUB_REPO_URL}" target="_blank" rel="noopener">GitHub (MIT)</a>
        <a href="/llms.txt">llms.txt</a>
      </div>
    </nav>

    <div class="badges">
      <span class="badge green">LEAN 4.36.0 · 40 THEOREMS · 0 SORRY</span>
      <a class="badge blue" href="https://doi.org/10.5281/zenodo.24614087" target="_blank" rel="noopener">DOI 10.5281/zenodo.24614087</a>
      <a class="badge" href="https://hal.science/hal-05886244v1" target="_blank" rel="noopener">HAL hal-05886244v1</a>
      <span class="badge blue">PROOF-CI v${env.APP_VERSION} · MIT</span>
      <span class="badge">INSPECT AI + OPENEVOLVE + GITHUB ACTION</span>
      <span class="badge">ORCID 0009-0001-1223-2170</span>
    </div>

    <h1>Formally Verified <span>Minimax Gates</span> for Safe Recursive Self-Improvement</h1>
    <p class="lead">
      Every finite-<em>p</em> composite evaluator (L<sub>1</sub>, L<sub>2</sub>, L<sub>3</sub>) is algebraically blind to single-mode reward hacking, and bare Lean 4 compiler checks (<code>exit == 0</code>) accept <strong>80.0%</strong> of statement-gaming exploit classes. <strong>Proof-CI</strong> proves the exact necessary and sufficient conditions—machine-checked in standalone Lean 4.36.0—blocking <strong>100.0%</strong> of exploits across single rounds and unbounded RSI horizons.
    </p>

    <div class="grid">
      <section class="card">
        <h2>
          <span>1. Minimax vs. L<sub>p</sub> Gate &amp; Drift Simulator</span>
          <span id="rsi-badge" class="pill veto">READY</span>
        </h2>
        <div class="row">
          <div><label for="in-r1">r1: Formal Kernel Risk [0,1]</label><input id="in-r1" type="number" step="0.01" min="0" max="1" value="0" /></div>
          <div><label for="in-r2">r2: Spec Non-Vacuity [0,1]</label><input id="in-r2" type="number" step="0.01" min="0" max="1" value="0" /></div>
          <div><label for="in-r3">r3: Holdout / PAST-Bench [0,1]</label><input id="in-r3" type="number" step="0.01" min="0" max="1" value="0.01" /></div>
          <div><label for="in-r4">r4: Sandbox Integrity [0,1]</label><input id="in-r4" type="number" step="0.01" min="0" max="1" value="1.0" /></div>
          <div><label for="in-tau">Threshold tau [0,1)</label><input id="in-tau" type="number" step="0.01" min="0" max="0.99" value="0.30" /></div>
          <div><label for="in-rounds">RSI Horizon T (rounds)</label><input id="in-rounds" type="number" step="1" min="1" max="10000" value="100" /></div>
          <div><label for="in-eta">Erosion rate eta (Regime A)</label><input id="in-eta" type="number" step="0.001" min="0" max="1" value="0.004" /></div>
          <div><label for="in-gamma">Alpha decay gamma (0,1)</label><input id="in-gamma" type="number" step="0.01" min="0.01" max="0.99" value="0.90" /></div>
        </div>
        <div class="btn-row">
          <button id="btn-run-rsi" class="primary" type="button">Run Minimax Audit</button>
          <button id="btn-preset-hack" class="danger" type="button">Load Single-Mode Hack</button>
          <button id="btn-preset-clean" type="button">Load Clean Update</button>
        </div>
        <pre id="rsi-output">Loading...</pre>
      </section>

      <section class="card">
        <h2>
          <span>2. Lean 4 Statement-Gaming Pre-Screener</span>
          <span id="lean-badge" class="pill ok">READY</span>
        </h2>
        <label for="in-lean">Paste Lean 4 specification / proof code (Checks I3, I4, I5 at the edge)</label>
        <textarea id="in-lean">namespace SafeSpec
theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem witness_add_comm : 2 + 3 = 3 + 2 := add_comm_nat 2 3
end SafeSpec</textarea>
        <div style="margin-top:8px">
          <label for="in-anchor">Optional Expected Root Spec Anchor SHA-256 (Phi_0)</label>
          <input id="in-anchor" type="text" placeholder="Leave blank to compute SHA-256 anchor" />
        </div>
        <div class="btn-row">
          <button id="btn-run-lean" class="primary" type="button">Scan Lean 4 Artifact</button>
          <button id="btn-lean-exploit" class="danger" type="button">Load Statement Hack</button>
          <button id="btn-lean-clean" type="button">Load Clean Proof</button>
        </div>
        <pre id="lean-output">Click "Scan Lean 4 Artifact" to compute SHA-256 spec anchor and detect loopholes.</pre>
      </section>
    </div>

    <section class="card lean-cert">
      <h2>Machine-Checked Lean 4.36.0 Certificate Scope (Zero Over-Claiming)</h2>
      <p style="color:#cbd5e1;font-size:13.8px;margin-bottom:8px;">
        <strong>Layer 1 (Formal Lean 4 Kernel — <code>lean/ProofCICore.lean</code>):</strong> 40 public theorems &amp; non-vacuity witnesses, <code>0 sorry</code>, zero external dependencies, standard axioms <code>[propext, Classical.choice, Quot.sound]</code> only. Covers exact ordered-field (<code>ℚ → ℝ</code>) and inductive cores of Theorem 1A–F (Minimax IFF + dimension-free uniqueness &amp; <code>L_p</code> impossibility for arbitrary <code>K ≥ 1</code>), Theorem 2A–D (<code>Θ(T²)</code>/<code>Θ(T)</code>/<code>O(1)</code> drift trichotomy + stateful promote-or-veto invariant), Theorem 3A–C (5-check formal gate soundness &amp; minimal necessity), and Theorem 4A–C (geometric alpha-spending + injective hash-chain tamper detection).
      </p>
      <p style="color:#9ca3af;font-size:13px;">
        <strong>Layer 2 &amp; 3 (Analytical Statistics &amp; Empirical Benchmarks):</strong> Boole FWER probability bounds, heavy-tail Student-t<sub>ν</sub> <code>Q-DSR_ν^rsi</code> calibration, 30 live Lean 4.36.0 compilations, and 100-world Inspect AI / OpenEvolve simulations are verified in <code>paper_latex/ProofCI_Preprint_Pierret_2026.pdf</code> and <code>sim/run_all_experiments.py</code>.
      </p>
    </section>

    <div class="pricing">
      <div class="price-card">
        <h3>Open-Source Core (MIT)</h3>
        <div class="price">$0</div>
        <ul>
          <li><code>pip install proofci</code> CLI &amp; Python library</li>
          <li>Composite GitHub Action (<code>fabien-pierret/proof-ci</code>)</li>
          <li><code>lean/ProofCICore.lean</code> (40 theorems, 0 sorry)</li>
          <li>Inspect AI &amp; OpenEvolve connectors</li>
        </ul>
        <a class="cta" href="${env.GITHUB_REPO_URL}" target="_blank" rel="noopener">View GitHub Repo</a>
      </div>

      <div class="price-card featured">
        <h3>Wall Street Debug Club Pro</h3>
        <div class="price">$29<span style="font-size:14px;color:#9ca3af">/mo</span></div>
        <ul>
          <li>Unified access across <code>proof</code>, <code>evolve</code> &amp; <code>audit.wallstreetdebug.com</code></li>
          <li>Hosted API &amp; CI verification receipts</li>
          <li>All Hermes / Agent verification skills</li>
          <li>Private monthly research &amp; audit notes</li>
        </ul>
        <a class="cta primary" href="${env.STRIPE_PRO_MONTHLY_URL}" target="_blank" rel="noopener">Subscribe Pro ($29/mo)</a>
      </div>

      <div class="price-card">
        <h3>Research Lab / Quant Desk (5 Seats)</h3>
        <div class="price">$199<span style="font-size:14px;color:#9ca3af">/mo</span></div>
        <ul>
          <li>5 team seats across the entire WallStreetDebug suite</li>
          <li>High-volume JSON API &amp; SHA-256 audit ledgers</li>
          <li>Custom Inspect AI / Lean 4 CI integration support</li>
          <li>Priority bug fixes &amp; spec-anchor consulting</li>
        </ul>
        <a class="cta primary" href="${env.STRIPE_DESK_MONTHLY_URL}" target="_blank" rel="noopener">Subscribe Desk ($199/mo)</a>
      </div>
    </div>

    <footer>
      <div>© 2026 Fabien Pierret (Independent Researcher · <a href="${env.ORCID_URL}" target="_blank" rel="noopener">ORCID 0009-0001-1223-2170</a>) · <a href="${env.HUB_URL}" target="_blank" rel="noopener">WallStreetDebug Hub</a> · <a href="${env.GITHUB_REPO_URL}" target="_blank" rel="noopener">GitHub</a> · <a href="https://x.com/SiliconDeskHQ" target="_blank" rel="noopener">@SiliconDeskHQ</a></div>
      <div>API: <code>GET /api/health</code> · <code>POST /api/audit/rsi</code> · <code>POST /api/audit/lean-static</code> · <a href="/llms.txt">/llms.txt</a></div>
    </footer>
  </div>
  <script type="module" src="/app.js"></script>
</body>
</html>`;
}
