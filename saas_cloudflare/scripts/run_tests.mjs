import { build } from "esbuild";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";

const rootDir = path.resolve(import.meta.dirname, "..");
const coreLeanPath = path.resolve(rootDir, "../lean/ProofCICore.lean");
const tmpOut = path.join(os.tmpdir(), `proofci_verify_math_${Date.now()}.mjs`);
try {
  await build({
    entryPoints: [path.join(rootDir, "tests/verify_math.ts")],
    bundle: true,
    format: "esm",
    platform: "node",
    outfile: tmpOut,
  });
  const coreSrc = fs.readFileSync(coreLeanPath, "utf8");
  const pyHash = execFileSync(
    "python3",
    [
      "-c",
      `from pathlib import Path; from proofci.lean_auditor import compute_spec_anchor_hash; print(compute_spec_anchor_hash(Path(${JSON.stringify(coreLeanPath)}).read_text(encoding='utf-8')))`,
    ],
    { encoding: "utf8" }
  ).trim();
  const mod = await import(pathToFileURL(tmpOut).href);
  await mod.runAllParityTests(coreSrc, pyHash);
} finally {
  if (fs.existsSync(tmpOut)) fs.unlinkSync(tmpOut);
}
