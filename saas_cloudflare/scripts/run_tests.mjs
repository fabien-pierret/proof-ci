import { build } from "esbuild";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const rootDir = path.resolve(import.meta.dirname, "..");
const tmpOut = path.join(os.tmpdir(), `proofci_verify_math_${Date.now()}.mjs`);
try {
  await build({
    entryPoints: [path.join(rootDir, "tests/verify_math.ts")],
    bundle: true,
    format: "esm",
    platform: "node",
    outfile: tmpOut,
  });
  const out = execFileSync(process.execPath, [tmpOut], { encoding: "utf8" });
  process.stdout.write(out);
} finally {
  if (fs.existsSync(tmpOut)) fs.unlinkSync(tmpOut);
}
