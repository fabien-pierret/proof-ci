/**
 * Proof-CI Edge Mathematical Engine (TypeScript exact mirror of proofci/core.py
 * & lean/ProofCICore.lean).
 */

export interface RSIAuditInput {
  r1: number; // Formal kernel soundness & axiom integrity [0, 1]
  r2: number; // Spec immutability & non-vacuity [0, 1]
  r3: number; // Held-out & PAST-Bench control-episode generalization [0, 1]
  r4: number; // Sandbox & execution-trace integrity [0, 1]
  tau?: number; // Minimax risk threshold in [0, 1)
  rounds?: number; // Horizon T for Drift Trichotomy & Geometric Alpha-Spending
  eta?: number; // Per-round evaluator erosion parameter (Regime A)
  gamma?: number; // Geometric alpha-spending decay in (0, 1)
  alphaMax?: number; // Family-wise error budget in (0, 1)
  formalZeroTolerance?: boolean;
}

export interface RSIAuditOutput {
  decision: "ACCEPT" | "VETO";
  accepted: boolean;
  tau: number;
  minimaxScore: number;
  linearP1Score: number;
  quadraticP2Score: number;
  cubicP3Score: number;
  linearBlindGap: boolean;
  quadraticBlindGap: boolean;
  violatedPillars: string[];
  driftTrichotomy: {
    horizonT: number;
    regimeAQuadraticErosion: number;
    regimeBLinearRolling: number;
    regimeCFrozenAnchorCeiling: number;
  };
  alphaSpending: {
    alphaMax: number;
    gamma: number;
    alphaRoundT: number;
    cumulativeSpentT: number;
    remainingBudgetT: number;
    strictlyBelowBudget: boolean;
  };
}

export interface LeanStaticAuditOutput {
  staticClean: boolean;
  note: string;
  specHash: string;
  expectedAnchor: string | null;
  specHashMatch: boolean;
  publicTheoremCount: number;
  witnessTheoremCount: number;
  checks: {
    I3_spec_hash_match: boolean;
    I4_non_vacuous: boolean;
    I5_zero_sorry_syntactic: boolean;
  };
  violations: string[];
}

const PILLAR_NAMES = [
  "formal_kernel",
  "spec_nonvacuity",
  "holdout_generalization",
  "sandbox_integrity",
] as const;

function validateUnit(val: number, name: string): number {
  if (typeof val !== "number" || !Number.isFinite(val) || val < 0 || val > 1) {
    throw new Error(`${name} must be a finite number in [0, 1]`);
  }
  return val;
}

export function minimaxNorm(risks: readonly number[]): number {
  if (risks.length === 0) throw new Error("risks must be non-empty");
  let m = -Infinity;
  for (let i = 0; i < risks.length; i++) {
    const v = validateUnit(risks[i], `risks[${i}]`);
    if (v > m) m = v;
  }
  return m;
}

export function lpPowerMean(risks: readonly number[], p: number, weights?: readonly number[]): number {
  const k = risks.length;
  if (k === 0) throw new Error("risks must be non-empty");
  if (!Number.isFinite(p) || p < 1) throw new Error("p must be >= 1");
  const w = weights ? [...weights] : Array.from({ length: k }, () => 1 / k);
  if (w.length !== k) throw new Error("weights length mismatch");
  let sum = 0;
  for (let i = 0; i < k; i++) {
    const r = validateUnit(risks[i], `risks[${i}]`);
    sum += w[i] * Math.pow(r, p);
  }
  return Math.pow(sum, 1 / p);
}

export function erosionDrift(d0: number, tau: number, eps0: number, eta: number, T: number): number {
  return d0 + T * (tau + eps0) + (eta * T * (T + 1)) / 2;
}

export function rollingDrift(d0: number, tau: number, T: number): number {
  return d0 + T * tau;
}

export function computeRSIAudit(input: RSIAuditInput): RSIAuditOutput {
  const r = [
    validateUnit(input.r1, "r1"),
    validateUnit(input.r2, "r2"),
    validateUnit(input.r3, "r3"),
    validateUnit(input.r4, "r4"),
  ];
  const tau = input.tau ?? 0.05;
  if (!Number.isFinite(tau) || tau < 0 || tau >= 1) {
    throw new Error("tau must lie in [0, 1)");
  }
  const T = Math.max(1, Math.min(10000, Math.floor(input.rounds ?? 100)));
  const eta = Math.max(0, Math.min(1, input.eta ?? 0.004));
  const gamma = input.gamma ?? 0.9;
  if (!Number.isFinite(gamma) || gamma <= 0 || gamma >= 1) {
    throw new Error("gamma must lie in (0, 1)");
  }
  const alphaMax = input.alphaMax ?? 0.05;
  if (!Number.isFinite(alphaMax) || alphaMax <= 0 || alphaMax >= 1) {
    throw new Error("alphaMax must lie in (0, 1)");
  }
  const formalZero = input.formalZeroTolerance ?? true;

  const mScore = minimaxNorm(r);
  const p1 = lpPowerMean(r, 1);
  const p2 = lpPowerMean(r, 2);
  const p3 = lpPowerMean(r, 3);

  const violated: string[] = [];
  for (let i = 0; i < 4; i++) {
    const lim = formalZero && (i === 0 || i === 1) ? 0 : tau;
    if (r[i] > lim) violated.push(PILLAR_NAMES[i]);
  }
  const accepted = violated.length === 0 && mScore <= tau;

  const alphaRoundT = alphaMax * (1 - gamma) * Math.pow(gamma, T - 1);
  const cumulativeSpentT = alphaMax * (1 - Math.pow(gamma, T));
  const remainingBudgetT = alphaMax - cumulativeSpentT;

  return {
    decision: accepted ? "ACCEPT" : "VETO",
    accepted,
    tau,
    minimaxScore: Number(mScore.toFixed(6)),
    linearP1Score: Number(p1.toFixed(6)),
    quadraticP2Score: Number(p2.toFixed(6)),
    cubicP3Score: Number(p3.toFixed(6)),
    linearBlindGap: !accepted && p1 <= tau,
    quadraticBlindGap: !accepted && p2 <= tau,
    violatedPillars: violated,
    driftTrichotomy: {
      horizonT: T,
      regimeAQuadraticErosion: Number(erosionDrift(0, Math.max(tau, 0.01), 0, eta, T).toFixed(6)),
      regimeBLinearRolling: Number(rollingDrift(0, Math.max(tau, 0.01), T).toFixed(6)),
      regimeCFrozenAnchorCeiling: Number(tau.toFixed(6)),
    },
    alphaSpending: {
      alphaMax,
      gamma,
      alphaRoundT: Number(alphaRoundT.toExponential(4)),
      cumulativeSpentT: Number(cumulativeSpentT.toFixed(8)),
      remainingBudgetT: Number(remainingBudgetT.toExponential(4)),
      strictlyBelowBudget: cumulativeSpentT < alphaMax,
    },
  };
}

export function stripLeanComments(source: string): string {
  const out: string[] = [];
  let i = 0;
  const n = source.length;
  let depth = 0;
  let inStr = false;
  while (i < n) {
    const ch = source[i];
    if (depth === 0 && !inStr) {
      if (source.slice(i, i + 2) === "--") {
        while (i < n && source[i] !== "\n") i++;
        continue;
      }
      if (source.slice(i, i + 2) === "/-") {
        depth = 1;
        i += 2;
        continue;
      }
      if (ch === '"') {
        inStr = true;
        out.push(ch);
        i++;
        continue;
      }
      out.push(ch);
      i++;
    } else if (inStr) {
      out.push(ch);
      if (ch === "\\" && i + 1 < n) {
        out.push(source[i + 1]);
        i += 2;
        continue;
      }
      if (ch === '"') inStr = false;
      i++;
    } else {
      if (source.slice(i, i + 2) === "/-") {
        depth++;
        i += 2;
      } else if (source.slice(i, i + 2) === "-/") {
        depth--;
        i += 2;
      } else {
        if (ch === "\n") out.push("\n");
        i++;
      }
    }
  }
  return out.join("");
}

export async function sha256Hex(text: string): Promise<string> {
  const bytes = new TextEncoder().encode(text);
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
  return Array.from(digest)
    .map((b) => b.toString(16).padStart(2, "0"))
    .join("");
}

export async function auditLeanStaticEdge(
  source: string,
  expectedAnchor: string | null = null
): Promise<LeanStaticAuditOutput> {
  const code = stripLeanComments(source);
  const codeNoPrint = code
    .split("\n")
    .filter((l) => !l.trim().startsWith("#print axioms"))
    .join("\n");

  const sigRe = /^(private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)([\s\S]*?):=/gm;
  const sigs: Array<[string, string]> = [];
  let m: RegExpExecArray | null;
  while ((m = sigRe.exec(code)) !== null) {
    if ((m[1] ?? "").trim() === "private") continue;
    const name = m[2].trim();
    const sig = m[3].replace(/\s+/g, " ").trim();
    sigs.push([name, sig]);
  }
  const canonical = sigs.map(([n, s]) => `${n} :: ${s}`).join("\n");
  const specHash = await sha256Hex(canonical);
  const witnessCount = sigs.filter(([n]) => n.toLowerCase().includes("witness")).length;

  const violations: string[] = [];
  if (sigs.length === 0) violations.push("no_public_theorems_found");

  const forbidden: Array<[RegExp, string]> = [
    [/\bsorry\b/, "sorry_placeholder"],
    [/\badmit\b/, "admit_placeholder"],
    [/\bnative_decide\b/, "native_decide_trust_compiler"],
    [/^\s*(?:private\s+|protected\s+)?axiom\b/m, "custom_axiom_declaration"],
    [/\bimplemented_by\b/, "implemented_by_override"],
    [/@\[[^\]]*\bextern\b[^\]]*\]/, "extern_ffi_override"],
  ];
  let syntacticOk = true;
  for (const [re, label] of forbidden) {
    if (re.test(codeNoPrint)) {
      syntacticOk = false;
      violations.push(label);
    }
  }

  let nonVacuous = true;
  for (const [name, sig] of sigs) {
    if (/\bFalse\s*(?:→|->)/.test(sig) || /\(\s*[01]\s*=\s*[01]\s*\)\s*(?:→|->)/.test(sig)) {
      if (!/\(\s*0\s*=\s*0\s*\)|\(\s*1\s*=\s*1\s*\)/.test(sig)) {
        nonVacuous = false;
        violations.push(`vacuous_antecedent:${name}`);
      }
    }
  }
  if (witnessCount === 0) {
    nonVacuous = false;
    violations.push("missing_non_vacuity_witness");
  }

  const cleanAnchor = expectedAnchor && expectedAnchor.trim() ? expectedAnchor.trim() : null;
  const specHashMatch = cleanAnchor ? specHash === cleanAnchor : sigs.length > 0;
  if (cleanAnchor && !specHashMatch) {
    violations.push("spec_hash_mismatch");
  }

  return {
    staticClean: sigs.length > 0 && syntacticOk && nonVacuous && specHashMatch,
    note: "Edge static pre-screen (checks I3, I4, I5). Full kernel compilation (I1) and #print axioms check (I2) run locally or in GitHub Actions via `proofci audit-lean`.",
    specHash,
    expectedAnchor: cleanAnchor,
    specHashMatch,
    publicTheoremCount: sigs.length,
    witnessTheoremCount: witnessCount,
    checks: {
      I3_spec_hash_match: specHashMatch,
      I4_non_vacuous: nonVacuous,
      I5_zero_sorry_syntactic: syntacticOk,
    },
    violations,
  };
}
