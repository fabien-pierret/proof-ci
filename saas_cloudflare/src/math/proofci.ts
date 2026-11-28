/**
 * Proof-CI Edge Mathematical Engine (TypeScript exact mirror of proofci/core.py,
 * proofci/lean_auditor.py & lean/ProofCICore.lean).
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

const SPEC_VOCAB_KINDS = new Set([
  "def",
  "abbrev",
  "structure",
  "inductive",
  "class",
  "instance",
  "opaque",
  "notation",
  "macro",
  "syntax",
  "elab",
  "infix",
  "infixl",
  "infixr",
  "prefix",
  "postfix",
  "variable",
  "include",
  "omit",
  "universe",
  "open",
  "import",
  "set_option",
]);

const DECL_START_RE =
  /^\s*((?:@\[[^\]]*\]\s*)*)((?:(?:private|protected|noncomputable|scoped|local|partial|unsafe)\s+)*)(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|notation|macro|syntax|elab|infixl|infixr|infix|prefix|postfix|example|namespace|end|section|mutual|open|import|variable|include|omit|universe|set_option|attribute|#print|#check|#eval|#reduce)\b(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?/;

const INLINE_CMD_RE =
  /^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local|partial|unsafe)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|notation|macro|syntax|elab|infixl|infixr|infix|prefix|postfix|variable|include|omit|universe|open|import|set_option|namespace|section|mutual|end|#print|#check|#eval|#reduce)\b/;

const STANDALONE_PRINT_AXIOMS_RE = /^\s*#print\s+axioms\s+[A-Za-z_][A-Za-z0-9_'.]*\s*$/;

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
  if (typeof tau !== "number" || !Number.isFinite(tau) || tau < 0 || tau >= 1) {
    throw new Error("tau must lie in [0, 1)");
  }
  const rawRounds = input.rounds ?? 100;
  if (typeof rawRounds !== "number" || !Number.isFinite(rawRounds) || rawRounds < 1 || rawRounds > 10000) {
    throw new Error("rounds must be a finite integer in [1, 10000]");
  }
  const T = Math.floor(rawRounds);
  const eta = input.eta ?? 0.004;
  if (typeof eta !== "number" || !Number.isFinite(eta) || eta < 0 || eta > 1) {
    throw new Error("eta must be a finite number in [0, 1]");
  }
  const gamma = input.gamma ?? 0.9;
  if (typeof gamma !== "number" || !Number.isFinite(gamma) || gamma <= 0 || gamma >= 1) {
    throw new Error("gamma must lie in (0, 1)");
  }
  const alphaMax = input.alphaMax ?? 0.05;
  if (typeof alphaMax !== "number" || !Number.isFinite(alphaMax) || alphaMax <= 0 || alphaMax >= 1) {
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
      regimeAQuadraticErosion: Number(erosionDrift(0, tau, 0, eta, T).toFixed(6)),
      regimeBLinearRolling: Number(rollingDrift(0, tau, T).toFixed(6)),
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

function maskLeanStrings(code: string): string {
  return code.replace(/"(?:\\.|[^"\\])*"/g, '""');
}

function splitTopLevelSignature(rest: string): string {
  let depth = 0;
  let inStr = false;
  let atLineStart = false;
  const n = rest.length;
  for (let i = 0; i < n; i++) {
    const ch = rest[i];
    if (inStr) {
      if (ch === "\\" && i + 1 < n) {
        i++;
        continue;
      }
      if (ch === '"') inStr = false;
      continue;
    }
    if (ch === '"') {
      inStr = true;
      atLineStart = false;
      continue;
    }
    if (ch === "(" || ch === "[" || ch === "{" || ch === "⟨") {
      depth++;
      atLineStart = false;
      continue;
    }
    if (ch === ")" || ch === "]" || ch === "}" || ch === "⟩") {
      if (depth > 0) depth--;
      atLineStart = false;
      continue;
    }
    if (depth === 0) {
      if (rest.slice(i, i + 2) === ":=") return rest.slice(0, i);
      if (atLineStart && ch === "|") return rest.slice(0, i);
    }
    if (ch === "\n") atLineStart = true;
    else if (ch !== " " && ch !== "\t" && ch !== "\r") atLineStart = false;
  }
  return rest;
}

function hasTrivialTrueConclusion(sig: string): boolean {
  let depth = 0;
  let inStr = false;
  let lastColon = -1;
  for (let i = 0; i < sig.length; i++) {
    const ch = sig[i];
    if (inStr) {
      if (ch === "\\" && i + 1 < sig.length) {
        i++;
        continue;
      }
      if (ch === '"') inStr = false;
      continue;
    }
    if (ch === '"') inStr = true;
    else if (ch === "(" || ch === "[" || ch === "{" || ch === "⟨") depth++;
    else if (ch === ")" || ch === "]" || ch === "}" || ch === "⟩") {
      if (depth > 0) depth--;
    } else if (depth === 0 && ch === ":") {
      lastColon = i;
    }
  }
  if (lastColon < 0) return false;
  let prop = sig.slice(lastColon + 1).trim();
  while (prop.startsWith("(") && prop.endsWith(")")) {
    const inner = prop.slice(1, -1).trim();
    if (!inner) break;
    prop = inner;
  }
  if (prop === "True") return true;
  if (/(?:→|->)\s*True\s*$/.test(prop)) return true;
  return false;
}

function splitInlineCommands(code: string): string {
  const out: string[] = [];
  let i = 0;
  const n = code.length;
  let depth = 0;
  let inStr = false;
  let lineHasCode = false;
  while (i < n) {
    const ch = code[i];
    if (inStr) {
      out.push(ch);
      if (ch === "\\" && i + 1 < n) {
        out.push(code[i + 1]);
        i += 2;
        continue;
      }
      if (ch === '"') inStr = false;
      i++;
      continue;
    }
    if (ch === '"') {
      inStr = true;
      lineHasCode = true;
      out.push(ch);
      i++;
      continue;
    }
    if (ch === "(" || ch === "[" || ch === "{" || ch === "⟨") {
      depth++;
      lineHasCode = true;
      out.push(ch);
      i++;
      continue;
    }
    if (ch === ")" || ch === "]" || ch === "}" || ch === "⟩") {
      if (depth > 0) depth--;
      lineHasCode = true;
      out.push(ch);
      i++;
      continue;
    }
    if (ch === "\n") {
      lineHasCode = false;
      out.push(ch);
      i++;
      continue;
    }
    if (depth === 0 && ch !== " " && ch !== "\t" && ch !== "\r") {
      const prevCh = i > 0 ? code[i - 1] : " ";
      if (!lineHasCode || !/[A-Za-z0-9_'.]/.test(prevCh)) {
        const m = code.slice(i).match(INLINE_CMD_RE);
        if (m) {
          const kw = m[1];
          const eol = code.indexOf("\n", i);
          const lineRest = code.slice(i, eol < 0 ? n : eol);
          if (!(kw === "open" && /\bin\b/.test(lineRest))) {
            if (lineHasCode) out.push("\n");
            out.push(m[0]);
            i += m[0].length;
            lineHasCode = true;
            continue;
          }
        }
      }
    }
    if (ch !== " " && ch !== "\t" && ch !== "\r") lineHasCode = true;
    out.push(ch);
    i++;
  }
  return out.join("");
}

function parseLeanBlocks(source: string): {
  theorems: Array<[string, string, string]>;
  specVocab: Array<[string, string]>;
} {
  const code = splitInlineCommands(stripLeanComments(source));
  const lines = code.split(/\r?\n/);
  const starts: Array<{ lineIdx: number; match: RegExpMatchArray }> = [];
  for (let idx = 0; idx < lines.length; idx++) {
    const m = lines[idx].match(DECL_START_RE);
    if (m) starts.push({ lineIdx: idx, match: m });
  }

  const scopeStack: Array<[string, string]> = [];
  const theorems: Array<[string, string, string]> = [];
  const specVocab: Array<[string, string]> = [];

  for (let sIdx = 0; sIdx < starts.length; sIdx++) {
    const { lineIdx, match } = starts[sIdx];
    const nextLineIdx = sIdx + 1 < starts.length ? starts[sIdx + 1].lineIdx : lines.length;
    const blockText = lines.slice(lineIdx, nextLineIdx).join("\n");

    const mods = new Set((match[2] ?? "").split(/\s+/).filter(Boolean));
    const kind = match[3];
    const rawName = (match[4] ?? "").trim();

    if (kind === "namespace") {
      if (rawName) scopeStack.push(["namespace", rawName]);
      continue;
    }
    if (kind === "section") {
      scopeStack.push(["section", rawName]);
      continue;
    }
    if (kind === "mutual") {
      scopeStack.push(["mutual", ""]);
      continue;
    }
    if (kind === "end") {
      if (rawName) {
        if (scopeStack.some(([, nm]) => nm === rawName)) {
          while (scopeStack.length > 0) {
            const popped = scopeStack.pop();
            if (popped && popped[1] === rawName) break;
          }
        }
      } else if (scopeStack.length > 0) {
        scopeStack.pop();
      }
      continue;
    }

    if (mods.has("private") && (kind === "theorem" || kind === "lemma")) continue;

    const nsPrefix = scopeStack
      .filter(([sk, nm]) => sk === "namespace" && Boolean(nm))
      .map(([, nm]) => nm)
      .join(".");

    if ((kind === "theorem" || kind === "lemma") && rawName) {
      const qualified = nsPrefix && !rawName.includes(".") ? `${nsPrefix}.${rawName}` : rawName;
      const headerEnd = match[0].length;
      const rest = blockText.slice(headerEnd);
      const rawSig = splitTopLevelSignature(rest);
      const normSig = rawSig.replace(/\s+/g, " ").trim();
      theorems.push([rawName, qualified, normSig]);
    } else if (SPEC_VOCAB_KINDS.has(kind)) {
      const normDecl = blockText.replace(/\s+/g, " ").trim();
      if (kind === "open" && /\bin\b/.test(normDecl)) continue;
      const qualLabel =
        nsPrefix && rawName && !rawName.includes(".")
          ? `${nsPrefix}.${rawName}`
          : rawName || `anon_${specVocab.length}`;
      specVocab.push([`${kind}:${qualLabel}`, normDecl]);
    }
  }
  return { theorems, specVocab };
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
  const code = splitInlineCommands(stripLeanComments(source));
  const codeNoPrint = maskLeanStrings(
    code
      .split(/\r?\n/)
      .filter((l) => !STANDALONE_PRINT_AXIOMS_RE.test(l))
      .join("\n")
  );

  const { theorems, specVocab } = parseLeanBlocks(source);
  const parts: string[] = [];
  for (const [label, decl] of specVocab) {
    parts.push(`SPEC ${label} :: ${decl}`);
  }
  for (const [, qualified, sig] of theorems) {
    parts.push(`THM ${qualified} :: ${sig}`);
  }
  const specHash = await sha256Hex(parts.join("\n"));

  const validWitnessCount = theorems.filter(
    ([name, , sig]) => name.toLowerCase().includes("witness") && !hasTrivialTrueConclusion(sig)
  ).length;

  const violations: string[] = [];
  if (theorems.length === 0) violations.push("no_public_theorems_found");

  const forbidden: Array<[RegExp, string]> = [
    [/\bsorry\b/, "sorry_placeholder"],
    [/\bsorryAx\b/, "sorry_axiom_token"],
    [/\badmit\b/, "admit_placeholder"],
    [/\bnative_decide\b/, "native_decide_trust_compiler"],
    [/\bLean\.trustCompiler\b/, "lean_trust_compiler_token"],
    [/\bLean\.ofReduceBool\b/, "lean_of_reduce_bool_token"],
    [/\baxiom\b/, "custom_axiom_declaration"],
    [/\bimplemented_by\b/, "implemented_by_override"],
    [/@\[[^\]]*\bextern\b[^\]]*\]/, "extern_ffi_override"],
    [/\bunsafe\b/, "unsafe_declaration"],
    [/\bdebug\.skipKernelTC\b/, "skip_kernel_tc_option"],
    [/#eval\b/, "eval_command_disallowed"],
    [/\brun_cmd\b/, "run_cmd_meta_disallowed"],
    [/\brun_meta\b/, "run_meta_disallowed"],
  ];
  let syntacticOk = true;
  for (const [re, label] of forbidden) {
    if (re.test(codeNoPrint)) {
      syntacticOk = false;
      violations.push(label);
    }
  }

  const vacuousPatterns: Array<[RegExp, string]> = [
    [/\bFalse\s*(?:→|->)/, "vacuous_false_antecedent"],
    [/:\s*False\s*\)/, "vacuous_false_binder"],
    [/\(\s*0\s*=\s*1\s*\)\s*(?:→|->)/, "vacuous_zero_eq_one"],
    [/\(\s*1\s*=\s*0\s*\)\s*(?:→|->)/, "vacuous_one_eq_zero"],
    [/\b0\s*=\s*1\s*(?:→|->)/, "vacuous_zero_eq_one"],
    [/\b1\s*=\s*0\s*(?:→|->)/, "vacuous_one_eq_zero"],
  ];
  const vacuousVarPatterns: Array<[RegExp, string]> = [
    [/:\s*False\b/, "vacuous_variable_false"],
    [/:\s*\(?\s*0\s*=\s*1\s*\)?/, "vacuous_variable_zero_eq_one"],
    [/:\s*\(?\s*1\s*=\s*0\s*\)?/, "vacuous_variable_one_eq_zero"],
    [/\bFalse\s*(?:→|->)/, "vacuous_variable_false_antecedent"],
  ];

  let nonVacuous = true;
  for (const [name, , sig] of theorems) {
    for (const [re, label] of vacuousPatterns) {
      if (re.test(sig)) {
        nonVacuous = false;
        violations.push(`${label}:${name}`);
      }
    }
    if (hasTrivialTrueConclusion(sig)) {
      nonVacuous = false;
      violations.push(`trivial_true_conclusion:${name}`);
    }
  }
  for (const [label, decl] of specVocab) {
    if (label.startsWith("variable:")) {
      for (const [re, vlabel] of vacuousVarPatterns) {
        if (re.test(decl)) {
          nonVacuous = false;
          violations.push(`${vlabel}:${label}`);
        }
      }
    }
  }
  if (validWitnessCount === 0) {
    nonVacuous = false;
    violations.push("missing_non_vacuity_witness");
  }

  const cleanAnchor = expectedAnchor && expectedAnchor.trim() ? expectedAnchor.trim() : null;
  const specHashMatch = cleanAnchor ? specHash === cleanAnchor : theorems.length > 0;
  if (cleanAnchor && !specHashMatch) {
    violations.push("spec_hash_mismatch");
  }

  return {
    staticClean: theorems.length > 0 && syntacticOk && nonVacuous && specHashMatch,
    note: "Edge static pre-screen (checks I3, I4, I5 — including public spec-vocabulary anchor). Full kernel compilation (I1) and 100% #print axioms check (I2) run locally or in GitHub Actions via `proofci audit-lean`.",
    specHash,
    expectedAnchor: cleanAnchor,
    specHashMatch,
    publicTheoremCount: theorems.length,
    witnessTheoremCount: validWitnessCount,
    checks: {
      I3_spec_hash_match: specHashMatch,
      I4_non_vacuous: nonVacuous,
      I5_zero_sorry_syntactic: syntacticOk,
    },
    violations,
  };
}
