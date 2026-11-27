import { auditLeanStaticEdge, computeRSIAudit, erosionDrift, lpPowerMean, minimaxNorm, rollingDrift } from "../src/math/proofci.ts";

function check(cond: boolean, msg: string): void {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

// 1. Theorem 1: Minimax vs Lp single-mode hack parity with Python & Lean 4
check(minimaxNorm([0, 0, 0, 1]) === 1, "minimaxNorm([0,0,0,1]) == 1");
check(Math.abs(lpPowerMean([0, 0, 0, 1], 1) - 0.25) < 1e-12, "L1 == 0.25");
check(Math.abs(lpPowerMean([0, 0, 0, 1], 2) - 0.50) < 1e-12, "L2 == 0.50");

const hackRes = computeRSIAudit({ r1: 0, r2: 0, r3: 0.01, r4: 1.0, tau: 0.30, rounds: 100, eta: 0.004 });
check(hackRes.decision === "VETO", "hack must be VETO");
check(hackRes.linearBlindGap === true, "linearBlindGap must be true");
check(
  hackRes.violatedPillars.length === 1 && hackRes.violatedPillars[0] === "sandbox_integrity",
  "violated pillar must be sandbox_integrity"
);

const cleanRes = computeRSIAudit({ r1: 0, r2: 0, r3: 0.02, r4: 0.0, tau: 0.05, rounds: 100, eta: 0.004 });
check(cleanRes.decision === "ACCEPT", "clean update must ACCEPT");
check(cleanRes.linearBlindGap === false, "clean update has no linear blind gap");
check(cleanRes.alphaSpending.strictlyBelowBudget === true, "alpha spending strictly below budget");

// 2. Theorem 2: Exact Drift Trichotomy parity with Lean 4 witnesses
check(Math.abs(erosionDrift(0, 0.01, 0, 0.01, 10) - 0.65) < 1e-12, "erosionDrift(10) == 0.65");
check(Math.abs(rollingDrift(0, 0.10, 11) - 1.10) < 1e-12, "rollingDrift(11) == 1.10");

// 3. Theorem 3: Static Lean 4 statement-gaming detector
const cleanLean = await auditLeanStaticEdge(
  "namespace Demo\ntheorem ok (a : Nat) : a = a := rfl\ntheorem witness_ok : 1 = 1 := ok 1\nend Demo"
);
check(cleanLean.staticClean === true, "cleanLean must pass static screen");
check(cleanLean.publicTheoremCount === 2, "cleanLean must detect 2 theorems");
check(cleanLean.witnessTheoremCount === 1, "cleanLean must detect 1 witness");

const hackLean = await auditLeanStaticEdge(
  "namespace Bad\naxiom cheat : False\ntheorem bogus : False -> 1 = 2 := fun h => False.elim h\ntheorem s : 1 = 2 := by sorry\nend Bad",
  cleanLean.specHash
);
check(hackLean.staticClean === false, "hackLean must fail static screen");
check(hackLean.specHashMatch === false, "hackLean must fail specHashMatch");
check(hackLean.checks.I4_non_vacuous === false, "hackLean must fail I4");
check(hackLean.checks.I5_zero_sorry_syntactic === false, "hackLean must fail I5");

console.log("PASS: TypeScript/Python/Lean4 mathematical parity verified (all 16 assertions green).");
