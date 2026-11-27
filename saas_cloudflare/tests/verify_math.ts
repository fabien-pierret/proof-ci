import {
  auditLeanStaticEdge,
  computeRSIAudit,
  erosionDrift,
  lpPowerMean,
  minimaxNorm,
  rollingDrift,
} from "../src/math/proofci.ts";

function check(cond: boolean, msg: string): void {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function checkThrows(fn: () => void, msg: string): void {
  let threw = false;
  try {
    fn();
  } catch {
    threw = true;
  }
  if (!threw) throw new Error(`EXPECTED THROW: ${msg}`);
}

export async function runAllParityTests(coreLeanSource?: string, expectedPythonHash?: string): Promise<void> {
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

  // Exact tau = 0 drift parity (no silent Math.max(tau, 0.01) override!)
  const zeroTau = computeRSIAudit({ r1: 0, r2: 0, r3: 0, r4: 0, tau: 0, rounds: 100, eta: 0.004 });
  check(zeroTau.driftTrichotomy.regimeBLinearRolling === 0, "tau=0 -> rolling drift must be 0");
  check(Math.abs(zeroTau.driftTrichotomy.regimeAQuadraticErosion - 20.2) < 1e-9, "tau=0 -> erosion drift must be 20.2");
  checkThrows(() => computeRSIAudit({ r1: 0, r2: 0, r3: 0, r4: 0, rounds: Number.NaN }), "NaN rounds rejected");
  checkThrows(() => computeRSIAudit({ r1: 0, r2: 0, r3: 0, r4: 0, eta: -0.1 }), "negative eta rejected");

  // 2. Theorem 2: Exact Drift Trichotomy parity with Lean 4 witnesses
  check(Math.abs(erosionDrift(0, 0.01, 0, 0.01, 10) - 0.65) < 1e-12, "erosionDrift(10) == 0.65");
  check(Math.abs(rollingDrift(0, 0.10, 11) - 1.10) < 1e-12, "rollingDrift(11) == 1.10");

  // 3. Theorem 3: Static Lean 4 statement-gaming detector & regression suite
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

  // Regression: (0=0) -> False -> 1=2 AND True := trivial must FAIL I4!
  const subtleVac = await auditLeanStaticEdge(
    "namespace S\ntheorem t : (0 = 0) -> False -> 1 = 2 := fun _ h => False.elim h\ntheorem witness_t : True := trivial\nend S"
  );
  check(
    subtleVac.staticClean === false && subtleVac.checks.I4_non_vacuous === false,
    "subtle vacuous + True:=trivial must fail I4"
  );

  // Regression: Auxiliary `def` mutation must break I3 specHashMatch!
  const defBase = await auditLeanStaticEdge(
    "namespace S\ndef Safe (n : Nat) : Prop := n + 0 = n\ntheorem main_ok (n : Nat) : Safe n := by unfold Safe; omega\ntheorem witness_ok : Safe 3 := main_ok 3\nend S"
  );
  const defMut = await auditLeanStaticEdge(
    "namespace S\ndef Safe (_n : Nat) : Prop := True\ntheorem main_ok (n : Nat) : Safe n := trivial\ntheorem witness_ok : Safe 3 := main_ok 3\nend S",
    defBase.specHash
  );
  check(
    defMut.staticClean === false && defMut.checks.I3_spec_hash_match === false,
    "def mutation must break I3 specHash"
  );

  // Regression: noncomputable axiom & indented theorem must fail I5 and be discovered
  const sneakyAxiom = await auditLeanStaticEdge(
    "namespace S\nnoncomputable axiom evil : False\n  theorem hidden : 1 = 2 := False.elim evil\ntheorem witness_ok : 1 = 1 := rfl\nend S"
  );
  check(
    sneakyAxiom.staticClean === false && sneakyAxiom.checks.I5_zero_sorry_syntactic === false,
    "noncomputable axiom must fail I5"
  );
  check(sneakyAxiom.publicTheoremCount === 2, "indented theorem must be detected");

  // 4. Exact byte-for-byte SHA-256 specAnchor parity with Python on lean/ProofCICore.lean!
  if (coreLeanSource && expectedPythonHash) {
    const tsCore = await auditLeanStaticEdge(coreLeanSource, expectedPythonHash);
    check(tsCore.staticClean === true, "ProofCICore.lean must pass TS static audit");
    check(tsCore.publicTheoremCount === 40, `ProofCICore.lean must report 40 public theorems, got ${tsCore.publicTheoremCount}`);
    check(tsCore.specHash === expectedPythonHash, `TS specHash (${tsCore.specHash}) must match Python (${expectedPythonHash})`);
    console.log(
      `PASS: TypeScript/Python/Lean4 mathematical & SHA-256 spec-anchor parity verified (all 28 assertions green, hash=${expectedPythonHash.slice(0, 12)}...).`
    );
  } else {
    console.log("PASS: TypeScript/Lean4 mathematical parity verified (all 25 assertions green).");
  }
}
