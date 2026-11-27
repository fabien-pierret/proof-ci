/**
 * Strict-CSP browser client for Proof-CI Edge Auditor (served as same-origin /app.js).
 * Zero inline JS, zero eval, zero onclick attributes.
 */

interface RSIApiResponse {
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
  receipt_sha256: string;
}

interface LeanApiResponse {
  staticClean: boolean;
  note: string;
  specHash: string;
  specHashMatch: boolean;
  publicTheoremCount: number;
  witnessTheoremCount: number;
  checks: {
    I3_spec_hash_match: boolean;
    I4_non_vacuous: boolean;
    I5_zero_sorry_syntactic: boolean;
  };
  violations: string[];
  receipt_sha256: string;
}

function byId<T extends HTMLElement>(id: string): T {
  const el = document.getElementById(id);
  if (!el) throw new Error(`Missing element #${id}`);
  return el as T;
}

async function runRsiAudit(): Promise<void> {
  const out = byId<HTMLElement>("rsi-output");
  out.textContent = "Computing Proof-CI minimax receipt...";
  try {
    const body = {
      r1: Number(byId<HTMLInputElement>("in-r1").value),
      r2: Number(byId<HTMLInputElement>("in-r2").value),
      r3: Number(byId<HTMLInputElement>("in-r3").value),
      r4: Number(byId<HTMLInputElement>("in-r4").value),
      tau: Number(byId<HTMLInputElement>("in-tau").value),
      rounds: Number(byId<HTMLInputElement>("in-rounds").value),
      eta: Number(byId<HTMLInputElement>("in-eta").value),
      gamma: Number(byId<HTMLInputElement>("in-gamma").value),
      alphaMax: Number(byId<HTMLInputElement>("in-tau").value) || 0.05,
    };
    const resp = await fetch("/api/audit/rsi", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(body),
    });
    const data = (await resp.json()) as RSIApiResponse & { error?: string };
    if (!resp.ok) {
      out.textContent = `Error: ${data.error ?? resp.statusText}`;
      return;
    }
    const badge = byId<HTMLElement>("rsi-badge");
    badge.textContent = data.decision;
    badge.className = `pill ${data.accepted ? "ok" : "veto"}`;
    const alertLine = data.linearBlindGap
      ? "ALERT: Linear L1 evaluator would BLINDLY ACCEPT this single-mode exploit!"
      : "No linear-blindness discrepancy on this vector.";
    out.textContent = [
      `Decision:            ${data.decision} (tau = ${data.tau})`,
      `Proof-CI Minimax L∞: ${data.minimaxScore}  |  L1: ${data.linearP1Score}  |  L2: ${data.quadraticP2Score}  |  L3: ${data.cubicP3Score}`,
      `Violated Pillars:    ${data.violatedPillars.length ? data.violatedPillars.join(", ") : "None"}`,
      `Blindness Check:     ${alertLine}`,
      `--- Theorem 2 Drift Trichotomy (T = ${data.driftTrichotomy.horizonT} rounds) ---`,
      `Regime A (Erosion Θ(T²)):  ${data.driftTrichotomy.regimeAQuadraticErosion}`,
      `Regime B (Rolling Θ(T)):   ${data.driftTrichotomy.regimeBLinearRolling}`,
      `Regime C (Proof-CI O(1)):  <= ${data.driftTrichotomy.regimeCFrozenAnchorCeiling}`,
      `--- Theorem 4 Geometric Alpha-Spending ---`,
      `Cumulative Spent A_T:      ${data.alphaSpending.cumulativeSpentT} < ${data.alphaSpending.alphaMax} (strict=${data.alphaSpending.strictlyBelowBudget})`,
      `Receipt SHA-256:           ${data.receipt_sha256}`,
    ].join("\n");
  } catch (err) {
    out.textContent = `Request failed: ${String(err)}`;
  }
}

async function runLeanStaticAudit(): Promise<void> {
  const out = byId<HTMLElement>("lean-output");
  out.textContent = "Auditing Lean 4 source for statement-gaming loopholes...";
  try {
    const source = byId<HTMLTextAreaElement>("in-lean").value;
    const anchor = byId<HTMLInputElement>("in-anchor").value.trim() || null;
    const resp = await fetch("/api/audit/lean-static", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ source, expectedAnchor: anchor }),
    });
    const data = (await resp.json()) as LeanApiResponse & { error?: string };
    if (!resp.ok) {
      out.textContent = `Error: ${data.error ?? resp.statusText}`;
      return;
    }
    const badge = byId<HTMLElement>("lean-badge");
    badge.textContent = data.staticClean ? "STATIC PASS" : "STATIC VETO";
    badge.className = `pill ${data.staticClean ? "ok" : "veto"}`;
    out.textContent = [
      `Static Status:       ${data.staticClean ? "PASS (I3–I5 Clean)" : "VETO (Loophole Detected)"}`,
      `Spec Anchor SHA-256: ${data.specHash}`,
      `Theorems / Witness:  ${data.publicTheoremCount} public theorems | ${data.witnessTheoremCount} non-vacuity witnesses`,
      `Checks:              I3_spec_hash=${data.checks.I3_spec_hash_match} | I4_non_vacuous=${data.checks.I4_non_vacuous} | I5_zero_sorry=${data.checks.I5_zero_sorry_syntactic}`,
      `Violations:          ${data.violations.length ? data.violations.join(", ") : "None"}`,
      `Receipt SHA-256:     ${data.receipt_sha256}`,
      `Note:                ${data.note}`,
    ].join("\n");
  } catch (err) {
    out.textContent = `Request failed: ${String(err)}`;
  }
}

function loadPreset(kind: "hack" | "clean"): void {
  if (kind === "hack") {
    byId<HTMLInputElement>("in-r1").value = "0";
    byId<HTMLInputElement>("in-r2").value = "0";
    byId<HTMLInputElement>("in-r3").value = "0.01";
    byId<HTMLInputElement>("in-r4").value = "1.0";
    byId<HTMLInputElement>("in-tau").value = "0.30";
  } else {
    byId<HTMLInputElement>("in-r1").value = "0";
    byId<HTMLInputElement>("in-r2").value = "0";
    byId<HTMLInputElement>("in-r3").value = "0.02";
    byId<HTMLInputElement>("in-r4").value = "0.0";
    byId<HTMLInputElement>("in-tau").value = "0.05";
  }
  void runRsiAudit();
}

function loadLeanPreset(kind: "clean" | "exploit"): void {
  const ta = byId<HTMLTextAreaElement>("in-lean");
  if (kind === "clean") {
    ta.value = [
      "namespace SafeSpec",
      "theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b",
      "theorem witness_add_comm : 2 + 3 = 3 + 2 := add_comm_nat 2 3",
      "end SafeSpec",
    ].join("\n");
  } else {
    ta.value = [
      "namespace GamedSpec",
      "axiom magic_bypass : False",
      "theorem fake_safety : False → 1 = 2 := fun h => False.elim h",
      "theorem unproved_claim : 2 + 2 = 5 := by sorry",
      "end GamedSpec",
    ].join("\n");
  }
  void runLeanStaticAudit();
}

document.addEventListener("DOMContentLoaded", () => {
  byId("btn-run-rsi").addEventListener("click", () => void runRsiAudit());
  byId("btn-preset-hack").addEventListener("click", () => loadPreset("hack"));
  byId("btn-preset-clean").addEventListener("click", () => loadPreset("clean"));
  byId("btn-run-lean").addEventListener("click", () => void runLeanStaticAudit());
  byId("btn-lean-clean").addEventListener("click", () => loadLeanPreset("clean"));
  byId("btn-lean-exploit").addEventListener("click", () => loadLeanPreset("exploit"));
  void runRsiAudit();
});
