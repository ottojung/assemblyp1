import AssemblyP1.Noisy5BLGuardRAM51
import AssemblyP1.Noisy5BLGuardVUMChain50

/-!
# Re-threading `3 <= u`: the conditional and width branches of `RAM51`
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

* `e43_global_runsW_cond_any`: consumes `e43_global_runsW1_any`
  (`AssemblyP1/Noisy5BLGuardVUMChain50.lean`).
* `e43_global_runsW_of_fit_any`: consumes `e43_global_runsW_cond_any`; the
  setup and the constant `803843` are unchanged.
* `e43_global_runsW_small97_any`: consumes `e43_global_runsW_of_fit_any` and
  the unchanged `b2_lt_width97`.
* `e43_global_runsW_gate135_any`: consumes `e43_global_runsW_of_fit_any` and
  the unchanged `b2_lt_width_gate135` (which already takes `3 <= u`).

Same statements, costs and output bits as the originals in
`Noisy5BLGuardRAM51`.  The originals still declare `6 <= u`; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardVUMChain51


open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.Noisy5BLGuardCost (GateFacts gate_facts)
open AssemblyP1.Noisy5BLGuardPsi (gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardRAM15 (b2_lt_width)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30 (cbW qBaseW gBaseW rbW gbW bndBaseW nL_ge le_two_pow)
open AssemblyP1.Noisy5BLGuardRAM45 (globalCode)
open AssemblyP1.Noisy5BLGuardRAM47 (flat)
open AssemblyP1.Noisy5BLGuardRAM48 (specs48)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49 flat_specs48_length)
open AssemblyP1.Noisy5BLGuardRAM50 (GuardIn20W1 GuardIn20Pre50 setup_runs50 e43_global_runsW1
  e43_global_runsW_small1)
open AssemblyP1.Noisy5BLGuardExact (psiOK diffSmall)
open AssemblyP1.Noisy5BLGuardQ7 (Kmer)
open AssemblyP1.ResearchQuestions (DNARead)

open AssemblyP1.Noisy5BLGuardRAM51
open AssemblyP1.Noisy5BLGuardVUMChain50 (e43_global_runsW1_any)

theorem e43_global_runsW_cond_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hfit : B2Fits n L)
    (h : GuardIn20W1 st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t K, Runs (globalCode n L) st t K ∧ K ≤ 803542 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW1_any hF hL2 hu3 hgate hfit h

/-- The setup plus the global guard in `803843 * (n L + 1)` steps, from any
discharged fit. -/

theorem e43_global_runsW_of_fit_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hfit : B2Fits n L) (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hnL : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hLn : L ≤ n * L := Nat.le_mul_of_pos_left L hF.hn0
  obtain ⟨t1, hsetup, hG⟩ := setup_runs50 hF hL2 hpre
  obtain ⟨t2, K2, hglob, hK2, hout⟩ := e43_global_runsW_cond_any hF hL2 hu3 hgate hfit hG
  refine ⟨t2, _, Runs.seq hsetup hglob, ?_, hout⟩
  have hlog : Nat.log 2 (n * L + L + 2) ≤ 4 * (n * L + 1) := by
    have h1 : Nat.log 2 (n * L + L + 2) ≤ n * L + L + 2 := Nat.log_le_self _ _
    omega
  have hclog : ceilLog2 (16 * L) ≤ 16 * (n * L + 1) := by
    have h1 : ceilLog2 (16 * L) ≤ 16 * L := Nat.clog_le_of_le_pow (le_two_pow (16 * L))
    omega
  have hK1 : 1 + (11 * Nat.log 2 (n * L + L + 2) + 36) +
      (1 + 5 + (1 + (10 * ceilLog2 (16 * L) + 31) + (2 * (flat specs48).length + 1))) ≤
      300 * (n * L + 1) := by
    rw [flat_specs48_length]
    omega
  omega

/-- The whole guard in `O(nL)` on the branch `L <= 97` (only `GateFacts` is
needed: its `hW` gives the width). -/

theorem e43_global_runsW_small97_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hL97 : L ≤ 97) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_of_fit_any hF hL2 hu3 hgate
    (b2_lt_width97 hF.hW hL97) hpre

/-- The whole guard in `O(nL)` under the gate on `L <= 135`. -/

theorem e43_global_runsW_gate135_any {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hL135 : L ≤ 135) (hu3 : 3 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (hpre : GuardIn20Pre50 st L n u g rr) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L)) st t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_of_fit_any hF hL2 hu3 hgate
    (b2_lt_width_gate135 hgate hL2 hu3 hL135) hpre


end AssemblyP1.Noisy5BLGuardVUMChain51
