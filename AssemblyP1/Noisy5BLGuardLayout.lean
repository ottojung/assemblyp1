import AssemblyP1.Noisy5BLGuardRAM52
import AssemblyP1.Noisy5BLGuardGateFromSample

/-!
# The input layout `GuardIn20Pre50` is constructible (#506 milestone 3,
exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM50.lean` states the reduced low input layout
`GuardIn20Pre50` as a `Prop` about an arbitrary word-RAM state: registers `0`,
`1` hold `n`, `L`; low cells `1`, `0`, `3`, `4` hold `u`, `n`, `rb`, `gb`; the
read family sits at `rb` and the genome copy at `gb`.

This module constructs it.  The concrete state is `guardState` of
`AssemblyP1/Noisy5BLGuardRAM30.lean` at the canonical addresses
(`rb = rbW n L u`, `gb = gbW n L u`, `cb = cbW`, `gBase = gBaseW n L u`,
`qBase = qBaseW n L`, `bndBase = bndBaseW n L u`): `guardIn20Pre50_at` proves
every field from the already kernel-checked region lemmas of
`AssemblyP1/Noisy5BLGuardRAM32.lean`, and `exists_guardIn20Pre50` bundles it.
The `B2` argument of `guardState` is irrelevant to `GuardIn20Pre50` (cell `2`
is not read); we use `2 * 56 ^ (L - 1)`, the value the setup writes.

Composing with the operational chain removes the layout from the hypotheses
of the whole-guard runtime theorems: `e43_global_runsW_all_layout` is
`e43_global_runsW_all` (`AssemblyP1/Noisy5BLGuardRAM52`) at the constructed
state, and `e43_global_runsW_all_from_sample` also derives the gate and
`GateFacts` from a feasible sample size `N` at `delta = 2^-u` and the
sample-size choice `n >= 2^200 N`
(`AssemblyP1/Noisy5BLGuardGateFromSample`).  The sample-size choice (and the
admissibility `6 <= u` of the exact arithmetic) therefore remains the only
E43 input of this chain; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardLayout

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30
  (guardState guardState_reg_zero guardState_reg_one LayoutW layoutW_facts
    rbW gbW cbW gBaseW qBaseW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM32
  (memVal_0 memVal_1 memVal_3 memVal_4 reads_at genome_at)
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardRAM45 (globalCode)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49)
open AssemblyP1.Noisy5BLGuardRAM50 (GuardIn20Pre50)
open AssemblyP1.Noisy5BLGuardRAM52 (e43_global_runsW_all)
open AssemblyP1.Noisy5BLGuardGateFromSample
  (gateFacts_of_feasible_sample gate_of_feasible_sample)

/-- **The layout is inhabited.**  At the canonical addresses, `guardState`
satisfies every field of `GuardIn20Pre50`: the two registers, the four low
cells and the two data regions (read family, genome copy). -/
theorem guardIn20Pre50_at {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    {g : DNARead L} {rr : Fin n → DNARead L} :
    GuardIn20Pre50
      (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) L n u g rr := by
  have hLa : LayoutW n L u := layoutW_facts hF hL2
  have hL0 : 0 < L := by omega
  have hnL : 0 < n * L := Nat.mul_pos hF.hn0 hL0
  exact
    { hN := guardState_reg_zero hLa.hnW
      hL := guardState_reg_one hLa.hLW
      hU := memVal_1 hLa hnL
      hMem0 := memVal_0 hLa hnL
      hMemRb := memVal_3 hLa hnL
      hMemGb := memVal_4 hLa hnL
      hReads := reads_at hLa hL0
      hGenome := genome_at hLa }

/-- A concrete admissible instance, so `GateFacts` (and hence the layout
construction) is not vacuous: `n = 140000000`, `L = 2`, `u = 3`, where the
gate is `10^7 * 2 * (3 + 1 + 3) <= 140000000`. -/
theorem gateFacts_witness : GateFacts 140000000 2 3 :=
  GateFacts.of_gate (L := 2) (u := 3) (n := 140000000)
    (by decide) (by norm_num) (by norm_num)

/-- **Existence form.**  For every admissible `n`, `L` (`GateFacts n L u`),
every `2 <= L`, every genome read and every read family, some state of the
guard's width satisfies `GuardIn20Pre50`. -/
theorem exists_guardIn20Pre50 {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ st : State (width n L), GuardIn20Pre50 st L n u g rr :=
  ⟨guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr,
    guardIn20Pre50_at hF hL2⟩

/-- **The whole guard at the constructed layout, for every `L`.**  This is
`e43_global_runsW_all` with its last layout hypothesis discharged by
`guardIn20Pre50_at`; the remaining hypotheses are the arithmetic ones
(`GateFacts`, the gate, `3 <= u`, `6 <= u`). -/
theorem e43_global_runsW_all_layout {n L u : ℕ} (hF : GateFacts n L u)
    (hL2 : 2 ≤ L) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK =
        (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_all hF hL2 hu3 hu6 hgate (guardIn20Pre50_at hF hL2)

/-- **The whole guard from the read family at the constructed layout.**  The
gate and `GateFacts` are derived from a feasible sample size `N` at
`delta = 2^-u` and the sample-size choice `n >= 2^200 N`; the layout is
`guardIn20Pre50_at`.  The only remaining E43 input of this chain is the
sample-size choice (and the arithmetic admissibility `6 <= u`). -/
theorem e43_global_runsW_all_from_sample {N n L u : ℕ} (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hN : AssemblyP1.Noisy5AdjacentLower.Feasible5 L L N ((1 / 2 : ℝ) ^ u))
    (hn : 2 ^ 200 * N ≤ n) (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
        (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK =
        (if psiOK
            (AssemblyP1.Noisy5BLGuardGateFromSample.gateFacts_of_feasible_sample
              hL2 hu3 hN hn).hn0
            (by omega) hL2 u g rr then 1 else 0) :=
  e43_global_runsW_all_layout
    (AssemblyP1.Noisy5BLGuardGateFromSample.gateFacts_of_feasible_sample
      hL2 hu3 hN hn)
    hL2 hu3 hu6
    (AssemblyP1.Noisy5BLGuardGateFromSample.gate_of_feasible_sample
      hL2 hu3 hN hn)

end AssemblyP1.Noisy5BLGuardLayout
