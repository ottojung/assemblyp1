import AssemblyP1.Noisy5BLGuardSampleSize

/-!
# The general-`delta` capstone at the explicit `B = L` sample size
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardSampleSize.lean` has two halves that were not yet
composed:

* `feasible5_sampleSize`: at `B = L` the explicit
  `sampleSize L delta = ceil(14000 L (log2(1/delta) + ln L))` is feasible;
* `e43_global_runsW_all_general`: for `0 < delta < 1/8`, `L <= B`, a feasible
  `N` at `delta` and `n >= 2^205 N`, the whole guard runs in
  `K <= 803843 (n L + 1)` steps with the correct output at
  `u = ceil(log2(1/delta)) + 2`.

This module instantiates the second at the first: `e43_guardSampleSize_general`
states the whole-guard runtime with no `Feasible5`, no `L <= B` and no
`6 <= u` hypothesis, at the explicit sample size.  What remains an input is
`0 < delta < 1/8` and the sample-size choice `n >= 2^205 sampleSize L delta`.

The diagnostic lemma `vumFits_at_u34_of_gateSmall_any` records one place
where the chain's `6 <= u` is not needed: the `VumFits` bundle at the bumped
exponent `u + 34` follows from the weak gate there for every `u`, because the
exponent is already at least `34`.  This does not extend the runtime chain:
the obstruction below `6 <= u` is `AssemblyP1.Noisy5BLGuardRAM11.umSmallStage_runs`,
which runs the `(V)`/`(UM)` program at exponent `u - 3`
(`AssemblyP1/Noisy5BLGuardRAM2.lean` `vumPre_runs`/`vumLoop_runs` require
`3 <= u`), so `u = 3,4,5` would need that stage re-proved at exponents
`0,1,2` and then re-threaded through the operational chain.

No `sorry`, `admit` or `axiom` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardCapstone

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardExact (psiOK)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardRAM2 (VumFits)
open AssemblyP1.Noisy5BLGuardRAM19 (outOK)
open AssemblyP1.Noisy5BLGuardRAM30
  (guardState rbW gbW cbW gBaseW qBaseW bndBaseW)
open AssemblyP1.Noisy5BLGuardRAM45 (globalCode)
open AssemblyP1.Noisy5BLGuardRAM49 (setupCode49)
open AssemblyP1.Noisy5BLGuardLayout (gateFacts_of_feasible_sample_general)
open AssemblyP1.Noisy5BLGuardSampleSize
  (sampleSize feasible5_sampleSize e43_global_runsW_all_general)
open AssemblyP1.ResearchQuestions (DNARead)

/-- **The general-`delta` capstone at the explicit `B = L` sample size.**
For `0 < delta < 1/8` and `n >= 2^205 sampleSize L delta`, the whole guard
runs from the constructed layout in `K <= 803843 (n L + 1)` steps with the
correct output at `u = ceil(log2(1/delta)) + 2`.  Compared to
`e43_global_runsW_all_general` the `Feasible5 B L N delta`, `L <= B` and
`6 <= u` inputs are gone (`B = L = N`'s length, `N = sampleSize L delta`,
and `6 <= u` is derived from `delta < 1/8` inside the capstone). -/
theorem e43_guardSampleSize_general {n L : ℕ} {δ : ℝ}
    (hL2 : 2 ≤ L) (hδ0 : 0 < δ) (hδ8 : δ < 1 / 8)
    (hn : 2 ^ 205 * sampleSize L δ ≤ n)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K, Runs (.seq setupCode49 (globalCode n L))
      (guardState n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)
        (2 * 56 ^ (L - 1))
        (rbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2))
        (gbW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) cbW
        (gBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2))
        (qBaseW n L)
        (bndBaseW n L (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2)) g rr) t K ∧
      K ≤ 803843 * (n * L + 1) ∧
      regVal t outOK =
        (if psiOK
            (gateFacts_of_feasible_sample_general hL2 le_rfl hδ0
              (le_of_lt hδ8) (feasible5_sampleSize hL2 hδ0 (le_of_lt hδ8)) hn).hn0
            (by omega) hL2
            (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2) g rr
          then 1 else 0) :=
  e43_global_runsW_all_general hL2 le_rfl hδ0 hδ8
    (feasible5_sampleSize hL2 hδ0 (le_of_lt hδ8)) hn g rr

/-- **Diagnostic: the `VumFits` bundle at `u + 34` needs no `6 <= u`.**
`AssemblyP1.Noisy5BLGuardRAM23.vumFits_at_u34_of_gateSmall` takes
`6 <= u`; its proof only needs the exponent `u + 34 >= 34` of
`vumFits_of_gateSmall`, which holds for every `u`.  This is one inert
`6 <= u` in the chain, not an extension of it. -/
theorem vumFits_at_u34_of_gateSmall_any {n L u : ℕ}
    (hgate : gateSmall L (u + 34) n = true) (hL : 2 ≤ L)
    (r : Fin n → DNARead L) (g : DNARead L) :
    VumFits n L (u + 34) r g :=
  AssemblyP1.Noisy5BLGuardRAM23.vumFits_of_gateSmall hgate hL (by omega) r g

end AssemblyP1.Noisy5BLGuardCapstone
