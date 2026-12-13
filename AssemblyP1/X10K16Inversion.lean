import AssemblyP1.X10K14Inversion

set_option autoImplicit false

/-!
# The order-16 inversion step at `eps = 1/20` (#506 milestone 3)

This module formalizes the determination step of the order-16 inversion
branch `out_inv16` of `docs/research/x10-decoder-half-506.md` Section 4.2
(Theorem I16): on the class `H^(15) = {S in H_10 : the L cyclic 15-windows
are pairwise distinct} = {k* <= 15}` the exact order-16 spectrum determines
the genome up to rotation.

* `window15_eq_of_agree`: agreement of two starts over `e >= 15` positions
  gives equal `15`-windows (the `15`-analogue of the order-14 lemma in
  `X10K14Inversion`).
* `p2_of_windows15Distinct`: pairwise distinct `15`-windows imply `P2` at
  read length `16`.
* `d16_determines`: `D_16(S) = D_16(T)` with `S` primitive and `15`-windows
  distinct gives `T ~ S` (rotation), by complete-spectrum uniqueness.
* `d16_determines_of_kStar_eq`: the `{k* = 15}` slice form used by the
  branch's promise.

Everything is exactly `eps = 1/20`; no other noise rate is considered. No
new axiom, `sorry` or `admit`.
-/

namespace AssemblyP1.X10K16Inversion

open Finset
open SourceFaithfulIs ResearchQuestions OrientedRigidity PopulationReduction
open X10K14Inversion
open scoped BigOperators Classical

noncomputable section

variable {L : ℕ}

/-- Agreement of `e` positions at two starts gives equal `15`-windows when
`15 <= e` (the `15`-analogue of `window14_eq_of_agree`). -/
theorem window15_eq_of_agree {L e : ℕ} (hL : 0 < L) (S : Fin L → DNA) (he : 15 ≤ e)
    {a b : Fin L} (h : (mkGenome hL S).Agree e a b) :
    window (L := 15) hL S a = window (L := 15) hL S b := by
  funext d
  have := h (Fin.castLE he d)
  simpa [window, cyc, mkGenome, SourceFaithfulIs.Genome.window,
    SourceFaithfulIs.Genome.cycl] using this

/-- Pairwise distinct `15`-windows imply `P2` at read length `16`. -/
theorem p2_of_windows15Distinct {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (hd : WindowsDistinct hL 15 S) : P2 hL 16 S := by
  constructor
  · intro e a b c htri
    rcases htri with ⟨he1, helt, hab, hac, hbc, hag, _, _, _, _⟩
    by_contra hge
    have hge' : 15 ≤ e.val := by omega
    have hw := window15_eq_of_agree hL S hge' hag
    exact hab (hd hw)
  · intro e1 e2 a b c d h1 h2 _
    rcases h1 with ⟨he11, he1lt, hab, hag, _, _⟩
    rcases h2 with ⟨he21, he2lt, hcd, hcg, _, _⟩
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨h1ge, h2ge⟩ := hcon
    exact hab (hd (window15_eq_of_agree hL S (by omega : 15 ≤ e1.val) hag))

/-- **The order-16 determination step.** If `S` is primitive with pairwise
distinct `15`-windows and `T` has the same exact `16`-mer spectrum, then `T`
is a rotation of `S`. This is the mathematical core of the `out_inv16`
promise on `H^(15)`. -/
theorem d16_determines {L : ℕ} (hL : 0 < L) {S T : Fin L → DNA}
    (hS : H10 S) (hd : WindowsDistinct hL 15 S) (hD : D hL 16 S = D hL 16 T) :
    RotEquiv hL T S :=
  OneSidedP2LengthWindow.complete_spectrum_unique hL (by norm_num) S T hS
    (p2_of_windows15Distinct hL hd) hD

/-- The `{k* = 15}` slice form: on a word with `k* = 15` (hence in particular
in `H^(15)`), the order-16 spectrum determines the genome up to rotation. -/
theorem d16_determines_of_kStar_eq {L : ℕ} (hL : 0 < L) (h15 : 15 ≤ L)
    {S T : Fin L → DNA} (hS : H10 S) (hk : kStar hL S = 15)
    (hD : D hL 16 S = D hL 16 T) : RotEquiv hL T S := by
  have hex := kStar_exists_of_primitive hL h15 hS
  have hspec := kStar_spec hL hex
  rw [hk] at hspec
  exact d16_determines hL hS hspec.2 hD

end

end AssemblyP1.X10K16Inversion
