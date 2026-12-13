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
* `D_eq_sum_D_succ`: the `15`-margin is the sum of the `16`-counts (the
  branch's `Dhat_15(e) = sum_z Dhat_{e z}` step), and `D15_eq_of_D16_eq`;
  `forced16_of_windows15Distinct`: distinct `15`-windows force the
  `15 -> 16` successor map.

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

/-- The `(k+1)`-window is the extension of the `k`-window by the next
letter; its `k`-prefix is the `k`-window (general `k`). -/
theorem window_succ_prefix {L k : ℕ} (hL : 0 < L) (S : Fin L → DNA) (r : Fin L) :
    (fun i : Fin k => window (L := k + 1) hL S r i.castSucc) = window (L := k) hL S r := by
  rw [window_extend hL k S r, extend_prefix]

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

/-! ## The margin and forcedness steps of the branch -/

/-- The `(k+1)`-window is the extension of the `k`-window, so the
`(k+1)`-spectrum refines by the last letter. -/
theorem extend_eq_extend_iff {k : ℕ} {w e : Fin k → DNA} {z z' : DNA} :
    extend w z = extend e z' ↔ w = e ∧ z = z' := by
  constructor
  · intro h
    have hw : w = e := by
      have := congrArg (fun f : Fin (k + 1) → DNA => fun i : Fin k => f i.castSucc) h
      simpa [extend_prefix] using this
    have hz : z = z' := by
      have := congrFun h (Fin.last k)
      simpa [extend_last] using this
    exact ⟨hw, hz⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The `15`-margin is the sum of the `16`-counts: this is the branch's
`Dhat_15(e) = sum_z Dhat_{e z}` step, exact on the truth spectrum. -/
theorem D_eq_sum_D_succ {L : ℕ} (hL : 0 < L) (k : ℕ) (S : Fin L → DNA)
    (e : Fin k → DNA) :
    D hL k S e = ∑ z : DNA, D hL (k + 1) S (extend e z) := by
  simp only [D, specCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [window_extend hL k S r]
  simp_rw [extend_eq_extend_iff]
  by_cases hw : window (L := k) hL S r = e
  · rw [ite_eq_left hw]
    simp only [hw, true_and]
    rw [Finset.sum_ite_eq]
    simp
  · rw [ite_eq_right hw]
    simp [hw]

/-- The `15`-margin depends only on the `16`-spectrum. -/
theorem D15_eq_of_D16_eq {L : ℕ} (hL : 0 < L) {S T : Fin L → DNA}
    (h : D hL 16 S = D hL 16 T) : D hL 15 S = D hL 15 T := by
  funext e
  rw [D_eq_sum_D_succ hL 15 S e, D_eq_sum_D_succ hL 15 T e, h]

/-- The positive successors of a `15`-mer in the `16`-spectrum. -/
def succSet16 {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) (e : Fin 15 → DNA) :
    Finset DNA :=
  Finset.univ.filter (fun z => 0 < D hL 16 S (extend e z))

/-- The `16`-mer counts force the `15 -> 16` successor map. -/
def Forced16 {L : ℕ} (hL : 0 < L) (S : Fin L → DNA) : Prop :=
  ∀ e : Fin 15 → DNA, 0 < D hL 15 S e → (succSet16 hL S e).card = 1

/-- Pairwise distinct `15`-windows force the `15 -> 16` successor map (the
`k = 16` analogue of `forced_of_windows14Distinct`). -/
theorem forced16_of_windows15Distinct {L : ℕ} (hL : 0 < L) {S : Fin L → DNA}
    (hd : WindowsDistinct hL 15 S) : Forced16 hL S := by
  intro e he
  obtain ⟨r, hr⟩ := window_exists_of_pos hL 15 S he
  refine Finset.card_eq_one.mpr ⟨cyc hL S (r.val + 15), ?_⟩
  ext z
  rw [Finset.mem_singleton]
  constructor
  · intro hz
    have hzpos : 0 < D hL 16 S (extend e z) := (Finset.mem_filter.mp hz).2
    obtain ⟨r', hr'⟩ := window_exists_of_pos hL 16 S hzpos
    have hpre : window (L := 15) hL S r' = window (L := 15) hL S r := by
      have h : window (L := 15) hL S r' = e := by
        have hw : (fun i : Fin 15 => window (L := 16) hL S r' i.castSucc) =
            (fun i : Fin 15 => extend e z i.castSucc) := by
          rw [hr']
        rwa [window_succ_prefix, extend_prefix] at hw
      exact h.trans hr.symm
    have hrr' : r' = r := hd hpre
    have hlast := congrFun hr' (Fin.last 15)
    rw [window_extend hL 15 S r', extend_last, hrr'] at hlast
    exact hlast.symm
  · intro hz
    rw [hz]
    have hmem : cyc hL S (r.val + 15) ∈ succSet16 hL S (window (L := 15) hL S r) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hp := window_pos hL 16 S r
      rwa [window_extend hL 15 S r] at hp
    rw [hr] at hmem
    exact hmem

end

end AssemblyP1.X10K16Inversion
