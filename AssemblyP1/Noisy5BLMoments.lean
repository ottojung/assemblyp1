import AssemblyP1.Noisy5BLUniqueness

/-!
# From one-hot counts to scalar moments (#506, §4.2 Lemma 4.1)

This module formalizes Lemma 4.1 of `full-read-nstar-sharp-506.md`: equality
of all order-`≤ 9` one-hot counts `D_{t,c}` at pairwise distinct offsets
implies equality of all scalar moments
`D_r^{scal}(t) = ∑_x ∏_i g(S_{x+t_i})`, with repeated offsets allowed.

The encoding is the audited one `g(A)=1, g(C)=2, g(G)=3, g(T)=4`, realised on
`DNA = Fin 4` by `g(d) = d + 1`.
-/

namespace AssemblyP1.Noisy5BLMoments

open Finset
open SourceFaithfulIs ResearchQuestions Noisy5BLUniqueness
open scoped BigOperators Classical

variable {L : ℕ}

/-- The audited letter encoding `g(A)=1, g(C)=2, g(G)=3, g(T)=4`. -/
def gDNA (d : DNA) : ℂ := (d.val : ℂ) + 1

theorem gDNA_injective : Function.Injective gDNA := by
  intro a b h
  change (a.val : ℂ) + 1 = (b.val : ℂ) + 1 at h
  have h' : (a.val : ℂ) = (b.val : ℂ) := add_right_cancel h
  exact Fin.ext (by exact_mod_cast h')

/-- The scalar moment of order `r` at the offsets `t`. -/
noncomputable def Dscal (w : Fin L → DNA) {r : ℕ} (t : Fin r → Fin L) : ℂ :=
  ∑ x : Fin L, ∏ i : Fin r, gDNA (w (x + t i))

/-- Multiplicity of an offset in a tuple. -/
def mult {r : ℕ} (t : Fin r → Fin L) (u : Fin L) : ℕ :=
  (univ.filter (fun i => t i = u)).card

/-- A one-hot count with an arbitrary finite index type. -/
def DcountI {ι : Type*} [Fintype ι] (w : Fin L → DNA) (c : ι → DNA)
    (t : ι → Fin L) : ℕ :=
  (univ.filter (fun x => ∀ i, w (x + t i) = c i)).card

/-- Reindexing a one-hot count along an equivalence. -/
theorem DcountI_eq_DcountW {ι : Type*} {r : ℕ} [Fintype ι] (e : ι ≃ Fin r)
    (w : Fin L → DNA) (c : ι → DNA) (t : ι → Fin L) :
    DcountI w c t = DcountW w (fun j => c (e.symm j)) (fun j => t (e.symm j)) := by
  classical
  unfold DcountI DcountW
  congr 1
  apply Finset.filter_congr
  intro x _
  constructor
  · intro h j
    exact h (e.symm j)
  · intro h i
    have := h (e i)
    simpa using this

/-- A tuple product grouped by the image of the offset tuple. -/
theorem prod_tuple_eq_prod_pow_mult {r : ℕ} (t : Fin r → Fin L) (F : Fin L → ℂ) :
    ∏ i : Fin r, F (t i) =
      ∏ u ∈ univ.image t, F u ^ mult t u := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to
    (s := (univ : Finset (Fin r))) (t := univ.image t) (g := t)
    (f := fun i => F (t i)) (fun i _ => Finset.mem_image_of_mem t (Finset.mem_univ i))]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.prod_const]
  rfl

/-- Lemma 4.1, grouping form: the scalar moment is a universal polynomial in
the one-hot counts at the distinct offsets appearing in `t`. -/
theorem Dscal_eq_sum_image (w : Fin L → DNA) {r : ℕ} (t : Fin r → Fin L) :
    Dscal w t =
      ∑ a : ((↥(univ.image t)) → DNA),
        (∏ u : ↥(univ.image t), gDNA (a u) ^ mult t (u : Fin L)) *
          DcountI w a (fun u => (u : Fin L)) := by
  classical
  unfold Dscal
  have hprod : ∀ x : Fin L, (∏ i : Fin r, gDNA (w (x + t i))) =
      ∏ u : ↥(univ.image t), gDNA (w (x + (u : Fin L))) ^ mult t (u : Fin L) := by
    intro x
    rw [prod_tuple_eq_prod_pow_mult t (fun u => gDNA (w (x + u)))]
    exact (Finset.prod_coe_sort _ _).symm
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise'
    (s := (univ : Finset (Fin L)))
    (g := fun x => fun u : ↥(univ.image t) => w (x + (u : Fin L)))
    (f := fun a => ∏ u : ↥(univ.image t), gDNA (a u) ^ mult t (u : Fin L))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  unfold DcountI
  have hfilter : (univ.filter (fun x => (fun u : ↥(univ.image t) =>
        w (x + (u : Fin L))) = a)) =
      (univ.filter (fun x => ∀ i : ↥(univ.image t), w (x + (i : Fin L)) = a i)) := by
    apply Finset.filter_congr
    intro x _
    exact funext_iff
  rw [hfilter]

/-- Lemma 4.1 of the audited note: equal order-`≤ 9` one-hot profiles imply
equal scalar moments of order `≤ 9` at arbitrary offsets (repetitions
allowed). -/
theorem profileEq_imp_Dscal {w w' : Fin L → DNA}
    (h : ProfileEq w w') {r : ℕ} (hr1 : 1 ≤ r) (hr9 : r ≤ 9)
    (t : Fin r → Fin L) : Dscal w t = Dscal w' t := by
  classical
  rw [Dscal_eq_sum_image w t, Dscal_eq_sum_image w' t]
  set S : Finset (Fin L) := univ.image t
  have hSne : S.Nonempty := ⟨t ⟨0, hr1⟩, Finset.mem_image_of_mem t (Finset.mem_univ _)⟩
  have hS1 : 1 ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hSne
  have hS9 : Fintype.card ↥S ≤ 9 := by
    rw [Fintype.card_coe]
    have hcard : S.card ≤ r := by
      simpa [S] using Finset.card_image_le (s := (univ : Finset (Fin r))) (f := t)
    exact hcard.trans hr9
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have heq : DcountI w a (fun u => (u : Fin L)) =
      DcountI w' a (fun u => (u : Fin L)) := by
    let e := Fintype.equivFin ↥S
    have hinj : Function.Injective
        (fun j : Fin (Fintype.card ↥S) => ((e.symm j : ↥S) : Fin L)) :=
      fun j k hjk => e.symm.injective (Subtype.ext hjk)
    have hh := h (Fintype.card ↥S) hS1 hS9
      (fun j => ((e.symm j : ↥S) : Fin L)) hinj (fun j => a (e.symm j))
    rw [DcountI_eq_DcountW e, DcountI_eq_DcountW e]
    exact hh
  rw [heq]

end AssemblyP1.Noisy5BLMoments
