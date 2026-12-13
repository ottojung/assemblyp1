import AssemblyP1.Noisy5BLFourier

/-!
# From a global Fourier character to a rotation (#506, §4.3 endgame)

This module formalizes the last step of §4.3 of `full-read-nstar-sharp-506.md`:
if the Fourier transforms of two words satisfy
`F'(a) = F(a) ω^{Ra}` on all frequencies for one global `R`, then the second
word is the rotation of the first by `R`.  The proof is Fourier inversion
(orthogonality of the additive character `ZMod.stdAddChar`), and is independent
of how the global character `R` was reconstructed.
-/

namespace AssemblyP1.Noisy5BLPhase

open Finset
open SourceFaithfulIs ResearchQuestions Noisy5BLUniqueness Noisy5BLMoments Noisy5BLFourier
open scoped BigOperators Classical

variable {L : ℕ}

/-- Translation as an equivalence of `ZMod L`. -/
def addRightEquiv (R : ZMod L) : ZMod L ≃ ZMod L where
  toFun x := x + R
  invFun y := y - R
  left_inv x := by
    change (x + R) - R = x
    rw [add_sub_cancel_right]
  right_inv y := by
    change (y - R) + R = y
    rw [sub_add_cancel]

/-- Orthogonality of the standard additive character. -/
theorem sum_stdAddChar_mul [NeZero L] (b : ZMod L) :
    ∑ a : ZMod L, ZMod.stdAddChar (a * b) =
      if b = 0 then ((Fintype.card (ZMod L) : ℕ) : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar L)]
  split_ifs <;> simp

/-- Moving the character `ω^{Ra}` inside the Fourier sum translates the word. -/
theorem Four_mul_stdAddChar [NeZero L] (w : Fin L → DNA) (a R : ZMod L) :
    Four w a * ZMod.stdAddChar (R * a) =
      ∑ y : ZMod L, gDNA (zword w (y - R)) * ZMod.stdAddChar (a * y) := by
  unfold Four
  rw [Finset.sum_mul]
  rw [← Equiv.sum_comp (addRightEquiv R) (fun y : ZMod L =>
    gDNA (zword w (y - R)) * ZMod.stdAddChar (a * y))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hx' : (addRightEquiv R) x = x + R := rfl
  rw [hx']
  have hx : x + R - R = x := by abel
  rw [hx, mul_add, AddChar.map_add_eq_mul]
  have hcomm : ZMod.stdAddChar (R * a) = ZMod.stdAddChar (a * R) := by rw [mul_comm]
  rw [hcomm]
  ring

/-- Fourier inversion: a global character relation forces the word to be a
rotation. -/
theorem zword_eq_of_Four_character [NeZero L] {w w' : Fin L → DNA} (R : ZMod L)
    (h : ∀ a : ZMod L, Four w' a = Four w a * ZMod.stdAddChar (R * a)) :
    ∀ x : ZMod L, zword w' x = zword w (x - R) := by
  intro x0
  set D : ZMod L → ℂ := fun y => gDNA (zword w' y) - gDNA (zword w (y - R)) with hD
  have hS : ∀ a : ZMod L, ∑ y : ZMod L, D y * ZMod.stdAddChar (a * y) = 0 := by
    intro a
    have h1 : Four w' a - Four w a * ZMod.stdAddChar (R * a) = 0 := by
      rw [h a]
      ring
    rw [Four_mul_stdAddChar] at h1
    unfold Four at h1
    rw [← Finset.sum_sub_distrib] at h1
    simp only [← sub_mul] at h1
    simpa [hD] using h1
  have hzero : (∑ a : ZMod L, (∑ y : ZMod L, D y * ZMod.stdAddChar (a * y)) *
      ZMod.stdAddChar (-(a * x0))) = 0 := by
    simp [hS]
  have hexp : (∑ a : ZMod L, (∑ y : ZMod L, D y * ZMod.stdAddChar (a * y)) *
      ZMod.stdAddChar (-(a * x0)))
      = ∑ y : ZMod L, D y * (∑ a : ZMod L, ZMod.stdAddChar (a * (y - x0))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_assoc, ← AddChar.map_add_eq_mul,
      show a * y + -(a * x0) = a * (y - x0) by ring]
  have hsum : ∀ y : ZMod L, (∑ a : ZMod L, ZMod.stdAddChar (a * (y - x0)))
      = if y - x0 = 0 then ((Fintype.card (ZMod L) : ℕ) : ℂ) else 0 :=
    fun y => sum_stdAddChar_mul (y - x0)
  rw [hexp] at hzero
  simp only [hsum, mul_ite, mul_zero, sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hzero
  have hx0 : D x0 * ((Fintype.card (ZMod L) : ℕ) : ℂ) = 0 := by
    simpa using hzero
  have hcard : ((Fintype.card (ZMod L) : ℕ) : ℂ) ≠ 0 := by
    rw [ZMod.card]
    exact_mod_cast (NeZero.ne L)
  have hD0 : D x0 = 0 := by
    rcases mul_eq_zero.mp hx0 with h | h
    · exact h
    · exact (hcard h).elim
  have hg : gDNA (zword w' x0) = gDNA (zword w (x0 - R)) := by
    simpa [hD, sub_eq_zero] using hD0
  exact gDNA_injective hg

theorem finEquiv_val [NeZero L] (x : Fin L) : (ZMod.finEquiv L x).val = x.val := by
  rcases L with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

theorem finEquiv_symm_val [NeZero L] (a : ZMod L) :
    ((ZMod.finEquiv L).symm a).val = a.val := by
  rcases L with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- The `Fin L` index of `finEquiv i + R`. -/
theorem finEquiv_symm_add [NeZero L] (i : Fin L) (R : ZMod L) :
    (ZMod.finEquiv L).symm (ZMod.finEquiv L i + R) =
      ⟨(i.val + R.val) % L, Nat.mod_lt _ (NeZero.pos L)⟩ := by
  apply Fin.ext
  rw [finEquiv_symm_val, ZMod.val_add, finEquiv_val]

/-- The same conclusion in the repository's `IsRot` form. -/
theorem isRot_of_Four_character [NeZero L] {w w' : Fin L → DNA} (R : ZMod L)
    (h : ∀ a : ZMod L, Four w' a = Four w a * ZMod.stdAddChar (R * a)) :
    IsRot (NeZero.pos L) w' w := by
  refine ⟨R.val, fun i => ?_⟩
  have hx := zword_eq_of_Four_character R h (ZMod.finEquiv L i + R)
  rw [show ZMod.finEquiv L i + R - R = ZMod.finEquiv L i by abel, zword_apply] at hx
  change w' ((ZMod.finEquiv L).symm (ZMod.finEquiv L i + R)) = w i at hx
  rwa [finEquiv_symm_add] at hx

end AssemblyP1.Noisy5BLPhase
