import Mathlib
import AssemblyP1.OrientedRigidity

/-! A nonempty strongly connected, nonbranching support of a balanced
positive law is one directed cycle, with uniform edge probabilities. -/
namespace AssemblyP1.NonbranchingSupportCycle

open AssemblyP1.OrientedRigidity
open Finset
open scoped BigOperators

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The explicit enumeration of a directed support cycle. The next vertex
is taken modulo the number of support edges. -/
structure Presentation (tail head : E → V) (supp : Finset E) (p : E → ℝ) where
  edge : Fin supp.card ≃ supp
  positive : 0 < supp.card
  tail_injective : Function.Injective (fun i => tail (edge i).val)
  next_eq : ∀ i : Fin supp.card,
    head (edge i).val = tail (edge ⟨(i.val+1)%supp.card, Nat.mod_lt _ positive⟩).val
  uniform : ∀ e ∈ supp, p e = 1 / (supp.card : ℝ)

/-- The edge permutation and its cyclic enumeration can be recovered from
a positive balanced law. No assumption of a primitive genome is involved. -/
noncomputable def present
    (tail head : E → V) (supp : Finset E) (p : E → ℝ)
    (hne : supp.Nonempty)
    (hp : ∀ e, 0 ≤ p e)
    (hs : ∀ e, e ∈ supp ↔ 0 < p e)
    (hmass : ∑ e, p e = 1)
    (hbal : ∀ v, (∑ e, if tail e = v then p e else 0) =
      ∑ e, if head e = v then p e else 0)
    (huniq : ∀ e ∈ supp, ∀ f ∈ supp, tail e = tail f → e = f)
    (hstrong : ∀ e ∈ supp, ∀ f ∈ supp, Reachable tail head supp (tail e) (tail f)) :
    Presentation tail head supp p := by
  classical
  let hcard : 0 < supp.card := Finset.card_pos.mpr hne
  have hzero (e : E) (he : e ∉ supp) : p e = 0 :=
    le_antisymm (le_of_not_gt (fun h => he ((hs e).mpr h))) (hp e)
  have hpos (f : E → V) (e : E) (he : e ∈ supp) :
      0 < ∑ w, if f w = f e then p w else 0 := by
    have hh : p e ≤ ∑ w, if f w = f e then p w else 0 := by
      have h := Finset.single_le_sum (f := fun w => if f w = f e then p w else 0)
        (fun w _ => by split_ifs <;> simp [hp w]) (Finset.mem_univ e)
      simpa using h
    exact lt_of_lt_of_le ((hs e).mp he) hh
  have exists_out (e : supp) : ∃ f : supp, tail f.val = head e.val := by
    by_contra! hn
    have hz : (∑ w, if tail w = head e.val then p w else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      split_ifs with hw
      · apply hzero
        intro hws
        exact hn ⟨w,hws⟩ hw
      · rfl
    have h := hpos head e.val e.property
    rw [← hbal, hz] at h
    exact (lt_irrefl (0 : ℝ)) h
  have exists_in (e : supp) : ∃ f : supp, head f.val = tail e.val := by
    by_contra! hn
    have hz : (∑ w, if head w = tail e.val then p w else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      split_ifs with hw
      · apply hzero
        intro hws
        exact hn ⟨w,hws⟩ hw
      · rfl
    have h := hpos tail e.val e.property
    rw [hbal, hz] at h
    exact (lt_irrefl (0 : ℝ)) h
  let next : supp → supp := fun e => Classical.choose (exists_out e)
  have hnext (e : supp) : tail (next e).val = head e.val :=
    Classical.choose_spec (exists_out e)
  have hsurj : Function.Surjective next := by
    intro e
    obtain ⟨f,hf⟩ := exists_in e
    refine ⟨f, Subtype.ext ?_⟩
    apply huniq _ (next f).property _ e.property
    exact (hnext f).trans hf
  let σ : Equiv.Perm supp := Equiv.ofBijective next ⟨(Finite.injective_iff_surjective).2 hsurj, hsurj⟩
  have hσ (e : supp) : tail (σ e).val = head e.val := hnext e
  have hpowers (e : supp) {v : V} (hr : Reachable tail head supp (tail e.val) v) :
      ∃ k : ℕ, tail ((σ ^ k) e).val = v := by
    induction hr with
    | refl => exact ⟨0, by simp⟩
    | @step w v f hr hf htf hh ih =>
      obtain ⟨k,hk⟩ := ih
      have heq : (σ ^ k) e = (⟨f,hf⟩ : supp) := Subtype.ext
        (huniq _ ((σ ^ k) e).property f hf (hk.trans htf.symm))
      refine ⟨k+1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, heq]
      exact hh
  have htrans (e f : supp) : ∃ k : ℕ, (σ ^ k) e = f := by
    obtain ⟨k,hk⟩ := hpowers e (hstrong e.val e.property f.val f.property)
    exact ⟨k, Subtype.ext (huniq _ ((σ ^ k) e).property _ f.property hk)⟩
  have hcyc : σ.IsCycleOn (↑(Finset.univ : Finset supp) : Set supp) := by
    constructor
    · simpa using σ.bijective
    · intro x _ y _
      obtain ⟨k,hk⟩ := htrans x y
      exact ⟨(k : ℤ), by simpa using hk⟩
  let e0 : supp := ⟨hne.choose, hne.choose_spec⟩
  have hmod {a b : ℕ} : (σ ^ a) e0 = (σ ^ b) e0 ↔ a ≡ b [MOD supp.card] := by
    simpa using hcyc.pow_apply_eq_pow_apply (Finset.mem_univ e0) (m := a) (n := b)
  let enum : Fin supp.card → supp := fun i => (σ ^ i.val) e0
  have henuminj : Function.Injective enum := by
    intro a b hab
    have h := hmod.mp hab
    apply Fin.ext
    change a.val % supp.card = b.val % supp.card at h
    simpa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h
  have henumsurj : Function.Surjective enum := by
    intro e
    obtain ⟨k,hk,heq⟩ := hcyc.exists_pow_eq (Finset.mem_univ e0) (Finset.mem_univ e)
    have hk' : k < supp.card := by simpa using hk
    exact ⟨⟨k,hk'⟩,heq⟩
  let edge : Fin supp.card ≃ supp := Equiv.ofBijective enum ⟨henuminj,henumsurj⟩
  have hsingle (f : E → V) (e : supp)
      (hu : ∀ w ∈ supp, f w = f e.val → w = e.val) :
      (∑ w, if f w = f e.val then p w else 0) = p e.val := by
    rw [Finset.sum_eq_single e.val]
    · simp
    · intro w _ hw
      split_ifs with hfw
      · apply hzero
        intro hws
        exact hw (hu w hws hfw)
      · rfl
    · simp
  have hinjHead : ∀ e ∈ supp, ∀ f ∈ supp, head e = head f → e = f := by
    intro e he f hf hh
    have hEq : σ ⟨e,he⟩ = σ ⟨f,hf⟩ := Subtype.ext
      (huniq _ (σ ⟨e,he⟩).property _ (σ ⟨f,hf⟩).property
        ((hσ ⟨e,he⟩).trans (hh.trans (hσ ⟨f,hf⟩).symm)))
    exact congrArg Subtype.val (σ.injective hEq)
  have hpn (e : supp) : p (σ e).val = p e.val := by
    have h := hbal (head e.val)
    rw [← hσ e] at h
    have h1 := hsingle tail (σ e) (fun w hw hwv => huniq w hw _ (σ e).property hwv)
    rw [h1, hσ e] at h
    rw [hsingle head e (fun w hw hwv => hinjHead w hw _ e.property hwv)] at h
    exact h
  have hpall (e : supp) : p e.val = p e0.val := by
    obtain ⟨k,rfl⟩ := htrans e0 e
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hpn, ih]
  have hsum : (supp.card : ℝ) * p e0.val = 1 := by
    have hsum' : (∑ e ∈ supp, p e) = ∑ e, p e :=
      Finset.sum_subset (Finset.subset_univ _) (fun e _ he => hzero e he)
    rw [hmass] at hsum'
    rw [Finset.sum_congr rfl (fun e he => hpall ⟨e,he⟩)] at hsum'
    simpa using hsum'
  refine ⟨edge,hcard,?_,?_,?_⟩
  · intro i j hij
    exact edge.injective (Subtype.ext (huniq _ (edge i).property _ (edge j).property hij))
  · intro i
    change head ((σ ^ i.val) e0).val =
      tail ((σ ^ ((i.val+1)%supp.card)) e0).val
    have h := hmod.mpr (show (i.val+1) ≡ (i.val+1)%supp.card [MOD supp.card] by
      simp [Nat.ModEq])
    rw [← h, pow_succ', Equiv.Perm.mul_apply, hσ]
  · intro e he
    rw [hpall ⟨e,he⟩]
    apply (eq_div_iff (by exact_mod_cast hcard.ne')).mpr
    linarith

#print axioms present

end AssemblyP1.NonbranchingSupportCycle
