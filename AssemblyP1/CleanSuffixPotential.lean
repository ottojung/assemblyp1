import AssemblyP1.CleanSuffixEndpos

/-! The end-position append identities and finite image-count argument
needed for the terminal suffix-link-chain amortized potential. These
lemmas do not assume that the concrete suffix automaton has already
been proved semantically correct. -/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixPotential

open Finset CleanSuffixEndpos

/-- Appending a letter does not change any old end position. -/
theorem old_end_iff (xs : List (Fin 4)) (c : Fin 4) (i : ℕ)
    (w : List (Fin 4)) (hi : i ≤ xs.length) :
    EndsAt (xs ++ [c]) i w ↔ EndsAt xs i w := by
  have hn : i ≤ (xs ++ [c]).length := by
    simp only [List.length_append,List.length_singleton]
    omega
  unfold EndsAt
  rw [take_append_old xs i c hi]
  simp only [hn,hi,true_and]

/-- Removing the last letter of a nonempty occurrence reduces its end
position by exactly one. -/
theorem endsAt_snoc_iff (xs : List (Fin 4)) (i : ℕ) (w : List (Fin 4))
    (c : Fin 4) (hi : i < xs.length) :
    EndsAt xs (i+1) (w++[c]) ↔ EndsAt xs i w ∧ xs[i]=c := by
  constructor
  · rintro ⟨_,pre,hpre⟩
    rw [List.take_succ_eq_append_getElem hi, ←List.append_assoc] at hpre
    obtain ⟨hp,hc⟩ := List.append_inj' hpre (by simp)
    exact ⟨⟨hi.le,pre,hp⟩,by simpa using hc⟩
  · rintro ⟨⟨_,pre,hpre⟩,hc⟩
    refine ⟨by omega,pre,?_⟩
    rw [List.take_succ_eq_append_getElem hi,hpre,hc,List.append_assoc]

/-- Every old end-position class maps to a single end-position class
after appending the same letter to each of its represented words.
This is the map on old terminal suffix classes used by the potential. -/
theorem endpos_append_letter (xs : List (Fin 4)) (a c : Fin 4)
    (w v : List (Fin 4)) (h : EndposEq xs w v) :
    EndposEq (xs++[a]) (w++[c]) (v++[c]) := by
  intro i
  cases i with
  | zero =>
    simp [EndsAt]
  | succ i =>
    by_cases hi : i < (xs++[a]).length
    · have hi' : i ≤ xs.length := by simpa using hi
      rw [endsAt_snoc_iff _ _ _ _ hi,endsAt_snoc_iff _ _ _ _ hi,
        old_end_iff xs a i w hi',old_end_iff xs a i v hi',h i]
    · have hn : ¬ i+1 ≤ (xs++[a]).length := by omega
      simp only [EndsAt,hn,false_and]

/-- An old class can only split according to whether a word gains the
one new end position. No old classes with different old ends merge. -/
theorem endpos_split_iff (xs : List (Fin 4)) (c : Fin 4)
    (w v : List (Fin 4)) :
    EndposEq (xs++[c]) w v ↔ EndposEq xs w v ∧
      (EndsAt (xs++[c]) (xs.length+1) w ↔
       EndsAt (xs++[c]) (xs.length+1) v) := by
  constructor
  · intro h
    refine ⟨?_,h _⟩
    intro i
    by_cases hi : i ≤ xs.length
    · rw [←old_end_iff xs c i w hi,←old_end_iff xs c i v hi]
      exact h i
    · simp only [EndsAt,hi,false_and]
  · rintro ⟨hOld,hNew⟩ i
    by_cases hi : i ≤ xs.length
    · rw [old_end_iff xs c i w hi,old_end_iff xs c i v hi]
      exact hOld i
    · by_cases he : i=xs.length+1
      · subst i
        exact hNew
      · have hn : ¬ i ≤ (xs++[c]).length := by simp; omega
        simp only [EndsAt,hn,false_and]

/-- An end position of a word is also an end position of every suffix. -/
theorem endsAt_of_suffix {xs w v : List (Fin 4)} {i : ℕ}
    (hv : EndsAt xs i v) (h : w <:+ v) : EndsAt xs i w := by
  obtain ⟨hi,pre,hpre⟩ := hv
  obtain ⟨p,hp⟩ := h
  refine ⟨hi,pre++p,?_⟩
  rw [hpre,←hp,List.append_assoc]

/-- Two words ending at the same position are comparable as suffixes. -/
theorem suffix_of_common_end {xs w v : List (Fin 4)} {i : ℕ}
    (hw : EndsAt xs i w) (hv : EndsAt xs i v)
    (hle : w.length ≤ v.length) : w <:+ v := by
  apply List.suffix_of_suffix_length_le (l₃ := xs.take i) _ _ hle
  · obtain ⟨_,p,hp⟩ := hw
    exact ⟨p,hp.symm⟩
  · obtain ⟨_,p,hp⟩ := hv
    exact ⟨p,hp.symm⟩

/-- End-position classes are intervals along a suffix chain. -/
theorem endpos_between {xs w z v : List (Fin 4)}
    (h₁ : w <:+ z) (h₂ : z <:+ v) (he : EndposEq xs w v) :
    EndposEq xs w z := by
  intro i
  exact ⟨fun hw => endsAt_of_suffix ((he i).mp hw) h₂,
    fun hz => endsAt_of_suffix hz h₁⟩

/-- A split old class must be the class of the longest suffix of the
extension which already occurred in the old text. Thus two distinct
old classes cannot both split when a single symbol is appended.
This isolates the mathematical reason only one clone is necessary. -/
theorem split_class_is_longest_repeated_suffix
    (xs : List (Fin 4)) (c : Fin 4) (w v z : List (Fin 4))
    (he : EndposEq xs w v)
    (hwOld : ∃ i, EndsAt xs i w)
    (hwNew : EndsAt (xs++[c]) (xs.length+1) w)
    (hvNotNew : ¬ EndsAt (xs++[c]) (xs.length+1) v)
    (hzOld : ∃ i, EndsAt xs i z)
    (hzNew : EndsAt (xs++[c]) (xs.length+1) z)
    (hzMax : ∀ u, (∃ i, EndsAt xs i u) →
      EndsAt (xs++[c]) (xs.length+1) u → u.length ≤ z.length) :
    EndposEq xs w z ∧ w.length ≤ z.length ∧ z.length < v.length := by
  have hwz := hzMax w hwOld hwNew
  have hws : w <:+ z := suffix_of_common_end hwNew hzNew hwz
  obtain ⟨i,hi⟩ := hzOld
  have hwi := endsAt_of_suffix hi hws
  have hvi := (he i).mp hwi
  have hlt : z.length < v.length := by
    by_contra hn
    have hs : v <:+ z := suffix_of_common_end hvi hi (by omega)
    exact hvNotNew (endsAt_of_suffix hzNew hs)
  have hzv : z <:+ v := suffix_of_common_end hi hvi (by omega)
  exact ⟨endpos_between hws hzv he, hwz, hlt⟩

/-- If a function identifies every element of each of two disjoint
subsets, the image loses at least their total size minus two.
For the suffix-chain potential the subsets are the missing-transition
walk and the clone-redirection walk. -/
theorem image_two_fibres_le {A B : Type} [DecidableEq A] [DecidableEq B]
    (S W R : Finset A) (f : A → B) (u v : B)
    (hW : W ⊆ S) (hR : R ⊆ S) (hdis : Disjoint W R)
    (hw : ∀ x∈W,f x=u) (hr : ∀ x∈R,f x=v) :
    (S.image f).card + W.card + R.card ≤ S.card + 2 := by
  let rest := S \ (W ∪ R)
  have hsub : S.image f ⊆ rest.image f ∪ {u,v} := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    by_cases h : x∈W
    · simp [hw x h]
    · by_cases h' : x∈R
      · simp [hr x h']
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr
          ⟨hx,by simpa using And.intro h h'⟩,rfl⟩
  have hu : W ∪ R ⊆ S := Finset.union_subset hW hR
  have hc := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdis] at hc
  have hrest : rest.card = S.card - (W.card+R.card) := by
    unfold rest
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hu,
      Finset.card_union_of_disjoint hdis]
  have himg := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hb : (rest.image f).card ≤ rest.card := Finset.card_image_le
  have hpair : ({u,v} : Finset B).card ≤ 2 := by
    by_cases h : u=v
    · simp [h]
    · simp [h]
  omega

#print axioms old_end_iff
#print axioms endsAt_snoc_iff
#print axioms endpos_append_letter
#print axioms endpos_split_iff
#print axioms split_class_is_longest_repeated_suffix
#print axioms image_two_fibres_le

end AssemblyP1.CleanSuffixPotential
