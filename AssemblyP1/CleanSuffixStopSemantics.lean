import AssemblyP1.CleanSuffixClassSplit
import AssemblyP1.CleanSuffixLinkThreshold

/-! The semantic reason for the actual extension's stop-state and clone
guards. This module works over the live old forest: all labels have
actual word lengths. The operational trace lemma supplies the first
existing transition condition; end-position equivalence supplies the
class semantics. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixStopSemantics
open CleanSuffixEndpos CleanSuffixPotential CleanSuffixClassSplit
open CleanSuffixLinkThreshold
variable {M : ℕ}

theorem seen_length {xs w : Word} (hw : Seen xs w) :
    w.length≤xs.length := by
  obtain ⟨i,hi,pre,hpre⟩ := hw
  have h := congrArg List.length hpre
  rw [List.length_take,Nat.min_eq_left hi,List.length_append] at h
  omega

theorem fresh_iff_suffix (xs : Word) (c : Fin 4) (w : Word) :
    Fresh xs c w ↔ w <:+ xs++[c] := by
  unfold Fresh
  rw [endsAt_new_iff_suffix]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,h.symm⟩
  · rintro ⟨p,h⟩
    exact ⟨p,h.symm⟩

theorem suffix_snoc {w xs : Word} (c : Fin 4)
    (h : w <:+ xs) : w++[c] <:+ xs++[c] := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,by rw [←List.append_assoc,hp]⟩

theorem fresh_longest_ancestor (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (last u : Fin M) (xs : Word)
    (c : Fin 4) (hlast : longest last=xs) (hu : F.Ancestor u last) :
    Fresh xs c (longest u++[c]) := by
  apply (fresh_iff_suffix _ _ _).mpr
  apply suffix_snoc
  rw [←hlast]
  exact longest_ancestor_suffix I hu

/-- Decompose any nonempty fresh suffix into an old suffix plus c. -/
theorem fresh_nonempty_snoc {xs w : Word} {c : Fin 4}
    (hw : Fresh xs c w) (hne : w≠[]) :
    ∃ z, w=z++[c] ∧ z <:+ xs := by
  have hs := (fresh_iff_suffix xs c w).mp hw
  let k := (xs++[c]).length-w.length
  have hp : 0<w.length := List.length_pos_iff.mpr hne
  have hk : k≤xs.length := by
    dsimp [k]
    simp only [List.length_append,List.length_singleton]
    omega
  refine ⟨xs.drop k,?_,List.drop_suffix k xs⟩
  rw [List.suffix_iff_eq_drop] at hs
  change w=(xs++[c]).drop k at hs
  rw [hs,List.drop_append_of_le_length hk]

theorem rep_longest (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (v : Fin M) :
    Rep F longest v (longest v) :=
  ⟨List.suffix_refl _,(I.longest_length v).le,
    fun h => by rw [I.longest_length]; exact F.len_link_lt v h⟩

/-- Any old suffix z is represented by an ancestor. Its right extension
occurs in the old text iff the right extension of that ancestor's
longest label occurs. -/
theorem suffix_class_extension (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (last : Fin M) (xs z : Word)
    (c : Fin 4) (hlast : longest last=xs)
    (hclass : ∀ v w,Rep F longest v w → EndposEq xs w (longest v))
    (hz : z <:+ xs) :
    ∃ u, F.Ancestor u last ∧ z.length≤F.len u ∧
      (Seen xs (z++[c]) ↔ Seen xs (longest u++[c])) := by
  have hlen : xs.length=F.len last := by rw [←hlast,I.longest_length]
  have hzlen : z.length≤F.len last := hz.length_le.trans_eq hlen
  let u := F.threshold last z.length
  have hrep : Rep F longest last (xs.take xs.length) := by
    rw [List.take_length,←hlast]
    exact rep_longest F longest I last
  have h := threshold_rep I hrep hz.length_le (le_refl xs.length)
  rw [List.take_length,←(List.suffix_iff_eq_drop.mp hz)] at h
  have hspec := F.threshold_spec hzlen
  exact ⟨u,hspec.1,hspec.2.1,seen_congr (append_congr_old c (hclass u z h))⟩

/-- The first old suffix class with a present c-transition identifies
the longest repeated suffix of the new text. The premises are exactly
what a maximal missing-transition walk and old transition semantics
must establish. -/
theorem first_existing_repeated (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (last p : Fin M) (xs : Word)
    (c : Fin 4) (hlast : longest last=xs)
    (hclass : ∀ v w,Rep F longest v w → EndposEq xs w (longest v))
    (hp : F.Ancestor p last)
    (hseen : Seen xs (longest p++[c]))
    (hfirst : ∀ u,F.Ancestor u last → F.len p<F.len u →
      ¬Seen xs (longest u++[c])) :
    RepeatedSuffix xs c (longest p++[c]) := by
  refine ⟨hseen,fresh_longest_ancestor F longest I last p xs c hlast hp,?_⟩
  intro w hw hf
  by_cases hn : w=[]
  · simp [hn]
  · obtain ⟨z,rfl,hz⟩ := fresh_nonempty_snoc hf hn
    obtain ⟨u,hu,hlen,he⟩ := suffix_class_extension F longest I last xs z c hlast hclass hz
    have huSeen := he.mp hw
    have hpu : F.len u≤F.len p := by
      by_contra h
      exact hfirst u hu (by omega) huSeen
    simp only [List.length_append,List.length_singleton,I.longest_length]
    omega

/-- If the missing-transition walk exhausts the chain, the empty word
is the longest repeated suffix. -/
theorem all_missing_repeated (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (last : Fin M) (xs : Word)
    (c : Fin 4) (hlast : longest last=xs)
    (hclass : ∀ v w,Rep F longest v w → EndposEq xs w (longest v))
    (hmiss : ∀ u,F.Ancestor u last → ¬Seen xs (longest u++[c])) :
    RepeatedSuffix xs c [] := by
  refine ⟨⟨0,by simp [EndsAt]⟩,?_,?_⟩
  · exact (fresh_iff_suffix _ _ _).mpr List.nil_suffix
  · intro w hw hf
    by_cases hn : w=[]
    · simp [hn]
    · obtain ⟨z,rfl,hz⟩ := fresh_nonempty_snoc hf hn
      obtain ⟨u,hu,_,he⟩ := suffix_class_extension F longest I last xs z c hlast hclass hz
      exact False.elim (hmiss u hu (he.mp hw))

/-- On a genuine old transition the runtime clone guards follow from
the represented length of the repeated suffix. In particular the
fallback branches on failed numeric checks are unreachable. -/
theorem clone_guards (F : LinkForest M) (longest : Fin M → Word)
    (I : IsSubstringIndex F longest) (p q : Fin M) (xs : Word)
    (c : Fin 4) (hseen : Seen xs (longest p++[c]))
    (hrep : Rep F longest q (longest p++[c])) :
    F.len (F.link q)<F.len p+1 ∧
    F.len p+1≤F.len q ∧ F.len p+1<xs.length+1 := by
  have hlen : (longest p++[c]).length=F.len p+1 := by
    simp [I.longest_length]
  have hq : q≠F.root := by
    intro he
    have h := hrep.2.1
    rw [he,F.len_root,hlen] at h
    omega
  have h₁ := hrep.2.2 hq
  have h₂ := hrep.2.1
  have h₃ := seen_length hseen
  rw [hlen] at h₁ h₂ h₃
  omega

#print axioms suffix_class_extension
#print axioms first_existing_repeated
#print axioms all_missing_repeated
#print axioms clone_guards

end AssemblyP1.CleanSuffixStopSemantics
