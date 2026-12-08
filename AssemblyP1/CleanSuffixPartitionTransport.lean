import AssemblyP1.CleanSuffixClassCoverage
import AssemblyP1.CleanSuffixStrongInvariant

/-! Exact end-position transport for the old, current, and clone labels.
These are proof-only lemmas; they do not assume the append implementation
is correct. The concrete link-update proof must identify the actual
representation intervals with these classes. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixPartitionTransport
open CleanSuffixEndpos CleanSuffixPotential CleanSuffixClassSplit
open CleanSuffixStopSemantics CleanSuffixClassCoverage CleanSuffixLinkThreshold
open CleanSuffixStrongInvariant CleanSuffixAppend
variable {M : ℕ}

structure CompleteClasses (F : LinkForest M) (ls : Fin M → Word)
    (xs : Word) : Prop where
  index : IsSubstringIndex F ls
  seen : ∀ v, Seen xs (ls v)
  cover : ∀ w, Seen xs w → ∃ v, Rep F ls v w
  classRep : ∀ v w, Rep F ls v w ↔
    w <:+ ls v ∧ w.length ≤ F.len v ∧ EndposEq xs w (ls v)

/-- The old class representative is characterized without a separate
suffix or length premise. Coverage supplies a witness, then class
identity forces it to be the prescribed state. -/
theorem rep_iff_class {F : LinkForest M} {ls : Fin M → Word} {xs : Word}
    (H : CompleteClasses F ls xs) (v : Fin M) (w : Word) :
    Rep F ls v w ↔ EndposEq xs w (ls v) := by
  constructor
  · intro h
    exact ((H.classRep v w).mp h).2.2
  · intro h
    have hw := (seen_congr h).mpr (H.seen v)
    obtain ⟨u,hu⟩ := H.cover w hw
    have he := endposEq_trans (endposEq_symm ((H.classRep u w).mp hu).2.2) h
    have huv := distinct_longest_classes F ls H.index xs H.seen
      (fun a b h₁ h₂ h₃ => (H.classRep a b).mpr ⟨h₁,h₂,h₃⟩) u v he
    rwa [huv] at hu

theorem class_distinct {F : LinkForest M} {ls : Fin M → Word} {xs : Word}
    (H : CompleteClasses F ls xs) {u v : Fin M}
    (h : EndposEq xs (ls u) (ls v)) : u=v :=
  H.index.state_unique u v _ (rep_longest F ls H.index u)
    ((rep_iff_class H v (ls u)).mpr h)

/-- All prefixes are stored, so the strong builder invariant yields
a complete end-position representation on its actual live forest. -/
theorem complete_of_strong {N : ℕ} [NeZero N]
    {b : CleanSuffixArrayBuild.Build N}
    {hb : CleanSuffixArrayBuild.Valid b} {xs : Word}
    {ls : Fin b.live → Word} (h : StrongInv b hb xs ls) :
    CompleteClasses (CleanSuffixLiveIndex.liveForest b hb) ls xs := by
  obtain ⟨_,hi,hp,hm,hc,_,_⟩ := h
  refine ⟨hi,?_,?_,hc⟩
  · intro v
    exact (seen_iff_substring _ _).mpr (hm v _ (rep_longest _ _ hi v))
  · intro w hw
    exact seen_rep _ _ hi xs (CleanSuffixLiveIndex.lastAt b hb) hp w hw

/-- The newly allocated current state is exactly the class of previously
unseen suffixes. -/
theorem current_class (xs : Word) (c : Fin 4) (w : Word) :
    EndposEq (xs++[c]) w (xs++[c]) ↔ ¬Seen xs w ∧ Fresh xs c w := by
  have hnew : ¬Seen xs (xs++[c]) := by
    intro h
    have hl := seen_length h
    simp at hl
  have hfresh : Fresh xs c (xs++[c]) :=
    (fresh_iff_suffix _ _ _).mpr (List.suffix_refl _)
  constructor
  · intro h
    refine ⟨?_,h _ |>.mpr hfresh⟩
    intro hw
    exact hnew ((seen_congr ((endpos_split_iff xs c w _).mp h).1).mp hw)
  · rintro ⟨hw,hf⟩
    exact new_class hf hfresh hw hnew

/-- In an unsplit state the old class is exactly preserved. -/
theorem other_class {F : LinkForest M} {ls : Fin M → Word} {xs z : Word}
    {c : Fin 4} (H : CompleteClasses F ls xs) (hz : RepeatedSuffix xs c z)
    {q v : Fin M} (hq : Rep F ls q z) (hne : v≠q) (w : Word) :
    EndposEq (xs++[c]) w (ls v) ↔ Rep F ls v w := by
  have hneq : ¬EndposEq xs (ls v) z := by
    intro h
    exact hne (class_distinct H (endposEq_trans h ((rep_iff_class H q z).mp hq)))
  constructor
  · intro h
    exact (rep_iff_class H v w).mpr ((endpos_split_iff xs c w _).mp h).1
  · intro h
    exact endposEq_symm ((other_class_preserved hz (H.seen v) hneq).mpr
      (endposEq_symm ((rep_iff_class H v w).mp h)))

/-- If the repeated suffix is already the longest label of its class,
there is no split, including the empty root case. -/
theorem direct_class {F : LinkForest M} {ls : Fin M → Word} {xs z : Word}
    {c : Fin 4} (H : CompleteClasses F ls xs) (hz : RepeatedSuffix xs c z)
    {q : Fin M} (hq : ls q=z) (w : Word) :
    EndposEq (xs++[c]) w (ls q) ↔ Rep F ls q w := by
  rw [hq,split_short_class hz,←hq,←rep_iff_class H q]
  exact ⟨And.left,fun h => ⟨h,by rw [H.index.longest_length]; exact h.2.1⟩⟩

/-- The clone is exactly the short portion of the old split class. -/
theorem clone_class {F : LinkForest M} {ls : Fin M → Word} {xs z : Word}
    {c : Fin 4} (H : CompleteClasses F ls xs) (hz : RepeatedSuffix xs c z)
    {q : Fin M} (hq : Rep F ls q z) (w : Word) :
    EndposEq (xs++[c]) w z ↔ Rep F ls q w ∧ w.length≤z.length := by
  rw [split_short_class hz]
  have h := (rep_iff_class H q z).mp hq
  constructor
  · rintro ⟨he,hl⟩
    exact ⟨(rep_iff_class H q w).mpr (endposEq_trans he h),hl⟩
  · rintro ⟨he,hl⟩
    exact ⟨endposEq_trans ((rep_iff_class H q w).mp he) (endposEq_symm h),hl⟩

/-- The old state of a split class keeps precisely its long portion. -/
theorem split_old_class {F : LinkForest M} {ls : Fin M → Word} {xs z : Word}
    {c : Fin 4} (H : CompleteClasses F ls xs) (hz : RepeatedSuffix xs c z)
    {q : Fin M} (hq : Rep F ls q z) (hlt : z.length<(ls q).length) (w : Word) :
    EndposEq (xs++[c]) w (ls q) ↔ Rep F ls q w ∧ z.length<w.length := by
  have hqz := endposEq_symm ((rep_iff_class H q z).mp hq)
  constructor
  · intro h
    have he := (endpos_split_iff xs c w _).mp h
    have hwz := endposEq_trans he.1 hqz
    have hh := (split_class_equiv hz hwz hqz).mp h
    exact ⟨(rep_iff_class H q w).mpr he.1,by omega⟩
  · rintro ⟨hw,hlen⟩
    have hwz := endposEq_trans ((rep_iff_class H q w).mp hw) hqz
    exact (split_class_equiv hz hwz hqz).mpr (by omega)

#print axioms rep_iff_class
#print axioms complete_of_strong
#print axioms current_class
#print axioms other_class
#print axioms direct_class
#print axioms clone_class
#print axioms split_old_class
end AssemblyP1.CleanSuffixPartitionTransport
