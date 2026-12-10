import AssemblyP1.CleanSuffixPartitionTransport

/-! Transport the representation intervals of the actual old and new
live forests. The hypotheses are the individual link lengths and labels
set by the builder, not a semantic contract for the new forest. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixIntervalTransport
open CleanSuffixEndpos CleanSuffixPotential CleanSuffixClassSplit
open CleanSuffixStopSemantics CleanSuffixClassCoverage CleanSuffixLinkThreshold
open CleanSuffixPartitionTransport
variable {M P : ℕ} {F : LinkForest M} {T : LinkForest P}
variable {ls : Fin M → Word} {lt : Fin P → Word} {xs z : Word} {c : Fin 4}

theorem rep_unchanged {v : Fin M} {u : Fin P}
    (hl : lt u=ls v) (hlen : T.len u=F.len v)
    (hlink : T.len (T.link u)=F.len (F.link v))
    (hroot : u=T.root ↔ v=F.root) (w : Word) :
    Rep T lt u w ↔ Rep F ls v w := by
  unfold CleanSuffixLinkThreshold.Rep
  rw [hl,hlen,hlink]
  simp only [ne_eq,hroot]

theorem rep_long_portion (H : CompleteClasses F ls xs)
    {q : Fin M} {u : Fin P} (hq : Rep F ls q z)
    (hsplit : z.length<(ls q).length)
    (hl : lt u=ls q) (hlen : T.len u=F.len q)
    (hlink : T.len (T.link u)=z.length) (hroot : u≠T.root)
    (w : Word) :
    Rep T lt u w ↔ Rep F ls q w ∧ z.length<w.length := by
  have hqroot : q≠F.root := by
    intro h
    have he := H.index.longest_length q
    rw [h,F.len_root] at he
    rw [h,he] at hsplit
    omega
  have hshort := hq.2.2 hqroot
  unfold CleanSuffixLinkThreshold.Rep
  rw [hl,hlen,hlink]
  constructor
  · rintro ⟨hs,hle,hw⟩
    exact ⟨⟨hs,hle,fun _ => by have := hw hroot; omega⟩,hw hroot⟩
  · rintro ⟨⟨hs,hle,_⟩,hw⟩
    exact ⟨hs,hle,fun _ => hw⟩

theorem rep_short_portion (_H : CompleteClasses F ls xs)
    {q : Fin M} {u : Fin P} (hq : Rep F ls q z)
    (hl : lt u=z) (hlen : T.len u=z.length)
    (hlink : T.len (T.link u)=F.len (F.link q))
    (hqroot : q≠F.root) (hroot : u≠T.root) (w : Word) :
    Rep T lt u w ↔ Rep F ls q w ∧ w.length≤z.length := by
  unfold CleanSuffixLinkThreshold.Rep
  rw [hl,hlen,hlink]
  constructor
  · rintro ⟨hs,hle,hlt⟩
    exact ⟨⟨hs.trans hq.1,hle.trans hq.2.1,fun _ => hlt hroot⟩,hle⟩
  · rintro ⟨⟨hs,_,hlt⟩,hle⟩
    exact ⟨List.suffix_of_suffix_length_le hs hq.1 hle,hle,fun _ => hlt hqroot⟩

theorem rep_current (hz : RepeatedSuffix xs c z)
    {u : Fin P} (hl : lt u=xs++[c])
    (hlen : T.len u=(xs++[c]).length)
    (hlink : T.len (T.link u)=z.length) (hroot : u≠T.root)
    (w : Word) :
    Rep T lt u w ↔ EndposEq (xs++[c]) w (lt u) := by
  rw [hl,current_class]
  unfold CleanSuffixLinkThreshold.Rep
  rw [hl,hlen,hlink]
  constructor
  · rintro ⟨hs,_,hlt⟩
    have hf := (fresh_iff_suffix _ _ _).mpr hs
    exact ⟨fun hw => (Nat.not_le_of_lt (hlt hroot)) ((suffix_seen_iff hz hf).mp hw),hf⟩
  · rintro ⟨hn,hf⟩
    have hs := (fresh_iff_suffix _ _ _).mp hf
    exact ⟨hs,hs.length_le,fun _ => by
      by_contra h
      exact hn ((suffix_seen_iff hz hf).mpr (by omega))⟩

/-- If every new representation interval matches its actual end-position
class and those classes are distinct, the new forest is a substring
index. This derives uniqueness rather than assuming it. -/
theorem index_of_intervals
    (hlen : ∀ v,(lt v).length=T.len v)
    (hlink : ∀ v,lt (T.link v) <:+ lt v)
    (hrep : ∀ v w,Rep T lt v w ↔ EndposEq (xs++[c]) w (lt v))
    (hdist : ∀ v u,EndposEq (xs++[c]) (lt v) (lt u) → v=u) :
    IsSubstringIndex T lt := by
  refine ⟨hlen,hlink,?_⟩
  intro v u w hv hu
  exact hdist v u (endposEq_trans (endposEq_symm ((hrep v w).mp hv)) ((hrep u w).mp hu))

/-- No old full prefix can move to a clone. Its length equals the
longest label of its old state, which stays in the long portion. -/
theorem old_prefix_survives (H : CompleteClasses F ls xs)
    {q v : Fin M} (hq : Rep F ls q z)
    (hsplit : z.length<(ls q).length) (hz : RepeatedSuffix xs c z)
    (w : Word) (hw : Rep F ls v w) (hwlen : w.length=F.len v) :
    EndposEq (xs++[c]) w (ls v) := by
  by_cases he : v=q
  · subst v
    apply (split_old_class H hz hq hsplit w).mpr
    refine ⟨hw,?_⟩
    rw [hwlen,←H.index.longest_length]
    exact hsplit
  · exact (other_class H hz hq he w).mpr hw

/-- The new class labels are pairwise distinct in the clone case,
derived from old class distinctness and the exact split. -/
theorem old_labels_distinct (H : CompleteClasses F ls xs)
    {v u : Fin M} (he : EndposEq (xs++[c]) (ls v) (ls u)) : v=u :=
  class_distinct H ((endpos_split_iff xs c _ _).mp he).1

theorem clone_old_distinct (H : CompleteClasses F ls xs)
    {q v : Fin M} (hq : Rep F ls q z)
    (hz : RepeatedSuffix xs c z) (hsplit : z.length<(ls q).length) :
    ¬EndposEq (xs++[c]) (ls v) z := by
  intro h
  obtain ⟨hr,hl⟩ := (clone_class H hz hq (ls v)).mp h
  have hqv := H.index.state_unique q v _ hr (rep_longest F ls H.index v)
  subst v
  omega

theorem current_old_distinct (H : CompleteClasses F ls xs) (v : Fin M) :
    ¬EndposEq (xs++[c]) (xs++[c]) (ls v) := by
  apply new_old_ne _ (H.seen v)
  intro h
  have hlen := seen_length h
  simp at hlen

theorem current_clone_distinct (hz : RepeatedSuffix xs c z) :
    ¬EndposEq (xs++[c]) (xs++[c]) z := by
  apply new_old_ne _ hz.seen
  intro h
  have hlen := seen_length h
  simp at hlen

#print axioms rep_unchanged
#print axioms rep_long_portion
#print axioms rep_short_portion
#print axioms rep_current
#print axioms old_prefix_survives
#print axioms index_of_intervals
#print axioms clone_old_distinct
end AssemblyP1.CleanSuffixIntervalTransport
