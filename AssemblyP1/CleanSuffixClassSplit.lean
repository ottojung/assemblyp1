import AssemblyP1.CleanSuffixPotential

/-! Exact end-position class refinement on a one-letter append.
The concrete update proof uses the longest repeated suffix z: new
substrings form one class; old classes persist except for the class
of z, whose short and long portions are separated at z.length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixClassSplit
open CleanSuffixEndpos CleanSuffixPotential

abbrev Word := List (Fin 4)
def Seen (xs w : Word) : Prop := ∃ i,EndsAt xs i w
def Fresh (xs : Word) (c : Fin 4) (w : Word) : Prop :=
  EndsAt (xs++[c]) (xs.length+1) w

theorem seen_congr {xs w v : Word} (h : EndposEq xs w v) :
    Seen xs w ↔ Seen xs v := by
  constructor <;> rintro ⟨i,hi⟩
  · exact ⟨i,(h i).mp hi⟩
  · exact ⟨i,(h i).mpr hi⟩

theorem seen_suffix {xs w v : Word} (hv : Seen xs v) (h : w <:+ v) :
    Seen xs w := by
  obtain ⟨i,hi⟩ := hv
  exact ⟨i,endsAt_of_suffix hi h⟩

theorem seen_append_iff (xs : Word) (c : Fin 4) (w : Word) :
    Seen (xs++[c]) w ↔ Seen xs w ∨ Fresh xs c w := by
  constructor
  · rintro ⟨i,hi⟩
    rcases endpos_append_split xs c i w hi with h|h
    · exact Or.inl ⟨i,h⟩
    · subst i
      exact Or.inr hi
  · rintro (⟨i,hi⟩|h)
    · exact ⟨i,endpos_old_mono hi⟩
    · exact ⟨_,h⟩

/-- z is a longest suffix of the extension which was already present.
The empty word is allowed; this covers the no-transition/root case. -/
structure RepeatedSuffix (xs : Word) (c : Fin 4) (z : Word) : Prop where
  seen : Seen xs z
  fresh : Fresh xs c z
  max : ∀ w, Seen xs w → Fresh xs c w → w.length≤z.length

theorem repeatedSuffix_exists (xs : Word) (c : Fin 4) :
    ∃ z, RepeatedSuffix xs c z := by
  classical
  let p := fun k : ℕ => ∃ w : Word,
    Seen xs w ∧ Fresh xs c w ∧ w.length=k
  have h0 : p 0 := by
    refine ⟨[],⟨0,by simp [EndsAt]⟩,?_,rfl⟩
    exact ⟨by simp,xs++[c],by simp⟩
  have hb : ∀ k,p k → k≤xs.length := by
    rintro k ⟨w,⟨i,hi,pre,hpre⟩,_,rfl⟩
    have hlen := congrArg List.length hpre
    rw [List.length_take,Nat.min_eq_left hi,List.length_append] at hlen
    omega
  let k := Nat.findGreatest p xs.length
  have hk : p k := Nat.findGreatest_spec (by omega : 0≤xs.length) h0
  obtain ⟨z,hz,hf,hzlen⟩ := hk
  refine ⟨z,hz,hf,?_⟩
  intro w hw hf'
  have hp : p w.length := ⟨w,hw,hf',rfl⟩
  rw [hzlen]
  exact Nat.le_findGreatest (hb _ hp) hp

/-- On the new terminal chain, novelty is decided by length alone:
the suffixes longer than the longest repeated suffix are all new. -/
theorem suffix_seen_iff {xs z w : Word} {c : Fin 4}
    (hz : RepeatedSuffix xs c z) (hw : Fresh xs c w) :
    Seen xs w ↔ w.length≤z.length := by
  constructor
  · intro h
    exact hz.max w h hw
  · intro h
    exact seen_suffix hz.seen (suffix_of_common_end hw hz.fresh h)

/-- All new substrings have exactly the same singleton end-position set. -/
theorem new_class {xs w v : Word} {c : Fin 4}
    (hw : Fresh xs c w) (hv : Fresh xs c v)
    (hwo : ¬Seen xs w) (hvo : ¬Seen xs v) :
    EndposEq (xs++[c]) w v := by
  apply (endpos_split_iff xs c w v).mpr
  refine ⟨?_,⟨fun _ => hv,fun _ => hw⟩⟩
  intro i
  exact ⟨fun h => False.elim (hwo ⟨i,h⟩),
    fun h => False.elim (hvo ⟨i,h⟩)⟩

/-- No old occurring class can merge with a newly occurring class. -/
theorem new_old_ne {xs w v : Word} {c : Fin 4}
    (hwo : ¬Seen xs w) (hvo : Seen xs v) :
    ¬EndposEq (xs++[c]) w v := by
  intro h
  exact hwo ((seen_congr ((endpos_split_iff xs c w v).mp h).1).mpr hvo)

/-- Within the old class of z, exactly the words of length at most
z.length gain the new end. All longer words retain their old end set. -/
theorem split_short_iff {xs z w : Word} {c : Fin 4}
    (hz : RepeatedSuffix xs c z) (he : EndposEq xs w z) :
    Fresh xs c w ↔ w.length≤z.length := by
  have hw := (seen_congr he).mpr hz.seen
  constructor
  · exact hz.max w hw
  · intro h
    obtain ⟨i,hi⟩ := hz.seen
    have hwi := (he i).mpr hi
    exact endsAt_of_suffix hz.fresh (suffix_of_common_end hwi hi h)

/-- The new class of z is precisely the short part of its old class. -/
theorem split_short_class {xs z w : Word} {c : Fin 4}
    (hz : RepeatedSuffix xs c z) :
    EndposEq (xs++[c]) w z ↔
      EndposEq xs w z ∧ w.length≤z.length := by
  rw [endpos_split_iff]
  constructor
  · rintro ⟨he,hf⟩
    exact ⟨he,(split_short_iff hz he).mp (hf.mpr hz.fresh)⟩
  · rintro ⟨he,hl⟩
    exact ⟨he,⟨fun _ => hz.fresh,fun _ => (split_short_iff hz he).mpr hl⟩⟩

/-- In the class of z, two words stay equivalent precisely when they
are both short or both long. -/
theorem split_class_equiv {xs z w v : Word} {c : Fin 4}
    (hz : RepeatedSuffix xs c z)
    (hw : EndposEq xs w z) (hv : EndposEq xs v z) :
    EndposEq (xs++[c]) w v ↔
      (w.length≤z.length ↔ v.length≤z.length) := by
  rw [endpos_split_iff]
  change (EndposEq xs w v ∧ (Fresh xs c w ↔ Fresh xs c v)) ↔ _
  rw [split_short_iff hz hw,split_short_iff hz hv]
  exact ⟨And.right,fun h => ⟨endposEq_trans hw (endposEq_symm hv),h⟩⟩

/-- Every other old occurring class remains intact. -/
theorem other_class_preserved {xs z w v : Word} {c : Fin 4}
    (hz : RepeatedSuffix xs c z) (hw : Seen xs w)
    (hne : ¬EndposEq xs w z) :
    EndposEq (xs++[c]) w v ↔ EndposEq xs w v := by
  rw [endpos_split_iff]
  refine ⟨And.left,fun he => ⟨he,?_⟩⟩
  have hv := (seen_congr he).mp hw
  constructor
  · intro hfw
    by_contra hfv
    exact hne (split_class_is_longest_repeated_suffix xs c w v z
      he hw hfw hfv hz.seen hz.fresh hz.max).1
  · intro hfv
    by_contra hfw
    have h := (split_class_is_longest_repeated_suffix xs c v w z
      (endposEq_symm he) hv hfv hfw hz.seen hz.fresh hz.max).1
    exact hne (endposEq_trans he h)

/-- Old end-position equivalence is a right congruence, even before an
append. This identifies the common transition out of an old class. -/
theorem append_congr_old {xs w v : Word} (c : Fin 4)
    (he : EndposEq xs w v) : EndposEq xs (w++[c]) (v++[c]) := by
  intro i
  cases i with
  | zero => simp [EndsAt]
  | succ i =>
    by_cases hi : i<xs.length
    · rw [endsAt_snoc_iff _ _ _ _ hi,endsAt_snoc_iff _ _ _ _ hi,he i]
    · have hn : ¬i+1≤xs.length := by omega
      simp only [EndsAt,hn,false_and]

/-- The new end of an appended word is possible exactly on the old
terminal suffix chain and only for the newly appended symbol. -/
theorem fresh_snoc_iff (xs w : Word) (c d : Fin 4) :
    Fresh xs c (w++[d]) ↔ EndsAt xs xs.length w ∧ c=d := by
  unfold Fresh
  rw [endsAt_snoc_iff _ _ _ _ (by simp)]
  rw [old_end_iff xs c _ w le_rfl]
  have h : (xs++[c])[xs.length]'(by simp)=c := by
    rw [List.getElem_append_right (by omega)]
    simp
  rw [h]

/-- If two old terminal suffix classes have c-transitions into the same
old class, every intervening terminal suffix has the same target.
This is the contiguity needed by the concrete redirect loop. -/
theorem transition_interval {xs w u v : Word} (c : Fin 4)
    (hwu : w <:+ u) (huv : u <:+ v)
    (he : EndposEq xs (w++[c]) (v++[c])) :
    EndposEq xs (w++[c]) (u++[c]) := by
  apply endpos_between _ _ he
  · obtain ⟨pre,h⟩ := hwu
    exact ⟨pre,by rw [←List.append_assoc,h]⟩
  · obtain ⟨pre,h⟩ := huv
    exact ⟨pre,by rw [←List.append_assoc,h]⟩

#print axioms repeatedSuffix_exists
#print axioms suffix_seen_iff
#print axioms new_class
#print axioms split_short_class
#print axioms split_class_equiv
#print axioms other_class_preserved
#print axioms append_congr_old
#print axioms fresh_snoc_iff
#print axioms transition_interval

end AssemblyP1.CleanSuffixClassSplit
