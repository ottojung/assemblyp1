import AssemblyP1.CleanSuffixAppendLayout

/-! Transition semantics from the actual two update walks' effect.
The layout hypotheses are operational row equalities, not the desired
semantic result. Freshness can be replaced by old-terminal-chain
membership and equality of the appended letter. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixTransitionLayout
open CleanSuffixEndpos CleanSuffixPotential CleanSuffixClassSplit
open CleanSuffixStopSemantics CleanSuffixClassCoverage CleanSuffixLinkThreshold
open CleanSuffixPartitionTransport CleanSuffixIntervalTransport CleanSuffixAppendLayout
variable {M P : ℕ} {F : LinkForest M} {T : LinkForest P}
variable {ls : Fin M → Word} {lt : Fin P → Word} {xs z : Word} {c : Fin 4}
variable {q : Fin M} {emb : Fin M → Fin P} {cur : Fin P} {cl : Option (Fin P)}
variable {oldNext : Fin M → Fin 4 → Option (Fin M)}
variable {newNext : Fin P → Fin 4 → Option (Fin P)}

def TransitionCorrect (F : LinkForest M) (ls : Fin M → Word) (xs : Word)
    (next : Fin M → Fin 4 → Option (Fin M)) : Prop :=
  ∀ v w d, Rep F ls v w →
    ((∃ j,next v d=some j) ↔ Seen xs (w++[d])) ∧
    ∀ j,next v d=some j → Rep F ls j (w++[d])

/-- Rows after append: missing transitions to new state, existing
transitions to the split class redirected exactly at the new end,
all other transitions preserved, and clone copies the old state's
updated row. -/
structure TransitionLayout (ls : Fin M → Word) (xs : Word) (c : Fin 4)
    (q : Fin M) (emb : Fin M → Fin P) (cur : Fin P) (cl : Option (Fin P))
    (oldNext : Fin M → Fin 4 → Option (Fin M))
    (newNext : Fin P → Fin 4 → Option (Fin P)) : Prop where
  missing_fresh : ∀ v d, oldNext v d=none →
    Fresh xs c (ls v++[d]) → newNext (emb v) d=some cur
  missing_other : ∀ v d, oldNext v d=none →
    ¬Fresh xs c (ls v++[d]) → newNext (emb v) d=none
  present_split : ∀ v d j, oldNext v d=some q → cl=some j →
    Fresh xs c (ls v++[d]) → newNext (emb v) d=some j
  present_other : ∀ v d u, oldNext v d=some u →
    (u≠q ∨ cl=none ∨ ¬Fresh xs c (ls v++[d])) →
    newNext (emb v) d=some (emb u)
  current_empty : ∀ d,newNext cur d=none
  clone_copy : ∀ j,cl=some j → ∀ d,newNext j d=newNext (emb q) d

variable (A : Layout F T ls lt xs z c q emb cur cl)
variable (B : TransitionLayout ls xs c q emb cur cl oldNext newNext)
variable (H : CompleteClasses F ls xs) (hz : RepeatedSuffix xs c z)
variable (hq : Rep F ls q z) (old : TransitionCorrect F ls xs oldNext)
include A B H hz hq old

/-- One original state's new row is correct for every word of its
old class, even when that word has moved to the clone. This is the
cross-append fact needed by the suffix-chain potential. -/
theorem old_row_correct (v : Fin M) (w : Word) (d : Fin 4)
    (hw : Rep F ls v w) :
    ((∃ j,newNext (emb v) d=some j) ↔ Seen (xs++[c]) (w++[d])) ∧
    ∀ j,newNext (emb v) d=some j → Rep T lt j (w++[d]) := by
  have he := (rep_iff_class H v w).mp hw
  have he' := endpos_append_letter xs c d w (ls v) he
  have hf : Fresh xs c (w++[d]) ↔ Fresh xs c (ls v++[d]) := he' _
  have hold := old v w d hw
  cases hn : oldNext v d with
  | none =>
    have hnot : ¬Seen xs (w++[d]) := by
      intro h
      obtain ⟨j,hj⟩ := hold.1.mpr h
      rw [hn] at hj
      contradiction
    by_cases hfr : Fresh xs c (ls v++[d])
    · have hnew := B.missing_fresh v d hn hfr
      have hfr' := hf.mpr hfr
      constructor
      · exact ⟨fun _ => (seen_append_iff _ _ _).mpr (Or.inr hfr'),fun _ => ⟨cur,hnew⟩⟩
      · intro j hj
        have h := Option.some.inj (hj.symm.trans hnew)
        subst j
        apply (rep_class A H hz hq _ _).mpr
        rw [A.cur_label,current_class]
        exact ⟨hnot,hfr'⟩
    · have hnew := B.missing_other v d hn hfr
      constructor
      · constructor
        · rintro ⟨j,hj⟩
          rw [hnew] at hj
          contradiction
        · intro h
          rcases (seen_append_iff _ _ _).mp h with h|h
          · exact False.elim (hnot h)
          · exact False.elim (hfr (hf.mp h))
      · intro j hj
        rw [hnew] at hj
        contradiction
  | some u =>
    have hrep := hold.2 u hn
    have hseen := hold.1.mp ⟨u,hn⟩
    have hseen' := (seen_append_iff xs c _).mpr (Or.inl hseen)
    -- Establish the result via the exact target class in each branch.
    have finish (j : Fin P) (heq : newNext (emb v) d=some j)
        (hclass : EndposEq (xs++[c]) (w++[d]) (lt j)) :
        ((∃ k,newNext (emb v) d=some k) ↔ Seen (xs++[c]) (w++[d])) ∧
        ∀ k,newNext (emb v) d=some k → Rep T lt k (w++[d]) := by
      refine ⟨⟨fun _ => hseen',fun _ => ⟨j,heq⟩⟩,?_⟩
      intro k hk
      have h := Option.some.inj (hk.symm.trans heq)
      subst k
      exact (rep_class A H hz hq _ _).mpr hclass
    by_cases hu : u=q
    · subst u
      cases hc : cl with
      | none =>
        apply finish (emb q) (B.present_other v d q hn (Or.inr (Or.inl hc)))
        rw [A.old_label]
        exact (direct_class H hz (A.direct hc) _).mpr hrep
      | some j =>
        by_cases hfr : Fresh xs c (ls v++[d])
        · apply finish j (B.present_split v d j hn hc hfr)
          rw [A.clone_label j hc]
          apply (clone_class H hz hq _).mpr
          exact ⟨hrep,hz.max _ hseen (hf.mpr hfr)⟩
        · apply finish (emb q) (B.present_other v d q hn (Or.inr (Or.inr hfr)))
          rw [A.old_label]
          apply (split_old_class H hz hq (A.clone_split j hc) _).mpr
          refine ⟨hrep,?_⟩
          have h := (split_short_iff hz
            (endposEq_trans ((rep_iff_class H q _).mp hrep)
              (endposEq_symm ((rep_iff_class H q z).mp hq)))).mpr
          by_contra hn'
          exact hfr (hf.mp (h (by omega)))
    · apply finish (emb u) (B.present_other v d u hn (Or.inl hu))
      rw [A.old_label]
      exact (other_class H hz hq hu _).mpr hrep

omit B old in
/-- Every represented word of an old state after append was represented
by that same state before append. -/
theorem old_rep_of_new (v : Fin M) (w : Word)
    (hw : Rep T lt (emb v) w) : Rep F ls v w := by
  have he := (rep_class A H hz hq _ _).mp hw
  rw [A.old_label] at he
  exact (rep_iff_class H v w).mpr ((endpos_split_iff xs c w _).mp he).1

omit B old in
/-- Every word represented by a clone belonged to the old split class. -/
theorem clone_rep_of_new (j : Fin P) (hj : cl=some j) (w : Word)
    (hw : Rep T lt j w) : Rep F ls q w := by
  have he := (rep_class A H hz hq _ _).mp hw
  rw [A.clone_label j hj] at he
  exact ((clone_class H hz hq w).mp he).1

omit B old in
/-- Words in the fresh current class have no right extension in the
new text. -/
theorem current_no_extension (w : Word) (d : Fin 4)
    (hw : Rep T lt cur w) : ¬Seen (xs++[c]) (w++[d]) := by
  have he := (rep_class A H hz hq _ _).mp hw
  rw [A.cur_label,current_class] at he
  intro h
  obtain ⟨i,hi⟩ := h
  cases i with
  | zero => simp [EndsAt] at hi
  | succ i =>
    have hlt : i<(xs++[c]).length := by
      have := hi.1
      omega
    have hw' := ((endsAt_snoc_iff _ _ _ _ hlt).mp hi).1
    have hle : i≤xs.length := by simpa using hlt
    exact he.1 ⟨i,(old_end_iff xs c i w hle).mp hw'⟩

/-- Full transition correctness of the new forest follows from the
operational row update laws. -/
theorem new_correct : TransitionCorrect T lt (xs++[c]) newNext := by
  intro v w d hw
  rcases A.cover v with rfl|⟨u,rfl⟩|hj
  · have h := current_no_extension A H hz hq w d hw
    rw [B.current_empty]
    refine ⟨?_,?_⟩
    · simp [h]
    · simp
  · exact old_row_correct A B H hz hq old u w d
      (old_rep_of_new A H hz hq u w hw)
  · rw [B.clone_copy v hj]
    exact old_row_correct A B H hz hq old q w d
      (clone_rep_of_new A H hz hq v hj w hw)

theorem cross_append (u : Fin M) (v : Fin P) (w : Word)
    (hu : Rep F ls u w) (hv : Rep T lt v (w++[c])) :
    newNext (emb u) c=some v := by
  have h := old_row_correct A B H hz hq old u w c hu
  have hseen : Seen (xs++[c]) (w++[c]) :=
    (seen_congr ((rep_class A H hz hq _ _).mp hv)).mpr (new_seen A H hz v)
  obtain ⟨j,hj⟩ := h.1.mpr hseen
  have he := (new_index A H hz hq).state_unique j v _ (h.2 j hj) hv
  rwa [he] at hj

#print axioms old_row_correct
#print axioms new_correct
#print axioms cross_append
end AssemblyP1.CleanSuffixTransitionLayout
