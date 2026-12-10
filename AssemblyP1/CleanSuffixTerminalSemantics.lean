import AssemblyP1.CleanSuffixAppendCompose

/-! Semantic characterizations of the old terminal chain. These lemmas
turn the maximal operational trace proofs into exact update conditions. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixTerminalSemantics
open CleanSuffixEndpos CleanSuffixPotential CleanSuffixClassSplit
open CleanSuffixStopSemantics CleanSuffixClassCoverage CleanSuffixLinkThreshold
open CleanSuffixPartitionTransport CleanSuffixTransitionLayout
variable {M : ℕ} {F : LinkForest M} {ls : Fin M → Word} {xs : Word}
variable {next : Fin M → Fin 4 → Option (Fin M)}

theorem terminal_iff_suffix (H : CompleteClasses F ls xs)
    (last v : Fin M) (hlast : ls last=xs) :
    F.Ancestor v last ↔ ls v <:+ xs := by
  constructor
  · intro h
    rw [←hlast]
    exact longest_ancestor_suffix H.index h
  · intro h
    have hr : Rep F ls last (xs.take xs.length) := by
      rw [List.take_length,←hlast]
      exact rep_longest F ls H.index last
    have ht := threshold_rep H.index hr h.length_le (le_refl xs.length)
    rw [List.take_length,←(List.suffix_iff_eq_drop.mp h)] at ht
    have he := H.index.state_unique v _ _ (rep_longest F ls H.index v) ht
    rw [he]
    apply F.threshold_ancestor
    rw [←H.index.longest_length,hlast]
    exact h.length_le

theorem terminal_iff_end (H : CompleteClasses F ls xs)
    (last v : Fin M) (hlast : ls last=xs) :
    F.Ancestor v last ↔ EndsAt xs xs.length (ls v) := by
  rw [terminal_iff_suffix H last v hlast]
  unfold EndsAt
  simp only [List.take_length,le_refl,true_and]
  constructor <;> rintro ⟨p,hp⟩ <;> exact ⟨p,hp.symm⟩

theorem fresh_iff_terminal (H : CompleteClasses F ls xs)
    (last v : Fin M) (hlast : ls last=xs) (c d : Fin 4) :
    Fresh xs c (ls v++[d]) ↔ F.Ancestor v last ∧ c=d := by
  rw [fresh_snoc_iff,←terminal_iff_end H last v hlast]

theorem next_exists_iff (H : CompleteClasses F ls xs)
    (h : TransitionCorrect F ls xs next) (v : Fin M) (c : Fin 4) :
    (∃ j,next v c=some j) ↔ Seen xs (ls v++[c]) :=
  (h v (ls v) c (rep_longest F ls H.index v)).1

theorem next_target_rep (H : CompleteClasses F ls xs)
    (h : TransitionCorrect F ls xs next) (v j : Fin M) (c : Fin 4)
    (hn : next v c=some j) :
    Rep F ls j (ls v++[c]) :=
  (h v (ls v) c (rep_longest F ls H.index v)).2 j hn

theorem next_none_iff (H : CompleteClasses F ls xs)
    (h : TransitionCorrect F ls xs next) (v : Fin M) (c : Fin 4) :
    next v c=none ↔ ¬Seen xs (ls v++[c]) := by
  rw [←next_exists_iff H h v c]
  cases hn : next v c <;> simp

/-- Presence of a transition is downward closed on a suffix chain. -/
theorem next_exists_ancestor (H : CompleteClasses F ls xs)
    (h : TransitionCorrect F ls xs next) {u v : Fin M}
    (ha : F.Ancestor u v) (c : Fin 4)
    (hv : ∃ j,next v c=some j) :
    ∃ j,next u c=some j := by
  apply (next_exists_iff H h u c).mpr
  exact seen_suffix ((next_exists_iff H h v c).mp hv)
    (suffix_snoc c (longest_ancestor_suffix H.index ha))

/-- Equivalently, missing transitions form an initial chain segment. -/
theorem next_none_upward (H : CompleteClasses F ls xs)
    (h : TransitionCorrect F ls xs next) {u v : Fin M}
    (ha : F.Ancestor u v) (c : Fin 4) (hu : next u c=none) :
    next v c=none := by
  apply (next_none_iff H h v c).mpr
  intro hv
  exact (next_none_iff H h u c).mp hu
    (seen_suffix hv (suffix_snoc c (longest_ancestor_suffix H.index ha)))

/-- Transitions to a fixed old state form an interval along the chain.
This is the semantic precondition of the maximal redirect walk. -/
theorem next_target_between (H : CompleteClasses F ls xs)
    (h : TransitionCorrect F ls xs next) {u p v j : Fin M}
    (hup : F.Ancestor u p) (hpv : F.Ancestor p v) (c : Fin 4)
    (hu : next u c=some j) (hv : next v c=some j) :
    next p c=some j := by
  have hrU := next_target_rep H h u j c hu
  have hrV := next_target_rep H h v j c hv
  have he := endposEq_trans ((rep_iff_class H j _).mp hrU)
    (endposEq_symm ((rep_iff_class H j _).mp hrV))
  have hp := transition_interval c
    (longest_ancestor_suffix H.index hup)
    (longest_ancestor_suffix H.index hpv) he
  obtain ⟨k,hk⟩ := next_exists_ancestor H h hpv c ⟨j,hv⟩
  have hrP := next_target_rep H h p k c hk
  have hjk : j=k := H.index.state_unique j k _
    ((rep_iff_class H j _).mpr
      (endposEq_trans (endposEq_symm hp) ((rep_iff_class H j _).mp hrU))) hrP
  rwa [←hjk] at hk

theorem above_by_length (F : LinkForest M) {last u v : Fin M}
    (hu : F.Ancestor u last) (hv : F.Ancestor v last)
    (hlen : F.len u≤F.len v) : F.Ancestor u v := by
  rcases F.ancestor_total hu hv with h|h
  · exact h
  · by_cases he : u=v
    · rw [he]
      exact F.ancestor_refl _
    · have hl := F.ancestor_len_lt h (Ne.symm he)
      omega

#print axioms terminal_iff_suffix
#print axioms fresh_iff_terminal
#print axioms next_none_upward
#print axioms next_target_between
#print axioms above_by_length
end AssemblyP1.CleanSuffixTerminalSemantics
