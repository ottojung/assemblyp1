import AssemblyP1.CleanSuffixWalkTrace

/-!
# The update walks as maximal suffix-chain prefixes (Milestone 1, #506)

Companion to `AssemblyP1.CleanSuffixWalkTrace` (exact proof-only traces of the
missing-transition and clone-redirection walks).

`chainC S f p` is the suffix-link chain of `p` truncated at fuel `f` and
stopped at the root.  The main theorem

* `traceC_eq_takeWhile_chainC`: the exact trace of either transition-update
  walk is the maximal contiguous prefix of the *original* suffix-link chain
  whose states satisfy the walk's transition test `next c = expected`.

Consequences:

* `traceC_prefix_chainC`: the trace is a prefix of that chain;
* `traceC_eq_of_first_fail`: the trace is exactly the segment before the
  first chain state that fails the test (maximality);
* `mem_traceC_of_chain_before`: every qualifying state whose predecessors on
  the chain all qualify is in the trace (no qualifying state is skipped);
* `runC_next_of_chain_before`: consequently every such state is retargeted by
  the walk (`next c = some target`), while `runC_next_not_mem` records that
  states outside the trace keep their original transition.

For the stop state:

* `stopC_mem_chainC`: the stop state lies on the original suffix-link chain;
* `runC_stop_test`: with sufficient fuel, a non-root stop state fails the
  walk's test in the *original* store -- the stopping condition is the
  original transition, not one written earlier on the walk;
* `walkC_stop_test` / `redirectC_stop_test`: the two concrete walks;
* `runC_stop_next`: a non-root stop state is never rewritten.

The end-position interpretation and the semantic append induction are not
touched here; this module only refines the operational traces.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixWalkChain

open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixWalkTrace

variable {N : ℕ} [NeZero N]

/-! ## List helpers -/

theorem takeWhile_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.takeWhile p = l.takeWhile q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons, List.takeWhile_cons]
    have ha : p a = q a := h a (List.mem_cons_self ..)
    by_cases hp : q a = true
    · have hp' : p a = true := by rw [ha]; exact hp
      rw [ite_eq_left hp', ite_eq_left hp]
      congr 1
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    · have hp' : ¬ p a = true := by rw [ha]; exact hp
      rw [ite_eq_right hp', ite_eq_right hp]

theorem takeWhile_eq_self_of_all {α : Type} {l : List α} {p : α → Bool}
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons, ite_eq_left (h a (List.mem_cons_self ..))]
    congr 1
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-! ## The bounded suffix-link chain -/

/-- The suffix-link chain of `p`, truncated at fuel `f`, stopping at the
root (which is included when reached). -/
def chainC (S : Store N) : ℕ → Fin N → List (Fin N)
  | 0, _ => []
  | f + 1, p => if p = 0 then [p] else p :: chainC S f (S p).link

theorem chainC_zero (S : Store N) (p : Fin N) : chainC S 0 p = [] := rfl

theorem chainC_succ_of_ne {S : Store N} {p : Fin N} (hp : p ≠ 0) (f : ℕ) :
    chainC S (f + 1) p = p :: chainC S f (S p).link := by
  simp only [chainC, ite_eq_right hp]

theorem chainC_succ_of_eq {S : Store N} {p : Fin N} (hp : p = 0) (f : ℕ) :
    chainC S (f + 1) p = [p] := by
  subst hp
  rfl

/-- The chain only reads suffix links, so a transition write leaves it
unchanged. -/
theorem chainC_setTrans (S : Store N) (p t : Fin N) (c : Fin 4) (f : ℕ)
    (q : Fin N) : chainC (setTrans S p c t) f q = chainC S f q := by
  induction f generalizing q with
  | zero => rfl
  | succ f ih =>
    by_cases hq : q = 0
    · subst hq
      rw [chainC_succ_of_eq rfl, chainC_succ_of_eq rfl]
    · rw [chainC_succ_of_ne hq, chainC_succ_of_ne hq, setTrans_link, ih]

theorem chainC_length_le (S : Store N) (f : ℕ) (p : Fin N) :
    (chainC S f p).length ≤ f := by
  induction f generalizing p with
  | zero => simp [chainC]
  | succ f ih =>
    by_cases hp : p = 0
    · subst hp
      rw [chainC_succ_of_eq rfl]
      simp
    · rw [chainC_succ_of_ne hp]
      simpa using ih (S p).link

/-- Lengths never increase along the chain. -/
theorem chainC_len_le (S : Store N) (hd : Descending S) (f : ℕ) (p v : Fin N)
    (hv : v ∈ chainC S f p) : (S v).len ≤ (S p).len := by
  induction f generalizing p with
  | zero => simp [chainC] at hv
  | succ f ih =>
    by_cases hp : p = 0
    · subst hp
      have hv0 : v = 0 := by simpa [chainC] using hv
      subst hv0
      exact le_rfl
    · rw [chainC_succ_of_ne hp] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact le_rfl
      · exact (ih (S p).link hv).trans (hd p hp).le

/-- On a descending store every state after the first link is strictly
shorter than the start. -/
theorem chainC_len_lt_of_mem_link (S : Store N) (hd : Descending S) (f : ℕ)
    (p v : Fin N) (hp : p ≠ 0) (hv : v ∈ chainC S f (S p).link) :
    (S v).len < (S p).len :=
  (chainC_len_le S hd f (S p).link v hv).trans_lt (hd p hp)

/-- A non-root state does not occur on its own link chain. -/
theorem not_mem_chainC_link (S : Store N) (hd : Descending S) (f : ℕ)
    (p : Fin N) (hp : p ≠ 0) : p ∉ chainC S f (S p).link := by
  intro hv
  exact lt_irrefl _ (chainC_len_lt_of_mem_link S hd f p p hp hv)

/-! ## Exact trace as the maximal chain prefix -/

/-- After a transition write at `p`, the chain test agrees with the original
test on the chain below `p`. -/
theorem takeWhile_chainC_setTrans (S : Store N) (hd : Descending S)
    (p t : Fin N) (c : Fin 4) (e : Option (Fin N)) (f : ℕ) (hp : p ≠ 0) :
    (chainC (setTrans S p c t) f (S p).link).takeWhile
        (fun v => decide (((setTrans S p c t) v).next c = e)) =
      (chainC S f (S p).link).takeWhile
        (fun v => decide ((S v).next c = e)) := by
  rw [chainC_setTrans]
  apply takeWhile_congr
  intro v hv
  have hvp : v ≠ p := fun he =>
    not_mem_chainC_link S hd f p hp (he ▸ hv)
  rw [setTrans_next_other _ _ _ _ _ _ (fun h => hvp (Prod.mk.inj h).1)]

/-- **Exact trace.**  The trace of the walk from `p` is the maximal
contiguous prefix of the original suffix-link chain whose states satisfy
the transition test. -/
theorem traceC_eq_takeWhile_chainC (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (hd : Descending S) :
    ∀ (f : ℕ) (p : Fin N),
      traceC S t e c f p =
        (chainC S f p).takeWhile (fun v => decide ((S v).next c = e)) := by
  intro f p
  induction f generalizing S p with
  | zero =>
    rfl
  | succ f ih =>
    by_cases hp : p = 0
    · subst hp
      by_cases ht : (S 0).next c = e
      · simp [traceC, chainC, ht]
      · simp [traceC, chainC, ht]
    · rw [chainC_succ_of_ne hp]
      simp only [traceC]
      rw [ite_eq_right hp]
      by_cases ht : (S p).next c = e
      · rw [ite_eq_left ht, List.takeWhile_cons]
        simp only [ht, decide_true, ite_true]
        congr 1
        rw [ih (setTrans S p c t) (descending_setTrans S p t c hd) (S p).link]
        exact takeWhile_chainC_setTrans S hd p t c e f hp
      · rw [ite_eq_right ht, List.takeWhile_cons]
        simp [ht]

/-- The trace is a prefix of the original chain. -/
theorem traceC_prefix_chainC (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (hd : Descending S) (f : ℕ) (p : Fin N) :
    traceC S t e c f p <+: chainC S f p := by
  rw [traceC_eq_takeWhile_chainC S t e c hd f p]
  exact List.takeWhile_prefix _

/-- **Maximality.**  Before the first chain state that fails the test, the
trace is exactly the qualifying segment. -/
theorem traceC_eq_of_first_fail (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (hd : Descending S) (f : ℕ) (p v : Fin N)
    (l₁ l₂ : List (Fin N)) (hchain : chainC S f p = l₁ ++ v :: l₂)
    (hall : ∀ u ∈ l₁, (S u).next c = e) (hv : (S v).next c ≠ e) :
    traceC S t e c f p = l₁ := by
  rw [traceC_eq_takeWhile_chainC S t e c hd f p, hchain, List.takeWhile_append]
  have h₁ : l₁.takeWhile (fun u => decide ((S u).next c = e)) = l₁ :=
    takeWhile_eq_self_of_all fun u hu => by simp [hall u hu]
  have h₂ : (v :: l₂).takeWhile (fun u => decide ((S u).next c = e)) = [] := by
    rw [List.takeWhile_cons]
    simp [hv]
  rw [h₁, h₂]
  simp

/-- **No qualifying state is skipped.**  A chain state is in the trace as
soon as all its chain predecessors and itself satisfy the test. -/
theorem mem_traceC_of_chain_before (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (hd : Descending S) (f : ℕ) (p v : Fin N)
    (l₁ l₂ : List (Fin N)) (hchain : chainC S f p = l₁ ++ v :: l₂)
    (hall : ∀ u ∈ l₁, (S u).next c = e) (hv : (S v).next c = e) :
    v ∈ traceC S t e c f p := by
  rw [traceC_eq_takeWhile_chainC S t e c hd f p, hchain, List.takeWhile_append]
  have h₁ : l₁.takeWhile (fun u => decide ((S u).next c = e)) = l₁ :=
    takeWhile_eq_self_of_all fun u hu => by simp [hall u hu]
  rw [h₁]
  rw [ite_eq_left rfl]
  rw [List.takeWhile_cons, ite_eq_left (by simp [hv])]
  simp

/-- Every qualifying chain state with qualifying predecessors is retargeted
by the walk. -/
theorem runC_next_of_chain_before (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (hd : Descending S) (f : ℕ) (p v : Fin N)
    (l₁ l₂ : List (Fin N)) (hchain : chainC S f p = l₁ ++ v :: l₂)
    (hall : ∀ u ∈ l₁, (S u).next c = e) (hv : (S v).next c = e) :
    ((runC S t e c f p).1 v).next c = some t := by
  rw [runC_next]
  simp [mem_traceC_of_chain_before S t e c hd f p v l₁ l₂ hchain hall hv]

/-- States outside the trace keep their original transition. -/
theorem runC_next_not_mem (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (f : ℕ) (p v : Fin N) (hv : v ∉ traceC S t e c f p) :
    ((runC S t e c f p).1 v).next c = (S v).next c := by
  rw [runC_next]
  simp [hv]

/-! ## The stop state -/

/-- The state at which the walk stops. -/
def stopC (S : Store N) (t : Fin N) (e : Option (Fin N)) (c : Fin 4)
    (f : ℕ) (p : Fin N) : Fin N :=
  (runC S t e c f p).2.1

/-- The stop state lies on the original suffix-link chain. -/
theorem stopC_mem_chainC (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (f : ℕ) (p : Fin N) :
    stopC S t e c f p ∈ chainC S (f + 1) p := by
  induction f generalizing S p with
  | zero =>
    by_cases hp : p = 0
    · simp [stopC, runC, chainC, hp]
    · simp [stopC, runC, chainC, hp]
  | succ f ih =>
    by_cases ht : (S p).next c = e
    · by_cases hp : p = 0
      · subst hp
        simp [stopC, runC, chainC, ht]
      · have hr : stopC S t e c (f + 1) p =
            stopC (setTrans S p c t) t e c f (S p).link := by
          simp [stopC, runC, ht, hp]
        rw [hr, chainC_succ_of_ne hp]
        refine List.mem_cons_of_mem _ ?_
        have hmem := ih (setTrans S p c t) (S p).link
        rwa [chainC_setTrans] at hmem
    · have hr : stopC S t e c (f + 1) p = p := by
        simp [stopC, runC, ht]
      rw [hr]
      by_cases hp : p = 0
      · subst hp
        simp [chainC]
      · rw [chainC_succ_of_ne hp]
        exact List.mem_cons_self ..

/-- **Original stop test.**  With enough fuel the walk stops either at the
root or at a state whose transition in the *original* store fails the
walk's test. -/
theorem runC_stop_test (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (hd : Descending S) (f : ℕ) (p : Fin N)
    (hfuel : (S p).len < f) :
    (runC S t e c f p).2.1 = 0 ∨ (S (runC S t e c f p).2.1).next c ≠ e := by
  induction f generalizing S p with
  | zero =>
    omega
  | succ f ih =>
    by_cases ht : (S p).next c = e
    · by_cases hp : p = 0
      · subst hp
        simp [runC, ht]
      · have hd' : Descending (setTrans S p c t) := descending_setTrans S p t c hd
        have hfuel' : ((setTrans S p c t) (S p).link).len < f := by
          rw [setTrans_len]
          have h1 := hd p hp
          omega
        have hrec := ih (setTrans S p c t) hd' (S p).link hfuel'
        have hgoal : (runC S t e c (f + 1) p).2.1 =
            (runC (setTrans S p c t) t e c f (S p).link).2.1 := by
          simp [runC, ht, hp]
        rw [hgoal]
        by_cases h0 :
            (runC (setTrans S p c t) t e c f (S p).link).2.1 = 0
        · exact Or.inl h0
        · have hmem :
              (runC (setTrans S p c t) t e c f (S p).link).2.1 ∈
                chainC S (f + 1) (S p).link := by
            have := stopC_mem_chainC (setTrans S p c t) t e c f (S p).link
            simpa only [stopC, chainC_setTrans] using this
          have hne :
              (runC (setTrans S p c t) t e c f (S p).link).2.1 ≠ p := by
            intro he
            rw [he] at hmem
            exact not_mem_chainC_link S hd (f + 1) p hp hmem
          have htest :
              ((setTrans S p c t)
                (runC (setTrans S p c t) t e c f (S p).link).2.1).next c =
              (S (runC (setTrans S p c t) t e c f (S p).link).2.1).next c :=
            setTrans_next_other _ _ _ _ _ _ (fun h => hne (Prod.mk.inj h).1)
          rw [← htest]
          rcases hrec with h | h
          · exact absurd h h0
          · exact Or.inr h
    · have hstop : (runC S t e c (f + 1) p).2.1 = p := by
        simp [runC, ht]
      rw [hstop]
      exact Or.inr ht

/-- The missing-transition walk stops at the root or at a state with an
existing `c`-transition in the original store. -/
theorem walkC_stop_test (S : Store N) (cur : Fin N) (c : Fin 4)
    (hd : Descending S) (f : ℕ) (p : Fin N) (hfuel : (S p).len < f) :
    (walkC S cur c f p).2.1 = 0 ∨
      ∃ q, (S (walkC S cur c f p).2.1).next c = some q := by
  have h := runC_stop_test S cur none c hd f p hfuel
  rw [runC_walk] at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Option.ne_none_iff_exists'.mp h)

/-- The clone-redirection walk stops at the root or at a state whose
original `c`-transition no longer points to `q`. -/
theorem redirectC_stop_test (S : Store N) (clone q : Fin N) (c : Fin 4)
    (hd : Descending S) (f : ℕ) (p : Fin N) (hfuel : (S p).len < f) :
    (redirectC S clone q c f p).2.1 = 0 ∨
      (S (redirectC S clone q c f p).2.1).next c ≠ some q := by
  have h := runC_stop_test S clone (some q) c hd f p hfuel
  rwa [runC_redirect] at h

/-- A non-root stop state is never rewritten: its transition is still the
original one. -/
theorem runC_stop_next (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (hd : Descending S) (f : ℕ) (p : Fin N)
    (hfuel : (S p).len < f)
    (h : (runC S t e c f p).2.1 ≠ 0) :
    ((runC S t e c f p).1 (runC S t e c f p).2.1).next c =
      (S (runC S t e c f p).2.1).next c := by
  have htest := runC_stop_test S t e c hd f p hfuel
  rcases htest with h0 | htest
  · exact absurd h0 h
  have hnot : (runC S t e c f p).2.1 ∉ traceC S t e c f p := by
    intro hmem
    exact htest (trace_original_test S t e c f p _ hd hmem)
  rw [runC_next]
  simp [hnot]

#print axioms takeWhile_congr
#print axioms takeWhile_eq_self_of_all
#print axioms chainC_setTrans
#print axioms chainC_len_le
#print axioms chainC_len_lt_of_mem_link
#print axioms not_mem_chainC_link
#print axioms takeWhile_chainC_setTrans
#print axioms traceC_eq_takeWhile_chainC
#print axioms traceC_prefix_chainC
#print axioms traceC_eq_of_first_fail
#print axioms mem_traceC_of_chain_before
#print axioms runC_next_of_chain_before
#print axioms runC_next_not_mem
#print axioms stopC_mem_chainC
#print axioms runC_stop_test
#print axioms walkC_stop_test
#print axioms redirectC_stop_test
#print axioms runC_stop_next

end AssemblyP1.CleanSuffixWalkChain
