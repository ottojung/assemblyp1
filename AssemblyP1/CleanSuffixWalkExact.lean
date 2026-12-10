import AssemblyP1.CleanSuffixWalkChain

/-!
# Exact trace membership and stop characterization (Milestone 1, #506)

Companion to `AssemblyP1.CleanSuffixWalkTrace` (exact proof-only traces)
and `AssemblyP1.CleanSuffixWalkChain` (traces as maximal chain prefixes).

Proved here, all operational (no semantic assumptions):

* `chainC_mem_iterate` / `iterate_mem_chainC`: with sufficient fuel,
  chain membership is exactly link-iteration reachability;
* `chainC_reaches_root`: with `(S p).len < f`, the bounded chain reaches
  the root;
* `mem_ancestors_iff_mem_chainC`: with sufficient fuel (plus root link),
  the original terminal chain equals the ancestor set;
* `mem_traceC_iff_of_mono`: if the transition test is prefix-monotone
  along the chain (a satisfying state forces all its chain predecessors
  to satisfy), exact trace membership is ancestor-plus-test;
* `mem_redirect_trace_iff_of_contig` / `mem_missing_trace_iff_of_mono`:
  the redirect (`some q`) and missing (`none`) instantiations; the
  redirect version records the first-old-existing-transition start;
* `stopC_first_fail`: with sufficient fuel, either the root was visited
  (trace equals the full chain, stop is the root) or the stop state is
  the first chain failure (chain equals trace plus stop plus rest, the
  original test fails at stop, stop is not rewritten).

The monotonicity / contiguity hypotheses are explicit premises, not
semantic claims.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixWalkExact

open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixWalkTrace
open AssemblyP1.CleanSuffixWalkChain

variable {N : ℕ} [NeZero N]

/-! ## Chain membership is link reachability -/

theorem chainC_mem_iterate (S : Store N) (f : ℕ) (p v : Fin N)
    (hv : v ∈ chainC S f p) : ∃ k, (fun u => (S u).link)^[k] p = v := by
  induction f generalizing p with
  | zero => simp [chainC] at hv
  | succ f ih =>
    by_cases hp : p = 0
    · subst hp
      have hv0 : v = 0 := by simpa [chainC] using hv
      exact ⟨0, by simp [hv0]⟩
    · rw [chainC_succ_of_ne hp] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨0, rfl⟩
      · obtain ⟨k, hk⟩ := ih (S p).link hv
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem chainC_reaches_root (S : Store N) (hd : Descending S)
    (f : ℕ) (p : Fin N) (hfuel : (S p).len < f) :
    (0 : Fin N) ∈ chainC S f p := by
  induction f generalizing p with
  | zero => omega
  | succ f ih =>
    by_cases hp : p = 0
    · subst hp
      simp [chainC]
    · rw [chainC_succ_of_ne hp]
      apply List.mem_cons_of_mem
      apply ih
      have h1 := hd p hp
      omega

theorem iterate_mem_chainC (S : Store N) (hd : Descending S)
    (hroot : (S 0).link = 0) (k : ℕ) (p v : Fin N) (f : ℕ)
    (hfuel : (S p).len < f) (hk : (fun u => (S u).link)^[k] p = v) :
    v ∈ chainC S f p := by
  induction k generalizing p f with
  | zero =>
    simp at hk
    subst hk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hp : p = 0
    · subst hp
      simp [chainC]
    · rw [chainC_succ_of_ne hp]
      exact List.mem_cons_self ..
  | succ k ih =>
    by_cases hp : p = 0
    · subst hp
      have hk0 : (fun u => (S u).link)^[k] (0 : Fin N) = v := by
        have h := hk
        rw [Function.iterate_succ_apply] at h
        rwa [hroot] at h
      exact ih (0 : Fin N) f hfuel hk0
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hk0 : (fun u => (S u).link)^[k] (S p).link = v := by
        have h := hk
        rw [Function.iterate_succ_apply] at h
        exact h
      have hfuel' : ((S (S p).link).len) < f' := by
        have h1 := hd p hp
        omega
      have hmem := ih (S p).link f' hfuel' hk0
      rw [chainC_succ_of_ne hp]
      exact List.mem_cons_of_mem _ hmem

theorem mem_ancestors_iff_mem_chainC (S : Store N) (hd : Descending S)
    (hroot : (S 0).link = 0) (f : ℕ) (last v : Fin N)
    (hfuel : (S last).len < f) :
    v ∈ ancestors S last ↔ v ∈ chainC S f last := by
  rw [mem_ancestors]
  constructor
  · rintro ⟨k, hk⟩
    exact iterate_mem_chainC S hd hroot k last v f hfuel hk
  · intro hv
    exact chainC_mem_iterate S f last v hv

/-! ## TakeWhile membership under prefix monotonicity -/

/-- Every element kept by `takeWhile` satisfies the test. -/
theorem test_of_mem_takeWhile {α : Type} {l : List α} {P : α → Bool}
    {x : α} (hx : x ∈ l.takeWhile P) : P x = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.takeWhile_cons] at hx
    by_cases ha : P a = true
    · rw [ite_eq_left ha] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih hx
    · rw [ite_eq_right ha] at hx
      simp at hx

/-- Kept elements were in the original list. -/
theorem mem_of_mem_takeWhile {α : Type} {l : List α} {P : α → Bool}
    {x : α} (hx : x ∈ l.takeWhile P) : x ∈ l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.takeWhile_cons] at hx
    by_cases ha : P a = true
    · rw [ite_eq_left ha] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hx)
    · rw [ite_eq_right ha] at hx
      simp at hx

/-- Under prefix monotonicity (a satisfying element forces all its list
predecessors to satisfy), `takeWhile` keeps exactly the satisfying
elements. -/
theorem mem_takeWhile_iff_of_prefixClosed {α : Type} {l : List α}
    {P : α → Bool} {x : α}
    (hmono : ∀ s v t, l = s ++ v :: t → P v = true → ∀ u ∈ s, P u = true)
    : x ∈ l.takeWhile P ↔ x ∈ l ∧ P x = true := by
  constructor
  · intro hx
    exact ⟨mem_of_mem_takeWhile hx, test_of_mem_takeWhile hx⟩
  · rintro ⟨hx, htest⟩
    induction l with
    | nil => simp at hx
    | cons a l ih =>
      rw [List.takeWhile_cons]
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [ite_eq_left htest]
        exact List.mem_cons_self ..
      · obtain ⟨s, t, hs⟩ := List.mem_iff_append.mp hx
        have ha : P a = true :=
          hmono (a :: s) x t (by simp [hs]) htest a (List.mem_cons_self ..)
        rw [ite_eq_left ha]
        apply List.mem_cons_of_mem
        exact ih (fun s' v t' hs' ht u hu => hmono (a :: s') v t' (by simp [hs']) ht u (List.mem_cons_of_mem _ hu)) hx

/-! ## Exact trace membership -/

/-- Trace members lie on the chain, satisfy the original test, and sit in
the length interval below the start. -/
theorem mem_traceC_len_interval (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (hd : Descending S) (f : ℕ) (p v : Fin N)
    (hv : v ∈ traceC S t e c f p) :
    v ∈ chainC S f p ∧ (S v).next c = e ∧ (S v).len ≤ (S p).len := by
  rw [traceC_eq_takeWhile_chainC S t e c hd f p] at hv
  exact ⟨mem_of_mem_takeWhile hv, by simpa using test_of_mem_takeWhile hv,
    trace_length_le S t e c f p v hd
      (by rwa [traceC_eq_takeWhile_chainC S t e c hd f p])⟩

/-- **Exact trace membership.**  Under prefix monotonicity of the test
along the chain, the trace is exactly the set of chain states satisfying
the original test. -/
theorem mem_traceC_iff_of_mono (S : Store N) (t : Fin N)
    (e : Option (Fin N)) (c : Fin 4) (hd : Descending S) (f : ℕ) (p v : Fin N)
    (hmono : ∀ s w t_, chainC S f p = s ++ w :: t_ → (S w).next c = e →
      ∀ u ∈ s, (S u).next c = e) :
    v ∈ traceC S t e c f p ↔ v ∈ chainC S f p ∧ (S v).next c = e := by
  rw [traceC_eq_takeWhile_chainC S t e c hd f p]
  rw [mem_takeWhile_iff_of_prefixClosed (l := chainC S f p)
    (P := fun w => decide ((S w).next c = e))
    (fun s w t_ hs hw u hu => by
      have h := hmono s w t_ hs (by simpa using hw) u hu
      simpa using h)]
  constructor
  · rintro ⟨hx, htest⟩
    exact ⟨hx, by simpa using htest⟩
  · rintro ⟨hx, htest⟩
    exact ⟨hx, by simp [htest]⟩

/-- Missing-transition walk: same characterization with `none`. -/
theorem mem_missing_trace_iff_of_mono (S : Store N) (cur : Fin N) (c : Fin 4)
    (hd : Descending S) (f : ℕ) (p v : Fin N)
    (hmono : ∀ s w t_, chainC S f p = s ++ w :: t_ → (S w).next c = none →
      ∀ u ∈ s, (S u).next c = none) :
    v ∈ traceC S cur none c f p ↔ v ∈ chainC S f p ∧ (S v).next c = none :=
  mem_traceC_iff_of_mono S cur none c hd f p v hmono

/-- Redirect walk: the `q`-test is contiguous down the chain from the
first old existing transition `p`.  Then `p` itself is rewritten, and
trace membership is chain-plus-test. -/
theorem mem_redirect_trace_iff_of_contig (S : Store N) (clone q : Fin N)
    (c : Fin 4) (hd : Descending S) (f : ℕ) (p : Fin N)
    (hfuel : (S p).len < f)
    (hfirst : (S p).next c = some q)
    (hcontig : ∀ s w t_, chainC S f p = s ++ w :: t_ →
      (S w).next c = some q → ∀ u ∈ s, (S u).next c = some q) :
    p ∈ traceC S clone (some q) c f p ∧
      (∀ v, v ∈ traceC S clone (some q) c f p ↔
        v ∈ chainC S f p ∧ (S v).next c = some q) := by
  have hmem_chain : p ∈ chainC S f p := by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hp : p = 0
    · subst hp
      simp [chainC]
    · rw [chainC_succ_of_ne hp]
      exact List.mem_cons_self ..
  refine ⟨(mem_traceC_iff_of_mono S clone (some q) c hd f p p hcontig).mpr
    ⟨hmem_chain, hfirst⟩,
    fun v => mem_traceC_iff_of_mono S clone (some q) c hd f p v hcontig⟩

/-! ## Stop state is the first chain failure -/

/-- **Stop-state characterization.**  With sufficient fuel, either the
root was visited (the trace is the whole chain and the stop is the
root), or the stop state is the first chain state failing the original
test: the chain is the trace followed by the stop state, the original
test fails there, and the stop state was not rewritten.  The second
case covers both a failed interior stop and a failed root. -/
theorem stopC_first_fail (S : Store N) (t : Fin N) (e : Option (Fin N))
    (c : Fin 4) (hd : Descending S) (hroot : (S 0).link = 0)
    (f : ℕ) (p : Fin N) :
    (S p).len < f →
      (traceC S t e c f p = chainC S f p ∧ stopC S t e c f p = 0 ∧
        (S 0).next c = e ∧ (0 : Fin N) ∈ traceC S t e c f p)
      ∨ (∃ rest, chainC S f p = traceC S t e c f p ++ stopC S t e c f p :: rest ∧
          (S (stopC S t e c f p)).next c ≠ e ∧
          stopC S t e c f p ∉ traceC S t e c f p) := by
  induction f generalizing S p with
  | zero =>
    intro hfuel
    omega
  | succ f ih =>
    intro hfuel
    by_cases ht : (S p).next c = e
    · by_cases hp : p = 0
      · subst hp
        refine Or.inl ⟨?_, ?_, ht, ?_⟩
        · simp [traceC, chainC, ht]
        · simp [stopC, runC, ht]
        · simp [traceC, ht]
      · have hd' : Descending (setTrans S p c t) :=
          descending_setTrans S p t c hd
        have hroot' : ((setTrans S p c t) 0).link = 0 := by
          rw [setTrans_link]
          exact hroot
        have hfuel' : ((setTrans S p c t) (S p).link).len < f := by
          rw [setTrans_len]
          have h1 := hd p hp
          omega
        have hrec := ih (setTrans S p c t) hd' hroot' (S p).link hfuel'
        have htr : traceC S t e c (f + 1) p =
            p :: traceC (setTrans S p c t) t e c f (S p).link := by
          simp [traceC, ht, hp]
        have hstop : stopC S t e c (f + 1) p =
            stopC (setTrans S p c t) t e c f (S p).link := by
          simp [stopC, runC, ht, hp]
        have hchain : chainC S (f + 1) p =
            p :: chainC (setTrans S p c t) f (S p).link := by
          rw [chainC_succ_of_ne hp, chainC_setTrans]
        rcases hrec with ⟨heq, hstop0, htest0, hmem0⟩ | ⟨rest, heq, hfail, hnot⟩
        · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
          · rw [htr, hchain, heq]
          · rw [hstop, hstop0]
          · have h0 := htest0
            rw [setTrans_next_other _ _ _ _ _ _
              (fun h => hp (Prod.mk.inj h).1.symm)] at h0
            exact h0
          · rw [htr]
            exact List.mem_cons_of_mem _ hmem0
        · refine Or.inr ⟨rest, ?_, ?_, ?_⟩
          · simp only [htr, hchain, hstop, heq, List.cons_append]
          · rw [hstop]
            have hmem' : stopC (setTrans S p c t) t e c f (S p).link ∈
                chainC (setTrans S p c t) f (S p).link := by
              rw [heq]
              simp
            have hne : stopC (setTrans S p c t) t e c f (S p).link ≠ p := by
              intro he
              rw [he] at hmem'
              rw [chainC_setTrans] at hmem'
              exact not_mem_chainC_link S hd f p hp hmem'
            have h0 := hfail
            rwa [setTrans_next_other _ _ _ _ _ _
              (fun h => hne (Prod.mk.inj h).1)] at h0
          · rw [hstop, htr]
            intro hmem
            have hne : stopC (setTrans S p c t) t e c f (S p).link ≠ p := by
              intro he
              have hmem' : stopC (setTrans S p c t) t e c f (S p).link ∈
                  chainC (setTrans S p c t) f (S p).link := by
                rw [heq]
                simp
              rw [he] at hmem'
              rw [chainC_setTrans] at hmem'
              exact not_mem_chainC_link S hd f p hp hmem'
            rcases List.mem_cons.mp hmem with h | h
            · exact hne h
            · exact hnot h
    · by_cases hp : p = 0
      · subst hp
        have htr : traceC S t e c (f + 1) 0 = [] := by simp [traceC, ht]
        have hstop : stopC S t e c (f + 1) 0 = 0 := by simp [stopC, runC, ht]
        refine Or.inr ⟨[], ?_, ?_, ?_⟩
        · simp [htr, hstop, chainC_succ_of_eq rfl]
        · rw [hstop]
          exact ht
        · rw [hstop, htr]
          simp
      · have htr : traceC S t e c (f + 1) p = [] := by simp [traceC, ht]
        have hstop : stopC S t e c (f + 1) p = p := by simp [stopC, runC, ht]
        refine Or.inr ⟨chainC S f (S p).link, ?_, ?_, ?_⟩
        · simp [htr, hstop, chainC_succ_of_ne hp]
        · rw [hstop]
          exact ht
        · rw [hstop, htr]
          simp

#print axioms chainC_mem_iterate
#print axioms chainC_reaches_root
#print axioms iterate_mem_chainC
#print axioms mem_ancestors_iff_mem_chainC
#print axioms mem_traceC_len_interval
#print axioms mem_traceC_iff_of_mono
#print axioms mem_missing_trace_iff_of_mono
#print axioms mem_redirect_trace_iff_of_contig
#print axioms stopC_first_fail

end AssemblyP1.CleanSuffixWalkExact
