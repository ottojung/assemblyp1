import AssemblyP1.CleanSuffixWalkTrace
import AssemblyP1.CleanSuffixWalkChain
import AssemblyP1.CleanSuffixExtend
import AssemblyP1.CleanSuffixStep

/-!
# Actual cross-append transition update rule (Milestone 1, #506)

Concrete operational counterpart to the generic row laws in selection's
`CleanSuffixTransitionLayout` (selection `f0ba60d` `CleanSuffixAppendLayout`
gives the state layout; the owner proves the generic semantic inference
from update rules of the shape proved here).

No live forests, longest labellings, endpos classes, `Semantic` or
`StrongInv` appear here.  Everything is about the actual function stores:

* the missing-transition walk retargets exactly its trace to `cur`;
* the clone-redirection walk retargets exactly its trace to `clone`;
* a trace state satisfies its walk's transition test in the *original*
  store and lies on the walk's suffix-link chain (hence on the terminal
  chain), by the lower worker's maximal-trace lemmas
  (`traceC_eq_takeWhile_chainC`, `mem_traceC_of_chain_before`,
  `runC_next_of_chain_before`, `runC_next_not_mem`);
* states outside the trace keep their original transition;
* the fresh `cur` row is empty after `push` and stays empty through both
  walks (it is too long to lie on either chain);
* `cloneState` copies the old `q` row, and the redirect preserves the
  clone row (the clone is too long to lie on the redirect chain).

The final `extendFinish` link step only uses `setLink`, which never changes
transitions (`setLink_next`).
-/

set_option autoImplicit false

namespace AssemblyP1.CleanSuffixTransitionUpdate

open AssemblyP1.CleanSuffixAutomaton
open AssemblyP1.CleanSuffixExtend
open AssemblyP1.CleanSuffixStep
open AssemblyP1.CleanSuffixWalkTrace
open AssemblyP1.CleanSuffixWalkChain

variable {N : ℕ} [NeZero N]

/-! ## Walk frame rules: update iff trace membership and letter equality -/

/-- Missing-transition walk: update iff the source is in the walk trace and
the letter is `c`; otherwise the transition is unchanged. -/
theorem walkC_next_update (S₀ : Store N) (cur : Fin N) (c : Fin 4)
    (wf : ℕ) (last v : Fin N) (d : Fin 4) :
    ((walkC S₀ cur c wf last).1 v).next d =
      if v ∈ traceC S₀ cur none c wf last ∧ d = c then some cur
        else (S₀ v).next d := by
  have h := runC_next S₀ cur none c d wf last v
  rwa [runC_walk] at h

/-- Clone-redirection walk: update iff the source is in the redirect trace
and the letter is `c`; otherwise unchanged. -/
theorem redirectC_next_update (S₂ : Store N) (clone q : Fin N) (c : Fin 4)
    (rf : ℕ) (pstop v : Fin N) (d : Fin 4) :
    ((redirectC S₂ clone q c rf pstop).1 v).next d =
      if v ∈ traceC S₂ clone (some q) c rf pstop ∧ d = c then some clone
        else (S₂ v).next d := by
  have h := runC_next S₂ clone (some q) c d rf pstop v
  rwa [runC_redirect] at h

/-- States outside the missing-transition trace keep their transition. -/
theorem walkC_next_not_mem (S₀ : Store N) (cur : Fin N) (c : Fin 4)
    (wf : ℕ) (last v : Fin N) (d : Fin 4)
    (hv : v ∉ traceC S₀ cur none c wf last) :
    ((walkC S₀ cur c wf last).1 v).next d = (S₀ v).next d := by
  rw [walkC_next_update]
  simp only [hv, false_and, ite_false]

/-- States outside the redirect trace keep their transition. -/
theorem redirectC_next_not_mem (S₂ : Store N) (clone q : Fin N) (c : Fin 4)
    (rf : ℕ) (pstop v : Fin N) (d : Fin 4)
    (hv : v ∉ traceC S₂ clone (some q) c rf pstop) :
    ((redirectC S₂ clone q c rf pstop).1 v).next d = (S₂ v).next d := by
  rw [redirectC_next_update]
  simp only [hv, false_and, ite_false]

/-! ## Trace states satisfy the original test and lie on the chain -/

/-- A missing-walk trace state has no `c`-transition in the original store. -/
theorem walk_trace_original_none (S₀ : Store N) (cur : Fin N) (c : Fin 4)
    (wf : ℕ) (last v : Fin N) (hd : Descending S₀)
    (hv : v ∈ traceC S₀ cur none c wf last) :
    (S₀ v).next c = none :=
  trace_original_test S₀ cur none c wf last v hd hv

/-- A redirect-trace state points to `q` in the original store. -/
theorem redirect_trace_original_some (S₂ : Store N) (clone q : Fin N) (c : Fin 4)
    (rf : ℕ) (pstop v : Fin N) (hd : Descending S₂)
    (hv : v ∈ traceC S₂ clone (some q) c rf pstop) :
    (S₂ v).next c = some q :=
  trace_original_test S₂ clone (some q) c rf pstop v hd hv

/-- A missing-walk trace state lies on the walk's suffix-link chain. -/
theorem walk_trace_mem_chain (S₀ : Store N) (cur : Fin N) (c : Fin 4)
    (wf : ℕ) (last v : Fin N) (hd : Descending S₀)
    (hv : v ∈ traceC S₀ cur none c wf last) :
    v ∈ chainC S₀ wf last :=
  List.IsPrefix.mem hv (traceC_prefix_chainC S₀ cur none c hd wf last)

/-- A redirect-trace state lies on the redirect chain. -/
theorem redirect_trace_mem_chain (S₂ : Store N) (clone q : Fin N) (c : Fin 4)
    (rf : ℕ) (pstop v : Fin N) (hd : Descending S₂)
    (hv : v ∈ traceC S₂ clone (some q) c rf pstop) :
    v ∈ chainC S₂ rf pstop :=
  List.IsPrefix.mem hv (traceC_prefix_chainC S₂ clone (some q) c hd rf pstop)

/-- A missing-walk trace state is on the terminal suffix-link chain. -/
theorem walk_trace_mem_ancestors (S₀ : Store N) (cur : Fin N) (c : Fin 4)
    (wf : ℕ) (last v : Fin N)
    (hv : v ∈ traceC S₀ cur none c wf last) :
    v ∈ ancestors S₀ last := by
  rw [mem_ancestors]
  obtain ⟨k, hk⟩ := trace_ancestor S₀ cur none c wf last v hv
  exact ⟨k, hk⟩

/-- A redirect-trace state is on the chain from the redirect start. -/
theorem redirect_trace_mem_ancestors (S₂ : Store N) (clone q : Fin N) (c : Fin 4)
    (rf : ℕ) (pstop v : Fin N)
    (hv : v ∈ traceC S₂ clone (some q) c rf pstop) :
    v ∈ ancestors S₂ pstop := by
  rw [mem_ancestors]
  obtain ⟨k, hk⟩ := trace_ancestor S₂ clone (some q) c rf pstop v hv
  exact ⟨k, hk⟩

/-! ## Maximality: chain states with qualifying predecessors are retargeted -/

/-- Every qualifying chain state with qualifying predecessors is rewritten
to `cur` by the missing-transition walk. -/
theorem walk_retarget_of_chain_before (S₀ : Store N) (cur : Fin N) (c : Fin 4)
    (wf : ℕ) (last v : Fin N) (hd : Descending S₀)
    (l₁ l₂ : List (Fin N)) (hchain : chainC S₀ wf last = l₁ ++ v :: l₂)
    (hall : ∀ u ∈ l₁, (S₀ u).next c = none) (hv : (S₀ v).next c = none) :
    ((walkC S₀ cur c wf last).1 v).next c = some cur := by
  have h := runC_next_of_chain_before S₀ cur none c hd wf last v l₁ l₂
    hchain hall hv
  rwa [runC_walk] at h

/-- Every qualifying chain state with qualifying predecessors is rewritten
to `clone` by the redirect walk. -/
theorem redirect_retarget_of_chain_before (S₂ : Store N) (clone q : Fin N)
    (c : Fin 4) (rf : ℕ) (pstop v : Fin N) (hd : Descending S₂)
    (l₁ l₂ : List (Fin N)) (hchain : chainC S₂ rf pstop = l₁ ++ v :: l₂)
    (hall : ∀ u ∈ l₁, (S₂ u).next c = some q) (hv : (S₂ v).next c = some q) :
    ((redirectC S₂ clone q c rf pstop).1 v).next c = some clone := by
  have h := runC_next_of_chain_before S₂ clone (some q) c hd rf pstop v l₁ l₂
    hchain hall hv
  rwa [runC_redirect] at h

/-! ## Fresh `cur` row is empty; clone row copies `q` -/

/-- `push` creates `cur` with an empty transition row. -/
theorem push_cur_row_empty (S : Store N) (cur : Fin N) (m : ℕ) (d : Fin 4) :
    ((push S cur m) cur).next d = none := by
  rw [push_self]

/-- `push` does not change old rows. -/
theorem push_old_row (S : Store N) (cur v : Fin N) (m : ℕ) (d : Fin 4)
    (h : v ≠ cur) : ((push S cur m) v).next d = (S v).next d := by
  rw [push_of_ne h]

omit [NeZero N] in
/-- `cloneState` copies the `q` row into the fresh clone slot. -/
theorem cloneState_row_copy (S₁ : Store N) (clone q : Fin N) (newLen : ℕ)
    (d : Fin 4) : ((cloneState S₁ clone q newLen) clone).next d = (S₁ q).next d := by
  rw [cloneState_self]

omit [NeZero N] in
/-- `cloneState` does not change other rows. -/
theorem cloneState_old_row (S₁ : Store N) (clone q v : Fin N) (newLen : ℕ)
    (d : Fin 4) (h : v ≠ clone) :
    ((cloneState S₁ clone q newLen) v).next d = (S₁ v).next d := by
  rw [cloneState_of_ne _ _ _ _ h]

omit [NeZero N] in
/-- `setLink` never changes transitions (final link step is transition-safe). -/
theorem setLink_row (S : Store N) (u w v : Fin N) (d : Fin 4) :
    ((setLink S u w) v).next d = (S v).next d :=
  setLink_next S u w v d

/-- The fresh `cur` is too long to lie on the missing-walk chain, hence it
is never rewritten by its own walk. -/
theorem cur_not_mem_walk_trace (S : Store N) (n m : ℕ) (last cur : Fin N)
    (c : Fin 4) (wf : ℕ) (hInv : Inv S n m last) (hcur : cur.val = n)
    (hne : last ≠ cur) :
    cur ∉ traceC (push S cur m) cur none c wf last := by
  intro hmem
  have hDesc : Descending (push S cur m) := (push_inv hInv hcur (by omega)).link_lt
  have hchain : cur ∈ chainC (push S cur m) wf last :=
    List.IsPrefix.mem hmem (traceC_prefix_chainC (push S cur m) cur none c hDesc wf last)
  have hle := chainC_len_le (push S cur m) hDesc wf last cur hchain
  have hlast : ((push S cur m) last).len = m := by
    rw [push_of_ne hne]
    exact hInv.last_len
  have hcurLen : ((push S cur m) cur).len = m + 1 := by
    rw [push_self]
  omega

/-- The missing walk preserves the fresh `cur` row (empty stays empty). -/
theorem walkC_preserves_cur_row (S : Store N) (n m : ℕ) (last cur : Fin N)
    (c : Fin 4) (wf : ℕ) (hInv : Inv S n m last) (hcur : cur.val = n)
    (hne : last ≠ cur) (d : Fin 4) :
    (((walkC (push S cur m) cur c wf last).1) cur).next d = none := by
  have hnot := cur_not_mem_walk_trace S n m last cur c wf hInv hcur hne
  rw [walkC_next_not_mem _ _ _ _ _ _ _ hnot]
  rw [push_self]

/-- The clone is too long to lie on its own redirect chain when its length
is one past the redirect start. -/
theorem clone_not_mem_redirect_trace (S₂ : Store N) (clone q pstop : Fin N)
    (c : Fin 4) (rf : ℕ) (hd : Descending S₂)
    (hlen : (S₂ clone).len = (S₂ pstop).len + 1) :
    clone ∉ traceC S₂ clone (some q) c rf pstop := by
  intro hmem
  have hchain : clone ∈ chainC S₂ rf pstop :=
    List.IsPrefix.mem hmem (traceC_prefix_chainC S₂ clone (some q) c hd rf pstop)
  have hle := chainC_len_le S₂ hd rf pstop clone hchain
  omega

/-- The redirect preserves the clone row. -/
theorem redirectC_preserves_clone_row (S₂ : Store N) (clone q pstop : Fin N)
    (c : Fin 4) (rf : ℕ) (d : Fin 4)
    (hnot : clone ∉ traceC S₂ clone (some q) c rf pstop) :
    (((redirectC S₂ clone q c rf pstop).1) clone).next d = (S₂ clone).next d :=
  redirectC_next_not_mem S₂ clone q c rf pstop clone d hnot

#print axioms walkC_next_update
#print axioms redirectC_next_update
#print axioms walkC_next_not_mem
#print axioms redirectC_next_not_mem
#print axioms walk_trace_original_none
#print axioms redirect_trace_original_some
#print axioms walk_trace_mem_chain
#print axioms redirect_trace_mem_chain
#print axioms walk_trace_mem_ancestors
#print axioms redirect_trace_mem_ancestors
#print axioms walk_retarget_of_chain_before
#print axioms redirect_retarget_of_chain_before
#print axioms push_cur_row_empty
#print axioms push_old_row
#print axioms cloneState_row_copy
#print axioms cloneState_old_row
#print axioms setLink_row
#print axioms cur_not_mem_walk_trace
#print axioms walkC_preserves_cur_row
#print axioms clone_not_mem_redirect_trace
#print axioms redirectC_preserves_clone_row

end AssemblyP1.CleanSuffixTransitionUpdate
