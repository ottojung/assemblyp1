import AssemblyP1.PopulationReduction

/-! Weighted stack Hierholzer over dense edge and vertex IDs (issue #506, clean milestone).

This file implements the executable core left open by `CleanCursor` (which only
checked the per-vertex cursor contract): an iterative Hierholzer loop over

* dense vertex IDs `Fin m` (instantiated by `CleanObservedGraph` with
  `m = (vertexDictionary es).next`),
* dense directed edge IDs `Fin E` (instantiated with `E = (arcArray es).size`),
* an actual `Array ℕ` counter of remaining multiplicities (not a pure
  function update), and
* per-vertex bounded adjacency lists `adj v` containing each edge exactly
  when `tail e = v`.

What is proved:

* `step_conserved` / `conserved_run`: conservation
  `rem[e] + used[e] = mult[e]`, where `used` counts occurrences in
  `eStack ++ outRev`;
* `stackRel_run` and `meas_step`: the stack relation
  `|vStack| = |eStack| + 1` (or both empty) and the measure
  `2 * sumRem + |vStack|` drops by exactly one per nonterminal step, so
  `run_empty_of_fuel`: fuel `2 * h + 1` (with `h = ∑ mult`) always drains
  `vStack`;
* `drained_exact`: a drained run with all-zero remainders has exact edge-list
  counts;
* a linear-time runtime certificate checker `checkTour` (one array-histogram
  pass plus one adjacency pass): `checkTour_sound` shows a passing tour has
  exact multiplicities and is a closed trail, while `checker_complete` shows
  that every balanced weakly-connected support admits a passing tour, via the
  verified `eulerian_closed_trail` of `PopulationReduction`.
-/

namespace AssemblyP1.CleanStackEuler

open AssemblyP1.PopulationReduction
open scoped BigOperators

variable {m E : ℕ}

/-- Dense directed multigraph with per-vertex adjacency lists.

`mem_adj` says every edge occurs exactly in its tail's list, so each list
is bounded by `E` and no rescan of a global edge universe is needed. -/
structure EGraph (m E : ℕ) where
  tail : Fin E → Fin m
  head : Fin E → Fin m
  mult : Fin E → ℕ
  adj : Fin m → List (Fin E)
  mem_adj : ∀ v e, e ∈ adj v ↔ tail e = v
  nodup_adj : ∀ v, (adj v).Nodup

/-- Total multiplicity `h`. -/
def total (g : EGraph m E) : ℕ := ∑ e, g.mult e

/-- Loop state: remaining counters plus the two stacks and the output
accumulator (most recently emitted edge first). -/
structure EState (g : EGraph m E) where
  rem : Array ℕ
  hsize : rem.size = E
  vStack : List (Fin m)
  eStack : List (Fin E)
  outRev : List (Fin E)

/-- Remaining multiplicity read from the actual array counter. -/
def getRem (g : EGraph m E) (s : EState g) (e : Fin E) : ℕ :=
  s.rem[e.val]'(by rw [s.hsize]; exact e.isLt)

/-- Edges already consumed (traversed but not yet emitted, plus emitted). -/
def usedCount (g : EGraph m E) (s : EState g) (e : Fin E) : ℕ :=
  (s.eStack ++ s.outRev).countP (fun x => decide (x = e))

/-- Conservation: remaining plus used equals the initial multiplicity. -/
def Conserved (g : EGraph m E) (s : EState g) : Prop :=
  ∀ e, getRem g s e + usedCount g s e = g.mult e

/-- Sum of remaining counters. -/
def sumRem (g : EGraph m E) (s : EState g) : ℕ := ∑ e, getRem g s e

/-- Stack relation: the vertex stack is exactly one longer than the edge
stack, unless both are empty. -/
def StackRel (g : EGraph m E) (s : EState g) : Prop :=
  (s.vStack = [] ∧ s.eStack = []) ∨
    (s.vStack ≠ [] ∧ s.vStack.length = s.eStack.length + 1)

/-- Termination measure. -/
def meas (g : EGraph m E) (s : EState g) : ℕ := 2 * sumRem g s + s.vStack.length

/-- First edge of `v` with a positive remaining counter, if any. -/
def findLive (g : EGraph m E) (s : EState g) (v : Fin m) : Option (Fin E) :=
  (g.adj v).find? (fun e => decide (0 < getRem g s e))

theorem findLive_some_mem {g : EGraph m E} {s : EState g} {v : Fin m}
    {e : Fin E} (h : findLive g s v = some e) : e ∈ g.adj v :=
  List.mem_of_find?_eq_some h

theorem findLive_some_pos {g : EGraph m E} {s : EState g} {v : Fin m}
    {e : Fin E} (h : findLive g s v = some e) : 0 < getRem g s e := by
  have h2 := List.find?_some h
  exact of_decide_eq_true h2

theorem findLive_none_zero {g : EGraph m E} {s : EState g} {v : Fin m}
    (h : findLive g s v = none) (e : Fin E) (he : e ∈ g.adj v) :
    getRem g s e = 0 := by
  unfold findLive at h
  rw [List.find?_eq_none] at h
  have h2 := h e he
  simp only [decide_eq_true_eq] at h2
  omega

/-- One stack step, given the top of the vertex stack: traverse a live
edge, or backtrack (emitting the edge on top of `eStack`, or just popping
the last vertex). -/
def stepCons (g : EGraph m E) (s : EState g) (v : Fin m)
    (vs : List (Fin m)) : EState g :=
  match findLive g s v with
  | some e =>
    ⟨s.rem.set e.val (getRem g s e - 1) (by rw [s.hsize]; exact e.isLt),
      by rw [Array.size_set]; exact s.hsize,
      g.head e :: v :: vs, e :: s.eStack, s.outRev⟩
  | none =>
    match s.eStack with
    | [] => ⟨s.rem, s.hsize, vs, [], s.outRev⟩
    | e₀ :: es => ⟨s.rem, s.hsize, vs, es, e₀ :: s.outRev⟩

/-- One stack step. -/
def step (g : EGraph m E) (s : EState g) : EState g :=
  match s.vStack with
  | [] => s
  | v :: vs => stepCons g s v vs

/-- Fuel-bounded run. -/
def run (g : EGraph m E) (s : EState g) (fuel : ℕ) : EState g :=
  match fuel with
  | 0 => s
  | n + 1 => run g (step g s) n

theorem run_zero (g : EGraph m E) (s : EState g) : run g s 0 = s := rfl

theorem run_succ (g : EGraph m E) (s : EState g) (n : ℕ) :
    run g s (n + 1) = run g (step g s) n := rfl

/-- Equation lemma: stepping with an empty vertex stack is the identity. -/
theorem step_of_nil (g : EGraph m E) (s : EState g)
    (h : s.vStack = []) : step g s = s := by
  unfold step
  rw [h]

/-- Equation lemma: unfolding a nonempty step. -/
theorem step_of_cons (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m))
    (hvs : s.vStack = v :: vs) : step g s = stepCons g s v vs := by
  unfold step
  rw [hvs]

/-- Equation lemma: forward step. -/
theorem stepCons_forward (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hf : findLive g s v = some e₀) :
    stepCons g s v vs =
      ⟨s.rem.set e₀.val (getRem g s e₀ - 1)
          (by rw [s.hsize]; exact e₀.isLt),
        by rw [Array.size_set]; exact s.hsize,
        g.head e₀ :: v :: vs, e₀ :: s.eStack, s.outRev⟩ := by
  unfold stepCons
  rw [hf]

/-- Equation lemma: backtrack with an empty edge stack pops the vertex. -/
theorem stepCons_stuck_nil (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m))
    (hf : findLive g s v = none) (he : s.eStack = []) :
    stepCons g s v vs = ⟨s.rem, s.hsize, vs, [], s.outRev⟩ := by
  unfold stepCons
  rw [hf, he]

/-- Equation lemma: backtrack emits the top edge. -/
theorem stepCons_stuck_cons (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E) (es : List (Fin E))
    (hf : findLive g s v = none) (he : s.eStack = e₀ :: es) :
    stepCons g s v vs = ⟨s.rem, s.hsize, vs, es, e₀ :: s.outRev⟩ := by
  unfold stepCons
  rw [hf, he]

/-- Equation lemma: forward step. -/
theorem step_of_forward (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = some e₀) :
    step g s =
      ⟨s.rem.set e₀.val (getRem g s e₀ - 1)
          (by rw [s.hsize]; exact e₀.isLt),
        by rw [Array.size_set]; exact s.hsize,
        g.head e₀ :: v :: vs, e₀ :: s.eStack, s.outRev⟩ := by
  rw [step_of_cons g s v vs hvs, stepCons_forward g s v vs e₀ hf]

/-- Equation lemma: backtrack with an empty edge stack pops the vertex. -/
theorem step_of_stuck_nil (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = []) :
    step g s = ⟨s.rem, s.hsize, vs, [], s.outRev⟩ := by
  rw [step_of_cons g s v vs hvs, stepCons_stuck_nil g s v vs hf he]

/-- Equation lemma: backtrack emits the top edge. -/
theorem step_of_stuck_cons (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E) (es : List (Fin E))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = e₀ :: es) :
    step g s = ⟨s.rem, s.hsize, vs, es, e₀ :: s.outRev⟩ := by
  rw [step_of_cons g s v vs hvs, stepCons_stuck_cons g s v vs e₀ es hf he]

/-! ## Array counter facts -/

/-- Reading back a set entry. -/
theorem getRem_set_eq (g : EGraph m E) (s : EState g)
    (e₀ : Fin E) (w : ℕ) (h : e₀.val < s.rem.size) (x : Fin E)
    (hx : x.val < (s.rem.set e₀.val w h).size) (hx0 : x.val < s.rem.size) :
    (s.rem.set e₀.val w h)[x.val]'hx =
      if x = e₀ then w else s.rem[x.val]'hx0 := by
  rw [Array.getElem_set]
  by_cases hx2 : x = e₀
  · subst hx2
    simp
  · have hne : ¬ e₀.val = x.val := fun hcon => hx2 (Fin.ext hcon).symm
    rw [ite_eq_right hne, ite_eq_right hx2]

theorem getRem_step_forward (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = some e₀) (x : Fin E) :
    getRem g (step g s) x =
      if x = e₀ then getRem g s e₀ - 1 else getRem g s x := by
  rw [step_of_forward g s v vs e₀ hvs hf]
  have hset : e₀.val < s.rem.size := by rw [s.hsize]; exact e₀.isLt
  have hget : x.val < (s.rem.set e₀.val (getRem g s e₀ - 1) hset).size := by
    rw [Array.size_set, s.hsize]; exact x.isLt
  show (s.rem.set e₀.val (getRem g s e₀ - 1) hset)[x.val]'hget =
    if x = e₀ then getRem g s e₀ - 1 else getRem g s x
  exact getRem_set_eq g s e₀ _ hset x hget _

/-- Count update on cons. -/
theorem countP_cons_add (l : List (Fin E)) (a x : Fin E) :
    (a :: l).countP (fun y => decide (y = x)) =
      l.countP (fun y => decide (y = x)) + (if x = a then 1 else 0) := by
  rw [List.countP_cons]
  by_cases hxa : x = a
  · subst hxa
    simp
  · simp [hxa, Ne.symm hxa]

/-! ## Conservation -/

theorem usedCount_forward (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = some e₀) (x : Fin E) :
    usedCount g (step g s) x = usedCount g s x + (if x = e₀ then 1 else 0) := by
  have hfold : (s.eStack ++ s.outRev).countP (fun y => decide (y = x)) =
      usedCount g s x := rfl
  rw [step_of_forward g s v vs e₀ hvs hf]
  show ((e₀ :: s.eStack) ++ s.outRev).countP (fun y => decide (y = x)) =
    usedCount g s x + (if x = e₀ then 1 else 0)
  rw [List.cons_append, countP_cons_add, ← hfold]

theorem usedCount_backtrack_emit (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E) (es : List (Fin E))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = e₀ :: es) (x : Fin E) :
    usedCount g (step g s) x = usedCount g s x := by
  rw [step_of_stuck_cons g s v vs e₀ es hvs hf he]
  show (es ++ e₀ :: s.outRev).countP (fun y => decide (y = x)) =
    (s.eStack ++ s.outRev).countP (fun y => decide (y = x))
  rw [he, List.cons_append, List.countP_cons, List.countP_append,
    List.countP_append, List.countP_cons]
  omega

theorem usedCount_backtrack_pop (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = []) (x : Fin E) :
    usedCount g (step g s) x = usedCount g s x := by
  rw [step_of_stuck_nil g s v vs hvs hf he]
  show ([] ++ s.outRev).countP (fun y => decide (y = x)) =
    (s.eStack ++ s.outRev).countP (fun y => decide (y = x))
  rw [he]

/-- A step preserves conservation. -/
theorem step_conserved (g : EGraph m E) (s : EState g)
    (hc : Conserved g s) : Conserved g (step g s) := by
  intro x
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs]
    exact hc x
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · rw [usedCount_backtrack_pop g s v vs hvs' hf he]
        rw [step_of_stuck_nil g s v vs hvs' hf he]
        exact hc x
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [usedCount_backtrack_emit g s v vs e₀ es hvs' hf he']
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
        exact hc x
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      have hpos := findLive_some_pos hf'
      rw [usedCount_forward g s v vs e₀ hvs' hf' x,
        getRem_step_forward g s v vs e₀ hvs' hf' x]
      by_cases hx : x = e₀
      · simp only [hx, ite_true]
        have h := hc e₀
        omega
      · simp only [hx, ite_false]
        have h := hc x
        omega

/-- Conservation holds along a whole run. -/
theorem conserved_run (g : EGraph m E) (s : EState g)
    (hc : Conserved g s) (fuel : ℕ) : Conserved g (run g s fuel) := by
  induction fuel generalizing s hc with
  | zero => simpa [run] using hc
  | succ n ih =>
    rw [run_succ]
    exact ih (step g s) (step_conserved g s hc)

/-! ## Initial state -/

/-- Initial counters materialize `mult` as an actual array. -/
def initRem (g : EGraph m E) : Array ℕ := Array.ofFn g.mult

theorem initRem_size (g : EGraph m E) : (initRem g).size = E := by
  rw [initRem, Array.size_ofFn]

/-- Initial state: full counters, singleton vertex stack. -/
def init (g : EGraph m E) (start : Fin m) : EState g :=
  ⟨initRem g, initRem_size g, [start], [], []⟩

theorem init_get (g : EGraph m E) (start : Fin m) (e : Fin E) :
    getRem g (init g start) e = g.mult e := by
  unfold getRem init initRem
  rw [Array.getElem_ofFn]

theorem init_used (g : EGraph m E) (start : Fin m) (e : Fin E) :
    usedCount g (init g start) e = 0 := by
  unfold usedCount init
  simp

theorem init_conserved (g : EGraph m E) (start : Fin m) :
    Conserved g (init g start) := by
  intro e
  rw [init_get, init_used, Nat.add_zero]

theorem init_stackRel (g : EGraph m E) (start : Fin m) :
    StackRel g (init g start) := by
  unfold StackRel init
  exact Or.inr ⟨by simp, by simp⟩

/-! ## Stack relation and measure -/

theorem step_stackRel (g : EGraph m E) (s : EState g)
    (hr : StackRel g s) : StackRel g (step g s) := by
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs]
    exact hr
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    have hlen : (v :: vs).length = s.eStack.length + 1 := by
      unfold StackRel at hr
      rw [hvs'] at hr
      rcases hr with ⟨hcon, _⟩ | ⟨_, h2⟩
      · simp at hcon
      · exact h2
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · have hvs2 : vs = [] := by
          rw [he] at hlen
          simp only [List.length_cons, List.length_nil] at hlen
          exact List.length_eq_zero_iff.mp (by omega)
        subst hvs2
        rw [step_of_stuck_nil g s v [] hvs' hf he]
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [he'] at hlen
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
        unfold StackRel
        refine Or.inr ⟨?_, ?_⟩
        · intro hcon
          have hvs2 : vs = [] := hcon
          rw [hvs2] at hlen
          simp only [List.length_cons, List.length_nil] at hlen
          omega
        · simp only [List.length_cons] at hlen ⊢
          omega
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      rw [step_of_forward g s v vs e₀ hvs' hf']
      unfold StackRel
      refine Or.inr ⟨by simp, ?_⟩
      simp only [List.length_cons] at hlen ⊢
      omega

theorem stackRel_run (g : EGraph m E) (s : EState g)
    (hr : StackRel g s) (fuel : ℕ) : StackRel g (run g s fuel) := by
  induction fuel generalizing s hr with
  | zero => simpa [run] using hr
  | succ n ih =>
    rw [run_succ]
    exact ih (step g s) (step_stackRel g s hr)

/-- The remaining-total drops by exactly one on a forward step. -/
theorem sumRem_forward (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = some e₀) :
    sumRem g (step g s) + 1 = sumRem g s := by
  have hpos := findLive_some_pos hf
  have hget : ∀ x : Fin E, getRem g (step g s) x =
      if x = e₀ then getRem g s e₀ - 1 else getRem g s x :=
    fun x => getRem_step_forward g s v vs e₀ hvs hf x
  have hsum : ∑ x, getRem g (step g s) x =
      ∑ x, (if x = e₀ then getRem g s e₀ - 1 else getRem g s x) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hget x
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin E))
    (fun x => if x = e₀ then getRem g s e₀ - 1 else getRem g s x)
    (Finset.mem_univ e₀)
  simp only [] at hsplit
  simp only [ite_true] at hsplit
  have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin E))
    (fun x => getRem g s x) (Finset.mem_univ e₀)
  have herase : (∑ x ∈ Finset.univ.erase e₀,
        (if x = e₀ then getRem g s e₀ - 1 else getRem g s x)) =
      ∑ x ∈ Finset.univ.erase e₀, getRem g s x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_erase] at hx
    rw [ite_eq_right hx.1]
  unfold sumRem
  rw [hsum]
  omega

/-- Backtracking leaves the remaining-total unchanged. -/
theorem sumRem_backtrack (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (hf : findLive g s v = none) :
    s.vStack = v :: vs → sumRem g (step g s) = sumRem g s := by
  intro hvs
  have hpt : ∀ e : Fin E, getRem g (step g s) e = getRem g s e := by
    intro e
    by_cases he : s.eStack = []
    · rw [step_of_stuck_nil g s v vs hvs hf he]
      show s.rem[e.val]'_ = getRem g s e
      rfl
    · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
      rw [step_of_stuck_cons g s v vs e₀ es hvs hf he']
      show s.rem[e.val]'_ = getRem g s e
      rfl
  unfold sumRem
  exact Finset.sum_congr rfl (fun e _ => hpt e)

/-- The measure drops by exactly one whenever the vertex stack is nonempty. -/
theorem meas_step (g : EGraph m E) (s : EState g)
    (hne : s.vStack ≠ []) : meas g (step g s) + 1 = meas g s := by
  obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hne
  by_cases hf : findLive g s v = none
  · have hsum := sumRem_backtrack g s v vs hf hvs'
    have hst : (step g s).vStack = vs := by
      by_cases he : s.eStack = []
      · rw [step_of_stuck_nil g s v vs hvs' hf he]
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
    unfold meas
    rw [hst, hvs']
    simp only [List.length_cons]
    omega
  · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
    have hsum := sumRem_forward g s v vs e₀ hvs' hf'
    have hst : (step g s).vStack = g.head e₀ :: v :: vs := by
      rw [step_of_forward g s v vs e₀ hvs' hf']
    unfold meas
    rw [hst, hvs']
    simp only [List.length_cons]
    omega

theorem step_empty_stable (g : EGraph m E) (s : EState g)
    (h : s.vStack = []) : (step g s).vStack = [] := by
  rw [step_of_nil g s h, h]

/-- Summed conservation: remaining plus consumed equals the total. -/
theorem sum_conserved (g : EGraph m E) (s : EState g)
    (hc : Conserved g s) :
    sumRem g s + (s.eStack ++ s.outRev).length = total g := by
  have h1 : ∑ e : Fin E, (getRem g s e + usedCount g s e) =
      ∑ e : Fin E, g.mult e := by
    apply Finset.sum_congr rfl
    intro e _
    exact hc e
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ e : Fin E, usedCount g s e = (s.eStack ++ s.outRev).length := by
    unfold usedCount
    induction (s.eStack ++ s.outRev) with
    | nil => simp
    | cons a l ih =>
      have hcons := countP_cons_add l a
      calc ∑ e : Fin E, List.countP (fun x => decide (x = e)) (a :: l)
          = ∑ e : Fin E, (List.countP (fun x => decide (x = e)) l +
              (if e = a then 1 else 0)) :=
            Finset.sum_congr rfl (fun e _ => hcons e)
        _ = (∑ e : Fin E, List.countP (fun x => decide (x = e)) l) +
              ∑ e : Fin E, (if e = a then 1 else 0) := Finset.sum_add_distrib
        _ = l.length + 1 := by
            have hite : (∑ e : Fin E, (if e = a then 1 else 0)) = 1 := by
              rw [Finset.sum_ite_eq' _ _ (fun _ => 1)]
              simp
            rw [ih, hite]
        _ = (a :: l).length := by rw [List.length_cons]
  unfold sumRem total
  omega

theorem run_add (g : EGraph m E) (s : EState g) (a b : ℕ) :
    run g s (a + b) = run g (run g s a) b := by
  induction a generalizing s with
  | zero => simp [run]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1, run_succ, run_succ, ih]

theorem run_empty_stable (g : EGraph m E) (s : EState g)
    (h : s.vStack = []) (j : ℕ) : (run g s j).vStack = [] := by
  induction j with
  | zero => simpa [run] using h
  | succ j ih =>
    rw [run_succ]
    have hs : step g s = s := step_of_nil g s h
    rw [hs]
    exact ih

theorem nonempty_prefix (g : EGraph m E) (s : EState g) (N : ℕ)
    (hne : (run g s N).vStack ≠ []) (k : ℕ) (hk : k ≤ N) :
    (run g s k).vStack ≠ [] := by
  intro hcon
  apply hne
  have hsplit : run g s N = run g (run g s k) (N - k) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hk]
    exact run_add g s k (N - k)
  rw [hsplit]
  exact run_empty_stable g _ hcon _

/-- The measure falls by the fuel amount while the stack stays nonempty. -/
theorem meas_run (g : EGraph m E) (s : EState g) (n : ℕ)
    (hne : ∀ k, k ≤ n → (run g s k).vStack ≠ []) :
    meas g (run g s n) + n = meas g s := by
  induction n generalizing s with
  | zero => simp [run, meas]
  | succ k ih =>
    have hne0 : s.vStack ≠ [] := by
      have h0 := hne 0 (Nat.zero_le _)
      simpa [run] using h0
    have hms := meas_step g s hne0
    have hstep : meas g (run g (step g s) k) + k = meas g (step g s) := by
      apply ih
      intro j hj
      have h1j : run g s (j + 1) = run g (step g s) j := run_succ g s j
      rw [← h1j]
      exact hne (j + 1) (by omega)
    have hkk : run g s (k + 1) = run g (step g s) k := run_succ g s k
    rw [hkk]
    omega

/-- The initial measure is bounded by `2 * h + 1`. -/
theorem meas_le_total (g : EGraph m E) (s : EState g)
    (hc : Conserved g s) (hr : StackRel g s) :
    meas g s ≤ 2 * total g + 1 := by
  have hsum := sum_conserved g s hc
  have hlen : (s.eStack ++ s.outRev).length =
      s.eStack.length + s.outRev.length := List.length_append
  unfold meas
  rcases hr with ⟨hvs, he⟩ | ⟨hne, hlen2⟩
  · have hme : 2 * sumRem g s + s.vStack.length = 2 * sumRem g s := by
      rw [hvs]
      simp
    omega
  · rw [hlen2]
    omega

/-- Fuel `2 * h + 1` always drains the vertex stack. -/
theorem run_empty_of_fuel (g : EGraph m E) (s : EState g)
    (hc : Conserved g s) (hr : StackRel g s) :
    (run g s (2 * total g + 1)).vStack = [] := by
  by_contra hne
  have hpre : ∀ k, k ≤ 2 * total g + 1 → (run g s k).vStack ≠ [] :=
    fun k hk => nonempty_prefix g s _ hne k hk
  have hfall := meas_run g s (2 * total g + 1) hpre
  have hle := meas_le_total g s hc hr
  have hlen : (run g s (2 * total g + 1)).vStack.length ≤
      meas g (run g s (2 * total g + 1)) := by
    unfold meas
    omega
  have hzero : (run g s (2 * total g + 1)).vStack.length = 0 := by omega
  exact hne (List.length_eq_zero_iff.mp hzero)

/-- The run from `init` drains within the fuel bound. -/
theorem init_run_empty (g : EGraph m E) (start : Fin m) :
    (run g (init g start) (2 * total g + 1)).vStack = [] :=
  run_empty_of_fuel g _ (init_conserved g start) (init_stackRel g start)

/-- A drained run with all-zero remainders has exact edge-list counts. -/
theorem drained_exact (g : EGraph m E) (s : EState g)
    (hc : Conserved g s) (hr : StackRel g s) (x : Fin E)
    (hempty : (run g s (2 * total g + 1)).vStack = [])
    (hzero : ∀ e, getRem g (run g s (2 * total g + 1)) e = 0) :
    ((run g s (2 * total g + 1)).outRev).countP (fun y => decide (y = x)) =
      g.mult x := by
  have hcons := conserved_run g s hc (2 * total g + 1)
  have hrel := stackRel_run g s hr (2 * total g + 1)
  have hee : (run g s (2 * total g + 1)).eStack = [] := by
    unfold StackRel at hrel
    rw [hempty] at hrel
    rcases hrel with ⟨_, he⟩ | ⟨hcon, _⟩
    · exact he
    · simp at hcon
  have h1 := hcons x
  rw [hzero x, Nat.zero_add] at h1
  have h2 : usedCount g (run g s (2 * total g + 1)) x =
      ((run g s (2 * total g + 1)).outRev).countP
        (fun y => decide (y = x)) := by
    have hee' : (run g s (2 * total g + 1)).eStack ++
        (run g s (2 * total g + 1)).outRev =
        (run g s (2 * total g + 1)).outRev := by
      rw [hee]
      rfl
    unfold usedCount
    rw [hee']
  rw [h2] at h1
  exact h1

/-- Each per-vertex adjacency list is bounded by `E`. -/
theorem adj_length_le (g : EGraph m E) (v : Fin m) : (g.adj v).length ≤ E := by
  have hnod := g.nodup_adj v
  have hcard : (g.adj v).toFinset.card = (g.adj v).length :=
    List.toFinset_card_of_nodup hnod
  have hle : (g.adj v).toFinset.card ≤ Fintype.card (Fin E) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at hle
  omega

/-! ## Linear-time runtime certificate checker -/

/-- Zero array of size `E`. -/
def zeroArr (E : ℕ) : Array ℕ := Array.ofFn (fun _ : Fin E => 0)

theorem zeroArr_size (E : ℕ) : (zeroArr E).size = E := by
  rw [zeroArr, Array.size_ofFn]

theorem zeroArr_get (E : ℕ) (x : Fin E) (hx : x.val < (zeroArr E).size) :
    (zeroArr E)[x.val]'hx = 0 := by
  have hE : (zeroArr E).size = E := zeroArr_size E
  have hx' : x.val < ((Array.ofFn (fun _ : Fin E => 0))).size := by
    rw [Array.size_ofFn]; exact x.isLt
  have hred : (zeroArr E)[x.val]'hx =
      ((Array.ofFn (fun _ : Fin E => 0)))[x.val]'hx' := rfl
  rw [hred, Array.getElem_ofFn]

/-- One-pass array histogram over an edge-ID tour. -/
def histAux (E : ℕ) (tour : List (Fin E)) (a : Array ℕ) (h : a.size = E) :
    Array ℕ :=
  match tour with
  | [] => a
  | e :: rest =>
    have he : e.val < a.size := by rw [h]; exact e.isLt
    histAux E rest (a.set e.val (a[e.val]'he + 1) he)
      (by rw [Array.size_set]; exact h)

def histOf (E : ℕ) (tour : List (Fin E)) : Array ℕ :=
  histAux E tour (zeroArr E) (zeroArr_size E)

theorem histAux_size (E : ℕ) (tour : List (Fin E)) (a : Array ℕ)
    (h : a.size = E) : (histAux E tour a h).size = E := by
  induction tour generalizing a with
  | nil => simpa [histAux] using h
  | cons e rest ih =>
    have he : e.val < a.size := by rw [h]; exact e.isLt
    have hset : (a.set e.val (a[e.val]'he + 1) he).size = E := by
      rw [Array.size_set]; exact h
    have hred : histAux E (e :: rest) a h =
        histAux E rest (a.set e.val (a[e.val]'he + 1) he) hset := rfl
    rw [hred]
    exact ih _ hset

/-- Array get after a single-point increment. -/
theorem arr_get_set (a : Array ℕ) (_hE : a.size = E) (e x : Fin E) (w : ℕ)
    (he : e.val < a.size) (hx : x.val < (a.set e.val w he).size)
    (hx0 : x.val < a.size) :
    (a.set e.val w he)[x.val]'hx =
      if x = e then w else a[x.val]'hx0 := by
  rw [Array.getElem_set]
  by_cases hx2 : x = e
  · subst hx2
    simp
  · have hne : ¬ e.val = x.val := fun hcon => hx2 (Fin.ext hcon).symm
    rw [ite_eq_right hne, ite_eq_right hx2]

theorem histAux_get (E : ℕ) (tour : List (Fin E)) (a : Array ℕ)
    (h : a.size = E) (x : Fin E) :
    ∀ (hx : x.val < (histAux E tour a h).size) (hx0 : x.val < a.size),
    (histAux E tour a h)[x.val]'hx =
      a[x.val]'hx0 + tour.countP (fun y => decide (y = x)) := by
  induction tour generalizing a h x with
  | nil => intro hx hx0; simp [histAux]
  | cons e rest ih =>
    intro hx hx0
    have he : e.val < a.size := by rw [h]; exact e.isLt
    have hset : (a.set e.val (a[e.val]'he + 1) he).size = E := by
      rw [Array.size_set]; exact h
    have hxR : x.val <
        (histAux E rest (a.set e.val (a[e.val]'he + 1) he) hset).size := by
      rw [histAux_size]; exact x.isLt
    have hxS : x.val < (a.set e.val (a[e.val]'he + 1) he).size := by
      rw [Array.size_set, h]; exact x.isLt
    have hstep := ih _ hset x hxR hxS
    show (histAux E rest (a.set e.val (a[e.val]'he + 1) he) hset)[x.val]'hxR =
      a[x.val]'hx0 + (e :: rest).countP (fun y => decide (y = x))
    rw [hstep, arr_get_set a h e x _ he _ hx0, countP_cons_add]
    by_cases hx2 : x = e
    · subst hx2
      simp only [ite_true]
      omega
    · rw [ite_eq_right hx2, ite_eq_right hx2, Nat.add_zero]

theorem histOf_size (E : ℕ) (tour : List (Fin E)) :
    (histOf E tour).size = E :=
  histAux_size E tour _ _

theorem histOf_get (E : ℕ) (tour : List (Fin E)) (x : Fin E)
    (hx : x.val < (histOf E tour).size) :
    (histOf E tour)[x.val]'hx = tour.countP (fun y => decide (y = x)) := by
  have hxa : x.val <
      (histAux E tour (zeroArr E) (zeroArr_size E)).size := by
    rw [histAux_size]; exact x.isLt
  have hxb : x.val < (zeroArr E).size := by rw [zeroArr_size]; exact x.isLt
  have h1 : (histAux E tour (zeroArr E) (zeroArr_size E))[x.val]'hxa =
      (zeroArr E)[x.val]'hxb + tour.countP (fun y => decide (y = x)) :=
    histAux_get E tour (zeroArr E) (zeroArr_size E) x hxa hxb
  have hz : (zeroArr E)[x.val]'hxb = 0 := zeroArr_get E x hxb
  have hfin : (histOf E tour)[x.val]'hx =
      tour.countP (fun y => decide (y = x)) := by
    have e1 : (histOf E tour)[x.val]'hx =
        (histAux E tour (zeroArr E) (zeroArr_size E))[x.val]'hxa := rfl
    rw [e1, h1, hz, Nat.zero_add]
  exact hfin

/-- Boolean trail check: every edge starts where the previous one ended. -/
def checkAdj (g : EGraph m E) : List (Fin E) → Fin m → Bool
  | [], _ => true
  | e :: rest, cur => decide (g.tail e = cur) && checkAdj g rest (g.head e)

/-- Endpoint of a tour walked from `cur`. -/
def endOf (g : EGraph m E) : Fin m → List (Fin E) → Fin m
  | cur, [] => cur
  | _cur, e :: rest => endOf g (g.head e) rest

theorem trail_of_checkAdj (g : EGraph m E) (tour : List (Fin E)) (cur : Fin m)
    (h : checkAdj g tour cur = true) :
    TrailEnds g.tail g.head tour cur (endOf g cur tour) := by
  induction tour generalizing cur with
  | nil =>
    have e1 : endOf g cur [] = cur := rfl
    rw [e1]
    exact TrailEnds.nil cur
  | cons e rest ih =>
    have e1 : checkAdj g (e :: rest) cur =
        (decide (g.tail e = cur) && checkAdj g rest (g.head e)) := rfl
    rw [e1] at h
    have ⟨ht', hr⟩ := Bool.and_eq_true_iff.mp h
    have ht : g.tail e = cur := of_decide_eq_true ht'
    have hihr := ih _ hr
    have e2 : endOf g cur (e :: rest) = endOf g (g.head e) rest := rfl
    rw [e2]
    exact TrailEnds.cons e rest cur _ ht hihr

theorem checkAdj_of_trail (g : EGraph m E) (T : List (Fin E)) (cur endd : Fin m)
    (h : TrailEnds g.tail g.head T cur endd) : checkAdj g T cur = true := by
  induction h with
  | nil s =>
    have e1 : checkAdj g [] s = true := rfl
    exact e1
  | cons e T' s t hte _ ih =>
    have e1 : checkAdj g (e :: T') s =
        (decide (g.tail e = s) && checkAdj g T' (g.head e)) := rfl
    rw [e1, hte]
    simp [ih]

theorem endOf_of_trail (g : EGraph m E) (T : List (Fin E)) (cur endd : Fin m)
    (h : TrailEnds g.tail g.head T cur endd) : endOf g cur T = endd := by
  induction h with
  | nil s => rfl
  | cons e T' s t hte _ ih =>
    have e1 : endOf g s (e :: T') = endOf g (g.head e) T' := rfl
    rw [e1]
    exact ih

/-- Count check against the multiplicity vector via the histogram array. -/
def countOK (g : EGraph m E) (h : Array ℕ) (hh : h.size = E) : Bool :=
  (List.finRange E).all
    (fun e => decide (h[e.val]'(by rw [hh]; exact e.isLt) = g.mult e))

theorem countOK_true (g : EGraph m E) (h : Array ℕ) (hh : h.size = E)
    (e : Fin E) (htrue : countOK g h hh = true) :
    h[e.val]'(by rw [hh]; exact e.isLt) = g.mult e := by
  unfold countOK at htrue
  rw [List.all_eq_true] at htrue
  have h2 := htrue e (List.mem_finRange e)
  exact of_decide_eq_true h2

def checkCounts (g : EGraph m E) (tour : List (Fin E)) : Bool :=
  countOK g (histOf E tour) (histOf_size E tour)

theorem checkCounts_true (g : EGraph m E) (tour : List (Fin E)) (e : Fin E)
    (htrue : checkCounts g tour = true) :
    tour.countP (fun y => decide (y = e)) = g.mult e := by
  have hck : countOK g (histOf E tour) (histOf_size E tour) = true := htrue
  have h2 := countOK_true g _ _ e hck
  have hxp : e.val < (histOf E tour).size := by rw [histOf_size]; exact e.isLt
  have h3 := histOf_get E tour e hxp
  exact h3.symm.trans h2

/-- The full linear certificate: trail shape, closedness, length, counts. -/
def checkTour (g : EGraph m E) (tour : List (Fin E)) (start : Fin m) : Bool :=
  checkAdj g tour start && decide (endOf g start tour = start) &&
    decide (tour.length = total g) && checkCounts g tour

/-- Soundness: a passing tour has exact multiplicities and is closed. -/
theorem checkTour_sound (g : EGraph m E) (tour : List (Fin E)) (start : Fin m)
    (h : checkTour g tour start = true) :
    (∀ e, edgeUse tour e = g.mult e) ∧
      TrailEnds g.tail g.head tour start start := by
  unfold checkTour at h
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff,
    Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨hadj, hend⟩, _hlen⟩, hcounts⟩ := h
  have htend : endOf g start tour = start := of_decide_eq_true hend
  have hexact : ∀ e, edgeUse tour e = g.mult e := by
    intro e
    exact checkCounts_true g tour e hcounts
  refine ⟨hexact, ?_⟩
  have htr := trail_of_checkAdj g tour start hadj
  rw [htend] at htr
  exact htr

/-- Completeness: every balanced weakly-connected support admits a passing
tour, via the verified abstract Hierholzer theorem. -/
theorem checker_complete (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hne : supp.Nonempty)
    (hconn : WeakConn g.tail g.head supp) :
    ∃ tour start, checkTour g tour start = true := by
  obtain ⟨T, s, hclosed, hexact⟩ :=
    eulerian_closed_trail g.tail g.head g.mult hbal supp hsupp hne hconn
  refine ⟨T, s, ?_⟩
  have hlen : T.length = total g := by
    unfold total
    rw [length_eq_sum_edgeUse]
    apply Finset.sum_congr rfl
    intro e _
    exact hexact e
  have hcounts : checkCounts g T = true := by
    unfold checkCounts countOK
    rw [List.all_eq_true]
    intro e _
    simp only [decide_eq_true_eq]
    rw [histOf_get]
    exact hexact e
  have hadj : checkAdj g T s = true := checkAdj_of_trail g T s s hclosed
  have hend : endOf g s T = s := endOf_of_trail g T s s hclosed
  unfold checkTour
  rw [hadj, hend, hlen, hcounts]
  simp

/-! ## Algorithm completeness: the run drains all counts and emits a closed trail -/

/-- Adjacency matching between the two stacks: the edge stack mirrors the
vertex stack head-first, so `reverse eStack` is a directed trail. -/
inductive Matched (g : EGraph m E) : List (Fin m) → List (Fin E) → Prop
  | nil : Matched g [] []
  | single (v : Fin m) : Matched g [v] []
  | cons {v₀ v₁ : Fin m} {vs : List (Fin m)} {e₀ : Fin E} {es : List (Fin E)}
      (ht : g.tail e₀ = v₁) (hd : g.head e₀ = v₀)
      (tl : Matched g (v₁ :: vs) es) :
      Matched g (v₀ :: v₁ :: vs) (e₀ :: es)

theorem matched_step (g : EGraph m E) (s : EState g)
    (hr : Matched g s.vStack s.eStack) : Matched g (step g s).vStack (step g s).eStack := by
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs]
    exact hr
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · rw [hvs', he] at hr
        rw [step_of_stuck_nil g s v vs hvs' hf he]
        show Matched g vs []
        cases vs with
        | nil => exact Matched.nil
        | cons w ws => cases hr
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [hvs', he'] at hr
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
        show Matched g vs es
        cases vs with
        | nil => cases hr
        | cons w ws =>
          cases hr with
          | cons ht hd tl => exact tl
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      have htail : g.tail e₀ = v :=
        (g.mem_adj v e₀).mp (findLive_some_mem hf')
      have hr' : Matched g (v :: vs) s.eStack := by rw [← hvs']; exact hr
      rw [step_of_forward g s v vs e₀ hvs' hf']
      exact Matched.cons htail rfl hr'

theorem matched_run (g : EGraph m E) (s : EState g)
    (hr : Matched g s.vStack s.eStack) (fuel : ℕ) :
    Matched g (run g s fuel).vStack (run g s fuel).eStack := by
  induction fuel generalizing s hr with
  | zero => simpa [run] using hr
  | succ n ih =>
    rw [run_succ]
    exact ih (step g s) (matched_step g s hr)

theorem matched_init (g : EGraph m E) (start : Fin m) :
    Matched g (init g start).vStack (init g start).eStack := by
  unfold init
  exact Matched.single start

/-- Bottom-of-stack invariant: the stack is empty or ends at `s0`. -/
theorem bottom_step (g : EGraph m E) (s0 : Fin m) (s : EState g)
    (hb : s.vStack = [] ∨ s.vStack.getLast? = some s0) :
    (step g s).vStack = [] ∨ (step g s).vStack.getLast? = some s0 := by
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs, hvs]
    exact Or.inl rfl
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    have hb' : s.vStack.getLast? = some s0 := by
      rcases hb with h | h
      · exact absurd h hvs
      · exact h
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · rw [step_of_stuck_nil g s v vs hvs' hf he]
        cases hvs2 : vs with
        | nil => exact Or.inl rfl
        | cons w ws =>
          refine Or.inr ?_
          have h1 : (w :: ws).getLast? = s.vStack.getLast? := by
            rw [hvs', hvs2]
            simp
          rw [h1]
          exact hb'
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
        cases hvs2 : vs with
        | nil => exact Or.inl rfl
        | cons w ws =>
          refine Or.inr ?_
          show (w :: ws).getLast? = some s0
          have h1 : (w :: ws).getLast? = s.vStack.getLast? := by
            rw [hvs', hvs2]
            simp
          rw [h1]
          exact hb'
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      rw [step_of_forward g s v vs e₀ hvs' hf']
      refine Or.inr ?_
      have h1 : (g.head e₀ :: v :: vs).getLast? = s.vStack.getLast? := by
        rw [hvs']
        simp
      rw [h1]
      exact hb'

theorem bottom_run (g : EGraph m E) (s0 : Fin m) (s : EState g)
    (hb : s.vStack = [] ∨ s.vStack.getLast? = some s0) (fuel : ℕ) :
    (run g s fuel).vStack = [] ∨ (run g s fuel).vStack.getLast? = some s0 := by
  induction fuel generalizing s hb with
  | zero => simpa [run] using hb
  | succ n ih =>
    rw [run_succ]
    exact ih (step g s) (bottom_step g s0 s hb)

theorem bottom_init (g : EGraph m E) (start : Fin m) :
    (init g start).vStack = [] ∨ (init g start).vStack.getLast? = some start := by
  unfold init
  exact Or.inr (by simp)

/-- The reversed edge stack spells a directed trail from the bottom vertex. -/
theorem matched_trail (g : EGraph m E) (v : Fin m) (vs : List (Fin m))
    (es : List (Fin E)) (s0 : Fin m) :
    ∀ (_hm : Matched g (v :: vs) es) (_hb : (v :: vs).getLast? = some s0),
    TrailEnds g.tail g.head es.reverse s0 v := by
  induction es generalizing vs v s0 with
  | nil =>
    intro hm hb
    cases vs with
    | nil =>
      have hv0 : v = s0 := by simpa using hb
      subst hv0
      exact TrailEnds.nil _
    | cons w ws => cases hm
  | cons e₀ es' ih =>
    intro hm hb
    cases vs with
    | nil => cases hm
    | cons v₁ vs' =>
      cases hm with
      | cons ht hd hm' =>
        have hb' : (v₁ :: vs').getLast? = some s0 := by
          rw [List.getLast?_cons_cons] at hb
          exact hb
        have hIH := ih v₁ vs' s0 hm' hb'
        rw [List.reverse_cons]
        have hT := trail_append_single g.tail g.head hIH ht
        rw [hd] at hT
        exact hT

/-- Used counts split over the reversed active trail plus the output. -/
theorem usedCount_eq (g : EGraph m E) (s : EState g) (e : Fin E) :
    usedCount g s e =
      edgeUse (s.eStack.reverse) e + edgeUse s.outRev e := by
  unfold usedCount edgeUse
  rw [List.countP_append, List.countP_reverse]

/-! ## Algorithm completeness: the run drains all counts and emits a closed trail -/

/-- Junction lemma: at a dead end, the emitted output must start there.
Otherwise counting out/in usage against balance forces a negative remainder. -/
theorem emit_junction (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (A O : List (Fin E)) (s0 v0 w : Fin m)
    (hA : TrailEnds g.tail g.head A s0 v0)
    (hO : TrailEnds g.tail g.head O w s0)
    (rem : Fin E → ℕ)
    (hcons : ∀ e, rem e + (edgeUse A e + edgeUse O e) = g.mult e)
    (hdead : ∀ f, g.tail f = v0 → rem f = 0)
    (hne : w ≠ v0) : False := by
  have hout : outUse g.tail A v0 + outUse g.tail O v0
      = ∑ e ∈ eOut g.tail v0, g.mult e := by
    unfold outUse
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f hf
    have hrf : rem f = 0 := hdead f (Finset.mem_filter.mp hf).2
    have hcf := hcons f
    omega
  have hin : inUse g.head A v0 + inUse g.head O v0
        + ∑ e ∈ eIn g.head v0, rem e
      = ∑ e ∈ eIn g.head v0, g.mult e := by
    unfold inUse
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    have hcf := hcons f
    omega
  have hRnn : (0 : ℤ) ≤ ((∑ e ∈ eIn g.head v0, rem e : ℕ) : ℤ) := by
    exact_mod_cast Finset.sum_nonneg (fun _ _ => Nat.zero_le _)
  have hAcount := trail_count g.tail g.head hA v0
  have hOcount := trail_count g.tail g.head hO v0
  have hbalv := hbal v0
  by_cases hw : w = v0
  · exact absurd hw hne
  · simp only [hw, ite_true, ite_false] at hAcount hOcount
    omega

/-- Output invariant: emitted edges form a trail ending at the start. -/
def OutOK (g : EGraph m E) (s0 : Fin m) (out : List (Fin E)) : Prop :=
  out = [] ∨ ∃ w, TrailEnds g.tail g.head out w s0

theorem outOK_step (g : EGraph m E) (hbal : CircBalanced g.tail g.head g.mult)
    (s0 : Fin m) (s : EState g)
    (hmat : Matched g s.vStack s.eStack)
    (hbot : s.vStack = [] ∨ s.vStack.getLast? = some s0)
    (hok : OutOK g s0 s.outRev)
    (hconsv : Conserved g s) :
    OutOK g s0 (step g s).outRev := by
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs]
    exact hok
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    have htop : s.vStack.getLast? = some s0 := by
      rcases hbot with h | h
      · exact absurd h hvs
      · exact h
    have hmat' : Matched g (v :: vs) s.eStack := by
      rw [← hvs']
      exact hmat
    have hbot' : (v :: vs).getLast? = some s0 := by
      rw [← hvs']
      exact htop
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · rw [step_of_stuck_nil g s v vs hvs' hf he]
        exact hok
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [hvs', he'] at hmat
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
        show OutOK g s0 (e₀ :: s.outRev)
        have hdead : ∀ f, g.tail f = v → getRem g s f = 0 := fun f hft =>
          findLive_none_zero hf f ((g.mem_adj v f).mpr hft)
        have hcons : ∀ e, getRem g s e + (edgeUse (e₀ :: es).reverse e + edgeUse s.outRev e) = g.mult e := by
          intro e
          have hc := hconsv e
          rw [usedCount_eq, he'] at hc
          exact hc
        cases vs with
        | nil => cases hmat
        | cons v₁ vs' =>
          have hA : TrailEnds g.tail g.head (e₀ :: es).reverse s0 v :=
            matched_trail g v (v₁ :: vs') (e₀ :: es) s0 hmat hbot'
          cases hmat with
          | cons ht hd hm' =>
            rcases hok with hold | ⟨w, hw⟩
            · -- first emit: maximal trail closes at the start
              have hle : ∀ e, edgeUse (e₀ :: es).reverse e ≤ g.mult e := by
                intro e
                have h1 := hcons e
                rw [hold] at h1
                simp only [edgeUse_nil, Nat.add_zero] at h1
                omega
              have hstuck : ∀ e ∈ eOut g.tail v, edgeUse (e₀ :: es).reverse e = g.mult e := by
                intro e he
                have hrem : getRem g s e = 0 := hdead e (Finset.mem_filter.mp he).2
                have h1 := hcons e
                rw [hold] at h1
                simp only [edgeUse_nil, Nat.add_zero] at h1
                omega
              have hveq : v = s0 :=
                maximal_end_start g.tail g.head hbal hA hle hstuck
              have hTe : TrailEnds g.tail g.head [] (g.head e₀) s0 := by
                rw [hd, hveq]
                exact TrailEnds.nil _
              refine Or.inr ⟨g.tail e₀, ?_⟩
              rw [hold]
              exact TrailEnds.cons e₀ [] _ _ rfl hTe
            · -- subsequent emit: junction with the parked output
              by_cases hwv : w = v
              · have hT : TrailEnds g.tail g.head s.outRev (g.head e₀) s0 := by
                  rw [hd, ← hwv]
                  exact hw
                exact Or.inr ⟨g.tail e₀, TrailEnds.cons e₀ _ _ _ rfl hT⟩
              · have hF : False :=
                  emit_junction g hbal (e₀ :: es).reverse s.outRev s0 v w hA hw (getRem g s) hcons hdead hwv
                exact hF.elim
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      rw [step_of_forward g s v vs e₀ hvs' hf']
      exact hok

theorem outOK_run (g : EGraph m E) (hbal : CircBalanced g.tail g.head g.mult)
    (s0 : Fin m) (s : EState g)
    (hmat : Matched g s.vStack s.eStack)
    (hbot : s.vStack = [] ∨ s.vStack.getLast? = some s0)
    (hok : OutOK g s0 s.outRev)
    (hconsv : Conserved g s) (fuel : ℕ) :
    OutOK g s0 (run g s fuel).outRev := by
  induction fuel generalizing s hmat hbot hok hconsv with
  | zero => simpa [run] using hok
  | succ n ih =>
    rw [run_succ]
    exact ih (step g s) (matched_step g s hmat) (bottom_step g s0 s hbot)
      (outOK_step g hbal s0 s hmat hbot hok hconsv) (step_conserved g s hconsv)

/-! ## Run monotonicity, pop tracking, and head exhaustion -/

/-- Remaining counters only decrease along a step. -/
theorem rem_le_step (g : EGraph m E) (s : EState g) (e : Fin E) :
    getRem g (step g s) e ≤ getRem g s e := by
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs]
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · rw [step_of_stuck_nil g s v vs hvs' hf he]
        exact Nat.le_refl _
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
        exact Nat.le_refl _
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      rw [getRem_step_forward g s v vs e₀ hvs' hf' e]
      by_cases hx : e = e₀
      · subst hx
        simp only [ite_true]
        exact Nat.sub_le _ _
      · rw [ite_eq_right hx]

/-- Remaining counters only decrease along a run. -/
theorem rem_le_run (g : EGraph m E) (s : EState g) (fuel : ℕ) (e : Fin E) :
    getRem g (run g s fuel) e ≤ getRem g s e := by
  induction fuel generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [run_succ]
    exact Nat.le_trans (ih (step g s)) (rem_le_step g s e)

/-- A vertex on the stack is eventually popped with a dead top. -/
theorem stack_mem_popped (g : EGraph m E) (s : EState g) (T : ℕ) :
    ∀ (u : Fin m) (_hmem : u ∈ s.vStack) (_hempty : (run g s T).vStack = []),
    ∃ j vs', j < T ∧ (run g s j).vStack = u :: vs' ∧ findLive g (run g s j) u = none := by
  induction T generalizing s with
  | zero =>
    intro u hmem hempty
    rw [run_zero] at hempty
    rw [hempty] at hmem
    simp at hmem
  | succ k ih =>
    intro u hmem hempty
    rw [run_succ] at hempty
    by_cases hvs : s.vStack = []
    · rw [hvs] at hmem
      simp at hmem
    · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
      by_cases hf : findLive g s v = none
      · -- stuck: either pop u now or u survives the pop
        rw [hvs'] at hmem
        rcases List.mem_cons.mp hmem with h | hmem'
        · -- popped now
          have h1 : (run g s 0).vStack = u :: vs := by
            rw [h]
            exact hvs'
          have h2 : findLive g (run g s 0) u = none := by
            rw [h]
            exact hf
          exact ⟨0, vs, Nat.zero_lt_succ _, h1, h2⟩
        · have hnew : (step g s).vStack = vs := by
            by_cases he : s.eStack = []
            · rw [step_of_stuck_nil g s v vs hvs' hf he]
            · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
              rw [step_of_stuck_cons g s v vs e₀ es hvs' hf he']
          have hmem2 : u ∈ (step g s).vStack := by
            rw [hnew]
            exact hmem'
          obtain ⟨j, vs', hj, hvsj, hfj⟩ := ih (step g s) u hmem2 hempty
          refine ⟨j + 1, vs', by omega, ?_, ?_⟩
          · show (run g (step g s) j).vStack = u :: vs'
            exact hvsj
          · show findLive g (run g (step g s) j) u = none
            exact hfj
      · -- forward: u stays on the grown stack
        obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
        have hnew : (step g s).vStack = g.head e₀ :: v :: vs := by
          rw [step_of_forward g s v vs e₀ hvs' hf']
        rw [hvs'] at hmem
        have hmem2 : u ∈ (step g s).vStack := by
          rw [hnew]
          rcases List.mem_cons.mp hmem with h | hmem'
          · subst h
            simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem')
        obtain ⟨j, vs', hj, hvsj, hfj⟩ := ih (step g s) u hmem2 hempty
        refine ⟨j + 1, vs', by omega, ?_, ?_⟩
        · show (run g (step g s) j).vStack = u :: vs'
          exact hvsj
        · show findLive g (run g (step g s) j) u = none
          exact hfj

/-- Exhaustion invariant: every emitted edge's head has no remaining out-edges. -/
def HeadsDead (g : EGraph m E) (s : EState g) : Prop :=
  ∀ f ∈ s.outRev, ∀ e, g.tail e = g.head f → getRem g s e = 0

theorem headsDead_step (g : EGraph m E) (s : EState g)
    (hmat : Matched g s.vStack s.eStack)
    (hhd : HeadsDead g s) : HeadsDead g (step g s) := by
  by_cases hvs : s.vStack = []
  · rw [step_of_nil g s hvs]
    exact hhd
  · obtain ⟨v, vs, hvs'⟩ := List.exists_cons_of_ne_nil hvs
    rw [hvs'] at hmat
    by_cases hf : findLive g s v = none
    · by_cases he : s.eStack = []
      · rw [step_of_stuck_nil g s v vs hvs' hf he]
        intro f hf e he'
        exact hhd f hf e he'
      · obtain ⟨e₀, es, he'⟩ := List.exists_cons_of_ne_nil he
        rw [he'] at hmat
        cases vs with
        | nil => cases hmat
        | cons v₁ vs' =>
          cases hmat with
          | cons ht hd hm' =>
            rw [step_of_stuck_cons g s v (v₁ :: vs') e₀ es hvs' hf he']
            intro f hfm e htm
            have hf2 : f ∈ e₀ :: s.outRev := hfm
            by_cases hfe : f = e₀
            · have htv : g.tail e = v := by
                rw [hfe] at htm
                rw [hd] at htm
                exact htm
              exact findLive_none_zero hf e ((g.mem_adj v e).mpr htv)
            · have hf' : f ∈ s.outRev := by
                rcases List.mem_cons.mp hf2 with h | h
                · exact absurd h hfe
                · exact h
              exact hhd f hf' e htm
    · obtain ⟨e₀, hf'⟩ := Option.ne_none_iff_exists'.mp hf
      have hout : (step g s).outRev = s.outRev := by
        rw [step_of_forward g s v vs e₀ hvs' hf']
      have hget := fun e => getRem_step_forward g s v vs e₀ hvs' hf' e
      intro f hf e he'
      rw [hout] at hf
      rw [hget]
      by_cases hxe : e = e₀
      · rw [hxe] at he' ⊢
        have h0 : getRem g s e₀ = 0 := hhd f hf e₀ he'
        have hpos : 0 < getRem g s e₀ := findLive_some_pos hf'
        simp only [ite_true]
        omega
      · rw [ite_eq_right hxe]
        exact hhd f hf e he'

theorem headsDead_run (g : EGraph m E) (s : EState g)
    (hmat : Matched g s.vStack s.eStack)
    (hhd : HeadsDead g s) (fuel : ℕ) :
    HeadsDead g (run g s fuel) := by
  induction fuel generalizing s hmat hhd with
  | zero => simpa [run] using hhd
  | succ n ih =>
    rw [run_succ]
    exact ih (step g s) (matched_step g s hmat) (headsDead_step g s hmat hhd)

/-! ## Endgame: drained runs emit exact closed trails -/

/-- Used counts equal outRev counts when the edge stack is empty. -/
theorem usedCount_eq_empty (g : EGraph m E) (s : EState g) (he : s.eStack = []) :
    ∀ e, usedCount g s e = edgeUse s.outRev e := by
  intro e
  unfold usedCount edgeUse
  rw [he]
  rfl

/-- The output trail starts at the start vertex. -/
theorem outRev_starts (g : EGraph m E) (hbal : CircBalanced g.tail g.head g.mult)
    (s : EState g) (s0 : Fin m) (w : Fin m)
    (hw : TrailEnds g.tail g.head s.outRev w s0)
    (hcons : Conserved g s)
    (hU : ∀ e, usedCount g s e = edgeUse s.outRev e)
    (hexh : ∀ f, g.tail f = s0 → getRem g s f = 0) : w = s0 := by
  by_contra hne
  have hout : outUse g.tail s.outRev s0 = ∑ e ∈ eOut g.tail s0, g.mult e := by
    unfold outUse
    apply Finset.sum_congr rfl
    intro e he
    have hr : getRem g s e = 0 := hexh e (Finset.mem_filter.mp he).2
    have hc := hcons e
    rw [hU e, hr] at hc
    omega
  have hin : inUse g.head s.outRev s0 + ∑ e ∈ eIn g.head s0, getRem g s e
      = ∑ e ∈ eIn g.head s0, g.mult e := by
    unfold inUse
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have hc := hcons e
    rw [hU e] at hc
    omega
  have hRnn : (0 : ℤ) ≤ ((∑ e ∈ eIn g.head s0, getRem g s e : ℕ) : ℤ) := by
    exact_mod_cast Finset.sum_nonneg (fun _ _ => Nat.zero_le _)
  have hcount := trail_count g.tail g.head hw s0
  have hbalv := hbal s0
  simp only [hne, ite_true, ite_false] at hcount
  omega

/-! ## Drained end-game: the actual run emits an exact closed trail -/

/-- Remaining counters are monotone over an interval. -/
theorem rem_le_of_le (g : EGraph m E) (s : EState g) (a b : ℕ) (hab : a ≤ b)
    (e : Fin E) : getRem g (run g s b) e ≤ getRem g (run g s a) e := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hab
  rw [run_add]
  exact rem_le_run g (run g s a) k e

/-- The initial state has no emitted edges, so exhaustion holds vacuously. -/
theorem headsDead_init (g : EGraph m E) (start : Fin m) : HeadsDead g (init g start) := by
  intro f hf
  simp [init] at hf

/-- Closed-trail and exact-count certificate for a drained state.
The output is closed at `s0` and spells every edge exactly its multiplicity,
once all remainders vanish. Leftover edges are ruled out by connectivity:
an unused edge would touch the visited trail (via `search_incident`),
contradicting exhaustion (out-edges) or residual balance (in-edges). -/
theorem drained_closed_exact (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (s : EState g) (s0 : Fin m) (e₀ : Fin E)
    (hstart : g.tail e₀ = s0) (hpos : 0 < g.mult e₀)
    (_hempty : s.vStack = [])
    (heempty : s.eStack = [])
    (hcons : Conserved g s)
    (hok : OutOK g s0 s.outRev)
    (hhd : HeadsDead g s)
    (hexh : ∀ f, g.tail f = s0 → getRem g s f = 0) :
    (∀ e, getRem g s e = 0) ∧
    (TrailEnds g.tail g.head s.outRev s0 s0) ∧
    (∀ e, s.outRev.countP (fun y => decide (y = e)) = g.mult e) := by
  have hU : ∀ e, usedCount g s e = edgeUse s.outRev e :=
    usedCount_eq_empty g s heempty
  have hcons' : ∀ e, getRem g s e + edgeUse s.outRev e = g.mult e := by
    intro e
    have hc := hcons e
    rw [hU e] at hc
    exact hc
  have pos_of_mem : ∀ f, f ∈ s.outRev → 0 < edgeUse s.outRev f := by
    intro f hf
    by_contra hc
    have hz : edgeUse s.outRev f = 0 := by omega
    unfold edgeUse at hz
    rw [List.countP_eq_zero] at hz
    have h2 := hz f hf
    simp at h2
  have hmem : e₀ ∈ s.outRev := by
    by_contra hc
    have hz : edgeUse s.outRev e₀ = 0 := by
      unfold edgeUse
      rw [List.countP_eq_zero]
      intro a ha hpa
      exact hc ((of_decide_eq_true hpa) ▸ ha)
    have h1 := hcons' e₀
    have hr := hexh e₀ hstart
    omega
  have hws0 : ∀ w (hw : TrailEnds g.tail g.head s.outRev w s0), w = s0 :=
    fun w hw => outRev_starts g hbal s s0 w hw hcons hU hexh
  rcases hok with hold | ⟨w, hw⟩
  · exfalso
    rw [hold] at hmem
    exact List.not_mem_nil hmem
  · have hws : w = s0 := hws0 w hw
    have hclosed : TrailEnds g.tail g.head s.outRev s0 s0 := hws ▸ hw
    have hbalu : ∀ v, (∑ e ∈ eOut g.tail v, edgeUse s.outRev e)
        = ∑ e ∈ eIn g.head v, edgeUse s.outRev e :=
      fun v => trail_closed_balanced g.tail g.head hclosed v
    have hle : ∀ e, edgeUse s.outRev e ≤ g.mult e := by
      intro e
      have hc := hcons' e
      omega
    have hbalR := balanced_sub g.tail g.head hbal hbalu hle
    have hbalR' : ∀ v, (∑ e ∈ eOut g.tail v, (g.mult e - edgeUse s.outRev e))
        = ∑ e ∈ eIn g.head v, (g.mult e - edgeUse s.outRev e) :=
      fun v => hbalR v
    have hzero : ∀ e, getRem g s e = 0 := by
      by_contra hcon
      simp only [not_forall] at hcon
      obtain ⟨eStar, hStar⟩ := hcon
      have hposR : 0 < getRem g s eStar := Nat.pos_of_ne_zero hStar
      have hqpos : 0 < g.mult eStar := by
        have hc := hcons' eStar
        omega
      have hsuppStar : eStar ∈ supp := (hsupp eStar).mpr hqpos
      have hmemT : TVerts g.tail g.head s.outRev s0 :=
        ⟨e₀, hmem, Or.inl hstart⟩
      have hpath : ∃ P, UPath g.tail g.head supp P (g.tail eStar) s0 :=
        hconn _ _ ⟨eStar, hsuppStar, Or.inl rfl⟩ ⟨e₀, (hsupp e₀).mpr hpos, Or.inl hstart⟩
      obtain ⟨P, hP⟩ := hpath
      have hrem : edgeUse s.outRev eStar < g.mult eStar := by
        have hc := hcons' eStar
        omega
      obtain ⟨e₁, u₁, hrem1, hinc, hvisit⟩ :=
        search_incident g.tail g.head hle supp (fun e he => (hsupp e).mp he) eStar hrem rfl hP hmemT
      obtain ⟨f, hfmem, hforh⟩ := hvisit
      have hexh_u : ∀ x, g.tail x = u₁ → getRem g s x = 0 := by
        intro x hx
        rcases hforh with htail | hhead
        · have hout1 : 0 < outUse g.tail s.outRev u₁ := by
            have h1 : edgeUse s.outRev f ≤ outUse g.tail s.outRev u₁ := by
              apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail⟩
            have h2 := pos_of_mem f hfmem
            omega
          have hin1 : 0 < inUse g.head s.outRev u₁ := by
            have hb := trail_closed_balanced g.tail g.head hclosed u₁
            omega
          obtain ⟨gg, hggmem, hggpos⟩ : ∃ gg, gg ∈ eIn g.head u₁ ∧ 0 < edgeUse s.outRev gg := by
            by_contra hcon
            have hall : ∀ gg ∈ eIn g.head u₁, edgeUse s.outRev gg = 0 := by
              intro gg hg
              by_contra hne
              exact hcon ⟨gg, hg, Nat.pos_of_ne_zero hne⟩
            have hsum0 : inUse g.head s.outRev u₁ = 0 := by
              unfold inUse
              exact Finset.sum_eq_zero hall
            omega
          have hggO : gg ∈ s.outRev := by
            by_contra hc
            have hz : edgeUse s.outRev gg = 0 := by
              unfold edgeUse
              rw [List.countP_eq_zero]
              intro a ha hpa
              exact hc ((of_decide_eq_true hpa) ▸ ha)
            omega
          exact hhd gg hggO x (by rw [(Finset.mem_filter.mp hggmem).2]; exact hx)
        · exact hhd f hfmem x (by rw [hhead]; exact hx)
      rcases hinc with htail1 | hhead1
      · have hr0 : getRem g s e₁ = 0 := hexh_u e₁ htail1
        have hc := hcons' e₁
        omega
      · have hR : ∀ e, g.mult e - edgeUse s.outRev e = getRem g s e := by
          intro e
          have hc := hcons' e
          omega
        have houtR : ∑ e ∈ eOut g.tail u₁, (g.mult e - edgeUse s.outRev e) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          rw [hR e]
          exact hexh_u e (Finset.mem_filter.mp he).2
        have hinR := hbalR' u₁
        rw [houtR] at hinR
        have hmemR1 : e₁ ∈ eIn g.head u₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead1⟩
        have hR1le : g.mult e₁ - edgeUse s.outRev e₁
            ≤ ∑ e ∈ eIn g.head u₁, (g.mult e - edgeUse s.outRev e) :=
          Finset.single_le_sum (f := fun e => g.mult e - edgeUse s.outRev e) (fun _ _ => Nat.zero_le _) hmemR1
        have hR1pos : 0 < g.mult e₁ - edgeUse s.outRev e₁ := by omega
        omega
    have hexact : ∀ e, s.outRev.countP (fun y => decide (y = e)) = g.mult e := by
      intro e
      have hc := hcons' e
      have hz := hzero e
      unfold edgeUse at hc
      omega
    exact ⟨hzero, hclosed, hexact⟩

/-- The run from a positive-edge tail drains and emits an exact closed trail. -/
theorem run_closed_exact (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀) :
    (∀ e, getRem g (run g (init g (g.tail e₀)) (2 * total g + 1)) e = 0) ∧
    (TrailEnds g.tail g.head (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev (g.tail e₀) (g.tail e₀)) ∧
    (∀ e, (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev.countP (fun y => decide (y = e)) = g.mult e) := by
  have hemptyV : (run g (init g (g.tail e₀)) (2 * total g + 1)).vStack = [] :=
    init_run_empty g (g.tail e₀)
  have hcons : Conserved g (run g (init g (g.tail e₀)) (2 * total g + 1)) :=
    conserved_run g _ (init_conserved g _) _
  have heempty : (run g (init g (g.tail e₀)) (2 * total g + 1)).eStack = [] := by
    have hrel := stackRel_run g (init g (g.tail e₀)) (init_stackRel g _) (2 * total g + 1)
    unfold StackRel at hrel
    rw [hemptyV] at hrel
    rcases hrel with ⟨_, he⟩ | ⟨hcon, _⟩
    · exact he
    · simp at hcon
  have hok : OutOK g (g.tail e₀) (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev :=
    outOK_run g hbal _ _ (matched_init g _) (bottom_init g _) (Or.inl rfl) (init_conserved g _) _
  have hhd : HeadsDead g (run g (init g (g.tail e₀)) (2 * total g + 1)) :=
    headsDead_run g _ (matched_init g _) (headsDead_init g _) _
  have hexh : ∀ f, g.tail f = g.tail e₀ → getRem g (run g (init g (g.tail e₀)) (2 * total g + 1)) f = 0 := by
    intro f hf
    obtain ⟨j, vs', hj, hvsj, hfj⟩ :=
      stack_mem_popped g (init g (g.tail e₀)) (2 * total g + 1) (g.tail e₀) (by simp [init]) hemptyV
    have h0 : getRem g (run g (init g (g.tail e₀)) j) f = 0 :=
      findLive_none_zero hfj f ((g.mem_adj _ f).mpr hf)
    have hle := rem_le_of_le g (init g (g.tail e₀)) j (2 * total g + 1) (by omega) f
    omega
  exact drained_closed_exact g hbal supp hsupp hconn _ _ e₀ rfl hpos hemptyV heempty hcons hok hhd hexh

/-- The run output passes the linear certificate checker. -/
theorem run_checkTour (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀) :
    checkTour g (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev (g.tail e₀) = true := by
  obtain ⟨hzero, hclosed, hexact⟩ :=
    run_closed_exact g hbal supp hsupp hconn e₀ hpos
  have hlen : (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev.length = total g := by
    unfold total
    rw [length_eq_sum_edgeUse]
    apply Finset.sum_congr rfl
    intro e _
    exact hexact e
  have hcounts : checkCounts g (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev = true := by
    unfold checkCounts countOK
    rw [List.all_eq_true]
    intro e _
    simp only [decide_eq_true_eq]
    rw [histOf_get]
    exact hexact e
  have hadj : checkAdj g (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev (g.tail e₀) = true :=
    checkAdj_of_trail g _ _ _ hclosed
  have hend : endOf g (g.tail e₀) (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev = g.tail e₀ :=
    endOf_of_trail g _ _ _ hclosed
  unfold checkTour
  rw [hadj, hend, hlen, hcounts]
  simp
#print axioms step_conserved
#print axioms conserved_run
#print axioms run_empty_of_fuel
#print axioms init_run_empty
#print axioms drained_exact
#print axioms adj_length_le
#print axioms checkTour_sound
#print axioms checker_complete
#print axioms rem_le_of_le
#print axioms headsDead_init
#print axioms drained_closed_exact
#print axioms run_closed_exact
#print axioms run_checkTour

end AssemblyP1.CleanStackEuler
