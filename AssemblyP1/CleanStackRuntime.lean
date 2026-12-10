import AssemblyP1.CleanStackEuler
import AssemblyP1.CleanDenseAdjacency
import AssemblyP1.CleanStackSpelling
import AssemblyP1.CleanWeightedWorkBounds

/-! Operation accounting for the concrete weighted Euler traversal (issue #506,
clean milestone).

The budget is not an independent closed form: `stepCost` is defined by the same
case analysis as `step` (row search, remainder update, stack pushes/pops,
output push), and `runCost` is a recursion over the actual execution
`run g s fuel`, one `stepCost` per real step. The bounds below then count the
operations that actually happen:

* one-time adjacency setup stores exactly `E` entries (`adj_sum_length`),
  plus `m + 1` row initializations (`CleanDenseAdjacency.rowsWork`);
* a row search examines at most four entries when every row has length at
  most four, and a failed search examines the whole row;
* a forward step updates one remainder cell and pushes one edge and one
  vertex; a backtracking step pops one vertex and optionally pops one edge
  into the output;
* the certificate checker walks the tour once for adjacency, once for the
  endpoint, once for the histogram, and compares `E` counts;
* spelling materializes one first symbol per edge.

Under a degree-`≤ 4` row bound the traversal costs at most `7` operations per
step, hence `7 * (2h + 1)` for the `2h + 1` fuel, and the drained pipeline
(setup, traversal, checker, spelling) is `O(E + K + h)`.
-/

namespace AssemblyP1.CleanStackRuntime

open AssemblyP1.PopulationReduction
open AssemblyP1.CleanStackEuler
open scoped BigOperators

variable {m E : ℕ}

/-! ## One-time adjacency setup -/

/-- The adjacency lists store exactly one entry per edge: every edge occurs
in the row of its tail and rows are duplicate-free. This is the materialized
cost of the one-time setup, counted as insertions. -/
theorem adj_sum_length (g : EGraph m E) :
    (∑ v : Fin m, (g.adj v).length) = E := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin E)))
    (t := (Finset.univ : Finset (Fin m)))
    (f := g.tail) (fun x _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  calc (∑ v : Fin m, (g.adj v).length)
      = ∑ v : Fin m, (Finset.univ.filter (fun a => g.tail a = v)).card := by
        apply Finset.sum_congr rfl
        intro v _
        have hfilter :
            (Finset.univ.filter (fun a => g.tail a = v)) = (g.adj v).toFinset := by
          ext a
          rw [Finset.mem_filter, List.mem_toFinset, g.mem_adj]
          simp
        rw [hfilter, List.toFinset_card_of_nodup (g.nodup_adj v)]
    _ = E := hcard.symm

/-- Setup work: `m + 1` row initializations plus `E` insertions, matching
the array-backed construction. -/
theorem setup_work_eq :
    AssemblyP1.CleanDenseAdjacency.rowsWork m E = m + 1 + E := rfl

/-! ## Row search examinations -/

/-- Number of list entries inspected by a linear `find?`: one per element
until the predicate first succeeds. -/
def examCountP {α : Type} (p : α → Bool) : List α → ℕ
  | [] => 0
  | a :: as => 1 + (if p a = true then 0 else examCountP p as)

/-- Examinations performed by the actual adjacency-row search of `v`. -/
def examCount (g : EGraph m E) (s : EState g) (v : Fin m) : ℕ :=
  examCountP (fun e => decide (0 < getRem g s e)) (g.adj v)

theorem examCountP_le_length {α : Type} (p : α → Bool) (l : List α) :
    examCountP p l ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [examCountP]
    cases h : p a with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      omega

/-- A failed search examines the entire row. -/
theorem examCountP_eq_length_of_find?_eq_none {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.find? p = none → examCountP p l = l.length := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h
    simp only [examCountP]
    cases hp : p a with
    | true =>
      simp only [List.find?_cons, hp] at h
      cases h
    | false =>
      simp only [List.find?_cons, hp] at h
      simp only [Bool.false_eq_true, ite_false]
      rw [ih h]
      simp only [List.length_cons]
      omega

/-- A successful search examines a prefix plus the found element. -/
theorem examCountP_eq_succ_of_find?_eq_some {α : Type} (p : α → Bool) :
    ∀ {l : List α} {e : α}, l.find? p = some e →
      ∃ pre suf, l = pre ++ e :: suf ∧ examCountP p l = pre.length + 1 := by
  intro l
  induction l with
  | nil => intro e h; cases h
  | cons a as ih =>
    intro e h
    simp only [examCountP]
    cases hp : p a with
    | true =>
      simp only [List.find?_cons, hp] at h
      cases h
      exact ⟨[], as, rfl, by simp⟩
    | false =>
      simp only [List.find?_cons, hp] at h
      obtain ⟨pre, suf, hsplit, hcount⟩ := ih h
      refine ⟨a :: pre, suf, ?_, ?_⟩
      · rw [hsplit, List.cons_append]
      · simp only [Bool.false_eq_true, ite_false, hcount, List.length_cons]
        omega

theorem examCount_adj_le_length (g : EGraph m E) (s : EState g) (v : Fin m) :
    examCount g s v ≤ (g.adj v).length :=
  examCountP_le_length _ _

/-- Under a degree-`≤ 4` row bound the actual row search examines at most
four entries. -/
theorem examCount_adj_le_four (g : EGraph m E) (s : EState g)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) (v : Fin m) :
    examCount g s v ≤ 4 :=
  (examCount_adj_le_length g s v).trans (hdeg v)

/-- A dead row is examined in full. -/
theorem examCount_adj_eq_length_of_findLive_none (g : EGraph m E) (s : EState g)
    {v : Fin m} (hf : findLive g s v = none) :
    examCount g s v = (g.adj v).length :=
  examCountP_eq_length_of_find?_eq_none _ hf

/-- A live row search stops after a prefix and the found edge. -/
theorem examCount_adj_eq_succ_of_findLive_some (g : EGraph m E) (s : EState g)
    {v : Fin m} {e : Fin E} (hf : findLive g s v = some e) :
    ∃ pre suf, g.adj v = pre ++ e :: suf ∧ examCount g s v = pre.length + 1 :=
  examCountP_eq_succ_of_find?_eq_some _ hf

/-! ## Step and run accounting -/

/-- Operations of one stack step, mirroring `step`:

* empty vertex stack: nothing;
* forward: row examinations, one remainder update, one edge push, one
  vertex push (3 operations);
* backtrack with empty edge stack: row examinations plus one vertex pop;
* backtrack with a nonempty edge stack: row examinations, one vertex pop,
  one edge pop, one output push (3 operations). -/
def stepCost (g : EGraph m E) (s : EState g) : ℕ :=
  match s.vStack with
  | [] => 0
  | v :: _ =>
    examCount g s v +
      match findLive g s v with
      | some _ => 3
      | none =>
        match s.eStack with
        | [] => 1
        | _ :: _ => 3

/-- Cost of the actual run: one `stepCost` per real recursive step. -/
def runCost (g : EGraph m E) (s : EState g) : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepCost g s + runCost g (step g s) n

theorem stepCost_forward (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = some e₀) :
    stepCost g s = examCount g s v + 3 := by
  unfold stepCost
  rw [hvs]
  simp only
  rw [hf]

theorem stepCost_stuck_nil (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = []) :
    stepCost g s = examCount g s v + 1 := by
  unfold stepCost
  rw [hvs]
  simp only
  rw [hf]
  simp only
  rw [he]

theorem stepCost_stuck_cons (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E) (es : List (Fin E))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = e₀ :: es) :
    stepCost g s = examCount g s v + 3 := by
  unfold stepCost
  rw [hvs]
  simp only
  rw [hf]
  simp only
  rw [he]

/-- A single step costs at most seven operations under the degree bound. -/
theorem stepCost_le (g : EGraph m E) (s : EState g)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) :
    stepCost g s ≤ 7 := by
  cases h : s.vStack with
  | nil =>
    unfold stepCost
    rw [h]
    simp
  | cons v vs =>
    unfold stepCost
    rw [h]
    simp only
    have h4 := examCount_adj_le_four g s hdeg v
    split
    · omega
    · split <;> omega

/-- The run cost splits at any intermediate fuel. -/
theorem runCost_add (g : EGraph m E) (s : EState g) (a b : ℕ) :
    runCost g s (a + b) = runCost g s a + runCost g (run g s a) b := by
  induction a generalizing s with
  | zero => simp [runCost, run]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1]
    simp only [runCost]
    rw [ih (step g s)]
    rw [run_succ]
    omega

/-- The traversal performs at most seven operations per fuel step. -/
theorem runCost_le (g : EGraph m E) (hdeg : ∀ v, (g.adj v).length ≤ 4)
    (s : EState g) (fuel : ℕ) :
    runCost g s fuel ≤ 7 * fuel := by
  induction fuel generalizing s with
  | zero => simp [runCost]
  | succ n ih =>
    show stepCost g s + runCost g (step g s) n ≤ 7 * (n + 1)
    have h1 := stepCost_le g s hdeg
    have h2 := ih (step g s)
    omega

/-! ## What each step actually does to the state -/

/-- A forward step pushes one vertex and one edge, updates exactly one
remainder cell, and leaves the output unchanged. -/
theorem forward_effects (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E)
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = some e₀) :
    (step g s).vStack.length = s.vStack.length + 1 ∧
    (step g s).eStack.length = s.eStack.length + 1 ∧
    (step g s).outRev = s.outRev ∧
    getRem g (step g s) e₀ + 1 = getRem g s e₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step_of_forward g s v vs e₀ hvs hf, hvs]; simp
  · rw [step_of_forward g s v vs e₀ hvs hf]; simp
  · rw [step_of_forward g s v vs e₀ hvs hf]
  · rw [getRem_step_forward g s v vs e₀ hvs hf e₀]
    have hpos := findLive_some_pos hf
    simp
    omega

/-- A backtracking step with an empty edge stack pops exactly one vertex. -/
theorem backtrack_nil_effects (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = []) :
    (step g s).vStack = vs ∧ (step g s).eStack = [] ∧
      (step g s).outRev = s.outRev := by
  rw [step_of_stuck_nil g s v vs hvs hf he]
  exact ⟨rfl, rfl, rfl⟩

/-- A backtracking step with a nonempty edge stack pops one vertex, pops one
edge, and pushes it to the output. -/
theorem backtrack_cons_effects (g : EGraph m E) (s : EState g)
    (v : Fin m) (vs : List (Fin m)) (e₀ : Fin E) (es : List (Fin E))
    (hvs : s.vStack = v :: vs) (hf : findLive g s v = none)
    (he : s.eStack = e₀ :: es) :
    (step g s).vStack = vs ∧ (step g s).eStack = es ∧
      (step g s).outRev = e₀ :: s.outRev := by
  rw [step_of_stuck_cons g s v vs e₀ es hvs hf he]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Certificate checker accounting -/

/-- One edge comparison per tour edge in the adjacency check. -/
def checkAdjCost (g : EGraph m E) : List (Fin E) → Fin m → ℕ
  | [], _ => 0
  | e :: rest, _ => 1 + checkAdjCost g rest (g.head e)

theorem checkAdjCost_eq_length (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) :
    checkAdjCost g T cur = T.length := by
  induction T generalizing cur with
  | nil => rfl
  | cons e rest ih =>
    simp only [checkAdjCost, ih, List.length_cons]
    omega

/-- One edge per step when walking the tour endpoint. -/
def endOfCost (g : EGraph m E) : Fin m → List (Fin E) → ℕ
  | _, [] => 0
  | _, e :: rest => 1 + endOfCost g (g.head e) rest

theorem endOfCost_eq_length (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) :
    endOfCost g cur T = T.length := by
  induction T generalizing cur with
  | nil => rfl
  | cons e rest ih =>
    simp only [endOfCost, ih, List.length_cons]
    omega

/-- One array update per tour edge when building the count histogram. -/
def histCost : List (Fin E) → ℕ
  | [] => 0
  | _ :: rest => 1 + histCost rest

theorem histCost_eq_length (T : List (Fin E)) : histCost T = T.length := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    simp only [histCost, ih, List.length_cons]
    omega

/-- Work of the certificate checker: adjacency walk, endpoint walk, the
length comparison, the histogram, and one comparison per edge ID. -/
def checkerCost (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) : ℕ :=
  checkAdjCost g T cur + endOfCost g cur T + 1 + (histCost T + E)

theorem checkerCost_eq (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) :
    checkerCost g T cur = 3 * T.length + 1 + E := by
  unfold checkerCost
  rw [checkAdjCost_eq_length, endOfCost_eq_length, histCost_eq_length]
  omega

/-! ## Spell accounting -/

/-- Two operations per element: one map step and one array push. Applied
to the tour, one element is one read, so the read list has the tour's length. -/
def spellCost {α : Type} : List α → ℕ
  | [] => 0
  | _ :: rest => 2 + spellCost rest

theorem spellCost_eq {α : Type} (T : List α) : spellCost T = 2 * T.length := by
  induction T with
  | nil => rfl
  | cons a rest ih => simp [spellCost, ih, List.length_cons]; omega

/-- Spelling an actual tour keeps its length: the genome has one window per
edge of the tour. -/
theorem spell_output_length {L : ℕ} (hL : 0 < L)
    (T : List (AssemblyP1.ResearchQuestions.DNARead L)) (hT : 0 < T.length)
    (s : AssemblyP1.ResearchQuestions.DNARead (L - 1))
    (ht : TrailEnds AssemblyP1.OrientedRigidity.winPrefix
      AssemblyP1.OrientedRigidity.winSuffix T s s) :
    (AssemblyP1.CleanStackSpelling.spell L T).len = T.length :=
  (AssemblyP1.CleanStackSpelling.spell_correct L hL T hT s ht).1

/-! ## Combined clean pipeline bound -/

/-- Work of the clean pipeline on the actual run: one-time setup, actual
traversal, certificate checking of its output, and spelling. -/
def cleanWork (g : EGraph m E) (start : Fin m) : ℕ :=
  (m + 1 + E) +
    runCost g (init g start) (2 * total g + 1) +
    checkerCost g (run g (init g start) (2 * total g + 1)).outRev start +
    spellCost (run g (init g start) (2 * total g + 1)).outRev

/-- Traversal work on the real run is at most seven operations per step,
i.e. `14h + 7` for the `2h + 1` fuel bound. -/
theorem traversal_cost_le (g : EGraph m E) (start : Fin m)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) :
    runCost g (init g start) (2 * total g + 1) ≤ 14 * total g + 7 := by
  have h := runCost_le g hdeg (init g start) (2 * total g + 1)
  omega

/-- Output length of the drained run: the emitted trail has exactly `h`
edges, matching the total multiplicity. -/
theorem drained_output_length (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀) :
    (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev.length = total g := by
  obtain ⟨-, -, hexact⟩ := run_closed_exact g hbal supp hsupp hconn e₀ hpos
  unfold total
  rw [length_eq_sum_edgeUse]
  apply Finset.sum_congr rfl
  intro e _
  exact hexact e

/-- Checker work on the drained output: three walks over `h` edges plus the
`E` count comparisons. -/
theorem checker_cost_drained (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀) :
    checkerCost g (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev
        (g.tail e₀) = 3 * total g + 1 + E := by
  rw [checkerCost_eq, drained_output_length g hbal supp hsupp hconn e₀ hpos]

/-- **Clean runtime bound.** For the actual run started at the tail of a
positive edge on a balanced, weakly-connected support, with rows of degree at
most four, the whole pipeline costs `O(E + K + h)`: at most
`K + 2E + 19h + 9` with `K = m` vertices, `E` edges and `h = total g`. -/
theorem clean_runtime_bound (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) :
    cleanWork g (g.tail e₀) ≤ m + 2 * E + 19 * total g + 9 := by
  have hlen := drained_output_length g hbal supp hsupp hconn e₀ hpos
  have hrun := runCost_le g hdeg (init g (g.tail e₀)) (2 * total g + 1)
  have hcheck := checker_cost_drained g hbal supp hsupp hconn e₀ hpos
  have hspell : spellCost (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev
      = 2 * total g := by
    rw [spellCost_eq, hlen]
  unfold cleanWork
  omega

/-! ## Degree bridge to the actual weighted realizer graph -/

open AssemblyP1.CleanObservedGraph AssemblyP1.CleanVertexIndex
  AssemblyP1.CleanWeightedRealizer AssemblyP1.CleanFixedTrie

/-- Every row of the actual weighted realizer graph has at most four edges,
so the runtime bound applies to it with `K = (vertexDictionary es).next`. -/
theorem ws_degree_le_four {L : ℕ}
    (es : List (AssemblyP1.ResearchQuestions.DNARead L × Entry))
    (weight : Arc L (vertexDictionary es).next → ℕ)
    (hn : (es.map Prod.fst).Nodup) (hL : 0 < L) :
    ∀ v, ((graph (ws es weight)).adj v).length ≤ 4 :=
  AssemblyP1.CleanWeightedWorkBounds.weighted_degree es weight hn hL

#print axioms adj_sum_length
#print axioms examCount_adj_le_four
#print axioms examCount_adj_eq_length_of_findLive_none
#print axioms examCount_adj_eq_succ_of_findLive_some
#print axioms stepCost_forward
#print axioms stepCost_stuck_nil
#print axioms stepCost_stuck_cons
#print axioms stepCost_le
#print axioms runCost_add
#print axioms runCost_le
#print axioms forward_effects
#print axioms backtrack_nil_effects
#print axioms backtrack_cons_effects
#print axioms checkAdjCost_eq_length
#print axioms endOfCost_eq_length
#print axioms histCost_eq_length
#print axioms checkerCost_eq
#print axioms spellCost_eq
#print axioms traversal_cost_le
#print axioms drained_output_length
#print axioms checker_cost_drained
#print axioms clean_runtime_bound
#print axioms ws_degree_le_four

end AssemblyP1.CleanStackRuntime
