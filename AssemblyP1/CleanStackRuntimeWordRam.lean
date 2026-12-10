import AssemblyP1.CleanStackRuntime

/-!
# Word-RAM audit of the stack runtime accounting (issue #506, clean model)

Clean model only. This module reviews `CleanStackRuntime` at its first
checkpoint (`6a0098f`) and refines the parts where the operation count was
not yet tied to the actual data-structure work.

What the reviewed module already does operationally:

* `stepCost` is defined by the same case analysis as `step`, and `runCost`
  recurses over the real `run`, so the traversal count is not an independent
  closed-form budget;
* a row search examines at most four entries under the degree-`≤ 4` bound,
  and a dead row is examined in full;
* the forward/backtrack state effects are proved, the checker walks are
  counted per tour edge, and spelling is counted per element.

What this audit adds (all in word operations, one per array access, list
cons, pop or arithmetic comparison):

* the adjacency construction is a `foldl` of `insertBucket` over
  `List.finRange E`: each insertion is one array read, one cons and one array
  write, so the construction is `(m+1) + 3E`, not `(m+1) + E`;
* the remainder array is materialized (`E` writes) and the fuel needs one
  read plus one addition per edge (`2E`): `init` and `total` were outside
  the reviewed `cleanWork`;
* a row examination is one remainder read plus one comparison (`2` per
  examined entry), and a forward step also reads the head endpoint and
  performs the remainder read/subtract/write, so its constant is `6`;
* assembling these gives `m + 10E + 37h + 17` instead of
  `m + 2E + 19h + 9`. The asymptotic `O(m + E + h)` claim is unchanged;
  the point is that every constant now comes from a named operation of the
  executable code rather than from an independent envelope;
* the counters actually stored are shown to fit one `W`-bit word whenever
  `m`, `E` and `h` do, which is the word-RAM side condition of the model.

Remaining primitive budgets, not discharged here (the same status as
`CleanLinearRuntime` gap G3): the per-character costs of the string
primitives in `StringPrimitiveBudget` (`cTrie`, `cScan`, `cST`, `cCover`)
are still hypotheses. `CleanFixedTrie.buildVisits_uniform` and
`CleanACStream.scanVisits` bound the trie build and materialized scan of the
shared dictionary, but the near generator's doubled-word suffix structure and
cover check are not yet linked to concrete implementations. The
large-generator enumeration constant `8` in `largeCost` is likewise an
accounting choice for `evaluateLength`, not an operation count of it.

No noise model, no manuscript, no paper claim.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanStackRuntimeWordRam

open AssemblyP1.PopulationReduction
open AssemblyP1.CleanStackEuler
open AssemblyP1.CleanStackRuntime
open scoped BigOperators

variable {m E : ℕ}

/-! ## Adjacency construction: the actual bucket fold -/

/-- One `insertBucket` is an array read of the bucket, a cons of the vertex
and an array write of the updated bucket. -/
def insertOps : ℕ := 3

/-- Operations of the foldl that builds the bucket array, one insertion per
element of the source list. -/
def bucketFoldOps {N : ℕ} : List (Fin N) → ℕ
  | [] => 0
  | _ :: rest => insertOps + bucketFoldOps rest

theorem bucketFoldOps_eq {N : ℕ} (xs : List (Fin N)) :
    bucketFoldOps xs = insertOps * xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [bucketFoldOps, List.length_cons, ih]
    ring

/-- Full construction: `m+1` empty rows plus one insertion per edge. -/
def bucketsOps (M N : ℕ) : ℕ := (M + 1) + bucketFoldOps (List.finRange N)

/-- The count is stated against the actual `List.finRange` fold. -/
theorem bucketsOps_actual (M N : ℕ) :
    bucketsOps M N = (M + 1) + insertOps * (List.finRange N).length := by
  unfold bucketsOps
  rw [bucketFoldOps_eq]

theorem bucketsOps_eq (M N : ℕ) : bucketsOps M N = M + 1 + 3 * N := by
  unfold bucketsOps
  rw [bucketFoldOps_eq, List.length_finRange]
  simp [insertOps]

/-! ## Initialization and fuel -/

/-- One word write per stored array cell, measured on the actual array. -/
def arrayInitOps {α : Type} (a : Array α) : ℕ := a.size

theorem initRem_ops (g : EGraph m E) : arrayInitOps (initRem g) = E := by
  unfold arrayInitOps
  rw [initRem_size]

/-- Fuel computation: one read of each multiplicity and one addition. -/
def totalOps (_g : EGraph m E) : ℕ := ∑ _e : Fin E, 2

theorem totalOps_eq (g : EGraph m E) : totalOps g = 2 * E := by
  unfold totalOps
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_comm E 2

/-! ## Refined step count -/

/-- One examined adjacency entry: remainder read plus comparison. -/
def examOps (g : EGraph m E) (s : EState g) (v : Fin m) : ℕ :=
  2 * examCount g s v

/-- Word operations of one step. Forward: remainder read/subtract/write,
head read, edge cons, vertex cons (`6`). Backtrack without edge: vertex pop
(`1`). Backtrack with edge: vertex pop, edge pop, output cons (`3`). -/
def stepCostWR (g : EGraph m E) (s : EState g) : ℕ :=
  match s.vStack with
  | [] => 0
  | v :: _ =>
    examOps g s v +
      match findLive g s v with
      | some _ => 6
      | none =>
        match s.eStack with
        | [] => 1
        | _ :: _ => 3

theorem stepCostWR_le (g : EGraph m E) (s : EState g)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) : stepCostWR g s ≤ 14 := by
  cases h : s.vStack with
  | nil => simp [stepCostWR, h]
  | cons v vs =>
    unfold stepCostWR
    rw [h]
    simp only
    have h4 := examCount_adj_le_four g s hdeg v
    unfold examOps
    split
    · omega
    · split <;> omega

/-- Cost of the real run, one refined step count per recursive step. -/
def runCostWR (g : EGraph m E) (s : EState g) : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepCostWR g s + runCostWR g (step g s) n

theorem runCostWR_le (g : EGraph m E) (hdeg : ∀ v, (g.adj v).length ≤ 4)
    (s : EState g) (fuel : ℕ) : runCostWR g s fuel ≤ 14 * fuel := by
  induction fuel generalizing s with
  | zero => simp [runCostWR]
  | succ n ih =>
    show stepCostWR g s + runCostWR g (step g s) n ≤ 14 * (n + 1)
    have h1 := stepCostWR_le g s hdeg
    have h2 := ih (step g s)
    omega

/-! ## Refined checker count -/

/-- Adjacency walk: tail read, equality test, head read. -/
def checkAdjOps (g : EGraph m E) : List (Fin E) → Fin m → ℕ
  | [], _ => 0
  | e :: rest, _ => 3 + checkAdjOps g rest (g.head e)

theorem checkAdjOps_eq (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) :
    checkAdjOps g T cur = 3 * T.length := by
  induction T generalizing cur with
  | nil => rfl
  | cons e rest ih =>
    simp only [checkAdjOps, ih, List.length_cons]
    omega

/-- Endpoint walk: one head read per edge. -/
def endOfOps (g : EGraph m E) : Fin m → List (Fin E) → ℕ
  | _, [] => 0
  | _, e :: rest => 1 + endOfOps g (g.head e) rest

theorem endOfOps_eq (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) :
    endOfOps g cur T = T.length := by
  induction T generalizing cur with
  | nil => rfl
  | cons e rest ih =>
    simp only [endOfOps, ih, List.length_cons]
    omega

/-- Histogram pass: array read, increment, array write per edge. -/
def histOps : List (Fin E) → ℕ
  | [] => 0
  | _ :: rest => 3 + histOps rest

theorem histOps_eq (T : List (Fin E)) : histOps T = 3 * T.length := by
  induction T with
  | nil => rfl
  | cons e rest ih =>
    simp only [histOps, ih, List.length_cons]
    omega

/-- Count comparison: histogram read, multiplicity read, equality test. -/
def countOps (E : ℕ) : ℕ := 3 * E

/-- Checker work: adjacency walk, endpoint walk, histogram (including the
`E` zero writes), the `E` count comparisons, and the length comparison with
the already computed total. -/
def checkerCostWR (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) : ℕ :=
  checkAdjOps g T cur + endOfOps g cur T + histOps T +
    arrayInitOps (zeroArr E) + countOps E + 2

theorem checkerCostWR_eq (g : EGraph m E) (T : List (Fin E)) (cur : Fin m) :
    checkerCostWR g T cur = 7 * T.length + 4 * E + 2 := by
  unfold checkerCostWR countOps arrayInitOps
  rw [checkAdjOps_eq, endOfOps_eq, histOps_eq, zeroArr_size]
  ring

/-! ## Combined pipeline -/

/-- Setup, initialization, fuel, the real run, the checker on its output and
spelling of that output. -/
def cleanWorkWR (g : EGraph m E) (start : Fin m) : ℕ :=
  bucketsOps m E + arrayInitOps (initRem g) + totalOps g +
    runCostWR g (init g start) (2 * total g + 1) +
    checkerCostWR g (run g (init g start) (2 * total g + 1)).outRev start +
    spellCost (run g (init g start) (2 * total g + 1)).outRev

theorem traversal_costWR_le (g : EGraph m E) (start : Fin m)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) :
    runCostWR g (init g start) (2 * total g + 1) ≤ 28 * total g + 14 := by
  have h := runCostWR_le g hdeg (init g start) (2 * total g + 1)
  omega

theorem checker_costWR_drained (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀) :
    checkerCostWR g (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev
        (g.tail e₀) = 7 * total g + 4 * E + 2 := by
  rw [checkerCostWR_eq, drained_output_length g hbal supp hsupp hconn e₀ hpos]

/-- **Word-RAM clean runtime bound.** Same hypotheses as
`CleanStackRuntime.clean_runtime_bound`, with every constant tied to the
operations named above: `m + 10E + 37h + 17`. -/
theorem clean_runtime_bound_wr (g : EGraph m E)
    (hbal : CircBalanced g.tail g.head g.mult)
    (supp : Finset (Fin E))
    (hsupp : ∀ e, e ∈ supp ↔ 0 < g.mult e)
    (hconn : WeakConn g.tail g.head supp)
    (e₀ : Fin E) (hpos : 0 < g.mult e₀)
    (hdeg : ∀ v, (g.adj v).length ≤ 4) :
    cleanWorkWR g (g.tail e₀) ≤ m + 10 * E + 37 * total g + 17 := by
  have hlen := drained_output_length g hbal supp hsupp hconn e₀ hpos
  have hrun := traversal_costWR_le g (g.tail e₀) hdeg
  have hcheck : checkerCostWR g (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev
      (g.tail e₀) = 7 * total g + 4 * E + 2 :=
    checker_costWR_drained g hbal supp hsupp hconn e₀ hpos
  have hspell : spellCost (run g (init g (g.tail e₀)) (2 * total g + 1)).outRev
      = 2 * total g := by
    rw [spellCost_eq, hlen]
  have hbucket := bucketsOps_eq m E
  have hinit := initRem_ops (g := g)
  have htotal := totalOps_eq g
  unfold cleanWorkWR
  omega

/-! ## Word size of the stored counters -/

/-- `x` fits in one `W`-bit word. -/
def Fits (W x : ℕ) : Prop := x < 2 ^ W

theorem vertex_fits {W : ℕ} (hm : m < 2 ^ W) (v : Fin m) : Fits W v.val :=
  lt_of_lt_of_le v.isLt hm.le

theorem edge_fits {W : ℕ} (hE : E < 2 ^ W) (e : Fin E) : Fits W e.val :=
  lt_of_lt_of_le e.isLt hE.le

/-- Under conservation every remainder cell is at most the total
multiplicity, so a word holding `h` holds every counter. -/
theorem getRem_fits (g : EGraph m E) (s : EState g) (hc : Conserved g s)
    (W : ℕ) (hH : total g < 2 ^ W) (e : Fin E) : Fits W (getRem g s e) := by
  unfold Fits
  have hsum := sum_conserved g s hc
  have hle : getRem g s e ≤ sumRem g s :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  omega

/-- Every value touched by the stack run - vertex IDs, edge IDs, remainder
cells, and the two stack lengths - fits in a `W`-bit word whenever the input
parameters do. This is the word-RAM side condition, not another cost model. -/
theorem stack_values_fit (g : EGraph m E) (s : EState g) (hc : Conserved g s)
    (W : ℕ) (hm : m < 2 ^ W) (hE : E < 2 ^ W) (hH : total g < 2 ^ W) :
    (∀ v : Fin m, Fits W v.val) ∧ (∀ e : Fin E, Fits W e.val) ∧
      (∀ e : Fin E, Fits W (getRem g s e)) ∧
        Fits W (s.eStack.length + s.outRev.length) := by
  refine ⟨vertex_fits hm, edge_fits hE, getRem_fits g s hc W hH, ?_⟩
  unfold Fits
  have hsum := sum_conserved g s hc
  rw [List.length_append] at hsum
  omega

/-- The word-fit statement applies to every state of the real run, since
conservation is preserved by the executable step. -/
theorem run_values_fit (g : EGraph m E) (start : Fin m) (fuel W : ℕ)
    (hm : m < 2 ^ W) (hE : E < 2 ^ W) (hH : total g < 2 ^ W) :
    (∀ e : Fin E, Fits W (getRem g (run g (init g start) fuel) e)) ∧
      Fits W ((run g (init g start) fuel).eStack.length +
        (run g (init g start) fuel).outRev.length) := by
  have hc := conserved_run g (init g start) (init_conserved g start) fuel
  have h := stack_values_fit g (run g (init g start) fuel) hc W hm hE hH
  exact ⟨h.2.2.1, h.2.2.2⟩

#print axioms bucketsOps_eq
#print axioms initRem_ops
#print axioms totalOps_eq
#print axioms stepCostWR_le
#print axioms runCostWR_le
#print axioms checkAdjOps_eq
#print axioms endOfOps_eq
#print axioms histOps_eq
#print axioms checkerCostWR_eq
#print axioms traversal_costWR_le
#print axioms checker_costWR_drained
#print axioms clean_runtime_bound_wr
#print axioms stack_values_fit
#print axioms run_values_fit

end AssemblyP1.CleanStackRuntimeWordRam
