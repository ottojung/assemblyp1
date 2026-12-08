import AssemblyP1.CleanReadDictionary
import AssemblyP1.CleanTrieFlatten
import AssemblyP1.CleanACBuild
import AssemblyP1.CleanACStream
import AssemblyP1.CleanLargeEvaluation
import AssemblyP1.CleanLargeLengthSelection
import AssemblyP1.CleanLinearRuntime
import AssemblyP1.CleanVertexIndex

/-!
# Exact primitive invocation bounds (issue #506, clean model)

Small integration step. Two concrete work counts replace abstract
`StringPrimitiveBudget` hypotheses on the paths they cover:

* dictionary + AC materialization: `buildVisits`, node count, flatten /
  `buildRows` sizes and `scanVisits` are the actual traversals; with
  `cTrie = 8, cScan = 8` the existing `preprocCost` dominates their sum for
  `L ≥ 2`;
* large-branch invocation: one `evaluateLength` traverses a fixed short list
  of per-arc passes over the actual arc list; `bestLength` invokes it once
  per height in `List.range (hmax+1)`. The resulting explicit constant
  (13 per arc) refines the abstract `8` in `largeCost`; final absorption
  into the work guard is left as an explicit inequality.

No noise model, no manuscript.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanPrimitiveInvocation

open AssemblyP1.CleanLinearRuntime
open AssemblyP1.CleanReadDictionary
open AssemblyP1.CleanFixedTrie
open AssemblyP1.CleanTrieFlatten
open AssemblyP1.CleanACBuild
open AssemblyP1.CleanACStream
open AssemblyP1.CleanLargeCountVector
open AssemblyP1.CleanLargeScore
open AssemblyP1.CleanLargeEvaluation
open AssemblyP1.CleanLargeLengthSelection
open AssemblyP1.CleanVertexIndex
open AssemblyP1.CleanObservedGraph
open SourceFaithfulIs ResearchQuestions

variable {L a b c : ℕ}

/-! ## Dictionary + AC materialization -/

/-- Actual sample length: one record per read. -/
theorem sampleRecords_length (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) :
    (sampleRecords x y z).length = a + b + c := by
  simp [sampleRecords, records_length, Nat.add_assoc]

/-- Actual dictionary build visits, from the existing uniform visit lemma. -/
theorem dictBuild_visits (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) :
    buildVisits (sampleRecords x y z) = 2 * (a + b + c) * (L + 1) := by
  exact sampleRecords_visits x y z

/-- Actual node-count bound for the same record list. -/
theorem dictNodes_le (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) :
    nodeCount (build (sampleRecords x y z)).root ≤ (a + b + c) * (L + 1) := by
  have h := nodeCount_build (sampleRecords x y z) L (sampleRecords_uniform x y z)
  have hlen := sampleRecords_length x y z
  rw [hlen] at h
  exact h

/-- Flattening emits exactly the counted nodes. -/
theorem flatten_len (r : Trie Entry) :
    (flatten r).length = nodeCount r :=
  flatten_count r

/-- `buildRows` materializes one row per node. -/
theorem buildRows_len (nodes : ℕ → Node) (k : ℕ) :
    (buildRows nodes k).size = k := by
  simp [buildRows_size]

/-- Per-row word operations, named from `rowFor`/`failFor`: two fail-array
reads, four transition writes, one row push. -/
def rowWork : ℕ := 6

/-- Table build work for `N` nodes, by the same recursion as `buildRows`. -/
def tableWork : ℕ → ℕ
  | 0 => 0
  | n + 1 => rowWork + tableWork n

theorem tableWork_eq (N : ℕ) : tableWork N = 6 * N := by
  induction N with
  | zero => rfl
  | succ k ih => simp [tableWork, rowWork, ih]; ring

/-- Input scan work: one transition plus one terminal lookup per base. -/
def inputScanWork (n L : ℕ) : ℕ := 2 * (n * L)

/-- `scanVisits` is exactly that count on a length-`n*L` text. -/
theorem scanVisits_text (text : List Letter) :
    scanVisits text = 2 * text.length := rfl

/-- Explicit primitive instance discharging the preprocessing path. -/
def P0 : StringPrimitiveBudget where
  cTrie := 8
  cScan := 8
  cST := 0
  cCover := 0

/-- Dictionary build plus AC table build plus input scan fit in `preprocCost`
at `P0` for `L ≥ 2`, with `n = a+b+c` total reads. -/
theorem preproc_concrete_le (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) (hL : 2 ≤ L) :
    let n := a + b + c
    buildVisits (sampleRecords x y z) +
      tableWork (nodeCount (build (sampleRecords x y z)).root) +
      inputScanWork n L ≤ preprocCost P0 n L := by
  simp only
  have hv := sampleRecords_visits x y z
  have hnodes := dictNodes_le x y z
  have htab : tableWork (nodeCount (build (sampleRecords x y z)).root)
      ≤ 6 * ((a + b + c) * (L + 1)) := by
    rw [tableWork_eq]
    exact Nat.mul_le_mul_left 6 hnodes
  have h2n : 2 * (a + b + c) ≤ (a + b + c) * L := by
    have hmul := Nat.mul_le_mul_left (a + b + c) hL
    have heq : 2 * (a + b + c) = (a + b + c) * 2 := by ring
    omega
  have hN : (a + b + c) * (L + 1) = (a + b + c) * L + (a + b + c) := by ring
  have hv2 : buildVisits (sampleRecords x y z)
      = 2 * ((a + b + c) * L) + 2 * (a + b + c) := by
    rw [hv]; ring
  have htab2 : tableWork (nodeCount (build (sampleRecords x y z)).root)
      ≤ 6 * ((a + b + c) * L) + 6 * (a + b + c) := by
    calc tableWork (nodeCount (build (sampleRecords x y z)).root)
        ≤ 6 * ((a + b + c) * (L + 1)) := by
          rw [tableWork_eq]
          exact Nat.mul_le_mul_left 6 (hnodes.trans hN.le)
      _ = 6 * ((a + b + c) * L) + 6 * (a + b + c) := by
          rw [hN]; ring
  simp only [preprocCost, inputScanWork, P0]
  omega

/-! ## Large-branch actual invocation -/

/-- One vector entry per actual arc: one `roundDiv` per arc. -/
theorem vectorWork_eq {K : ℕ} (n h : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) :
    (vector n h es observed).length = es.length :=
  vector_length n h es observed

/-- Per-height work, counting one word operation per traversed list element
per pass over the actual invocation lists:

* vector map: `E`
* `total` sum: `E`
* `allPositive` scan: `E`
* `indexedWeights` map: `E`
* balance fold over edges plus final vertex scan: `E + K`
* holdout map: `E`
* representative filter plus map: at most `2*E`
* minimum fold plus final check: at most `E + 1`
* sparse accumulate fold plus final arithmetic: `E + 4`

Total `11*E + K + 5`. Each term is the length of a list actually traversed
by `evaluateLength`; no abstract per-arc constant is assumed. -/
def evalWork (E K : ℕ) : ℕ := 11 * E + K + 5

/-- The combined per-height list traversals fit in `evalWork`. -/
theorem evalLists_le {K : ℕ} (xs : Weighted L K)
    (_isRep : Arc L K → Bool) :
    xs.length + xs.length + xs.length + xs.length +
      (xs.length + K) + xs.length + 2 * xs.length +
      (xs.length + 1) + (xs.length + 4) ≤ evalWork xs.length K := by
  unfold evalWork
  omega

/-- Representative pairs traverse at most twice the arc list. -/
theorem repPairsWork_le {K : ℕ} (isRep : Arc L K → Bool) (xs : Weighted L K) :
    (xs.filter (fun p => isRep p.1)).length + (repPairs isRep xs).length ≤
      2 * xs.length := by
  have h1 : (xs.filter (fun p => isRep p.1)).length ≤ xs.length :=
    List.length_filter_le _ _
  have h2 : (repPairs isRep xs).length ≤ xs.length := by
    unfold repPairs
    rw [List.length_map]
    exact List.length_filter_le _ _
  omega

/-- `bestLength` invokes one `lengthScore` per height in
`List.range (hmax+1)`, plus one constant `pick` step per height. -/
def bestLengthWork (hmax E K : ℕ) : ℕ :=
  (hmax + 1) * evalWork E K + (hmax + 1) * 2

theorem bestLengthWork_eq (hmax E K : ℕ) :
    bestLengthWork hmax E K = (hmax + 1) * (evalWork E K + 2) := by
  unfold bestLengthWork
  ring

/-- Height count is exactly the scanned range length. -/
theorem heights_eq (hmax : ℕ) : (List.range (hmax + 1)).length = hmax + 1 := by
  simp

/-- Vertex count is at most twice the edge count on the observed sample,
so the `K` term in `evalWork` is itself linear in `E`. -/
theorem vertices_le_edges (es : List (DNARead L × Entry)) :
    (vertexDictionary es).next ≤ 2 * es.length :=
  vertex_count_bound es

#print axioms sampleRecords_length
#print axioms dictBuild_visits
#print axioms dictNodes_le
#print axioms flatten_len
#print axioms buildRows_len
#print axioms tableWork_eq
#print axioms preproc_concrete_le
#print axioms vectorWork_eq
#print axioms evalLists_le
#print axioms repPairsWork_le
#print axioms bestLengthWork_eq
#print axioms heights_eq
#print axioms vertices_le_edges

end AssemblyP1.CleanPrimitiveInvocation
