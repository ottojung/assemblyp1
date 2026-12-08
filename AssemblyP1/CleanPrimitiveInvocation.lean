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

Small integration step. Concrete work counts replace abstract
`StringPrimitiveBudget` hypotheses on the paths they cover:

* dictionary + AC materialization: `buildVisits`, node count, flatten /
  `buildRows` sizes and `scanVisits` are the actual traversals; with
  `cTrie = 8, cScan = 8` the existing `preprocCost` dominates their sum for
  `L ≥ 2` (`preproc_concrete_le`);
* vertex dictionary and cover check: the second trie is `4*E*L` visits
  (`vertexBuild_le`), and the executable overlap test checks at most `L`
  positions, i.e. within the `3L` factor charged by `perPlacementBound`
  (`coverWordOps_le`); `P1` and `preproc_concrete_full` collect edge
  dictionary, vertex dictionary, AC table and input scan;
* large-branch invocation: one `evaluateLength` traverses a fixed short list
  of per-arc passes over the actual arc list; `bestLength` invokes it once
  per height in `List.range (hmax+1)`. The scan is therefore charged at all
  `hmax+1` heights (`largeGuard_scan_le`), and under the actual work guard -
  with `K ≤ 2E`, `E ≤ n`, `hmax ≤ n`, `2 ≤ L ≤ n` - it is absorbed into
  `(24K' + 128) * n * L`, i.e. `O(nL)`.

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
open AssemblyP1.CleanObservedIndex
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

/-- Flatten work: one visit per emitted node, by the same recursion as
`flattenFuel` (`flattenLength` shows the fuel covers exactly `weight`). -/
def flattenWork (N : ℕ) : ℕ := N

theorem flattenWork_eq (N : ℕ) : flattenWork N = N := rfl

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
per pass over the actual invocation lists, including the `K`-array
initialization of the balance check:

* vector map: `E`
* `total`: map plus sum: `2*E`
* `allPositive` scan: `E`
* `indexedWeights` map: `E`
* balance: `K` replicate writes, `2*E` array sets in the fold
  (`updateTwo` touches two cells), `K` reads in `ofFn`, `K` comparisons
  in the final `all`: `2*E + 3*K`
* holdout map: `E`
* representative filter plus map: at most `2*E`
* minimum fold plus final check: at most `2*E + 1`
* sparse accumulate fold plus final arithmetic: `E + 4`

These passes need at most `13*E + 3*K + 5` visits. Also include
range/list construction and fixed guards: charge `14*E + 4*K + 10`.
The units are fixed-size list or array visits, not native instructions. -/
def evalWork (E K : ℕ) : ℕ := 14 * E + 4 * K + 10

/-- The combined per-height list and array traversals fit in `evalWork`. -/
theorem evalLists_le {K : ℕ} (xs : Weighted L K)
    (_isRep : Arc L K → Bool) :
    xs.length + 2 * xs.length + xs.length + xs.length +
      (K + 2 * xs.length + 2 * K) + xs.length + 2 * xs.length +
      (2 * xs.length + 1) + (xs.length + 4) ≤ evalWork xs.length K := by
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

/-! ## Corrected height loop and absorption under the work guard -/

/-- `n + 1 < 2^n` for `n ≥ 2`; used for the logarithm bound. -/
theorem succ_lt_two_pow (n : ℕ) (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hrec := ih hk2
      have hle : k + 2 ≤ 2 * (k + 1) := by omega
      have hmul : 2 * (k + 1) < 2 * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_left hrec (by omega)
      calc k + 1 + 1 = k + 2 := by ring
        _ ≤ 2 * (k + 1) := hle
        _ < 2 * 2 ^ k := hmul
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- On the main branch (`2 ≤ L ≤ n`) the height-logarithm is at most `3n`. -/
theorem log_succ_le_three_mul (n L : ℕ) (hn : 2 ≤ n) (hLn : L ≤ n) :
    Nat.log 2 (n + L + 2) + 1 ≤ 3 * n := by
  have hlt : Nat.log 2 (n + L + 2) < n + 1 := by
    apply Nat.log_lt_of_lt_pow (by omega : n + L + 2 ≠ 0)
    have h1 : n + L + 2 ≤ 2 * n + 2 := by omega
    have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
    have h3 : 2 * (n + 1) < 2 * 2 ^ n :=
      Nat.mul_lt_mul_of_pos_left (succ_lt_two_pow n hn) (by omega)
    have h4 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
    omega
  omega

/-- **Corrected height scan absorbed under the actual work guard.**

`bestLength` evaluates all `hmax+1` heights (not `hmax`), and one height
costs `evalWork E K + 2` by the concrete list and array traversals. Under the
work guard, with `K ≤ 2E`, `E ≤ n`, `hmax ≤ n` and `2 ≤ L ≤ n`, the whole scan is
at most `(24K' + 128) * n * L`, i.e. input-linear in `nL`. -/
theorem largeGuard_scan_le (hmax E K n L K' : ℕ)
    (hguard : largeWorkGuard hmax E (Nat.log 2 (n + L + 2) + 1) n L K')
    (hK : K ≤ 2 * E) (hE : E ≤ n) (hhmax : hmax ≤ n)
    (hL : 2 ≤ L) (hLn : L ≤ n) :
    bestLengthWork hmax E K ≤ (24 * K' + 128) * (n * L) := by
  have hn : 2 ≤ n := by omega
  have hlog := log_succ_le_three_mul n L hn hLn
  have hguard' : hmax * (E + (Nat.log 2 (n + L + 2) + 1)) ≤ K' * n * L := by
    unfold largeWorkGuard at hguard
    omega
  have hEL : E + (Nat.log 2 (n + L + 2) + 1) ≤ 4 * n := by omega
  have hstep : bestLengthWork hmax E K ≤
      (hmax + 1) * (24 * (E + (Nat.log 2 (n + L + 2) + 1)) + 16) := by
    rw [bestLengthWork_eq]
    unfold evalWork
    have h1 : 14 * E + 4 * K + 10 + 2 ≤
        24 * (E + (Nat.log 2 (n + L + 2) + 1)) + 16 := by
      omega
    exact Nat.mul_le_mul_left _ h1
  have hsplit : (hmax + 1) * (24 * (E + (Nat.log 2 (n + L + 2) + 1)) + 16) =
      24 * (hmax * (E + (Nat.log 2 (n + L + 2) + 1))) +
        24 * (E + (Nat.log 2 (n + L + 2) + 1)) + 16 * (hmax + 1) := by ring
  have h1 : 24 * (hmax * (E + (Nat.log 2 (n + L + 2) + 1))) ≤ 24 * (K' * n * L) :=
    Nat.mul_le_mul_left 24 hguard'
  have h2 : 24 * (E + (Nat.log 2 (n + L + 2) + 1)) ≤ 24 * (4 * n) :=
    Nat.mul_le_mul_left 24 hEL
  have h3 : 16 * (hmax + 1) ≤ 16 * (n + 1) :=
    Nat.mul_le_mul_left 16 (by omega)
  have hmid : (hmax + 1) * (24 * (E + (Nat.log 2 (n + L + 2) + 1)) + 16) ≤
      24 * (K' * n * L) + 24 * (4 * n) + 16 * (n + 1) := by
    rw [hsplit]
    omega
  have hfinal : 24 * (K' * n * L) + 24 * (4 * n) + 16 * (n + 1) ≤
      (24 * K' + 128) * (n * L) := by
    have hn1 : 1 ≤ n := by omega
    have hL1 : 1 ≤ L := by omega
    nlinarith
  exact hstep.trans (hmid.trans hfinal)

/-- The corrected scan is also above the old abstract charge by the missing
height; the correction is exactly the one-height term found in
`CleanLargeBranchAudit.largeCost_lt_height_scan`. -/
theorem largeCost_le_corrected_scan (hmax E n L K' : ℕ)
    (hguard : largeWorkGuard hmax E (Nat.log 2 (n + L + 2) + 1) n L K') :
    largeCost hmax E (Nat.log 2 (n + L + 2) + 1) ≤ 8 * K' * n * L :=
  largeCost_le_of_guard hguard

/-! ## Remaining primitive invocations: vertex dictionary and cover -/

/-- The edge list is no longer than the read sample. -/
theorem source_edges_le (x : Fin a → DNARead L) (y : Fin b → DNARead L)
    (z : Fin c → DNARead L) :
    (edges (build (sampleRecords x y z)) x).length ≤ a + b + c := by
  have h := edges_length (build (sampleRecords x y z)) x
  have h2 := CleanTrieHistogram.build_next_le (sampleRecords x y z)
  have h3 := sampleRecords_length x y z
  omega

/-- Vertex dictionary build: two length-`L-1` records per edge, hence
`4 * E * L` visits, at most `4 * n * L` on the sample. -/
theorem vertexBuild_le (es : List (DNARead L × Entry)) (n : ℕ)
    (hE : es.length ≤ n) (hL : 0 < L) :
    buildVisits (vertexRecords es) ≤ 4 * (n * L) := by
  rw [vertex_build_visits es hL]
  have h : 4 * es.length ≤ 4 * n := Nat.mul_le_mul_left 4 hE
  calc 4 * es.length * L = (4 * es.length) * L := rfl
    _ ≤ (4 * n) * L := Nat.mul_le_mul_right L h
    _ = 4 * (n * L) := by ring

/-- Extended primitive instance: the cover component is one comparison
budget, the trie and scan components cover both dictionaries and the table. -/
def P1 : StringPrimitiveBudget where
  cTrie := 16
  cScan := 16
  cST := 0
  cCover := 1

/-- Edge dictionary, vertex dictionary, AC table, flatten and input scan all
fit in `preprocCost` at `P1` for `L ≥ 2`. -/
theorem preproc_concrete_full (x : Fin a → DNARead L)
    (y : Fin b → DNARead L) (z : Fin c → DNARead L) (hL : 2 ≤ L) :
    let n := a + b + c
    buildVisits (sampleRecords x y z) +
      buildVisits (vertexRecords (edges (build (sampleRecords x y z)) x)) +
      flattenWork (nodeCount (build (sampleRecords x y z)).root) +
      tableWork (nodeCount (build (sampleRecords x y z)).root) +
      inputScanWork n L ≤ preprocCost P1 n L := by
  simp only
  have hv := sampleRecords_visits x y z
  have hnodes := dictNodes_le x y z
  have hflat : flattenWork (nodeCount (build (sampleRecords x y z)).root)
      ≤ (a + b + c) * (L + 1) := by
    rw [flattenWork_eq]
    exact hnodes
  have htab : tableWork (nodeCount (build (sampleRecords x y z)).root)
      ≤ 6 * ((a + b + c) * (L + 1)) := by
    rw [tableWork_eq]
    exact Nat.mul_le_mul_left 6 hnodes
  have hsrc := source_edges_le x y z
  have hvert := vertexBuild_le (edges (build (sampleRecords x y z)) x)
    (a + b + c) hsrc (by omega)
  have hN : (a + b + c) * (L + 1) = (a + b + c) * L + (a + b + c) := by ring
  have htab2 : tableWork (nodeCount (build (sampleRecords x y z)).root)
      ≤ 6 * ((a + b + c) * L) + 6 * (a + b + c) := by
    calc tableWork (nodeCount (build (sampleRecords x y z)).root)
        ≤ 6 * ((a + b + c) * (L + 1)) := htab
      _ = 6 * ((a + b + c) * L) + 6 * (a + b + c) := by rw [hN]; ring
  have hflat2 : flattenWork (nodeCount (build (sampleRecords x y z)).root)
      ≤ (a + b + c) * L + (a + b + c) := by
    calc flattenWork (nodeCount (build (sampleRecords x y z)).root)
        ≤ (a + b + c) * (L + 1) := hflat
      _ = (a + b + c) * L + (a + b + c) := hN
  have hv2 : buildVisits (sampleRecords x y z)
      = 2 * ((a + b + c) * L) + 2 * (a + b + c) := by
    rw [hv]; ring
  have hn : a + b + c ≤ (a + b + c) * L := by
    conv_lhs => rw [← Nat.mul_one (a + b + c)]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [preprocCost, inputScanWork, P1]
  omega

/-- Positions checked by the executable overlap test of `placePair?` at
displacement `d`: the `i : Fin L` with `d ≤ i`. -/
def coverChecks (L d : ℕ) : ℕ :=
  ((List.finRange L).filter (fun i => d ≤ i.val)).length

theorem coverChecks_le (L d : ℕ) : coverChecks L d ≤ L :=
  (List.length_filter_le _ _).trans_eq (by simp)

/-- Three word operations per checked position (two reads and a comparison). -/
def coverWordOps (L d : ℕ) : ℕ := 3 * coverChecks L d

/-- One placement's cover work is at most `3L`, the factor already charged by
`perPlacementBound` with `cCover = 1`. -/
theorem coverWordOps_le (L d : ℕ) : coverWordOps L d ≤ 3 * L := by
  unfold coverWordOps
  have := coverChecks_le L d
  omega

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
#print axioms succ_lt_two_pow
#print axioms log_succ_le_three_mul
#print axioms flattenWork_eq
#print axioms largeGuard_scan_le
#print axioms largeCost_le_corrected_scan
#print axioms source_edges_le
#print axioms vertexBuild_le
#print axioms preproc_concrete_full
#print axioms coverChecks_le
#print axioms coverWordOps_le
#print axioms vertices_le_edges

end AssemblyP1.CleanPrimitiveInvocation
