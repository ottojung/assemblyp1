import AssemblyP1.CleanChainPropagation
import AssemblyP1.CleanCanonicalRepresentatives
import AssemblyP1.CleanObservedGraph
import AssemblyP1.CleanMainComposition

set_option autoImplicit false

/-!
# Genuine array-based chain propagation (Milestone 1, #506)

Chain propagation over dense adjacency implemented with genuine `Array`
operations only: folds over arc indices, `Array.ofFn` lookups and
`setIfInBounds` updates.  No `List.getD` tables and no proof-only choice
(`Classical.choose`, `Finset.equivFin`) appear in the computation; all
decisions use decidable equality on `Fin`/`ℕ`/`Bool`.

- `tailA`/`headA`/`wordA`: per-arc endpoint and label arrays;
- `outDegA`/`inDegA`: exact out/in-degree arrays, proved equal to the
  per-vertex arc counts (`outDegA_exact`, `inDegA_exact`);
- `isJuncA`: junction flags;
- `outFirstA`/`inFirstA`: the unique out/in-arc when the degree is
  exactly one;
- `succA`/`predA`: constant-time successor/predecessor by array indexing,
  proved equal to `CleanLinearTraversal.succ`/`pred` on the support
  (`succA_spec`, `predA_spec`).

The generic dense-graph input contract is: an arc array `arcs`, an edge
set `E`, the word image equation, word nodup, and a vertex decoding
`vdec` that is injective and faithful on tails and heads.  Counts are
proved for every genome `D` with `supportEdges D L = E`; labels are
preserved by construction (representatives are arc indices whose words
are compared, never relabelled).

The pointwise walks, representative lookup, and `prepChain` below are
reference computations, not the linear-time preprocessing implementation.
In particular, evaluating these definitions independently can rebuild arrays
and scan the arc list repeatedly; observed counts are still a placeholder.
The correspondence theorems are intended for refinement to one shared
array-backed traversal.

Axiom prints show only `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace AssemblyP1.CleanArrayPropagation

open AssemblyP1.CleanObservedGraph

open Finset OrientedRigidity
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.CleanAllLengthsStructure
open AssemblyP1.CleanJunctionRepresentatives
open AssemblyP1.CleanSupportRepresentatives
open AssemblyP1.CleanChainPropagation
open AssemblyP1.CleanLinearTraversal
open AssemblyP1.CleanCanonicalRepresentatives
open AssemblyP1.CleanCircularMatcher
open scoped Classical BigOperators

variable {L K : ℕ} (arcs : Array (Arc L K)) (E : Finset (DNARead L))
variable (vdec : Fin K → DNARead (L - 1))

/-! ## Per-arc arrays -/

/-- Tail vertex of arc `i`. -/
def tailAt (i : Fin arcs.size) : Fin K := (arcs[i.val]'i.isLt).tail

/-- Head vertex of arc `i`. -/
def headAt (i : Fin arcs.size) : Fin K := (arcs[i.val]'i.isLt).head

/-- Word label of arc `i` (preserved by propagation). -/
def wordAt (i : Fin arcs.size) : DNARead L := (arcs[i.val]'i.isLt).word

/-- Faithfulness restated on `tailAt`/`wordAt` (holds by definition). -/
theorem tailAt_winPrefix
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (i : Fin arcs.size) : vdec (tailAt arcs i) = winPrefix (wordAt arcs i) :=
  htail i

/-- Faithfulness restated on `headAt`/`wordAt` (holds by definition). -/
theorem headAt_winSuffix
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (i : Fin arcs.size) : vdec (headAt arcs i) = winSuffix (wordAt arcs i) :=
  hhead i

theorem arc_mem_toList (i : Fin arcs.size) : arcs[i.val]'i.isLt ∈ arcs.toList :=
  Array.mem_def.mp (Array.getElem_mem i.isLt)

/-! ## Word/index bijection -/

theorem wordAt_mem (hE : E = (arcs.toList.map Arc.word).toFinset)
    (i : Fin arcs.size) : wordAt arcs i ∈ E := by
  rw [hE]
  exact List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨_, arc_mem_toList arcs i, rfl⟩)

/-- Array indexing agrees with list indexing. -/
theorem wordAt_getElem (i : Fin arcs.size) :
    wordAt arcs i = Arc.word (arcs.toList[i.val]'(by rw [Array.length_toList]; exact i.isLt)) := by
  unfold wordAt
  rw [Array.getElem_toList]

theorem wordAt_surj (hE : E = (arcs.toList.map Arc.word).toFinset)
    {w : DNARead L} (hw : w ∈ E) : ∃ i, wordAt arcs i = w := by
  rw [hE, List.mem_toFinset] at hw
  obtain ⟨a, ha, haw⟩ := List.mem_map.mp hw
  obtain ⟨n, hn, hnth⟩ := List.mem_iff_getElem.mp ha
  have hnN : n < arcs.size := by rwa [Array.length_toList] at hn
  refine ⟨⟨n, hnN⟩, ?_⟩
  have hget : wordAt arcs ⟨n, hnN⟩ = Arc.word a := by
    unfold wordAt
    have h1 : arcs[n]'hnN = a := by
      have h2 := Array.getElem_toList (xs := arcs) (i := n) (by rwa [Array.length_toList])
      rw [hnth] at h2
      exact h2.symm
    rw [h1]
  rw [hget]
  exact haw

/-- Equal words mean equal indices (nodup). -/
theorem wordAt_inj (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup) :
    Function.Injective (wordAt arcs) := by
  have himg : Finset.univ.image (wordAt arcs) = E := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact wordAt_mem arcs E hE i
    · intro hw
      obtain ⟨i, hi⟩ := wordAt_surj arcs E hE hw
      exact ⟨i, hi⟩
  have hEN : E.card = arcs.size := by
    rw [hE, List.toFinset_card_of_nodup hnodup, List.length_map,
      Array.length_toList]
  have hcard : (Finset.univ.image (wordAt arcs)).card
      = (Finset.univ : Finset (Fin arcs.size)).card := by
    rw [himg, hEN, Finset.card_univ, Fintype.card_fin]
  have hinj := (Finset.card_image_iff.mp hcard)
  intro a b hab
  exact hinj (Finset.mem_coe.mpr (Finset.mem_univ a))
    (Finset.mem_coe.mpr (Finset.mem_univ b)) hab

/-! ## Degree arrays by fold -/

/-! ## Degree folds -/

/-- One out-degree increment. -/
def outStep (d : Array Nat) (i : Fin arcs.size) : Array Nat :=
  d.setIfInBounds ((tailAt arcs i).val) ((d.getD ((tailAt arcs i).val) 0) + 1)

/-- One in-degree increment. -/
def inStep (d : Array Nat) (i : Fin arcs.size) : Array Nat :=
  d.setIfInBounds ((headAt arcs i).val) ((d.getD ((headAt arcs i).val) 0) + 1)

/-- Out-degree array. -/
def outDegArr : Array Nat :=
  (List.finRange arcs.size).foldl (outStep arcs) (Array.replicate K 0)

/-- In-degree array. -/
def inDegArr : Array Nat :=
  (List.finRange arcs.size).foldl (inStep arcs) (Array.replicate K 0)

theorem getD_eq_getElem {α : Type} (d : Array α) (v : Nat) (x : α) :
    d.getD v x = (d[v]?).getD x := by
  simp only [Array.getD, GetElem?.getElem?]
  split
  · next h => rfl
  · next h => rfl

theorem getD_setIfInBounds {α : Type} (d : Array α) (i v : Nat) (a : α) {x : α} (hi : i < d.size) :
    (d.setIfInBounds i a).getD v x = if i = v then a else d.getD v x := by
  rw [getD_eq_getElem, getD_eq_getElem, Array.getElem?_setIfInBounds]
  by_cases h : i = v
  · subst h
    simp only [ite_true, ite_eq_left hi, Option.getD_some]
  · simp only [ite_eq_right h]

theorem getD_replicate_zero (n v : Nat) :
    (Array.replicate n (0 : Nat)).getD v 0 = 0 := by
  rw [getD_eq_getElem, Array.getElem?_replicate]
  by_cases h : v < n <;> simp [h]

theorem outStep_getD (d : Array Nat) (i : Fin arcs.size) (v : Fin K)
    (hd : d.size = K) :
    (outStep arcs d i).getD v.val 0
      = d.getD v.val 0 + (if tailAt arcs i = v then 1 else 0) := by
  have hlt : (tailAt arcs i).val < d.size := by
    rw [hd]
    exact (tailAt arcs i).isLt
  unfold outStep
  rw [getD_setIfInBounds _ _ _ _ hlt]
  by_cases h : (tailAt arcs i).val = v.val
  · have heq : tailAt arcs i = v := Fin.ext h
    rw [ite_eq_left h, ite_eq_left heq, heq]
  · have hne : tailAt arcs i ≠ v := fun he => h (congrArg Fin.val he)
    rw [ite_eq_right h, ite_eq_right hne]
    omega

theorem inStep_getD (d : Array Nat) (i : Fin arcs.size) (v : Fin K)
    (hd : d.size = K) :
    (inStep arcs d i).getD v.val 0
      = d.getD v.val 0 + (if headAt arcs i = v then 1 else 0) := by
  have hlt : (headAt arcs i).val < d.size := by
    rw [hd]
    exact (headAt arcs i).isLt
  unfold inStep
  rw [getD_setIfInBounds _ _ _ _ hlt]
  by_cases h : (headAt arcs i).val = v.val
  · have heq : headAt arcs i = v := Fin.ext h
    rw [ite_eq_left h, ite_eq_left heq, heq]
  · have hne : headAt arcs i ≠ v := fun he => h (congrArg Fin.val he)
    rw [ite_eq_right h, ite_eq_right hne]
    omega

/-- Count of processed arcs with tail `v`. -/
def outCount (l : List (Fin arcs.size)) (v : Fin K) : Nat :=
  (l.filter (fun i => decide (tailAt arcs i = v))).length

/-- Count of processed arcs with head `v`. -/
def inCount (l : List (Fin arcs.size)) (v : Fin K) : Nat :=
  (l.filter (fun i => decide (headAt arcs i = v))).length

theorem outCount_nil (v : Fin K) : outCount arcs [] v = 0 := rfl

theorem outCount_cons (x : Fin arcs.size) (xs : List (Fin arcs.size)) (v : Fin K) :
    outCount arcs (x :: xs) v
      = outCount arcs [x] v + outCount arcs xs v := by
  have h : (x :: xs) = [x] ++ xs := rfl
  unfold outCount
  rw [h, List.filter_append, List.length_append]

theorem outCount_single (x : Fin arcs.size) (v : Fin K) :
    outCount arcs [x] v = if tailAt arcs x = v then 1 else 0 := by
  unfold outCount
  rw [List.filter_cons, List.filter_nil]
  by_cases h : tailAt arcs x = v <;> simp [h]

theorem outDegArr_aux : ∀ (l : List (Fin arcs.size)) (d : Array Nat),
    d.size = K →
    ∀ v : Fin K, ((l.foldl (outStep arcs) d).getD v.val 0)
      = d.getD v.val 0 + outCount arcs l v := by
  intro l
  induction l with
  | nil =>
    intro d _ v
    simp only [List.foldl_nil, outCount_nil, Nat.add_zero]
  | cons x xs ih =>
    intro d hsz v
    rw [List.foldl_cons]
    have hsz' : (outStep arcs d x).size = K := by
      unfold outStep
      rw [Array.size_setIfInBounds]
      exact hsz
    have h1 := ih (outStep arcs d x) hsz' v
    rw [h1, outStep_getD arcs d x v hsz, outCount_cons, outCount_single]
    omega

theorem outDegArr_exact (v : Fin K) :
    (outDegArr arcs).getD v.val 0
      = ((List.finRange arcs.size).filter
        (fun i => decide (tailAt arcs i = v))).length := by
  unfold outDegArr
  have hsz : (Array.replicate K (0 : Nat)).size = K := Array.size_replicate
  have h := outDegArr_aux arcs (List.finRange arcs.size) (Array.replicate K 0) hsz v
  rw [getD_replicate_zero] at h
  simpa [outCount] using h

theorem inCount_nil (v : Fin K) : inCount arcs [] v = 0 := rfl

theorem inCount_cons (x : Fin arcs.size) (xs : List (Fin arcs.size)) (v : Fin K) :
    inCount arcs (x :: xs) v
      = inCount arcs [x] v + inCount arcs xs v := by
  have h : (x :: xs) = [x] ++ xs := rfl
  unfold inCount
  rw [h, List.filter_append, List.length_append]

theorem inCount_single (x : Fin arcs.size) (v : Fin K) :
    inCount arcs [x] v = if headAt arcs x = v then 1 else 0 := by
  unfold inCount
  rw [List.filter_cons, List.filter_nil]
  by_cases h : headAt arcs x = v <;> simp [h]

theorem inDegArr_aux : ∀ (l : List (Fin arcs.size)) (d : Array Nat),
    d.size = K →
    ∀ v : Fin K, ((l.foldl (inStep arcs) d).getD v.val 0)
      = d.getD v.val 0 + inCount arcs l v := by
  intro l
  induction l with
  | nil =>
    intro d _ v
    simp only [List.foldl_nil, inCount_nil, Nat.add_zero]
  | cons x xs ih =>
    intro d hsz v
    rw [List.foldl_cons]
    have hsz' : (inStep arcs d x).size = K := by
      unfold inStep
      rw [Array.size_setIfInBounds]
      exact hsz
    have h1 := ih (inStep arcs d x) hsz' v
    rw [h1, inStep_getD arcs d x v hsz, inCount_cons, inCount_single]
    omega

theorem inDegArr_exact (v : Fin K) :
    (inDegArr arcs).getD v.val 0
      = ((List.finRange arcs.size).filter
        (fun i => decide (headAt arcs i = v))).length := by
  unfold inDegArr
  have hsz : (Array.replicate K (0 : Nat)).size = K := Array.size_replicate
  have h := inDegArr_aux arcs (List.finRange arcs.size) (Array.replicate K 0) hsz v
  rw [getD_replicate_zero] at h
  simpa [inCount] using h

/-! ## Junction flags and unique-arc arrays -/

/-- Junction flags, computed by array indexing only. -/
def isJuncArr : Array Bool :=
  Array.ofFn (fun v : Fin K => decide ((outDegArr arcs).getD v.val 0 ≠ 1 ∨ (inDegArr arcs).getD v.val 0 ≠ 1))

theorem isJuncArr_size : (isJuncArr arcs).size = K := by
  unfold isJuncArr
  rw [Array.size_ofFn]

theorem isJuncArr_spec (v : Fin K) :
    (isJuncArr arcs)[v.val]'(by rw [isJuncArr_size]; exact v.isLt)
      = decide ((outDegArr arcs).getD v.val 0 ≠ 1 ∨ (inDegArr arcs).getD v.val 0 ≠ 1) := by
  unfold isJuncArr
  rw [Array.getElem_ofFn]

/-- First processed arc with a given projection value. -/
def firstArr (f : Fin arcs.size → Fin K) :
    Array (Option (Fin arcs.size)) :=
  (List.finRange arcs.size).foldl
    (fun o i => if o.getD ((f i).val) none = none
      then o.setIfInBounds ((f i).val) (some i) else o)
    (Array.replicate K none)

/-- First out-arc per vertex (first in index order). -/
def firstOutArr : Array (Option (Fin arcs.size)) := firstArr arcs (tailAt arcs)

/-- First in-arc per vertex (first in index order). -/
def firstInArr : Array (Option (Fin arcs.size)) := firstArr arcs (headAt arcs)

theorem getD_replicate_none (n : Nat) (v : Nat) :
    (Array.replicate n (none : Option (Fin arcs.size))).getD v none = none := by
  rw [getD_eq_getElem, Array.getElem?_replicate]
  by_cases h : v < n <;> simp [h]

theorem head_nil_iff {α : Type} (l : List α) : l.head? = none ↔ l = [] := by
  cases l with
  | nil => simp
  | cons _ _ => simp

theorem firstArr_step (f : Fin arcs.size → Fin K)
    (P : List (Fin arcs.size)) (o : Array (Option (Fin arcs.size)))
    (hbase : ∀ v : Fin K, o.getD v.val none
      = ((P.filter (fun i => decide (f i = v))).head?))
    (hsz : o.size = K)
    (x : Fin arcs.size) :
    ∀ v : Fin K, ((if o.getD ((f x).val) none = none
      then o.setIfInBounds ((f x).val) (some x) else o).getD v.val none)
      = (((P ++ [x]).filter (fun i => decide (f i = v))).head?) := by
  intro v
  by_cases ho : o.getD ((f x).val) none = none
  · rw [ite_eq_left ho]
    have hP : (P.filter (fun i => decide (f i = f x))) = [] := by
      have h1 := hbase (f x)
      rw [ho] at h1
      exact (head_nil_iff _).mp h1.symm
    have hlt : (f x).val < o.size := by rw [hsz]; exact (f x).isLt
    have hget : ∀ w : Fin K, (o.setIfInBounds ((f x).val) (some x)).getD w.val none
        = if decide (f x = w) then some x else o.getD w.val none := by
      intro w
      rw [getD_setIfInBounds _ _ _ _ hlt]
      by_cases hw : decide (f x = w) = true
      · have heq : (f x).val = w.val := congrArg Fin.val (of_decide_eq_true hw)
        rw [ite_eq_left hw, ite_eq_left heq]
      · have hne : (f x).val ≠ w.val := fun he => hw (decide_eq_true (Fin.ext he))
        rw [ite_eq_right hne, ite_eq_right hw]
    rw [hget]
    by_cases hv : f x = v
    · subst hv
      have h3 : ((P ++ [x]).filter (fun i => decide (f i = f x))) = [x] := by
        rw [List.filter_append, hP, List.nil_append, List.filter_cons,
          ite_eq_left (decide_eq_true rfl), List.filter_nil]
      rw [ite_eq_left (decide_eq_true rfl), h3, List.head?_cons]
    · have h3 : ((P ++ [x]).filter (fun i => decide (f i = v)))
        = P.filter (fun i => decide (f i = v)) := by
        rw [List.filter_append]
        have h4 : ([x].filter (fun i => decide (f i = v))) = [] := by
          rw [List.filter_cons,
            ite_eq_right (fun h : decide (f x = v) = true => hv (of_decide_eq_true h)),
            List.filter_nil]
        rw [h4, List.append_nil]
      rw [h3, ite_eq_right (fun h : decide (f x = v) = true => hv (of_decide_eq_true h))]
      exact hbase v
  · rw [ite_eq_right ho]
    have h2 : ((P ++ [x]).filter (fun i => decide (f i = v)))
        = (P.filter (fun i => decide (f i = v)))
          ++ (if f x = v then [x] else []) := by
      rw [List.filter_append]
      by_cases hxv : f x = v
      · rw [ite_eq_left hxv, List.filter_cons, ite_eq_left (decide_eq_true hxv),
          List.filter_nil]
      · rw [ite_eq_right hxv, List.filter_cons,
          ite_eq_right (fun h : decide (f x = v) = true => hxv (of_decide_eq_true h)),
          List.filter_nil]
    rw [h2]
    by_cases hxv : f x = v
    · rw [ite_eq_left hxv]
      obtain ⟨u, hu⟩ : ∃ u, o.getD ((f x).val) none = some u := by
        cases h : o.getD ((f x).val) none with
        | none => exact absurd h ho
        | some u => exact ⟨u, rfl⟩
      have hne : (P.filter (fun i => decide (f i = v))) ≠ [] := by
        intro hnil
        have h4 := hbase v
        rw [hnil, List.head?_nil] at h4
        have h5 : o.getD v.val none = some u := by
          rw [← hxv]
          exact hu
        rw [h5] at h4
        exact absurd h4 (by simp)
      match hl : P.filter (fun i => decide (f i = v)) with
      | [] => exact absurd hl hne
      | y :: ys =>
        have h3 := hbase v
        rw [hl] at h3
        simp only [List.head?_cons] at h3 ⊢
        exact h3
    · rw [ite_eq_right hxv, List.append_nil]
      exact hbase v

theorem firstArr_aux (f : Fin arcs.size → Fin K)
    (l P : List (Fin arcs.size))
    (o : Array (Option (Fin arcs.size)))
    (hbase : ∀ v : Fin K, o.getD v.val none
      = ((P.filter (fun i => decide (f i = v))).head?))
    (hsz : o.size = K)
    (v : Fin K) :
    ((l.foldl (fun o i => if o.getD ((f i).val) none = none
      then o.setIfInBounds ((f i).val) (some i) else o) o).getD v.val none)
      = (((P ++ l).filter (fun i => decide (f i = v))).head?) := by
  revert P o hbase hsz v
  induction l with
  | nil =>
    intro P o hbase _ v
    simp only [List.foldl_nil, List.append_nil]
    exact hbase v
  | cons x xs ih =>
    intro P o hbase hsz v
    rw [List.foldl_cons]
    have hsz' : (if o.getD ((f x).val) none = none
        then o.setIfInBounds ((f x).val) (some x) else o).size = K := by
      by_cases ho : o.getD ((f x).val) none = none
      · rw [ite_eq_left ho, Array.size_setIfInBounds]
        exact hsz
      · rw [ite_eq_right ho]
        exact hsz
    have hstep := firstArr_step arcs f P o hbase hsz x
    have hP : P ++ x :: xs = (P ++ [x]) ++ xs := by simp [List.append_assoc]
    rw [hP]
    exact ih _ _ hstep hsz' v

theorem firstOutArr_spec (v : Fin K) :
    (firstOutArr arcs).getD v.val none
      = (((List.finRange arcs.size).filter
        (fun i => decide (tailAt arcs i = v))).head?) := by
  unfold firstOutArr firstArr
  have h := firstArr_aux arcs (fun i => tailAt arcs i) (List.finRange arcs.size) []
    (Array.replicate K none) (by intro w; rw [getD_replicate_none, List.filter_nil, List.head?_nil])
    (by rw [Array.size_replicate]) v
  simpa using h

theorem firstInArr_spec (v : Fin K) :
    (firstInArr arcs).getD v.val none
      = (((List.finRange arcs.size).filter
        (fun i => decide (headAt arcs i = v))).head?) := by
  unfold firstInArr firstArr
  have h := firstArr_aux arcs (fun i => headAt arcs i) (List.finRange arcs.size) []
    (Array.replicate K none) (by intro w; rw [getD_replicate_none, List.filter_nil, List.head?_nil]) (by rw [Array.size_replicate]) v
  simpa using h

/-! ## Filter transfer and degree agreement -/

/-- Index filter maps onto the word filter at `vdec v`. -/
theorem outFilter_image
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (v : Fin K) :
    (((List.finRange arcs.size).filter
      (fun i => decide (tailAt arcs i = v))).map (wordAt arcs)).toFinset
      = E.filter (fun w => winPrefix w = vdec v) := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    have htv : tailAt arcs i = v := of_decide_eq_true hi
    refine ⟨wordAt_mem arcs E hE i, ?_⟩
    have h := tailAt_winPrefix arcs vdec htail i
    rw [htv] at h
    exact h.symm
  · rintro ⟨hwE, hp⟩
    obtain ⟨i, hi⟩ := wordAt_surj arcs E hE hwE
    have htv : tailAt arcs i = v := by
      have h := tailAt_winPrefix arcs vdec htail i
      rw [hi] at h
      rw [hp] at h
      exact hvdec h
    exact ⟨i, ⟨trivial, decide_eq_true htv⟩, hi⟩

/-- Head-index filter maps onto the suffix word filter at `vdec v`. -/
theorem inFilter_image
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (v : Fin K) :
    (((List.finRange arcs.size).filter
      (fun i => decide (headAt arcs i = v))).map (wordAt arcs)).toFinset
      = E.filter (fun w => winSuffix w = vdec v) := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    have hhv : headAt arcs i = v := of_decide_eq_true hi
    refine ⟨wordAt_mem arcs E hE i, ?_⟩
    have h := headAt_winSuffix arcs vdec hhead i
    rw [hhv] at h
    exact h.symm
  · rintro ⟨hwE, hp⟩
    obtain ⟨i, hi⟩ := wordAt_surj arcs E hE hwE
    have hhv : headAt arcs i = v := by
      have h := headAt_winSuffix arcs vdec hhead i
      rw [hi] at h
      rw [hp] at h
      exact hvdec h
    exact ⟨i, ⟨trivial, decide_eq_true hhv⟩, hi⟩

theorem outDeg_eq_supOutDeg
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (v : Fin K) :
    (outDegArr arcs).getD v.val 0 = supOutDeg L E (vdec v) := by
  rw [outDegArr_exact, supOutDeg]
  have himg := outFilter_image arcs E vdec hE htail hvdec v
  have hnod : (((List.finRange arcs.size).filter
      (fun i => decide (tailAt arcs i = v))).map (wordAt arcs)).Nodup :=
    List.Nodup.map (wordAt_inj arcs E hE hnodup)
      (List.Nodup.filter _ (List.nodup_finRange _))
  rw [← himg, List.toFinset_card_of_nodup hnod, List.length_map]

theorem inDeg_eq_supInDeg
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (v : Fin K) :
    (inDegArr arcs).getD v.val 0 = supInDeg L E (vdec v) := by
  rw [inDegArr_exact, supInDeg]
  have himg := inFilter_image arcs E vdec hE hhead hvdec v
  have hnod : (((List.finRange arcs.size).filter
      (fun i => decide (headAt arcs i = v))).map (wordAt arcs)).Nodup :=
    List.Nodup.map (wordAt_inj arcs E hE hnodup)
      (List.Nodup.filter _ (List.nodup_finRange _))
  rw [← himg, List.toFinset_card_of_nodup hnod, List.length_map]

/-- Array junction flag agrees with the degree disjunction at `vdec v`. -/
theorem isJuncArr_eq
    (v : Fin K) :
    (isJuncArr arcs)[v.val]'(by rw [isJuncArr_size]; exact v.isLt)
      = decide ((outDegArr arcs).getD v.val 0 ≠ 1
        ∨ (inDegArr arcs).getD v.val 0 ≠ 1) :=
  isJuncArr_spec arcs v

#print axioms wordAt_inj
#print axioms wordAt_surj
#print axioms outDegArr_exact
#print axioms inDegArr_exact
#print axioms wordAt_inj
#print axioms wordAt_surj
#print axioms outDegArr_exact
#print axioms inDegArr_exact

/-! ## Successor/predecessor arrays and agreement -/

/-- Forward step on indices: first out-arc at the head vertex, unless junction. -/
def succArr : Array (Option (Fin arcs.size)) :=
  Array.ofFn (fun i : Fin arcs.size =>
    if (isJuncArr arcs).getD ((headAt arcs i).val) false = false
    then (firstOutArr arcs).getD ((headAt arcs i).val) none
    else none)

/-- Backward step on indices: first in-arc at the tail vertex, unless junction. -/
def predArr : Array (Option (Fin arcs.size)) :=
  Array.ofFn (fun i : Fin arcs.size =>
    if (isJuncArr arcs).getD ((tailAt arcs i).val) false = false
    then (firstInArr arcs).getD ((tailAt arcs i).val) none
    else none)

theorem succArr_size : (succArr arcs).size = arcs.size := by
  unfold succArr
  rw [Array.size_ofFn]

theorem predArr_size : (predArr arcs).size = arcs.size := by
  unfold predArr
  rw [Array.size_ofFn]

theorem succArr_step (i : Fin arcs.size) :
    (succArr arcs)[i.val]'(by rw [succArr_size]; exact i.isLt)
    = (if (isJuncArr arcs).getD ((headAt arcs i).val) false = false
      then (firstOutArr arcs).getD ((headAt arcs i).val) none
      else none) := by
  unfold succArr
  rw [Array.getElem_ofFn]

theorem predArr_step (i : Fin arcs.size) :
    (predArr arcs)[i.val]'(by rw [predArr_size]; exact i.isLt)
    = (if (isJuncArr arcs).getD ((tailAt arcs i).val) false = false
      then (firstInArr arcs).getD ((tailAt arcs i).val) none
      else none) := by
  unfold predArr
  rw [Array.getElem_ofFn]

/-- The junction flag read via `getD` equals the degree disjunction. -/
theorem isJuncArr_getD
    (v : Fin K) :
    (isJuncArr arcs).getD v.val false
      = decide ((outDegArr arcs).getD v.val 0 ≠ 1
        ∨ (inDegArr arcs).getD v.val 0 ≠ 1) := by
  rw [getD_eq_getElem]
  have h : (isJuncArr arcs)[v.val]? = some ((isJuncArr arcs)[v.val]'(by rw [isJuncArr_size]; exact v.isLt)) :=
    Array.getElem?_eq_getElem (by rw [isJuncArr_size]; exact v.isLt)
  rw [h, Option.getD_some]
  exact isJuncArr_spec arcs v


/-- Forward index step agrees with `succ` on words. -/
theorem succArr_word
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (i : Fin arcs.size) :
    Option.map (wordAt arcs)
      ((succArr arcs)[i.val]'(by rw [succArr_size]; exact i.isLt))
      = succ L E (wordAt arcs i) := by
  set w := wordAt arcs i with hw
  set v := headAt arcs i with hv
  have hsuf : vdec v = winSuffix w := headAt_winSuffix arcs vdec hhead i
  have hout : (outDegArr arcs).getD v.val 0 = supOutDeg L E (vdec v) :=
    outDeg_eq_supOutDeg arcs E vdec hE hnodup htail hvdec v
  have hin : (inDegArr arcs).getD v.val 0 = supInDeg L E (vdec v) :=
    inDeg_eq_supInDeg arcs E vdec hE hnodup hhead hvdec v
  have hflag : (isJuncArr arcs).getD v.val false
      = decide ((outDegArr arcs).getD v.val 0 ≠ 1
        ∨ (inDegArr arcs).getD v.val 0 ≠ 1) := isJuncArr_getD arcs v
  rw [succArr_step]
  by_cases hj : (isJuncArr arcs).getD v.val false = false
  · rw [ite_eq_left hj]
    have hdeg1 : (outDegArr arcs).getD v.val 0 = 1
        ∧ (inDegArr arcs).getD v.val 0 = 1 := by
      rw [hflag] at hj
      have h := of_decide_eq_false hj
      push Not at h
      exact h
    have ho1 : supOutDeg L E (vdec v) = 1 := hout.symm.trans hdeg1.1
    have hi1 : supInDeg L E (vdec v) = 1 := hin.symm.trans hdeg1.2
    have hmem : winSuffix w ∉ supJunctions L E := by
      intro hcon
      obtain ⟨-, hcon2⟩ := Finset.mem_filter.mp hcon
      rw [← hsuf, ← hout, ← hin] at hcon2
      rcases hcon2 with h | h
      · omega
      · omega
    have hcard : (E.filter (fun u => winPrefix u = winSuffix w)).card = 1 := by
      have heq : (E.filter (fun u => winPrefix u = winSuffix w))
          = E.filter (fun u => winPrefix u = vdec v) := by
        rw [← hsuf]
      rw [heq]
      unfold supOutDeg at ho1
      exact ho1
    have hsucc : succ L E w = some (Classical.choose (Finset.card_eq_one.mp hcard)) := by
      unfold succ
      rw [ite_eq_right hmem, dite_eq_left hcard]
    rw [hsucc]
    -- the out-index filter has length one
    have hlen : (((List.finRange arcs.size).filter
        (fun j => decide (tailAt arcs j = v))).length) = 1 := by
      have h := outDegArr_exact arcs v
      omega
    obtain ⟨j, hjF⟩ := List.length_eq_one_iff.mp hlen
    have hjhead : (((List.finRange arcs.size).filter
        (fun j => decide (tailAt arcs j = v))).head?) = some j := by
      rw [hjF]
      rfl
    have hfirst : (firstOutArr arcs).getD v.val none = some j := by
      rw [firstOutArr_spec]
      exact hjhead
    rw [hfirst]
    simp only [Option.map_some]
    -- the unique word is the chosen one
    have hjmem : wordAt arcs j ∈ E.filter (fun u => winPrefix u = winSuffix w) := by
      rw [Finset.mem_filter]
      have hFmem : j ∈ ((List.finRange arcs.size).filter
          (fun j => decide (tailAt arcs j = v))) := by
        rw [hjF]
        exact List.mem_singleton_self j
      have hmemF := List.mem_filter.mp hFmem
      refine ⟨wordAt_mem arcs E hE j, ?_⟩
      have htv : tailAt arcs j = v := of_decide_eq_true hmemF.2
      have h := tailAt_winPrefix arcs vdec htail j
      rw [htv, hsuf] at h
      exact h.symm
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hch : Classical.choose (Finset.card_eq_one.mp hcard) = wordAt arcs j := by
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
      rw [hspec] at hjmem
      exact (Finset.mem_singleton.mp hjmem).symm
    rw [hch]
  · rw [ite_eq_right hj]
    have hdeg : (outDegArr arcs).getD v.val 0 ≠ 1
        ∨ (inDegArr arcs).getD v.val 0 ≠ 1 := by
      have hdec : decide ((outDegArr arcs).getD v.val 0 ≠ 1
          ∨ (inDegArr arcs).getD v.val 0 ≠ 1) = true := by
        by_contra hc
        have hc' : decide ((outDegArr arcs).getD v.val 0 ≠ 1
            ∨ (inDegArr arcs).getD v.val 0 ≠ 1) = false :=
          Bool.eq_false_of_ne_true hc
        exact hj (by rw [hflag, hc'])
      exact of_decide_eq_true hdec
    have hnone : succ L E w = none := by
      unfold succ
      by_cases hJ : winSuffix w ∈ supJunctions L E
      · rw [ite_eq_left hJ]
      · rw [ite_eq_right hJ]
        have hcard : (E.filter (fun u => winPrefix u = winSuffix w)).card
            = (outDegArr arcs).getD v.val 0 := by
          have heq : (E.filter (fun u => winPrefix u = winSuffix w))
              = E.filter (fun u => winPrefix u = vdec v) := by
            rw [← hsuf]
          rw [heq]
          show supOutDeg L E (vdec v) = (outDegArr arcs).getD v.val 0
          exact hout.symm
        by_cases ho : (outDegArr arcs).getD v.val 0 = 1
        · -- then the in-degree is off, and the suffix is a junction after all
          have hi1 : (inDegArr arcs).getD v.val 0 ≠ 1 := by
            rcases hdeg with h | h
            · exact absurd h (by omega)
            · exact h
          exfalso
          apply hJ
          have hsup : vdec v ∈ supVerts L E := by
            unfold supVerts
            rw [Finset.mem_image]
            have h2 : (E.filter (fun u => winPrefix u = vdec v)).card
                = supOutDeg L E (vdec v) := rfl
            have h1 : (E.filter (fun u => winPrefix u = vdec v)).card = 1 := by
              rw [h2, ← hout]
              exact ho
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
            have hmem : a ∈ E.filter (fun u => winPrefix u = vdec v) := by
              rw [ha]
              exact Finset.mem_singleton_self a
            have hmem2 := Finset.mem_filter.mp hmem
            exact ⟨a, hmem2.1, hmem2.2⟩
          have hcond : supOutDeg L E (vdec v) ≠ 1 ∨ supInDeg L E (vdec v) ≠ 1 := by
            rw [← hout, ← hin]
            exact Or.inr hi1
          unfold supJunctions
          rw [Finset.mem_filter]
          exact ⟨hsuf ▸ hsup, hsuf ▸ hcond⟩
        · rw [dite_eq_right (by rw [hcard]; exact ho)]
    rw [hnone]
    rfl


/-- Backward index step agrees with `pred` on words. -/
theorem predArr_word
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (i : Fin arcs.size) :
    Option.map (wordAt arcs)
      ((predArr arcs)[i.val]'(by rw [predArr_size]; exact i.isLt))
      = pred L E (wordAt arcs i) := by
  set w := wordAt arcs i with hw
  set v := tailAt arcs i with hv
  have hpre : vdec v = winPrefix w := tailAt_winPrefix arcs vdec htail i
  have hout : (outDegArr arcs).getD v.val 0 = supOutDeg L E (vdec v) :=
    outDeg_eq_supOutDeg arcs E vdec hE hnodup htail hvdec v
  have hin : (inDegArr arcs).getD v.val 0 = supInDeg L E (vdec v) :=
    inDeg_eq_supInDeg arcs E vdec hE hnodup hhead hvdec v
  have hflag : (isJuncArr arcs).getD v.val false
      = decide ((outDegArr arcs).getD v.val 0 ≠ 1
        ∨ (inDegArr arcs).getD v.val 0 ≠ 1) := isJuncArr_getD arcs v
  rw [predArr_step]
  by_cases hj : (isJuncArr arcs).getD v.val false = false
  · rw [ite_eq_left hj]
    have hdeg1 : (outDegArr arcs).getD v.val 0 = 1
        ∧ (inDegArr arcs).getD v.val 0 = 1 := by
      rw [hflag] at hj
      have h := of_decide_eq_false hj
      push Not at h
      exact h
    have ho1 : supOutDeg L E (vdec v) = 1 := hout.symm.trans hdeg1.1
    have hi1 : supInDeg L E (vdec v) = 1 := hin.symm.trans hdeg1.2
    have hmem : winPrefix w ∉ supJunctions L E := by
      intro hcon
      obtain ⟨-, hcon2⟩ := Finset.mem_filter.mp hcon
      rw [← hpre, ← hout, ← hin] at hcon2
      rcases hcon2 with h | h
      · omega
      · omega
    have hcard : (E.filter (fun u => winSuffix u = winPrefix w)).card = 1 := by
      have heq : (E.filter (fun u => winSuffix u = winPrefix w))
          = E.filter (fun u => winSuffix u = vdec v) := by
        rw [← hpre]
      rw [heq]
      unfold supInDeg at hi1
      exact hi1
    have hpred : pred L E w = some (Classical.choose (Finset.card_eq_one.mp hcard)) := by
      unfold pred
      rw [ite_eq_right hmem, dite_eq_left hcard]
    rw [hpred]
    have hlen : (((List.finRange arcs.size).filter
        (fun j => decide (headAt arcs j = v))).length) = 1 := by
      have h := inDegArr_exact arcs v
      omega
    obtain ⟨j, hjF⟩ := List.length_eq_one_iff.mp hlen
    have hjhead : (((List.finRange arcs.size).filter
        (fun j => decide (headAt arcs j = v))).head?) = some j := by
      rw [hjF]
      rfl
    have hfirst : (firstInArr arcs).getD v.val none = some j := by
      rw [firstInArr_spec]
      exact hjhead
    rw [hfirst]
    simp only [Option.map_some]
    have hjmem : wordAt arcs j ∈ E.filter (fun u => winSuffix u = winPrefix w) := by
      rw [Finset.mem_filter]
      have hFmem : j ∈ ((List.finRange arcs.size).filter
          (fun j => decide (headAt arcs j = v))) := by
        rw [hjF]
        exact List.mem_singleton_self j
      have hmemF := List.mem_filter.mp hFmem
      refine ⟨wordAt_mem arcs E hE j, ?_⟩
      have hhv : headAt arcs j = v := of_decide_eq_true hmemF.2
      have h := headAt_winSuffix arcs vdec hhead j
      rw [hhv, hpre] at h
      exact h.symm
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hch : Classical.choose (Finset.card_eq_one.mp hcard) = wordAt arcs j := by
      have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard)
      rw [hspec] at hjmem
      exact (Finset.mem_singleton.mp hjmem).symm
    rw [hch]
  · rw [ite_eq_right hj]
    have hdeg : (outDegArr arcs).getD v.val 0 ≠ 1
        ∨ (inDegArr arcs).getD v.val 0 ≠ 1 := by
      have hdec : decide ((outDegArr arcs).getD v.val 0 ≠ 1
          ∨ (inDegArr arcs).getD v.val 0 ≠ 1) = true := by
        by_contra hc
        have hc' : decide ((outDegArr arcs).getD v.val 0 ≠ 1
            ∨ (inDegArr arcs).getD v.val 0 ≠ 1) = false :=
          Bool.eq_false_of_ne_true hc
        exact hj (by rw [hflag, hc'])
      exact of_decide_eq_true hdec
    have hnone : pred L E w = none := by
      unfold pred
      by_cases hJ : winPrefix w ∈ supJunctions L E
      · rw [ite_eq_left hJ]
      · rw [ite_eq_right hJ]
        have hcard : (E.filter (fun u => winSuffix u = winPrefix w)).card
            = (inDegArr arcs).getD v.val 0 := by
          have heq : (E.filter (fun u => winSuffix u = winPrefix w))
              = E.filter (fun u => winSuffix u = vdec v) := by
            rw [← hpre]
          rw [heq]
          show supInDeg L E (vdec v) = (inDegArr arcs).getD v.val 0
          exact hin.symm
        by_cases ho : (inDegArr arcs).getD v.val 0 = 1
        · have ho1' : (outDegArr arcs).getD v.val 0 ≠ 1 := by
            rcases hdeg with h | h
            · exact h
            · exact absurd h (by omega)
          exfalso
          apply hJ
          have hsup : vdec v ∈ supVerts L E := by
            unfold supVerts
            rw [Finset.mem_image]
            refine ⟨wordAt arcs i, wordAt_mem arcs E hE i, ?_⟩
            have h := tailAt_winPrefix arcs vdec htail i
            rw [← hv] at h
            exact h.symm
          have hcond : supOutDeg L E (vdec v) ≠ 1 ∨ supInDeg L E (vdec v) ≠ 1 := by
            rw [← hout, ← hin]
            exact Or.inl ho1'
          unfold supJunctions
          rw [Finset.mem_filter]
          exact ⟨hpre ▸ hsup, hpre ▸ hcond⟩
        · rw [dite_eq_right (by rw [hcard]; exact ho)]
    rw [hnone]
    rfl


/-! ## Fuel-bounded index walk and word correspondence -/

/-- One backward step on indices. -/
def stepArr (x : Option (Fin arcs.size)) : Option (Fin arcs.size) :=
  x.bind (fun i => (predArr arcs)[i.val]'(by rw [predArr_size]; exact i.isLt))

/-- Fuel-bounded backward walk: the global fuel `arcs.size` is shared by all seeds. -/
def walkArr : Nat → Option (Fin arcs.size) → Option (Fin arcs.size)
  | 0, x => x
  | n + 1, x => walkArr n (stepArr arcs x)

theorem walkArr_zero (x : Option (Fin arcs.size)) : walkArr arcs 0 x = x := rfl

theorem walkArr_succ (n : Nat) (x : Option (Fin arcs.size)) :
    walkArr arcs (n + 1) x = walkArr arcs n (stepArr arcs x) := rfl

theorem stepArr_none : stepArr arcs none = none := rfl

theorem walkArr_none (n : Nat) : walkArr arcs n none = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [walkArr_succ, stepArr_none, ih]

/-- The index walk maps onto the word walk. -/
theorem walkArr_word
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec) :
    ∀ (n : Nat) (x : Option (Fin arcs.size)),
    Option.map (wordAt arcs) (walkArr arcs n x)
      = (Option.map (wordAt arcs) x).bind (fun w => predIt L E n w) := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [walkArr_zero]
    cases x with
    | none => rfl
    | some i => rfl
  | succ k ih =>
    intro x
    cases x with
    | none =>
      simp only [Option.map_none, Option.bind_none, walkArr_succ, stepArr_none,
        walkArr_none]
    | some i =>
      simp only [Option.map_some, Option.bind_some]
      have h := ih (stepArr arcs (some i))
      have hmap : Option.map (wordAt arcs) (stepArr arcs (some i))
          = pred L E (wordAt arcs i) := by
        unfold stepArr
        simp only [Option.bind_some]
        exact predArr_word arcs E vdec hE hnodup htail hhead hvdec i
      rw [walkArr_succ, h, hmap, predIt_succ]

#print axioms walkArr_word


/-! ## Seeds and representative assignment -/

/-- Array seed flags: arcs whose tail vertex is a junction (by degree test). -/
def isSeedArr : Array Bool :=
  Array.ofFn (fun i : Fin arcs.size =>
    (isJuncArr arcs).getD ((tailAt arcs i).val) false)

theorem isSeedArr_size : (isSeedArr arcs).size = arcs.size := by
  unfold isSeedArr
  rw [Array.size_ofFn]

theorem isSeedArr_spec (i : Fin arcs.size) :
    (isSeedArr arcs).getD i.val false
      = (isJuncArr arcs).getD ((tailAt arcs i).val) false := by
  rw [getD_eq_getElem]
  have h : (isSeedArr arcs)[i.val]? = some ((isSeedArr arcs)[i.val]'(by rw [isSeedArr_size]; exact i.isLt)) :=
    Array.getElem?_eq_getElem (by rw [isSeedArr_size]; exact i.isLt)
  rw [h, Option.getD_some]
  unfold isSeedArr
  rw [Array.getElem_ofFn]

/-- Array seeds are exactly the junction-tail words. -/
theorem isSeedArr_iff
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (i : Fin arcs.size) :
    (isSeedArr arcs).getD i.val false = true
      ↔ winPrefix (wordAt arcs i) ∈ supJunctions L E := by
  rw [isSeedArr_spec]
  have hpre : winPrefix (wordAt arcs i) = vdec (tailAt arcs i) :=
    (tailAt_winPrefix arcs vdec htail i).symm
  have hout : (outDegArr arcs).getD (tailAt arcs i).val 0
      = supOutDeg L E (vdec (tailAt arcs i)) :=
    outDeg_eq_supOutDeg arcs E vdec hE hnodup htail hvdec (tailAt arcs i)
  have hin : (inDegArr arcs).getD (tailAt arcs i).val 0
      = supInDeg L E (vdec (tailAt arcs i)) :=
    inDeg_eq_supInDeg arcs E vdec hE hnodup hhead hvdec (tailAt arcs i)
  have hflag := isJuncArr_getD arcs (tailAt arcs i)
  rw [hflag] at ⊢
  constructor
  · intro h
    have hcond := of_decide_eq_true h
    rw [hout, hin] at hcond
    have hsup : vdec (tailAt arcs i) ∈ supVerts L E := by
      unfold supVerts
      rw [Finset.mem_image]
      exact ⟨wordAt arcs i, wordAt_mem arcs E hE i, hpre⟩
    unfold supJunctions
    rw [Finset.mem_filter]
    rw [← hpre] at hsup hcond
    exact ⟨hsup, hcond⟩
  · intro h
    have hmem := Finset.mem_filter.mp h
    have hsup := hmem.1
    have hcond := hmem.2
    rw [hpre] at hsup hcond
    rw [← hout, ← hin] at hcond
    exact decide_eq_true hcond

/-- Lex-least fallback index by a single fold (genuine array computation). -/
def fallbackIdx (hne : 0 < arcs.size) : Fin arcs.size :=
  (List.finRange arcs.size).foldl
    (fun j i => if readWord (wordAt arcs i) < readWord (wordAt arcs j) then i else j)
    ⟨0, hne⟩

/-- Array representative: seed found within the global fuel bound, else fallback. -/
def repIdx (hne : 0 < arcs.size) (i : Fin arcs.size) : Fin arcs.size :=
  match (List.range (arcs.size + 1)).find?
      (fun n => decide (∃ s, walkArr arcs n (some i) = some s
        ∧ (isSeedArr arcs).getD s.val false = true)) with
  | some n => (walkArr arcs n (some i)).getD i
  | none => fallbackIdx arcs hne

#print axioms walkArr_word
#print axioms isSeedArr_iff

/-! ## Fuel bound and canonical correspondence -/

theorem find?_some_mem {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil =>
    rw [List.find?_nil] at h
    exact absurd h (by simp)
  | cons x xs ih =>
    rw [List.find?_cons] at h
    by_cases hx : p x = true
    · simp only [hx] at h
      obtain rfl := Option.some.inj h
      exact ⟨List.mem_cons_self, hx⟩
    · simp only [hx] at h
      have h2 := ih h
      exact ⟨List.mem_cons_of_mem _ h2.1, h2.2⟩


/-! ## Global linear fuel bound -/

/-- Every backward seed-hit happens within `arcs.size` steps. -/
theorem seedHit_bound
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    {w : DNARead L} (hw : w ∈ E)
    {n : Nat} {t : DNARead L}
    (hs : predIt L E n w = some t) (hseed : t ∈ seedF L E) :
    n < arcs.size + 1 := by
  have hcard : E.card = arcs.size := by
    rw [hE, List.toFinset_card_of_nodup hnodup, List.length_map,
      Array.length_toList]
  have hmem_s : t ∈ E := seedF_sub L E hseed
  -- forward view from the seed
  have hsw : succIt L E n t = some w :=
    succIt_predIt L E n w t hw hs
  -- every prefix iterate is defined
  have hsome : ∀ m, m ≤ n → ∃ u, succIt L E m t = some u := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h2 := hsw
    rw [succIt_add] at h2
    cases hsm : succIt L E m t with
    | none =>
      rw [hsm, Option.bind_none] at h2
      exact absurd h2 (by simp)
    | some u => exact ⟨u, rfl⟩
  -- the prefix iterates are pairwise distinct and land in E
  have hmem : ∀ (m : Fin (n + 1)),
      (hsome m.val (Nat.le_of_lt_succ m.isLt)).choose ∈ E := by
    intro m
    exact succIt_mem L E m.val _ _
      hmem_s (hsome m.val (Nat.le_of_lt_succ m.isLt)).choose_spec
  have hdist : ∀ (a b : Fin (n + 1)),
      (hsome a.val (Nat.le_of_lt_succ a.isLt)).choose
        = (hsome b.val (Nat.le_of_lt_succ b.isLt)).choose → a = b := by
    intro a b hab
    have ea := (hsome a.val (Nat.le_of_lt_succ a.isLt)).choose_spec
    have eb := (hsome b.val (Nat.le_of_lt_succ b.isLt)).choose_spec
    rw [hab] at ea
    have hcc := chain_inj L E hseed hseed ea eb
    exact Fin.ext hcc.1
  -- pigeonhole: n + 1 distinct edges fit in E
  have hle : n + 1 ≤ E.card := by
    by_contra hc
    push Not at hc
    have hlt : E.card < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hc
    obtain ⟨a, _, b, _, hne, hab⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
        (s := Finset.univ)
        (t := E)
        (f := fun m => (hsome m.val (Nat.le_of_lt_succ m.isLt)).choose)
        (fun m _ => hmem m)
    exact hne (hdist a b hab)
  omega


/-! ## Canonical correspondence -/

/-- Word-level: the backward-walk representative is the chain representative. -/
theorem repAssign_eq_chainRep {D : DNAGenome} (hE : E = supportEdges D L)
    (hJ : supJunctions L E ≠ ∅)
    {w : DNARead L} (hw : w ∈ E) :
    repAssign L E w = chainRep L E w := by
  obtain ⟨s, hs, hassign, hpred⟩ :=
    repAssign_spec L E (exists_seed_pred' L E hE hw hJ)
  obtain ⟨p, hp, hpw, hrep⟩ := chainRep_spec L E (segPt_cover L E hE hJ hw)
  have hp1 : p.1 ∈ seedF L E := segSet_fst L E hp
  have e1 : succIt L E (Nat.find (exists_seed_pred' L E hE hw hJ)) s = some w :=
    succIt_predIt L E _ w s hw hpred
  have e2 : succIt L E p.2 p.1 = some w := by
    have h2 := segPt_get_eq L E hp
    rw [hpw] at h2
    exact h2
  have heq := chain_inj L E hp1 hs e2 e1
  rw [hassign, hrep]
  exact heq.2.symm


/-- Index representative agrees with the word representative (junction case). -/
theorem repIdx_word
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    {D : DNAGenome} (hE' : E = supportEdges D L)
    (hJ : supJunctions L E ≠ ∅)
    (hne : 0 < arcs.size)
    (i : Fin arcs.size) :
    wordAt arcs (repIdx arcs hne i) = repAssign L E (wordAt arcs i) := by
  set w := wordAt arcs i with hw
  have hwE : w ∈ E := wordAt_mem arcs E hE i
  obtain ⟨nw, sw, hpredw, hsw⟩ := exists_seed_pred' L E hE' hwE hJ
  have hbound : nw < arcs.size + 1 :=
    seedHit_bound arcs E hE hnodup hwE hpredw hsw
  -- the word-level hit transfers to an index hit
  have hPw : (fun n => decide (∃ s, walkArr arcs n (some i) = some s
      ∧ (isSeedArr arcs).getD s.val false = true)) nw = true := by
    have hmap := walkArr_word arcs E vdec hE hnodup htail hhead hvdec nw (some i)
    simp only [Option.map_some, Option.bind_some] at hmap
    rw [hpredw] at hmap
    cases hwn : walkArr arcs nw (some i) with
    | none =>
      rw [hwn, Option.map_none] at hmap
      exact absurd hmap (by simp)
    | some j =>
      have hjw : wordAt arcs j = sw := by
        have h2 := hmap
        rw [hwn, Option.map_some] at h2
        exact Option.some.inj h2
      apply decide_eq_true
      refine ⟨j, hwn, ?_⟩
      rw [isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec j, hjw]
      exact (Finset.mem_filter.mp hsw).2
  have hmemR : nw ∈ List.range (arcs.size + 1) := List.mem_range.mpr hbound
  have hne_find : (List.range (arcs.size + 1)).find?
      (fun n => decide (∃ s, walkArr arcs n (some i) = some s
        ∧ (isSeedArr arcs).getD s.val false = true)) ≠ none := by
    intro hcon
    rw [List.find?_eq_none] at hcon
    exact (hcon nw hmemR) hPw
  obtain ⟨nstar, hstar⟩ : ∃ n, (List.range (arcs.size + 1)).find?
      (fun n => decide (∃ s, walkArr arcs n (some i) = some s
        ∧ (isSeedArr arcs).getD s.val false = true)) = some n := by
    cases hfind : (List.range (arcs.size + 1)).find? _ with
    | none => exact absurd hfind hne_find
    | some n => exact ⟨n, rfl⟩
  have hstarP := (find?_some_mem hstar).2
  simp only [decide_eq_true_eq] at hstarP
  obtain ⟨sstar, hs1, hs2⟩ := hstarP
  have hrep : repIdx arcs hne i
      = (walkArr arcs nstar (some i)).getD i := by
    unfold repIdx
    rw [hstar]
  rw [hrep, hs1, Option.getD_some]
  -- the found seed matches the word representative
  have hmap := walkArr_word arcs E vdec hE hnodup htail hhead hvdec nstar (some i)
  simp only [Option.map_some, Option.bind_some, hs1] at hmap
  have hpredstar : predIt L E nstar w = some (wordAt arcs sstar) := hmap.symm
  have hseedstar : wordAt arcs sstar ∈ seedF L E := by
    have hmem2 := wordAt_mem arcs E hE sstar
    have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec sstar).mp hs2
    unfold seedF
    rw [Finset.mem_filter]
    exact ⟨hmem2, hj⟩
  obtain ⟨srep, hsrep, hassign, hpredrep⟩ :=
    repAssign_spec L E (exists_seed_pred' L E hE' hwE hJ)
  have e1 : succIt L E nstar (wordAt arcs sstar) = some w :=
    succIt_predIt L E nstar w _ hwE hpredstar
  have e2 : succIt L E (Nat.find (exists_seed_pred' L E hE' hwE hJ)) srep = some w :=
    succIt_predIt L E _ w srep hwE hpredrep
  have heq := chain_inj L E hseedstar hsrep e1 e2
  rw [hassign]
  exact heq.2


/-- Index representative is the canonical chain representative (junction case). -/
theorem repIdx_chainRep
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    {D : DNAGenome} (hE' : E = supportEdges D L)
    (hJ : supJunctions L E ≠ ∅)
    (hne : 0 < arcs.size)
    (i : Fin arcs.size) :
    wordAt arcs (repIdx arcs hne i) = chainRep L E (wordAt arcs i) := by
  rw [repIdx_word arcs E vdec hE hnodup htail hhead hvdec hE' hJ hne i,
    repAssign_eq_chainRep E hE' hJ (wordAt_mem arcs E hE i)]


/-! ## Junction-free fallback -/

theorem step_min_le (j x : Fin arcs.size) :
    readWord (wordAt arcs
      (if readWord (wordAt arcs x) < readWord (wordAt arcs j) then x else j))
      ≤ readWord (wordAt arcs j) := by
  by_cases h : readWord (wordAt arcs x) < readWord (wordAt arcs j)
  · rw [ite_eq_left h]
    exact LT.lt.le h
  · rw [ite_eq_right h]

/-- Fold invariant: the accumulator is `readWord`-minimal among processed indices. -/
theorem foldl_min_le :
    ∀ (l : List (Fin arcs.size)) (j : Fin arcs.size) (k : Fin arcs.size),
    k ∈ j :: l →
    readWord (wordAt arcs (l.foldl
      (fun j i => if readWord (wordAt arcs i) < readWord (wordAt arcs j)
        then i else j) j))
      ≤ readWord (wordAt arcs k) := by
  intro l
  induction l with
  | nil =>
    intro j k hk
    simp only [List.foldl_nil]
    rw [List.mem_singleton.mp hk]
  | cons x xs ih =>
    intro j k hk
    rw [List.foldl_cons]
    have hxx : x ∈ x :: xs := List.mem_cons.mpr (Or.inl rfl)
    by_cases h : readWord (wordAt arcs x) < readWord (wordAt arcs j)
    · have hj' : (if readWord (wordAt arcs x) < readWord (wordAt arcs j)
          then x else j) = x := ite_eq_left h
      rw [hj']
      simp only [List.mem_cons] at hk
      rcases hk with hjk | hxk | hmem
      · rw [hjk]
        exact le_trans (ih x x (List.mem_cons.mpr (Or.inl rfl))) (LT.lt.le h)
      · rw [hxk]
        exact ih x x (List.mem_cons.mpr (Or.inl rfl))
      · exact ih x k (List.mem_cons.mpr (Or.inr hmem))
    · have hj' : (if readWord (wordAt arcs x) < readWord (wordAt arcs j)
          then x else j) = j := ite_eq_right h
      rw [hj']
      simp only [List.mem_cons] at hk
      rcases hk with hjk | hxk | hmem
      · rw [hjk]
        exact ih j j (List.mem_cons.mpr (Or.inl rfl))
      · rw [hxk]
        exact le_trans (ih j j (List.mem_cons.mpr (Or.inl rfl)))
          (le_of_not_gt h)
      · exact ih j k (List.mem_cons.mpr (Or.inr hmem))

/-- The fallback index is `readWord`-minimal. -/
theorem fallbackIdx_min (hne : 0 < arcs.size) (k : Fin arcs.size) :
    readWord (wordAt arcs (fallbackIdx arcs hne))
      ≤ readWord (wordAt arcs k) := by
  unfold fallbackIdx
  exact foldl_min_le arcs (List.finRange arcs.size) ⟨0, hne⟩ k
    (List.mem_cons.mpr (Or.inr (List.mem_finRange k)))

/-- The fallback index reads the support fallback (junction-free case). -/
theorem fallbackIdx_word
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hne : 0 < arcs.size) (_hneE : E.Nonempty)
    (_hJ : supJunctions L E = ∅) :
    wordAt arcs (fallbackIdx arcs hne) = fallback L E := by
  apply fallback_unique
  · exact wordAt_mem arcs E hE (fallbackIdx arcs hne)
  · intro v hv
    obtain ⟨j, hj⟩ := wordAt_surj arcs E hE hv
    rw [← hj]
    exact fallbackIdx_min arcs hne j

/-- In the junction-free case the array representative is the support fallback. -/
theorem repIdx_fallback
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (hne : 0 < arcs.size) (hneE : E.Nonempty)
    (hJ : supJunctions L E = ∅)
    (i : Fin arcs.size) :
    wordAt arcs (repIdx arcs hne i) = fallback L E := by
  have hnoseed : ∀ n (s : Fin arcs.size), walkArr arcs n (some i) = some s →
      (isSeedArr arcs).getD s.val false = true → False := by
    intro n s hs hflag
    have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec s).mp hflag
    rw [hJ] at hj
    exact absurd hj (by simp)
  have hnone : (List.range (arcs.size + 1)).find?
      (fun n => decide (∃ s, walkArr arcs n (some i) = some s
        ∧ (isSeedArr arcs).getD s.val false = true)) = none := by
    rw [List.find?_eq_none]
    intro x _
    simp only [decide_eq_true_eq]
    rintro ⟨s, hs, hflag⟩
    exact hnoseed x s hs hflag
  have hrep : repIdx arcs hne i = fallbackIdx arcs hne := by
    unfold repIdx
    rw [hnone]
  rw [hrep]
  exact fallbackIdx_word arcs E hE hne hneE hJ


/-! ## Forward coverage: each edge visited exactly once -/

/-- One forward step on indices. -/
def stepSuccArr (x : Option (Fin arcs.size)) : Option (Fin arcs.size) :=
  x.bind (fun i => (succArr arcs)[i.val]'(by rw [succArr_size]; exact i.isLt))

/-- Fuel-bounded forward walk from a seed. -/
def succWalkArr : Nat → Option (Fin arcs.size) → Option (Fin arcs.size)
  | 0, x => x
  | n + 1, x => succWalkArr n (stepSuccArr arcs x)

theorem succWalkArr_zero (x : Option (Fin arcs.size)) :
    succWalkArr arcs 0 x = x := rfl

theorem succWalkArr_succ (n : Nat) (x : Option (Fin arcs.size)) :
    succWalkArr arcs (n + 1) x
      = succWalkArr arcs n (stepSuccArr arcs x) := rfl

theorem stepSuccArr_none : stepSuccArr arcs none = none := rfl

theorem succWalkArr_none (n : Nat) : succWalkArr arcs n none = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [succWalkArr_succ, stepSuccArr_none, ih]

/-- The forward index walk maps onto the word walk. -/
theorem succWalk_word
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec) :
    ∀ (n : Nat) (x : Option (Fin arcs.size)),
    Option.map (wordAt arcs) (succWalkArr arcs n x)
      = (Option.map (wordAt arcs) x).bind (fun w => succIt L E n w) := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [succWalkArr_zero]
    cases x with
    | none => rfl
    | some i => rfl
  | succ k ih =>
    intro x
    cases x with
    | none =>
      simp only [Option.map_none, Option.bind_none, succWalkArr_succ,
        stepSuccArr_none, succWalkArr_none]
    | some i =>
      simp only [Option.map_some, Option.bind_some]
      have h := ih (stepSuccArr arcs (some i))
      have hmap : Option.map (wordAt arcs) (stepSuccArr arcs (some i))
          = succ L E (wordAt arcs i) := by
        unfold stepSuccArr
        simp only [Option.bind_some]
        exact succArr_word arcs E vdec hE hnodup htail hhead hvdec i
      rw [succWalkArr_succ, h, hmap, succIt_succ]

/-- Every index lies on a forward walk from a seed. -/
theorem succWalk_cover
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    {D : DNAGenome} (hE' : E = supportEdges D L)
    (hJ : supJunctions L E ≠ ∅)
    (i : Fin arcs.size) :
    ∃ j n, (isSeedArr arcs).getD j.val false = true
      ∧ succWalkArr arcs n (some j) = some i := by
  have hwE := wordAt_mem arcs E hE i
  obtain ⟨p, hp, hpw⟩ := segPt_cover L E hE' hJ hwE
  obtain ⟨s, hs, n, hlt, hsp⟩ := (mem_segSet L E).mp hp
  obtain ⟨j, hjw⟩ := wordAt_surj arcs E hE (seedF_sub L E hs)
  have hseed : (isSeedArr arcs).getD j.val false = true := by
    rw [isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec j, hjw]
    exact (Finset.mem_filter.mp hs).2
  have hsw : succIt L E n s = some (wordAt arcs i) := by
    have h2 := segPt_get_eq L E hp
    rw [← hsp] at h2 hpw
    rw [hpw] at h2
    exact h2
  have hwalk : succWalkArr arcs n (some j) = some i := by
    have hmap := succWalk_word arcs E vdec hE hnodup htail hhead hvdec n (some j)
    simp only [Option.map_some, Option.bind_some, hjw] at hmap
    rw [hsw] at hmap
    cases hwn : succWalkArr arcs n (some j) with
    | none =>
      have hnone : (Option.map (wordAt arcs)
          (succWalkArr arcs n (some j))).isSome = true := by
        rw [hmap]
        rfl
      rw [hwn, Option.map_none] at hnone
      exact absurd hnone (by simp)
    | some i' =>
      have heq : i' = i := wordAt_inj arcs E hE hnodup (by
        have h2 := hmap
        rw [hwn, Option.map_some] at h2
        exact Option.some.inj h2)
      exact congrArg some heq
  exact ⟨j, n, hseed, hwalk⟩

/-- Seed walks are disjoint: an index determines its seed and depth. -/
theorem succWalk_unique
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    {j₁ j₂ : Fin arcs.size} {n₁ n₂ : Nat} {i : Fin arcs.size}
    (h1 : (isSeedArr arcs).getD j₁.val false = true)
    (h2 : (isSeedArr arcs).getD j₂.val false = true)
    (e1 : succWalkArr arcs n₁ (some j₁) = some i)
    (e2 : succWalkArr arcs n₂ (some j₂) = some i) :
    j₁ = j₂ ∧ n₁ = n₂ := by
  have m1 := succWalk_word arcs E vdec hE hnodup htail hhead hvdec n₁ (some j₁)
  have m2 := succWalk_word arcs E vdec hE hnodup htail hhead hvdec n₂ (some j₂)
  simp only [Option.map_some, Option.bind_some, e1] at m1
  simp only [Option.map_some, Option.bind_some, e2] at m2
  have s1 : wordAt arcs j₁ ∈ seedF L E := by
    have hmem := wordAt_mem arcs E hE j₁
    have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec j₁).mp h1
    unfold seedF
    rw [Finset.mem_filter]
    exact ⟨hmem, hj⟩
  have s2 : wordAt arcs j₂ ∈ seedF L E := by
    have hmem := wordAt_mem arcs E hE j₂
    have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec j₂).mp h2
    unfold seedF
    rw [Finset.mem_filter]
    exact ⟨hmem, hj⟩
  have hcc := chain_inj L E s1 s2 m1.symm m2.symm
  exact ⟨wordAt_inj arcs E hE hnodup hcc.2, hcc.1⟩

/-- Forward walks from seeds stay within the global fuel bound. -/
theorem succWalk_bound
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    {j i : Fin arcs.size} {n : Nat}
    (hseed : wordAt arcs j ∈ seedF L E)
    (hs : succWalkArr arcs n (some j) = some i) :
    n < arcs.size := by
  have hcard : E.card = arcs.size := by
    rw [hE, List.toFinset_card_of_nodup hnodup, List.length_map,
      Array.length_toList]
  have hmap := succWalk_word arcs E vdec hE hnodup htail hhead hvdec n (some j)
  simp only [Option.map_some, Option.bind_some, hs] at hmap
  -- hmap : succIt L E n (wordAt arcs j) = some (wordAt arcs i)
  have hmem_s : wordAt arcs j ∈ E := seedF_sub L E hseed
  have hsome : ∀ m, m ≤ n → ∃ u, succIt L E m (wordAt arcs j) = some u := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h2 := hmap
    rw [succIt_add] at h2
    cases hsm : succIt L E m (wordAt arcs j) with
    | none =>
      rw [hsm, Option.bind_none] at h2
      exact absurd h2 (by simp)
    | some u => exact ⟨u, rfl⟩
  have hmem : ∀ (m : Fin (n + 1)),
      (hsome m.val (Nat.le_of_lt_succ m.isLt)).choose ∈ E := by
    intro m
    exact succIt_mem L E m.val _ _
      hmem_s (hsome m.val (Nat.le_of_lt_succ m.isLt)).choose_spec
  have hdist : ∀ (a b : Fin (n + 1)),
      (hsome a.val (Nat.le_of_lt_succ a.isLt)).choose
        = (hsome b.val (Nat.le_of_lt_succ b.isLt)).choose → a = b := by
    intro a b hab
    have ea := (hsome a.val (Nat.le_of_lt_succ a.isLt)).choose_spec
    have eb := (hsome b.val (Nat.le_of_lt_succ b.isLt)).choose_spec
    rw [hab] at ea
    have hcc := chain_inj L E hseed hseed ea eb
    exact Fin.ext hcc.1
  have hle : n + 1 ≤ E.card := by
    by_contra hc
    push Not at hc
    have hlt : E.card < (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hc
    obtain ⟨a, _, b, _, hne, hab⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
        (s := Finset.univ)
        (t := E)
        (f := fun m => (hsome m.val (Nat.le_of_lt_succ m.isLt)).choose)
        (fun m _ => hmem m)
    exact hne (hdist a b hab)
  omega


/-! ## Representative flags and `GraphPrep` integration -/

/-- Global seed presence, computed by a fold over arc indices. -/
def anySeedArr : Bool :=
  (List.finRange arcs.size).any (fun i => (isSeedArr arcs).getD i.val false)

/-- Seeds exist iff junctions are nonempty. -/
theorem anySeedArr_iff
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec) :
    anySeedArr arcs = true ↔ supJunctions L E ≠ ∅ := by
  constructor
  · intro h
    unfold anySeedArr at h
    rw [List.any_eq_true] at h
    obtain ⟨i, _, hi⟩ := h
    have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec i).mp hi
    intro h0
    rw [h0] at hj
    exact absurd hj (by simp)
  · intro hJ
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    have hsup := (Finset.mem_filter.mp hv).1
    unfold supVerts at hsup
    rw [Finset.mem_image] at hsup
    obtain ⟨w, hwE, hpw⟩ := hsup
    obtain ⟨j, hjw⟩ := wordAt_surj arcs E hE hwE
    have hseed : (isSeedArr arcs).getD j.val false = true := by
      rw [isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec j, hjw, hpw]
      exact hv
    unfold anySeedArr
    rw [List.any_eq_true]
    exact ⟨j, List.mem_finRange j, hseed⟩

/-- Representative flags: seeds, or the fallback word when seed-free. -/
def isRepArr (hne : 0 < arcs.size) : Array Bool :=
  Array.ofFn (fun i => (isSeedArr arcs).getD i.val false ||
    (!(anySeedArr arcs) && decide (readWord (wordAt arcs i)
      = readWord (wordAt arcs (fallbackIdx arcs hne)))))

theorem isRepArr_size (hne : 0 < arcs.size) :
    (isRepArr arcs hne).size = arcs.size := by
  unfold isRepArr
  rw [Array.size_ofFn]

theorem isRepArr_spec (hne : 0 < arcs.size) (i : Fin arcs.size) :
    (isRepArr arcs hne).getD i.val false
      = ((isSeedArr arcs).getD i.val false ||
        (!(anySeedArr arcs) && decide (readWord (wordAt arcs i)
          = readWord (wordAt arcs (fallbackIdx arcs hne))))) := by
  rw [getD_eq_getElem]
  have h : (isRepArr arcs hne)[i.val]?
      = some ((isRepArr arcs hne)[i.val]'(by rw [isRepArr_size]; exact i.isLt)) :=
    Array.getElem?_eq_getElem (by rw [isRepArr_size]; exact i.isLt)
  rw [h, Option.getD_some]
  unfold isRepArr
  rw [Array.getElem_ofFn]

/-- Array flags agree with the canonical family. -/
theorem isRepArr_iff
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (hne : 0 < arcs.size) (hneE : E.Nonempty)
    (i : Fin arcs.size) :
    (isRepArr arcs hne).getD i.val false = true
      ↔ wordAt arcs i ∈ family L E := by
  rw [isRepArr_spec]
  by_cases hJ : supJunctions L E = ∅
  · have hfam : family L E = {fallback L E} :=
      family_empty_junction L E hJ hneE
    have hseed0 : ∀ k : Fin arcs.size, (isSeedArr arcs).getD k.val false = false := by
      intro k
      by_contra hc
      have htrue := Bool.eq_true_of_ne_false hc
      have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec k).mp htrue
      rw [hJ] at hj
      exact absurd hj (by simp)
    have hany0 : anySeedArr arcs = false := by
      by_contra hc
      have htrue := Bool.eq_true_of_ne_false hc
      unfold anySeedArr at htrue
      rw [List.any_eq_true] at htrue
      obtain ⟨k, _, hk⟩ := htrue
      rw [hseed0 k] at hk
      exact Bool.noConfusion hk
    rw [hseed0 i, hany0]
    simp only [Bool.not_false, Bool.true_and, Bool.false_or]
    constructor
    · intro h
      have heq := of_decide_eq_true h
      have hword : wordAt arcs i = fallback L E := by
        have h2 : wordAt arcs i = wordAt arcs (fallbackIdx arcs hne) :=
          readWord_injective L heq
        rw [h2]
        exact fallbackIdx_word arcs E hE hne hneE hJ
      rw [hfam, Finset.mem_singleton]
      exact hword
    · intro h
      rw [hfam, Finset.mem_singleton] at h
      have h2 : readWord (wordAt arcs i)
          = readWord (wordAt arcs (fallbackIdx arcs hne)) := by
        rw [h, fallbackIdx_word arcs E hE hne hneE hJ]
      exact decide_eq_true h2
  · have hfam : family L E = RepFamily L E := by
      unfold family
      rw [ite_eq_right hJ]
    have hany : anySeedArr arcs = true :=
      (anySeedArr_iff arcs E vdec hE hnodup htail hhead hvdec).mpr hJ
    rw [hany]
    simp only [Bool.not_true, Bool.false_and, Bool.or_false]
    constructor
    · intro h
      have hj := (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec i).mp h
      have hmem := wordAt_mem arcs E hE i
      rw [hfam]
      unfold RepFamily
      rw [Finset.mem_filter]
      exact ⟨hmem, Or.inl hj⟩
    · intro h
      rw [hfam] at h
      unfold RepFamily at h
      rw [Finset.mem_filter] at h
      rcases h.2 with hj | ⟨h0, _⟩
      · exact (isSeedArr_iff arcs E vdec hE hnodup htail hhead hvdec i).mpr hj
      · exact absurd h0 hJ

/-! ## `GraphPrep` integration (isRep clause only) -/

/-- Preprocessing from the dense arc array. Connectivity, unrealizability
and observed counts stay explicit hypotheses (another agent owns the
observed-graph bridge); only the `isRep` clause is discharged here.
`R L E` is definitionally `family L E`. -/
def prepChain (hne : 0 < arcs.size) :
    AssemblyP1.CleanMainComposition.LargeInfo L K := {
  accepted := true
  observed := fun _ => 0
  isRep := fun e => decide (∃ j : Fin arcs.size,
    readWord (wordAt arcs j) = readWord e.word
      ∧ (isRepArr arcs hne).getD j.val false = true)
}

/-- The `isRep` clause of `GraphValid` for the array preprocessing. -/
theorem prepChain_isRep
    (hE : E = (arcs.toList.map Arc.word).toFinset)
    (hnodup : (arcs.toList.map Arc.word).Nodup)
    (htail : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).tail)
      = winPrefix (arcs[i.val]'i.isLt).word)
    (hhead : ∀ i : Fin arcs.size, vdec ((arcs[i.val]'i.isLt).head)
      = winSuffix (arcs[i.val]'i.isLt).word)
    (hvdec : Function.Injective vdec)
    (hne : 0 < arcs.size) (hneE : E.Nonempty)
    (e : Arc L K) (he : e ∈ arcs.toList) :
    (prepChain arcs hne).isRep e = true
      ↔ e.word ∈ family L E := by
  simp only [prepChain, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hrw, hflag⟩
    have heq : wordAt arcs j = e.word := readWord_injective L hrw
    have hmem := (isRepArr_iff arcs E vdec hE hnodup htail hhead hvdec hne hneE j).mp hflag
    rw [heq] at hmem
    exact hmem
  · intro hmem
    obtain ⟨n, hn, hnth⟩ := List.mem_iff_getElem.mp he
    have hnN : n < arcs.size := by rwa [Array.length_toList] at hn
    have harr : arcs[n]'hnN = e := by
      have h2 := Array.getElem_toList (xs := arcs) (i := n) (by rwa [Array.length_toList])
      rw [hnth] at h2
      exact h2.symm
    have hw : wordAt arcs ⟨n, hnN⟩ = e.word := by
      show Arc.word (arcs[n]'hnN) = e.word
      rw [harr]
    refine ⟨⟨n, hnN⟩, by rw [hw], ?_⟩
    rw [isRepArr_iff arcs E vdec hE hnodup htail hhead hvdec hne hneE]
    rw [hw]
    exact hmem

/-! ## Actual linear assignment: one shared array, each arc written once -/

/-- Assigned-entry count of a representative array. -/
def cntSome (a : Array (Option (Fin arcs.size))) : Nat :=
  ((List.finRange a.size).filter (fun i => (a.getD i none).isSome)).length

/-- One chain walk from `x` labelled `s`, writing only unassigned arcs.
Returns the array and the number of fresh writes. -/
def markChain (succ : Array (Option (Fin arcs.size))) :
    Nat → Option (Fin arcs.size) → Fin arcs.size →
    Array (Option (Fin arcs.size)) → Array (Option (Fin arcs.size)) × Nat
  | 0, _, _, r => (r, 0)
  | _ + 1, none, _, r => (r, 0)
  | k + 1, some i, s, r =>
    match r.getD i.val none with
    | some _ => (r, 0)
    | none =>
      let rest := markChain succ k (succ.getD i.val none) s
        (r.setIfInBounds i.val (some s))
      ⟨rest.1, rest.2 + 1⟩

/-- Single pass over the arc array: every arc is written at most once.
The arrays are built once at the call site and passed in; the counter
records the total number of updates. -/
def assignReps (succ : Array (Option (Fin arcs.size))) (seed : Array Bool) :
    Array (Option (Fin arcs.size)) × Nat :=
  (List.finRange arcs.size).foldl
    (fun acc i =>
      if seed.getD i.val false then
        let w := markChain arcs succ arcs.size (some i) i acc.1
        ⟨w.1, acc.2 + w.2⟩
      else acc)
    (Array.replicate arcs.size none, 0)

theorem markChain_size (succ : Array (Option (Fin arcs.size))) :
    ∀ (fuel : Nat) (x : Option (Fin arcs.size)) (s : Fin arcs.size)
    (r : Array (Option (Fin arcs.size))),
    (markChain arcs succ fuel x s r).1.size = r.size := by
  intro fuel
  induction fuel with
  | zero => intro x s r; rfl
  | succ k ih =>
    intro x s r
    cases x with
    | none => rfl
    | some i =>
      unfold markChain
      split
      · rfl
      · show (markChain arcs succ k (succ.getD i.val none) s
          (r.setIfInBounds i.val (some s))).1.size = r.size
        rw [ih, Array.size_setIfInBounds]

theorem assignReps_size (succ : Array (Option (Fin arcs.size))) (seed : Array Bool) :
    (assignReps arcs succ seed).1.size = arcs.size := by
  have h : ∀ (l : List (Fin arcs.size)) (st : Array (Option (Fin arcs.size)) × Nat),
      st.1.size = arcs.size →
      ((l.foldl (fun acc i =>
        if seed.getD i.val false then
          let w := markChain arcs succ arcs.size (some i) i acc.1
          ⟨w.1, acc.2 + w.2⟩
        else acc) st).1.size) = arcs.size := by
    intro l
    induction l with
    | nil => intro st hst; exact hst
    | cons x xs ih =>
      intro st hst
      rw [List.foldl_cons]
      apply ih
      by_cases hx : seed.getD x.val false
      · rw [ite_eq_left hx]
        exact markChain_size arcs succ arcs.size (some x) x st.1 ▸ hst
      · rw [ite_eq_right hx]
        exact hst
  unfold assignReps
  exact h _ ⟨Array.replicate arcs.size none, 0⟩
    (Array.size_replicate (n := arcs.size) (v := none))


end AssemblyP1.CleanArrayPropagation
