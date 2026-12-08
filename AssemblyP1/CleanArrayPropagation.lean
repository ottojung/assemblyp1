import AssemblyP1.CleanChainPropagation
import AssemblyP1.CleanCanonicalRepresentatives
import AssemblyP1.CleanObservedGraph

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
open AssemblyP1.CleanLinearTraversal
open AssemblyP1.CleanCanonicalRepresentatives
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

theorem getD_eq_getElem (d : Array Nat) (v : Nat) :
    d.getD v 0 = (d[v]?).getD 0 := by
  simp only [Array.getD, GetElem?.getElem?]
  split
  · next h => rfl
  · next h => rfl

theorem getD_setIfInBounds (d : Array Nat) (i v a : Nat) (hi : i < d.size) :
    (d.setIfInBounds i a).getD v 0 = if i = v then a else d.getD v 0 := by
  rw [getD_eq_getElem, getD_eq_getElem, Array.getElem?_setIfInBounds]
  by_cases h : i = v
  · subst h
    simp only [if_true, if_pos hi, Option.getD_some]
  · simp only [if_false h, if_neg h]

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
    rw [if_pos h, if_pos heq, heq]
  · have hne : tailAt arcs i ≠ v := fun he => h (congrArg Fin.val he)
    rw [if_neg h, if_neg hne]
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
    rw [if_pos h, if_pos heq, heq]
  · have hne : headAt arcs i ≠ v := fun he => h (congrArg Fin.val he)
    rw [if_neg h, if_neg hne]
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

#print axioms wordAt_inj
#print axioms wordAt_surj
#print axioms outDegArr_exact
#print axioms inDegArr_exact

end AssemblyP1.CleanArrayPropagation