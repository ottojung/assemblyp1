import AssemblyP1.CleanObservedGraph

/-!
# Fixed-degree-4 adjacency list specification over `arcArray` (Milestone 1, #506)

The observed graph of `CleanObservedGraph` stores its arcs in the genuine
array `arcArray es`.  This module builds a list-based adjacency specification over it:
one flat table of `vertexCount * 4` cells (a `List` of index lists),
built by a single fold over the arc indices and accessed by list
indexing (`adjCell v t = table.getD (v*4 + t) []`), never by a
per-vertex scan.

Because the DNA alphabet has exactly four symbols, the last symbol of an
arc word determines its outgoing slot at the tail: two arcs with the same
tail and the same last symbol have the same word.  Hence:

- `mem_adjCell`: index `i` sits in cell `(v, t)` iff arc `i` has tail `v`
  and last symbol `t` (per-cell membership);
- `adjCell_nodup`: cells are duplicate-free;
- `degree_eq_sum`: the exact out-degree of `v` equals the total number of
  stored entries in the four cells of `v` (`∑ t, (adjCell v t).length`);
- under distinct arc words, every cell has at most one entry
  (`adjCell_length_le_one`), so degree 4 is an exact cap.

The list-based table is a specification, not a linear-time implementation.
A separate array refinement is required for constant-time cell access.  Axiom prints show only
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace AssemblyP1.CleanArcAdjacency

open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood OrientedRigidity
open CleanFixedTrie CleanReadDictionary CleanCircularMatcher CleanTrieHistogram
open CleanObservedIndex CleanVertexIndex CleanIndexedEuler CleanObservedGraph
open scoped Classical BigOperators

variable {L : ℕ} (es : List (DNARead L × Entry))

/-- The arc at a dense edge index. -/
def arcAt (i : Fin (arcArray es).size) : Arc L (vertexDictionary es).next :=
  (arcArray es)[i]

/-- Last symbol of a length-`L` word. -/
def lastSym (hL : 0 < L) (w : DNARead L) : Fin 4 := w ⟨L - 1, by omega⟩

/-- Flat slot of an arc: `tail * 4 + last symbol`. -/
def slot (hL : 0 < L) (e : Arc L (vertexDictionary es).next) : ℕ :=
  e.tail.val * 4 + (lastSym hL e.word).val

/-- The empty table: four empty cells per dense vertex. -/
def adjInit : List (List (Fin (arcArray es).size)) :=
  List.replicate ((vertexDictionary es).next * 4) []

/-- Insert one arc index into its slot cell. -/
def adjStep (hL : 0 < L) (tbl : List (List (Fin (arcArray es).size)))
    (i : Fin (arcArray es).size) : List (List (Fin (arcArray es).size)) :=
  tbl.set (slot es hL (arcAt es i)) (i :: tbl.getD (slot es hL (arcAt es i)) [])

/-- The adjacency table, built in one pass over the arc indices. -/
def adjTable (hL : 0 < L) : List (List (Fin (arcArray es).size)) :=
  (List.finRange (arcArray es).size).foldl (adjStep es hL) (adjInit es)

/-- List-based specification of a cell; list indexing is not constant time. -/
def adjCell (hL : 0 < L) (v : Fin (vertexDictionary es).next) (t : Fin 4) :
    List (Fin (arcArray es).size) :=
  (adjTable es hL).getD (v.val * 4 + t.val) []

/-! ## Elementary lemmas -/

theorem slot_lt (hL : 0 < L) (i : Fin (arcArray es).size) :
    slot es hL (arcAt es i) < (vertexDictionary es).next * 4 := by
  have h := (arcAt es i).tail.isLt
  have ht := (lastSym hL (arcAt es i).word).isLt
  unfold slot
  omega

theorem getD_set {α : Type} (l : List α) (i : ℕ) (a d : α) (hlen : i < l.length)
    (j : ℕ) : (l.set i a).getD j d = if i = j then a else l.getD j d := by
  rw [List.getD, List.getD, List.getElem?_set]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left hlen]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

theorem getD_replicate_nil {α : Type} (n i : ℕ) :
    (List.replicate n ([] : List α)).getD i [] = [] := by
  by_cases h : i < n
  · rw [List.getD_replicate [] h]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt h)]

/-- The slot packs `(tail, last symbol)` exactly. -/
theorem slot_eq_iff {hL : 0 < L} {e : Arc L (vertexDictionary es).next}
    {v : Fin (vertexDictionary es).next} {t : Fin 4} :
    v.val * 4 + t.val = slot es hL e ↔ e.tail = v ∧ lastSym hL e.word = t := by
  constructor
  · intro h
    have h1 := e.tail.isLt
    have h2 := (lastSym hL e.word).isLt
    have h3 := v.isLt
    have h4 := t.isLt
    unfold slot at h
    constructor
    · apply Fin.ext; omega
    · apply Fin.ext; omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## The fold invariant -/

/-- Invariant of the table after processing the index set `P`: cell `c`
contains exactly the processed indices whose slot is `c`, and all cells
are duplicate-free. -/
def Inv (hL : 0 < L) (tbl : List (List (Fin (arcArray es).size)))
    (P : Finset (Fin (arcArray es).size)) : Prop :=
  tbl.length = (vertexDictionary es).next * 4 ∧
  (∀ c, (tbl.getD c []).Nodup) ∧
  ∀ i c, i ∈ tbl.getD c [] ↔ ∃ j ∈ P, j = i ∧ slot es hL (arcAt es j) = c

theorem inv_init (hL : 0 < L) : Inv es hL (adjInit es) ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold adjInit
    simp
  · intro c
    unfold adjInit
    rw [getD_replicate_nil]
    exact List.nodup_nil
  · intro i c
    constructor
    · intro h
      unfold adjInit at h
      rw [getD_replicate_nil] at h
      exact absurd h (by simp)
    · rintro ⟨j, hj, _⟩
      exact absurd hj (Finset.notMem_empty j)

theorem inv_step (hL : 0 < L) {tbl : List (List (Fin (arcArray es).size))}
    {P : Finset (Fin (arcArray es).size)} (h : Inv es hL tbl P)
    {j : Fin (arcArray es).size} (hj : j ∉ P) :
    Inv es hL (adjStep es hL tbl j) (insert j P) := by
  obtain ⟨hlen, hn, hm⟩ := h
  have hlt : slot es hL (arcAt es j) < tbl.length := by
    rw [hlen]
    exact slot_lt es hL j
  refine ⟨?_, ?_, ?_⟩
  · unfold adjStep
    rw [List.length_set]
    exact hlen
  · intro c
    unfold adjStep
    rw [getD_set _ _ _ _ hlt c]
    by_cases hc : slot es hL (arcAt es j) = c
    · rw [ite_eq_left hc, List.nodup_cons]
      refine ⟨?_, hn _⟩
      intro hmem
      obtain ⟨k, hkP, hke, _⟩ := (hm j _).mp hmem
      exact hj (hke ▸ hkP)
    · rw [ite_eq_right hc]
      exact hn c
  · intro i c
    unfold adjStep
    rw [getD_set _ _ _ _ hlt c]
    by_cases hc : slot es hL (arcAt es j) = c
    · rw [ite_eq_left hc, List.mem_cons]
      constructor
      · rintro (hij | hmem)
        · exact ⟨j, Finset.mem_insert_self _ _, hij.symm, hc⟩
        · obtain ⟨k, hkP, hke, hks⟩ := (hm i _).mp hmem
          exact ⟨k, Finset.mem_insert_of_mem hkP, hke, hc ▸ hks⟩
      · rintro ⟨k, hk, hke, hks⟩
        rw [Finset.mem_insert] at hk
        rcases hk with hk | hkP
        · left
          exact hke.symm.trans hk
        · right
          exact (hm i _).mpr ⟨k, hkP, hke, (hc.symm) ▸ hks⟩
    · rw [ite_eq_right hc]
      constructor
      · intro hmem
        obtain ⟨k, hkP, hke, hks⟩ := (hm i c).mp hmem
        exact ⟨k, Finset.mem_insert_of_mem hkP, hke, hks⟩
      · rintro ⟨k, hk, hke, hks⟩
        rw [Finset.mem_insert] at hk
        rcases hk with hk | hkP
        · exact absurd (hk ▸ hks) hc
        · exact (hm i c).mpr ⟨k, hkP, hke, hks⟩

theorem fold_inv (hL : 0 < L) :
    ∀ (l : List (Fin (arcArray es).size))
      (tbl : List (List (Fin (arcArray es).size)))
      (P : Finset (Fin (arcArray es).size)),
      Inv es hL tbl P → l.Nodup → (∀ j ∈ l, j ∉ P) →
      Inv es hL (l.foldl (adjStep es hL) tbl) (P ∪ l.toFinset) := by
  intro l
  induction l with
  | nil =>
    intro tbl P h _ _
    simpa using h
  | cons x xs ih =>
    intro tbl P h hnd hfresh
    rw [List.foldl_cons, List.toFinset_cons]
    rw [show P ∪ insert x xs.toFinset = insert x P ∪ xs.toFinset from by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto]
    apply ih
    · exact inv_step es hL h (hfresh x (List.mem_cons_self ..))
    · exact (List.nodup_cons.mp hnd).2
    · intro j hj hj'
      rw [Finset.mem_insert] at hj'
      rcases hj' with h | h
      · subst h
        exact (List.nodup_cons.mp hnd).1 hj
      · exact hfresh j (List.mem_cons_of_mem _ hj) h

theorem inv_final (hL : 0 < L) :
    Inv es hL (adjTable es hL) Finset.univ := by
  have h := fold_inv es hL (List.finRange (arcArray es).size) (adjInit es) ∅
    (inv_init es hL) (List.nodup_finRange _) (by simp)
  rw [List.toFinset_finRange, Finset.empty_union] at h
  exact h

/-! ## Per-cell membership and duplicate freedom -/

theorem mem_adjCell (hL : 0 < L) (i : Fin (arcArray es).size)
    (v : Fin (vertexDictionary es).next) (t : Fin 4) :
    i ∈ adjCell es hL v t ↔
      (arcAt es i).tail = v ∧ lastSym hL (arcAt es i).word = t := by
  have h := (inv_final es hL).2.2 i (v.val * 4 + t.val)
  unfold adjCell
  rw [h]
  constructor
  · rintro ⟨j, _, rfl, h1⟩
    exact (slot_eq_iff es).mp h1.symm
  · rintro ⟨h1, h2⟩
    exact ⟨i, Finset.mem_univ _, rfl, ((slot_eq_iff es).mpr ⟨h1, h2⟩).symm⟩

theorem adjCell_nodup (hL : 0 < L) (v : Fin (vertexDictionary es).next) (t : Fin 4) :
    (adjCell es hL v t).Nodup :=
  (inv_final es hL).2.1 _

/-- Out-degree of a dense vertex: the number of arc indices with that tail. -/
noncomputable def outDeg (v : Fin (vertexDictionary es).next) : ℕ :=
  (Finset.univ.filter (fun i : Fin (arcArray es).size => (arcAt es i).tail = v)).card

/-- The four cells of a vertex, read as one row. -/
def rowOf (hL : 0 < L) (v : Fin (vertexDictionary es).next) :
    List (Fin (arcArray es).size) :=
  adjCell es hL v 0 ++ adjCell es hL v 1 ++ adjCell es hL v 2 ++ adjCell es hL v 3

theorem degree_eq_sum (hL : 0 < L) (v : Fin (vertexDictionary es).next) :
    outDeg es v = ∑ t : Fin 4, (adjCell es hL v t).length := by
  unfold outDeg
  have hcell : ∀ t : Fin 4, (adjCell es hL v t).length
      = ((adjCell es hL v t).toFinset).card := by
    intro t
    rw [List.toFinset_card_of_nodup (adjCell_nodup es hL v t)]
  rw [Finset.sum_congr rfl (fun t _ => hcell t)]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun t => (adjCell es hL v t).toFinset) := by
    intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    rw [List.mem_toFinset] at hi1 hi2
    have h1 := (mem_adjCell es hL i v s).mp hi1
    have h2 := (mem_adjCell es hL i v t).mp hi2
    exact hst (h1.2.symm.trans h2.2)
  have hunion : (Finset.univ.biUnion (fun t => (adjCell es hL v t).toFinset))
      = Finset.univ.filter (fun i : Fin (arcArray es).size => (arcAt es i).tail = v) := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, _, hi⟩
      rw [List.mem_toFinset] at hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((mem_adjCell es hL i v t).mp hi).1⟩
    · intro hi
      rw [Finset.mem_filter] at hi
      exact ⟨lastSym hL (arcAt es i).word, Finset.mem_univ _, by
        rw [List.mem_toFinset]
        exact (mem_adjCell es hL i v _).mpr ⟨hi.2, rfl⟩⟩
  rw [← hunion, Finset.card_biUnion hdisj]

theorem rowOf_length (hL : 0 < L) (v : Fin (vertexDictionary es).next) :
    (rowOf es hL v).length = outDeg es v := by
  rw [degree_eq_sum]
  unfold rowOf
  rw [List.length_append, List.length_append, List.length_append]
  rw [Fin.sum_univ_four]

theorem cell_disjoint (hL : 0 < L) (v : Fin (vertexDictionary es).next)
    {t₁ t₂ : Fin 4} (h : t₁ ≠ t₂) :
    ∀ a ∈ adjCell es hL v t₁, ∀ b ∈ adjCell es hL v t₂, a ≠ b := by
  intro a ha b hb heq
  have h1 := ((mem_adjCell es hL a v t₁).mp ha).2
  have h2 := ((mem_adjCell es hL b v t₂).mp hb).2
  rw [heq] at h1
  exact h (h1.symm.trans h2)

theorem rowOf_nodup (hL : 0 < L) (v : Fin (vertexDictionary es).next) :
    (rowOf es hL v).Nodup := by
  unfold rowOf
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨adjCell_nodup es hL v 0, adjCell_nodup es hL v 1,
    cell_disjoint es hL v (by decide)⟩, adjCell_nodup es hL v 2, ?_⟩,
    adjCell_nodup es hL v 3, ?_⟩
  · intro a ha b hb
    rw [List.mem_append] at ha
    rcases ha with h | h
    · exact cell_disjoint es hL v (by decide) a h b hb
    · exact cell_disjoint es hL v (by decide) a h b hb
  · intro a ha b hb
    rw [List.mem_append, List.mem_append] at ha
    rcases ha with (h | h) | h
    · exact cell_disjoint es hL v (by decide) a h b hb
    · exact cell_disjoint es hL v (by decide) a h b hb
    · exact cell_disjoint es hL v (by decide) a h b hb

theorem mem_rowOf (hL : 0 < L) (i : Fin (arcArray es).size)
    (v : Fin (vertexDictionary es).next) :
    i ∈ rowOf es hL v ↔ (arcAt es i).tail = v := by
  unfold rowOf
  rw [List.mem_append, List.mem_append, List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ((mem_adjCell es hL i v 0).mp h).1
    · exact ((mem_adjCell es hL i v 1).mp h).1
    · exact ((mem_adjCell es hL i v 2).mp h).1
    · exact ((mem_adjCell es hL i v 3).mp h).1
  · intro h
    rcases t : lastSym hL (arcAt es i).word with ⟨n, hn⟩
    have hmem : i ∈ adjCell es hL v ⟨n, hn⟩ :=
      (mem_adjCell es hL i v _).mpr ⟨h, t⟩
    interval_cases n
    · have h0 : (⟨0, hn⟩ : Fin 4) = 0 := Fin.ext rfl
      rw [h0] at hmem
      exact Or.inl (Or.inl (Or.inl hmem))
    · have h1 : (⟨1, hn⟩ : Fin 4) = 1 := Fin.ext rfl
      rw [h1] at hmem
      exact Or.inl (Or.inl (Or.inr hmem))
    · have h2 : (⟨2, hn⟩ : Fin 4) = 2 := Fin.ext rfl
      rw [h2] at hmem
      exact Or.inl (Or.inr hmem)
    · have h3 : (⟨3, hn⟩ : Fin 4) = 3 := Fin.ext rfl
      rw [h3] at hmem
      exact Or.inr hmem

/-! ## Successor by row lookup -/

/-- Successor: the head row when it has exactly one element. -/
def succArc (hL : 0 < L) (i : Fin (arcArray es).size) :
    Option (Fin (arcArray es).size) :=
  if (rowOf es hL (arcAt es i).head).length = 1 then
    (rowOf es hL (arcAt es i).head).head?
  else none

theorem succArc_spec (hL : 0 < L) (i j : Fin (arcArray es).size) :
    succArc es hL i = some j ↔ rowOf es hL (arcAt es i).head = [j] := by
  unfold succArc
  by_cases h1 : (rowOf es hL (arcAt es i).head).length = 1
  · rw [ite_eq_left h1]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx] at ⊢
    rw [List.head?_cons, Option.some.injEq]
    constructor
    · intro h
      rw [h]
    · intro h
      simpa using h
  · rw [ite_eq_right h1]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply h1
      rw [h]
      rfl

theorem succArc_none_iff (hL : 0 < L) (i : Fin (arcArray es).size) :
    succArc es hL i = none ↔ (rowOf es hL (arcAt es i).head).length ≠ 1 := by
  unfold succArc
  by_cases h1 : (rowOf es hL (arcAt es i).head).length = 1
  · rw [ite_eq_left h1]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
    rw [hx] at ⊢
    constructor
    · intro h
      simp at h
    · intro h
      exact absurd rfl h
  · rw [ite_eq_right h1]
    exact ⟨fun _ => h1, fun _ => rfl⟩

/-! ## Propagation and connectivity -/

/-- `n` successor steps. -/
def succIter (hL : 0 < L) : ℕ → Fin (arcArray es).size → Option (Fin (arcArray es).size)
  | 0, i => some i
  | n + 1, i => (succArc es hL i).bind (fun j => succIter hL n j)

theorem succIter_add (hL : 0 < L) : ∀ (n m : ℕ) (i : Fin (arcArray es).size),
    succIter es hL (n + m) i = (succIter es hL n i).bind (fun j => succIter es hL m j) := by
  intro n
  induction n with
  | zero =>
    intro m i
    simp [succIter]
  | succ k ih =>
    intro m i
    have h1 : (k + 1) + m = (k + m) + 1 := by omega
    rw [h1]
    cases h : succArc es hL i with
    | none =>
      simp [succIter, h]
    | some j =>
      have e1 : succIter es hL ((k + m) + 1) i = succIter es hL (k + m) j := by
        simp [succIter, h]
      have e2 : succIter es hL (k + 1) i = succIter es hL k j := by
        simp [succIter, h]
      rw [e1, e2]
      exact ih m j

/-- Connectivity: from any arc, iteration either stops or repeats within
`|arcs| + 1` steps. -/
theorem succIter_connect (hL : 0 < L) (i : Fin (arcArray es).size) :
    ∃ n ≤ (arcArray es).size,
      succIter es hL n i = none
        ∨ ∃ m < n, succIter es hL m i = succIter es hL n i := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n ≤ (arcArray es).size, succIter es hL n i ≠ none :=
    fun n hn => (hcon n hn).1
  have h2 : ∀ n ≤ (arcArray es).size, ∀ m < n,
      succIter es hL m i ≠ succIter es hL n i :=
    fun n hn => (hcon n hn).2
  -- all iterates below N+1 are distinct `some` values
  have hsome : ∀ n ≤ (arcArray es).size, ∃ j, succIter es hL n i = some j := by
    intro n hn
    cases h : succIter es hL n i with
    | none => exact absurd h (h1 n hn)
    | some j => exact ⟨j, rfl⟩
  set f : Fin ((arcArray es).size + 1) → Fin (arcArray es).size :=
    fun n => Classical.choose (hsome n (by omega)) with hf
  have hfs : ∀ n : Fin ((arcArray es).size + 1), succIter es hL n (i) = some (f n) := by
    intro n
    exact Classical.choose_spec (hsome n (by omega))
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h := h2 b (by omega) a hlt
      rw [hfs a, hfs b, hab] at h
      exact absurd rfl h
    · have h := h2 a (by omega) b hlt
      rw [hfs a, hfs b, hab] at h
      exact absurd rfl h
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

#print axioms mem_adjCell
#print axioms adjCell_nodup
#print axioms degree_eq_sum
#print axioms rowOf_length
#print axioms mem_rowOf
#print axioms succArc_spec
#print axioms succArc_none_iff
#print axioms succIter_add
#print axioms succIter_connect

end AssemblyP1.CleanArcAdjacency
