import AssemblyP1.CleanAllLengthsStructure
import AssemblyP1.PrimitiveWindowGrowth
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.PopulationReduction

/-!
# Junction-tail representatives with a 4r bound (Milestone 1, #506)

Simplified representative scheme replacing chain enumeration: take every
edge whose tail is a junction (a vertex whose in- or out-degree in edge
*types* is not one); if there is no junction, take one arbitrary edge.
From any actual circular start, walking backward to the first junction
preserves counts (balance forces equality across unique in/out vertices),
so every edge shares its count with a representative.  Junctions are at
most `2(E-V)` from the degree sums, outgoing edges from junctions at most
`3(E-V)`; no degree-`≤2` or in-degree mirror input is needed.  The total
representative count is at most `#reps + excess ≤ 4r` (hence `≤ 9r`).

Also formalized: the unchanged-mass lower bound `M ≥ L+1-Δ` from support
size and the bound on changed types (no periodicity input needed), with
monotonicity coming from the statistical good event recorded as an
explicit hypothesis.

Uses actual `DNAGenome`s and the existing balance machinery; no new axioms.
-/

namespace AssemblyP1.CleanJunctionRepresentatives

open Finset OrientedRigidity PopulationReduction
open GenomeSpectrumFibre
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.CleanAllLengthsStructure
open AssemblyP1.PrimitiveWindowGrowth
open scoped Classical BigOperators

variable (S : DNAGenome) (L : ℕ)

/-! ## Vertex and edge sets -/

/-- True vertex set: distinct `(L-1)`-windows. -/
abbrev jVerts : Finset (Fin (L - 1) → DNA) :=
  genomeNodes S.len_pos S.sym (L := L)

/-- Edge spelled at a circular start. -/
def eAt (t : Fin S.len) : DNARead L := Genome.window S L t

theorem eAt_mem (t : Fin S.len) : eAt S L t ∈ supportEdges S L := by
  rw [CleanAllLengthsStructure.mem_supportEdges]
  have hmem : t ∈ Finset.univ.filter
      (fun u : Fin S.len => Genome.window S L u = eAt S L t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  exact Finset.card_pos.mpr ⟨t, hmem⟩

/-- The tail of a spelled edge is its node window. -/
theorem tail_eq_node (t : Fin S.len) :
    winPrefix (eAt S L t) = nodeWindow S.len_pos S.sym (L := L) t := rfl

/-- Every edge tail lies in the vertex set. -/
theorem tail_mem_verts {w : DNARead L} (hw : w ∈ supportEdges S L) :
    winPrefix w ∈ jVerts S L := by
  unfold jVerts
  have hmem : w ∈ support S.len_pos S.sym (L := L) := by
    rw [PopulationReduction.mem_support_iff]
    have hpos : 0 < readCount S L w := (mem_supportEdges S L w).mp hw
    rwa [readCount_eq_spec] at hpos
  exact (mem_nodes_of_mem_support S.len_pos S.sym w hmem).1

/-- Every edge head lies in the vertex set. -/
theorem head_mem_verts {w : DNARead L} (hw : w ∈ supportEdges S L) :
    winSuffix w ∈ jVerts S L := by
  unfold jVerts
  have hmem : w ∈ support S.len_pos S.sym (L := L) := by
    rw [PopulationReduction.mem_support_iff]
    have hpos : 0 < readCount S L w := (mem_supportEdges S L w).mp hw
    rwa [readCount_eq_spec] at hpos
  exact (mem_nodes_of_mem_support S.len_pos S.sym w hmem).2

/-- Vertex count equals the `(L-1)`-window count. -/
theorem card_verts_eq : (jVerts S L).card
    = (support S.len_pos S.sym (L := L - 1)).card := by
  have himg : genomeNodes S.len_pos S.sym (L := L)
      = support S.len_pos S.sym (L := L - 1) := rfl
  unfold jVerts
  rw [himg]

/-- Edge count equals the `L`-window count. -/
theorem card_edges_eq : (supportEdges S L).card
    = (support S.len_pos S.sym (L := L)).card := by
  have hsub : supportEdges S L = support S.len_pos S.sym (L := L) := by
    ext w
    simp only [CleanAllLengthsStructure.mem_supportEdges, readCount_eq_spec,
      PopulationReduction.mem_support_iff]
  rw [hsub]

/-- Support lower bounds from primitive window growth. -/
theorem card_edges_ge (hprim : PopulationReduction.IsPrimitive S.sym)
    (hLG : L < S.len) : L + 1 ≤ (supportEdges S L).card := by
  rw [card_edges_eq]
  have h := primitive_card_support_ge S.len_pos S.sym hprim L hLG
  simpa using h

theorem card_verts_ge (hprim : PopulationReduction.IsPrimitive S.sym)
    (hL : 1 ≤ L) (hLG : L ≤ S.len) : L ≤ (jVerts S L).card := by
  rw [card_verts_eq]
  have h1 : L - 1 < S.len := by omega
  have h := primitive_card_support_ge S.len_pos S.sym hprim (L - 1) h1
  have h2 : L - 1 + 1 = L := Nat.sub_add_cancel hL
  omega

theorem card_edges_le : (supportEdges S L).card ≤ S.len := by
  rw [card_edges_eq]
  exact card_support_le _ _ _

theorem card_verts_le : (jVerts S L).card ≤ S.len := by
  rw [card_verts_eq]
  exact card_support_le _ _ _

/-! ## In/out degrees -/

/-- Number of distinct positive outgoing edge types at a vertex. -/
noncomputable def jOutDeg (v : Fin (L - 1) → DNA) : ℕ :=
  ((supportEdges S L).filter (fun w => winPrefix w = v)).card

/-- Number of distinct positive incoming edge types at a vertex. -/
noncomputable def jInDeg (v : Fin (L - 1) → DNA) : ℕ :=
  ((supportEdges S L).filter (fun w => winSuffix w = v)).card

theorem sum_outDeg_eq :
    ∑ v ∈ jVerts S L, jOutDeg S L v = (supportEdges S L).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := supportEdges S L)
    (t := jVerts S L) (f := winPrefix) (fun w hw => tail_mem_verts S L hw)
  unfold jOutDeg
  exact hfib.symm

theorem sum_inDeg_eq :
    ∑ v ∈ jVerts S L, jInDeg S L v = (supportEdges S L).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := supportEdges S L)
    (t := jVerts S L) (f := winSuffix) (fun w hw => head_mem_verts S L hw)
  unfold jInDeg
  exact hfib.symm

/-- Every vertex has an outgoing edge: its own node window spells one. -/
theorem outDeg_pos (v : Fin (L - 1) → DNA) (hv : v ∈ jVerts S L) :
    1 ≤ jOutDeg S L v := by
  unfold jVerts genomeNodes at hv
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨r, rfl⟩ := hv
  unfold jOutDeg
  apply Finset.card_pos.mpr
  refine ⟨eAt S L r, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact eAt_mem S L r
  · show winPrefix (Genome.window S L r) = nodeWindow S.len_pos S.sym r
    rfl

/-- Stepping back one start. -/
def predStart (t : Fin S.len) : Fin S.len :=
  ⟨(t.val + S.len - 1) % S.len, Nat.mod_lt _ S.len_pos⟩

theorem pred_cast (t : Fin S.len) :
    (((predStart S t).val : ℕ) : ZMod S.len) = (t.val : ZMod S.len) - 1 := by
  have hGne : NeZero S.len := ⟨S.len_pos.ne'⟩
  have hval : (predStart S t).val = (t.val + S.len - 1) % S.len := rfl
  rw [hval]
  by_cases ht : t.val = 0
  · have hpos := S.len_pos
    have h1 : (t.val + S.len - 1) % S.len = S.len - 1 := by
      rw [ht, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : ((S.len - 1 : ℕ) : ZMod S.len) = -1 := by
      have h3 : ((S.len - 1 : ℕ) : ZMod S.len) + 1 = 0 := by
        have e : ((S.len - 1 : ℕ) : ZMod S.len) + (1 : ZMod S.len)
            = (((S.len - 1) + 1 : ℕ) : ZMod S.len) := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [e]
        have e2 : S.len - 1 + 1 = S.len := by omega
        rw [e2, ZMod.natCast_self]
      have h4 := eq_neg_of_add_eq_zero_left h3
      simpa using h4
    have h3 : (((0 : ℕ)) : ZMod S.len) = 0 := Nat.cast_zero
    calc (((S.len - 1 : ℕ)) : ZMod S.len) = -1 := h2
      _ = ((0 : ℕ) : ZMod S.len) - 1 := by rw [h3, zero_sub]
      _ = (t.val : ZMod S.len) - 1 := by rw [ht]
  · have h1 : (t.val + S.len - 1) % S.len = t.val - 1 := by
      have hlt := t.isLt
      have hpos := S.len_pos
      have e : t.val + S.len - 1 = (t.val - 1) + S.len := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : ((t.val - 1 : ℕ) : ZMod S.len)
        = (t.val : ZMod S.len) - 1 := by
      have hcast : ((t.val - 1 : ℕ) : ZMod S.len)
          = (t.val : ZMod S.len) - ((1 : ℕ) : ZMod S.len) :=
        Nat.cast_sub (by omega : 1 ≤ t.val)
      rwa [Nat.cast_one] at hcast
    exact h2

/-- The suffix of the edge one step back is the node window. -/
theorem suf_pred_node (t : Fin S.len) :
    winSuffix (eAt S L (predStart S t)) = nodeWindow S.len_pos S.sym t := by
  funext d
  have e1 : winSuffix (eAt S L (predStart S t)) d
      = S.sym ⟨((predStart S t).val + (d.val + 1)) % S.len, Nat.mod_lt _ S.len_pos⟩ := rfl
  have e2 : nodeWindow S.len_pos S.sym t d
      = S.sym ⟨(t.val + d.val) % S.len, Nat.mod_lt _ S.len_pos⟩ := rfl
  rw [e1, e2]
  congr 1
  apply Fin.ext
  show (((predStart S t).val + (d.val + 1)) % S.len) = ((t.val + d.val) % S.len)
  unfold predStart
  have ht := t.isLt
  have hd := d.isLt
  have hpos := S.len_pos
  have h1 : ((((t.val + S.len - 1) % S.len) + (d.val + 1)) % S.len)
      = ((t.val + S.len - 1 + (d.val + 1)) % S.len) := Nat.mod_add_mod _ _ _
  rw [h1]
  have h2 : t.val + S.len - 1 + (d.val + 1) = (t.val + d.val) + S.len := by omega
  rw [h2, Nat.add_mod_right]

/-- Every vertex has an incoming edge: step back from its node start. -/
theorem inDeg_pos (v : Fin (L - 1) → DNA) (hv : v ∈ jVerts S L) :
    1 ≤ jInDeg S L v := by
  unfold jVerts genomeNodes at hv
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
  obtain ⟨r, rfl⟩ := hv
  unfold jInDeg
  apply Finset.card_pos.mpr
  refine ⟨eAt S L (predStart S r), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact eAt_mem S L (predStart S r)
  · exact suf_pred_node S L r

/-! ## Junctions -/

/-- Out-junctions: vertices with more than one outgoing edge type. -/
noncomputable def jOutJ : Finset (Fin (L - 1) → DNA) :=
  (jVerts S L).filter (fun v => 1 < jOutDeg S L v)

/-- In-junctions: vertices with more than one incoming edge type. -/
noncomputable def jInJ : Finset (Fin (L - 1) → DNA) :=
  (jVerts S L).filter (fun v => 1 < jInDeg S L v)

/-- Junctions. -/
noncomputable def jJunctions : Finset (Fin (L - 1) → DNA) := jOutJ S L ∪ jInJ S L

theorem card_outJ_le :
    (jOutJ S L).card ≤ (supportEdges S L).card - (jVerts S L).card :=
  abstract_out_junction_bound (jOutDeg S L) (sum_outDeg_eq S L)
    (fun v hv => outDeg_pos S L v hv)

theorem card_inJ_le :
    (jInJ S L).card ≤ (supportEdges S L).card - (jVerts S L).card :=
  abstract_out_junction_bound (jInDeg S L) (sum_inDeg_eq S L)
    (fun v hv => inDeg_pos S L v hv)

theorem card_junctions_le :
    (jJunctions S L).card ≤ 2 * ((supportEdges S L).card - (jVerts S L).card) := by
  unfold jJunctions
  calc (jOutJ S L ∪ jInJ S L).card
      ≤ (jOutJ S L).card + (jInJ S L).card := Finset.card_union_le _ _
    _ ≤ 2 * ((supportEdges S L).card - (jVerts S L).card) := by
        have h1 := card_outJ_le S L
        have h2 := card_inJ_le S L
        omega


/-! ## Junction-tail representatives -/

/-- A fallback edge, used only when there are no junctions. -/
noncomputable def jRepFallback : DNARead L :=
  Classical.choose ⟨eAt S L ⟨0, S.len_pos⟩, eAt_mem S L _⟩

theorem jRepFallback_mem : jRepFallback S L ∈ supportEdges S L :=
  Classical.choose_spec _

/-- Junction-tail representatives: all edges whose tail is a junction;
if there is no junction, a single arbitrary edge.  The choice depends
only on the support, not on the counts. -/
noncomputable def jReps : Finset (DNARead L) :=
  (supportEdges S L).filter (fun w =>
    winPrefix w ∈ jJunctions S L ∨ (jJunctions S L = ∅ ∧ w = jRepFallback S L))

theorem jReps_sub : jReps S L ⊆ supportEdges S L := Finset.filter_subset _ _

theorem jReps_eq_filter (hJ : jJunctions S L ≠ ∅) :
    jReps S L = (supportEdges S L).filter (fun w => winPrefix w ∈ jJunctions S L) := by
  unfold jReps
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hwE, hJw | ⟨h0, _⟩⟩
    · exact ⟨hwE, hJw⟩
    · exact absurd h0 hJ
  · rintro ⟨hwE, hJw⟩
    exact ⟨hwE, Or.inl hJw⟩

theorem jReps_singleton (hJ : jJunctions S L = ∅) :
    jReps S L = {jRepFallback S L} := by
  unfold jReps
  ext w
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hwE, hJw | ⟨h0, heq⟩⟩
    · rw [hJ] at hJw
      exact absurd hJw (Finset.notMem_empty _)
    · exact heq
  · intro hw
    subst hw
    exact ⟨jRepFallback_mem S L, Or.inr ⟨hJ, rfl⟩⟩

/-- Outgoing edges from junctions are at most three times the excess. -/
theorem card_jReps_le (hJ : jJunctions S L ≠ ∅) :
    (jReps S L).card ≤ 3 * ((supportEdges S L).card - (jVerts S L).card) := by
  rw [jReps_eq_filter S L hJ]
  have hpart : (supportEdges S L).filter (fun w => winPrefix w ∈ jJunctions S L)
      = (jJunctions S L).biUnion
        (fun v => (supportEdges S L).filter (fun w => winPrefix w = v)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hwE, hJw⟩
      exact ⟨_, hJw, hwE, rfl⟩
    · rintro ⟨v, _, hwE, rfl⟩
      exact ⟨hwE, ‹_›⟩
  have hdisj : Set.PairwiseDisjoint (↑(jJunctions S L) : Set (Fin (L - 1) → DNA))
      (fun v => (supportEdges S L).filter (fun w => winPrefix w = v)) := by
    intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter] at hw1 hw2
    exact huv (hw1.2.symm.trans hw2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfib_eq : (∑ u ∈ jJunctions S L, ((supportEdges S L).filter (fun w => winPrefix w = u)).card)
      = ∑ v ∈ jJunctions S L, jOutDeg S L v :=
    Finset.sum_congr rfl (fun v _ => rfl)
  rw [hfib_eq]
  have hsub : jJunctions S L ⊆ jVerts S L :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum : ∑ v ∈ jJunctions S L, jOutDeg S L v
      = (jJunctions S L).card
        + ∑ v ∈ jJunctions S L, (jOutDeg S L v - 1) := by
    have h1 : ∀ v ∈ jJunctions S L, jOutDeg S L v = (jOutDeg S L v - 1) + 1 := by
      intro v hv
      have hvV : v ∈ jVerts S L := hsub hv
      have := outDeg_pos S L v hvV
      omega
    have hcongr : (∑ v ∈ jJunctions S L, jOutDeg S L v)
        = ∑ v ∈ jJunctions S L, ((jOutDeg S L v - 1) + 1) :=
      Finset.sum_congr rfl (fun v hv => h1 v hv)
    have hsplit := Finset.sum_add_distrib (s := jJunctions S L)
      (f := fun v => jOutDeg S L v - 1) (g := fun _ => (1 : ℕ))
    have hone : (∑ _v ∈ jJunctions S L, (1 : ℕ)) = (jJunctions S L).card := by
      simp
    calc ∑ v ∈ jJunctions S L, jOutDeg S L v
        = ∑ v ∈ jJunctions S L, ((jOutDeg S L v - 1) + 1) := hcongr
      _ = (∑ v ∈ jJunctions S L, (jOutDeg S L v - 1))
          + (∑ _v ∈ jJunctions S L, (1 : ℕ)) := hsplit
      _ = (∑ v ∈ jJunctions S L, (jOutDeg S L v - 1)) + (jJunctions S L).card := by
          rw [hone]
      _ = (jJunctions S L).card + ∑ v ∈ jJunctions S L, (jOutDeg S L v - 1) :=
          Nat.add_comm _ _
  have hle : ∑ v ∈ jJunctions S L, (jOutDeg S L v - 1)
      ≤ (supportEdges S L).card - (jVerts S L).card := by
    have h1 := sum_outDeg_eq S L
    have h2 : ∀ v ∈ jVerts S L, 1 ≤ jOutDeg S L v := fun v hv => outDeg_pos S L v hv
    have htot : ∑ v ∈ jVerts S L, (jOutDeg S L v - 1)
        = (supportEdges S L).card - (jVerts S L).card := by
      have hd := Finset.sum_tsub_distrib (jVerts S L) h2
      have hconst : (∑ _v ∈ jVerts S L, (1 : ℕ)) = (jVerts S L).card := by simp
      have hsum1 : ∑ v ∈ jVerts S L, (jOutDeg S L v - 1)
          = (∑ v ∈ jVerts S L, jOutDeg S L v) - (∑ _v ∈ jVerts S L, (1 : ℕ)) := hd
      rw [hsum1, h1, hconst]
    calc ∑ v ∈ jJunctions S L, (jOutDeg S L v - 1)
        ≤ ∑ v ∈ jVerts S L, (jOutDeg S L v - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := htot
  have hJ := card_junctions_le S L
  omega

/-! ## Backward walk to a representative -/

/-- Backward walk from a start. -/
def walkBack (t₀ : Fin S.len) : ℕ → Fin S.len
  | 0 => t₀
  | n + 1 => predStart S (walkBack t₀ n)

theorem walkBack_cast (t₀ : Fin S.len) (i : ℕ) :
    (((walkBack S t₀ i).val : ℕ) : ZMod S.len)
      = (t₀.val : ZMod S.len) - (i : ZMod S.len) := by
  have hGne : NeZero S.len := ⟨S.len_pos.ne'⟩
  induction i with
  | zero => simp [walkBack]
  | succ i ih =>
    have h1 : walkBack S t₀ (i + 1) = predStart S (walkBack S t₀ i) := rfl
    rw [h1, pred_cast S (walkBack S t₀ i), ih]
    push_cast
    abel

theorem walkBack_injOn (t₀ : Fin S.len) :
    Set.InjOn (walkBack S t₀) ↑(Finset.range S.len) := by
  have hGne : NeZero S.len := ⟨S.len_pos.ne'⟩
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hcast := congrArg (fun t : Fin S.len => ((t.val : ℕ) : ZMod S.len)) hab
  simp only [walkBack_cast] at hcast
  have heq : (a : ZMod S.len) = (b : ZMod S.len) := by linear_combination -hcast
  have h1 := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

theorem walkBack_image_univ (t₀ : Fin S.len) :
    (Finset.range S.len).image (walkBack S t₀) = Finset.univ := by
  have hcard : ((Finset.range S.len).image (walkBack S t₀)).card = S.len := by
    rw [Finset.card_image_iff.mpr (walkBack_injOn S t₀), Finset.card_range]
  have hle : (Finset.univ : Finset (Fin S.len)).card ≤ ((Finset.range S.len).image (walkBack S t₀)).card := by
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle

theorem walkBack_cover (t₀ s : Fin S.len) :
    ∃ i, i < S.len ∧ walkBack S t₀ i = s := by
  have hmem : s ∈ (Finset.range S.len).image (walkBack S t₀) := by
    rw [walkBack_image_univ S t₀]
    exact Finset.mem_univ s
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨i, Finset.mem_range.mp hi, rfl⟩

/-- A fiber singleton gives uniqueness. -/
theorem fiber_unique {F : Finset (DNARead L)} (h1 : F.card = 1) {a b : DNARead L}
    (ha : a ∈ F) (hb : b ∈ F) : a = b := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  rw [hx] at ha hb
  exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm

/-- Stepping back across a non-junction tail preserves the count. -/
theorem walk_step_count (t : Fin S.len)
    (hnt : winPrefix (eAt S L t) ∉ jJunctions S L) :
    readCount S L (eAt S L (predStart S t)) = readCount S L (eAt S L t) := by
  have hmem : eAt S L t ∈ supportEdges S L := eAt_mem S L t
  have hvV : winPrefix (eAt S L t) ∈ jVerts S L := tail_mem_verts S L hmem
  have ho1 : jOutDeg S L (winPrefix (eAt S L t)) = 1 := by
    have hge := outDeg_pos S L _ hvV
    have hne : ¬ 1 < jOutDeg S L (winPrefix (eAt S L t)) := by
      intro hlt
      apply hnt
      exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hvV, hlt⟩))
    omega
  have hi1 : jInDeg S L (winPrefix (eAt S L t)) = 1 := by
    have hge := inDeg_pos S L _ hvV
    have hne : ¬ 1 < jInDeg S L (winPrefix (eAt S L t)) := by
      intro hlt
      apply hnt
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hvV, hlt⟩))
    omega
  have hU := unique_inout_counts_eq S L (winPrefix (eAt S L t))
    (eAt S L t) (eAt S L (predStart S t)) rfl
    ((mem_supportEdges S L _).mp (eAt_mem S L t))
    (by rw [suf_pred_node S L t, tail_eq_node S L t])
    ((mem_supportEdges S L _).mp (eAt_mem S L (predStart S t)))
    (fun w hw hpos => by
      have hwE : w ∈ supportEdges S L := (mem_supportEdges S L w).mpr hpos
      have hfib : w ∈ (supportEdges S L).filter (fun x => winPrefix x = winPrefix (eAt S L t)) :=
        Finset.mem_filter.mpr ⟨hwE, hw⟩
      have hfib2 : eAt S L t ∈ (supportEdges S L).filter (fun x => winPrefix x = winPrefix (eAt S L t)) :=
        Finset.mem_filter.mpr ⟨eAt_mem S L t, rfl⟩
      have h1 : ((supportEdges S L).filter (fun x => winPrefix x = winPrefix (eAt S L t))).card = 1 := ho1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      rw [hx] at hfib hfib2
      exact (Finset.mem_singleton.mp hfib).trans (Finset.mem_singleton.mp hfib2).symm)
    (fun w hw hpos => by
      have hwE : w ∈ supportEdges S L := (mem_supportEdges S L w).mpr hpos
      have hfib : w ∈ (supportEdges S L).filter (fun x => winSuffix x = winPrefix (eAt S L t)) :=
        Finset.mem_filter.mpr ⟨hwE, hw⟩
      have hfib2 : eAt S L (predStart S t)
          ∈ (supportEdges S L).filter (fun x => winSuffix x = winPrefix (eAt S L t)) := by
        have hle : winSuffix (eAt S L (predStart S t)) = winPrefix (eAt S L t) := by
          rw [suf_pred_node S L t, tail_eq_node S L t]
        exact Finset.mem_filter.mpr ⟨eAt_mem S L (predStart S t), hle⟩
      have h1 : ((supportEdges S L).filter (fun x => winSuffix x = winPrefix (eAt S L t))).card = 1 := hi1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      rw [hx] at hfib hfib2
      exact (Finset.mem_singleton.mp hfib).trans (Finset.mem_singleton.mp hfib2).symm)
  exact hU.symm

/-- Counts are preserved along the backward walk while tails avoid junctions. -/
theorem walkBack_count_eq (t₀ : Fin S.len) :
    ∀ m : ℕ, (∀ j, j < m → winPrefix (eAt S L (walkBack S t₀ j)) ∉ jJunctions S L) →
      readCount S L (eAt S L (walkBack S t₀ m)) = readCount S L (eAt S L t₀) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hall
    have hstep := walk_step_count S L (walkBack S t₀ m) (hall m (by omega))
    have heq : walkBack S t₀ (m + 1) = predStart S (walkBack S t₀ m) := rfl
    rw [heq, hstep]
    exact ih (fun j hj => hall j (by omega))

/-- Every edge shares its count with a junction-tail representative. -/
theorem jrep_cover (e : DNARead L) (he : e ∈ supportEdges S L) :
    ∃ r ∈ jReps S L, readCount S L r = readCount S L e := by
  have hpos : 0 < readCount S L e := (mem_supportEdges S L e).mp he
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hpos
  have ht₀e : eAt S L t₀ = e := (Finset.mem_filter.mp ht₀).2
  by_cases hJ : jJunctions S L = ∅
  · refine ⟨jRepFallback S L, ?_, ?_⟩
    · rw [jReps_singleton S L hJ]
      exact Finset.mem_singleton_self _
    · obtain ⟨s₀, hs₀⟩ : ∃ s, eAt S L s = jRepFallback S L := by
        have hm := jRepFallback_mem S L
        have hp : 0 < readCount S L (jRepFallback S L) :=
          (mem_supportEdges S L _).mp hm
        obtain ⟨s, hs⟩ := Finset.card_pos.mp hp
        exact ⟨s, (Finset.mem_filter.mp hs).2⟩
      obtain ⟨i, _, hi⟩ := walkBack_cover S t₀ s₀
      have hpres := walkBack_count_eq S L t₀ i (fun j _ => by rw [hJ]; exact Finset.notMem_empty _)
      have heq : eAt S L (walkBack S t₀ i) = jRepFallback S L := by rw [hi]; exact hs₀
      rw [← heq, hpres, ht₀e]
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
    have hsubJ : jJunctions S L ⊆ jVerts S L :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hvV : v ∈ jVerts S L := hsubJ hv
    unfold jVerts at hvV
    obtain ⟨r, rfl⟩ : ∃ r, nodeWindow S.len_pos S.sym (L := L) r = v := by
      unfold genomeNodes at hvV
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hvV
      exact hvV
    have htail : winPrefix (eAt S L r) = nodeWindow S.len_pos S.sym (L := L) r := by
      rw [tail_eq_node S L r]
    obtain ⟨i, hiG, hii⟩ := walkBack_cover S t₀ r
    have hex : ∃ m, winPrefix (eAt S L (walkBack S t₀ m)) ∈ jJunctions S L :=
      ⟨i, by rw [hii, htail]; exact hv⟩
    have hP : ∃ m, (winPrefix (eAt S L (walkBack S t₀ m)) ∈ jJunctions S L) ∧
        ∀ j, j < m → winPrefix (eAt S L (walkBack S t₀ j)) ∉ jJunctions S L := by
      classical
      refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj hmem => ?_⟩
      have hle := Nat.find_min' hex hmem
      omega
    obtain ⟨m, hmJ, hmin⟩ := hP
    refine ⟨eAt S L (walkBack S t₀ m), ?_, ?_⟩
    · unfold jReps
      rw [Finset.mem_filter]
      refine ⟨eAt_mem S L _, Or.inl hmJ⟩
    · have hpres := walkBack_count_eq S L t₀ m (fun j hj => hmin j hj)
      rw [hpres, ht₀e]

/-! ## The 4r bound -/

/-- Total representative multiplicity is at most `4r`. -/
theorem sum_jReps_le (hprim : PopulationReduction.IsPrimitive S.sym)
    (hL : 2 ≤ L) (hLG : L < S.len) :
    ∑ e ∈ jReps S L, readCount S L e ≤ 4 * (S.len - L) := by
  have hEge := card_edges_ge S L hprim hLG
  have hVge := card_verts_ge S L hprim (by omega : 1 ≤ L) (by omega : L ≤ S.len)
  have hEle := card_edges_le S L
  have hex := excess_identity S L
  by_cases hJ : jJunctions S L = ∅
  · rw [jReps_singleton S L hJ, Finset.sum_singleton]
    have hfb := jRepFallback_mem S L
    have h1 := Finset.single_le_sum
      (fun e _ => Nat.zero_le (readCount S L e - 1)) hfb
    have h2 : readCount S L (jRepFallback S L) - 1 ≤ S.len - (supportEdges S L).card :=
      hex.symm ▸ h1
    have hpos : 1 ≤ readCount S L (jRepFallback S L) := by
      have h := (mem_supportEdges S L (jRepFallback S L)).mp hfb
      omega
    have hE : L + 1 ≤ (supportEdges S L).card := hEge
    omega
  · have hR := card_jReps_le S L hJ
    have hsplit : ∑ e ∈ jReps S L, readCount S L e
        = ∑ e ∈ jReps S L, (readCount S L e - 1) + (jReps S L).card := by
      have hge : ∀ e ∈ jReps S L, 1 ≤ readCount S L e := by
        intro e he
        have heE : e ∈ supportEdges S L := jReps_sub S L he
        have h := (mem_supportEdges S L e).mp heE
        omega
      have h1 : ∀ e ∈ jReps S L,
          readCount S L e = (readCount S L e - 1) + 1 := by
        intro e he
        have := hge e he
        omega
      calc ∑ e ∈ jReps S L, readCount S L e
          = ∑ e ∈ jReps S L, ((readCount S L e - 1) + 1) :=
            Finset.sum_congr rfl (fun e he => h1 e he)
        _ = ∑ e ∈ jReps S L, (readCount S L e - 1) + (jReps S L).card := by
            rw [Finset.sum_add_distrib]
            simp
    have hle : ∑ e ∈ jReps S L, (readCount S L e - 1)
        ≤ S.len - (supportEdges S L).card := by
      have hsub2 := Finset.sum_le_sum_of_subset_of_nonneg (jReps_sub S L)
        (fun e _ _ => Nat.zero_le (readCount S L e - 1))
      rw [hex]
      exact hsub2
    have hEV : (supportEdges S L).card - (jVerts S L).card ≤ S.len - L := by omega
    have hGE : S.len - (supportEdges S L).card ≤ S.len - L - 1 := by omega
    omega

/-- A count-one representative exists. -/
theorem jrep_count_one (hL : 2 ≤ L) (hp : S.IsPrimitive)
    (hf : spectrumFibreCard S L = 1) :
    ∃ r ∈ jReps S L, readCount S L r = 1 := by
  apply CleanAllLengthsStructure.count_one_rep_of_cover S L hL hp hf
  intro w hw
  have hwE : w ∈ supportEdges S L := (mem_supportEdges S L w).mpr hw
  obtain ⟨r, hr, heq⟩ := jrep_cover S L w hwE
  exact ⟨r, hr, heq⟩

/-! ## Unchanged-mass bound without periodicity -/

/-- Changed types are at most the total count difference. -/
theorem changed_types_le (E : Finset (DNARead L)) (c d : DNARead L → ℕ)
    (hmono : ∀ e ∈ E, c e ≤ d e) :
    (E.filter (fun e => c e ≠ d e)).card
      ≤ (∑ e ∈ E, d e) - (∑ e ∈ E, c e) := by
  have hU : E.filter (fun e => c e = d e) ∪ E.filter (fun e => c e ≠ d e) = E := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      by_cases heq : c e = d e
      · exact Or.inl ⟨he, heq⟩
      · exact Or.inr ⟨he, heq⟩
  have hdisj : Disjoint (E.filter (fun e => c e = d e))
      (E.filter (fun e => c e ≠ d e)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter] at he1 he2
    exact he2.2 he1.2
  have hK : ∀ e ∈ E.filter (fun e => c e ≠ d e), 1 ≤ d e - c e := by
    intro e he
    simp only [Finset.mem_filter] at he
    have hle := hmono e he.1
    have hne := he.2
    omega
  have hsum : (∑ e ∈ E.filter (fun e => c e ≠ d e), (d e - c e))
      = (∑ e ∈ E, d e) - (∑ e ∈ E, c e) := by
    have hE : (∑ e ∈ E, d e) - (∑ e ∈ E, c e)
        = (∑ e ∈ E.filter (fun e => c e ≠ d e), d e)
          - (∑ e ∈ E.filter (fun e => c e ≠ d e), c e) := by
      have hUd : (∑ e ∈ E.filter (fun e => c e = d e), d e)
          = (∑ e ∈ E.filter (fun e => c e = d e), c e) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [Finset.mem_filter] at he
        exact he.2.symm
      have htot_d : (∑ e ∈ E, d e) = (∑ e ∈ E.filter (fun e => c e = d e), d e)
          + (∑ e ∈ E.filter (fun e => c e ≠ d e), d e) := by
        have h : (∑ e ∈ E.filter (fun e => c e = d e) ∪ E.filter (fun e => c e ≠ d e), d e)
            = (∑ e ∈ E.filter (fun e => c e = d e), d e)
              + (∑ e ∈ E.filter (fun e => c e ≠ d e), d e) :=
          Finset.sum_union hdisj
        rw [hU] at h
        exact h
      have htot_c : (∑ e ∈ E, c e) = (∑ e ∈ E.filter (fun e => c e = d e), c e)
          + (∑ e ∈ E.filter (fun e => c e ≠ d e), c e) := by
        have h : (∑ e ∈ E.filter (fun e => c e = d e) ∪ E.filter (fun e => c e ≠ d e), c e)
            = (∑ e ∈ E.filter (fun e => c e = d e), c e)
              + (∑ e ∈ E.filter (fun e => c e ≠ d e), c e) :=
          Finset.sum_union hdisj
        rw [hU] at h
        exact h
      omega
    have hdist := Finset.sum_tsub_distrib (E.filter (fun e => c e ≠ d e))
      (fun e he => hmono e (Finset.mem_of_mem_filter e he))
    rw [hdist]
    exact hE.symm
  calc (E.filter (fun e => c e ≠ d e)).card
      = ∑ _e ∈ E.filter (fun e => c e ≠ d e), 1 := by simp
    _ ≤ ∑ e ∈ E.filter (fun e => c e ≠ d e), (d e - c e) := by
        apply Finset.sum_le_sum
        intro e he
        exact hK e he
    _ = _ := hsum

/-- Unchanged mass is at least support size minus changed types,
hence at least `L+1-Δ` on a large support.  No periodicity input. -/
theorem unchanged_mass_ge (E : Finset (DNARead L)) (c d : DNARead L → ℕ)
    (hpos : ∀ e ∈ E, 1 ≤ c e)
    (hmono : ∀ e ∈ E, c e ≤ d e)
    (hE : L + 1 ≤ E.card) :
    (L + 1 - ((∑ e ∈ E, d e) - (∑ e ∈ E, c e)))
      ≤ ∑ e ∈ E.filter (fun e => c e = d e), c e := by
  have hK := changed_types_le L E c d hmono
  have hU : ((E.filter (fun e => c e = d e)).card : ℕ)
      + (E.filter (fun e => c e ≠ d e)).card = E.card := by
    have hpart : E.filter (fun e => c e = d e) ∪ E.filter (fun e => c e ≠ d e) = E := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        by_cases heq : c e = d e
        · exact Or.inl ⟨he, heq⟩
        · exact Or.inr ⟨he, heq⟩
    have hdisj : Disjoint (E.filter (fun e => c e = d e))
        (E.filter (fun e => c e ≠ d e)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact he2.2 he1.2
    have h := Finset.card_union_of_disjoint hdisj
    have h2 : (E.filter (fun e => c e = d e) ∪ E.filter (fun e => c e ≠ d e)).card = E.card := by
      rw [hpart]
    omega
  have hM : ((E.filter (fun e => c e = d e)).card : ℕ) ≤ ∑ e ∈ E.filter (fun e => c e = d e), c e := by
    calc ((E.filter (fun e => c e = d e)).card : ℕ)
        = ∑ _e ∈ E.filter (fun e => c e = d e), 1 := by simp
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro e he
          simp only [Finset.mem_filter] at he
          exact hpos e he.1
  omega

#print axioms card_edges_eq
#print axioms card_verts_eq
#print axioms card_edges_ge
#print axioms card_verts_ge
#print axioms sum_outDeg_eq
#print axioms sum_inDeg_eq
#print axioms card_junctions_le
#print axioms jReps_eq_filter
#print axioms jReps_singleton
#print axioms card_jReps_le
#print axioms walkBack_cast
#print axioms walkBack_injOn
#print axioms walkBack_image_univ
#print axioms walkBack_cover
#print axioms walk_step_count
#print axioms walkBack_count_eq
#print axioms jrep_cover
#print axioms sum_jReps_le
#print axioms jrep_count_one
#print axioms unchanged_mass_ge

end AssemblyP1.CleanJunctionRepresentatives
