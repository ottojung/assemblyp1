import AssemblyP1.HeavyCycleBranching

/-!
# Heavy-cycle branching uniqueness for an actual primitive singleton spectrum

This instantiates the abstract arborescence argument of
`HeavyCycleBranching` on the read-count spectrum of a primitive circular DNA
genome whose complete spectrum fibre is a single rotation class.

The two extra inputs are both checked here rather than assumed:

* normalized BEST weight one at every support vertex
  (`SingletonBESTDegree.bestWeight_one_of_primitive_singleton`);
* distance-decreasing outside choices, obtained from strong connectivity of
  the window support (`OrientedRigidity.truth_strongly_connected`) through
  `reachesCycle_of_support_strong`.

The resulting statement is the fixed-read-length structural lemma: a simple
heavy cycle of the spectrum has at most one out-branching vertex.
-/

namespace AssemblyP1.HeavyCycleSpectrum

open Finset
open scoped Classical BigOperators

open AssemblyP1.HeavyCycleBranching
open AssemblyP1.SpectrumBEST
open AssemblyP1.OrientedRigidity
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.PopulationReduction
open AssemblyP1.ResearchQuestions
open AssemblyP1.SourceFaithfulIs

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## Support vertices of the read spectrum -/

omit [Fintype α] in
theorem exists_window_of_readCount_pos {S : Genome α} {L : ℕ} {w : Fin L → α}
    (hw : 0 < readCount S L w) : ∃ t : Fin S.len, S.window L t = w := by
  have hc : 0 < (Finset.univ.filter (fun t : Fin S.len => S.window L t = w)).card := hw
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
  exact ⟨t, (Finset.mem_filter.mp ht).2⟩

theorem mem_genomeNodes_of_capacityDegree_pos {S : Genome α} {L : ℕ}
    {v : Fin (L-1) → α} (hv : 0 < capacityDegree (readCount S L) v) :
    v ∈ genomeNodes (L:=L) S.len_pos S.sym := by
  obtain ⟨w, hw, hwpos⟩ : ∃ w : Fin L → α, winPrefix w = v ∧ 0 < readCount S L w := by
    by_contra h
    push Not at h
    have hzero : capacityDegree (readCount S L) v = 0 := by
      unfold capacityDegree
      apply Finset.sum_eq_zero
      intro x hx
      have hx0 := h x (Finset.mem_filter.mp hx).2
      omega
    omega
  obtain ⟨t, ht⟩ := exists_window_of_readCount_pos hwpos
  rw [genomeNodes, Finset.mem_image]
  refine ⟨t, Finset.mem_univ _, ?_⟩
  rw [← hw, ← ht]
  rfl

theorem mem_genomeNodes_cycle_vert (S : Genome α) (L : ℕ) {p : ℕ} [NeZero p]
    (C : HeavyCycle (readCount S L) p) (i : Fin p) :
    C.vert i ∈ genomeNodes (L:=L) S.len_pos S.sym := by
  apply mem_genomeNodes_of_capacityDegree_pos
  rw [← C.tail_edge i]
  exact degree_pos_of_pos rfl (Nat.lt_of_lt_of_le (by norm_num) (C.heavy i))

/-- The positive read support is exactly the window support. -/
theorem support_readCount_eq (S : Genome α) (L : ℕ) :
    support (L:=L) S.len_pos S.sym =
      Finset.univ.filter (fun w => 0 < readCount S L w) := by
  ext w
  rw [PopulationReduction.mem_support_iff S.len_pos S.sym w, ← GenomeSpectrumFibre.readCount_eq_spec]
  simp

/-- Strong connectivity of the window support supplies the outside
arborescence input for the actual read-count spectrum. -/
theorem reachesCycle_readCount (S : Genome α) (L : ℕ) {p : ℕ} [NeZero p]
    (C : HeavyCycle (readCount S L) p) :
    ReachesCycle (c := readCount S L) C := by
  apply reachesCycle_of_support_strong C
  intro u hu v hv
  have h := truth_strongly_connected (L:=L) S.len_pos S.sym
    u (mem_genomeNodes_of_capacityDegree_pos hu)
    v (mem_genomeNodes_of_capacityDegree_pos hv)
  rwa [support_readCount_eq] at h

/-! ## The structural theorem on an actual spectrum -/

theorem bestOne_readCount (S : DNAGenome) (L : ℕ) (hL : 2 ≤ L)
    (hp : S.IsPrimitive) (hf : GenomeSpectrumFibre.spectrumFibreCard S L = 1) :
    BestOne (readCount S L) :=
  fun r hr => SingletonBESTDegree.bestWeight_one_of_primitive_singleton S L hL hp hf r hr

/-- **Heavy-cycle branching uniqueness on an actual primitive singleton
spectrum.**  A simple cycle of heavy read types has at most one out-branching
vertex. -/
theorem branching_unique_of_primitive_singleton (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hp : S.IsPrimitive)
    (hf : GenomeSpectrumFibre.spectrumFibreCard S L = 1) {p : ℕ} [NeZero p]
    (C : HeavyCycle (readCount S L) p) :
    ∀ i j : Fin p, Branching (readCount S L) (C.vert i) →
      Branching (readCount S L) (C.vert j) → i = j :=
  branching_unique_on_heavy_cycle (bestOne_readCount S L hL hp hf) C
    (outsideTreeOfReach C (reachesCycle_readCount S L C))

#print axioms reachesCycle_readCount
#print axioms branching_unique_of_primitive_singleton

end AssemblyP1.HeavyCycleSpectrum
