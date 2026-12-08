import AssemblyP1.HeavyCycleSpectrum

/-! A heavy cycle has a unique light exit. This proves the existence
complement to the BEST at-most-one branching theorem. The exit may
be a chord, i.e. its head may belong to the cycle. -/
namespace AssemblyP1.HeavyCycleExit

open HeavyCycleBranching HeavyCycleSpectrum OrientedRigidity SpectrumBEST
open ExactReadLikelihood GenomeSpectrumFibre ResearchQuestions SourceFaithfulIs
open scoped Classical BigOperators

variable {α : Type} [Fintype α] [DecidableEq α] {L p : ℕ} [NeZero p]
variable {c : (Fin L → α) → ℕ}

omit [Fintype α] in
/-- At a cycle vertex with no branching, every positive departure
is the heavy successor itself. -/
theorem forced_at_unbranched (C : HeavyCycle c p) (i : Fin p)
    (hn : ¬ Branching c (C.vert i)) (e : Fin L → α)
    (ht : winPrefix e=C.vert i) (he : 0<c e) : e=C.edge i := by
  by_contra hne
  exact hn ⟨e,C.edge i,ht,C.tail_edge i,hne,he,by have := C.heavy i; omega⟩

omit [Fintype α] in
/-- A cycle with no branch is closed under every positive path. -/
theorem path_stays_on_cycle (C : HeavyCycle c p)
    (hn : ∀ i, ¬ Branching c (C.vert i))
    {u v : Fin (L-1) → α} (q : EdgePath c u v) :
    OnCycle C u → OnCycle C v := by
  induction q with
  | nil u => exact id
  | cons e ht hw hc q ih =>
    intro hu
    obtain ⟨i,hi⟩ := hu
    have he := forced_at_unbranched C i (hn i) e (ht.trans hi.symm) hc
    apply ih
    exact ⟨i+1, (C.head_edge i).symm.trans (he ▸ hw)⟩

/-- If a positive support graph is strongly connected and contains
an edge of count one, a heavy cycle cannot be closed to departures. -/
theorem exists_branch (C : HeavyCycle c p)
    (hstrong : ∀ u, 0<capacityDegree c u → ∀ v, 0<capacityDegree c v →
      Nonempty (EdgePath c u v))
    (hlight : ∃ e, c e=1) : ∃ i, Branching c (C.vert i) := by
  by_contra! hn
  obtain ⟨e,he⟩ := hlight
  have h0 : 0<capacityDegree c (C.vert 0) :=
    degree_pos_of_pos (C.tail_edge 0) (by have := C.heavy 0; omega)
  have h1 : 0<capacityDegree c (winPrefix e) := degree_pos_of_pos rfl (by omega)
  obtain ⟨q⟩ := hstrong (C.vert 0) h0 (winPrefix e) h1
  obtain ⟨i,hi⟩ := path_stays_on_cycle C hn q ⟨0,rfl⟩
  have heq := forced_at_unbranched C i (hn i) e hi.symm (by omega)
  have hh := C.heavy i
  rw [← heq,he] at hh
  omega

/-- An exit means a positive edge whose tail belongs to the cycle,
but which is not one of the cycle's own edges. -/
def IsExit (C : HeavyCycle c p) (e : Fin L → α) : Prop :=
  0<c e ∧ OnCycle C (winPrefix e) ∧ ∀ i, e≠C.edge i

omit [Fintype α] [DecidableEq α] in
theorem branch_of_exit (C : HeavyCycle c p) {e : Fin L → α}
    (he : IsExit C e) {i : Fin p} (hi : C.vert i=winPrefix e) :
    Branching c (C.vert i) :=
  ⟨e,C.edge i,hi.symm,C.tail_edge i,he.2.2 i,he.1,by have := C.heavy i; omega⟩

/-- A branch vertex has exactly one exit, and its count is one. -/
theorem exit_of_branch (C : HeavyCycle c p) (hbest : BestOne c)
    (i : Fin p) (hi : Branching c (C.vert i)) :
    ∃ e, IsExit C e ∧ c e=1 ∧ winPrefix e=C.vert i := by
  obtain ⟨a,b,ha,hb,hab,hpa,hpb⟩ := hi
  have hx : ∃ e, winPrefix e=C.vert i ∧ 0<c e ∧ e≠C.edge i := by
    by_cases h : a=C.edge i
    · exact ⟨b,hb,hpb,by intro he; exact hab (h.trans he.symm)⟩
    · exact ⟨a,ha,hpa,h⟩
  obtain ⟨e,ht,he,hne⟩ := hx
  have hl : c e=1 := by
    by_contra h
    exact hne (heavyOutUnique_of_bestOne c hbest (C.vert i) e (C.edge i)
      ht (C.tail_edge i) (by omega) (C.heavy i))
  refine ⟨e,⟨he,⟨i,ht.symm⟩,?_⟩,hl,ht⟩
  intro j hj
  have hh := C.heavy j
  rw [← hj,hl] at hh
  omega

/-- Abstract exact light-exit theorem. -/
theorem unique_exit (C : HeavyCycle c p) (hbest : BestOne c)
    (hstrong : ∀ u, 0<capacityDegree c u → ∀ v, 0<capacityDegree c v →
      Nonempty (EdgePath c u v))
    (hlight : ∃ e, c e=1) :
    ∃ e, IsExit C e ∧ c e=1 ∧ ∀ f, IsExit C f → f=e := by
  obtain ⟨i,hi⟩ := exists_branch C hstrong hlight
  obtain ⟨e,he,hl,ht⟩ := exit_of_branch C hbest i hi
  have hr : ReachesCycle C := by
    intro v hv
    have h0 : 0<capacityDegree c (C.vert i) :=
      degree_pos_of_pos (C.tail_edge i) (by have := C.heavy i; omega)
    exact ⟨C.vert i,⟨i,rfl⟩,hstrong v hv _ h0⟩
  refine ⟨e,he,hl,?_⟩
  intro f hf
  obtain ⟨j,hj⟩ := hf.2.1
  have hbj := branch_of_exit C hf hj
  have hji := branching_unique_on_heavy_cycle hbest C (outsideTreeOfReach C hr) j i hbj hi
  have ht' : winPrefix f=C.vert i := by rw [← hji]; exact hj.symm
  by_contra hfe
  exact atMostTwoOut_of_bestOne c hbest (C.vert i) f e (C.edge i)
    ht' ht (C.tail_edge i) hfe (hf.2.2 i) (he.2.2 i)
    hf.1 he.1 (by have := C.heavy i; omega)

/-- Every heavy cycle of an actual primitive singleton DNA spectrum
has one and only one positive non-cycle outgoing type, used once. -/
theorem genome_unique_exit (S : DNAGenome) (L : ℕ) (hL : 2≤L)
    (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (C : HeavyCycle (readCount S L) p) :
    ∃ e, IsExit C e ∧ readCount S L e=1 ∧ ∀ f, IsExit C f → f=e := by
  apply unique_exit C (bestOne_readCount S L hL hp hf) ?_
    (SingletonBESTDegree.exists_count_one S L hL hp hf)
  intro u hu v hv
  apply nonempty_edgePath_of_reachable
  have h := truth_strongly_connected (L:=L) S.len_pos S.sym u
    (mem_genomeNodes_of_capacityDegree_pos hu) v (mem_genomeNodes_of_capacityDegree_pos hv)
  rwa [support_readCount_eq] at h

#print axioms genome_unique_exit
end AssemblyP1.HeavyCycleExit
