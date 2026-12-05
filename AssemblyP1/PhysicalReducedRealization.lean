import AssemblyP1.PhysicalReducedGraph
import AssemblyP1.Section62GlobalCircularCorrespondence

/-! Connect the physical signed Euler tour to the existing reduced-overlap
circular spelling theorem, and identify its observed molecule counts and
its length with the physical flow invariants. Unobserved windows are not
forbidden in the variable-overlap model. -/
namespace AssemblyP1.PhysicalReducedRealization

open ResearchQuestions SourceFaithfulIs DNAMolecules ResearchMolecules
open Section62Flow Section62OrientedStrandFlow Section62PhysicalEdgeOrbit
open Section62SpellingReductionCandidate Section62ObservedMoleculeCount
open Section62GlobalSpellingPreservation Section62GlobalSkippedBridge
open Section62CircularWindowAdapter Section62AnchorSourceWords
open PhysicalOrbitFullOverlap PhysicalGenomeFlow PhysicalReducedGraph
open PhysicalUnitOverlap MoleculeLawTransport
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open scoped Classical BigOperators

theorem edge_signs {L oMin : ℕ} {verts : List (DNARead L)} (e : Edge L)
    (he : e ∈ reducedEdges L oMin verts) :
    e.sgnX=depSign e.sx ∧ e.sgnY=arrSign e.sy := by
  have hraw := (List.mem_filter.mp he).1
  obtain ⟨s,t,k,_,_,_,_,_,rfl⟩ := (mem_raw_iff verts e).mp hraw
  exact ⟨bdEdge_oRep_sgnX _ _ _,bdEdge_oRep_sgnY _ _ _⟩

theorem orbit_signs {L oMin : ℕ} {verts : List (DNARead L)}
    (e : OrbitID L oMin verts) :
    (orbitRep e).sgnX=depSign (orbitRep e).sx ∧
    (orbitRep e).sgnY=arrSign (orbitRep e).sy :=
  edge_signs _ (orbitRep_mem e)

theorem orbit_class_canonical {L oMin : ℕ} {verts : List (DNARead L)}
    (hv : ∀ v ∈ verts, representative v=v) (e : Edge L)
    (he : e ∈ reducedEdges L oMin verts) :
    representative e.sx.1=e.sx.1 ∧ representative e.sy.1=e.sy.1 := by
  obtain ⟨s,t,k,hs,ht,_,_,_,rfl⟩ := (mem_raw_iff verts e).mp (List.mem_filter.mp he).1
  exact ⟨hv _ hs,hv _ ht⟩

theorem traversal_length {L oMin : ℕ} {verts : List (DNARead L)}
    (h : Half (OrbitID L oMin verts)) :
    (traversal h).len=(orbitRep h.1).len := by
  obtain ⟨e,b⟩ := h
  cases b <;> rfl

theorem departure_class_of_reduced {L oMin : ℕ} {verts : List (DNARead L)}
    (hv : ∀ v ∈ verts, representative v=v)
    (h : Half (OrbitID L oMin verts)) :
    representative (oWord reverseComplement (traversal h).sx) =
      (physicalGraph L oMin verts).halfVtx h := by
  have hc := (orbit_class_canonical hv _ (traversal_mem h)).1
  rw [← show (traversal h).sx.1=(physicalGraph L oMin verts).halfVtx h from
    congrArg Prod.fst (traversal_sx h)]
  unfold oWord
  split_ifs
  · rw [representative_reverseComplement,hc]
  · exact hc

/-- The genuine signed steps of any Euler tour become a closed walk in
the actual reduced tagged overlap graph. -/
theorem tour_signed_path {L oMin : ℕ} {verts : List (DNARead L)}
    {f : OrbitID L oMin verts → ℕ}
    (hs : List (Half (Copy f)))
    (h : (copies (physicalGraph L oMin verts) f).IsClosedTrail hs) :
    ∃ s : Strand L, SignedPath s s
      (hs.map fun a => traversal (a.1.1,a.2)) := by
  let F : Half (Copy f) → Edge L := fun a => traversal (a.1.1,a.2)
  let a := hs.head h.1
  let b := hs.getLast h.1
  have hstep : (copies (physicalGraph L oMin verts) f).ValidStep b a :=
    (copies (physicalGraph L oMin verts) f).isClosedTrail_wrap h h.1
  have hseam : (F b).sy=(F a).sx := traversal_step _ _ hstep
  refine ⟨(F a).sx,⟨F a,?_,rfl⟩,⟨F b,?_,hseam⟩,?_⟩
  · rw [List.head?_map,List.head?_eq_some_head h.1]
    rfl
  · rw [List.getLast?_map,List.getLast?_eq_some_getLast h.1]
    rfl
  · have hc := (copies (physicalGraph L oMin verts) f).isClosedTrail_chain h
    rw [List.isChain_iff_getElem] at hc ⊢
    intro i hi
    simp only [List.length_map] at hi
    rw [List.getElem_map,List.getElem_map]
    exact traversal_step _ _ (hc i hi)

def fromList (w : List DNA) (hw : 0<w.length) : DNAGenome :=
  ⟨w.length,hw,w.get⟩

theorem fromList_windows (w : List DNA) (hw : 0<w.length) (L : ℕ) :
    (List.range w.length).map (Section62CircularWindowAdapter.window w L) =
      List.ofFn (fun i : Fin (fromList w hw).len => List.ofFn ((fromList w hw).window L i)) := by
  apply List.ext_getElem
  · simp [fromList]
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    unfold Section62CircularWindowAdapter.window
    rw [dite_eq_left hw]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rfl

/-- Counting words in a reverse-complement pair equals counting their
canonical class, with self-complementary words counted only once. -/
theorem classWordCount_eq_indicator {L : ℕ} (v : DNARead L)
    (hv : representative v=v) (rs : List (DNARead L)) :
    classWordCount wordList oRc (v,false) (rs.map List.ofFn) =
      (rs.map fun w => if representative w=v then 1 else 0).sum := by
  have hword (w : DNARead L) :
      representative w=v ↔ w=v ∨ w=reverseComplement v := by
    simpa only [hv] using representative_eq_iff w v
  have h1 : wordList (v,false) = List.ofFn v := rfl
  have h2 : wordList (oRc (v,false)) = List.ofFn (reverseComplement v) := rfl
  induction rs with
  | nil => simp [classWordCount,wordCount,h1,h2]
  | cons w rs ih =>
    simp only [classWordCount,h1,h2] at ih ⊢
    simp only [List.map_cons,List.sum_cons,wordCount_cons]
    have heq : List.ofFn (reverseComplement v) = List.ofFn v ↔ reverseComplement v=v :=
      List.ofFn_injective.eq_iff
    have heq1 : List.ofFn w = List.ofFn v ↔ w=v := List.ofFn_injective.eq_iff
    have heq2 : List.ofFn w = List.ofFn (reverseComplement v) ↔ w=reverseComplement v :=
      List.ofFn_injective.eq_iff
    simp only [heq,heq1,heq2,decide_eq_true_eq,hword] at ih ⊢
    by_cases hp : reverseComplement v=v
    · simp only [hp,eq_self,ite_true,or_self] at ih ⊢
      rw [ih]
      omega
    · simp only [hp,ite_false] at ih ⊢
      by_cases hw1 : w=v <;> by_cases hw2 : w=reverseComplement v
      · exact False.elim (hp (hw2.symm.trans hw1))
      · simp [hw1,Ne.symm hp]
        omega
      · simp [hw2,hp]
        omega
      · simp [hw1,hw2] at *
        omega

theorem classWordCount_ofFn {L n : ℕ} (v : DNARead L)
    (hv : representative v=v) (r : Fin n → DNARead L) :
    classWordCount wordList oRc (v,false) (List.ofFn fun i => List.ofFn (r i)) =
      ∑ i, if representative (r i)=v then 1 else 0 := by
  change classWordCount wordList oRc (v,false) (List.ofFn (List.ofFn ∘ r)) = _
  rw [← List.map_ofFn,classWordCount_eq_indicator v hv,List.map_ofFn,List.sum_ofFn]
  rfl

theorem walk_spectrum {L oMin : ℕ} (verts : List (DNARead L))
    (hv : ∀ v ∈ verts, representative v=v)
    (walk : List (Edge L)) (s : Strand L)
    (hpath : SignedPath s s walk)
    (hmem : ∀ e ∈ walk, e ∈ reducedEdges L oMin verts) :
    ∃ D : DNAGenome, D.len=(walk.map fun e => L-e.len).sum ∧
      ∀ v ∈ verts, (encoding L).spectrum D v =
        ((walk.map fun e => if e.sx.1=v then 1 else 0).sum) := by
  have hraw : ∀ e ∈ walk, e ∈ rawEdges L oMin verts :=
    fun e he => (List.mem_filter.mp (hmem e he)).1
  have hLen : ∀ m ∈ strandsOf oRc (vertices verts), (wordList m).length=L :=
    fun m _ => wordList_length m
  let tail := pathTail wordList walk
  let W := (wordList s ++ tail).take tail.length
  have htail : 0<tail.length :=
    Section62SourceSignedSeamAdapter.signed_circuit_tail_pos
      wordList oRep oRc L oMin (vertices verts) hLen walk s s hpath hraw
  have hWlen : W.length=tail.length := by simp [W]
  let D := fromList W (by rwa [hWlen])
  have hlen : D.len=(walk.map fun e => L-e.len).sum := by
    change W.length=_
    rw [hWlen]
    exact Section62GlobalCircularCorrespondence.pathTail_length wordList L walk
      (fun e _ => wordList_length e.sy)
  refine ⟨D,hlen,fun v hvin => ?_⟩
  have hclass := observation7_observed_rc_class_count
    wordList oRep oRc L oMin (vertices verts) (0:DNA)
    oRc_involutive hLen walk s (wordList_length s) hpath hmem (v,false)
    ((strand_mem_iff verts _).mpr hvin)
  change classWordCount wordList oRc (v,false)
    ((List.range W.length).map (Section62CircularWindowAdapter.window W L)) =
    classWordCount wordList oRc (v,false) (walk.map fun e => wordList e.sx) at hclass
  rw [fromList_windows W (by rwa [hWlen]) L,classWordCount_ofFn v (hv v hvin)] at hclass
  rw [spectrum_eq_classCount]
  unfold classCount
  change (∑ i : Fin D.len, if representative (D.window L i)=v then 1 else 0) = _
  rw [hclass]
  have hm : (walk.map fun e => wordList e.sx) =
      (walk.map fun e => oWord reverseComplement e.sx).map List.ofFn := by
    simp [wordList,List.map_map,Function.comp_def]
  rw [hm,classWordCount_eq_indicator v (hv v hvin),List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  have hc := (orbit_class_canonical hv e (hmem e he)).1
  have hr : representative (oWord reverseComplement e.sx)=e.sx.1 := by
    unfold oWord
    split_ifs
    · rw [representative_reverseComplement,hc]
    · exact hc
  simp [hr]

/-- Length of the genome represented by the integral edge multiplicities.
A proper overlap of length k contributes L-k letters. -/
noncomputable def flowLength {L oMin : ℕ} {verts : List (DNARead L)}
    (f : OrbitID L oMin verts → ℕ) : ℕ :=
  ∑ e, f e * (L-(orbitRep e).len)

/-- Observed molecule counts obtained from the positive incidences. -/
noncomputable def flowCounts {L oMin : ℕ} {verts : List (DNARead L)}
    (f : OrbitID L oMin verts → ℕ) (v : DNARead L) : ℕ :=
  ∑ e, f e * physPos (v,false) e.val

/-- Every connected nonzero balanced integral physical flow on the
spelling-reduced variable-overlap graph has a single circular DNA genome
with exactly its extension length and its counts of observed molecules. -/
theorem reduced_flow_realization {L oMin : ℕ} (verts : List (DNARead L))
    (hv : ∀ v ∈ verts, representative v=v)
    (f : OrbitID L oMin verts → ℕ)
    (hn : 0 < ∑ e,f e)
    (hb : ∀ v : DNARead L, flowCounts f v=∑ e,f e*physNeg (v,false) e.val)
    (hc : (physicalGraph L oMin verts).SupportConnected (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=flowLength f ∧
      ∀ v ∈ verts, (encoding L).spectrum D v=flowCounts f v := by
  have hbal : WeightedBalanced (physicalGraph L oMin verts) f := by
    apply (balance_iff_physical_of_signs orbitRep orbit_signs f).mpr
    simp_rw [orbitRep_correct]
    exact hb
  obtain ⟨hs,htour⟩ := integral_flow_tour (physicalGraph L oMin verts) f hn hbal hc
  let walk := hs.map (fun a => traversal (a.1.1,a.2))
  obtain ⟨s,hpath⟩ := tour_signed_path hs htour.1
  have hmem (e : Edge L) (he : e∈walk) : e∈reducedEdges L oMin verts := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact traversal_mem (a.1.1,a.2)
  obtain ⟨D,hlen,hcount⟩ := walk_spectrum verts hv walk s hpath hmem
  have hsum (g : OrbitID L oMin verts → ℕ) :
      (∑ i : Fin hs.length,g (hs.get i).1.1) = ∑ e,f e*g e := by
    calc
      _ = ∑ e : Copy f,g e.1 := (Equiv.sum_comp
        (tourIndexEquiv (copies (physicalGraph L oMin verts) f) hs htour)
        (fun e => g e.1))
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro e _
        change (∑ _i : Fin (f e),g e)=_
        simp
  refine ⟨D,?_,fun v hvin => ?_⟩
  · rw [hlen]
    unfold walk flowLength
    rw [List.map_map]
    rw [← List.ofFn_get hs,List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_apply,traversal_length]
    exact hsum (fun e => L-(orbitRep e).len)
  · rw [hcount v hvin]
    unfold walk
    rw [List.map_map,← List.ofFn_get hs,List.map_ofFn,List.sum_ofFn]
    change (∑ i : Fin hs.length, if (traversal ((hs.get i).1.1,(hs.get i).2)).sx.1=v then 1 else 0)=_
    have he (i : Fin hs.length) :
        (traversal ((hs.get i).1.1,(hs.get i).2)).sx.1 =
          (copies (physicalGraph L oMin verts) f).halfVtx (hs.get i) :=
      congrArg Prod.fst (traversal_sx ((hs.get i).1.1,(hs.get i).2))
    simp_rw [he]
    rw [tour_visits_eq_positive (copies (physicalGraph L oMin verts) f) hs htour,
      copies_visit_eq]
    unfold visitVector flowCounts physicalGraph
    simp_rw [pos_eq_phys_of_signs orbitRep orbit_signs,orbitRep_correct]

/-- The exact multinomial likelihood attached to a reduced flow.
Only observed positive exponents affect the product; the extension
length, not the number of traversed edges, is the denominator. -/
noncomputable def reducedFlowLikelihood {S : DNAGenome} {L n oMin : ℕ}
    {verts : List (DNARead L)} (R : IndexedReadSample S L n)
    (f : OrbitID L oMin verts → ℕ) : ℚ :=
  ((n.factorial : ℚ) / ∏ v : DNARead L, (((encoding L).counts R v).factorial : ℚ)) *
    ((∏ v : DNARead L, (flowCounts f v : ℚ) ^ (encoding L).counts R v) /
      (flowLength f : ℚ)^n)

/-- A realized reduced flow and its genome have exactly the same finite
multinomial likelihood whenever the graph contains every observed class.
No assertion of equality of counts at unobserved classes is needed. -/
theorem reduced_flow_likelihood {S : DNAGenome} {L n oMin : ℕ}
    (R : IndexedReadSample S L n) (verts : List (DNARead L))
    (hv : ∀ v ∈ verts, representative v=v)
    (hR : ∀ v : DNARead L, 0 < (encoding L).counts R v → v ∈ verts)
    (f : OrbitID L oMin verts → ℕ)
    (hn : 0 < ∑ e,f e)
    (hb : ∀ v : DNARead L, flowCounts f v=∑ e,f e*physNeg (v,false) e.val)
    (hc : (physicalGraph L oMin verts).SupportConnected (positiveEdges f)) :
    ∃ D : DNAGenome, D.len=flowLength f ∧
      (∀ v ∈ verts, (encoding L).spectrum D v=flowCounts f v) ∧
      moleculeLikelihood R D=reducedFlowLikelihood R f := by
  obtain ⟨D,hlen,hcount⟩ := reduced_flow_realization verts hv f hn hb hc
  refine ⟨D,hlen,hcount,?_⟩
  unfold moleculeLikelihood MoleculeEncoding.exactLikelihood reducedFlowLikelihood
  rw [hlen]
  congr 2
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : v ∈ verts
  · rw [hcount v h]
  · have hz : (encoding L).counts R v=0 :=
      Nat.eq_zero_of_not_pos (fun hp => h (hR v hp))
    simp [hz]

#print axioms reduced_flow_likelihood
#print axioms reduced_flow_realization
#print axioms walk_spectrum
end AssemblyP1.PhysicalReducedRealization
