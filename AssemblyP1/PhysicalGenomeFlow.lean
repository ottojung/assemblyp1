import AssemblyP1.PhysicalWalkFlow

/-! Every circular genome supported on the canonical vertices of the
full-overlap physical graph gives a connected balanced integral flow. -/
namespace AssemblyP1.PhysicalGenomeFlow
open ResearchQuestions SourceFaithfulIs DNAMolecules OrientedRigidity
open BidirectedEulerian BidirectedEulerian.SignedBiGraph BidirectedWeightedEuler
open PhysicalOrbitFullOverlap PhysicalOrbitGraph PhysicalUnitOverlap
open Section62Flow Section62OrientedStrandFlow Section62PhysicalEdgeOrbit
open PhysicalWalkFlow MoleculeLawTransport
open scoped Classical BigOperators

noncomputable def tag {L : ℕ} (w : DNARead L) : OStrand (DNARead L) :=
  (representative w, decide (w ≠ representative w))

theorem tag_spells {L : ℕ} (w : DNARead L) :
    oWord reverseComplement (tag w) = w := by
  change (if decide (w ≠ representative w) = true then
    reverseComplement (representative w) else representative w) = w
  by_cases he : w=representative w
  · have hd : decide (w ≠ representative w) = false := decide_eq_false_iff_not.mpr (fun h => h he)
    rw [hd,ite_eq_right Bool.false_ne_true]
    exact he.symm
  · have hd : decide (w ≠ representative w) = true := decide_eq_true he
    rw [hd,ite_eq_left rfl]
    have h : representative w=w ∨ representative w=reverseComplement w := by
      unfold representative
      split_ifs <;> simp
    rcases h with h | h
    · exact False.elim (he h.symm)
    · rw [h,reverseComplement_involutive L w]

theorem next_overlap (D : DNAGenome) (L : ℕ) (i : Fin D.len) :
    winSuffix (D.window L i)=winPrefix (D.window L (finRotate D.len i)) := by
  funext k
  unfold winSuffix winPrefix Genome.window Genome.cycl
  congr 1
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add]
  change (i.val+(k.val+1))%D.len=((i.val+1%D.len)%D.len+k.val)%D.len
  rw [Nat.mod_add_mod]
  rw [show i.val+1%D.len+k.val=i.val+k.val+1%D.len by omega]
  rw [Nat.add_mod_mod]
  congr 1

def depTag {L : ℕ} {E : Type} (G : SignedBiGraph (DNARead L) E) (h : Half E) :
    OStrand (DNARead L) := (G.halfVtx h,!G.halfSgn h)

def arrTag {L : ℕ} {E : Type} (G : SignedBiGraph (DNARead L) E) (h : Half E) :
    OStrand (DNARead L) := (G.halfVtx (flip h),G.halfSgn (flip h))

theorem tags_step {L : ℕ} {E : Type} (G : SignedBiGraph (DNARead L) E) (a b : Half E)
    (h : arrTag G a=depTag G b) : G.ValidStep a b := by
  refine ⟨(congrArg Prod.fst h).symm,?_⟩
  have he : G.halfSgn (flip a) = !G.halfSgn b := congrArg Prod.snd h
  cases h1 : G.halfSgn b <;> cases h2 : G.halfSgn (flip a) <;> simp_all

theorem edge_traversal {L : ℕ} {verts : List (DNARead L)} (e : Edge L)
    (he : e ∈ taggedEdges L verts) :
    ∃ h : Half (OrbitID L verts),
      depTag (physicalGraph L verts) h=e.sx ∧ arrTag (physicalGraph L verts) h=e.sy := by
  let q : OrbitID L verts := ⟨physMk e,Finset.mem_image.mpr ⟨e,List.mem_toFinset.mpr he,rfl⟩⟩
  have hr : RevRel (orbitRep q) e := Quotient.exact (orbitRep_correct q)
  rcases hr with hr | hr
  · refine ⟨(q,false),?_,?_⟩ <;> rw [hr] <;>
      simp [depTag,arrTag,physicalGraph,graph,halfVtx,halfSgn,BidirectedEulerian.flip]
  · refine ⟨(q,true),?_,?_⟩ <;> rw [hr] <;>
      simp [depTag,arrTag,physicalGraph,graph,halfVtx,halfSgn,BidirectedEulerian.flip,
        Section62PhysicalHalfIncidence.reverseEdge,Section62PhysicalHalfIncidence.flip]

theorem genome_flow {L : ℕ} (hL : 0<L) (verts : List (DNARead L))
    (hv : ∀ w ∈ verts,representative w=w) (D : DNAGenome)
    (hD : ∀ i : Fin D.len, representative (D.window L i) ∈ verts) :
    ∃ f : OrbitID L verts → ℕ,
      (∑ e,f e)=D.len ∧
      (∀ v : DNARead L, (∑ e,f e*physPos (v,false) e.val) =
        ∑ e,f e*physNeg (v,false) e.val) ∧
      (physicalGraph L verts).SupportConnected (positiveEdges f) ∧
      ∀ v,(encoding L).spectrum D v=∑ e,f e*physPos (v,false) e.val := by
  let s (i : Fin D.len) := tag (D.window L i)
  let a (i : Fin D.len) : Edge L := bdEdge oRep (s i) (s (finRotate D.len i)) (L-1)
  have ha (i : Fin D.len) : a i ∈ taggedEdges L verts := by
    apply (mem_taggedEdges_iff hL verts _).mpr
    refine ⟨s i,s (finRotate D.len i),hD i,hD _,?_,rfl⟩
    simp only [s,tag_spells]
    exact next_overlap D L i
  choose p hp using fun i => edge_traversal (a i) (ha i)
  have hstep (i : Fin D.len) :
      (physicalGraph L verts).ValidStep (p i) (p (finRotate D.len i)) := by
    apply tags_step
    rw [(hp i).2,(hp (finRotate D.len i)).1]
    rfl
  have hrep (e : OrbitID L verts) : WellFormed (orbitRep e) :=
    taggedEdges_wellFormed hL verts hv _ (orbitRep_mem e)
  refine ⟨usage p,usage_sum p,?_,usage_connected D.len_pos _ p hstep,?_⟩
  · have hb := (balance_iff_physical orbitRep hrep (usage p)).mp
      (usage_balanced (physicalGraph L verts) p hstep)
    simpa only [orbitRep_correct] using hb
  · intro v
    rw [spectrum_eq_classCount]
    have hcount := usage_visits (physicalGraph L verts) p hstep v
    have hdep (i : Fin D.len) :
        (physicalGraph L verts).halfVtx (p i)=representative (D.window L i) :=
      congrArg Prod.fst (hp i).1
    simp_rw [hdep] at hcount
    unfold classCount
    rw [← hcount]
    unfold visitVector physicalGraph
    simp_rw [pos_eq_phys orbitRep hrep,orbitRep_correct]

#print axioms genome_flow
end AssemblyP1.PhysicalGenomeFlow
