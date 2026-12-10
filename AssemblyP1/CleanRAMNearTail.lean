import AssemblyP1.CleanRAMNearLayout
import AssemblyP1.CleanRAMNearEntry

/-! The descriptor is now constructed by the actual fixed entry code;
the concrete source candidate evaluator then consumes it.  This
composition still needs the earlier local index, pair-array and anchor
construction, but does not need a preinitialized score descriptor or a
hypothetical evaluator implementation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearTail
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMCopy
open CleanRAMRegisterFrame CleanRAMNearWinner CleanRAMPlacement
open CleanRAMNearRegion CleanRAMNearLayout CleanRAMSelection
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanCappedScore CleanNearLengthScan CleanNearIndex
open CleanCandidateLocalScore CleanLocalFilter CleanConcreteComposition
open CleanReadDictionary CleanFixedTrie CleanDictionaryMatcher
open ResearchQuestions

theorem actual_tail_runs {n L t cap : ℕ} (s : State (width n L))
    (base logBase aid : ℕ) (D : DNAGenome) (a : Option (DNAGenome × ℤ))
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hc : cap≤n+L) (hh : D.len≤cap)
    (hnear : D∈nearList L n t x)
    (hbase : endAddr base L<2^width n L)
    (hlogs : logBase+max 2 cap+1≤base)
    (haC : ∀ E v,a=some (E,v) → E.len≤2*L)
    (hD : ReadAt s base D.sym) (ha : WinnerAt s (winnerBase base L) a)
    (h31 : regVal s 31=spillBase base L) :
    let I := indexer minStart L D
    let M := fromDictionary (build (sampleRecords x y z))
    let cs := localCells D L I.capacity I.ids M
    let ps := representativePairs cs I.representatives
    let xs := pairs I.capacity cs
    let anchor := decide (L≤D.len) && CleanNearEvaluation.hasAnchor M D L aid
    FlatMem s (repsBase base L) ps →
    FlatMem s (pairsBase base L) xs →
    LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::xs.map Prod.snd) →
    regVal s 23=(if anchor then 1 else 0) →
    regVal s 0=xs.length → regVal s 1=pairsBase base L →
    regVal s 2=logBase → regVal s 11=n-2*(n/3) →
    regVal s 12=D.len → regVal s 17=base →
    regVal s 18=winnerBase base L → regVal s 20=ps.length →
    regVal s 21=n/3 → regVal s 22=repsBase base L →
    ∃ u k, Runs CleanRAMNearEntry.tailCode s u k ∧
      WinnerAt u (winnerBase base L)
        (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
          (tableLookup n L cap)) a D) ∧
      (∀ b : Word (width n L),Outside b (spillBase base L) 9 →
        Outside b (winnerBase base L) (2*L) → u.mem b=s.mem b) ∧
      u.bits=s.bits ∧ regVal u 31=spillBase base L ∧ k≤435*L := by
  dsimp only
  intro hps hf hl h23 h0 h1 h2 h11 h12 h17 h18 h20 h21 h22
  let I := indexer minStart L D
  let M := fromDictionary (build (sampleRecords x y z))
  let cs := localCells D L I.capacity I.ids M
  let ps := representativePairs cs I.representatives
  let xs := pairs I.capacity cs
  let anchor := decide (L≤D.len) && CleanNearEvaluation.hasAnchor M D L aid
  obtain ⟨hDcap,hpsLen,hxsLen,_,hx⟩ := source_bounds L n t x y z D hL hnear
  change ps.length≤2*L at hpsLen
  change xs.length≤5*L at hxsLen
  have hb : base+20*L+64<2^width n L := hbase
  obtain ⟨v,hv,hcfg,hi,h28,h31v,hm,hbits,hr⟩ :=
    CleanRAMNearEntry.entry_runs s (spillBase base L) xs.length (pairsBase base L)
      logBase (n-2*(n/3)) D.len base (winnerBase base L)
      (repsBase base L) ps.length (n/3) h31 (by unfold spillBase; omega)
      h0 h1 h2 h11 h12 h17 h18 h20 h21 h22
  have hframe (j : ℕ) (hj : j<spillBase base L+2) :
      v.mem (encode _ j)=s.mem (encode _ j) := by
    have hjw : j<2^width n L := by unfold spillBase at hj; omega
    exact hm _ (Or.inl (by rw [encode_exact _ _ hjw]; exact hj))
  have hreg (r : Reg) (h30 : r≠30) (h16 : r≠16) (h17' : r≠17)
      (h18' : r≠18) (h19 : r≠19) (h28' : r≠28) :
      regVal v r=regVal s r :=
    congrArg Fin.val (hr r h30 h16 h17' h18' h19 h28')
  have hvD : ReadAt v base D.sym := by
    intro j
    rw [hframe _ (by have := j.isLt; unfold spillBase; omega)]
    exact hD j
  have hvA : WinnerAt v (winnerBase base L) a := by
    refine ⟨?_,?_⟩
    · exact (candidate_frame s v 26 25 24 27
        (hreg 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hreg 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hreg 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hreg 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans ha.1
    · intro E q he j
      have hE := haC E q he
      rw [hframe _ (by have := j.isLt; unfold winnerBase spillBase; omega)]
      exact ha.2 E q he j
  have hvps : FlatMem v (repsBase base L) ps := by
    intro j hj
    obtain ⟨ha',hb'⟩ := hps j hj
    constructor
    · rw [hframe _ (by unfold repsBase spillBase; omega)]; exact ha'
    · rw [hframe _ (by unfold repsBase spillBase; omega)]; exact hb'
  have hvxs : FlatMem v (pairsBase base L) xs := by
    intro j hj
    obtain ⟨ha',hb'⟩ := hf j hj
    constructor
    · rw [hframe _ (by unfold pairsBase spillBase; omega)]; exact ha'
    · rw [hframe _ (by unfold pairsBase spillBase; omega)]; exact hb'
  have hvlogs : LogMem (n:=n) (L:=L) (cap:=cap) v logBase (D.len::2::xs.map Prod.snd) := by
    intro j hj
    have hjcap : j ≤ max 2 cap := by
      simp only [List.mem_cons,List.mem_map] at hj
      rcases hj with e|e|⟨p,hp,e⟩
      · subst j; omega
      · subst j; omega
      · subst j; have := hx p hp; omega
    rw [hframe _ (by unfold spillBase; omega)]
    exact hl j hj
  have hv23 : regVal v 23=(if anchor then 1 else 0) :=
    (hreg 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23
  obtain ⟨u,k,hu,hua,hum,hub,hk⟩ :=
    actual_layout_runs v base logBase aid D a x y z hL hn hc hh hnear
      hbase hlogs haC hvD hvA h28 h31v hi hvps hvxs hvlogs hv23 hcfg
  refine ⟨u,1+69+k,Runs.seq hv hu,hua,?_,hub.trans hbits,?_,by omega⟩
  · intro b hb' hd
    exact (hum b (by unfold Outside at *; omega) hd).trans
      (hm b (by unfold Outside at hb'; omega))
  · exact (congrArg Fin.val (run_frame hu CleanRAMPreparedFrame.spill_base_preserved)).trans h31v

#print axioms actual_tail_runs
end AssemblyP1.CleanRAMNearTail
