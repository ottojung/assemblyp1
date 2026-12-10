import AssemblyP1.CleanRAMNearScoreReturn

/-! A complete candidate call: raw candidate DNA to the persistent
source-score winner, with the placement registers restored. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCandidateEval
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMNearCandidateInit CleanRAMNearCandidateReturn
open CleanRAMNearCandidateData CleanRAMNearIndexLayout CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMNearCandidatePrep CleanRAMNearPreparedCandidate
open CleanRAMStreamRows CleanRAMLocalItemsSource
open CleanRAMSparseAccum (LogMem)
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanRAMNearWinner CleanRAMSelection
open CleanNearIndex CleanNearLengthScan CleanConcreteComposition CleanDictionaryMatcher
open CleanFixedTrie CleanReadDictionary CleanCappedScore CleanCandidateLocalScore CleanNearRuntime
open ResearchQuestions
variable {w : ℕ}

def code : Code := .seq CleanRAMNearCandidatePrep.code
  (.seq candidateCode CleanRAMNearCandidateReturn.code)

open CleanRAMNearCallFrame CleanRAMNearScoreReturn

set_option maxHeartbeats 6000000 in
theorem eval_runs {n L t cap : ℕ}
    (s : State (width n L)) (base row term logs aid : ℕ)
    (D : DNAGenome) (a : Option (DNAGenome×ℤ))
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hc : cap≤n+L)
    (hh : D.len≤cap) (hnear : D∈nearList L n t x)
    (hb : 32≤base) (hf : workEnd base L<2^width n L)
    (h11 : regVal s 11=base) (h13 : regVal s 13=L) (h14 : regVal s 14=D.len)
    (h20 : regVal s 20=n) (hshared : SharedAt s base row term logs aid)
    (haFit : aid+1<2^width n L)
    (hD : ReadAt s base D.sym) (ha : WinnerAt s (winnerBase base L) a)
    (haC : ∀ E v,a=some (E,v) → E.len≤2*L) :
    let M := fromDictionary (build (sampleRecords x y z))
    RowsLay s.mem row M.rows.size M.rows →
    CleanRAMLocalItems.TerminalsAt s term M.terminal →
    row+5*M.rows.size≤ header base →
    term+4*M.terminal.size≤ header base →
    logs+max 2 cap+1≤ header base →
    (∀ j ≤ max 2 cap,s.mem (encode _ (logs+j))=encode _ (tableLookup n L cap j)) →
    ∃ u k,Runs code s u k ∧ k≤8000*L ∧
      WinnerAt u (winnerBase base L)
        (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
          (tableLookup n L cap)) a D) ∧
      (∀ r∈controllers,u.get r=s.get r) ∧
      CallFrame s u base L ∧ u.bits=s.bits := by
  dsimp only
  intro hrows hterms hrow hterm hlogs hlog
  let M := fromDictionary (build (sampleRecords x y z))
  let I := indexer minStart L D
  let ps := pairs I.capacity (localCells D L I.capacity I.ids M)
  have hLayout := config_layout n L t base logs D x hnear
  have hH : D.len≤2*L := hLayout.h
  have hK : I.capacity≤5*L := hLayout.K
  have hR : I.representatives.length≤2*L := hLayout.R
  have hG : L≤D.len := (nearList_length_gt L n t x D hnear).le
  obtain ⟨hrep,hidx,hstream,hend⟩ := range_values base L
  have hstr : streamBase base L=indexLimit base L := rfl
  have hhead : header base=base-32 := rfl
  have hsp : spillBase base L=base+20*L := rfl
  have hwin : winnerBase base L=base+2*L := rfl
  have hprep : prepEnd base L=base+57*L+64 := by unfold prepEnd repIDBase cellBase itemBase endAddr spillBase; omega
  have hitem : itemBase base L=base+20*L+64 := rfl
  have hcell : cellBase base L=base+30*L+64 := by unfold cellBase itemBase endAddr spillBase; omega
  have hpair : pairsBase base L=base+8*L := rfl
  have hrepPair : repsBase base L=base+4*L := rfl
  obtain ⟨v,j,ep,hv,hj,hvc,hvr,hvw,hep,hepe,hve,hvs,hvrep,hvsaved,hvret,hvf,hvb⟩ :=
    prep_runs s base L row term logs aid n D M (by omega) hG hH hb hf h11 h13 h14 h20
      hshared hrows hrow (by omega) (by omega) haFit hD
  have hbefore (q : ℕ) (hq : q< header base ∨ base≤q ∧ q< base+4*L) :=
    prep_before s v base L q hb hL hf hvf hq
  have hvD : ReadAt v base D.sym := by
    intro i
    have hi := i.isLt
    exact (hbefore (base+i.val) (Or.inr (by omega))).trans (hD i)
  have hva : WinnerAt v (winnerBase base L) a := by
    apply winner_frame s v _ (2*L) a ha haC hvw
    intro i hi
    exact hbefore _ (Or.inr (by omega))
  have hvterm : CleanRAMLocalItems.TerminalsAt v term M.terminal := by
    apply CleanRAMLocalItems.terminals_frame s v _ _ hterms
    intro i hi
    exact hbefore _ (Or.inl (by omega))
  have hvlog : LogMem (n:=n) (L:=L) (cap:=cap) v logs (D.len::2::ps.map Prod.snd) := by
    intro i hi
    have hfit : i ≤ max 2 cap := by
      simp only [List.mem_cons,List.mem_map] at hi
      rcases hi with he|he|⟨p,hp,he⟩
      · subst i; omega
      · subst i; omega
      · subst i
        obtain ⟨_,_,_,_,hx⟩ := CleanRAMNearLayout.source_bounds L n t x y z D hL hnear
        have h := hx p hp
        omega
    exact (hbefore _ (Or.inl (by omega))).trans (hlog i hfit)
  obtain ⟨q,k,hq,hk,hqa,hqf,hqb,hq31⟩ :=
    candidate_runs v base logs aid ep (streamBase base L+(L-1)) term D a x y z
      hL hn hc hh hnear (by omega) (by omega) haC hvD hva hvc hvr
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) hve hvs hvterm hvrep hvlog
  obtain ⟨u,hu,huw,hur,hum,hub⟩ := return_frame_runs s v q base L D.len I.capacity
    I.representatives.length _ hb hL hf hH hK hR hvf hvsaved hvret hq31 hqa hqf
  exact ⟨u,1+j+(1+k+121),Runs.seq hv (Runs.seq hq hu),by omega,
    huw,hur,hum,hub.trans (hqb.trans hvb)⟩

#print axioms eval_runs
end AssemblyP1.CleanRAMNearCandidateEval
