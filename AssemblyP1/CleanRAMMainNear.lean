import AssemblyP1.CleanRAMMainPrepared
import AssemblyP1.CleanRAMOuterNearInit

/-! Actual anchor lookup, shared near header and guarded near scan.
The earlier large descriptor, selected vector, graph and log table
are frozen throughout. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMainNear
open ResearchQuestions CleanExplicitOutput CleanCircularMatcher
open CleanRAMMainPrepared CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMOuterLayout CleanRAMNearCandidateInit CleanRAMNearCandidateData
open CleanRAMNearCandidatePrep CleanRAMNearIndexLayout CleanRAMNearRegion CleanRAMNearInvariant
open CleanRAMNearFramed CleanRAMNearWinner CleanRAMPlacement
open CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMStreamRows CleanRAMLocalItems
open CleanDictionaryMatcher CleanFixedTrie CleanNearLengthScan CleanNearIndex CleanConcreteComposition
open CleanSharedLogScan CleanLinearRuntime CleanCappedScore
variable {n L : ℕ}

def nearResult (r : Input n L) (confidence aid : ℕ) : Option (DNAGenome×ℤ) :=
  CleanNearLengthScan.run (indexer minStart) L n confidence (first r)
    (fromDictionary (dict r)) aid (tableLookup n L (cap r confidence))

def code : Code := .seq CleanRAMAnchor.code
  (.seq CleanRAMOuterNearInit.code (CleanRAMNearDriver.code CleanRAMNearCandidateEval.code))

set_option maxHeartbeats 2000000 in
theorem near_runs (s : State (width n L)) (r : Input n L) (confidence alloc out : ℕ)
    (S : Finset ℕ) (old : Inc) (hp : Prepared s r confidence alloc out S old)
    (hL : 2≤L) (hn : 64*L≤n) (ht : confidence≤n+5) :
    ∃ t k anchor,Runs code s t k ∧ k≤258700*n*L+230 ∧
      lookup (dict r).root (readWord (first r ⟨0,by omega⟩))=some anchor ∧
      WinnerAt t (winnerBase (nearBase n L) L) (nearResult r confidence anchor.id) ∧
      (∀ D z,nearResult r confidence anchor.id=some (D,z) → D.len≤2*L) ∧
      Frozen s t (nearBase n L) := by
  let base := nearBase n L
  let row := rowBase n L alloc
  let term := termBase n L alloc
  let logs := descriptor n L+16
  let M := fromDictionary (dict r)
  have hf := limit_fit n L hL hn
  have hwork : workEnd base L<2^width n L := by rw [(range_values base L).2.2.2]; exact hf
  have hb : 32≤base := by unfold base nearBase; omega
  have hNL : n≤n*L := by nlinarith
  have hLL : L≤n*L := by nlinarith
  have hdesc : descriptor n L+16+n+L+3≤header base := by unfold descriptor base nearBase header; omega
  have hhead : header base<2^width n L := by unfold limit at hf; dsimp [base]; unfold header; omega
  have hcap : cap r confidence≤n+L :=
    CleanRAMPreparedLarge.shared_le n confidence (arcs r) (inf r).isRep (accepted r) (by omega)
  have hmax : L+nearRmax L n confidence≤cap r confidence := nearCap_le _ _ _ _
  obtain ⟨hms,hts⟩ := matcher_sizes r
  have hr : row+5*M.rows.size≤header base := by
    have ha := hp.allocHi
    change M.rows.size≤CleanRAMMatcherShifted.capacity n L at hms
    unfold row rowBase
    omega
  have hterm : term+4*M.terminal.size≤header base := by
    have ha := hp.allocHi
    change M.terminal.size≤CleanRAMMatcherShifted.capacity n L at hts
    unfold term termBase
    omega
  have hlogs : logs+max 2 (cap r confidence)+1≤header base := by unfold logs; omega
  have halloc := hp.allocLo
  have halloc' := hp.allocHi
  obtain ⟨a,j,anchor,ha,hj,hanchor,ha6,ham,hab⟩ :=
    CleanRAMAnchor.anchor_runs s confidence (n*L+33) alloc (first r) (second r) (third r) S hL hn
      hp.header hp.dictFields (dict_lower s r alloc S hp.dictionary) (by omega) (by omega)
      (by simpa using first_read s r hp.input ⟨0,by omega⟩)
  have hah : CleanRAMOuterHeader.Header a n L confidence :=
    ⟨by intro i; rw [ham]; exact hp.header.dims i,by intro i; rw [ham]; exact hp.header.layout i⟩
  have had : ValuesAt a 0 4 [n*L+33,alloc,(dict r).next] := by intro i; rw [ham]; exact hp.dictFields i
  obtain ⟨b,hbr,hb13,hb20,hb21,hb22,hb11,hbs,hbw,hbf,hbb⟩ :=
    CleanRAMOuterNearInit.init_runs a confidence (n*L+33) alloc (dict r).next anchor.id hL hn ht hah had halloc' ha6
  have hframe (i : ℕ) (hi : i<header base) : b.mem (encode _ i)=s.mem (encode _ i) := by
    rw [hbf _ (by rw [encode_exact _ _ (by omega)]; exact hi),ham]
  have hI : Invariant (cap:=cap r confidence) base row term logs anchor.id M b none := by
    refine ⟨hb20,hbs,?_,?_,?_,hbw,?_⟩
    · apply rows_frame s b row M hp.matcher
      intro i hi
      exact hframe _ (by omega)
    · apply terminals_frame s b term M.terminal hp.terminal
      intro i hi
      exact hframe _ (by omega)
    · intro j hj
      rw [hframe _ (by omega)]
      exact hp.logs j hj
    · intro D z h; exact nomatch h
  have hread : ∀ i,ReadAt b (32+i.val*L) (first r i) := by
    intro i q
    have hi := CleanRAMInput.row_bound (L:=L) (Fin.castLE (by omega : n/3≤n) i) 32
    have hq := q.isLt
    change 32+i.val*L+L≤32+n*L at hi
    rw [hframe _ (by unfold descriptor at hdesc; omega)]
    exact first_read s r hp.input i q
  have hinput : 32+(n/3)*L≤header base := by
    have hm := Nat.mul_le_mul_right L (show n/3≤n by omega)
    unfold descriptor at hdesc
    omega
  obtain ⟨t,k,htRun,hInv,hk⟩ :=
    CleanRAMNearFramed.near_runs (n:=n) (L:=L) (t:=confidence) (cap:=cap r confidence)
      b base row term logs anchor.id 32 (first r) (second r) (third r) none
      hL (by omega) ht hcap hmax hb hwork (ha6 ▸ (a.get 6).isLt) hinput hb13 hb21 hb22 hb11
      hread hr hterm hlogs hI
  have hwin : WinnerAt t (winnerBase base L) (nearResult r confidence anchor.id) := hInv.1.winner
  have hbound : ∀ D z,nearResult r confidence anchor.id=some (D,z) → D.len≤2*L := hInv.1.bounded
  have hk' : k≤258674*(n*L)+45 := by simpa only [Nat.mul_assoc] using hk
  have hcost : 1+j+(1+127+k)≤258700*n*L+230 := by
    rw [Nat.mul_assoc]
    omega
  refine ⟨t,1+j+(1+127+k),anchor,Runs.seq ha (Runs.seq hbr htRun),hcost,hanchor,hwin,hbound,?_⟩
  exact ⟨fun x hx=>(hInv.2.1 x hx).trans ((hbf x hx).trans (congrFun ham x)),hInv.2.2.trans (hbb.trans hab)⟩

#print axioms near_runs
end AssemblyP1.CleanRAMMainNear
