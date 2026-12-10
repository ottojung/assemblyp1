import AssemblyP1.CleanRAMNearPrepare
import AssemblyP1.CleanRAMLocalItemsSource

/-! Concrete near-candidate evaluation from supplied substring class
IDs, representative IDs and AC state stream. The actual fixed program
builds the item records and anchor flag, zeroes and aggregates the
histogram, exports both pair arrays, sets up the descriptor, filters
and updates the persistent winner. No prepared score data are assumed.
Constructing the class and representative IDs, AC rows and state stream
still requires their earlier operational stages. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearPreparedCandidate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMNearPrepareSetup CleanRAMNearPrepare CleanRAMNearRegion
open CleanRAMLocalHistogram CleanCandidateHistogram CleanCandidateLocalScore
open CleanRAMLocalItemsSource
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanRAMCopy (Outside)
open CleanRAMNearWinner CleanRAMPlacement
open CleanRAMSelection CleanCappedScore CleanNearLengthScan CleanNearIndex
open CleanConcreteComposition CleanReadDictionary CleanDictionaryMatcher
open CleanFixedTrie CleanLocalFilter CleanNearEvaluation CleanNearRuntime
open ResearchQuestions

def config (n L base logs : ℕ) (D : DNAGenome) : Config :=
  let I := indexer minStart L D
  ⟨L,D.len,itemBase base L,I.capacity,I.representatives.length,repIDBase base L,
    cellBase base L,base,logs,n,spillBase base L⟩

theorem config_layout (n L t base logs : ℕ) (D : DNAGenome)
    (x : Fin (n/3) → DNARead L) (hnear : D∈nearList L n t x) :
    Layout (config n L base logs D) := by
  have hheight := nearList_cap L n t x D hnear
  have hdpos := D.len_pos
  have hhalf := CleanLinearRuntime.nearRmax_le_half L n t
  have hK := indexer_cap minStart L D
  have hR := indexer_rep_length minStart L D
  exact ⟨rfl,rfl,rfl,rfl,by change D.len≤2*L; omega,
    by change (indexer minStart L D).capacity≤5*L; omega,
    by change (indexer minStart L D).representatives.length≤2*L; omega⟩

theorem winner_frame {w : ℕ} (s u : State w) (dst C : ℕ)
    (a : Option (DNAGenome×ℤ)) (ha : WinnerAt s dst a)
    (hC : ∀ E z,a=some (E,z) → E.len≤C)
    (hreg : ∀ r : Reg,r=24 ∨ r=25 ∨ r=26 ∨ r=27 → u.get r=s.get r)
    (hmem : ∀ i<C,u.mem (encode w (dst+i))=s.mem (encode w (dst+i))) :
    WinnerAt u dst a := by
  refine ⟨?_,?_⟩
  · exact (candidate_frame s u 26 25 24 27
      (congrArg Fin.val (hreg 26 (by simp))) (congrArg Fin.val (hreg 25 (by simp)))
      (congrArg Fin.val (hreg 24 (by simp))) (congrArg Fin.val (hreg 27 (by simp)))).trans ha.1
  · intro E z he i
    rw [hmem _ (by have := hC E z he; have := i.isLt; omega)]
    exact ha.2 E z he i

/-- The complete histogram and pair preparation plus the score tail,
from actual source items and a computed anchor flag. -/
theorem prepared_candidate_runs {n L t cap : ℕ}
    (s : State (width n L)) (base logBase aid : ℕ)
    (D : DNAGenome) (a : Option (DNAGenome×ℤ))
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hcap : cap≤n+L) (hh : D.len≤cap)
    (hnear : D∈nearList L n t x)
    (hspace : prepEnd base L<2^width n L)
    (hlogs : logBase+max 2 cap+1≤base)
    (haC : ∀ E v,a=some (E,v) → E.len≤2*L)
    (hD : ReadAt s base D.sym) (ha : WinnerAt s (winnerBase base L) a)
    (hc : ConfigAt s (config n L base logBase D)) :
    let I := indexer minStart L D
    let M := fromDictionary (build (sampleRecords x y z))
    let xs := items D L I.capacity I.ids M
    let ps := pairs I.capacity (localCells D L I.capacity I.ids M)
    let anchor := decide (L≤D.len) && hasAnchor M D L aid
    ItemsAt s (itemBase base L) xs →
    IDsAt s (repIDBase base L) I.representatives →
    LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::ps.map Prod.snd) →
    regVal s 23=(if anchor then 1 else 0) →
    ∃ u k,Runs evaluateCode s u k ∧ k≤1055*L ∧
      WinnerAt u (winnerBase base L)
        (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
          (tableLookup n L cap)) a D) ∧
      (∀ b : Word (width n L),Outside b (cellBase base L) (5*I.capacity) →
        Outside b (pairsBase base L) (2*I.capacity) →
        Outside b (repsBase base L) (2*I.representatives.length) →
        Outside b (spillBase base L) 9 → Outside b (winnerBase base L) (2*L) →
        u.mem b=s.mem b) ∧ u.bits=s.bits ∧ regVal u 31=spillBase base L := by
  dsimp only
  intro hi hr hl hanchor
  let I := indexer minStart L D
  let M := fromDictionary (build (sampleRecords x y z))
  let xs := items D L I.capacity I.ids M
  let cells := localCells D L I.capacity I.ids M
  let ps := pairs I.capacity cells
  let rs := I.representatives
  let anchor := decide (L≤D.len) && hasAnchor M D L aid
  let c := config n L base logBase D
  have hLayout : Layout c := config_layout n L t base logBase D x hnear
  have hheight : D.len≤2*L := hLayout.h
  have hK : I.capacity≤5*L := hLayout.K
  have hR : rs.length≤2*L := hLayout.R
  have hlen : xs.length=D.len := items_length D L I.capacity I.ids M (by omega)
  have hvalid : IndexValid L D I := indexer_valid minStart minStart_valid
    CleanSuffixRedirectMembership.suffixValid L D hL (nearList_length_gt L n t x D hnear).le
  have hrepids : ∀ i∈rs,i<I.capacity := by
    intro i him
    obtain ⟨r,he,_⟩ := (hvalid.2 i).mp him
    rw [←he]
    exact (I.ids r).isLt
  obtain ⟨v,kv,hv,hkv,hcv,hpv,hrv,hregs,hframe,hbits⟩ :=
    prepare_runs s c xs rs hc hLayout hL hspace hlen rfl
      (fun e he=>item_id_bound D L I.capacity I.ids M e he) hrepids hi hr
  change kv≤600*L at hkv
  change ConfigAt v c at hcv
  change FlatMem v (pairsBase base L) ps at hpv
  change FlatMem v (repsBase base L) (representativePairs cells rs) at hrv
  change (∀ b : Word (width n L),Outside b (cellBase base L) (5*I.capacity) →
    Outside b (pairsBase base L) (2*I.capacity) →
    Outside b (repsBase base L) (2*rs.length) → v.mem b=s.mem b) at hframe
  have hend : base+57*L+64<2^width n L := by
    unfold prepEnd repIDBase cellBase itemBase endAddr spillBase at hspace
    omega
  have hbase : endAddr base L<2^width n L := by unfold endAddr spillBase; omega
  have hsmall : 8<2^width n L := by omega
  have hbefore (j : ℕ) (hj : j<repsBase base L) :
      v.mem (encode _ j)=s.mem (encode _ j) := by
    have hf : j<2^width n L := by unfold repsBase at hj; omega
    apply hframe
    · unfold Outside cellBase itemBase endAddr spillBase
      rw [encode_exact _ _ hf]
      unfold repsBase at hj
      omega
    · unfold Outside pairsBase
      rw [encode_exact _ _ hf]
      unfold repsBase at hj
      omega
    · unfold Outside
      rw [encode_exact _ _ hf]
      exact Or.inl hj
  have hDv : ReadAt v base D.sym := by
    intro i
    rw [hbefore _ (by have := i.isLt; unfold repsBase; omega)]
    exact hD i
  have hav : WinnerAt v (winnerBase base L) a := by
    apply winner_frame s v _ (2*L) a ha haC
    · intro r h
      apply hregs
      rcases h with rfl|rfl|rfl|rfl <;> decide
    · intro i him
      apply hbefore
      unfold winnerBase repsBase
      omega
  obtain ⟨q,hq,hqt,hqm,hqb⟩ := tail_setup_runs v c hcv hsmall
    (by change pairsBase base L<2^width n L; unfold pairsBase; omega)
  have hDq : ReadAt q base D.sym := by intro i; rw [hqm]; exact hDv i
  have haq : WinnerAt q (winnerBase base L) a := by
    apply winner_frame v q _ (2*L) a hav haC
    · intro r he
      apply run_frame hq
      apply tail_preserves r
      exact Or.inr he
    · intro i _; rw [hqm]
  have hpq : FlatMem q (pairsBase base L) ps := flat_frame v q _ _ hpv (fun _ _=>congrFun hqm _)
  have hrq : FlatMem q (repsBase base L) (representativePairs cells rs) :=
    flat_frame v q _ _ hrv (fun _ _=>congrFun hqm _)
  have hlq : LogMem (n:=n) (L:=L) (cap:=cap) q logBase (D.len::2::ps.map Prod.snd) := by
    intro j hj
    have hjcap : j ≤ max 2 cap := by
      simp only [List.mem_cons,List.mem_map] at hj
      rcases hj with e|e|⟨p,hp,e⟩
      · subst j; omega
      · subst j; omega
      · subst j
        obtain ⟨_,_,_,_,hx⟩ := CleanRAMNearLayout.source_bounds L n t x y z D hL hnear
        have h := hx p hp
        omega
    rw [hqm,hbefore _ (by unfold repsBase; omega)]
    exact hl j hj
  have haq23 : regVal q 23=(if anchor then 1 else 0) :=
    (congrArg Fin.val (run_frame hq (tail_preserves 23 (by simp)))).trans
      ((congrArg Fin.val (hregs 23 (by decide))).trans hanchor)
  have hq31 : regVal q 31=spillBase base L := hqt.spill
  have hq0 : regVal q 0=ps.length := hqt.K.trans (CleanNearRuntime.pairs_length _ _).symm
  have hq20 : regVal q 20=(representativePairs cells rs).length :=
    hqt.R.trans (CleanNearRuntime.reps_length _ _).symm
  obtain ⟨u,ku,hu,huA,huF,huB,hu31,hku⟩ :=
    CleanRAMNearTail.actual_tail_runs q base logBase aid D a x y z hL hn hcap hh hnear
      hbase hlogs haC hDq haq hq31 hrq hpq hlq haq23 hq0 hqt.pairs hqt.logs
      hqt.holdout hqt.height hqt.base hqt.winner hq20 hqt.training hqt.reps
  refine ⟨u,1+kv+(1+37+ku),Runs.seq hv (Runs.seq hq hu),by omega,huA,?_,?_,hu31⟩
  · intro b h1 h2 h3 h4 h5
    exact (huF b h4 h5).trans ((congrFun hqm b).trans (hframe b h1 h2 h3))
  · exact huB.trans (hqb.trans hbits)

def candidateCode : Code := .seq CleanRAMLocalItems.code evaluateCode

theorem items_preserves (r : Reg) (hr : r∈controlRegs) (h23 : r≠23) :
    preserves r CleanRAMLocalItems.code := by
  simp only [controlRegs,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [CleanRAMLocalItems.code,CleanRAMLocalItems.body,CleanRAMLocalItems.headInstrs,
      CleanRAMLocalItems.hitCode,CleanRAMLocalItems.advance,CleanRAMCopy.code,
      CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block,preserves,preservesInstr,
      CleanRAMNumeric.Arith.instr]

theorem config_frame_items {w : ℕ} (s u : State w) (c : Config) (hc : ConfigAt s c)
    (hf : ∀ r∈controlRegs,r≠23 → u.get r=s.get r) : ConfigAt u c := by
  have he (r : Reg) (hm : r∈controlRegs) (h23 : r≠23) : regVal u r=regVal s r :=
    congrArg Fin.val (hf r hm h23)
  exact ⟨(he 7 (by decide) (by decide)).trans hc.L,
    (he 8 (by decide) (by decide)).trans hc.h,
    (he 9 (by decide) (by decide)).trans hc.items,
    (he 19 (by decide) (by decide)).trans hc.K,
    (he 20 (by decide) (by decide)).trans hc.R,
    (he 21 (by decide) (by decide)).trans hc.repIDs,
    (he 22 (by decide) (by decide)).trans hc.cells,
    (he 28 (by decide) (by decide)).trans hc.base,
    (he 29 (by decide) (by decide)).trans hc.logs,
    (he 30 (by decide) (by decide)).trans hc.n,
    (he 31 (by decide) (by decide)).trans hc.spill⟩

/-- From actual local class IDs and AC state IDs, the entire prepared
candidate evaluator is now a fixed RAM program. All previously assumed
intermediate score data are written by the program. -/
theorem candidate_runs {n L t cap : ℕ}
    (s : State (width n L)) (base logBase aid classPtr statePtr termBase : ℕ)
    (D : DNAGenome) (a : Option (DNAGenome×ℤ))
    (x y : Fin (n/3) → DNARead L) (z : Fin (n-2*(n/3)) → DNARead L)
    (hL : 2≤L) (hn : L≤n) (hcap : cap≤n+L) (hh : D.len≤cap)
    (hnear : D∈nearList L n t x)
    (hspace : prepEnd base L<2^width n L)
    (hlogs : logBase+max 2 cap+1≤base)
    (haC : ∀ E v,a=some (E,v) → E.len≤2*L)
    (hD : ReadAt s base D.sym) (ha : WinnerAt s (winnerBase base L) a)
    (hc : ConfigAt s (config n L base logBase D)) :
    let I := indexer minStart L D
    let M := fromDictionary (build (sampleRecords x y z))
    let ps := pairs I.capacity (localCells D L I.capacity I.ids M)
    CleanRAMLocalItems.Ready s classPtr statePtr (itemBase base L) D.len termBase aid false →
    classPtr+D.len<2^width n L →
    statePtr+D.len<2^width n L →
    termBase+4*M.terminal.size<2^width n L →
    (classPtr+D.len ≤ itemBase base L ∨ itemBase base L+5*D.len ≤ classPtr) →
    (statePtr+D.len ≤ itemBase base L ∨ itemBase base L+5*D.len ≤ statePtr) →
    (termBase+4*M.terminal.size ≤ itemBase base L ∨ itemBase base L+5*D.len ≤ termBase) →
    IDsAt s classPtr (List.ofFn (fun r => (I.ids r).val)) →
    IDsAt s statePtr (stateList M D L) →
    CleanRAMLocalItems.TerminalsAt s termBase M.terminal →
    IDsAt s (repIDBase base L) I.representatives →
    LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::ps.map Prod.snd) →
    ∃ u k,Runs candidateCode s u k ∧ k≤1227*L ∧
      WinnerAt u (winnerBase base L)
        (CleanStreamSelection.step (candidateScore (indexer minStart) M aid n L
          (tableLookup n L cap)) a D) ∧
      (∀ b : Word (width n L),Outside b (itemBase base L) (5*D.len) →
        Outside b (cellBase base L) (5*I.capacity) →
        Outside b (pairsBase base L) (2*I.capacity) →
        Outside b (repsBase base L) (2*I.representatives.length) →
        Outside b (spillBase base L) 9 → Outside b (winnerBase base L) (2*L) →
        u.mem b=s.mem b) ∧ u.bits=s.bits ∧ regVal u 31=spillBase base L := by
  dsimp only
  intro hready hcp hsp htb hcsep hssep htsep hclass hstates hterm hrep hlog
  let I := indexer minStart L D
  let M := fromDictionary (build (sampleRecords x y z))
  let ps := pairs I.capacity (localCells D L I.capacity I.ids M)
  let c := config n L base logBase D
  have hLayout := config_layout n L t base logBase D x hnear
  have hH : D.len≤2*L := hLayout.h
  have hR : I.representatives.length≤2*L := hLayout.R
  have hend : base+57*L+64<2^width n L := by
    unfold prepEnd repIDBase cellBase itemBase endAddr spillBase at hspace
    omega
  have hitEnd : itemBase base L+5*D.len<2^width n L := by
    unfold itemBase endAddr spillBase
    omega
  obtain ⟨v,kv,hv,hkv,hvi,hanchor,hvf,hvb⟩ :=
    actual_items_runs s classPtr statePtr (itemBase base L) termBase aid D x y z hL hn hnear
      hready hcp hsp hitEnd htb hcsep hssep htsep hclass hstates hterm
  have hregs (r : Reg) (hr : r∈controlRegs) (h23 : r≠23) : v.get r=s.get r :=
    run_frame hv (items_preserves r hr h23)
  have hcv : ConfigAt v c := config_frame_items s v c hc hregs
  have hbefore (j : ℕ) (hj : j < itemBase base L) :
      v.mem (encode _ j)=s.mem (encode _ j) := by
    apply hvf
    unfold Outside
    rw [encode_exact _ _ (by omega)]
    exact Or.inl hj
  have hDv : ReadAt v base D.sym := by
    intro i
    rw [hbefore _ (by have := i.isLt; unfold itemBase endAddr spillBase; omega)]
    exact hD i
  have hav : WinnerAt v (winnerBase base L) a := by
    apply winner_frame s v _ (2*L) a ha haC
    · intro r he
      rcases he with rfl|rfl|rfl|rfl <;> exact hregs _ (by decide) (by decide)
    · intro i hi
      apply hbefore
      unfold winnerBase itemBase endAddr spillBase
      omega
  have hrepv : IDsAt v (repIDBase base L) I.representatives := by
    intro i hi
    have had : repIDBase base L+i<2^width n L := by
      unfold repIDBase cellBase itemBase endAddr spillBase
      omega
    rw [hvf _ (by unfold Outside; rw [encode_exact _ _ had]; unfold repIDBase cellBase; omega)]
    exact hrep i hi
  have hlogv : LogMem (n:=n) (L:=L) (cap:=cap) v logBase (D.len::2::ps.map Prod.snd) := by
    intro j hj
    have hjcap : j ≤ max 2 cap := by
      simp only [List.mem_cons,List.mem_map] at hj
      rcases hj with e|e|⟨p,hp,e⟩
      · subst j; omega
      · subst j; omega
      · subst j
        obtain ⟨_,_,_,_,hx⟩ := CleanRAMNearLayout.source_bounds L n t x y z D hL hnear
        have h := hx p hp
        omega
    rw [hbefore _ (by unfold itemBase endAddr spillBase; omega)]
    exact hlog j hj
  obtain ⟨u,ku,hu,hku,hua,huf,hub,hu31⟩ :=
    prepared_candidate_runs v base logBase aid D a x y z hL hn hcap hh hnear hspace hlogs
      haC hDv hav hcv hvi hrepv hlogv hanchor
  refine ⟨u,1+kv+ku,Runs.seq hv hu,by omega,hua,?_,hub.trans hvb,hu31⟩
  intro b h1 h2 h3 h4 h5 h6
  exact (huf b h2 h3 h4 h5 h6).trans (hvf b h1)

#print axioms candidate_runs
#print axioms prepared_candidate_runs
end AssemblyP1.CleanRAMNearPreparedCandidate
