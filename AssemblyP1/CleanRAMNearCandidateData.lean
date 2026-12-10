import AssemblyP1.CleanRAMNearCandidateReturn

/-! Execute index, matcher and representative copy as one fixed program.
It preserves the header, source DNA, winner, and shared tables. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearCandidateData
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement CleanRAMNearIndexLayout
open CleanRAMNearPrepare CleanRAMNearRegion CleanRAMNearMatch
open CleanRAMStreamRows CleanRAMLocalItemsSource
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanCircularMatcher CleanDictionaryMatcher CleanNearIndex CleanConcreteComposition ResearchQuestions
variable {w : ℕ}

def code : Code := .seq CleanRAMNearIndexFull.code
  (.seq CleanRAMNearHeaderRead.matchCode (.seq CleanRAMNearMatch.code CleanRAMNearRepCopy.code))

theorem rows_frame (s t : State w) (row : ℕ) (m : Matcher)
    (hm : RowsLay s.mem row m.rows.size m.rows)
    (hf : ∀ j<5*m.rows.size,t.mem (addr (row+j))=s.mem (addr (row+j))) :
    RowsLay t.mem row m.rows.size m.rows := by
  refine ⟨hm.1,hm.2.1,?_,?_,hm.2.2.2.2⟩
  · intro i hi
    rw [hf _ (by omega)]
    exact hm.2.2.1 i hi
  · intro i hi a
    have ha := a.isLt
    rw [show row+5*i+1+a.val=row+(5*i+1+a.val) by omega,hf _ (by omega)]
    simpa [Nat.add_assoc] using hm.2.2.2.1 i hi a

theorem range_values (base L : ℕ) :
    repIDBase base L=base+55*L+64 ∧ indexBase base L=base+57*L+64 ∧
    streamBase base L=base+163*L+96 ∧ workEnd base L=base+166*L+96 := by
  simp only [repIDBase,cellBase,itemBase,endAddr,spillBase,indexBase,prepEnd,streamBase,indexLimit,workEnd]
  omega

theorem data_runs (s : State w) (base L row : ℕ) (D : DNAGenome) (m : Matcher)
    (hL : 1≤L) (hG : L≤D.len) (hh : D.len≤2*L)
    (hb : 32≤base) (hf : workEnd base L<2^w)
    (h20 : regVal s 20=base) (h21 : regVal s 21=indexBase base L)
    (h22 : regVal s 22=D.len) (h23 : regVal s 23=L) (h31 : regVal s 31=base)
    (hLmem : s.mem (encode w (base-29))=encode w L)
    (hrowmem : s.mem (encode w (base-12))=encode w row)
    (hrows : RowsLay s.mem row m.rows.size m.rows)
    (hrow : row+5*m.rows.size≤base)
    (hD : ReadAt s base D.sym) :
    let I := indexer minStart L D
    ∃ t k ep rp,Runs code s t k ∧ k≤2827*D.len+102*L+777 ∧
      Exit t base L D.len ep rp I.capacity I.representatives.length ∧
      indexBase base L≤ ep ∧ ep+D.len≤ indexLimit base L ∧
      IDsAt t ep (List.ofFn fun r=>(I.ids r).val) ∧
      IDsAt t (streamBase base L+(L-1)) (stateList m D L) ∧
      IDsAt t (repIDBase base L) I.representatives ∧
      (∀ x,Outside x (repIDBase base L) (workEnd base L-repIDBase base L) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let I := indexer minStart L D
  obtain ⟨hrep,hidx,hstr,hend⟩ := range_values base L
  have hstream : streamBase base L=indexLimit base L := rfl
  have hind := indexer_rep_length minStart L D
  change I.representatives.length≤D.len at hind
  obtain ⟨u,j,ep,rp,hu,hj,hu25,hu27,hu28,hu30,hu31,hu18,hep,hepe,hrp,hrpe,hue,hur,hut,huf,hub⟩ :=
    CleanRAMNearIndexLayout.index_runs s D base L hL hG hh h20 h21 h22 h23 h31 hf hD
  have hbefore (a : ℕ) (ha : a< indexBase base L) : u.mem (encode w a)=s.mem (encode w a) :=
    huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)
  obtain ⟨v,hv,hvr,hvm,hvb⟩ := CleanRAMNearHeaderRead.match_fields_runs u base L row ep rp I.capacity I.representatives.length D.len
    hb (by omega) hu31 hu25 hu27 hu28 hu30 hu18
    (by rw [hbefore _ (by omega),hLmem])
    (by rw [hbefore _ (by omega),hrowmem]) (by omega) (by omega)
  have hvrows : RowsLay v.mem row m.rows.size m.rows := by
    apply rows_frame s v row m hrows
    intro i hi
    rw [hvm]; exact hbefore _ (by omega)
  obtain ⟨z,k,hz,hk,hzr,hzs,hzf,hzb⟩ := match_runs v D L base row ep rp I.capacity I.representatives.length m hL hG hh
    hvr hvrows hrow hf (by intro i hi; rw [hvm]; exact hut i hi)
  have hzu (a : ℕ) (ha : a< streamBase base L) : z.mem (encode w a)=u.mem (encode w a) := by
    rw [hzf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),hvm]
  have hzrIDs : IDsAt z rp I.representatives := by
    intro i hi
    rw [hzu _ (by unfold streamBase; omega)]
    exact hur i hi
  obtain ⟨t,ht,htr,htri,htf,htb⟩ :=
    CleanRAMNearRepCopy.copy_runs z base L D.len ep rp I.capacity I.representatives hzr hL (by omega)
      hrp (by omega) hf hzrIDs
  refine ⟨t,1+j+(1+17+(1+k+(12*I.representatives.length+21))),ep,rp,
    Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),by omega,htr,hep,hepe,?_,?_,htri,?_,htb.trans (hzb.trans (hvb.trans hub))⟩
  · intro i hi
    have hi' : i<D.len := by simpa using hi
    rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega),
      hzu _ (by omega)]
    exact hue i hi
  · intro i hi
    have hi' : i<D.len := by rwa [stateList_length m D L (by omega)] at hi
    rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
    exact hzs i hi
  · intro x hx
    unfold Outside at hx
    have hlo : repIDBase base L≤ workEnd base L := by omega
    rw [htf _ (by unfold Outside; omega),hzf _ (by unfold Outside; omega),hvm,
      huf _ (by unfold Outside; omega)]

#print axioms data_runs
end AssemblyP1.CleanRAMNearCandidateData
