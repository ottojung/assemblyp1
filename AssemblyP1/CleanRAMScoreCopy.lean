import AssemblyP1.CleanRAMScoreFlag
import AssemblyP1.CleanRAMSpill

/-! Score and persist a near winner, saving only the two copy pointers
that are clobbered by scoring. All spill accesses and dispatches are
charged. The spill cells must be disjoint from the score inputs and
candidate and winner buffers. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMScoreCopy
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSelection CleanRAMScoreFlag CleanRAMSpill
open CleanSparseCoverageScore CleanCappedScore CleanRAMCallSites
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanRAMSparseLoop (Ready)
open CleanRAMCopy (Outside)

def savedRegs : List Reg := [17,18]
def code : Code := .seq (saveCode 0 savedRegs)
  (.seq CleanRAMScoreSelection.code (.seq (restoreCode 0 savedRegs) CleanRAMWinnerCopy.code))

theorem reg_ne (r : Reg) (hr : r∈savedRegs) : r≠30 ∧ r≠31 := by
  simp [savedRegs] at hr
  rcases hr with rfl|rfl <;> decide

theorem score_copy_runs {n L cap h m : ℕ}
    (s : State (width n L)) (cur logBase src dst spill : ℕ)
    (xs : List (ℕ × ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : h≤n+L)
    (hr : Ready cur logBase 0 0 xs s)
    (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (h::2::xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ j∈h::2::xs.map Prod.snd,logBase+j<2^width n L)
    (hfit : RAMScoreFits n L cap h xs)
    (h11 : regVal s 11=m) (h12 : regVal s 12=h)
    (h17 : regVal s 17=src) (h18 : regVal s 18=dst)
    (h28 : regVal s 28=h) (h31 : regVal s 31=spill)
    (hspill : spill+2<2^width n L)
    (hsrc : src+h<2^width n L) (hdst : dst+h<2^width n L)
    (hsep : src+h ≤ dst ∨ dst+h ≤ src)
    (hflat : cur+2*xs.length ≤ spill ∨ spill+2 ≤ cur)
    (hlog : ∀ j∈h::2::xs.map Prod.snd,logBase+j<spill ∨ spill+2≤logBase+j)
    (hspSrc : src+h ≤ spill ∨ spill+2 ≤ src)
    (hspDst : dst+h ≤ spill ∨ spill+2 ≤ dst) :
    let new := (sparseScore (tableLookup n L cap) m h xs).map (fun z=>(h,z))
    ∃ t k,Runs code s t k ∧
      incumbent t=(if better (incumbent s) new then new else incumbent s) ∧
      (if better (incumbent s) new then
        ∀ i<h,t.mem (encode _ (dst+i))=s.mem (encode _ (src+i))
      else ∀ a : Word (width n L),Outside a spill 2 → t.mem a=s.mem a) ∧
      (∀ a : Word (width n L),Outside a spill 2 → Outside a dst h → t.mem a=s.mem a) ∧
      t.bits=s.bits ∧ k≤24*xs.length+12*h+110 := by
  have hw := (CleanRAMScoreReady.penalty_fits n L cap m h hn hL hc hm hh).2.1
  obtain ⟨u,hu,hcells,hframe,hub,hur⟩ := save_runs s spill 0 savedRegs h31
    (by simpa [savedRegs] using hspill) (fun r hp=>(reg_ne r hp).1)
  have hsave (a : Word (width n L)) (ha : Outside a spill 2) : u.mem a=s.mem a := by
    apply hframe
    simpa [Outside,savedRegs] using ha
  have hv (r : Reg) (hr : r≠30) : regVal u r=regVal s r := congrArg Fin.val (hur r hr)
  have hur' : Ready cur logBase 0 0 xs u :=
    ⟨(hv 0 (by decide)).trans hr.remaining,(hv 1 (by decide)).trans hr.pointer,
      (hv 2 (by decide)).trans hr.logs,(hv 3 (by decide)).trans hr.massReg,
      (hv 4 (by decide)).trans hr.dotReg,(hv 10 (by decide)).trans hr.one⟩
  have huf : FlatMem u cur xs := by
    intro i hi
    obtain ⟨ha,hb⟩ := hf i hi
    refine ⟨?_,?_⟩
    · rw [hsave _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact ha
    · rw [hsave _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
      exact hb
  have hul : LogMem (n:=n) (L:=L) (cap:=cap) u logBase (h::2::xs.map Prod.snd) := by
    intro j hj
    rw [hsave _ (by unfold Outside; rw [encode_exact _ _ (haddr j hj)]; exact hlog j hj)]
    exact hl j hj
  have huinc : incumbent u=incumbent s :=
    candidate_frame s u 26 25 24 27 (hv 26 (by decide)) (hv 25 (by decide))
      (hv 24 (by decide)) (hv 27 (by decide))
  obtain ⟨v,kv,hvcode,hvinc,hvflag,hv28,hv31,hvm,hvb,hkv⟩ :=
    score_select_flag u cur logBase xs hn hL hc hm hh hur' huf hul hcur haddr hfit
      ((hv 11 (by decide)).trans h11) ((hv 12 (by decide)).trans h12)
  have hu28 : regVal u 28=h := (hv 28 (by decide)).trans h28
  rw [huinc,hu28] at hvinc hvflag
  obtain ⟨a,ha,hrestore,ham,hab,har⟩ := restore_runs v spill 0 savedRegs
    (hv31.trans ((hv 31 (by decide)).trans h31)) (by simpa [savedRegs] using hspill)
    reg_ne (by decide)
  have ha17 : regVal a 17=src := by
    have h : a.get 17=s.get 17 := (hrestore ⟨0,by decide⟩).trans (by rw [hvm]; exact hcells ⟨0,by decide⟩)
    exact (congrArg Fin.val h).trans h17
  have ha18 : regVal a 18=dst := by
    have h : a.get 18=s.get 18 := (hrestore ⟨1,by decide⟩).trans (by rw [hvm]; exact hcells ⟨1,by decide⟩)
    exact (congrArg Fin.val h).trans h18
  have har' (r : Reg) (h30 : r≠30) (hmem : r∉savedRegs) : regVal a r=regVal v r :=
    congrArg Fin.val (har r h30 hmem)
  have ha28 : regVal a 28=h := (har' 28 (by decide) (by decide)).trans (hv28.trans hu28)
  have hainc : incumbent a=incumbent v :=
    candidate_frame v a 26 25 24 27
      (har' 26 (by decide) (by decide)) (har' 25 (by decide) (by decide))
      (har' 24 (by decide) (by decide)) (har' 27 (by decide) (by decide))
  have haflag := (har' 29 (by decide) (by decide)).trans hvflag
  have hamem : ∀ b : Word (width n L),Outside b spill 2 → a.mem b=s.mem b := by
    intro b hb
    rw [ham,hvm]
    exact hsave b hb
  obtain ⟨b,kb,hbcode,hcopy,hbframe,hbbits,hbinc,hkb⟩ :=
    CleanRAMWinnerCopy.conditional_copy a src dst h (by omega) hsrc hdst hsep ha17 ha18 ha28
  refine ⟨b,1+17+(1+kv+(1+17+kb)),Runs.seq hu (Runs.seq hvcode (Runs.seq ha hbcode)),
    hbinc.trans (hainc.trans hvinc),?_,?_,hbbits.trans (hab.trans (hvb.trans hub)),by omega⟩
  · by_cases hbetter : better (incumbent s) ((sparseScore (tableLookup n L cap) m h xs).map
      (fun z=>(h,z)))=true
    · rw [ite_eq_left hbetter]
      rw [haflag,ite_eq_left hbetter] at hcopy
      simp only [Nat.one_ne_zero,ite_false] at hcopy
      intro i hi
      rw [hcopy i hi,hamem _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
    · rw [ite_eq_right hbetter]
      rw [haflag,ite_eq_right hbetter] at hcopy
      simp only [ite_true] at hcopy
      intro c hc'
      rw [hcopy]
      exact hamem c hc'
  · intro c hc' hd'
    rw [hbframe c hd']
    exact hamem c hc'

#print axioms score_copy_runs
end AssemblyP1.CleanRAMScoreCopy
