import AssemblyP1.CleanRAMChainWrite

/-! Exact refinement of the source markChain recursion. The loop
really stops at absent cursor, assigned entry or exhausted fuel.
Its charge is proportional to new assignments, not initial fuel. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMChainLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMChainMemory
open CleanRAMGraphSuccessor (succWord)
open CleanObservedGraph CleanArrayPropagation
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

structure Ready (s : State w) (base dst fuel : ℕ) (a : Array (Arc L K))
    (x : Option (Idx a)) (seed : Idx a) : Prop where
  baseReg : regVal s 18=base
  destReg : regVal s 19=dst
  seedReg : regVal s 22=seed.val+1
  cursorReg : regVal s 23=succWord x
  fuelReg : regVal s 26=fuel

def stop : Code := .prim (.imm 26 0)
def active : Code := .seq CleanRAMChainRead.code
  (.branch 7 stop CleanRAMChainWrite.code)
def body : Code := .branch 23 active stop
def code : Code := .loop 26 CleanRAMChainLoop.body

theorem stop_runs (s : State w) :
    ∃ t,Runs stop s t 1 ∧ regVal t 26=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  exact ⟨(Instr.imm 26 0).exec s,Runs.prim _ _,by simp [regVal,Instr.exec,encode],rfl,rfl⟩

theorem fresh_runs (s : State w) (base dst fuel : ℕ) (a : Array (Arc L K))
    (succ r : Table a) (i seed : Idx a) (hr : Ready s base dst (fuel+1) a (some i) seed)
    (hm : RepAt s dst a r) (hs : SuccAt s base a succ) (hsize : r.size=a.size)
    (he : r.getD i.val none=none) (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    ∃ t,Runs body s t 29 ∧ Ready t base dst fuel a (succ.getD i.val none) seed ∧
      RepAt t dst a (r.setIfInBounds i.val (some seed)) ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu6,hu5,hu7,hum,hub⟩ :=
    CleanRAMChainRead.read_runs s dst a r i hr.destReg hr.cursorReg hm hf
  have hureg (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (CleanRAMChainRead.read_preserves r h))
  have hur : RepAt u dst a r := by
    intro j
    rw [hum]
    exact hm j
  have hus : SuccAt u base a succ := by
    intro j
    rw [hum]
    exact hs j
  obtain ⟨t,ht,ht26,ht23,htm,htf,htb⟩ :=
    CleanRAMChainWrite.write_runs u base dst fuel a succ r i seed
      ((hureg 18 (by decide)).trans hr.baseReg) hu5 hu6
      ((hureg 22 (by decide)).trans hr.seedReg) ((hureg 26 (by decide)).trans hr.fuelReg)
      hur hus hsize hsep hf
  have htreg (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠23 ∧ r≠26) :
      regVal t r=regVal s r :=
    (congrArg Fin.val (run_frame ht (CleanRAMChainWrite.write_preserves r
      ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩))).trans (hureg r ⟨h.1,h.2.1,h.2.2.1⟩)
  have hcur : (s.get 23).val≠0 := by change regVal s 23≠0; rw [hr.cursorReg]; simp [succWord]
  have hzero : (u.get 7).val=0 := by change regVal u 7=0; rw [hu7,he]; rfl
  refine ⟨t,Runs.yes hcur (Runs.seq hu (Runs.no hzero ht)),
    ⟨(htreg 18 (by decide)).trans hr.baseReg,(htreg 19 (by decide)).trans hr.destReg,
      (htreg 22 (by decide)).trans hr.seedReg,ht23,ht26⟩,htm,?_,htb.trans hub⟩
  intro p hp
  rw [htf _ (by unfold Outside at *; have := i.isLt; omega),hum]

theorem no_cursor_runs (s : State w) (base dst fuel : ℕ) (a : Array (Arc L K)) (seed : Idx a)
    (hr : Ready s base dst (fuel+1) a none seed) :
    ∃ t,Runs code s t 4 ∧ regVal t 26=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨t,ht,ht26,htm,htb⟩ := stop_runs s
  have hz : (s.get 23).val=0 := hr.cursorReg
  have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.fuelReg]; omega
  exact ⟨t,Runs.more hg (Runs.no hz ht) (Runs.done ht26),ht26,htm,htb⟩

theorem assigned_runs (s : State w) (base dst fuel : ℕ) (a : Array (Arc L K))
    (r : Table a) (i seed j : Idx a) (hr : Ready s base dst (fuel+1) a (some i) seed)
    (hm : RepAt s dst a r) (he : r.getD i.val none=some j) (hf : dst+a.size+1<2^w) :
    ∃ t,Runs code s t 15 ∧ regVal t 26=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu6,hu5,hu7,hum,hub⟩ :=
    CleanRAMChainRead.read_runs s dst a r i hr.destReg hr.cursorReg hm hf
  obtain ⟨t,ht,ht26,htm,htb⟩ := stop_runs u
  have hcur : (s.get 23).val≠0 := by change regVal s 23≠0; rw [hr.cursorReg]; simp [succWord]
  have hn : (u.get 7).val≠0 := by change regVal u 7≠0; rw [hu7,he]; simp [succWord]
  have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.fuelReg]; omega
  exact ⟨t,Runs.more hg (Runs.yes hcur (Runs.seq hu (Runs.yes hn ht))) (Runs.done ht26),
    ht26,htm.trans hum,htb.trans hub⟩

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (base dst fuel : ℕ) (a : Array (Arc L K))
    (succ r : Table a) (x : Option (Idx a)) (seed : Idx a)
    (hr : Ready s base dst fuel a x seed) (hm : RepAt s dst a r) (hs : SuccAt s base a succ)
    (hsize : r.size=a.size) (hsep : base+2*a.size≤ dst) (hf : dst+a.size+1<2^w) :
    let out := markChain a succ fuel x seed r
    ∃ t k,Runs code s t k ∧ k≤30*out.2+15 ∧ regVal t 26=0 ∧ RepAt t dst a out.1 ∧
      (∀ p,Outside p dst a.size → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  induction fuel generalizing s x r with
  | zero =>
    exact ⟨s,1,Runs.done hr.fuelReg,by simp [markChain],hr.fuelReg,hm,fun _ _=>rfl,rfl⟩
  | succ fuel ih =>
    cases x with
    | none =>
      obtain ⟨t,ht,ht26,htm,htb⟩ := no_cursor_runs s base dst fuel a seed hr
      exact ⟨t,4,ht,by simp [markChain],ht26,by intro i; rw [htm]; exact hm i,
        fun p _=>congrFun htm p,htb⟩
    | some i =>
      cases he : r.getD i.val none with
      | some j =>
        obtain ⟨t,ht,ht26,htm,htb⟩ := assigned_runs s base dst fuel a r i seed j hr hm he hf
        refine ⟨t,15,ht,by simp [markChain,he],ht26,?_,fun p _=>congrFun htm p,htb⟩
        simp only [markChain,he]
        intro v
        rw [htm]
        exact hm v
      | none =>
        obtain ⟨u,hu,hur,hum,huf,hub⟩ := fresh_runs s base dst fuel a succ r i seed hr hm hs hsize he hsep hf
        have hus := succ_before s u base dst a.size a succ hs hsep (by omega) huf
        have hsize' : (r.setIfInBounds i.val (some seed)).size=a.size := by
          rw [Array.size_setIfInBounds,hsize]
        obtain ⟨t,k,ht,hk,ht26,htm,htf,htb⟩ := ih u (r.setIfInBounds i.val (some seed))
          (succ.getD i.val none) hur hum hus hsize'
        have hg : (s.get 26).val≠0 := by change regVal s 26≠0; rw [hr.fuelReg]; omega
        refine ⟨t,1+29+k,Runs.more hg hu ht,?_,ht26,?_,fun p hp=>(htf p hp).trans (huf p hp),htb.trans hub⟩
        · simp only [markChain,he]; omega
        · simpa only [markChain,he] using htm

theorem code_preserves (r : Reg) (h : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠8 ∧ r≠23 ∧ r≠26) :
    preserves r code := by
  change (preserves r CleanRAMChainRead.code ∧
    (preservesInstr r (.imm 26 0) ∧ preserves r CleanRAMChainWrite.code)) ∧ preservesInstr r (.imm 26 0)
  exact ⟨⟨CleanRAMChainRead.read_preserves r ⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2.2.2,
    CleanRAMChainWrite.write_preserves r ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩,h.2.2.2.2.2⟩

#print axioms loop_runs
end AssemblyP1.CleanRAMChainLoop
