import AssemblyP1.CleanRAMJunctionTables

/-! Read the two incident-variation flags for a node. Their sum is
nonzero exactly when the node is a junction. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepFlags
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMJunctionMem CleanRAMJunctionTables
variable {w : ℕ}

def setup : List Arith :=
  [.imm 6 2,.bin .mul 5 0 6,.bin .add 5 22 5,.imm 6 1,
   .bin .add 5 5 6,.bin .add 8 5 19]
def reads : List Instr := [.load 9 5,.load 10 8]
def sum : List Arith := [.bin .add 9 9 10]
def code : Code := .seq (block (setup.map Arith.instr))
  (.seq (block reads) (block (sum.map Arith.instr)))

theorem setup_runs (s : State w) (base K v : ℕ)
    (h0 : regVal s 0=v) (h22 : regVal s 22=base) (h19 : regVal s 19=2*K)
    (hv : v<K) (hf : base+4*K<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 13 ∧
      regVal t 5=base+2*v+1 ∧ regVal t 8=base+2*K+2*v+1 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have h2 : 2<2^w := by omega
  have hmul : v*2<2^w := by omega
  have haddr : base+v*2<2^w := by omega
  have ha : base+v*2+1<2^w := by omega
  have hb : base+v*2+1+2*K<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h0,h22,h19,
      h1,h2,hmul,haddr,ha,hb]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines setup s hs
  refine ⟨t,ht,?_,?_,hm,hbits⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h0,h22,h19] <;> omega

theorem reads_runs (s : State w) (a b : ℕ) (f g : Bool)
    (ha : a<2^w) (hb : b<2^w) (hw : 1<2^w)
    (h5 : regVal s 5=a) (h8 : regVal s 8=b)
    (hm : s.mem (encode w a)=encode w (flagWord f))
    (hn : s.mem (encode w b)=encode w (flagWord g)) :
    ∃ t,Runs (block reads) s t 5 ∧ regVal t 9=flagWord f ∧ regVal t 10=flagWord g ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.load 9 5).exec s
  let t := (Instr.load 10 8).exec u
  have hu9 : regVal u 9=flagWord f := by
    change regVal (s.put 9 (s.mem (s.get 5))) 9=_
    rw [at_put_same,get_of_regVal s 5 _ h5 ha,hm,encode_exact _ _ (by cases f <;> simp [flagWord,hw])]
  have hu8 : regVal u 8=b := by
    change regVal (s.put 9 (s.mem (s.get 5))) 8=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact h8
  have ht10 : regVal t 10=flagWord g := by
    change regVal (u.put 10 (u.mem (u.get 8))) 10=_
    rw [at_put_same,get_of_regVal u 8 _ hu8 hb]
    change (s.mem (encode w b)).val=_
    rw [hn,encode_exact _ _ (by cases g <;> simp [flagWord,hw])]
  have ht9 : regVal t 9=flagWord f := by
    change regVal (u.put 10 (u.mem (u.get 8))) 9=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu9
  exact ⟨t,block_runs _ _,ht9,ht10,rfl,rfl⟩

theorem sum_runs (s : State w) (f g : Bool) (hw : 2<2^w)
    (h9 : regVal s 9=flagWord f) (h10 : regVal s 10=flagWord g) :
    ∃ t,Runs (block (sum.map Arith.instr)) s t 3 ∧
      (regVal t 9≠0 ↔ (f || g)=true) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w sum (regVal s) := by
    have hf : flagWord f≤1 := by cases f <;> decide
    have hg : flagWord g≤1 := by cases g <;> decide
    simp [sum,Safe,Arith.result,natEval,h9,h10]
    omega
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines sum s hs
  refine ⟨t,ht,?_,hm,hb⟩
  rw [hreg]
  cases f <;> cases g <;> simp [sum,calculate,Arith.result,Arith.update,Arith.dst,natEval,h9,h10,flagWord]

theorem flags_runs (s : State w) (base K v : ℕ) (f g : ℕ → Bool)
    (h0 : regVal s 0=v) (h22 : regVal s 22=base) (h19 : regVal s 19=2*K)
    (hv : v<K) (hf : base+4*K<2^w) (hm : FlagMem s base K f)
    (hn : FlagMem s (base+2*K) K g) :
    ∃ t,Runs code s t 23 ∧ (regVal t 9≠0 ↔ (f v || g v)=true) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu5,hu8,hum,hub⟩ := setup_runs s base K v h0 h22 h19 hv hf
  obtain ⟨z,hz,hz9,hz10,hzm,hzb⟩ := reads_runs u _ _ (f v) (g v) (by omega) (by omega)
    (by omega) hu5 hu8 (by rw [hum]; exact hm v hv) (by rw [hum]; exact hn v hv)
  obtain ⟨t,ht,hval,htm,htb⟩ := sum_runs z (f v) (g v) (by omega) hz9 hz10
  exact ⟨t,Runs.seq hu (Runs.seq hz ht),hval,htm.trans (hzm.trans hum),htb.trans (hzb.trans hub)⟩

theorem preserves_reg (r : Reg) (h5 : r≠5) (h6 : r≠6) (h8 : r≠8) (h9 : r≠9) (h10 : r≠10) :
    preserves r code := by
  simp [code,setup,reads,sum,block,preserves,preservesInstr,Arith.instr,h5,h6,h8,h9,h10]

#print axioms flags_runs
end AssemblyP1.CleanRAMRepFlags
