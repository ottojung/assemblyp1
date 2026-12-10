import AssemblyP1.CleanLogIntRAM
import AssemblyP1.CleanLogArray
import AssemblyP1.CleanRAMCopy
import AssemblyP1.CleanRAMSparseAccum

/-! Operational construction of the shared integer log table. A fixed loop
calls the verified integer-log code for each positive index and stores the
result at its consecutive address. The same five spill cells are reused.
The scale and precision are input registers, not uncharged computations. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLogTable
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanLogIntRAM CleanLogRatioRAM CleanLogLoopRAM
open CleanIntegerLog CleanLogPrecision
open CleanRAMCopy (Outside)
open CleanRAMPlacement (get_of_regVal)

-- 16 index, 17 remaining, 18 output pointer, 19 scale, 20 precision, 21 one.
-- 31 spill base. Entry routine writes only registers 0..15 and 30.
def setup : List Instr := [.mov rJ 16,.mov rD 19,.mov rRem 20]
def finish : List Instr :=
  [.store 18 rS,.bin .add 18 18 21,.bin .add 16 16 21,.bin .sub 17 17 21]
def body : Code := .seq (block setup) (.seq (logIntCode 0) (block finish))
def code : Code := .loop 17 body

structure Ready {w : ℕ} (s : State w) (j left ptr D M spill : ℕ) : Prop where
  index : CleanRAMDecode.regVal s 16=j
  remaining : CleanRAMDecode.regVal s 17=left
  pointer : CleanRAMDecode.regVal s 18=ptr
  scale : CleanRAMDecode.regVal s 19=D
  precision : CleanRAMDecode.regVal s 20=M
  one : CleanRAMDecode.regVal s 21=1
  spill : CleanRAMDecode.regVal s 31=spill

theorem entry_preserves (r : CleanRAMMachine.Reg) (hr : 16≤r.val) (h30 : r≠30) :
    preserves r (logIntCode 0) := by
  have hn (q : CleanRAMMachine.Reg) (hq : q.val<16) : r≠q := by
    intro h; rw [h] at hr; omega
  have hratio := ratioFixedCode_preserves_high r (by omega)
  simp [logIntCode,normalizeCode,entryInitCode,entryInit,scanLoop,scanBody,scan,
    firstArgsCode,firstArgs,secondArgsCode,secondArgs,combineCode,combine,
    CleanRAMSpillCall.call,CleanRAMSpill.saveCode,CleanRAMSpill.restoreCode,
    CleanRAMSpill.saveCell,CleanRAMSpill.restoreCell,CleanRAMSpill.addr,
    persistent,preserves,preservesInstr,block,CleanRAMNumeric.Arith.instr,
    rJ,rK,rP,rCond,rR1,rD,rRem,rA,rB,rS,rTmp,rOne,
    h30,hratio,hn 1 (by decide),hn 3 (by decide),hn 4 (by decide),
    hn 6 (by decide),hn 7 (by decide),hn 9 (by decide),hn 10 (by decide),
    hn 11 (by decide),hn 12 (by decide),hn 13 (by decide),
    hn 14 (by decide),hn 15 (by decide)]

theorem body_runs {w : ℕ} (s : State w) (j left ptr D M spill : ℕ)
    (hr : Ready s j (left+1) ptr D M spill)
    (hj : j+1<2^w) (hp : ptr+1<2^w) (hs : spill+5<2^w)
    (hf : EntryFits w D M j) :
    ∃ t k, Runs body s t k ∧ k≤12*Nat.log2 j+32*M+279 ∧
      Ready t (j+1) left (ptr+1) D M spill ∧
      t.mem (encode w ptr)=encode w (logInt D M j) ∧
      (∀ a : Word w,Outside a ptr 1 → Outside a spill 5 → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  let u := execBlock setup s
  have hu : Runs (block setup) s u 7 := block_runs setup s
  have huJ : CleanLogIntRAM.RV u rJ=j := by
    change (u.get rJ).val=_
    simpa [u,setup,execBlock,Instr.exec,rJ,rD,rRem,get_put_other,CleanRAMDecode.regVal] using hr.index
  have huD : CleanLogIntRAM.RV u rD=D := by
    change (u.get rD).val=_
    simpa [u,setup,execBlock,Instr.exec,rJ,rD,rRem,get_put_other,CleanRAMDecode.regVal] using hr.scale
  have huM : CleanLogIntRAM.RV u rRem=M := by
    change (u.get rRem).val=_
    simpa [u,setup,execBlock,Instr.exec,rJ,rD,rRem,get_put_other,CleanRAMDecode.regVal] using hr.precision
  have hsetup (r : CleanRAMMachine.Reg) (h : 16≤r.val) :
      preserves r (block setup) := by
    have hn (q : CleanRAMMachine.Reg) (hq : q.val<16) : r≠q := by
      intro e; rw [e] at h; omega
    simp [setup,rJ,rD,rRem,block,preserves,preservesInstr,
      hn 13 (by decide),hn 3 (by decide),hn 4 (by decide)]
  have hu31 : CleanRAMDecode.regVal u 31=spill :=
    (congrArg Fin.val (run_frame hu (hsetup 31 (by decide)))).trans hr.spill
  obtain ⟨v,kv,hv,hval,hk,hframe,hbits⟩ :=
    logIntCode_runs huJ huD huM hu31 (i:=0) (by simpa [persistent_length] using hs) hf
  have hreg (r : CleanRAMMachine.Reg) (h : 16≤r.val) (h30 : r≠30) :
      CleanRAMDecode.regVal v r=CleanRAMDecode.regVal s r :=
    (congrArg Fin.val (run_frame hv (entry_preserves r h h30))).trans
      (congrArg Fin.val (run_frame hu (hsetup r h)))
  have hv18 := (hreg 18 (by decide) (by decide)).trans hr.pointer
  have hv16 := (hreg 16 (by decide) (by decide)).trans hr.index
  have hv17 := (hreg 17 (by decide) (by decide)).trans hr.remaining
  have hv21 := (hreg 21 (by decide) (by decide)).trans hr.one
  have haddr := get_of_regVal v 18 ptr hv18 (by omega)
  have hword : v.get rS=encode w (logInt D M j) := by
    apply Fin.ext
    change CleanLogIntRAM.RV v rS=(encode w (logInt D M j)).val
    rw [hval,encode_exact _ _ (by rw [←hval]; exact (v.get rS).isLt)]
  let a := (Instr.store 18 rS).exec v
  have ham : a.mem=Function.update v.mem (encode w ptr) (encode w (logInt D M j)) := by
    change Function.update v.mem (v.get 18) (v.get rS)=_
    rw [haddr,hword]
  let b := (Instr.bin .add 18 18 21).exec a
  let c := (Instr.bin .add 16 16 21).exec b
  let t := (Instr.bin .sub 17 17 21).exec c
  have hb18 : CleanRAMDecode.regVal b 18=ptr+1 := by
    change (CleanRAMArithmetic.add (v.get 18) (v.get 21)).val=_
    rw [add_exact _ _ (by change CleanRAMDecode.regVal v 18+CleanRAMDecode.regVal v 21<2^w; rw [hv18,hv21]; exact hp)]
    change CleanRAMDecode.regVal v 18+CleanRAMDecode.regVal v 21=_
    rw [hv18,hv21]
  have hb16 : CleanRAMDecode.regVal b 16=j := by
    change CleanRAMDecode.regVal (a.put 18 (CleanRAMArithmetic.add (a.get 18) (a.get 21))) 16=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hv16
  have hb21 : CleanRAMDecode.regVal b 21=1 := by
    change CleanRAMDecode.regVal (a.put 18 (CleanRAMArithmetic.add (a.get 18) (a.get 21))) 21=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hv21
  have hc16 : CleanRAMDecode.regVal c 16=j+1 := by
    change (CleanRAMArithmetic.add (b.get 16) (b.get 21)).val=_
    rw [add_exact _ _ (by change CleanRAMDecode.regVal b 16+CleanRAMDecode.regVal b 21<2^w; rw [hb16,hb21]; exact hj)]
    change CleanRAMDecode.regVal b 16+CleanRAMDecode.regVal b 21=_
    rw [hb16,hb21]
  have hc17 : CleanRAMDecode.regVal c 17=left+1 := by
    change CleanRAMDecode.regVal (b.put 16 (CleanRAMArithmetic.add (b.get 16) (b.get 21))) 17=_
    rw [at_put_other _ _ _ _ (by decide)]
    change CleanRAMDecode.regVal (a.put 18 (CleanRAMArithmetic.add (a.get 18) (a.get 21))) 17=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hv17
  have hc21 : CleanRAMDecode.regVal c 21=1 := by
    simpa [c,Instr.exec,at_put_other] using hb21
  have ht17 : CleanRAMDecode.regVal t 17=left := by
    change (CleanRAMArithmetic.sub (c.get 17) (c.get 21)).val=_
    rw [sub_exact]
    change CleanRAMDecode.regVal c 17-CleanRAMDecode.regVal c 21=_
    rw [hc17,hc21]
    omega
  have ht16 : CleanRAMDecode.regVal t 16=j+1 := by
    simpa [t,Instr.exec,at_put_other] using hc16
  have ht18 : CleanRAMDecode.regVal t 18=ptr+1 := by
    simpa [t,c,Instr.exec,at_put_other] using hb18
  have hfinish : Runs (block finish) v t 9 := block_runs finish v
  have hfin (r : CleanRAMMachine.Reg) (h16 : r≠16) (h17 : r≠17) (h18 : r≠18) :
      CleanRAMDecode.regVal t r=CleanRAMDecode.regVal v r :=
    congrArg Fin.val (run_frame hfinish (by simp [finish,block,preserves,preservesInstr,h16,h17,h18]))
  have htready : Ready t (j+1) left (ptr+1) D M spill :=
    ⟨ht16,ht17,ht18,
      (hfin 19 (by decide) (by decide) (by decide)).trans ((hreg 19 (by decide) (by decide)).trans hr.scale),
      (hfin 20 (by decide) (by decide) (by decide)).trans ((hreg 20 (by decide) (by decide)).trans hr.precision),
      (hfin 21 (by decide) (by decide) (by decide)).trans hv21,
      (hfin 31 (by decide) (by decide) (by decide)).trans ((hreg 31 (by decide) (by decide)).trans hr.spill)⟩
  have htm : t.mem=a.mem := rfl
  refine ⟨t,7+kv+9+2,?_,by omega,htready,?_,?_,hbits⟩
  · simpa [body,show 7+kv+9+2=1+7+(1+kv+9) by omega] using Runs.seq hu (Runs.seq hv hfinish)
  · rw [htm,ham,Function.update_self]
  · intro q hq hq'
    rw [htm,ham,Function.update_of_ne]
    · exact hframe q (by simpa [Outside,persistent_length] using hq')
    · intro he
      have hqv := congrArg Fin.val he
      rw [encode_exact _ _ (by omega : ptr<2^w)] at hqv
      unfold Outside at hq
      omega

/-- The entire positive-index table is filled by one fixed loop. A bound
on the logarithm of the largest requested index charges every iteration. -/
theorem loop_runs {w : ℕ} (s : State w) (j count ptr D M spill B : ℕ)
    (hr : Ready s j count ptr D M spill)
    (hj : j+count<2^w) (hp : ptr+count<2^w) (hs : spill+5<2^w)
    (hsep : ptr+count ≤ spill ∨ spill+5≤ptr)
    (hf : ∀ i<count,EntryFits w D M (j+i))
    (hlog : ∀ i<count,Nat.log2 (j+i)≤B) :
    ∃ t k,Runs code s t k ∧ k≤count*(12*B+32*M+280)+1 ∧
      Ready t (j+count) 0 (ptr+count) D M spill ∧
      (∀ i<count,t.mem (encode w (ptr+i))=encode w (logInt D M (j+i))) ∧
      (∀ a : Word w,Outside a ptr count → Outside a spill 5 → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  induction count generalizing s j ptr with
  | zero =>
    exact ⟨s,1,Runs.done hr.remaining,by omega,by simpa using hr,
      fun i hi=>by omega,fun _ _ _=>rfl,rfl⟩
  | succ c ih =>
    have hf0 := hf 0 (by omega)
    have hlog0 := hlog 0 (by omega)
    simp only [Nat.add_zero] at hf0 hlog0
    obtain ⟨u,ku,hu,hku,hur,hum,huf,hub⟩ :=
      body_runs s j c ptr D M spill hr (by omega) (by omega) hs hf0
    obtain ⟨t,kt,ht,hkt,htr,htm,htf,htb⟩ :=
      ih u (j+1) (ptr+1) hur (by omega) (by omega) (by omega)
        (by intro i hi; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hf (i+1) (by omega))
        (by intro i hi; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hlog (i+1) (by omega))
    have hgo : (s.get 17).val≠0 := by change CleanRAMDecode.regVal s 17≠0; rw [hr.remaining]; omega
    refine ⟨t,1+ku+kt,Runs.more hgo hu ht,?_,?_,?_,?_,htb.trans hub⟩
    · rw [Nat.succ_mul]
      omega
    · convert htr using 1 <;> omega
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega : ptr<2^w)]; omega)
          (by unfold Outside; rw [encode_exact _ _ (by omega : ptr<2^w)]; omega)]
        exact hum
      | succ i =>
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htm i (by omega)
    · intro a ha hb
      exact (htf a (by unfold Outside at *; omega) hb).trans
        (huf a (by unfold Outside at *; omega) hb)

/-- The source log approximation is zero at the reserved zero index.
The positive-entry algorithm is never called on that index. -/
theorem logInt_zero (D M : ℕ) : logInt D M 0=0 := by
  have h (m : ℕ) : CleanLogLoop.seriesPair D 0 0 m=(0,0) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [CleanLogLoop.seriesPair,ih]
  simp [logInt,CleanLogLoop.ratioFixed,h]

def zeroInit : List Instr :=
  [.imm 16 0,.store 18 16,.imm 16 1,.imm 21 1,.bin .add 18 18 21]
def tableCode : Code := .seq (block zeroInit) code

theorem zero_runs {w : ℕ} (s : State w) (H ptr D M spill : ℕ)
    (h17 : CleanRAMDecode.regVal s 17=H)
    (h18 : CleanRAMDecode.regVal s 18=ptr)
    (h19 : CleanRAMDecode.regVal s 19=D)
    (h20 : CleanRAMDecode.regVal s 20=M)
    (h31 : CleanRAMDecode.regVal s 31=spill)
    (hp : ptr+1<2^w) :
    ∃ t,Runs (block zeroInit) s t 11 ∧ Ready t 1 H (ptr+1) D M spill ∧
      t.mem (encode w ptr)=encode w 0 ∧
      (∀ a : Word w,Outside a ptr 1 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let a := (Instr.imm 16 0).exec s
  let b := (Instr.store 18 16).exec a
  let c := (Instr.imm 16 1).exec b
  let d := (Instr.imm 21 1).exec c
  let t := (Instr.bin .add 18 18 21).exec d
  have ha18 : CleanRAMDecode.regVal a 18=ptr := by simpa [a,Instr.exec,at_put_other] using h18
  have ha0 : a.get 16=encode w 0 := get_put_same _ _ _
  have hbm : b.mem=Function.update s.mem (encode w ptr) (encode w 0) := by
    change Function.update a.mem (a.get 18) (a.get 16)=_
    rw [get_of_regVal a 18 ptr ha18 (by omega),ha0]
    rfl
  have hd18 : CleanRAMDecode.regVal d 18=ptr := by
    change CleanRAMDecode.regVal ((b.put 16 (encode w 1)).put 21 (encode w 1)) 18=_
    rw [at_put_other _ _ _ _ (by decide),at_put_other _ _ _ _ (by decide)]
    exact ha18
  have hd21 : CleanRAMDecode.regVal d 21=1 := by
    change (encode w 1).val=1
    exact encode_exact _ _ (by omega)
  have ht18 : CleanRAMDecode.regVal t 18=ptr+1 := by
    change (CleanRAMArithmetic.add (d.get 18) (d.get 21)).val=_
    rw [add_exact _ _ (by change CleanRAMDecode.regVal d 18+CleanRAMDecode.regVal d 21<2^w; rw [hd18,hd21]; exact hp)]
    change CleanRAMDecode.regVal d 18+CleanRAMDecode.regVal d 21=_
    rw [hd18,hd21]
  have ht16 : CleanRAMDecode.regVal t 16=1 := by
    change CleanRAMDecode.regVal ((c.put 21 (encode w 1)).put 18 (CleanRAMArithmetic.add (d.get 18) (d.get 21))) 16=_
    rw [at_put_other _ _ _ _ (by decide),at_put_other _ _ _ _ (by decide)]
    change (encode w 1).val=1
    exact encode_exact _ _ (by omega)
  have ht21 : CleanRAMDecode.regVal t 21=1 := by simpa [t,Instr.exec,at_put_other] using hd21
  have hrun : Runs (block zeroInit) s t 11 := block_runs zeroInit s
  have hreg (r : CleanRAMMachine.Reg) (h16 : r≠16) (h18' : r≠18) (h21 : r≠21) :
      CleanRAMDecode.regVal t r=CleanRAMDecode.regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [zeroInit,preserves,preservesInstr,block,h16,h18',h21]))
  have htm : t.mem=b.mem := rfl
  refine ⟨t,hrun,⟨ht16,(hreg 17 (by decide) (by decide) (by decide)).trans h17,
    ht18,(hreg 19 (by decide) (by decide) (by decide)).trans h19,
    (hreg 20 (by decide) (by decide) (by decide)).trans h20,ht21,
    (hreg 31 (by decide) (by decide) (by decide)).trans h31⟩,?_,?_,rfl⟩
  · rw [htm,hbm,Function.update_self]
  · intro q hq
    rw [htm,hbm,Function.update_of_ne]
    intro he
    have hqv := congrArg Fin.val he
    rw [encode_exact _ _ (by omega : ptr<2^w)] at hqv
    unfold Outside at hq
    omega

theorem table_runs {w : ℕ} (s : State w) (H ptr D M spill B : ℕ)
    (h17 : CleanRAMDecode.regVal s 17=H)
    (h18 : CleanRAMDecode.regVal s 18=ptr)
    (h19 : CleanRAMDecode.regVal s 19=D)
    (h20 : CleanRAMDecode.regVal s 20=M)
    (h31 : CleanRAMDecode.regVal s 31=spill)
    (hj : H+1<2^w) (hp : ptr+H+1<2^w) (hs : spill+5<2^w)
    (hsep : ptr+H+1 ≤ spill ∨ spill+5≤ptr)
    (hf : ∀ j, 0<j → j≤H → EntryFits w D M j)
    (hlog : ∀ j≤H,Nat.log2 j≤B) :
    ∃ t k,Runs tableCode s t k ∧ k≤H*(12*B+32*M+280)+13 ∧
      (∀ j≤H,t.mem (encode w (ptr+j))=encode w (logInt D M j)) ∧
      (∀ a : Word w,Outside a ptr (H+1) → Outside a spill 5 → t.mem a=s.mem a) ∧
      t.bits=s.bits := by
  obtain ⟨u,hu,hur,hum,huf,hub⟩ := zero_runs s H ptr D M spill h17 h18 h19 h20 h31 (by omega)
  obtain ⟨t,k,ht,hk,_,htm,htf,htb⟩ :=
    loop_runs u 1 H (ptr+1) D M spill B hur (by omega) (by omega) hs (by omega)
      (by intro i hi; exact hf _ (by omega) (by omega))
      (by intro i hi; exact hlog _ (by omega))
  refine ⟨t,1+11+k,Runs.seq hu ht,by omega,?_,?_,htb.trans hub⟩
  · intro j hj'
    cases j with
    | zero =>
      simp only [Nat.add_zero,logInt_zero]
      rw [htf _ (by unfold Outside; rw [encode_exact _ _ (by omega : ptr<2^w)]; omega)
        (by unfold Outside; rw [encode_exact _ _ (by omega : ptr<2^w)]; omega)]
      exact hum
    | succ i =>
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htm i (by omega)
  · intro q hq hq'
    exact (htf q (by unfold Outside at *; omega) hq').trans (huf q (by unfold Outside at *; omega))

/-- All positive indices of the concrete capped source table satisfy
the operational word bounds, including all intermediate ratio products. -/
theorem source_entry_fits (n L cap j : ℕ)
    (hn : 1≤n) (hL : 2≤L) (hcap : cap≤n+L)
    (hj : 0<j) (hmax : j ≤ max 2 cap) :
    EntryFits (width n L) (scaleInt (n+L)) (4*bits (n+L)) j := by
  have hb : bits (n+L)≤CleanScoreWidth.W n L :=
    CleanTableCost.bits_precision_le_word n L hn hL
  have hb8 : 8≤bits (n+L) := by unfold bits; omega
  have harg : j≤2^bits (n+L) :=
    CleanTableCost.arg_le_pow n L j (by unfold CleanTableCost.precisionParam; omega)
  have hM : 4*bits (n+L)≤4*CleanScoreWidth.W n L := by omega
  apply entryFits_of_le_pow (t:=4*CleanScoreWidth.W n L) hj
  · unfold scaleInt
    exact Nat.pow_le_pow_right (by decide) hM
  · exact hM.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  · exact harg.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold width
    omega

/-- The table used by the actual clean estimator. The precision registers
are explicit preconditions; constructing them from n and L is a separate
fixed setup program, not a primitive of this loop. -/
theorem source_table_runs (n L cap ptr spill : ℕ)
    (s : State (width n L))
    (hn : 1≤n) (hL : 2≤L) (hcap : cap≤n+L)
    (h17 : CleanRAMDecode.regVal s 17=max 2 cap)
    (h18 : CleanRAMDecode.regVal s 18=ptr)
    (h19 : CleanRAMDecode.regVal s 19=scaleInt (n+L))
    (h20 : CleanRAMDecode.regVal s 20=4*bits (n+L))
    (h31 : CleanRAMDecode.regVal s 31=spill)
    (hp : ptr+max 2 cap+1<2^width n L) (hs : spill+5<2^width n L)
    (hsep : ptr+max 2 cap+1 ≤ spill ∨ spill+5≤ptr) :
    ∃ t k,Runs tableCode s t k ∧ k≤(max 2 cap)*(200*bits (n+L))+13 ∧
      (∀ j ≤ max 2 cap,t.mem (encode _ (ptr+j))=
        encode _ (CleanCappedScore.tableLookup n L cap j)) ∧
      (∀ a : Word (width n L),Outside a ptr (max 2 cap+1) →
        Outside a spill 5 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  have hlog (j : ℕ) (hj : j ≤ max 2 cap) : Nat.log2 j≤bits (n+L) := by
    have hj' : j ≤ max 2 (n+L) := by omega
    have h := Nat.log_mono_right (b:=2) hj'
    rw [←Nat.log2_eq_log_two,←Nat.log2_eq_log_two] at h
    unfold bits
    omega
  obtain ⟨t,k,ht,hk,hm,hf,hb⟩ :=
    table_runs s (max 2 cap) ptr (scaleInt (n+L)) (4*bits (n+L)) spill (bits (n+L))
      h17 h18 h19 h20 h31 (by omega) hp hs hsep
      (fun j hj hj' => source_entry_fits n L cap j hn hL hcap hj hj') hlog
  have hbits : 8≤bits (n+L) := by unfold bits; omega
  have hcost : 12*bits (n+L)+32*(4*bits (n+L))+280≤200*bits (n+L) := by omega
  have hmul := Nat.mul_le_mul_left (max 2 cap) hcost
  refine ⟨t,k,ht,?_,?_,hf,hb⟩
  · omega
  · intro j hj
    have he : CleanCappedScore.tableLookup n L cap j=logTable (n+L) j :=
      CleanLogArray.lookup_build n L cap j hj
    rw [he]
    exact hm j hj

/-! The input-derived precision is computed with explicit finite-word
arithmetic. No logarithm or exponentiation is an instruction. -/
open CleanRAMNumeric

def precisionInit : List Arith :=
  [.imm 24 8,.bin .add 20 rK 24,.imm 24 4,.bin .mul 20 20 24,
   .imm 22 0,.bin .add 22 20 22,.imm 19 1,.imm 23 1]
def powerStep : List Arith := [.bin .add 19 19 19,.bin .sub 22 22 23]
def powerBody : Code := block (powerStep.map Arith.instr)
def powerLoop : Code := .loop 22 powerBody
def precisionCode : Code :=
  .seq normalizeCode (.seq (block (precisionInit.map Arith.instr)) powerLoop)

theorem precision_init_runs {w : ℕ} (s : State w) (b : ℕ)
    (hk : CleanRAMDecode.regVal s rK=b)
    (hfit : 4*(b+8)<2^w) :
    ∃ t,Runs (block (precisionInit.map Arith.instr)) s t 17 ∧
      CleanRAMDecode.regVal t 20=4*(b+8) ∧
      CleanRAMDecode.regVal t 22=4*(b+8) ∧
      CleanRAMDecode.regVal t 19=1 ∧ CleanRAMDecode.regVal t 23=1 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hk' : CleanRAMDecode.regVal s 11=b := hk
  have h8 : 8<2^w := by omega
  have h4 : 4<2^w := by omega
  have h1 : 1<2^w := by omega
  have h0 : 0<2^w := by omega
  have hprod : (b+8)*4<2^w := by omega
  have hsum : b+8<2^w := by omega
  have hsafe : Safe w precisionInit (CleanRAMDecode.regVal s) := by
    simp [precisionInit,Safe,Arith.result,Arith.update,Arith.dst,natEval,rK,hk',
      h8,h4,h1,h0,hprod,hsum]
  obtain ⟨t,ht,hr,hm,hbits⟩ := block_refines precisionInit s hsafe
  refine ⟨t,ht,?_,?_,?_,?_,hm,hbits⟩ <;> rw [hr] <;>
    simp [precisionInit,calculate,Arith.result,Arith.update,Arith.dst,natEval,rK,hk',Nat.mul_comm]

theorem power_body_runs {w : ℕ} (s : State w) (a k : ℕ)
    (ha : CleanRAMDecode.regVal s 19=a)
    (hk : CleanRAMDecode.regVal s 22=k+1)
    (hone : CleanRAMDecode.regVal s 23=1)
    (hf : 2*a<2^w) :
    ∃ t,Runs powerBody s t 5 ∧
      CleanRAMDecode.regVal t 19=2*a ∧ CleanRAMDecode.regVal t 22=k ∧
      CleanRAMDecode.regVal t 23=1 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hsafe : Safe w powerStep (CleanRAMDecode.regVal s) := by
    have hcnt : k<2^w := by
      have h := (s.get 22).isLt
      change CleanRAMDecode.regVal s 22<2^w at h
      omega
    simp [powerStep,Safe,Arith.result,Arith.update,Arith.dst,natEval,ha,hk,hone,hcnt,
      show a+a<2^w by omega]
  obtain ⟨t,ht,hr,hm,hbits⟩ := block_refines powerStep s hsafe
  refine ⟨t,ht,?_,?_,?_,hm,hbits⟩ <;> rw [hr] <;>
    simp [powerStep,calculate,Arith.result,Arith.update,Arith.dst,natEval,ha,hk,hone,two_mul]

theorem power_loop_runs {w : ℕ} (s : State w) (a k : ℕ)
    (ha : CleanRAMDecode.regVal s 19=a)
    (hk : CleanRAMDecode.regVal s 22=k)
    (hone : CleanRAMDecode.regVal s 23=1)
    (hf : a*2^k<2^w) :
    ∃ t,Runs powerLoop s t (6*k+1) ∧
      CleanRAMDecode.regVal t 19=a*2^k ∧ CleanRAMDecode.regVal t 22=0 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction k generalizing s a with
  | zero =>
    exact ⟨s,Runs.done hk,by simpa using ha,hk,rfl,rfl⟩
  | succ k ih =>
    have hpow : (2*a)*2^k=a*2^(k+1) := by rw [pow_succ]; ring
    have hfit : (2*a)*2^k<2^w := hpow ▸ hf
    have hdouble : 2*a<2^w := by
      have hp : 1≤2^k := Nat.succ_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) _)
      have hm := Nat.mul_le_mul_left (2*a) hp
      simp only [Nat.mul_one] at hm
      omega
    obtain ⟨u,hu,hua,huk,huone,hum,hub⟩ := power_body_runs s a k ha hk hone hdouble
    obtain ⟨t,ht,hta,htk,htm,htb⟩ := ih u (2*a) hua huk huone hfit
    have hgo : (s.get 22).val≠0 := by change CleanRAMDecode.regVal s 22≠0; omega
    refine ⟨t,?_,hta.trans hpow,htk,htm.trans hum,htb.trans hub⟩
    simpa [powerLoop,show 1+5+(6*k+1)=6*(k+1)+1 by omega] using Runs.more hgo hu ht

theorem precision_runs {w j : ℕ} (s : State w)
    (hj : 2≤j) (h2j : 2*j<2^w) (hJ : CleanLogIntRAM.RV s rJ=j)
    (hfit : 2^(4*bits j)<2^w) :
    ∃ t k,Runs precisionCode s t k ∧ k≤12*Nat.log2 j+24*bits j+35 ∧
      CleanRAMDecode.regVal t 19=scaleInt j ∧
      CleanRAMDecode.regVal t 20=4*bits j ∧
      (∀ r : CleanRAMMachine.Reg,r=17 ∨ r=18 ∨ r=31 → t.get r=s.get r) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,huk,_,_,_,_,hum,hub⟩ := normalize_runs (by omega : 0<j) h2j hJ
  have hbits : bits j=Nat.log2 j+8 := by simp [bits,max_eq_right hj]
  have hM : 4*(Nat.log2 j+8)<2^w := by
    rw [←hbits]
    exact (Nat.lt_two_pow_self (n:=4*bits j)).trans hfit
  obtain ⟨v,hv,hv20,hv22,hv19,hv23,hvm,hvb⟩ := precision_init_runs u (Nat.log2 j) huk hM
  rw [←hbits] at hv20 hv22
  obtain ⟨t,ht,ht19,_,htm,htb⟩ :=
    power_loop_runs v 1 (4*bits j) hv19 hv22 hv23 (by simpa using hfit)
  have hrun : Runs precisionCode s t
      (1+(1+(2*entryInit.length+1)+(12*Nat.log2 j+1))+(1+17+(6*(4*bits j)+1))) :=
    Runs.seq hu (Runs.seq hv ht)
  have h20 : CleanRAMDecode.regVal t 20=4*bits j :=
    (congrArg Fin.val (run_frame ht (by
      simp [powerLoop,powerBody,powerStep,block,preserves,preservesInstr,Arith.instr]))).trans hv20
  refine ⟨t,_,hrun,?_,by simpa [scaleInt] using ht19,h20,?_,htm.trans (hvm.trans hum),
    htb.trans (hvb.trans hub)⟩
  · rw [entryInit_length]; omega
  · intro r hr
    apply run_frame hrun
    rcases hr with rfl|rfl|rfl <;>
      simp [precisionCode,normalizeCode,entryInitCode,entryInit,scanLoop,scanBody,scan,
        precisionInit,powerLoop,powerBody,powerStep,block,preserves,preservesInstr,Arith.instr,
        rK,rP,rJ,rCond,rTmp,rOne]

-- Input n,L in registers 25,26; cap already clamped to at least 2 in 17.
def buildCode : Code := .seq (.prim (.bin .add rJ 25 26))
  (.seq precisionCode tableCode)

/-- Build the actual capped table with precision calculated from the
input dimensions. This is an executable composition of fixed blocks. -/
theorem build_runs (n L cap ptr spill : ℕ) (s : State (width n L))
    (hn : 1≤n) (hL : 2≤L) (hcap : cap≤n+L)
    (h25 : CleanRAMDecode.regVal s 25=n)
    (h26 : CleanRAMDecode.regVal s 26=L)
    (h17 : CleanRAMDecode.regVal s 17=max 2 cap)
    (h18 : CleanRAMDecode.regVal s 18=ptr)
    (h31 : CleanRAMDecode.regVal s 31=spill)
    (hp : ptr+max 2 cap+1<2^width n L) (hs : spill+5<2^width n L)
    (hsep : ptr+max 2 cap+1 ≤ spill ∨ spill+5≤ptr) :
    ∃ t k,Runs buildCode s t k ∧
      k≤(max 2 cap)*(200*bits (n+L))+36*bits (n+L)+51 ∧
      (∀ j ≤ max 2 cap,t.mem (encode _ (ptr+j))=
        encode _ (CleanCappedScore.tableLookup n L cap j)) ∧
      (∀ a : Word (width n L),Outside a ptr (max 2 cap+1) →
        Outside a spill 5 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  have hfit := source_entry_fits n L (n+L) (n+L) hn hL (by omega)
    (by omega) (by omega)
  have h2j := hfit.two_j
  have hb : bits (n+L)≤CleanScoreWidth.W n L :=
    CleanTableCost.bits_precision_le_word n L hn hL
  have hscale : 2^(4*bits (n+L))<2^width n L := by
    apply Nat.pow_lt_pow_right (by decide)
    unfold width
    have hb8 : 8≤bits (n+L) := by unfold bits; omega
    omega
  let u := (Instr.bin .add rJ 25 26).exec s
  have huJ : CleanLogIntRAM.RV u rJ=n+L := by
    change (CleanRAMArithmetic.add (s.get 25) (s.get 26)).val=_
    rw [add_exact _ _ (by change CleanRAMDecode.regVal s 25+CleanRAMDecode.regVal s 26<2^width n L; rw [h25,h26]; omega)]
    change CleanRAMDecode.regVal s 25+CleanRAMDecode.regVal s 26=_
    rw [h25,h26]
  obtain ⟨v,kv,hv,hkv,hv19,hv20,hvf,hvm,hvb⟩ :=
    precision_runs u (by omega) h2j huJ hscale
  have hv17 : CleanRAMDecode.regVal v 17=max 2 cap := by
    have hh := congrArg Fin.val (hvf 17 (Or.inl rfl))
    change CleanRAMDecode.regVal v 17=CleanRAMDecode.regVal u 17 at hh
    rw [hh]
    simpa [u,Instr.exec,rJ,at_put_other] using h17
  have hv18 : CleanRAMDecode.regVal v 18=ptr := by
    have hh := congrArg Fin.val (hvf 18 (Or.inr (Or.inl rfl)))
    change CleanRAMDecode.regVal v 18=CleanRAMDecode.regVal u 18 at hh
    rw [hh]
    simpa [u,Instr.exec,rJ,at_put_other] using h18
  have hv31 : CleanRAMDecode.regVal v 31=spill := by
    have hh := congrArg Fin.val (hvf 31 (Or.inr (Or.inr rfl)))
    change CleanRAMDecode.regVal v 31=CleanRAMDecode.regVal u 31 at hh
    rw [hh]
    simpa [u,Instr.exec,rJ,at_put_other] using h31
  obtain ⟨t,kt,ht,hkt,htm,htf,htb⟩ :=
    source_table_runs n L cap ptr spill v hn hL hcap hv17 hv18 hv19 hv20 hv31 hp hs hsep
  have hlog : Nat.log2 (n+L)≤bits (n+L) := by
    simp [bits,max_eq_right (by omega : 2≤n+L)]
  refine ⟨t,1+1+(1+kv+kt),Runs.seq (Runs.prim _ s) (Runs.seq hv ht),
    by omega,htm,?_,htb.trans hvb⟩
  intro a ha ha'
  exact (htf a ha ha').trans (congrFun hvm a)

/-- The extra RAM dispatches, precision initialization, spill and store
instructions are bounded by a universal multiple of the existing
source-level table-work account. -/
theorem build_cost_le_work (n L cap : ℕ) :
    (max 2 cap)*(200*bits (n+L))+36*bits (n+L)+51≤
      6*CleanLogArray.work n L cap := by
  have hb : 8≤bits (n+L) := by unfold bits; omega
  have hc : 2 ≤ max 2 cap := le_max_left _ _
  unfold CleanLogArray.work
  rw [CleanTableCost.entryWork_eq]
  nlinarith

/-- The actual shared cap satisfies a uniform linear RAM table bound;
neither the unknown true genome length nor accepted-candidate
assumptions enter this cost. -/
theorem shared_build_runs {L K : ℕ} (n t ptr spill : ℕ)
    (es : List (CleanObservedGraph.Arc L K))
    (isRep : CleanObservedGraph.Arc L K → Bool) (accepted : Bool)
    (s : State (width n L))
    (hL : 2≤L) (hn : L≤n)
    (h25 : CleanRAMDecode.regVal s 25=n)
    (h26 : CleanRAMDecode.regVal s 26=L) :
    let cap := CleanSharedLogScan.sharedCap L n t
      (CleanSharedLogScan.capForLarge n t es isRep accepted)
    CleanRAMDecode.regVal s 17=max 2 cap →
    CleanRAMDecode.regVal s 18=ptr →
    CleanRAMDecode.regVal s 31=spill →
    ptr+max 2 cap+1<2^width n L →
    spill+5<2^width n L →
    (ptr+max 2 cap+1 ≤ spill ∨ spill+5≤ptr) →
    ∃ u k,Runs buildCode s u k ∧
      k≤(6*513*(CleanGuardSuccess.workK+6))*n*L ∧
      (∀ j ≤ max 2 cap,u.mem (encode _ (ptr+j))=
        encode _ (CleanCappedScore.tableLookup n L cap j)) ∧
      (∀ a : Word (width n L),Outside a ptr (max 2 cap+1) →
        Outside a spill 5 → u.mem a=s.mem a) ∧ u.bits=s.bits := by
  dsimp only
  intro h17 h18 h31 hp hs hsep
  let large := CleanSharedLogScan.capForLarge n t es isRep accepted
  let cap := CleanSharedLogScan.sharedCap L n t large
  have hl : large.getD 0≤n := by
    cases he : large with
    | none => simp
    | some h =>
      have hc := (CleanActualScanBounds.cap_some n t es isRep accepted h he).1
      simpa using hc
  have hr := CleanLinearRuntime.nearRmax_le_half L n t
  have hc : cap≤n+L := by unfold cap CleanSharedLogScan.sharedCap; omega
  obtain ⟨u,k,hu,hk,hm,hf,hb⟩ :=
    build_runs n L cap ptr spill s (by omega) hL hc h25 h26 h17 h18 h31 hp hs hsep
  have hwork := CleanActualScanBounds.shared_table_work_le n t es isRep accepted hL hn
  refine ⟨u,k,hu,?_,hm,hf,hb⟩
  calc
    k ≤ 6*CleanLogArray.work n L cap := hk.trans (build_cost_le_work n L cap)
    _ ≤ _ := by
      change CleanLogArray.work n L cap≤_ at hwork
      have hh := Nat.mul_le_mul_left 6 hwork
      convert hh using 1; ring

#print axioms build_cost_le_work
#print axioms shared_build_runs
#print axioms build_runs
#print axioms precision_init_runs
#print axioms power_loop_runs
#print axioms precision_runs
#print axioms source_entry_fits
#print axioms source_table_runs
#print axioms logInt_zero
#print axioms zero_runs
#print axioms table_runs
#print axioms loop_runs
#print axioms entry_preserves
#print axioms body_runs
end AssemblyP1.CleanRAMLogTable
