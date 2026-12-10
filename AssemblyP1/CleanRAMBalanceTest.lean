import AssemblyP1.CleanRAMBalanceInit

/-! The final balance decision reads each initialized balance word once.
The flag accumulates conjunction of equality with the offset. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBalanceTest
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM CleanSignedBalanceOffset CleanLargeCountVector
open CleanArrayFold CleanArrayFlow CleanObservedGraph

-- Reuse the offset setup, then initialize the acceptance flag.
def testSetup : List Arith := CleanRAMBalanceInit.setup ++ [.imm 20 1]
def testArith : List Arith :=
  [.bin .eq 19 19 15,.bin .mul 20 20 19,
   .bin .add 13 13 10,.bin .sub 14 14 10]
def testBody : Code :=
  .seq (.prim (.load 19 13)) (block (testArith.map Arith.instr))
def testLoop : Code := .loop 14 testBody
def testCode : Code := .seq (block (testSetup.map Arith.instr)) testLoop
def code : Code := .seq CleanRAMBalanceInit.code testCode

structure TestReady {w : ℕ} (s : State w) (dst left M flag : ℕ) : Prop where
  ptr : regVal s 13=dst
  count : regVal s 14=left
  offset : regVal s 15=M
  one : regVal s 10=1
  accept : regVal s 20=flag
  flagBound : flag≤1

theorem test_setup_runs {w : ℕ} (s : State w) (base K n h : ℕ)
    (hb : regVal s 6=base) (hK : regVal s 16=K)
    (hn : regVal s 17=n) (hh : regVal s 18=h)
    (h1 : regVal s 10=1) (hfit : n*h+h<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (testSetup.map Arith.instr)) s t 15 ∧
      TestReady t base K (n*h+h) 1 ∧ t.mem=s.mem := by
  have hb' : base<2^w := hb ▸ (s.get 6).isLt
  have hK' : K<2^w := hK ▸ (s.get 16).isLt
  have h0 : 0<2^w := by omega
  have hp : n*h<2^w := by omega
  have hs : Safe w testSetup (regVal s) := by
    simp [testSetup,CleanRAMBalanceInit.setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hb,hK,hn,hh,h0,hb',hK',hp,hfit,hw]
  obtain ⟨t,ht,hr,hm,_⟩ := block_refines testSetup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,by omega⟩,hm⟩ <;> rw [hr] <;>
    simp [testSetup,CleanRAMBalanceInit.setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hK,hn,hh,h1]

theorem test_body_runs {w : ℕ} (s : State w) (dst left M flag : ℕ)
    (hr : TestReady s dst (left+1) M flag) (hd : dst+1<2^w) (hw : 1<2^w) :
    ∃ t,Runs testBody s t 11 ∧
      TestReady t (dst+1) left M
        (flag*(if s.mem (encode w dst)=encode w M then 1 else 0)) ∧ t.mem=s.mem := by
  let u := (Instr.load 19 13).exec s
  let v := (s.mem (encode w dst)).val
  have hu19 : regVal u 19=v := by
    change (s.mem (s.get 13)).val=v
    rw [get_of_regVal s 13 dst hr.ptr (by omega)]
  have hu13 : regVal u 13=dst := by simpa [u,Instr.exec,at_put_other] using hr.ptr
  have hu14 : regVal u 14=left+1 := by simpa [u,Instr.exec,at_put_other] using hr.count
  have hu15 : regVal u 15=M := by simpa [u,Instr.exec,at_put_other] using hr.offset
  have hu10 : regVal u 10=1 := by simpa [u,Instr.exec,at_put_other] using hr.one
  have hu20 : regVal u 20=flag := by simpa [u,Instr.exec,at_put_other] using hr.accept
  have hM : M<2^w := hu15 ▸ (u.get 15).isLt
  have hleft : left<2^w := by
    have h : regVal u 14<2^w := (u.get 14).isLt
    rw [hu14] at h
    omega
  have hbound := hr.flagBound
  have hprod : (if v=M then flag else 0)≤1 := by split <;> omega
  have hprodFit : (if v=M then flag else 0)<2^w := by split <;> omega
  have heq : (if v=M then 1 else 0)<2^w := by split <;> omega
  have hsub : left+1-1<2^w := by omega
  have hs : Safe w testArith (regVal u) := by
    simp [testArith,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hu19,hu13,hu14,hu15,hu10,hu20,heq,hprodFit,hd,hleft]
  obtain ⟨t,ht,htregs,htmem,_⟩ := block_refines testArith u hs
  have hwEq : (s.mem (encode w dst)=encode w M) ↔ v=M := by
    constructor
    · intro h
      change (s.mem (encode w dst)).val=M
      rw [h,encode_exact _ _ hM]
    · intro h
      apply Fin.ext
      rw [encode_exact _ _ hM]
      exact h
  have hrun : Runs testBody s t 11 := Runs.seq (Runs.prim (.load 19 13) s) ht
  refine ⟨t,hrun,⟨?_,?_,?_,?_,?_,?_⟩,htmem⟩
  all_goals try rw [htregs]
  all_goals simp [testArith,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hu19,hu13,hu14,hu15,hu10,hu20,hwEq,hprod]

theorem test_loop_runs {w : ℕ} (s : State w) (dst count M flag : ℕ)
    (hr : TestReady s dst count M flag) (hd : dst+count<2^w) (hw : 1<2^w) :
    ∃ t,Runs testLoop s t (12*count+1) ∧ t.mem=s.mem ∧
      (regVal t 20=1 ↔ flag=1 ∧ ∀ i<count,s.mem (encode w (dst+i))=encode w M) := by
  induction count generalizing s dst flag with
  | zero =>
    refine ⟨s,Runs.done hr.count,rfl,?_⟩
    rw [hr.accept]
    simp
  | succ count ih =>
    have hgo : (s.get 14).val≠0 := by change regVal s 14≠0; rw [hr.count]; omega
    obtain ⟨u,hu,hur,hum⟩ := test_body_runs s dst count M flag hr (by omega) hw
    obtain ⟨t,ht,htm,hresult⟩ := ih u (dst+1) _ hur (by omega)
    refine ⟨t,?_,htm.trans hum,?_⟩
    · simpa [testLoop,show 1+11+(12*count+1)=12*(count+1)+1 by omega]
        using Runs.more hgo hu ht
    · rw [hresult,hum]
      constructor
      · rintro ⟨hf,ha⟩
        have hhead : s.mem (encode w dst)=encode w M := by
          by_contra he
          simp [he] at hf
        have hf' : flag=1 := by simpa [hhead] using hf
        refine ⟨hf',?_⟩
        intro i hi
        cases i with
        | zero => simpa using hhead
        | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha i (by omega)
      · rintro ⟨hf,ha⟩
        have hhead : s.mem (encode w dst)=encode w M := by simpa using ha 0 (by omega)
        refine ⟨by simp [hf,hhead],?_⟩
        intro i hi
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha (i+1) (by omega)

theorem source_test_runs {n L h K : ℕ} (s : State (width n L))
    (base : ℕ) (xs : Weighted L K)
    (hL : 2≤L) (hh : h≤n) (hb : base+K<2^width n L)
    (hbreg : regVal s 6=base) (hK : regVal s 16=K)
    (hn : regVal s 17=n) (hheight : regVal s 18=h) (h1 : regVal s 10=1)
    (hbal : BalMem s base (n*h+h) K
      (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp)))
    (hbound : Bound K (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp)) (n*h)) :
    ∃ t,Runs testCode s t (12*K+17) ∧ t.mem=s.mem ∧
      (regVal t 20=1 ↔ balanced K (indexedWeights xs)=true) := by
  have hfit := two_mul_offset_fit n L h hL hh
  have hw : 1<2^width n L := by
    have hw' := filter_bound_fit n L hL
    have hn' : 32*(n+L)*(n+L)+32*(n+L)≥2 := by nlinarith
    omega
  obtain ⟨u,hu,hur,hum⟩ := test_setup_runs s base K n h hbreg hK hn hheight h1 (by omega) hw
  obtain ⟨t,ht,htm,hresult⟩ := test_loop_runs u base K (n*h+h) 1 hur hb hw
  refine ⟨t,?_,htm.trans hum,?_⟩
  · simpa [testCode,show 1+15+(12*K+1)=12*K+17 by omega] using Runs.seq hu ht
  · rw [hresult,hum,balanced_iff]
    simp only [true_and]
    have hv (v : Fin K) :
        (s.mem (encode _ (base+v.val))=encode _ (n*h+h)) ↔
        flow v (indexedWeights xs)=0 := by
      let z := (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp))[v.val]!
      have hz : z=flow v (indexedWeights xs) := zero_fold_at _ _ v
      have hzb : |z|≤((n*h : ℕ) : ℤ) := hbound v
      have hzM := (offset_abs_bounds (h:=h) (n:=n) z hzb).1
      have hshift := shift_eq hzM
      have hsfit := (shift_actual_fits n L h hL hh z hzb).1
      have hm := hbal v
      change s.mem (encode _ (base+v.val))=encode _ (shift (n*h+h) z) at hm
      rw [hm,←hz]
      constructor
      · intro he
        have he' := congrArg Fin.val he
        rw [encode_exact _ _ hsfit,encode_exact _ _ (by omega : n*h+h<2^width n L)] at he'
        rw [he'] at hshift
        omega
      · intro he
        rw [he]
        have hs : shift (n*h+h) 0=n*h+h := by
          unfold shift
          rw [zero_add,Int.toNat_natCast]
        rw [hs]
    constructor
    · intro ha v
      exact (hv v).mp (ha v.val v.isLt)
    · intro ha i hi
      exact (hv ⟨i,hi⟩).mpr (ha ⟨i,hi⟩)

theorem scan_preserves (r : Reg) (hr : r∈[(6 : Reg),10,16,17,18]) :
    preserves r CleanRAMBalanceInit.code := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;>
    simp [CleanRAMBalanceInit.code,CleanRAMBalanceInit.initCode,CleanRAMBalanceInit.setup,
      CleanRAMBalanceInit.fillLoop,CleanRAMBalanceInit.fillBody,CleanRAMBalanceInit.fillInstrs,
      scanCode,scanBody,scanStep,CleanRAMGraphBalance.updateCode,CleanRAMGraphBalance.updateInstrs,
      rRem,rPtr,rBase,rTmp,rOne,rTwo,rThree,CleanRAMGraphBalance.rI,CleanRAMGraphBalance.rJ,
      CleanRAMGraphBalance.rW,CleanRAMGraphBalance.rVal,block,preserves,preservesInstr,Arith.instr]

/-- Full balance decision, including initialization and the final read-only
zero test. The input edge vector is supplied in its explicit flat format. -/
theorem balanced_runs {n L h K : ℕ} (s : State (width n L))
    (base ptr : ℕ) (xs : Weighted L K)
    (hL : 2≤L) (hh : h≤n)
    (hb : base+K<2^width n L) (hp : ptr+3*xs.length<2^width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hxs : xs.length≤n) (hweight : ∀ p∈xs,p.2≤h)
    (hr : Ready s base ptr xs.length) (hK : regVal s 16=K)
    (hn : regVal s 17=n) (hheight : regVal s 18=h)
    (hflat : FlatEdges s ptr (recordOf xs)) :
    ∃ t,Runs code s t (20*K+34*xs.length+35) ∧
      (regVal t 20=1 ↔ balanced K (indexedWeights xs)=true) ∧
      (∀ a : Word (width n L),Outside a base K → t.mem a=s.mem a) ∧
      FlatEdges t ptr (recordOf xs) := by
  obtain ⟨u,hu,hub,huBound,huf,huflat⟩ :=
    CleanRAMBalanceInit.initialized_scan_runs s base ptr xs hL hh hb hp hdisj
      hxs hweight hr hK hn hheight hflat
  have hreg (r : Reg) (he : r∈[(6 : Reg),10,16,17,18]) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu (scan_preserves r he))
  obtain ⟨t,ht,htm,hresult⟩ := source_test_runs u base xs hL hh hb
    ((hreg 6 (by decide)).trans hr.base) ((hreg 16 (by decide)).trans hK)
    ((hreg 17 (by decide)).trans hn) ((hreg 18 (by decide)).trans hheight)
    ((hreg 10 (by decide)).trans hr.one) hub huBound
  refine ⟨t,?_,hresult,?_,?_⟩
  · simpa [code,show 1+(8*K+34*xs.length+17)+(12*K+17)=20*K+34*xs.length+35 by omega]
      using Runs.seq hu ht
  · intro a ha
    exact (congrFun htm a).trans (huf a ha)
  · apply flat_edges_congr (base:=base) (recordOf xs) huflat
    · intro a _
      exact congrFun htm a
    · have hlen : (recordOf xs).length=xs.length := by simp [recordOf]
      rw [hlen]
      exact regions_disjoint_encode (le_of_lt hb) (le_of_lt hp) hdisj

#print axioms balanced_runs
#print axioms source_test_runs
end AssemblyP1.CleanRAMBalanceTest

