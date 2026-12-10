import AssemblyP1.CleanBalanceScanRAM
import AssemblyP1.CleanRAMNumeric
import AssemblyP1.CleanRAMCopy

/-! Fixed initialization of the shifted balance array, followed by the
verified edge scan. No preinitialized balance words are assumed. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBalanceInit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM CleanSignedBalanceOffset CleanLargeCountVector
open CleanArrayFold CleanObservedGraph

-- 13 fill pointer, 14 remaining, 15 offset; 16 K, 17 n, 18 h.
def setup : List Arith :=
  [.imm 13 0,.bin .add 13 6 13,.imm 14 0,.bin .add 14 16 14,
   .bin .mul 15 17 18,.bin .add 15 15 18]
def fillInstrs : List Instr :=
  [.store 13 15,.bin .add 13 13 10,.bin .sub 14 14 10]
def fillBody : Code := block fillInstrs
def fillLoop : Code := .loop 14 fillBody
def initCode : Code := .seq (block (setup.map Arith.instr)) fillLoop
def code : Code := .seq initCode scanCode

structure FillReady {w : ℕ} (s : State w) (dst left M : ℕ) : Prop where
  pointer : regVal s 13=dst
  count : regVal s 14=left
  offset : regVal s 15=M
  one : regVal s 10=1

theorem setup_runs {w : ℕ} (s : State w) (base K n h : ℕ)
    (hb : regVal s 6=base) (hK : regVal s 16=K)
    (hn : regVal s 17=n) (hh : regVal s 18=h)
    (h1 : regVal s 10=1) (hfit : n*h+h<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 13 ∧
      FillReady t base K (n*h+h) ∧ t.mem=s.mem := by
  have hb' : base<2^w := hb ▸ (s.get 6).isLt
  have hK' : K<2^w := hK ▸ (s.get 16).isLt
  have h0 : 0<2^w := by omega
  have hp : n*h<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hb,hK,hn,hh,h0,hb',hK',hp,hfit]
  obtain ⟨t,ht,hr,hm,_⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm⟩ <;> rw [hr] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hK,hn,hh,h1]

theorem fill_body_runs {w : ℕ} (s : State w) (dst left M : ℕ)
    (hr : FillReady s dst (left+1) M) (hd : dst+1<2^w) :
    ∃ t,Runs fillBody s t 7 ∧ FillReady t (dst+1) left M ∧
      t.mem (encode w dst)=encode w M ∧
      (∀ a : Word w,a≠encode w dst → t.mem a=s.mem a) := by
  let p := (Instr.store 13 15).exec s
  let q := (Instr.bin .add 13 13 10).exec p
  let t := (Instr.bin .sub 14 14 10).exec q
  have hp13 : regVal p 13=dst := hr.pointer
  have hp14 : regVal p 14=left+1 := hr.count
  have hp15 : regVal p 15=M := hr.offset
  have hp10 : regVal p 10=1 := hr.one
  have hq13 : regVal q 13=dst+1 := by
    change (CleanRAMArithmetic.add (p.get 13) (p.get 10)).val=_
    rw [add_exact _ _ (by change regVal p 13+regVal p 10<2^w; rw [hp13,hp10]; exact hd)]
    change regVal p 13+regVal p 10=_
    rw [hp13,hp10]
  have hq14 : regVal q 14=left+1 := by simpa [q,Instr.exec,at_put_other] using hp14
  have hq10 : regVal q 10=1 := by simpa [q,Instr.exec,at_put_other] using hp10
  have ht14 : regVal t 14=left := by
    change (CleanRAMArithmetic.sub (q.get 14) (q.get 10)).val=_
    rw [sub_exact]
    change regVal q 14-regVal q 10=_
    rw [hq14,hq10]
    omega
  have hready : FillReady t (dst+1) left M :=
    ⟨by simpa [t,Instr.exec,at_put_other] using hq13,ht14,
     by simpa [t,q,Instr.exec,at_put_other] using hp15,
     by simpa [t,Instr.exec,at_put_other] using hq10⟩
  have ha := get_of_regVal s 13 dst hr.pointer (by omega)
  have hM : M<2^w := hr.offset ▸ (s.get 15).isLt
  have hz := get_of_regVal s 15 M hr.offset hM
  have hmem : t.mem=Function.update s.mem (encode w dst) (encode w M) := by
    change Function.update s.mem (s.get 13) (s.get 15)=_
    rw [ha,hz]
  refine ⟨t,block_runs fillInstrs s,hready,?_,?_⟩
  · rw [hmem,Function.update_self]
  · intro a he
    rw [hmem,Function.update_of_ne he]

theorem fill_loop_runs {w : ℕ} (s : State w) (dst count M : ℕ)
    (hr : FillReady s dst count M) (hd : dst+count<2^w) :
    ∃ t,Runs fillLoop s t (8*count+1) ∧
      (∀ i<count,t.mem (encode w (dst+i))=encode w M) ∧
      (∀ a : Word w,Outside a dst count → t.mem a=s.mem a) := by
  induction count generalizing s dst with
  | zero =>
    exact ⟨s,Runs.done hr.count,fun i hi=>by omega,fun _ _=>rfl⟩
  | succ count ih =>
    have hgo : (s.get 14).val≠0 := by change regVal s 14≠0; rw [hr.count]; omega
    obtain ⟨u,hu,hur,hhead,hframe⟩ := fill_body_runs s dst count M hr (by omega)
    obtain ⟨t,ht,htc,htf⟩ := ih u (dst+1) hur (by omega)
    have he : (encode w dst).val=dst := encode_exact _ _ (by omega)
    refine ⟨t,?_,?_,?_⟩
    · have hrun := Runs.more hgo hu ht
      simpa [fillLoop,show ∀ c : ℕ,1+7+(8*c+1)=8*(c+1)+1 by omega] using hrun
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [htf _ (by left; omega),hhead]
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htc j (by omega)
    · intro a ha
      have ho : Outside a (dst+1) count := by unfold Outside at *; omega
      rw [htf _ ho,hframe]
      intro he'
      have hv := congrArg Fin.val he'
      rw [he] at hv
      unfold Outside at ha
      omega

theorem init_preserves (r : Reg) (hr : r∈[rRem,rPtr,rBase,rOne,rTwo,rThree]) :
    preserves r initCode := by
  simp [rRem,rPtr,rBase,rOne,rTwo,rThree] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [initCode,setup,fillLoop,fillBody,fillInstrs,block,preserves,preservesInstr,Arith.instr]

theorem init_runs {w : ℕ} (s : State w) (base ptr K n h m : ℕ)
    (hr : Ready s base ptr m) (hK : regVal s 16=K)
    (hn : regVal s 17=n) (hh : regVal s 18=h)
    (hf : n*h+h<2^w) (hb : base+K<2^w) :
    ∃ t,Runs initCode s t (8*K+15) ∧ Ready t base ptr m ∧
      (∀ v : Fin K,t.mem (encode w (base+v.val))=encode w (n*h+h)) ∧
      (∀ a : Word w,Outside a base K → t.mem a=s.mem a) := by
  obtain ⟨u,hu,hur,hum⟩ := setup_runs s base K n h hr.base hK hn hh hr.one hf
  obtain ⟨t,ht,htc,htf⟩ := fill_loop_runs u base K (n*h+h) hur hb
  have ht' : Runs initCode s t (8*K+15) := by
    simpa [initCode,show 1+13+(8*K+1)=8*K+15 by omega] using Runs.seq hu ht
  have hreg (r : Reg) (he : r∈[rRem,rPtr,rBase,rOne,rTwo,rThree]) :
      regVal t r=regVal s r := congrArg Fin.val (run_frame ht' (init_preserves r he))
  refine ⟨t,ht',⟨(hreg _ (by decide)).trans hr.rem,
      (hreg _ (by decide)).trans hr.ptr,(hreg _ (by decide)).trans hr.base,
      (hreg _ (by decide)).trans hr.one,(hreg _ (by decide)).trans hr.two,
      (hreg _ (by decide)).trans hr.three⟩,fun v=>htc v.val v.isLt,?_⟩
  intro a ha
  exact (htf a ha).trans (congrFun hum a)

theorem initialized_scan_runs {n L h K : ℕ} (s : State (width n L))
    (base ptr : ℕ) (xs : Weighted L K)
    (hL : 2≤L) (hh : h≤n)
    (hb : base+K<2^width n L) (hp : ptr+3*xs.length<2^width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hxs : xs.length≤n) (hweight : ∀ p∈xs,p.2≤h)
    (hr : Ready s base ptr xs.length) (hK : regVal s 16=K)
    (hn : regVal s 17=n) (hheight : regVal s 18=h)
    (hflat : FlatEdges s ptr (recordOf xs)) :
    ∃ t,Runs code s t (8*K+34*xs.length+17) ∧
      BalMem t base (n*h+h) K
        (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp)) ∧
      Bound K (foldUpdates K (indexedWeights xs) (Array.replicate K 0) (by simp)) (n*h) ∧
      (∀ a : Word (width n L),Outside a base K → t.mem a=s.mem a) ∧
      FlatEdges t ptr (recordOf xs) := by
  have hf := two_mul_offset_fit n L h hL hh
  obtain ⟨u,hu,hur,hzero,huf⟩ :=
    init_runs s base ptr K n h xs.length hr hK hn hheight (by omega) hb
  have huFrame : ∀ a : Word (width n L),
      (∀ v : Fin K,a≠encode _ (base+v.val)) → u.mem a=s.mem a := by
    intro a ha
    apply huf
    unfold Outside
    by_contra he
    push Not at he
    let v : Fin K := ⟨a.val-base,by omega⟩
    apply ha v
    apply Fin.ext
    rw [encode_exact _ _ (by have := v.isLt; omega)]
    dsimp [v]
    omega
  have hflatU : FlatEdges u ptr (recordOf xs) := by
    apply flat_edges_congr (recordOf xs) hflat huFrame
    have hlen : (recordOf xs).length=xs.length := by simp [recordOf]
    rw [hlen]
    exact regions_disjoint_encode (le_of_lt hb) (le_of_lt hp) hdisj
  obtain ⟨t,ht,htb,htbound,htf,htflat⟩ :=
    scan_zero_matches hL hh u base ptr xs (le_of_lt hb) hp hdisj hxs hweight hur hzero hflatU
  refine ⟨t,?_,htb,htbound,?_,htflat⟩
  · simpa [code,show 1+(8*K+15)+(34*xs.length+1)=8*K+34*xs.length+17 by omega]
      using Runs.seq hu ht
  · intro a ha
    have hne (v : Fin K) : a≠encode _ (base+v.val) := by
      intro he
      have hv := congrArg Fin.val he
      rw [encode_exact _ _ (by have := v.isLt; omega)] at hv
      unfold Outside at ha
      have := v.isLt
      omega
    exact (htf a hne).trans (huf a ha)

#print axioms initialized_scan_runs
end AssemblyP1.CleanRAMBalanceInit

