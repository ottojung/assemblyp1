import AssemblyP1.CleanRAMACTable
import AssemblyP1.CleanTrieFIFO
import AssemblyP1.CleanRAMTrieSeparation

/-! Actual one-letter FIFO enqueue. A nonnull child gets the next
consecutive ID; the pointer goes to the queue and its parent and last
letter go into the new raw row. Null children write a zero ID word. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFlattenChild
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame CleanRAMPlacement
open CleanFixedTrie CleanTrieFlatten CleanTrieFIFO
open CleanRAMTrieLookup

-- 19 current raw row, 20 queue tail address, 21 next raw row address,
-- 22 next ID, 24 source trie pointer, 25 current ID, 27 one, 28 six.
-- Scratch 23 output field address, 26 letter, 5 child, 6 address.
structure Ready {w : ℕ} (s : State w) (q raw i p dst next : ℕ) : Prop where
  row : regVal s 19=raw+6*i
  queueTail : regVal s 20=q+next
  rawTail : regVal s 21=raw+6*next
  nextReg : regVal s 22=next
  ptr : regVal s 24=p
  indexReg : regVal s 25=i
  one : regVal s 27=1
  six : regVal s 28=6
  -- dst is the terminal output pointer, left untouched.
  term : regVal s 29=dst

def setup (a : Fin 4) : List Arith :=
  [.imm 26 a.val,.imm 23 (2+a.val),.bin .add 23 19 23,.bin .add 6 24 26]
def readCode (a : Fin 4) : Code :=
  .seq (block ((setup a).map Arith.instr)) (.prim (.load 5 6))
def enqueueHead : List Instr :=
  [.store 20 5,.store 21 25,.bin .add 6 21 27,.store 6 26,
    .bin .add 22 22 27,.store 23 22]
def advance : List Arith :=
  [.bin .add 20 20 27,.bin .add 21 21 28]
def yesCode : Code := .seq (block enqueueHead) (block (advance.map Arith.instr))
def code (a : Fin 4) : Code :=
  .seq (readCode a) (.branch 5 yesCode (.prim (.store 23 5)))

def outputMemory {w : ℕ} (m : Mem w) (q raw i next childPtr : ℕ) (a : Fin 4) : Mem w :=
  if childPtr=0 then Function.update m (encode w (raw+6*i+2+a.val)) (encode w 0)
  else Function.update
    (Function.update
      (Function.update
        (Function.update m (encode w (q+next)) (encode w childPtr))
        (encode w (raw+6*next)) (encode w i))
      (encode w (raw+6*next+1)) (encode w a.val))
    (encode w (raw+6*i+2+a.val)) (encode w (next+1))

theorem read_runs {w : ℕ} (s : State w) (q raw i p dst next : ℕ) (a : Fin 4)
    (hr : Ready s q raw i p dst next)
    (hraw : raw+6*i+6<2^w) (hp : p+8<2^w) :
    ∃ t,Runs (readCode a) s t 11 ∧ Ready t q raw i p dst next ∧
      regVal t 26=a.val ∧ regVal t 23=raw+6*i+2+a.val ∧
      t.get 5=s.mem (encode w (p+a.val)) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have ha := a.isLt
  have haW : a.val<2^w := by omega
  have h2 : 2+a.val<2^w := by omega
  have haddr : raw+6*i+(2+a.val)<2^w := by omega
  have hsrc : p+a.val<2^w := by omega
  have hs : Safe w (setup a) (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.row,hr.ptr,haW,h2,haddr,hsrc]
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines (setup a) s hs
  have hu6 : regVal u 6=p+a.val := by
    rw [hv]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.ptr]
  have hu23 : regVal u 23=raw+6*i+2+a.val := by
    rw [hv]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.row,Nat.add_assoc]
  have hu26 : regVal u 26=a.val := by
    rw [hv]
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst]
  let t := (Instr.load 5 6).exec u
  have hrun : Runs (readCode a) s t 11 := Runs.seq hu (Runs.prim _ _)
  have hreg (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠23 ∧ r≠26) :
      regVal t r=regVal s r := by
    apply congrArg Fin.val (run_frame hrun _)
    simp [readCode,setup,block,preserves,preservesInstr,Arith.instr,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2]
  have hread : t.get 5=s.mem (encode w (p+a.val)) := by
    change u.mem (u.get 6)=_
    rw [get_of_regVal u 6 _ hu6 hsrc,hm]
  exact ⟨t,hrun,⟨(hreg 19 (by decide)).trans hr.row,(hreg 20 (by decide)).trans hr.queueTail,
    (hreg 21 (by decide)).trans hr.rawTail,(hreg 22 (by decide)).trans hr.nextReg,
    (hreg 24 (by decide)).trans hr.ptr,(hreg 25 (by decide)).trans hr.indexReg,
    (hreg 27 (by decide)).trans hr.one,(hreg 28 (by decide)).trans hr.six,
    (hreg 29 (by decide)).trans hr.term⟩,
    by simpa [t,Instr.exec,at_put_other] using hu26,
    by simpa [t,Instr.exec,at_put_other] using hu23,hread,hm,hb⟩

theorem head_runs {w : ℕ} (s : State w) (q raw i p dst next childPtr : ℕ)
    (a : Fin 4) (hr : Ready s q raw i p dst next)
    (hnext : i<next) (hq : q+next+1<2^w) (hraw : raw+6*(next+1)<2^w)
    (_hc : childPtr<2^w) (h5 : s.get 5=encode w childPtr)
    (h23 : regVal s 23=raw+6*i+2+a.val) (h26 : regVal s 26=a.val) :
    ∃ t,Runs (block enqueueHead) s t 13 ∧
      regVal t 22=next+1 ∧ regVal t 20=q+next ∧ regVal t 21=raw+6*next ∧
      t.mem=Function.update
        (Function.update
          (Function.update
            (Function.update s.mem (encode w (q+next)) (encode w childPtr))
            (encode w (raw+6*next)) (encode w i))
          (encode w (raw+6*next+1)) (encode w a.val))
        (encode w (raw+6*i+2+a.val)) (encode w (next+1)) ∧
      t.bits=s.bits := by
  have ha := a.isLt
  have h20 := get_of_regVal s 20 _ hr.queueTail (by omega)
  have h21 := get_of_regVal s 21 _ hr.rawTail (by omega)
  have h25 := get_of_regVal s 25 _ hr.indexReg (by omega)
  have h26' := get_of_regVal s 26 _ h26 (by omega)
  have h23' := get_of_regVal s 23 _ h23 (by omega)
  let u := (Instr.store 20 5).exec s
  let v := (Instr.store 21 25).exec u
  have hum : u.mem=Function.update s.mem (encode w (q+next)) (encode w childPtr) := by
    change Function.update s.mem (s.get 20) (s.get 5)=_
    rw [h20,h5]
  have hvm : v.mem=Function.update u.mem (encode w (raw+6*next)) (encode w i) := by
    change Function.update u.mem (s.get 21) (s.get 25)=_
    rw [h21,h25]
  let x := (Instr.bin .add 6 21 27).exec v
  have hx6 : regVal x 6=raw+6*next+1 := by
    change (CleanRAMArithmetic.add (s.get 21) (s.get 27)).val=_
    rw [add_exact _ _ (by change regVal s 21+regVal s 27<2^w; rw [hr.rawTail,hr.one]; omega)]
    exact congrArg₂ (·+·) hr.rawTail hr.one
  let y := (Instr.store 6 26).exec x
  have hym : y.mem=Function.update v.mem (encode w (raw+6*next+1)) (encode w a.val) := by
    change Function.update v.mem (x.get 6) (x.get 26)=_
    rw [get_of_regVal x 6 _ hx6 (by omega)]
    rw [show x.get 26=s.get 26 by simp [x,Instr.exec,get_put_other]; rfl]
    rw [h26']
  let z := (Instr.bin .add 22 22 27).exec y
  have hy22 : regVal y 22=next := by
    change regVal x 22=next
    simpa [x,Instr.exec,at_put_other] using (show regVal v 22=next from hr.nextReg)
  have hy27 : regVal y 27=1 := by
    change regVal x 27=1
    simpa [x,Instr.exec,at_put_other] using (show regVal v 27=1 from hr.one)
  have hz22 : regVal z 22=next+1 := by
    change (CleanRAMArithmetic.add (y.get 22) (y.get 27)).val=_
    rw [add_exact _ _ (by change regVal y 22+regVal y 27<2^w; omega)]
    exact congrArg₂ (·+·) hy22 hy27
  let t := (Instr.store 23 22).exec z
  have hz23 : z.get 23=s.get 23 := by
    rw [show z.get 23=y.get 23 by simp [z,Instr.exec,get_put_other]]
    change x.get 23=s.get 23
    simp [x,Instr.exec,get_put_other]; rfl
  have htm : t.mem=Function.update y.mem (encode w (raw+6*i+2+a.val)) (encode w (next+1)) := by
    change Function.update y.mem (z.get 23) (z.get 22)=_
    rw [hz23,h23',get_of_regVal z 22 _ hz22 (by omega)]
  have hrun : Runs (block enqueueHead) s t 13 := block_runs _ _
  have hframe (r : Reg) (hr : r≠6 ∧ r≠22) : regVal t r=regVal s r := by
    apply congrArg Fin.val (run_frame hrun _)
    simp [enqueueHead,block,preserves,preservesInstr,hr.1,hr.2]
  exact ⟨t,hrun,hz22,(hframe 20 (by decide)).trans hr.queueTail,
    (hframe 21 (by decide)).trans hr.rawTail,by rw [htm,hym,hvm,hum],rfl⟩

theorem yes_runs {w : ℕ} (s : State w) (q raw i p dst next childPtr : ℕ)
    (a : Fin 4) (hr : Ready s q raw i p dst next)
    (hnext : i<next) (hq : q+next+1<2^w) (hraw : raw+6*(next+1)<2^w)
    (hc : childPtr<2^w) (hnz : childPtr≠0) (h5 : s.get 5=encode w childPtr)
    (h23 : regVal s 23=raw+6*i+2+a.val) (h26 : regVal s 26=a.val) :
    ∃ t,Runs yesCode s t 19 ∧ Ready t q raw i p dst (next+1) ∧
      t.mem=outputMemory s.mem q raw i next childPtr a ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu22,hu20,hu21,hum,hub⟩ :=
    head_runs s q raw i p dst next childPtr a hr hnext hq hraw hc h5 h23 h26
  have hreg (r : Reg) (hr : r≠6 ∧ r≠22) : regVal u r=regVal s r := by
    apply congrArg Fin.val (run_frame hu _)
    simp [enqueueHead,block,preserves,preservesInstr,hr.1,hr.2]
  have hu27 := (hreg 27 (by decide)).trans hr.one
  have hu28 := (hreg 28 (by decide)).trans hr.six
  have hraw' : raw+6*next+6<2^w := by omega
  have hs : Safe w advance (regVal u) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hu20,hu21,hu27,hu28,hq,hraw']
  obtain ⟨t,ht,hv,htm,htb⟩ := block_refines advance u hs
  have hrun : Runs yesCode s t 19 := Runs.seq hu ht
  refine ⟨t,hrun,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,htb.trans hub⟩
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using (hreg 19 (by decide)).trans hr.row
  · rw [hv]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu20,hu27,Nat.add_assoc]
  · rw [hv]; simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hu21,hu28,Nat.mul_succ,Nat.add_assoc]
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using hu22
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using (hreg 24 (by decide)).trans hr.ptr
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using (hreg 25 (by decide)).trans hr.indexReg
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using hu27
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using hu28
  · rw [hv]; simpa [advance,calculate,Arith.update,Arith.dst] using (hreg 29 (by decide)).trans hr.term
  · rw [htm,hum]
    simp [outputMemory,hnz]

theorem child_runs {w : ℕ} (s : State w) (q raw i p dst next : ℕ) (a : Fin 4)
    (hr : Ready s q raw i p dst next) (hnext : i<next)
    (hq : q+next+1<2^w) (hraw : raw+6*(next+1)<2^w) (hp : p+8<2^w) :
    let childPtr := cell s.mem (p+a.val)
    let next' := if childPtr=0 then next else next+1
    ∃ t k,Runs (code a) s t k ∧ k≤32 ∧ Ready t q raw i p dst next' ∧
      t.mem=outputMemory s.mem q raw i next childPtr a ∧ t.bits=s.bits := by
  dsimp only
  let c := cell s.mem (p+a.val)
  have hc : c<2^w := (s.mem _).isLt
  obtain ⟨u,hu,hur,hu26,hu23,hu5,hum,hub⟩ := read_runs s q raw i p dst next a hr (by omega) hp
  have hu5' : u.get 5=encode w c := by
    apply Fin.ext
    rw [hu5,encode_exact _ _ hc]
    rfl
  by_cases hz : c=0
  · let t := (Instr.store 23 5).exec u
    have hzero : (u.get 5).val=0 := by rw [hu5',hz]; simp [encode]
    have hrun : Runs (code a) s t 14 := Runs.seq hu (Runs.no hzero (Runs.prim _ _))
    have haddr := get_of_regVal u 23 _ hu23 (by have := a.isLt; omega)
    refine ⟨t,14,hrun,by decide,?_,?_,hub⟩
    · rw [show cell s.mem (p+a.val)=0 from hz,ite_eq_left rfl]
      exact ⟨hur.row,hur.queueTail,hur.rawTail,hur.nextReg,hur.ptr,hur.indexReg,hur.one,hur.six,hur.term⟩
    · change Function.update u.mem (u.get 23) (u.get 5)=_
      rw [haddr,hu5',hum]
      simp [outputMemory,show cell s.mem (p+a.val)=0 from hz,hz]
  · obtain ⟨t,ht,htr,htm,htb⟩ :=
      yes_runs u q raw i p dst next c a hur hnext hq hraw hc hz hu5' hu23 hu26
    have hgo : (u.get 5).val≠0 := by rw [hu5',encode_exact _ _ hc]; exact hz
    refine ⟨t,32,Runs.seq hu (Runs.yes hgo ht),by decide,?_,?_,htb.trans hub⟩
    · simpa [show cell s.mem (p+a.val)≠0 from hz] using htr
    · rw [htm,hum]

#print axioms child_runs
end AssemblyP1.CleanRAMFlattenChild

