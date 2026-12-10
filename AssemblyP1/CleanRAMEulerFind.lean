import AssemblyP1.CleanRAMEulerRead
import AssemblyP1.CleanRAMGraphLengthFrame

/-! Scan a row in exact source order, stopping on the first positive
residual count. At most four adjacency slots are inspected. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMEulerFind
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMEulerRead CleanRAMAdjacencyRows
open CleanRAMPlacement (get_of_regVal)
variable {w K E : ℕ}

def foundCode : Code := block [.mov 8 5,.imm 26 0]
def next : List Arith := [.imm 6 1,.bin .sub 25 25 6,.bin .sub 26 26 6]
def nextCode : Code := block (next.map Arith.instr)
def body : Code := .seq CleanRAMEulerRead.code (.branch 10 foundCode nextCode)
def loopCode : Code := .loop 26 body

def result (rem : Fin E → ℕ) (xs : List (Fin E)) : ℕ :=
  ((xs.find? (fun e=>decide (0<rem e))).map (fun e=>e.val+1)).getD 0

theorem next_runs (s : State w) (base ptr left : ℕ)
    (hb : regVal s 16=base) (hp : regVal s 25=ptr+1)
    (hl : regVal s 26=left+1) (h8 : regVal s 8=0) (hf : 1<2^w) :
    ∃ t,Runs nextCode s t 7 ∧ regVal t 16=base ∧ regVal t 25=ptr ∧
      regVal t 26=left ∧ regVal t 8=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hpfit : ptr+1<2^w := hp ▸ (s.get 25).isLt
  have hlfit : left+1<2^w := hl ▸ (s.get 26).isLt
  have hs : Safe w next (regVal s) := by
    simp [next,Safe,Arith.result,Arith.update,Arith.dst,natEval,hp,hl,hf]
    omega
  obtain ⟨t,ht,hr,hm,hb'⟩ := block_refines next s hs
  refine ⟨t,ht,?_,?_,?_,?_,hm,hb'⟩ <;> rw [hr] <;>
    simp [next,calculate,Arith.result,Arith.update,Arith.dst,natEval,hb,hp,hl,h8]

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (base slots : ℕ) (rem : Fin E → ℕ) (xs : List (Fin E))
    (hb : regVal s 16=base) (hp : regVal s 25=slots+xs.length-1)
    (hl : regVal s 26=xs.length) (h8 : regVal s 8=0)
    (hs : SlotStack s slots xs) (hm : RemAt s base rem)
    (hslots : 0<slots) (hf : base+3*E+1<2^w)
    (hfit : slots+xs.length<2^w) (hvals : ∀ e,rem e<2^w) :
    ∃ t k,Runs loopCode s t k ∧ k≤29*xs.length+1 ∧
      regVal t 8=result rem xs ∧ regVal t 26=0 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  induction xs generalizing s with
  | nil => exact ⟨s,1,Runs.done hl,by simp,by simpa [result] using h8,hl,rfl,rfl⟩
  | cons e xs ih =>
    obtain ⟨hst,hslot⟩ := slot_tail s slots e xs hs
    have hp' : regVal s 25=slots+xs.length := by simp at hp; omega
    have hleft : regVal s 26=xs.length+1 := hl
    obtain ⟨u,hu,hu5,_,_,hu10,hum,hub⟩ :=
      read_runs s base (slots+xs.length) rem e hb hp' hslot hm hf (hvals e)
    have hreg (r : Reg) (hr : r≠5 ∧ r≠6 ∧ r≠7 ∧ r≠9 ∧ r≠10) : regVal u r=regVal s r :=
      congrArg Fin.val (run_frame hu (read_preserves r hr))
    have hgo : (s.get 26).val≠0 := by change regVal s 26≠0; omega
    by_cases he : 0<rem e
    · let t := execBlock [.mov 8 5,.imm 26 0] u
      have ht : Runs foundCode u t 5 := block_runs _ _
      have h8' : regVal t 8=e.val+1 := by
        change regVal u 5=_
        exact hu5
      have ht26 : regVal t 26=0 := by
        change (encode w 0).val=_
        exact encode_exact _ _ (by positivity)
      have hnz : (u.get 10).val≠0 := by change regVal u 10≠0; omega
      have hbRun : Runs body s t (1+19+(1+5)) := Runs.seq hu (Runs.yes hnz ht)
      refine ⟨t,1+(1+19+(1+5))+1,Runs.more hgo hbRun (Runs.done ht26),?_,?_,ht26,hum,hub⟩
      · simp; omega
      · simpa [result,List.find?_cons,he] using h8'
    · have hz : (u.get 10).val=0 := by change regVal u 10=0; omega
      have hp'' : regVal u 25=(slots+xs.length-1)+1 := by
        rw [hreg 25 (by decide),hp']; omega
      obtain ⟨v,hv,hv16,hv25,hv26,hv8,hvm,hvb⟩ :=
        next_runs u base (slots+xs.length-1) xs.length
          ((hreg 16 (by decide)).trans hb) hp''
          ((hreg 26 (by decide)).trans hleft) ((hreg 8 (by decide)).trans h8) (by omega)
      have hmem : v.mem=s.mem := hvm.trans hum
      have hvslots : SlotStack v slots xs := by intro j hj; rw [hmem]; exact hst j hj
      have hvrem : RemAt v base rem := by intro i; rw [hmem]; exact hm i
      obtain ⟨t,k,ht,hk,ht8,ht26,htm,htb⟩ :=
        ih v hv16 hv25 hv26 hv8 hvslots hvrem (by simp at hfit; omega)
      refine ⟨t,1+(1+19+(1+7))+k,Runs.more hgo (Runs.seq hu (Runs.no hz hv)) ht,
        ?_,?_,ht26,htm.trans hmem,htb.trans (hvb.trans hub)⟩
      · simp; omega
      · simpa [result,List.find?_cons,he] using ht8

def rowAddr : List Arith := [.imm 6 5,.bin .mul 25 19 6,.bin .add 25 18 25]
def setupCode : Code := .seq (block (rowAddr.map Arith.instr))
  (block [.load 26 25,.bin .add 25 25 26,.imm 8 0])
def code : Code := .seq setupCode loopCode

theorem setup_runs (s : State w) (row base : ℕ) (v : Fin K) (xs : List (Fin E))
    (h18 : regVal s 18=row) (h19 : regVal s 19=v.val) (h16 : regVal s 16=base)
    (hr : RowAt s (row+5*v.val) xs) (hsmall : xs.length≤4)
    (hf : row+5*v.val+5<2^w) :
    ∃ t,Runs setupCode s t 15 ∧ regVal t 16=base ∧
      regVal t 25=(row+5*v.val+1)+xs.length-1 ∧ regVal t 26=xs.length ∧ regVal t 8=0 ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w rowAddr (regVal s) := by
    simp [rowAddr,Safe,Arith.result,Arith.update,Arith.dst,natEval,h18,h19,
      show 5<2^w by omega,show v.val*5<2^w by omega,show row+v.val*5<2^w by omega]
  obtain ⟨u,hu,hur,hum,hub⟩ := block_refines rowAddr s hs
  have hu25 : regVal u 25=row+5*v.val := by
    rw [hur]; simp [rowAddr,calculate,Arith.result,Arith.update,Arith.dst,natEval,h18,h19,Nat.mul_comm]
  have hu16 : regVal u 16=base := by
    rw [hur]; simp [rowAddr,calculate,Arith.result,Arith.update,Arith.dst,h16]
  let a := (Instr.load 26 25).exec u
  have ha26 : regVal a 26=xs.length := by
    change (u.mem (u.get 25)).val=_
    rw [get_of_regVal u 25 _ hu25 (by omega),hum,hr.1,encode_exact _ _ (by omega)]
  have ha25 : regVal a 25=row+5*v.val := hu25
  let b := (Instr.bin .add 25 25 26).exec a
  have hb25 : regVal b 25=row+5*v.val+xs.length := by
    change (CleanRAMArithmetic.add (a.get 25) (a.get 26)).val=_
    rw [add_exact _ _ (by change regVal a 25+regVal a 26<2^w; omega)]
    change regVal a 25+regVal a 26=_
    omega
  let t := (Instr.imm 8 0).exec b
  have ht25 : regVal t 25=row+5*v.val+xs.length := hb25
  have ht8 : regVal t 8=0 := encode_exact _ _ (by positivity)
  exact ⟨t,Runs.seq hu (block_runs _ _),hu16,by omega,ha26,ht8,hum,hub⟩

theorem find_runs (s : State w) (row base : ℕ) (v : Fin K) (rem : Fin E → ℕ)
    (xs : List (Fin E)) (h18 : regVal s 18=row) (h19 : regVal s 19=v.val)
    (h16 : regVal s 16=base) (hr : RowAt s (row+5*v.val) xs)
    (hm : RemAt s base rem) (hsmall : xs.length≤4)
    (hf : row+5*v.val+5<2^w) (he : base+3*E+1<2^w)
    (hvals : ∀ e,rem e<2^w) :
    ∃ t k,Runs code s t k ∧ k≤133 ∧ regVal t 8=result rem xs ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hu16,hu25,hu26,hu8,hum,hub⟩ :=
    setup_runs s row base v xs h18 h19 h16 hr hsmall hf
  have hus : SlotStack u (row+5*v.val+1) xs := by intro j hj; rw [hum]; exact hr.2 j hj
  have hur : RemAt u base rem := by intro i; rw [hum]; exact hm i
  obtain ⟨t,k,ht,hk,ht8,_,htm,htb⟩ :=
    loop_runs u base (row+5*v.val+1) rem xs hu16 hu25 hu26 hu8 hus hur (by omega) he (by omega) hvals
  exact ⟨t,1+15+k,Runs.seq hu ht,by omega,ht8,htm.trans hum,htb.trans hub⟩

local instance (r : Reg) (c : Code) : Decidable (preserves r c) :=
  CleanRAMGraphLengthFrame.codeDec r c

theorem find_preserves (r : Reg) (hr : r∈[(11:Reg),12,13,14,15,16,17,18,19,20,21,22,23,24,27,28,29,30,31]) :
    preserves r code := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms find_runs
end AssemblyP1.CleanRAMEulerFind
