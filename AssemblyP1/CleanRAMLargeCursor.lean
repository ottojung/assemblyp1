import AssemblyP1.CleanRAMLargeEmitAll

/-! Accumulate the total and positivity of the rounded vector, and
advance the three output cursors. The representative cursor advances
only for a flagged arc. All loop state is held in fixed registers. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeCursor
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMReachMarks (boolWord)
variable {w : ℕ}

structure Cursor where
  edge : ℕ
  hold : ℕ
  rep : ℕ
  index : ℕ
  left : ℕ
  count : ℕ
  total : ℕ
  positive : Bool

def next (c : Cursor) (weight : ℕ) (flag : Bool) : Cursor :=
  ⟨c.edge+3,c.hold+2,c.rep+2*boolWord flag,c.index+1,c.left-1,
    c.count+boolWord flag,c.total+weight,c.positive && decide (0<weight)⟩

structure Ready (s : State w) (arc p m h : ℕ) (c : Cursor) : Prop where
  arcReg : regVal s 16=arc
  payloadReg : regVal s 14=p
  trainReg : regVal s 17=m
  heightReg : regVal s 18=h
  edgeReg : regVal s 15=c.edge
  holdReg : regVal s 19=c.hold
  repReg : regVal s 20=c.rep
  indexReg : regVal s 25=c.index
  leftReg : regVal s 26=c.left
  countReg : regVal s 21=c.count
  totalReg : regVal s 23=c.total
  positiveReg : regVal s 22=boolWord c.positive

theorem ready_frame (s t : State w) (arc p m h : ℕ) (c : Cursor)
    (hr : Ready s arc p m h c)
    (hf : ∀ r : Reg,14≤r.val → r≠30 → r≠31 → regVal t r=regVal s r) :
    Ready t arc p m h c :=
  ⟨(hf 16 (by decide) (by decide) (by decide)).trans hr.arcReg,
    (hf 14 (by decide) (by decide) (by decide)).trans hr.payloadReg,
    (hf 17 (by decide) (by decide) (by decide)).trans hr.trainReg,
    (hf 18 (by decide) (by decide) (by decide)).trans hr.heightReg,
    (hf 15 (by decide) (by decide) (by decide)).trans hr.edgeReg,
    (hf 19 (by decide) (by decide) (by decide)).trans hr.holdReg,
    (hf 20 (by decide) (by decide) (by decide)).trans hr.repReg,
    (hf 25 (by decide) (by decide) (by decide)).trans hr.indexReg,
    (hf 26 (by decide) (by decide) (by decide)).trans hr.leftReg,
    (hf 21 (by decide) (by decide) (by decide)).trans hr.countReg,
    (hf 23 (by decide) (by decide) (by decide)).trans hr.totalReg,
    (hf 22 (by decide) (by decide) (by decide)).trans hr.positiveReg⟩

def advance : List Arith :=
  [.imm 5 3,.bin .add 15 15 5,.imm 5 2,.bin .add 19 19 5,
   .bin .mul 6 13 5,.bin .add 20 20 6,.bin .add 21 21 13,
   .imm 5 1,.bin .add 25 25 5,.bin .sub 26 26 5,
   .imm 5 0,.bin .lt 6 5 7,.bin .mul 22 22 6,.bin .add 23 23 7]
def code : Code := block (advance.map Arith.instr)

theorem bit_le (b : Bool) : boolWord b≤1 := by cases b <;> decide

theorem bit_mul (a b : Bool) : boolWord a*boolWord b=boolWord (a && b) := by
  cases a <;> cases b <;> decide

theorem advance_runs (s : State w) (arc p m h : ℕ) (c : Cursor) (weight : ℕ) (flag : Bool)
    (hr : Ready s arc p m h c) (h7 : regVal s 7=weight)
    (h13 : regVal s 13=boolWord flag)
    (he : c.edge+3<2^w) (hh : c.hold+2<2^w) (hp : c.rep+2<2^w)
    (hi : c.index+1<2^w) (hc : c.count+1<2^w) (ht : c.total+weight<2^w) :
    ∃ t,Runs code s t 29 ∧ Ready t arc p m h (next c weight flag) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  have hb := bit_le flag
  have hpos := bit_le c.positive
  have hl : c.left-1<2^w := by
    have h : regVal s 26<2^w := (s.get 26).isLt
    rw [hr.leftReg] at h
    omega
  have hmul : boolWord flag*2<2^w := by omega
  have hrep : c.rep+boolWord flag*2<2^w := by omega
  have hcount : c.count+boolWord flag<2^w := by omega
  have htest : (if 0<weight then 1 else 0)<2^w := by split <;> omega
  have hbit : (if 0<weight then boolWord c.positive else 0)<2^w := by split <;> omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,h7,h13,hr.edgeReg,
      hr.holdReg,hr.repReg,hr.countReg,hr.indexReg,hr.leftReg,hr.positiveReg,hr.totalReg,
      show 3<2^w by omega,show 2<2^w by omega,show 1<2^w by omega,
      he,hh,hmul,hrep,hcount,hi,hl,htest,hbit,ht]
  obtain ⟨t,htRun,htr,htm,htb⟩ := block_refines advance s hs
  refine ⟨t,htRun,?_,htm,htb⟩
  constructor <;> rw [htr] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      h7,h13,hr.edgeReg,hr.holdReg,hr.repReg,hr.countReg,hr.indexReg,hr.leftReg,
      hr.positiveReg,hr.totalReg,hr.arcReg,hr.payloadReg,hr.trainReg,hr.heightReg,next,Nat.mul_comm]
  by_cases h : 0<weight <;> simp [h,boolWord]

#print axioms advance_runs
end AssemblyP1.CleanRAMLargeCursor
