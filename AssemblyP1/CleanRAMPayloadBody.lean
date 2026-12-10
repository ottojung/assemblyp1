import AssemblyP1.CleanRAMPayloadScatter

/-! One actual payload record is read, scattered and the loop
cursor advanced. The dictionary IDs need not be dense among the
observed arcs, so writes are indirect rather than sequential. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPayloadBody
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphAssignment (ViewAt)
open CleanRAMChainMemory (Idx)
open CleanRAMArcLoop CleanObservedGraph CleanGraphPayload CleanGraphAssignment
open CleanRAMPayloadScatter (Payload CellsAt)
open CleanIndexedOverwrite
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def record (a : Array (Arc L K)) (i : Idx a) : ℕ × Payload :=
  let asn := assignment L K a
  (idAt a i,((arcAt a (asn.rep i)).entry.second,asn.flag i))

def step (a : Array (Arc L K)) (acc : Array (Option Payload)) (i : Idx a) :
    Array (Option Payload) :=
  update acc (record a i)

@[simp] theorem step_size (a : Array (Arc L K)) (acc : Array (Option Payload)) (i : Idx a) :
    (step a acc i).size=acc.size := by simp [step]

structure Ready (s : State w) (arc payload i left : ℕ) : Prop where
  arcReg : regVal s 16=arc
  payloadReg : regVal s 14=payload
  indexReg : regVal s 25=i
  countReg : regVal s 26=left

def advance : List Arith := [.imm 7 1,.bin .add 25 25 7,.bin .sub 26 26 7]
def body : Code := .seq CleanRAMPayloadRead.code
  (.seq CleanRAMPayloadScatter.code (block (advance.map Arith.instr)))

theorem body_preserves (r : Reg) (h : r∉[(5 : Reg),6,7,8,9,13,22,25,26]) :
    preserves r body := by
  refine ⟨CleanRAMPayloadRead.read_preserves r ?_,CleanRAMPayloadScatter.scatter_preserves r ?_,?_⟩
  · simp only [List.mem_cons,not_or] at h ⊢
    tauto
  · simp only [List.mem_cons,not_or] at h ⊢
    tauto
  · simp only [List.mem_cons,not_or] at h
    simp [advance,block,preserves,preservesInstr,Arith.instr,h.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2]

theorem body_runs (s : State w) (lo hi arc base dst payload left : ℕ)
    (a : Array (Arc L K)) (hne : 0<a.size) (i : Idx a)
    (acc : Array (Option Payload))
    (hr : Ready s arc payload i.val (left+1))
    (ha : ArcListAt s lo hi arc a.toList) (hv : ViewAt s base dst a hne)
    (hm : CellsAt s payload acc) (hcap : acc.size=capacity a)
    (hsep : base+2*a.size≤dst) (hrep : dst+a.size≤payload)
    (hArc : arc+7*a.size≤payload) (hf : payload+2*acc.size+1<2^w)
    (hobs : ∀ j : Idx a,(arcAt a j).entry.second<2^w) :
    ∃ t k,Runs body s t k ∧ k≤75 ∧ Ready t arc payload (i.val+1) left ∧
      CellsAt t payload (step a acc i) ∧
      (∀ p,Outside p payload (2*acc.size) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  have hid := id_lt_capacity a i
  have hid' : idAt a i<acc.size := by rwa [hcap]
  obtain ⟨u,j,hu,hj,hu8,hu9,hu13,hum,hub⟩ :=
    CleanRAMPayloadRead.read_runs s lo hi arc base dst a hne i hr.arcReg hr.indexReg ha hv
      hsep (by omega) (by omega) (by omega) hobs
  have huReg (r : Reg) (hh : r∉[(5 : Reg),6,7,8,9,13,22]) :
      regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (CleanRAMPayloadRead.read_preserves r hh))
  have huR : Ready u arc payload i.val (left+1) :=
    ⟨(huReg 16 (by decide)).trans hr.arcReg,(huReg 14 (by decide)).trans hr.payloadReg,
      (huReg 25 (by decide)).trans hr.indexReg,(huReg 26 (by decide)).trans hr.countReg⟩
  have huCells : CellsAt u payload acc := by simpa [CellsAt,hum] using hm
  obtain ⟨v,hvRun,hvCells,hvf,hvb⟩ := CleanRAMPayloadScatter.scatter_runs u payload
    (record a i).1 (record a i).2 acc hid' huR.payloadReg hu8 hu9 hu13 huCells (by omega)
  have hvReg (r : Reg) (hh : r∉[(5 : Reg),6,7]) :
      regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hvRun (CleanRAMPayloadScatter.scatter_preserves r hh))
  have hvR : Ready v arc payload i.val (left+1) :=
    ⟨(hvReg 16 (by decide)).trans huR.arcReg,(hvReg 14 (by decide)).trans huR.payloadReg,
      (hvReg 25 (by decide)).trans huR.indexReg,(hvReg 26 (by decide)).trans huR.countReg⟩
  have hi := i.isLt
  have hl : left<2^w := by
    have h := (v.get 26).isLt
    change regVal v 26<2^w at h
    rw [hvR.countReg] at h
    omega
  have hs : Safe w advance (regVal v) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hvR.indexReg,hvR.countReg,
      show 1<2^w by omega,show i.val+1<2^w by omega,hl]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines advance v hs
  have htR : Ready t arc payload (i.val+1) left := by
    constructor <;> rw [htr] <;>
      simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
        hvR.arcReg,hvR.payloadReg,hvR.indexReg,hvR.countReg]
  have htCells : CellsAt t payload (step a acc i) := by
    simpa [CellsAt,step,htm] using hvCells
  refine ⟨t,1+j+(1+17+7),Runs.seq hu (Runs.seq hvRun ht),by omega,htR,htCells,?_,
    htb.trans (hvb.trans hub)⟩
  intro p hp
  rw [htm,hvf p (by change Outside p (payload+2*idAt a i) 2; unfold Outside at *; omega),hum]

#print axioms body_runs
end AssemblyP1.CleanRAMPayloadBody
