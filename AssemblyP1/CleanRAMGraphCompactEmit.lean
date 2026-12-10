import AssemblyP1.CleanRAMGraphGatherInit

/-! Compact one nonempty support cell. Copy the pointer and counts
and append its dictionary ID. No DNA word is copied by this scan. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphCompactEmit
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMPlacement CleanRAMGraphCells CleanFixedTrie ResearchQuestions
open CleanRAMCopy (Outside)
variable {w L : ℕ}

def EdgeAt (s : State w) (lo hi dst : ℕ) (p : DNARead L × Entry) : Prop :=
  CellAt s lo hi dst (some p) ∧ s.mem (encode w (dst+4))=encode w p.2.id

structure Ready (s : State w) (src dst i left emitted : ℕ) : Prop where
  source : regVal s 23=src
  dest : regVal s 24=dst
  index : regVal s 25=i
  count : regVal s 26=left
  emittedReg : regVal s 28=emitted

def setup : List Instr := [.mov 0 23,.mov 1 24,.imm 2 4,.imm 4 1]
def advance : List Arith := [.imm 4 5,.bin .add 24 24 4,.imm 4 1,.bin .add 28 28 4]
def code : Code := .seq (block setup) (.seq CleanRAMCopy.code
  (.seq (.prim (.store 1 25)) (block (advance.map Arith.instr))))

theorem copy_preserves (r : Reg) (hr : 5≤r.val) : preserves r CleanRAMCopy.code := by
  have hn (q : Reg) (hq : q.val< 5) : r≠q := by intro he; rw [he] at hr; omega
  simp [CleanRAMCopy.code,CleanRAMCopy.body,CleanRAMCopy.bodyInstrs,block,preserves,preservesInstr,
    hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 3 (by decide)]

theorem setup_preserves (r : Reg) (hr : 5≤r.val) : preserves r (block setup) := by
  have hn (q : Reg) (hq : q.val< 5) : r≠q := by intro he; rw [he] at hr; omega
  simp [setup,block,preserves,preservesInstr,hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),hn 4 (by decide)]

theorem emit_runs (s : State w) (src dst i left emitted lo hi : ℕ)
    (p : DNARead L × Entry) (hr : Ready s src dst i left emitted)
    (hc : CellAt s lo hi src (some p)) (hid : p.2.id=i)
    (hs : src+4≤ dst) (hfit : dst+5<2^w)
    (hinput : hi≤ dst) (he : emitted+1<2^w) :
    ∃ t,Runs code s t 71 ∧ Ready t src (dst+5) i left (emitted+1) ∧
      EdgeAt t lo hi dst p ∧
      (∀ a,Outside a dst 5 → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  let u := execBlock setup s
  have hu : Runs (block setup) s u 9 := block_runs _ _
  have hur : CleanRAMCopy.Ready u src dst 4 :=
    ⟨hr.source,hr.dest,encode_exact _ _ (by omega),encode_exact _ _ (by omega)⟩
  obtain ⟨v,hv,hvr,hcopy,hvf,hvb⟩ :=
    CleanRAMCopy.loop_runs u src dst 4 hur (by omega) (by omega) (by omega)
  have hvreg (r : Reg) (hh : 5≤r.val) : regVal v r=regVal s r :=
    (congrArg Fin.val (run_frame hv (copy_preserves r hh))).trans
      (congrArg Fin.val (run_frame hu (setup_preserves r hh)))
  have hv25 : regVal v 25=i := (hvreg 25 (by decide)).trans hr.index
  let z := (Instr.store 1 25).exec v
  have hz : Runs (.prim (.store 1 25)) v z 1 := Runs.prim _ _
  have hzm : z.mem=Function.update v.mem (encode w (dst+4)) (encode w i) := by
    change Function.update v.mem (v.get 1) (v.get 25)=_
    rw [get_of_regVal v 1 _ hvr.dest (by omega),get_of_regVal v 25 _ hv25 (hv25 ▸ (v.get 25).isLt)]
  have hzreg (r : Reg) (hh : 5≤r.val) : regVal z r=regVal s r := hvreg r hh
  have hz24 : regVal z 24=dst := (hzreg 24 (by decide)).trans hr.dest
  have hz28 : regVal z 28=emitted := (hzreg 28 (by decide)).trans hr.emittedReg
  have hsafe : Safe w advance (regVal z) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hz24,hz28,hfit,he,
      show 5<2^w by omega,show 1<2^w by omega]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines advance z hsafe
  have htreg : Ready t src (dst+5) i left (emitted+1) := by
    constructor <;> rw [htr] <;> simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,hz24,hz28]
    · exact (hzreg 23 (by decide)).trans hr.source
    · exact (hzreg 25 (by decide)).trans hr.index
    · exact (hzreg 26 (by decide)).trans hr.count
  have hf (a : Word w) (ha : Outside a dst 5) : t.mem a=s.mem a := by
    rw [htm,hzm,Function.update_of_ne]
    · exact hvf a (by unfold Outside at *; omega)
    · intro he'
      have hh := congrArg Fin.val he'
      rw [encode_exact _ _ (by omega)] at hh
      unfold Outside at ha
      omega
  have hcopied : ∀ j<4,t.mem (encode w (dst+j))=s.mem (encode w (src+j)) := by
    intro j hj
    rw [htm,hzm,Function.update_of_ne,hcopy j hj]
    · rfl
    · intro h
      have hh := congrArg Fin.val h
      rw [encode_exact _ _ (by omega),encode_exact _ _ (by omega)] at hh
      omega
  obtain ⟨ptr,hlo,hhi,hp,h1,h2,h3,hrd⟩ := hc
  refine ⟨t,Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),htreg,⟨?_,?_⟩,hf,htb.trans hvb⟩
  · refine ⟨ptr,hlo,hhi,?_,?_,?_,?_,?_⟩
    · simpa using (hcopied 0 (by decide)).trans hp
    · exact (hcopied 1 (by decide)).trans h1
    · exact (hcopied 2 (by decide)).trans h2
    · exact (hcopied 3 (by decide)).trans h3
    · intro j
      rw [hf _ (by unfold Outside; rw [encode_exact _ _ (by have := j.isLt; omega)]; have := j.isLt; omega)]
      exact hrd j
  · rw [htm,hzm,Function.update_self,hid]

#print axioms emit_runs
end AssemblyP1.CleanRAMGraphCompactEmit
