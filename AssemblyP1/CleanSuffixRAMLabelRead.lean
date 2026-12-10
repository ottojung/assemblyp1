import AssemblyP1.CleanSuffixRAMLabelChoice

/-! Decode the nonzero bucket-chain pointer and read the parent and its
length. The bucket index already gives the current state's length. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMLabelRead
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanSuffixLinkThreshold CleanSuffixRAMForest CleanSuffixRAMFinishRead
open CleanSuffixRAMLabelChoice
variable {w K : ℕ}

def decode : List Arith := [.imm 6 1,.bin .sub 0 18 6]
def code : Code := .seq (block (decode.map Arith.instr))
  (.seq (fieldCode 0 7 1) (fieldCode 7 8 0))

structure Input (s : State w) (base next labels ell len ptr : ℕ) : Prop where
  baseReg : regVal s 13=base
  nextReg : regVal s 25=next
  table : regVal s 29=labels
  threshold : regVal s 30=ell
  lengthReg : regVal s 27=len
  chain : regVal s 18=ptr

theorem decode_runs (s : State w) (v : Fin K)
    (h18 : regVal s 18=v.val+1) (hw : 1<2^w) :
    ∃ t,Runs (block (decode.map Arith.instr)) s t 5 ∧
      regVal t 0=v.val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hv : v.val<2^w := by
    have h := (s.get 18).isLt
    change regVal s 18<2^w at h
    rw [h18] at h
    omega
  have hs : Safe w decode (regVal s) := by
    simp [decode,Safe,Arith.result,Arith.update,Arith.dst,natEval,h18,hw,hv]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines decode s hs
  refine ⟨t,ht,?_,hm,hb⟩
  rw [hreg]
  simp [decode,calculate,Arith.result,Arith.update,Arith.dst,natEval,h18]

theorem decode_preserves (r : Reg) (h0 : r≠0) (h6 : r≠6) :
    preserves r (block (decode.map Arith.instr)) := by
  simp [decode,block,preserves,preservesInstr,Arith.instr,h0,h6]

theorem read_preserves (r : Reg) (h0 : r≠0) (h5 : r≠5) (h6 : r≠6)
    (h7 : r≠7) (h8 : r≠8) : preserves r code := by
  exact ⟨decode_preserves r h0 h6,field_preserves 0 7 r 1 h5 h6 h7,
    field_preserves 7 8 r 0 h5 h6 h8⟩

theorem read_runs (s : State w) (base next labels ell : ℕ) (F : LinkForest K) (v : Fin K)
    (hr : Input s base next labels ell (F.len v) (v.val+1))
    (hf : base+8*K<2^w) (hm : ForestAt s base F)
    (hv : F.len v<2^w) (hp : F.len (F.link v)<2^w) :
    ∃ t,Runs code s t 33 ∧ Ready t labels ell F v ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hK : 0<K := by have := v.isLt; omega
  obtain ⟨u,hu,hu0,hum,hub⟩ := decode_runs s v hr.chain (by omega)
  have hur (r : Reg) (h0 : r≠0) (h6 : r≠6) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (decode_preserves r h0 h6))
  obtain ⟨z,hz,hz7,hzm,hzb,hzr⟩ :=
    CleanSuffixRAMForest.read_runs u base F v 0 7 1 (Or.inr rfl) (by decide) hf hu0
      ((hur 13 (by decide) (by decide)).trans hr.baseReg) (frame s u base F hm (fun i _=>congrFun hum _)) hv
  have hz7' : regVal z 7=(F.link v).val := hz7
  obtain ⟨t,ht,ht8,htm,htb,htr⟩ :=
    CleanSuffixRAMForest.read_runs z base F (F.link v) 7 8 0 (Or.inl rfl) (by decide) hf hz7'
      ((hzr 13 (by decide) (by decide) (by decide)).trans
        ((hur 13 (by decide) (by decide)).trans hr.baseReg))
      (frame s z base F hm (fun i _=>congrFun (hzm.trans hum) _)) hp
  have hr' (r : Reg) (h0 : r≠0) (h5 : r≠5) (h6 : r≠6) (h7 : r≠7) (h8 : r≠8) :
      regVal t r=regVal s r :=
    (htr r h5 h6 h8).trans ((hzr r h5 h6 h7).trans (hur r h0 h6))
  refine ⟨t,Runs.seq hu (Runs.seq hz ht),⟨?_,?_,ht8,?_,?_,?_⟩,
    htm.trans (hzm.trans hum),htb.trans (hzb.trans hub)⟩
  · exact (htr 0 (by decide) (by decide) (by decide)).trans
      ((hzr 0 (by decide) (by decide) (by decide)).trans hu0)
  · exact (htr 7 (by decide) (by decide) (by decide)).trans hz7'
  · exact (hr' 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.lengthReg
  · exact (hr' 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.table
  · exact (hr' 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.threshold

#print axioms read_runs
end AssemblyP1.CleanSuffixRAMLabelRead
