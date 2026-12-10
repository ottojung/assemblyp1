import AssemblyP1.CleanRAMRepEmit

/-! One representative-scan iteration. It performs an indirect flag
lookup and an optional output store, then advances both ID cursors. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame
open CleanRAMJunctionSummary CleanRAMJunctionTables
open CleanRAMRepEmit
open CleanRAMCopy (Outside)
variable {w : ℕ}

structure Ready (s : State w) (np ep base K dst left : ℕ) : Prop where
  pair : CleanRAMJunctionStep.Ready s np ep base left
  offset : regVal s 19=2*K
  output : regVal s 29=dst

def body : Code := .seq (block CleanRAMJunctionStep.reads)
  (.seq CleanRAMRepFlags.code (.seq CleanRAMRepEmit.code
    (block (CleanRAMJunctionStep.advance.map Arith.instr))))

theorem body_runs (s : State w) (np ep base K dst left : ℕ)
    (p : Pair) (f g : ℕ → Bool) (hr : Ready s np ep base K dst (left+1))
    (hn : np+1<2^w) (he : ep+1<2^w) (hf : base+4*K<2^w) (hd : dst+1<2^w)
    (hp : p.1<K) (hq : p.2<K)
    (hm : FlagMem s base K f) (hm' : FlagMem s (base+2*K) K g)
    (hnode : s.mem (encode w np)=encode w p.1)
    (hedge : s.mem (encode w ep)=encode w p.2) :
    let ys := emit (f p.1 || g p.1) p.2
    ∃ t k,Runs body s t k ∧ k≤48 ∧ Ready t (np+1) (ep+1) base K (dst+ys.length) left ∧
      (∀ i,∀ hi : i<ys.length,t.mem (encode w (dst+i))=encode w ys[i]) ∧
      (∀ x,Outside x dst ys.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,hu,hur,huc,hum,hub⟩ :=
    CleanRAMJunctionStep.reads_runs s np ep base (left+1) p hr.pair
      (by omega) (by omega) (by omega) (by omega) hnode hedge
  have huReg (r : Reg) (h0 : r≠0) (h7 : r≠7) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hu (by simp [CleanRAMJunctionStep.reads,block,preserves,preservesInstr,h0,h7]))
  have hu19 := (huReg 19 (by decide) (by decide)).trans hr.offset
  have huf := flags_frame s u base K f hm (fun i _=>congrFun hum _)
  have hug := flags_frame s u (base+2*K) K g hm' (fun i _=>congrFun hum _)
  obtain ⟨v,hv,hvg,hvm,hvb⟩ := CleanRAMRepFlags.flags_runs u base K p.1 f g
    huc.node huc.table hu19 hp hf huf hug
  have hvReg (r : Reg) (h5 : r≠5) (h6 : r≠6) (h8 : r≠8) (h9 : r≠9) (h10 : r≠10) :
      regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hv (CleanRAMRepFlags.preserves_reg r h5 h6 h8 h9 h10))
  have hv29 := (hvReg 29 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    ((huReg 29 (by decide) (by decide)).trans hr.output)
  have hv7 := (hvReg 7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans huc.edge
  obtain ⟨z,j,hz,hj,hz29,hzout,hzf,hzb⟩ :=
    emit_runs v dst p.2 (f p.1 || g p.1) hv29 hv7 hvg hd
  have hzReg (r : Reg) (h5 : r≠5) (h6 : r≠6) (h8 : r≠8) (h9 : r≠9) (h10 : r≠10)
      (h29 : r≠29) : regVal z r=regVal u r :=
    (congrArg Fin.val (run_frame hz (CleanRAMRepEmit.preserves_reg r h6 h29))).trans
      (hvReg r h5 h6 h8 h9 h10)
  have hzReady : CleanRAMJunctionStep.Ready z np ep base (left+1) :=
    ⟨(hzReg 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hur.nodesReg,
      (hzReg 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hur.edgesReg,
      (hzReg 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hur.baseReg,
      (hzReg 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hur.count⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := CleanRAMJunctionStep.advance_runs z np ep base left hzReady hn he
  have htReg (r : Reg) (h6 : r≠6) (h20 : r≠20) (h21 : r≠21) (h23 : r≠23) :
      regVal t r=regVal z r :=
    congrArg Fin.val (run_frame ht (by simp [CleanRAMJunctionStep.advance,block,preserves,preservesInstr,Arith.instr,h6,h20,h21,h23]))
  have hrun : Runs body s t (1+5+(1+23+(1+j+9))) := Runs.seq hu (Runs.seq hv (Runs.seq hz ht))
  refine ⟨t,_,hrun,by omega,⟨htr,?_,?_⟩,?_,?_,htb.trans (hzb.trans (hvb.trans hub))⟩
  · exact (htReg 19 (by decide) (by decide) (by decide) (by decide)).trans
      ((hzReg 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu19)
  · exact (htReg 29 (by decide) (by decide) (by decide) (by decide)).trans hz29
  · intro i hi
    rw [htm]
    exact hzout i hi
  · intro x hx
    rw [htm,hzf _ hx,hvm,hum]

theorem preserves_high (r : Reg) (hr : 24≤r.val) (h29 : r≠29) :
    preserves r body := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by
    intro he; rw [he] at hr; omega
  refine ⟨?_,CleanRAMRepFlags.preserves_reg r (hn 5 (by decide)) (hn 6 (by decide))
    (hn 8 (by decide)) (hn 9 (by decide)) (hn 10 (by decide)),
    CleanRAMRepEmit.preserves_reg r (hn 6 (by decide)) h29,?_⟩
  · simp [CleanRAMJunctionStep.reads,block,preserves,preservesInstr,hn 0 (by decide),hn 7 (by decide)]
  · simp [CleanRAMJunctionStep.advance,block,preserves,preservesInstr,Arith.instr,
      hn 6 (by decide),hn 20 (by decide),hn 21 (by decide),hn 23 (by decide)]

#print axioms body_runs
end AssemblyP1.CleanRAMRepStep
