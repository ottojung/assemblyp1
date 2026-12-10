import AssemblyP1.CleanRAMRepSource
import AssemblyP1.CleanRAMNumeric

/-! Set up and execute the full representative compaction pass.
The output length is represented by the actual final cursor. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMRepScan
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame
open CleanRAMJunctionInit CleanRAMJunctionTables CleanRAMJunctionInputs
open CleanRAMJunctionSummary CleanRAMRepStep CleanRAMRepLoop CleanRAMRepSource
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
open CleanNearIndex ResearchQuestions
variable {w K : ℕ}

def setup : List Arith :=
  [.imm 6 0,.bin .add 20 24 6,.bin .add 21 25 6,.bin .add 22 26 6,
   .bin .add 23 28 6,.bin .add 29 30 6,.imm 6 2,.bin .mul 19 27 6]
def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMRepLoop.code

theorem setup_runs (s : State w) (np ep base K dst G : ℕ)
    (hr : Input s np ep base K G) (h30 : regVal s 30=dst)
    (hf : base+4*K<2^w) (hw : 2<2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 17 ∧
      Ready t np ep base K dst G ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h0 : 0<2^w := by omega
  have hn : np<2^w := hr.nodes ▸ (s.get 24).isLt
  have he : ep<2^w := hr.edges ▸ (s.get 25).isLt
  have hb : base<2^w := by omega
  have hG : G<2^w := hr.height ▸ (s.get 28).isLt
  have hd : dst<2^w := h30 ▸ (s.get 30).isLt
  have hk : K*2<2^w := by omega
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hr.edges,hr.table,hr.capacity,hr.height,h30,h0,hn,he,hb,hG,hd,hk,hw]
  obtain ⟨t,ht,hreg,hm,hbits⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,hm,hbits⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodes,hr.edges,hr.table,hr.capacity,hr.height,h30]; omega

theorem setup_preserves (r : Reg) (hr : 24≤r.val) (h29 : r≠29) :
    preserves r (block (setup.map Arith.instr)) := by
  have hn (k : Reg) (hk : k.val<24) : r≠k := by
    intro he; rw [he] at hr; omega
  simp [setup,block,preserves,preservesInstr,Arith.instr,h29,
    hn 6 (by decide),hn 19 (by decide),hn 20 (by decide),hn 21 (by decide),hn 22 (by decide),hn 23 (by decide)]

theorem scan_preserves (r : Reg) (hr : 24≤r.val) (h29 : r≠29) :
    preserves r code :=
  ⟨setup_preserves r hr h29,CleanRAMRepLoop.preserves_high r hr h29⟩

theorem scan_runs (s : State w) (np ep base dst : ℕ) (D : DNAGenome)
    (nodes edges : Fin D.len → Fin K) (hr : Input s np ep base K D.len) (h30 : regVal s 30=dst)
    (hn : np+D.len≤ dst) (he : ep+D.len≤ dst) (hf : base+4*K≤ dst) (hd : dst+D.len<2^w)
    (hw : 2<2^w)
    (hnode : IDsAt s np (List.ofFn fun r=>(nodes r).val))
    (hedge : IDsAt s ep (List.ofFn fun r=>(edges r).val))
    (hm : FlagMem s base K (outFlags D nodes edges))
    (hm' : FlagMem s (base+2*K) K (inFlags D nodes edges)) :
    let ys := junctionIndices D nodes edges
    ∃ t k,Runs code s t k ∧ k≤49*D.len+19 ∧
      regVal t 29=dst+ys.length ∧ IDsAt t dst ys ∧
      (∀ x,Outside x dst ys.length → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  obtain ⟨u,hu,hur,hum,hub⟩ := setup_runs s np ep base K dst D.len hr h30 (by omega) hw
  have hun := CleanRAMJunctionOutgoing.ids_frame s u np _ hnode (fun i _=>congrFun hum _)
  have hue := CleanRAMJunctionOutgoing.ids_frame s u ep _ hedge (fun i _=>congrFun hum _)
  have hlen := pairs_length nodes edges
  obtain ⟨t,k,ht,hk,htr,htout,htf,htb⟩ := CleanRAMRepLoop.loop_runs u np ep base K dst
    (pairs nodes edges) (outFlags D nodes edges) (inFlags D nodes edges)
    (by rwa [hlen]) (pairs_bound nodes edges) (by rwa [hlen]) (by rwa [hlen]) hf (by rwa [hlen])
    (flags_frame s u base K _ hm (fun i _=>congrFun hum _))
    (flags_frame s u (base+2*K) K _ hm' (fun i _=>congrFun hum _))
    (outgoing_at u np ep nodes edges hun hue)
  rw [collect_source D nodes edges] at htr htout htf
  rw [hlen] at hk
  exact ⟨t,1+17+k,Runs.seq hu ht,by omega,htr.output,htout,
    fun x hx=>(htf x hx).trans (congrFun hum x),htb.trans hub⟩

#print axioms scan_runs
end AssemblyP1.CleanRAMRepScan
