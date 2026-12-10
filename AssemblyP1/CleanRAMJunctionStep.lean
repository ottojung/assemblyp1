import AssemblyP1.CleanRAMJunctionCell

/-! Read one node ID and edge ID from their contiguous streams, update
the corresponding summary row, and advance both cursors. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMJunctionStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMPlacement CleanRAMRegisterFrame
open CleanRAMJunctionSummary CleanRAMJunctionMem
open CleanRAMCopy (Outside)
open CleanSuffixRAMBucketMem (addr_ne)
variable {w : ℕ}

def reads : List Instr := [.load 0 20,.load 7 21]
def advance : List Arith :=
  [.imm 6 1,.bin .add 20 20 6,.bin .add 21 21 6,.bin .sub 23 23 6]
def body : Code := .seq (block reads)
  (.seq CleanRAMJunctionCell.code (block (advance.map Arith.instr)))

structure Ready (s : State w) (nodes edges base left : ℕ) : Prop where
  nodesReg : regVal s 20=nodes
  edgesReg : regVal s 21=edges
  baseReg : regVal s 22=base
  count : regVal s 23=left

def PairsAt (s : State w) (nodes edges : ℕ) (xs : List Pair) : Prop :=
  ∀ i p,xs[i]?=some p →
    s.mem (encode w (nodes+i))=encode w p.1 ∧
    s.mem (encode w (edges+i))=encode w p.2

theorem reads_runs (s : State w) (nodes edges base left : ℕ) (p : Pair)
    (hr : Ready s nodes edges base left) (hn : nodes<2^w) (he : edges<2^w)
    (hp : p.1<2^w) (hq : p.2<2^w)
    (hm : s.mem (encode w nodes)=encode w p.1)
    (hm' : s.mem (encode w edges)=encode w p.2) :
    ∃ t,Runs (block reads) s t 5 ∧ Ready t nodes edges base left ∧
      CleanRAMJunctionCell.Ready t base p.1 p.2 ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := (Instr.load 0 20).exec s
  let t := (Instr.load 7 21).exec u
  have hu0 : regVal u 0=p.1 := by
    change regVal (s.put 0 (s.mem (s.get 20))) 0=_
    rw [at_put_same,get_of_regVal s 20 _ hr.nodesReg hn,hm,encode_exact _ _ hp]
  have hu21 : regVal u 21=edges := by
    change regVal (s.put 0 (s.mem (s.get 20))) 21=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hr.edgesReg
  have ht7 : regVal t 7=p.2 := by
    change regVal (u.put 7 (u.mem (u.get 21))) 7=_
    rw [at_put_same,get_of_regVal u 21 _ hu21 he]
    change (s.mem (encode w edges)).val=_
    rw [hm',encode_exact _ _ hq]
  have ht0 : regVal t 0=p.1 := by
    change regVal (u.put 7 (u.mem (u.get 21))) 0=_
    rw [at_put_other _ _ _ _ (by decide)]
    exact hu0
  have hrun : Runs (block reads) s t 5 := block_runs _ _
  have hp' (r : Reg) (h0 : r≠0) (h7 : r≠7) : regVal t r=regVal s r :=
    congrArg Fin.val (run_frame hrun (by simp [reads,block,preserves,preservesInstr,h0,h7]))
  have hb := (hp' 22 (by decide) (by decide)).trans hr.baseReg
  exact ⟨t,hrun,⟨(hp' 20 (by decide) (by decide)).trans hr.nodesReg,
    (hp' 21 (by decide) (by decide)).trans hr.edgesReg,hb,
    (hp' 23 (by decide) (by decide)).trans hr.count⟩,⟨ht0,ht7,hb⟩,rfl,rfl⟩

theorem advance_runs (s : State w) (nodes edges base left : ℕ)
    (hr : Ready s nodes edges base (left+1)) (hn : nodes+1<2^w) (he : edges+1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 9 ∧
      Ready t (nodes+1) (edges+1) base left ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have h1 : 1<2^w := by omega
  have hl : left<2^w := by
    have h := (s.get 23).isLt
    change regVal s 23<2^w at h
    rw [hr.count] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodesReg,hr.edgesReg,hr.count,h1,hn,he,hl]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hreg] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.nodesReg,hr.edgesReg,hr.baseReg,hr.count]

theorem body_runs (s : State w) (nodes edges base K left : ℕ)
    (xs : List Pair) (p : Pair) (hr : Ready s nodes edges base (left+1))
    (hn : nodes+1<2^w) (he : edges+1<2^w) (hf : base+2*K<2^w)
    (hp : p.1<K) (hq : p.2<K) (hxs : ∀ q∈xs,q.2<K)
    (hm : TableAt s base K xs)
    (hnode : s.mem (encode w nodes)=encode w p.1)
    (hedge : s.mem (encode w edges)=encode w p.2) :
    ∃ t,Runs body s t 57 ∧ Ready t (nodes+1) (edges+1) base left ∧
      TableAt t base K (p::xs) ∧
      (∀ x,Outside x base (2*K) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hcr,hum,hub⟩ :=
    reads_runs s nodes edges base (left+1) p hr (by omega) (by omega) (by omega) (by omega) hnode hedge
  have hcu : CellAt u (base+2*p.1) (cell xs p.1) := by
    unfold CellAt
    rw [hum]
    exact hm p.1 hp
  obtain ⟨v,hv,hvm,hvf,hvb⟩ :=
    CleanRAMJunctionCell.cell_runs u base p.1 p.2 (cell xs p.1) hcr
      (by omega) (by omega) (by have := cell_bound xs K p.1 hxs; omega) hcu
  have hvr (r : Reg) (h : 20≤r.val) : regVal v r=regVal u r :=
    congrArg Fin.val (run_frame hv (CleanRAMJunctionCell.preserves_control r h))
  have hready : Ready v nodes edges base (left+1) :=
    ⟨(hvr 20 (by decide)).trans hur.nodesReg,(hvr 21 (by decide)).trans hur.edgesReg,
      (hvr 22 (by decide)).trans hur.baseReg,(hvr 23 (by decide)).trans hur.count⟩
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs v nodes edges base left hready hn he
  have hframe (x : Word w) (h1 : x≠encode w (base+2*p.1)) (h2 : x≠encode w (base+2*p.1+1)) :
      t.mem x=s.mem x := by rw [htm,hvf _ h1 h2,hum]
  have htcell : CellAt t (base+2*p.1) (push (cell xs p.1) p.2) := by
    unfold CellAt
    rw [htm]
    exact hvm
  refine ⟨t,Runs.seq hu (Runs.seq hv ht),htr,update_at s t base K xs p hp hf hm htcell hframe,?_,
    htb.trans (hvb.trans hub)⟩
  intro x hx
  unfold Outside at hx
  apply hframe
  · intro he'
    have hh := congrArg Fin.val he'
    rw [encode_exact _ _ (by omega)] at hh
    omega
  · intro he'
    have hh := congrArg Fin.val he'
    rw [encode_exact _ _ (by omega)] at hh
    omega

#print axioms body_runs
end AssemblyP1.CleanRAMJunctionStep
