import AssemblyP1.CleanRAMOuterHeader
import AssemblyP1.CleanRAMLowHeader

/-! Fixed-header to graph, and graph to large-selector calling
conventions. The latter restores only three registers, so every
computed graph pointer and connectivity result is retained. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMOuterGraphCall
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMOuterLayout CleanRAMOuterHeader CleanRAMLargeControlMem CleanRAMSpill
open CleanRAMGraphGatherStep (Ready)
open CleanRAMLowHeader

def setup : List Arith := [.imm 24 32,.imm 6 3,.bin .div 27 27 6]
def prepare : Code :=
  .seq (load 1 [27,26,9]) (.seq (restoreCode 4 [23,16,28])
    (.seq (restoreCode 10 [10,11,25]) (block (setup.map Arith.instr))))

theorem prepare_runs {n L : ℕ} (s : State (width n L))
    (confidence root alloc dn : ℕ) (hh : Header s n L confidence)
    (hd : ValuesAt s 0 4 [root,alloc,dn]) (hL : 2≤L) (hn : 64*L≤n)
    (ht : confidence≤n+5) (hr : root≤alloc) (ha : alloc≤descriptor n L)
    (hdn : dn≤n) :
    ∃ t,Runs prepare s t 87 ∧ Ready t root 32 (graphBase n L) L (n/3) ∧
      regVal t 28=dn ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hf := limit_fit n L hL hn
  unfold limit nearBase at hf
  have hdesc : descriptor n L<2^width n L := by unfold descriptor; omega
  have hnL : n≤n*L := by nlinarith
  have hLL : L≤n*L := by nlinarith
  have hg : graphBase n L<2^width n L := by unfold graphBase descriptor; omega
  have hnear : nearBase n L<2^width n L := by unfold nearBase; omega
  obtain ⟨u,hu,hur,hum,hub,hu31,_⟩ :=
    CleanRAMLowHeader.load_runs s 1 [27,26,9] [n,L,confidence]
      (by simp; omega) (by decide) (by decide) rfl
      (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> omega) hh.dims
  have hud : ValuesAt u 0 4 [root,alloc,dn] := by intro i; rw [hum]; exact hd i
  obtain ⟨v,hv,hvr,hvm,hvb,hvf⟩ :=
    CleanRAMLargeControlMem.load_runs u 0 4 [23,16,28] [root,alloc,dn] hu31
      (by simp; omega) (by decide) (by decide) rfl
      (by intro a ha'; simp at ha'; rcases ha' with rfl|rfl|rfl <;> omega) hud
  have hv31 := (hvf 31 (by decide) (by decide)).trans hu31
  have hvl : ValuesAt v 0 10 [descriptor n L,nearBase n L,graphBase n L] := by
    intro i; rw [hvm,hum]; exact hh.layout i
  obtain ⟨q,hq,hqr,hqm,hqb,hqf⟩ :=
    CleanRAMLargeControlMem.load_runs v 0 10 [10,11,25] _ hv31
      (by simp; omega) (by decide) (by decide) rfl
      (by intro a ha'; simp at ha'; rcases ha' with rfl|rfl|rfl <;> omega) hvl
  change [regVal u 27,regVal u 26,regVal u 9]=_ at hur
  change [regVal v 23,regVal v 16,regVal v 28]=_ at hvr
  change [regVal q 10,regVal q 11,regVal q 25]=_ at hqr
  simp only [List.cons.injEq,and_true] at hur hvr hqr
  have hq27 := (hqf 27 (by decide) (by decide)).trans ((hvf 27 (by decide) (by decide)).trans hur.1)
  have hq26 := (hqf 26 (by decide) (by decide)).trans ((hvf 26 (by decide) (by decide)).trans hur.2.1)
  have hq23 := (hqf 23 (by decide) (by decide)).trans hvr.1
  have hq28 := (hqf 28 (by decide) (by decide)).trans hvr.2.2
  have hsafe : Safe (width n L) setup (regVal q) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,hq27,
      show 32<2^width n L by omega,show 3<2^width n L by omega,show n/3<2^width n L by omega]
  obtain ⟨t,ht,htr,htm,htb⟩ := block_refines setup q hsafe
  refine ⟨t,Runs.seq hu (Runs.seq hv (Runs.seq hq ht)),⟨?_,?_,?_,?_,?_⟩,?_,
    htm.trans (hqm.trans (hvm.trans hum)),htb.trans (hqb.trans (hvb.trans hub))⟩ <;>
    rw [htr] <;> simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,hq27,hq26,hq23,hq28,hqr.2.2]

def handoff : Code :=
  .seq (load 1 [0,5,1]) (.seq (restoreCode 10 [24]) (.prim (.mov 31 5)))

theorem handoff_runs {n L : ℕ} (s : State (width n L)) (confidence : ℕ)
    (hh : Header s n L confidence) (hL : 2≤L) (hn : 64*L≤n)
    (ht : confidence≤n+5) :
    ∃ t,Runs handoff s t 39 ∧ regVal t 0=n ∧ regVal t 1=confidence ∧
      regVal t 24=descriptor n L ∧ regVal t 31=L ∧ t.mem=s.mem ∧ t.bits=s.bits ∧
      (∀ r : Reg,r≠0 → r≠1 → r≠5 → r≠24 → r≠30 → r≠31 → regVal t r=regVal s r) := by
  have hf := limit_fit n L hL hn
  unfold limit nearBase at hf
  have hdesc : descriptor n L<2^width n L := by unfold descriptor; omega
  have hnL : n≤n*L := by nlinarith
  have hLL : L≤n*L := by nlinarith
  obtain ⟨u,hu,hur,hum,hub,hu31,huf⟩ :=
    CleanRAMLowHeader.load_runs s 1 [0,5,1] [n,L,confidence]
      (by simp; omega) (by decide) (by decide) rfl
      (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> omega) hh.dims
  have hud : ValuesAt u 0 10 [descriptor n L] := by
    intro i
    have h : i.val=0 := by have hi : i.val<1 := i.isLt; omega
    rw [hum]
    simpa [h] using value_at s 0 10 [descriptor n L,nearBase n L,graphBase n L] hh.layout 0 (by simp)
  obtain ⟨v,hv,hvr,hvm,hvb,hvf⟩ :=
    CleanRAMLargeControlMem.load_runs u 0 10 [24] [descriptor n L] hu31
      (by simp; omega) (by decide) (by decide) rfl (by simp [hdesc]) hud
  change [regVal u 0,regVal u 5,regVal u 1]=_ at hur
  change [regVal v 24]=_ at hvr
  simp only [List.cons.injEq,and_true] at hur hvr
  let t := (Instr.mov 31 5).exec v
  have h31 : regVal t 31=L := (hvf 5 (by decide) (by decide)).trans hur.2.1
  refine ⟨t,Runs.seq hu (Runs.seq hv (Runs.prim _ _)),(hvf 0 (by decide) (by decide)).trans hur.1,
    (hvf 1 (by decide) (by decide)).trans hur.2.2,hvr,h31,hvm.trans hum,hvb.trans hub,?_⟩
  intro r h0 h1 h5 h24 h30 h31
  exact (congrArg Fin.val (instr_frame r (.mov 31 5) v h31)).trans
    ((hvf r h30 (by simp [h24])).trans (huf r h30 h31 (by simp [h0,h1,h5])))

#print axioms prepare_runs
#print axioms handoff_runs
end AssemblyP1.CleanRAMOuterGraphCall
