import AssemblyP1.CleanRAMNearSource
import AssemblyP1.CleanGuardWordBounds

/-! The near guard and cap, using bounded arithmetic blocks of fixed
length. No candidate evaluation is invoked by this code. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMNearGuard
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMNearGrid CleanRAMNearPairs CleanRAMNearSource CleanRAMRegisterFrame
open CleanLinearRuntime CleanScoreWidth CleanGuardWordBounds

-- 13=L, 20=n, 21=t, 22=input base, 11=candidate destination.
def countBlock : List Arith := [.imm 0 32,.bin .mul 18 0 21,.imm 19 1]
def capHalf : List Arith := [.imm 0 2,.bin .mul 1 18 0,.bin .div 23 13 0]
def testBlock : List Arith :=
  [.imm 0 3,.bin .div 0 20 0,.bin .lt 2 0 1,.bin .sub 2 19 2]
def divBlock : List Arith := [.bin .mul 0 13 21,.bin .div 0 20 0,.bin .lt 1 0 23]
def capCode : Code := .branch 1 (.prim (.mov 23 0)) .skip
def addrCode : Code := block [.mov 10 22,.bin .add 12 22 13]
def guardCode : Code := .seq (acode countBlock)
  (.seq (acode capHalf) (.seq (acode testBlock)
    (.seq (acode divBlock) (.seq capCode addrCode))))

theorem count_runs {w : ℕ} (s : State w) (t : ℕ)
    (hf : 32<2^w) (hq : nearQ t<2^w) (ht : regVal s 21=t) :
    ∃ u,Runs (acode countBlock) s u 7 ∧
      regVal u 18=nearQ t ∧ regVal u 19=1 ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  have hs : Safe w countBlock (regVal s) := by
    unfold nearQ at hq
    have h1 : 1<2^w := by omega
    simp [countBlock,Safe,Arith.result,Arith.update,Arith.dst,natEval,ht,hf,hq,h1]
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines countBlock s hs
  exact ⟨u,hu,by rw [hv]; simp [countBlock,calculate,Arith.result,Arith.update,Arith.dst,natEval,ht,nearQ],
    by rw [hv]; simp [countBlock,calculate,Arith.result,Arith.update,Arith.dst,natEval],hm,hb⟩

theorem half_runs {w : ℕ} (s : State w) (L q : ℕ)
    (hf : 2<2^w) (hq : 2*q<2^w)
    (hL : regVal s 13=L) (h18 : regVal s 18=q) :
    ∃ u,Runs (acode capHalf) s u 7 ∧ regVal u 1=2*q ∧
      regVal u 23=L/2 ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  have hlf : L<2^w := hL ▸ (s.get 13).isLt
  have hd := Nat.div_le_self L 2
  have hs : Safe w capHalf (regVal s) := by
    simp [capHalf,Safe,Arith.result,Arith.update,Arith.dst,natEval,hL,h18,hf]
    omega
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines capHalf s hs
  refine ⟨u,hu,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [capHalf,calculate,Arith.result,Arith.update,Arith.dst,natEval,hL,h18,Nat.mul_comm]

theorem test_runs {w : ℕ} (s : State w) (n q : ℕ)
    (hf : 3<2^w) (hn : regVal s 20=n) (h1 : regVal s 1=2*q) (h19 : regVal s 19=1) :
    ∃ u,Runs (acode testBlock) s u 9 ∧
      regVal u 2=(if 2*q≤n/3 then 1 else 0) ∧ u.mem=s.mem ∧ u.bits=s.bits := by
  have hnf : n<2^w := hn ▸ (s.get 20).isLt
  have hd := Nat.div_le_self n 3
  have hs : Safe w testBlock (regVal s) := by
    simp [testBlock,Safe,Arith.result,Arith.update,Arith.dst,natEval,hn,h1,h19,hf]
    split_ifs <;> omega
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines testBlock s hs
  refine ⟨u,hu,?_,hm,hb⟩
  rw [hv]
  simp [testBlock,calculate,Arith.result,Arith.update,Arith.dst,natEval,hn,h1,h19]
  by_cases h : 2*q≤n/3 <;> simp [h,show (n/3<2*q) ↔ ¬2*q≤n/3 by omega]

theorem div_runs {w : ℕ} (s : State w) (n L t : ℕ)
    (hf : 1<2^w) (hp : L*t<2^w) (hn : regVal s 20=n)
    (hL : regVal s 13=L) (ht : regVal s 21=t) (h23 : regVal s 23=L/2) :
    ∃ u,Runs (acode divBlock) s u 7 ∧
      regVal u 0=n/(L*t) ∧ regVal u 1=(if n/(L*t)<L/2 then 1 else 0) ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  have hnf : n<2^w := hn ▸ (s.get 20).isLt
  have hd := Nat.div_le_self n (L*t)
  have hs : Safe w divBlock (regVal s) := by
    simp [divBlock,Safe,Arith.result,Arith.update,Arith.dst,natEval,hn,hL,ht,h23,hp]
    split_ifs <;> omega
  obtain ⟨u,hu,hv,hm,hb⟩ := block_refines divBlock s hs
  refine ⟨u,hu,?_,?_,hm,hb⟩ <;> rw [hv] <;>
    simp [divBlock,calculate,Arith.result,Arith.update,Arith.dst,natEval,hn,hL,ht,h23]

theorem cap_runs {w : ℕ} (s : State w) (n L t : ℕ)
    (h0 : regVal s 0=n/(L*t)) (h23 : regVal s 23=L/2)
    (h1 : regVal s 1=(if n/(L*t)<L/2 then 1 else 0)) :
    ∃ u,Runs capCode s u 2 ∧ regVal u 23=nearRmax L n t ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  by_cases h : n/(L*t)<L/2
  · let u := (Instr.mov 23 0).exec s
    have hg : (s.get 1).val≠0 := by change regVal s 1≠0; rw [h1,ite_eq_left h]; decide
    refine ⟨u,Runs.yes hg (Runs.prim (.mov 23 0) s),?_,rfl,rfl⟩
    change regVal s 0=_
    rw [h0,nearRmax,min_eq_right h.le]
  · have hz : (s.get 1).val=0 := by change regVal s 1=0; rw [h1,ite_eq_right h]
    exact ⟨s,Runs.no hz (Runs.skip s),by rw [h23,nearRmax,min_eq_left (by omega)],rfl,rfl⟩

theorem addr_runs {w : ℕ} (s : State w) (base L : ℕ)
    (hf : base+L<2^w) (h22 : regVal s 22=base) (h13 : regVal s 13=L) :
    ∃ u,Runs addrCode s u 5 ∧ regVal u 10=base ∧ regVal u 12=base+L ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  let a := (Instr.mov 10 22).exec s
  let u := (Instr.bin .add 12 22 13).exec a
  have ha22 : regVal a 22=base := by simpa [a,Instr.exec,at_put_other] using h22
  have ha13 : regVal a 13=L := by simpa [a,Instr.exec,at_put_other] using h13
  have ha10 : regVal a 10=base := h22
  have hu12 : regVal u 12=base+L := by
    change (CleanRAMArithmetic.add (a.get 22) (a.get 13)).val=_
    rw [add_exact _ _ (by change regVal a 22+regVal a 13<2^w; rw [ha22,ha13]; exact hf)]
    change regVal a 22+regVal a 13=_
    rw [ha22,ha13]
  exact ⟨u,block_runs _ s,by simpa [u,Instr.exec,at_put_other] using ha10,hu12,rfl,rfl⟩

/-- Syntactic frame for every register not touched by the guard. -/
def Untouched (r : Reg) : Prop :=
  r≠0 ∧ r≠1 ∧ r≠2 ∧ r≠10 ∧ r≠12 ∧ r≠18 ∧ r≠19 ∧ r≠23

theorem guard_preserves (r : Reg) (hr : Untouched r) : preserves r guardCode := by
  obtain ⟨h0,h1,h2,h10,h12,h18,h19,h23⟩ := hr
  simp [guardCode,acode,countBlock,capHalf,testBlock,divBlock,capCode,addrCode,
    Arith.instr,block,preserves,preservesInstr,h0,h1,h2,h10,h12,h18,h19,h23]

macro "guard_frame" : tactic =>
  `(tactic| simp [Untouched,acode,countBlock,capHalf,testBlock,divBlock,
    capCode,addrCode,Arith.instr,block,preserves,preservesInstr])

theorem guard_runs {n L t : ℕ} (s : State (width n L)) (base dst : ℕ)
    (hL : 2≤L) (ht : t≤n+5)
    (h13 : regVal s 13=L) (h20 : regVal s 20=n) (h21 : regVal s 21=t)
    (h22 : regVal s 22=base) (h11 : regVal s 11=dst)
    (hbase : base+L<2^width n L) :
    ∃ u,Runs guardCode s u 42 ∧
      PairReady u base dst L (nearRmax L n t) (nearQ t) ∧
      regVal u 2=(if 2*nearQ t≤n/3 then 1 else 0) ∧
      u.mem=s.mem ∧ u.bits=s.bits := by
  obtain ⟨_,_,_,hp,hq,h64,_,_⟩ := guards_fit n L t 0 0 0 hL ht (by omega) (by omega) (by omega)
  have hp' := widen (by decide : 8≤16) hp
  have hq' := widen (by decide : 8≤16) hq
  have hf := widen (by decide : 8≤16) h64
  obtain ⟨a,ha,ha18,ha19,ham,hab⟩ := count_runs s t (by omega) (by omega) h21
  have ha13 : regVal a 13=L :=
    (congrArg Fin.val (run_frame ha (by guard_frame : preserves 13 (acode countBlock)))).trans h13
  obtain ⟨b,hb,hb1,hb23,hbm,hbb⟩ := half_runs a L (nearQ t) (by omega) hq' ha13 ha18
  have habrun := Runs.seq ha hb
  have hb20 : regVal b 20=n :=
    (congrArg Fin.val (run_frame habrun (by guard_frame : preserves 20 (.seq (acode countBlock) (acode capHalf))))).trans h20
  have hb19 : regVal b 19=1 :=
    (congrArg Fin.val (run_frame hb (by guard_frame : preserves 19 (acode capHalf)))).trans ha19
  obtain ⟨c,hc,hc2,hcm,hcb⟩ := test_runs b n (nearQ t) (by omega) hb20 hb1 hb19
  have habcrun := Runs.seq habrun hc
  have hc20 : regVal c 20=n :=
    (congrArg Fin.val (run_frame hc (by guard_frame : preserves 20 (acode testBlock)))).trans hb20
  have hc13 : regVal c 13=L :=
    (congrArg Fin.val (run_frame habcrun (by guard_frame : preserves 13 (.seq (.seq (acode countBlock) (acode capHalf)) (acode testBlock))))).trans h13
  have hc21 : regVal c 21=t :=
    (congrArg Fin.val (run_frame habcrun (by guard_frame : preserves 21 (.seq (.seq (acode countBlock) (acode capHalf)) (acode testBlock))))).trans h21
  have hc23 : regVal c 23=L/2 :=
    (congrArg Fin.val (run_frame hc (by guard_frame : preserves 23 (acode testBlock)))).trans hb23
  obtain ⟨d,hd,hd0,hd1,hdm,hdb⟩ := div_runs c n L t (by omega) hp' hc20 hc13 hc21 hc23
  have hd23 : regVal d 23=L/2 :=
    (congrArg Fin.val (run_frame hd (by guard_frame : preserves 23 (acode divBlock)))).trans hc23
  obtain ⟨e,he,he23,hem,heb⟩ := cap_runs d n L t hd0 hd23 hd1
  have hpre := Runs.seq habcrun (Runs.seq hd he)
  have he22 : regVal e 22=base :=
    (congrArg Fin.val (run_frame hpre (by guard_frame))).trans h22
  have he13 : regVal e 13=L :=
    (congrArg Fin.val (run_frame hpre (by guard_frame))).trans h13
  obtain ⟨u,hu,hu10,hu12,hum,hub⟩ := addr_runs e base L hbase he22 he13
  have hrun : Runs guardCode s u 42 := Runs.seq ha (Runs.seq hb (Runs.seq hc (Runs.seq hd (Runs.seq he hu))))
  have hv (r : Reg) (hr : Untouched r) : regVal u r=regVal s r :=
    congrArg Fin.val (run_frame hrun (guard_preserves r hr))
  have htail := Runs.seq hb (Runs.seq hc (Runs.seq hd (Runs.seq he hu)))
  have hu18 : regVal u 18=nearQ t :=
    (congrArg Fin.val (run_frame htail (by guard_frame))).trans ha18
  have hu19 : regVal u 19=1 :=
    (congrArg Fin.val (run_frame htail (by guard_frame))).trans ha19
  have hu23 : regVal u 23=nearRmax L n t :=
    (congrArg Fin.val (run_frame hu (by guard_frame : preserves 23 addrCode))).trans he23
  have hu2 : regVal u 2=(if 2*nearQ t≤n/3 then 1 else 0) :=
    (congrArg Fin.val (run_frame (Runs.seq hd (Runs.seq he hu)) (by guard_frame))).trans hc2
  exact ⟨u,hrun,⟨hu10,hu12,(hv 11 (by guard_frame)).trans h11,
    (hv 13 (by guard_frame)).trans h13,hu18,hu19,hu23⟩,hu2,
    hum.trans (hem.trans (hdm.trans (hcm.trans (hbm.trans ham)))),
    hub.trans (heb.trans (hdb.trans (hcb.trans (hbb.trans hab))))⟩

#print axioms guard_runs
#print axioms count_runs
#print axioms half_runs
#print axioms test_runs
#print axioms div_runs
#print axioms cap_runs
#print axioms addr_runs
end AssemblyP1.CleanRAMNearGuard
