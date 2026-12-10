import AssemblyP1.CleanRAMFallbackPointers

/-! One exact lexicographic-minimum fold step over the real arc words.
On equality the current best is retained. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFallbackStep
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMChainMemory (Idx)
open CleanRAMFallbackPointers (pointer_of_arc)
open CleanRAMArcLoop
open CleanRAMReachMarks (boolWord)
open CleanObservedGraph CleanArrayPropagation CleanCircularMatcher
variable {w L K : ℕ}

def select (a : Array (Arc L K)) (j i : Idx a) : Idx a :=
  if readWord (wordAt a i) < readWord (wordAt a j) then i else j

structure Ready (s : State w) (arc i left : ℕ) (a : Array (Arc L K)) (j : Idx a) : Prop where
  arcReg : regVal s 16=arc
  idReg : regVal s 25=i
  countReg : regVal s 27=left
  edgeReg : regVal s 28=a.size
  bestReg : regVal s 23=j.val
  lenReg : regVal s 31=L

def choose : Code := .branch 12 (.prim (.mov 23 25)) .skip
def advance : List Arith := [.imm 6 1,.bin .add 25 25 6,.bin .sub 27 27 6]
def body : Code := .seq CleanRAMFallbackPointers.code
  (.seq CleanRAMLexLoop.code (.seq choose (block (advance.map Arith.instr))))

theorem choose_runs (s : State w) (i j : ℕ) (b : Bool)
    (h25 : regVal s 25=i) (h23 : regVal s 23=j) (h12 : regVal s 12=boolWord b) :
    ∃ t,Runs choose s t 2 ∧ regVal t 23=(if b then i else j) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  cases b
  · have hz : (s.get 12).val=0 := h12
    exact ⟨s,Runs.no hz (Runs.skip s),h23,rfl,rfl⟩
  · have hn : (s.get 12).val≠0 := by change regVal s 12≠0; rw [h12]; decide
    exact ⟨(Instr.mov 23 25).exec s,Runs.yes hn (Runs.prim _ _),h25,rfl,rfl⟩

theorem advance_runs (s : State w) (arc i left : ℕ) (a : Array (Arc L K)) (j : Idx a)
    (hr : Ready s arc i (left+1) a j) (hf : i+1<2^w) (hw : 1<2^w) :
    ∃ t,Runs (block (advance.map Arith.instr)) s t 7 ∧
      Ready t arc (i+1) left a j ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hl : left< 2^w := by
    have h := (s.get 27).isLt
    change regVal s 27<2^w at h
    rw [hr.countReg] at h
    omega
  have hs : Safe w advance (regVal s) := by
    simp [advance,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.idReg,hr.countReg,hl,hf,hw]
  obtain ⟨t,ht,hv,hm,hb⟩ := block_refines advance s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_,?_,?_⟩,hm,hb⟩ <;> rw [hv] <;>
    simp [advance,calculate,Arith.result,Arith.update,Arith.dst,natEval,
      hr.arcReg,hr.idReg,hr.countReg,hr.edgeReg,hr.bestReg,hr.lenReg]

set_option maxHeartbeats 1000000 in
theorem body_runs (s : State w) (arc lo hi left : ℕ) (a : Array (Arc L K)) (i j : Idx a)
    (hr : Ready s arc i.val (left+1) a j) (ha : ArcListAt s lo hi arc a.toList)
    (hhi : hi+1<2^w) (hf : arc+7*a.size+1<2^w) (hw : 4≤2^w) :
    ∃ t k,Runs body s t k ∧ k≤23*L+44 ∧ Ready t arc (i.val+1) left a (select a j i) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨p,hplo,hphi,hp,hpr⟩ := pointer_of_arc s lo hi arc a ha i
  obtain ⟨q,hqlo,hqhi,hq,hqr⟩ := pointer_of_arc s lo hi arc a ha j
  obtain ⟨u,hu,hur,hum,hub⟩ :=
    CleanRAMFallbackPointers.setup_runs s arc p q a i j hr.arcReg hr.idReg hr.bestReg hr.lenReg
      hp hq hf (by omega) (by omega)
  have hreadP := CleanRAMLexRead.words_read s p (wordAt a i) hpr
  have hreadQ := CleanRAMLexRead.words_read s q (wordAt a j) hqr
  obtain ⟨v,k,hv,hk,hv2,hv12,hvm,hvb⟩ :=
    CleanRAMLexLoop.loop_runs u p q (readWord (wordAt a i)) (readWord (wordAt a j))
      (by simpa [readWord] using hur)
      (CleanRAMLexRead.words_mem s u _ _ hreadP hum) (CleanRAMLexRead.words_mem s u _ _ hreadQ hum)
      (by simp [readWord]) (by simp [readWord]; omega) (by simp [readWord]; omega) hw
  have hvreg (r : Reg) (h : r∈[(16 : Reg),23,25,27,28,31]) : regVal v r=regVal s r := by
    have hp : preserves r CleanRAMFallbackPointers.code := by
      apply CleanRAMFallbackPointers.preserves_setup
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hq : preserves r CleanRAMLexLoop.code := by
      apply CleanRAMLexLoop.code_preserves
      simp at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (congrArg Fin.val (run_frame hv hq)).trans (congrArg Fin.val (run_frame hu hp))
  obtain ⟨z,hz,hz23,hzm,hzb⟩ :=
    choose_runs v i.val j.val (decide (readWord (wordAt a i) < readWord (wordAt a j)))
      ((hvreg 25 (by decide)).trans hr.idReg) ((hvreg 23 (by decide)).trans hr.bestReg) hv12
  have hzreg (r : Reg) (hne : r≠23) : regVal z r=regVal v r :=
    congrArg Fin.val (run_frame hz (by exact ⟨hne,trivial⟩))
  have hzr : Ready z arc i.val (left+1) a (select a j i) := by
    refine ⟨(hzreg 16 (by decide)).trans ((hvreg 16 (by decide)).trans hr.arcReg),
      (hzreg 25 (by decide)).trans ((hvreg 25 (by decide)).trans hr.idReg),
      (hzreg 27 (by decide)).trans ((hvreg 27 (by decide)).trans hr.countReg),
      (hzreg 28 (by decide)).trans ((hvreg 28 (by decide)).trans hr.edgeReg),?_,
      (hzreg 31 (by decide)).trans ((hvreg 31 (by decide)).trans hr.lenReg)⟩
    rw [hz23]
    unfold select
    split_ifs <;> simp_all
  obtain ⟨t,ht,htr,htm,htb⟩ := advance_runs z arc i.val left a (select a j i) hzr (by have := i.isLt; omega) (by omega)
  simp only [readWord,List.length_ofFn] at hk
  exact ⟨t,1+31+(1+k+(1+2+7)),Runs.seq hu (Runs.seq hv (Runs.seq hz ht)),by omega,htr,
    htm.trans (hzm.trans (hvm.trans hum)),htb.trans (hzb.trans (hvb.trans hub))⟩

#print axioms body_runs
end AssemblyP1.CleanRAMFallbackStep
