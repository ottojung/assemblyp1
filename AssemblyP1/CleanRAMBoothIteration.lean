import AssemblyP1.CleanRAMBoothStep

/-! The fuel-bounded source loop is executed by a real loop counter.
A terminated source state is kept unchanged on remaining iterations;
this costs only constant work per iteration and at most 3G iterations. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMBoothIteration
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMBoothRead CleanRAMPlacement
open ResearchQuestions
variable {w : ℕ}

def guard : List Arith :=
  [.bin .lt 12 0 3,.bin .lt 13 1 3,.bin .lt 14 2 3,
   .bin .mul 12 12 13,.bin .mul 12 12 14]
def active : Code := .branch 12 CleanRAMBoothStep.code .skip
def advance : Code := .prim (.bin .sub 7 7 5)
def body : Code := .seq (block (guard.map Arith.instr)) (.seq active advance)

theorem guard_preserves (r : Reg) (h12 : r≠12) (h13 : r≠13) (h14 : r≠14) :
    preserves r (block (guard.map Arith.instr)) := by
  simp [guard,block,preserves,preservesInstr,Arith.instr,h12,h13,h14]

theorem guard_runs (s : State w) (src G : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src G st) (hw : 1<2^w) :
    ∃ t,Runs (block (guard.map Arith.instr)) s t 11 ∧ Ready t src G st ∧
      (regVal t 12≠0 ↔ ¬CleanMinRotation.done (h:=G) st) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w guard (regVal s) := by
    simp [guard,Safe,Arith.result,Arith.update,Arith.dst,natEval,hr.i,hr.j,hr.k,hr.size]
    all_goals split_ifs <;> omega
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines guard s hs
  have hready : Ready t src G st := by
    apply frame s t src G st hr
    intro r h
    have hn (k : Reg) (hk : 6<k.val) : r≠k := by intro he; rw [he] at h; omega
    exact congrArg Fin.val (run_frame ht (guard_preserves r (hn 12 (by decide)) (hn 13 (by decide)) (hn 14 (by decide))))
  refine ⟨t,ht,hready,?_,hm,hb⟩
  rw [hreg]
  simp [guard,calculate,Arith.result,Arith.update,Arith.dst,natEval,hr.i,hr.j,hr.k,hr.size,CleanMinRotation.done]
  omega

theorem active_runs (s : State w) (D : DNAGenome) (src : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src D.len st)
    (hg : regVal s 12≠0 ↔ ¬CleanMinRotation.done (h:=D.len) st)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w) (hm : ReadAt s src D.sym) :
    ∃ t k,Runs active s t k ∧ k≤57 ∧
      Ready t src D.len (if CleanMinRotation.done (h:=D.len) st then st else CleanMinRotation.next D.sym D.len_pos st) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  by_cases hd : CleanMinRotation.done (h:=D.len) st
  · have hz : regVal s 12=0 := by by_contra h; exact hg.mp h hd
    exact ⟨s,2,Runs.no hz (Runs.skip s),by decide,by simpa [hd] using hr,rfl,rfl⟩
  · obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := CleanRAMBoothStep.step_runs s D src st hr hd hf hw hm
    exact ⟨t,1+k,Runs.yes (hg.mpr hd) ht,by omega,by simpa [hd] using htr,htm,htb⟩

theorem advance_runs (s : State w) (src G fuel : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src G st) (h7 : regVal s 7=fuel+1) :
    ∃ t,Runs advance s t 1 ∧ Ready t src G st ∧ regVal t 7=fuel ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := (Instr.bin .sub 7 7 5).exec s
  have ht : Runs advance s t 1 := Runs.prim _ _
  have hready : Ready t src G st := by
    apply frame s t src G st hr
    intro r h
    have hn : r≠7 := by intro he; rw [he] at h; omega
    exact congrArg Fin.val (run_frame ht (by simpa [advance,preserves,preservesInstr] using hn))
  have ht7 : regVal t 7=fuel := by
    change regVal (s.put 7 (CleanRAMArithmetic.sub (s.get 7) (s.get 5))) 7=_
    rw [at_put_same,sub_exact]
    change regVal s 7-regVal s 5=_
    rw [h7,hr.one]
    omega
  exact ⟨t,ht,hready,ht7,rfl,rfl⟩

theorem body_runs (s : State w) (D : DNAGenome) (src fuel : ℕ) (st : CleanMinRotation.State)
    (hr : Ready s src D.len st) (h7 : regVal s 7=fuel+1)
    (hf : src+D.len<2^w) (hw : 4*D.len+4<2^w) (hm : ReadAt s src D.sym) :
    ∃ t k,Runs body s t k ∧ k≤71 ∧
      Ready t src D.len (if CleanMinRotation.done (h:=D.len) st then st else CleanMinRotation.next D.sym D.len_pos st) ∧
      regVal t 7=fuel ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  obtain ⟨u,hu,hur,hug,hum,hub⟩ := guard_runs s src D.len st hr (by omega)
  obtain ⟨v,j,hv,hj,hvr,hvm,hvb⟩ := active_runs u D src st hur hug hf hw
    (by intro i; rw [hum]; exact hm i)
  have hu7 : regVal u 7=fuel+1 :=
    (congrArg Fin.val (run_frame hu (guard_preserves 7 (by decide) (by decide) (by decide)))).trans h7
  have hv7 : regVal v 7=fuel+1 :=
    (congrArg Fin.val (run_frame hv (show preserves 7 active from ⟨CleanRAMBoothStep.step_preserves 7 (Or.inl rfl),trivial⟩))).trans hu7
  obtain ⟨t,ht,htr,ht7,htm,htb⟩ := advance_runs v src D.len fuel _ hvr hv7
  exact ⟨t,1+11+(1+j+1),Runs.seq hu (Runs.seq hv ht),by omega,htr,ht7,
    htm.trans (hvm.trans hum),htb.trans (hvb.trans hub)⟩

theorem preserves_high (r : Reg) (hr : 23≤r.val) : preserves r body := by
  have hn (k : Reg) (hk : k.val<23) : r≠k := by intro he; rw [he] at hr; omega
  exact ⟨guard_preserves r (hn 12 (by decide)) (hn 13 (by decide)) (hn 14 (by decide)),
    ⟨CleanRAMBoothStep.step_preserves r (Or.inr hr),trivial⟩,hn 7 (by decide)⟩

#print axioms body_runs
end AssemblyP1.CleanRAMBoothIteration
