import AssemblyP1.CleanRAMFallbackStep

/-! The exact no-junction fallback fold, scanning every observed arc
once and comparing its word against the current best. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFallback
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMChainMemory (Idx)
open CleanRAMFallbackStep
open CleanRAMAdjacencyLoop (SeqIds)
open CleanRAMArcLoop
open CleanObservedGraph CleanArrayPropagation
variable {w L K : ℕ}

def loopCode : Code := .loop 27 CleanRAMFallbackStep.body
def setup : List Instr := [.imm 25 0,.imm 23 0,.mov 27 28]
def code : Code := .seq (block setup) loopCode

theorem arcs_mem' (s t : State w) (lo hi arc : ℕ) (es : List (Arc L K))
    (ha : ArcListAt s lo hi arc es) (hm : t.mem=s.mem) :
    ArcListAt t lo hi arc es := by
  induction es generalizing arc with
  | nil => trivial
  | cons e es ih =>
    refine ⟨?_,ih (arc+7) ha.2⟩
    apply CleanRAMArcLoop.arc_frame s t lo hi arc e ha.1
    · intro j hj
      rw [hm]
    · intro j hj hj'
      rw [hm]

set_option maxHeartbeats 1000000 in
theorem loop_runs (s : State w) (arc lo hi i : ℕ) (a : Array (Arc L K)) (xs : List (Idx a)) (best : Idx a)
    (hr : Ready s arc i xs.length a best) (ha : ArcListAt s lo hi arc a.toList)
    (hseq : SeqIds i xs) (hhi : hi+1<2^w) (hf : arc+7*a.size+1<2^w) (hw : 4≤2^w) :
    ∃ t k,Runs loopCode s t k ∧ k≤(23*L+45)*xs.length+1 ∧
      Ready t arc (i+xs.length) 0 a (xs.foldl (select a) best) ∧
      t.mem=s.mem ∧ t.bits=s.bits := by
  induction xs generalizing s i best with
  | nil => exact ⟨s,1,Runs.done hr.countReg,by simp,by simpa using hr,rfl,rfl⟩
  | cons e es ih =>
    have he : e.val=i := hseq.1
    have hr' : Ready s arc e.val (es.length+1) a best := by rw [he]; exact hr
    obtain ⟨u,j,hu,hj,hur,hum,hub⟩ :=
      body_runs s arc lo hi es.length a e best hr' ha hhi hf hw
    obtain ⟨t,k,ht,hk,htr,htm,htb⟩ := ih u (i+1) (select a best e) (by simpa [he] using hur)
      (arcs_mem' s u lo hi arc a.toList ha hum) hseq.2
    have hg : (s.get 27).val≠0 := by change regVal s 27≠0; rw [hr.countReg]; simp
    refine ⟨t,1+j+k,Runs.more hg hu ht,?_,?_,htm.trans hum,htb.trans hub⟩
    · simp only [List.length_cons,Nat.mul_succ]; omega
    · simpa only [List.length_cons,List.foldl_cons,Nat.add_assoc,Nat.add_comm 1] using htr

theorem fallback_runs (s : State w) (arc lo hi : ℕ) (a : Array (Arc L K))
    (hne : 0< a.size)
    (h16 : regVal s 16=arc) (h28 : regVal s 28=a.size) (h31 : regVal s 31=L)
    (ha : ArcListAt s lo hi arc a.toList)
    (hhi : hi+1<2^w) (hf : arc+7*a.size+1<2^w) (hw : 4≤2^w) :
    ∃ t k,Runs code s t k ∧ k≤(23*L+45)*a.size+9 ∧
      regVal t 23=(fallbackIdx a hne).val ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let u := execBlock setup s
  have hu : Runs (block setup) s u 7 := block_runs _ _
  have hzero : (encode w 0).val=0 := encode_exact _ _ (by omega)
  have hur : Ready u arc 0 a.size a ⟨0,hne⟩ :=
    ⟨h16,hzero,h28,h28,hzero,h31⟩
  obtain ⟨t,k,ht,hk,htr,htm,htb⟩ :=
    loop_runs u arc lo hi 0 a (List.finRange a.size) ⟨0,hne⟩ (by simpa using hur) (arcs_mem' s u lo hi arc a.toList ha rfl)
      (CleanRAMAdjacencySource.seq_finRange _) hhi hf hw
  simp only [List.length_finRange] at hk
  exact ⟨t,1+7+k,Runs.seq hu ht,by omega,htr.bestReg,htm,htb⟩

theorem fallback_preserves (r : Reg) (hr : r∈[(16 : Reg),17,18,19,20,21,24,28,29,30,31]) :
    preserves r code := by
  have hp : preserves r CleanRAMFallbackPointers.code := by
    apply CleanRAMFallbackPointers.preserves_setup
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hl : preserves r CleanRAMLexLoop.code := by
    apply CleanRAMLexLoop.code_preserves
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨?_,hp,hl,?_,?_⟩
  · simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [setup,block,preserves,preservesInstr]
  · simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [choose,preserves,preservesInstr]
  · simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [CleanRAMFallbackStep.advance,block,preserves,preservesInstr,CleanRAMNumeric.Arith.instr]

#print axioms fallback_runs
end AssemblyP1.CleanRAMFallback
