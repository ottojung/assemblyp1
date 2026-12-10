import AssemblyP1.CleanRAMGraphJunctionLoop
import AssemblyP1.CleanGraphAssignment

/-! Materialize the exact shared junction array from the actual
adjacency degrees, reusing the connectivity mark region. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGraphJunction
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric CleanRAMRegisterFrame
open CleanRAMGraphJunctionStep CleanRAMGraphJunctionLoop
open CleanRAMAdjacencyDegree CleanRAMAdjacencyRows CleanDenseAdjacency
open CleanObservedGraph CleanArrayPropagation CleanGraphAssignment
open CleanRAMReachMarks (boolWord)
open CleanRAMCopy (Outside)
variable {w L K : ℕ}

def JunctionAt (s : State w) (base : ℕ) (a : Array (Arc L K)) : Prop :=
  ∀ v : Fin K,s.mem (encode w (base+v.val))=
    encode w (boolWord ((sharedJunction a).getD v.val false))

def setup : List Arith :=
  [.imm 0 1,.bin .add 17 21 0,.imm 0 5,.bin .mul 17 17 0,.bin .add 17 20 17,
   .imm 0 0,.bin .add 19 17 0,.bin .add 25 24 0,.bin .add 26 20 0,.bin .add 27 21 0]
def code : Code := .seq (block (setup.map Arith.instr)) CleanRAMGraphJunctionLoop.code

theorem setup_runs (s : State w) (out inc K : ℕ)
    (h24 : regVal s 24=out) (h20 : regVal s 20=inc) (h21 : regVal s 21=K)
    (hsep : out+5*(K+1)≤ inc) (hf : inc+5*(K+1)+K< 2^w) :
    ∃ t,Runs (block (setup.map Arith.instr)) s t 21 ∧
      CleanRAMGraphJunctionStep.Ready t out inc (inc+5*(K+1)) K ∧
      regVal t 17=inc+5*(K+1) ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  have hs : Safe w setup (regVal s) := by
    simp [setup,Safe,Arith.result,Arith.update,Arith.dst,natEval,h24,h20,h21,
      show 1<2^w by omega,show 5<2^w by omega,show 0<2^w by omega,
      show K+1<2^w by omega,show (K+1)*5<2^w by omega,
      show inc+(K+1)*5<2^w by omega,show out<2^w by omega,show inc<2^w by omega,
      show K< 2^w by omega]
  obtain ⟨t,ht,hreg,hm,hb⟩ := block_refines setup s hs
  refine ⟨t,ht,⟨?_,?_,?_,?_⟩,?_,hm,hb⟩ <;> rw [hreg] <;>
    simp [setup,calculate,Arith.result,Arith.update,Arith.dst,natEval,h24,h20,h21,Nat.mul_comm]

theorem shared_at (a : Array (Arc L K)) (v : Fin K) :
    (sharedJunction a).getD v.val false=
      junction ((outDegArr a).getD v.val 0,(inDegArr a).getD v.val 0) := by
  rw [sharedJunction_eq]
  rw [getD_eq_getElem]
  rw [getElem?_pos _ _ (by rw [isJuncArr_size]; exact v.isLt)]
  exact isJuncArr_spec a v

theorem degree_le (a : Array (Arc L K)) (v : Fin K)
    (ho : (row (rows (tailAt a)) v).length ≤ 4)
    (hi : (row (rows (headAt a)) v).length ≤ 4) :
    (outDegArr a).getD v.val 0≤4 ∧ (inDegArr a).getD v.val 0≤4 := by
  have he := congrArg List.length (reverse_row (tailAt a) v)
  have hf := congrArg List.length (reverse_row (headAt a) v)
  rw [List.length_reverse] at he hf
  rw [outDegArr_exact,inDegArr_exact,←he,←hf]
  exact ⟨ho,hi⟩

theorem junction_runs (s : State w) (out inc : ℕ) (a : Array (Arc L K))
    (h24 : regVal s 24=out) (h20 : regVal s 20=inc) (h21 : regVal s 21=K)
    (ho : RowsAt s out (rows (tailAt a))) (hi : RowsAt s inc (rows (headAt a)))
    (hod : ∀ v : Fin K,(row (rows (tailAt a)) v).length ≤ 4)
    (hid : ∀ v : Fin K,(row (rows (headAt a)) v).length ≤ 4)
    (hsep : out+5*(K+1)≤ inc) (hf : inc+5*(K+1)+K< 2^w) :
    let base := inc+5*(K+1)
    ∃ t k,Runs code s t k ∧ k≤34*K+23 ∧ JunctionAt t base a ∧
      regVal t 17=base ∧ regVal t 19=base+K ∧
      (∀ p,Outside p base K → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  let base := inc+5*(K+1)
  let f := fun v : Fin K=>((outDegArr a).getD v.val 0,(inDegArr a).getD v.val 0)
  let ps := (List.finRange K).map f
  obtain ⟨u,hu,hur,hu17,hum,hub⟩ := setup_runs s out inc K h24 h20 h21 hsep hf
  have hp : CountsAt u out inc ps := by
    apply counts_of_get
    intro j hj
    have hj' : j< K := by simpa [ps] using hj
    change u.mem (encode w (out+5*j))=encode w (ps[j]).1 ∧
      u.mem (encode w (inc+5*j))=encode w (ps[j]).2
    rw [hum]
    simp only [ps,List.getElem_map,List.getElem_finRange,f]
    exact ⟨degree_out s out a ⟨j,hj'⟩ ho,degree_in s inc a ⟨j,hj'⟩ hi⟩
  have hval : ∀ p∈ps,p.1<2^w ∧ p.2<2^w := by
    intro p hp'
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp'
    have h := degree_le a v (hod v) (hid v)
    dsimp [f] at *
    omega
  obtain ⟨t,k,ht,hk,htr,htflags,htf,htb⟩ :=
    CleanRAMGraphJunctionLoop.loop_runs u out inc base ps (by simpa [ps] using hur)
      hp hval (by simp [ps,base]; omega) (by simp [ps,base]) (by simpa [ps,base] using hf)
  have h17 : regVal t 17=base := by
    have hpres : preserves 17 CleanRAMGraphJunctionLoop.code := by
      simp [CleanRAMGraphJunctionLoop.code,CleanRAMGraphJunctionStep.body,reads,compareDegrees,
        CleanRAMGraphJunctionStep.advance,block,preserves,preservesInstr,Arith.instr]
    exact (congrArg Fin.val (run_frame ht hpres)).trans hu17
  refine ⟨t,1+21+k,Runs.seq hu ht,?_,?_,h17,?_,?_,htb.trans hub⟩
  · simp [ps] at hk
    omega
  · intro v
    have hh := flags_get t base (ps.map junction) htflags v.val (by simp [ps])
    simp only [ps,List.getElem_map,List.getElem_finRange,f] at hh
    rw [shared_at]
    exact hh
  · simpa [ps] using htr.destReg
  · intro p hp'
    rw [htf _ (by simpa [ps] using hp'),hum]

#print axioms junction_runs
end AssemblyP1.CleanRAMGraphJunction
