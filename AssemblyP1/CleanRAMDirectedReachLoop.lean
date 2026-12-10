import AssemblyP1.CleanRAMDirectedReachBody

/-! The fixed reachability loop is guarded by the real stack count.
The source budget is only a proof bound, never an instruction operand. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMDirectedReachLoop
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMReachLayout CleanRAMDirectedReachBody CleanRAMDirectedReachExpand
open CleanDenseConnectivity
open CleanDenseReachability (budget run step)
open CleanRAMCopy (Outside)
variable {w K E : ℕ}

def code (incoming : Bool) : Code := .loop 19 (CleanRAMDirectedReachBody.body incoming)

set_option maxHeartbeats 1000000 in
theorem loop_runs (incoming : Bool) (s : State w) (l : Layout K E) (tail head : Fin E → Fin K)
    (st : CleanDenseReachability.State K) (cap fuel : ℕ)
    (hr : Ready s l st) (hg : FixedAt s l tail head) (hd : DegreeBound tail head)
    (hb : budget 4 st≤ cap) (hf : budget 4 st≤ fuel) (hfit : l.stack+cap+1<2^w) :
    let st' := run (ns incoming tail head) fuel st
    ∃ t k,Runs (code incoming) s t k ∧ k≤196*budget 4 st+1 ∧ Ready t l st' ∧
      st'.todo=[] ∧
      (∀ p,Outside p l.marks (K+cap) → t.mem p=s.mem p) ∧ t.bits=s.bits := by
  dsimp only
  have hstack := l.stackEq
  induction fuel generalizing s st with
  | zero =>
    have he : st.todo=[] := by
      unfold budget at hf
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨s,1,Runs.done (by change regVal s 19=0; rw [hr.count,he]; rfl),by omega,hr,he,fun _ _=>rfl,rfl⟩
  | succ fuel ih =>
    by_cases he : st.todo=[]
    · have hrun : run (ns incoming tail head) (fuel+1) st=st := by simp [run,he]
      rw [hrun]
      exact ⟨s,1,Runs.done (by change regVal s 19=0; rw [hr.count,he]; rfl),by omega,hr,he,fun _ _=>rfl,rfl⟩
    · obtain ⟨u,j,hu,hj,hur,hdec,huf,hub⟩ :=
        body_runs incoming s l tail head st cap hr hg hd he hb hfit
      have hug := fixed_frame s u l tail head hg hd (by omega) (fun p hp=>huf p (Or.inl hp))
      obtain ⟨t,k,ht,hk,htr,hte,htf,htb⟩ :=
        ih u (step (ns incoming tail head) st) hur hug (by omega) (by omega)
      have hrun : run (ns incoming tail head) (fuel+1) st=run (ns incoming tail head) fuel (step (ns incoming tail head) st) := by
        simp [run,he]
      rw [hrun]
      have hgo : (s.get 19).val≠0 := by
        change regVal s 19≠0
        rw [hr.count]
        exact fun h=>he (List.length_eq_zero_iff.mp h)
      exact ⟨t,1+j+k,Runs.more hgo hu ht,by omega,htr,hte,fun p hp=>(htf p hp).trans (huf p hp),
        htb.trans hub⟩

#print axioms loop_runs
end AssemblyP1.CleanRAMDirectedReachLoop
