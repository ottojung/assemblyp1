import AssemblyP1.CleanRAMLargeBest
import AssemblyP1.CleanRAMLargeCap

/-! Skip a rejected large branch without scanning even height zero. The caller
has placed the guard's option flag in register five; accepted calls carry
the actual cap in register four and the prepared shared table. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeGuardedBest
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMLargePersistent CleanRAMSelection CleanRAMLargeControl
open CleanRAMArcLoop CleanRAMDenseLookup CleanGraphPayload CleanObservedGraph
open CleanCappedScore CleanSharedLogScan CleanGuardSuccess
open CleanRAMCopy (Outside)
variable {n L K : ℕ}

def code : Code := .branch 5 CleanRAMLargeBest.code (.prim (.imm 26 0))

set_option maxHeartbeats 1600000 in
theorem guarded_runs (s : State (width n L)) (confidence cap lo hi d arc p : ℕ)
    (a : Array (Arc L K)) (obs : Arc L K → ℕ) (flag : Arc L K → Bool) (accepted : Bool)
    (hL : 2≤L) (hn : L≤n) (hm : 0<n/3) (hc : cap≤n+L)
    (hl : Layout n L K cap lo hi d arc p (capacity a) a.size)
    (hb : GraphBounds n a obs) (hK : K≤2*a.size)
    (h31 : regVal s 31=d)
    (hop : (if regVal s 5=0 then none else some (regVal s 4))=
      capForLarge n confidence a.toList flag accepted)
    (hshared : cap=sharedCap L n confidence (capForLarge n confidence a.toList flag accepted))
    (hi' : ∀ h,capForLarge n confidence a.toList flag accepted=some h →
      CleanRAMLargeScanInit.Inputs s d n L K arc p (capacity a) a.size h)
    (ha : ArcListAt s lo hi arc a.toList) (hdense : DenseAt s p a obs flag)
    (hlogs : ∀ j ≤ max 2 cap,s.mem (encode _ (d+16+j))=encode _ (tableLookup n L cap j)) :
    ∃ t k,Runs code s t k ∧ k≤(543*(workK+2)+180)*n*L ∧
      incumbent t=runPrepared L K n a.toList obs flag
        (capForLarge n confidence a.toList flag accepted) (tableLookup n L cap) ∧
      regVal t 31=d ∧
      (∀ x : Word (width n L),Outside x d 15 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hpos : 1≤n*L := by nlinarith
  by_cases hz : regVal s 5=0
  · have he : capForLarge n confidence a.toList flag accepted=none := by simpa [hz] using hop.symm
    let u := (Instr.imm 26 0).exec s
    refine ⟨u,2,Runs.no hz (Runs.prim _ _),?_,?_,?_,fun _ _ _=>rfl,rfl⟩
    · have := Nat.mul_le_mul_right (n*L) (show 2≤543*(workK+2)+180 by omega)
      calc
        2 ≤ 2*(n*L) := by omega
        _ ≤ (543*(workK+2)+180)*(n*L) := this
        _ = _ := by ring
    · rw [he]
      have hu : regVal u 26=0 := imm_value s 26 0 (by positivity)
      simp [incumbent,candidateAt,hu,runPrepared]
    · simpa [u,Instr.exec,at_put_other] using h31
  · have he : capForLarge n confidence a.toList flag accepted=some (regVal s 4) := by
      simpa [hz] using hop.symm
    have hh := (CleanActualScanBounds.cap_some n confidence a.toList flag accepted _ he).1
    have hhc : regVal s 4≤cap := by
      rw [hshared,he,sharedCap]
      exact le_max_right _ _
    obtain ⟨u,j,hu,hj,hval,_,hu31,huf,hub⟩ := CleanRAMLargeBest.best_runs
      s cap lo hi d arc p (regVal s 4) a obs flag hL hm hc hh hhc hl hb (hi' _ he) ha hdense hlogs
    have hcost := CleanRAMLargeBest.guarded_cost n confidence _ a flag accepted hL hn hb.size hK he
    refine ⟨u,1+j,Runs.yes hz hu,?_,?_,hu31,huf,hub⟩
    · calc
        1+j ≤ (543*(workK+2)+179)*n*L+n*L := by omega
        _ = _ := by ring
    · simpa [he,runPrepared] using hval

#print axioms guarded_runs
end AssemblyP1.CleanRAMLargeGuardedBest
