import AssemblyP1.CleanRAMLargeBestVector

/-! The guarded selector also returns the validated winning vector, and
does not materialize any vector when no winner exists. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMGuardedBestVector
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMLargePersistent CleanRAMSelection CleanRAMLargeVectorInit
open CleanRAMArcLoop CleanRAMDenseLookup CleanGraphPayload CleanObservedGraph
open CleanCappedScore CleanSharedLogScan CleanGuardSuccess
open CleanLargeCountVector CleanBalanceScanRAM
open CleanRAMCopy (Outside)
variable {n L K : ℕ}

def code : Code := .branch 5 CleanRAMLargeBestVector.code (.prim (.imm 26 0))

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
    ∃ t k,Runs code s t k ∧ k≤(543*(workK+2)+526)*n*L ∧
      incumbent t=runPrepared L K n a.toList obs flag
        (capForLarge n confidence a.toList flag accepted) (tableLookup n L cap) ∧
      (∀ h z,incumbent t=some (h,z) →
        L≤h ∧ h≤n ∧ validate L h K (vector (n/3) h a.toList obs)=true ∧
        FlatEdges t (edgeBase p (capacity a)) (recordOf (vector (n/3) h a.toList obs)) ∧
        Persistent t cap lo hi d arc p a obs flag) ∧
      regVal t 31=d ∧
      (∀ x : Word (width n L),Outside x d 15 → Scratch x p (capacity a) a.size K →
        t.mem x=s.mem x) ∧ t.bits=s.bits := by
  have hpos : 1≤n*L := by nlinarith
  have hnL : n≤n*L := by nlinarith
  by_cases hz : regVal s 5=0
  · have he : capForLarge n confidence a.toList flag accepted=none := by simpa [hz] using hop.symm
    let u := (Instr.imm 26 0).exec s
    have hu : regVal u 26=0 := imm_value s 26 0 (by positivity)
    have hnone : incumbent u=none := by simp [incumbent,candidateAt,hu]
    refine ⟨u,2,Runs.no hz (Runs.prim _ _),?_,?_,?_,?_,fun _ _ _=>rfl,rfl⟩
    · have := Nat.mul_le_mul_right (n*L) (show 2≤543*(workK+2)+526 by omega)
      calc
        2 ≤ 2*(n*L) := by omega
        _ ≤ (543*(workK+2)+526)*(n*L) := this
        _ = _ := by ring
    · rw [hnone,he]; rfl
    · intro h z hbad; rw [hnone] at hbad; contradiction
    · simpa [u,Instr.exec,at_put_other] using h31
  · have he : capForLarge n confidence a.toList flag accepted=some (regVal s 4) := by
      simpa [hz] using hop.symm
    have hh := (CleanActualScanBounds.cap_some n confidence a.toList flag accepted _ he).1
    have hhc : regVal s 4≤cap := by
      rw [hshared,he,sharedCap]; exact le_max_right _ _
    obtain ⟨u,j,hu,hj,hval,hvec,hup,hu31,huf,hub⟩ := CleanRAMLargeBestVector.best_vector_runs
      s cap lo hi d arc p (regVal s 4) a obs flag hL hm hc hh hhc hl hb (hi' _ he) ha hdense hlogs
    have hcost := CleanRAMLargeBest.guarded_cost n confidence _ a flag accepted hL hn hb.size hK he
    have hsz := hb.size
    refine ⟨u,1+j,Runs.yes hz hu,?_,?_,?_,hu31,huf,hub⟩
    · calc
        1+j ≤ (543*(workK+2)+179)*n*L+189*(n*L)+158*(n*L) := by omega
        _ = _ := by ring
    · simpa [he,runPrepared] using hval
    · intro h z hw
      obtain ⟨hLg,hvalid,hflat⟩ := hvec h z hw
      have hv := CleanRAMLargeBestVector.selected_valid cap (regVal s 4) h z a obs flag (hval.symm.trans hw)
      exact ⟨hLg,hv.1.trans hh,hvalid,hflat,hup⟩

#print axioms guarded_runs
end AssemblyP1.CleanRAMGuardedBestVector
