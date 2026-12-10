import AssemblyP1.CleanSuffixRAMIndexTail

/-! Raw text to the actual two per-position substring-ID arrays.
All allocation, bucket construction and label lookups are executed by
fixed code. The remaining near-index work is representative selection. -/
set_option autoImplicit false
namespace AssemblyP1.CleanSuffixRAMIndex
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMNumeric
open CleanRAMRegisterFrame
open CleanSuffixArrayBuild CleanSuffixLiveIndex CleanSuffixRAMIndexSetup
open CleanSuffixRAMBuildLoop (WordsAt)
open CleanRAMRepresentativePairs (IDsAt)
open CleanRAMCopy (Outside)
variable {w : ℕ}

def code : Code := .seq CleanSuffixRAMBuild.code CleanSuffixRAMIndexTail.code

theorem init_preserves (r : Reg) (hr : r=28 ∨ r=29 ∨ r=31) :
    preserves r CleanSuffixRAMInit.code := by
  rcases hr with h|h|h <;> subst r <;>
    simp [CleanSuffixRAMInit.code,CleanSuffixRAMInit.zeroSetup,
      CleanSuffixRAMInit.markSetup,CleanSuffixRAMInit.readySetup,CleanSuffixRAMInit.advanceOut,
      CleanRAMOutput.fillCode,CleanRAMOutput.fillInit,CleanRAMOutput.fillLoop,
      CleanRAMOutput.fillBody,CleanRAMOutput.fillInstrs,
      CleanSuffixRAMInitMarks.code,CleanSuffixRAMInitMarks.body,CleanSuffixRAMInitMarks.advance,
      block,preserves,preservesInstr,Arith.instr]

theorem loop_preserves (r : Reg) (hr : r=28 ∨ r=29 ∨ r=31) :
    preserves r CleanSuffixRAMBuildLoop.code := by
  have hp : preserves r CleanSuffixRAMAppend.code :=
    CleanSuffixRAMBuildStep.append_preserves r (Or.inr (Or.inr (by rcases hr with rfl|rfl|rfl <;> decide)))
  change preserves r CleanSuffixRAMBuildStep.body
  refine ⟨?_,hp,?_,?_⟩
  · rcases hr with rfl|rfl|rfl <;> simp [preserves,preservesInstr]
  · trivial
  · rcases hr with h|h|h <;> subst r <;>
      simp [CleanSuffixRAMBuildStep.advance,block,preserves,preservesInstr,Arith.instr]

theorem build_preserves (r : Reg) (hr : r=28 ∨ r=29 ∨ r=31) :
    preserves r CleanSuffixRAMBuild.code :=
  ⟨init_preserves r hr,loop_preserves r hr⟩

set_option maxHeartbeats 1500000 in
theorem index_runs (s : State w) (base inp pref L G : ℕ) (xs : List (Fin 4))
    [NeZero (2*xs.length+1)]
    (hr : CleanSuffixRAMInit.Input s base inp pref xs.length)
    (h28 : regVal s 28=L) (h29 : regVal s 29=G)
    (hc : G+L≤xs.length+1)
    (hise : inp+xs.length≤ base) (hpre : base+8*(2*xs.length+1)≤ pref)
    (hf : endAddr pref xs.length (2*xs.length+1) G<2^w)
    (hin : WordsAt Fin.val s inp xs) :
    let b := build xs
    let hb := (build_valid xs).1
    ∃ t k,Runs code s t k ∧ k≤795*xs.length+156*b.live+40*G+301 ∧
      regVal t 15=b.live ∧ regVal t 20=G ∧ regVal t 23=L ∧
      regVal t 25=endAddr pref xs.length b.live G ∧ regVal t 31=regVal s 31 ∧
      IDsAt t (nodeOut pref xs.length b.live) (List.ofFn (fun r : Fin G=>(positions b hb (L-1) G r).val)) ∧
      IDsAt t (edgeOut pref xs.length b.live G) (List.ofFn (fun r : Fin G=>(positions b hb L G r).val)) ∧
      (∀ x,¬ CleanSuffixRAMRedirect.Region (2*xs.length+1) base x →
        Outside x pref (endAddr pref xs.length b.live G-pref) → t.mem x=s.mem x) ∧ t.bits=s.bits := by
  dsimp only
  let b := build xs
  let hb := (build_valid xs).1
  have hlen : b.len=xs.length := (build_valid xs).2
  have hK : b.live≤2*xs.length+1 := hb.1.n_le
  have haddr : pref+2*(xs.length+1)+3*(2*xs.length+1)+2*G<2^w := by
    simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hf
    omega
  obtain ⟨u,j,hu,hj,hur,hum,hup,huf,hub⟩ :=
    CleanSuffixRAMBuild.build_runs s base inp pref xs hr (by omega) (by omega) (by omega)
      (Or.inl hise) (Or.inr hpre) (Or.inl (by omega)) hin
  have hu28 : regVal u 28=L :=
    (congrArg Fin.val (run_frame hu (build_preserves 28 (by simp)))).trans h28
  have hu29 : regVal u 29=G :=
    (congrArg Fin.val (run_frame hu (build_preserves 29 (by simp)))).trans h29
  have hur' : CleanSuffixRAMBuildStep.Ready u base (inp+xs.length) (pref+b.len+1) 0 b := by
    rw [hlen]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hur
  have hf' : endAddr pref b.len b.live G<2^w := by
    rw [hlen]
    simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads]
    omega
  obtain ⟨t,k,ht,hk,ht15,ht20,ht23,ht25,ht31,htn,hte,htf,htb⟩ :=
    CleanSuffixRAMIndexTail.tail_runs u base (inp+xs.length) pref L G b hb hur' hu28 hu29
      (by rw [hlen]; exact hc) hpre hf' hum hup
  refine ⟨t,1+j+k,Runs.seq hu ht,?_,ht15,ht20,ht23,?_,?_,?_,?_,?_,htb.trans hub⟩
  · change k≤156*b.live+40*b.len+40*G+143 at hk
    change 1+j+k≤795*xs.length+156*b.live+40*G+301
    omega
  · rw [hlen] at ht25; exact ht25
  · exact ht31.trans (congrArg Fin.val (run_frame hu (build_preserves 31 (by simp))))
  · rw [hlen] at htn
    exact htn
  · rw [hlen] at hte
    exact hte
  · intro x hx hxo
    change Outside x pref (endAddr pref xs.length b.live G-pref) at hxo
    have hxo' : x.val<pref ∨ endAddr pref xs.length b.live G≤x.val := by
      unfold Outside at hxo
      simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hxo ⊢
      omega
    rw [htf _ (by rw [hlen]; unfold Outside; simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hxo' ⊢; omega),
      huf _ hx (by simp only [endAddr,edgeOut,nodeOut,edges,nodes,next,heads] at hxo'; omega)]

#print axioms index_runs
end AssemblyP1.CleanSuffixRAMIndex
