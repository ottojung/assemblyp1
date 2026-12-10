import AssemblyP1.CleanRAMLargeReturn
import AssemblyP1.CleanRAMFinalHeader
import AssemblyP1.CleanRAMMainSource

/-! Execute the actual strict score comparison and return exactly the
winning source genome (or the fallback when both scans are empty). -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMFinalDriver
open ResearchQuestions CleanExplicitOutput CleanRAMMachine CleanRAMArithmetic CleanRAMDecode
open CleanRAMMainPrepared CleanRAMMainNear CleanRAMMainSource CleanRAMOuterHeader
open CleanRAMOuterLayout CleanRAMNearCandidateInit CleanRAMNearRegion CleanRAMNearFramed
open CleanRAMNearWinner CleanRAMLargeControl CleanRAMLargeControlMem CleanRAMSelection
open CleanRAMReturn CleanRAMFinalChoice CleanRAMFinalHeader
variable {n L : ℕ}

def dispatch : Code := .branch 29 CleanRAMLargeReturn.code (.branch 26 nearReturn fallbackReturn)
def code : Code := .seq restore (.seq CleanRAMFinalChoice.code dispatch)

set_option maxHeartbeats 1500000 in
theorem final_runs (s t : State (width n L)) (r : Input n L)
    (confidence alloc out : ℕ) (S : Finset ℕ) (old : Inc)
    (hp : Prepared s r confidence alloc out S old) (hf : Frozen s t (nearBase n L))
    (hL : 2≤L) (hn : 64*L≤n)
    (near : Option (DNAGenome×ℤ)) (hw : WinnerAt t (winnerBase (nearBase n L) L) near)
    (hlen : ∀ D z,near=some (D,z) → D.len≤2*L) :
    ∃ u k,Runs code t u k ∧ k≤446*n+500 ∧
      Returned u (CleanDeferredWinner.choose (CleanStatisticalTheorem.fallback L) (spellAt r) near old.value) ∧
      u.bits=t.bits := by
  have hfit := limit_fit n L hL hn
  have hhead : header (nearBase n L)<2^width n L := by unfold limit at hfit; unfold header; omega
  have hdesc : descriptor n L+16≤header (nearBase n L) := by unfold descriptor header nearBase; omega
  have hbits : 1<2^width n L := by unfold limit nearBase at hfit; omega
  have hh := header_frozen s t confidence hp.header hf hL hn
  obtain ⟨a,ha,ha31,haw,ham,hab⟩ := restore_runs t confidence hh hL hn near hw
  have hfa : Frozen s a (nearBase n L) :=
    ⟨fun x hx=>(congrFun ham x).trans (hf.1 x hx),hab.trans hf.2⟩
  have hsaved : ValuesAt a (descriptor n L) 11 old.words := by
    apply values_before s a (descriptor n L) 11 (header (nearBase n L)) old.words hp.oldSaved
    · cases old; simp [Inc.words]; omega
    · exact hhead
    · exact hfa.1
  obtain ⟨b,j,hb,hj,hflag,hbw,hinc,hb31,hbm,hbb⟩ :=
    choice_runs a (descriptor n L) (winnerBase (nearBase n L) L) near old haw ha31
      (by omega) hsaved hp.oldFits hbits
  have hfb : Frozen s b (nearBase n L) :=
    ⟨fun x hx=>(congrFun hbm x).trans (hfa.1 x hx),hbb.trans hfa.2⟩
  have hbh := header_frozen s b confidence hp.header hfb hL hn
  rw [choice_spec]
  by_cases hlarge : useLarge near old.value
  · have hg : (b.get 29).val≠0 := by change regVal b 29≠0; simp [hflag,hlarge]
    cases hold : old.value with
    | none => simp [hold,useLarge] at hlarge
    | some p =>
      obtain ⟨h,z⟩ := p
      have hb28 := len_of_incoming b h z (hinc.trans hold)
      obtain ⟨u,k,hu,hk,hret,hub⟩ := CleanRAMLargeReturn.large_return_runs
        s b r confidence alloc out h z S old hp hfb hL hn hold hb31 hb28
      refine ⟨u,1+13+(1+j+(1+k)),Runs.seq ha (Runs.seq hb (Runs.yes hg hu)),by omega,?_,hub.trans (hbb.trans hab)⟩
      have hl : useLarge near (some (h,z)) := hold ▸ hlarge
      simpa [hold,hl,spellAt,CleanRAMLargeReturn.realizeAt,CleanRAMLargeReturn.selectedVector] using hret
  · have hg : (b.get 29).val=0 := by change regVal b 29=0; simp [hflag,hlarge]
    cases hnear : near with
    | none =>
      have hn26 : (b.get 26).val=0 := by
        change regVal b 26=0
        have he := hbw.1
        rw [hnear] at he
        by_contra h
        simp [incumbent,candidateAt,h,summary] at he
      obtain ⟨u,k,hu,hk,hret,hub⟩ := fallback_return_runs b confidence hbh hL hn
      refine ⟨u,1+13+(1+j+(1+(1+k))),Runs.seq ha (Runs.seq hb (Runs.no hg (Runs.no hn26 hu))),by omega,?_,hub.trans (hbb.trans hab)⟩
      simpa [hnear,show ¬useLarge none old.value from hnear ▸ hlarge] using hret
    | some p =>
      obtain ⟨D,z⟩ := p
      have hn26 : (b.get 26).val≠0 := by
        change regVal b 26≠0
        intro h
        have he := hbw.1
        simp [incumbent,candidateAt,h,hnear,summary] at he
      obtain ⟨u,k,hu,hk,hret,hub⟩ := near_return_runs b confidence hbh hL hn D z
        (hnear ▸ hbw) (hlen D z hnear)
      refine ⟨u,1+13+(1+j+(1+(1+k))),Runs.seq ha (Runs.seq hb (Runs.no hg (Runs.yes hn26 hu))),by omega,?_,hub.trans (hbb.trans hab)⟩
      simpa [hnear,show ¬useLarge (some (D,z)) old.value from hnear ▸ hlarge] using hret

#print axioms final_runs
end AssemblyP1.CleanRAMFinalDriver
