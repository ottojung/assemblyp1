import AssemblyP1.CleanRAMLargeChecks
import AssemblyP1.CleanRAMScoreReady
import AssemblyP1.CleanLargeEvaluation

/-! Complete conditional scoring of a materialized large candidate.
Invalid candidates never execute the score program. The shared log
table is read from memory, not supplied as a primitive function. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMLargeEvaluate
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMReachMarks CleanLargeCountVector CleanLargeScore CleanLocalFilter
open CleanObservedGraph CleanSparseCoverageScore CleanCappedScore
open CleanRAMCopy (Outside)
open CleanBalanceScanRAM (FlatEdges recordOf RegionsDisjoint)
open CleanRAMSparseAccum (FlatMem LogMem)
variable {w L K : ℕ}

-- The validity/filter code preserves the score descriptor in 25,29,30,31.
-- On successful filtering register 19 contains the height.
def scoreSetup : List Instr :=
  [.mov 0 25,.mov 1 29,.mov 2 30,.imm 3 0,.imm 4 0,.imm 10 1,.mov 11 31,.mov 12 19]
def scoreCode : Code := .seq (block scoreSetup) CleanRAMScoreReady.code
def code : Code := .seq CleanRAMLargeChecks.checksCode (.branch 22 scoreCode .skip)

theorem setup_runs (s : State w) (hold logs m h : ℕ) (ps : List (ℕ×ℕ))
    (hw : 1<2^w) (h25 : regVal s 25=ps.length) (h29 : regVal s 29=hold)
    (h30 : regVal s 30=logs) (h31 : regVal s 31=m) (h19 : regVal s 19=h) :
    ∃ t,Runs (block scoreSetup) s t 17 ∧ CleanRAMSparseLoop.Ready hold logs 0 0 ps t ∧
      regVal t 11=m ∧ regVal t 12=h ∧ t.mem=s.mem ∧ t.bits=s.bits := by
  let t := execBlock scoreSetup s
  have hrun : Runs (block scoreSetup) s t 17 := block_runs _ _
  refine ⟨t,hrun,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,rfl,rfl⟩ <;>
    simp only [t,scoreSetup,execBlock,List.foldl,Instr.exec,regVal] <;>
    (repeat first | rw [get_put_other _ _ _ _ (by decide)] | rw [get_put_same]) <;>
    first | assumption | exact encode_exact _ _ (by omega)

set_option maxHeartbeats 1600000 in
theorem evaluate_runs {n h cap : ℕ} (s : State (width n L))
    (base ptr rep hold logs : ℕ) (xs : Weighted L K) (flag : Arc L K → Bool)
    (hL : 2≤L) (hh : h≤n) (hn : 1≤n) (hc : cap≤n+L)
    (hb : base+K<2^width n L) (hp : ptr+3*xs.length<2^width n L)
    (hdisj : RegionsDisjoint base K ptr xs.length)
    (hrepfit : rep+2*(repPairs flag xs).length+1<2^width n L)
    (hrepsep : rep+2*(repPairs flag xs).length≤base ∨ base+K≤rep)
    (hholdfit : hold+2*xs.length<2^width n L)
    (hholdsep : hold+2*xs.length≤base ∨ base+K≤hold)
    (hlogfit : ∀ j∈h::2::(holdoutPairs xs).map Prod.snd,logs+j<2^width n L)
    (hlogsep : ∀ j∈h::2::(holdoutPairs xs).map Prod.snd,
      logs+j<base ∨ base+K≤logs+j)
    (hxs : xs.length≤n) (hweight : ∀ p∈xs,p.2≤h)
    (htrain : ∀ p∈repPairs flag xs,p.2≤n/3)
    (hfreq : ∀ p∈holdoutPairs xs,p.1≤n)
    (hr : CleanBalanceScanRAM.Ready s base ptr xs.length)
    (h16 : regVal s 16=K) (h17 : regVal s 17=n) (h18 : regVal s 18=h)
    (h24 : regVal s 24=L) (h25 : regVal s 25=xs.length)
    (h22 : regVal s 22=boolWord (allPositive xs)) (h23 : regVal s 23=total xs)
    (h26 : regVal s 26=rep) (h27 : regVal s 27=(repPairs flag xs).length)
    (h28 : regVal s 28=n/3) (h29 : regVal s 29=hold)
    (h30 : regVal s 30=logs) (h31 : regVal s 31=n-2*(n/3))
    (hflat : FlatEdges s ptr (recordOf xs)) (hrep : FlatMem s rep (repPairs flag xs))
    (hhold : FlatMem s hold (holdoutPairs xs))
    (hlogs : LogMem (n:=n) (L:=L) (cap:=cap) s logs (h::2::(holdoutPairs xs).map Prod.snd)) :
    ∃ t k,Runs code s t k ∧ k≤20*K+126*xs.length+198 ∧
      CleanRAMFinalScore.readOut t=
        (if validate L h K xs && decide (L≤h) && passesPairs (n/3) h (repPairs flag xs)
          then sparseScore (tableLookup n L cap) (n-2*(n/3)) h (holdoutPairs xs) else none) ∧
      (∀ a : Word (width n L),Outside a base K → t.mem a=s.mem a) ∧ t.bits=s.bits := by
  obtain ⟨u,j,hu,hj,hu22,huf,hub,hheight⟩ :=
    CleanRAMLargeChecks.checks_runs s base ptr rep xs flag hL hh hb hp hdisj hrepfit hrepsep hxs hweight
      htrain hr h16 h17 h18 h24 h25 h22 h23 h26 h27 h28 hflat hrep
  let b := validate L h K xs && decide (L≤h) && passesPairs (n/3) h (repPairs flag xs)
  have hreg (r : Reg) (he : r∈[(24 : Reg),25,26,27,28,29,30,31]) :
      regVal u r=regVal s r := congrArg Fin.val (run_frame hu (CleanRAMLargeChecks.checks_preserves r he))
  have hlen : (holdoutPairs xs).length=xs.length := by simp [holdoutPairs]
  cases he : b
  · have hz : (u.get 22).val=0 := by change regVal u 22=0; rw [hu22]; change boolWord b=0; rw [he]; rfl
    refine ⟨u,1+j+2,Runs.seq hu (Runs.no hz (Runs.skip u)),by omega,?_,huf,hub⟩
    change CleanRAMFinalScore.readOut u=(if b then _ else none)
    rw [he]
    simp [CleanRAMFinalScore.readOut,hz]
  · have hok : regVal u 22=1 := by rw [hu22]; change boolWord b=1; rw [he]; rfl
    have hg : (u.get 22).val≠0 := by change regVal u 22≠0; rw [hok]; decide
    have hwide := filter_bound_fit n L hL
    obtain ⟨v,hv,hvr,hv11,hv12,hvm,hvb⟩ := setup_runs u hold logs (n-2*(n/3)) h (holdoutPairs xs)
      (by omega) (by rw [hlen]; exact (hreg 25 (by decide)).trans h25)
      ((hreg 29 (by decide)).trans h29) ((hreg 30 (by decide)).trans h30)
      ((hreg 31 (by decide)).trans h31) (hheight hok)
    have hvhold : FlatMem v hold (holdoutPairs xs) := by
      intro i hi
      have hi' : i<xs.length := by rwa [hlen] at hi
      obtain ⟨h1,h2⟩ := hhold i hi
      refine ⟨?_,?_⟩
      · rw [hvm,huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        exact h1
      · rw [hvm,huf _ (by unfold Outside; rw [encode_exact _ _ (by omega)]; omega)]
        exact h2
    have hvlog : LogMem (n:=n) (L:=L) (cap:=cap) v logs (h::2::(holdoutPairs xs).map Prod.snd) := by
      intro q hq
      rw [hvm,huf _ (by unfold Outside; rw [encode_exact _ _ (hlogfit q hq)]; exact hlogsep q hq)]
      exact hlogs q hq
    have hfit : CleanRAMCallSites.RAMScoreFits n L cap h (holdoutPairs xs) :=
      CleanRAMCallSites.score_widen (CleanActualWordBounds.scoreFits_of_bounds n L cap h _ hn hL hc
        (by omega) (by omega) hfreq)
    obtain ⟨t,k,ht,htout,htm,htb,hk⟩ :=
      CleanRAMScoreReady.score_from_table v hold logs (holdoutPairs xs) hn hL hc (by omega) (by omega)
        hvr hvhold hvlog (by rwa [hlen]) hlogfit hfit hv11 hv12
    refine ⟨t,1+j+(1+(1+17+k)),Runs.seq hu (Runs.yes hg (Runs.seq hv ht)),by omega,?_,?_,
      htb.trans (hvb.trans hub)⟩
    · change CleanRAMFinalScore.readOut t=(if b then _ else none)
      rw [he]
      exact htout
    · intro a ha
      rw [htm,hvm,huf a ha]

theorem result_descriptor (n h cap : ℕ) (es : List (Arc L K))
    (observed : Arc L K → ℕ) (flag : Arc L K → Bool) :
    let xs := vector (n/3) h es observed
    (if validate L h K xs && decide (L≤h) && passesPairs (n/3) h (repPairs flag xs)
      then sparseScore (tableLookup n L cap) (n-2*(n/3)) h (holdoutPairs xs) else none).map
      (fun score => (xs,score)) =
    CleanLargeEvaluation.evaluateLength L K n h es observed flag (tableLookup n L cap) := by
  dsimp only
  unfold CleanLargeEvaluation.evaluateLength
  dsimp only
  split <;> simp_all

#print axioms evaluate_runs
#print axioms result_descriptor
end AssemblyP1.CleanRAMLargeEvaluate
