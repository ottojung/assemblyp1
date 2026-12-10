import AssemblyP1.CleanRAMPassesPairs
import AssemblyP1.CleanRAMNearScoreSetup
import AssemblyP1.CleanNearEvaluation

/-! Prepared-candidate evaluator. This verifies the actual branch decisions,
filter, score setup, score accumulation, and winner update. Constructing the
anchor flag, descriptor cells and local pair arrays is a separate obligation. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMPreparedEval
open CleanRAMMachine CleanRAMArithmetic CleanRAMDecode CleanRAMRegisterFrame
open CleanRAMSelection CleanRAMNearWinner CleanRAMNearScoreSetup
open CleanRAMSparseAccum (FlatMem LogMem)
open CleanRAMCallSites CleanRAMPlacement CleanRAMCopy
open CleanLocalFilter CleanSparseCoverageScore CleanCappedScore ResearchQuestions

def code : Code :=
  .branch 23 (.seq CleanRAMPassesPairs.code
    (.branch 22 (.seq CleanRAMNearScoreSetup.code CleanRAMScoreCopy.code) .skip)) .skip

def preparedScore (anchor : Bool) (n h m : ℕ) (logs : ℕ → ℕ)
    (ps xs : List (ℕ×ℕ)) : Option ℤ :=
  if anchor && passesPairs (n/3) h ps then sparseScore logs m h xs else none

theorem filter_preserves (r : Reg) (hr : 23≤r.val) :
    preserves r CleanRAMPassesPairs.code := by
  have hne (j : Reg) (hj : j.val≤22) : r≠j := by
    intro e
    have := congrArg Fin.val e
    omega
  simp [CleanRAMPassesPairs.code,CleanRAMPassesPairs.minSetup,
    CleanRAMPassesPairs.lenSetup,CleanRAMMinimum.code,CleanRAMMinimum.init,
    CleanRAMMinimum.body,CleanRAMMinimum.compareCount,CleanRAMMinimum.advancePair,
    CleanRAMFilter.lengthCode,CleanRAMFilter.lengthGuard,
    CleanRAMWithinScan.code,CleanRAMWithinScan.body,CleanRAMWithinScan.loadPair,
    CleanRAMWithinScan.advancePair,CleanRAMWithinScan.normalize,
    CleanRAMFilter.withinCode,CleanRAMFilter.tolerance,CleanRAMNearGrid.acode,
    CleanRAMNumeric.Arith.instr,block,preserves,preservesInstr]
  repeat' apply And.intro
  all_goals first | exact hne _ (by decide)

theorem prepared_runs {n L cap m : ℕ} (s : State (width n L))
    (ptr cur logBase src dst spill C : ℕ)
    (D : DNAGenome) (a : Option (DNAGenome × ℤ)) (anchor : Bool)
    (ps xs : List (ℕ×ℕ)) (hn : 1≤n) (hL : 2≤L) (hc : cap≤n+L)
    (hm : m≤n) (hh : D.len≤n+L) (hDC : D.len≤C)
    (haC : ∀ E z,a=some (E,z) → E.len≤C)
    (hD : ReadAt s src D.sym) (ha : WinnerAt s dst a)
    (hp : ∀ p∈ps,p.1≤D.len ∧ p.2≤n/3)
    (hi : CleanRAMPassesPairs.Inputs s ptr ps.length (n/3) D.len)
    (hptr : ptr+2*ps.length+1<2^width n L)
    (hps : FlatMem s ptr ps) (hf : FlatMem s cur xs)
    (hl : LogMem (n:=n) (L:=L) (cap:=cap) s logBase (D.len::2::xs.map Prod.snd))
    (hcur : cur+2*xs.length<2^width n L)
    (haddr : ∀ j∈D.len::2::xs.map Prod.snd,logBase+j<2^width n L)
    (hfit : RAMScoreFits n L cap D.len xs)
    (h23 : regVal s 23=(if anchor then 1 else 0))
    (h28 : regVal s 28=D.len) (h31 : regVal s 31=spill)
    (hspill : spill+9<2^width n L)
    (hcfg : ConfigMem s spill xs.length cur logBase m D.len src dst)
    (hcfgFit : ∀ i : Fin 7,(values xs.length cur logBase m D.len src dst)[i.val]!<2^width n L)
    (hsrc : src+D.len<2^width n L) (hdst : dst+C<2^width n L)
    (hsep : src+D.len ≤ dst ∨ dst+C ≤ src)
    (hflat : cur+2*xs.length ≤ spill ∨ spill+2 ≤ cur)
    (hlog : ∀ j∈D.len::2::xs.map Prod.snd,logBase+j<spill ∨ spill+2≤logBase+j)
    (hspSrc : src+D.len ≤ spill ∨ spill+2 ≤ src)
    (hspDst : dst+C ≤ spill ∨ spill+2 ≤ dst) :
    ∃ t k,Runs code s t k ∧
      WinnerAt t dst (select a D (preparedScore anchor n D.len m (tableLookup n L cap) ps xs)) ∧
      (∀ b : Word (width n L),Outside b spill 2 → Outside b dst C → t.mem b=s.mem b) ∧
      t.bits=s.bits ∧ k≤68*ps.length+24*xs.length+12*D.len+240 := by
  cases anchor with
  | false =>
    have hz : regVal s 23=0 := h23
    exact ⟨s,2,Runs.no hz (Runs.skip s),by simpa [preparedScore,select] using ha,
      fun _ _ _=>rfl,rfl,by omega⟩
  | true =>
    have ho : regVal s 23≠0 := by rw [h23]; decide
    obtain ⟨u,j,hu,hum,hub,hu22,hj⟩ :=
      CleanRAMPassesPairs.passes_runs s ptr ps hL hh hp hi hptr hps
    have hreg (r : Reg) (hr : 23≤r.val) : regVal u r=regVal s r :=
      congrArg Fin.val (run_frame hu (filter_preserves r hr))
    have hui : incumbent u=incumbent s :=
      candidate_frame s u 26 25 24 27 (hreg 26 (by decide)) (hreg 25 (by decide))
        (hreg 24 (by decide)) (hreg 27 (by decide))
    have hau : WinnerAt u dst a := ⟨hui.trans ha.1,fun E z he i=>by
      rw [hum]; exact ha.2 E z he i⟩
    by_cases hb : passesPairs (n/3) D.len ps=true
    · have hyes : regVal u 22≠0 := by rw [hu22,hb]; decide
      have hw := filter_bound_fit n L hL
      obtain ⟨v,hv,hvr,h11,h12,h17,h18,hv28,hv31,hvi,hvm,hvb⟩ :=
        setup_runs u spill cur logBase m D.len src dst xs (by omega) hspill
          ((hreg 31 (by decide)).trans h31) (by intro i; rw [hum]; exact hcfg i) hcfgFit
      have hvm' := hvm.trans hum
      have hav : WinnerAt v dst a := ⟨hvi.trans hau.1,fun E z he i=>by
        rw [hvm]; exact hau.2 E z he i⟩
      obtain ⟨t,k,ht,hta,htm,htb,hk⟩ :=
        winner_runs v cur logBase src dst spill C D a xs hn hL hc hm hh hDC haC
          (by intro i; rw [hvm']; exact hD i) hav hvr
          (by intro i hi; rw [hvm']; exact hf i hi)
          (by intro i hi; rw [hvm']; exact hl i hi)
          hcur haddr hfit h11 h12 h17 h18
          (hv28.trans ((hreg 28 (by decide)).trans h28)) hv31 (by omega)
          hsrc hdst hsep hflat hlog hspSrc hspDst
      refine ⟨t,1+(1+j+(1+(1+65+k))),
        Runs.yes ho (Runs.seq hu (Runs.yes hyes (Runs.seq hv ht))),
        by simpa [preparedScore,hb] using hta,?_,htb.trans (hvb.trans hub),by omega⟩
      intro b h1 h2
      exact (htm b h1 h2).trans (congrFun hvm' b)
    · have hno : regVal u 22=0 := by rw [hu22]; simp [hb]
      have hb' : passesPairs (n/3) D.len ps=false := Bool.eq_false_iff.mpr hb
      exact ⟨u,1+(1+j+2),Runs.yes ho (Runs.seq hu (Runs.no hno (Runs.skip u))),
        by simpa [preparedScore,hb',select] using hau,
        fun b _ _=>congrFun hum b,hub,by omega⟩

theorem preparedScore_eval (matcher : CleanDictionaryMatcher.Matcher)
    (aid n L : ℕ) (D : DNAGenome) (K : ℕ)
    (ids : Fin D.len → Fin K) (reps : List ℕ) (logs : ℕ → ℕ) :
    let cells := CleanCandidateLocalScore.localCells D L K ids matcher
    preparedScore (decide (L≤D.len) && CleanNearEvaluation.hasAnchor matcher D L aid)
      n D.len (n-2*(n/3)) logs (representativePairs cells reps)
      (CleanCandidateLocalScore.pairs K cells) =
      CleanNearEvaluation.evaluate matcher aid n L D K ids reps logs := by
  simp only [preparedScore,CleanNearEvaluation.evaluate]
  split <;> simp_all

#print axioms prepared_runs
#print axioms preparedScore_eval
end AssemblyP1.CleanRAMPreparedEval
