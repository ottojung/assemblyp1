import AssemblyP1.CleanEncodedSelection
import AssemblyP1.CleanMinimaxResult
import AssemblyP1.CleanCanonicalRepresentatives

/-! Statistical interface for the executable main branch. The only
implementation contracts are key-equivalent candidate generation and
valid integer selection. The truth, length ceiling, and error probability
do not occur in those contracts. -/
namespace AssemblyP1.CleanExecutableContract
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open GenomeSpectrumFibre CleanCandidateKeys CleanCandidateFilter CleanGenomeFilter
open CleanCertifiedScore CleanEstimatorComposition CleanThreeBlockRule
open CleanGuardedComposition CleanLinearRuntime CleanGuardSuccess CleanGenomeSelection
open EmpiricalDivergence CleanConfidenceBudget CleanTripleSplit CleanFullEstimator
open CleanMinimaxBridge CleanMinimaxDefinition CleanBoundaryL
open CleanCandidateKeyTransfer CleanShortcutCompose
open scoped Classical BigOperators

abbrev MainRule := (L n t : ℕ) → Rule L (n/3) (n/3) (n-2*(n/3))

noncomputable abbrev R (L : ℕ) := CleanCanonicalRepresentatives.family L
noncomputable abbrev rep (L : ℕ) := CleanCanonicalRepresentatives.representative L

def Contract (A : MainRule) : Prop :=
  ∀ L n t (ha : 0<n/3), 2≤L →
    ∃ near large : Generator L (n/3) (n/3),
      (∀ x y,SameKeys L (near x y) (CleanNearGuarded.guarded L n t x)) ∧
      (∀ x y,SameKeys L (large x y) (CleanLargeGuarded.guarded L n t (R L) (rep L) x y)) ∧
      RuleValid L (n/3) (n/3) (n-2*(n/3)) ha near large (R L) (provider L n) (A L n t)

def runMain (A : MainRule) (L n t : ℕ) (r : Fin (splitLen n) → DNARead L) : DNAGenome :=
  A L n t (block1 r) (block2 r) (block3 r)

theorem main_error (A : MainRule) (hA : Contract A)
    (S : DNAGenome) (L n t : ℕ) (ha : 0<n/3)
    (hL : 2≤L) (hLG : L<S.len) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (ht : 1≤t) (hn : sampleK*scale S.len L*(t:ℝ)≤n) :
    eventProb (circularReadPMF S L) (splitLen n)
      (fun r => ¬IsRotation (runMain A L n t r) S)≤5*Real.exp (-(t:ℝ)) := by
  classical
  obtain ⟨near,large,hnr,hlr,hrule⟩ := hA L n t ha hL
  have hbudget := CleanCanonicalRepresentatives.family_sum L S hp hL hLG
  have hh := guarded_key_rule_confidence S L n t ha hL hLG hp hf
    (CleanJunctionRepresentatives.card_edges_ge S L hp hLG) (R L) (rep L)
    (CleanCanonicalRepresentatives.family_sub L _)
    (CleanCanonicalRepresentatives.family_count_one L S hL hp hf)
    (CleanCanonicalRepresentatives.representative_cover L) (hbudget.trans (by omega))
    ht hn near large hnr hlr (provider L n) (A L n t) hrule (by
      intro x y D hD z hz
      apply provider_certified L n x y D z _ hz
      rcases Finset.mem_union.mp (Finset.mem_filter.mp hD).1 with hd|hd
      · obtain ⟨E,hE,he⟩ := (hnr x y).1 D hd
        rw [key_len he]
        exact CleanGuardedBounds.near_len_cap L n t x E hE
      · obtain ⟨E,hE,he⟩ := (hlr x y).1 D hd
        rw [key_len he]
        exact (CleanGuardedBounds.large_len_cap L n t (R L) (rep L) x y E hE).trans (by omega))
  exact hh

noncomputable def baseRule (A : MainRule) (L n s : ℕ) (r : Fin n → DNARead L) : DNAGenome :=
  if MainGuard L n s then
    runMain A L n (s+4) (resize (splitLen_eq n) r)
  else CleanStatisticalTheorem.fallback L

noncomputable def completeRule (A : MainRule) (L n s : ℕ) (r : Fin n → DNARead L) : DNAGenome :=
  if hL : 0<L then
    if hn : 0<n then
      composeSucc hL (n-1) (baseRule A L (1+(n-1)) s) (resize (by omega : 1+(n-1)=n) r)
    else CleanStatisticalTheorem.fallback L
  else CleanStatisticalTheorem.fallback L

theorem baseRule_error (A : MainRule) (hA : Contract A) (S : DNAGenome) (L n s : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L=1)
    (hn : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (baseRule A L n s r) S)≤5*Real.exp (-((s+4:ℕ):ℝ)) := by
  classical
  have hg := (main_guard_success S.len L n s hL hLG hn).1
  have hh := main_error A hA S L n (s+4) hg.1 hL hLG hp hf (by omega) hn
  let E := fun r : Fin (splitLen n) → DNARead L => ¬IsRotation (runMain A L n (s+4) r) S
  have he := resize_event (circularReadPMF S L) (splitLen_eq n) E
  refine le_trans ?_ (he.le.trans ?_)
  · unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    have hb : baseRule A L n s r=runMain A L n (s+4) (resize (splitLen_eq n) r) := by
      unfold baseRule
      rw [ite_eq_left hg]
    by_cases hr : ¬IsRotation (baseRule A L n s r) S
    · have hr' : E (resize (splitLen_eq n) r) := by unfold E; rw [←hb]; exact hr
      rw [ite_eq_left hr,ite_eq_left hr']
    · have hr' : ¬E (resize (splitLen_eq n) r) := by unfold E; rw [←hb]; exact hr
      rw [ite_eq_right hr,ite_eq_right hr']
  · convert hh using 1 <;> apply event_dec_eq

theorem fullRule_error (A : MainRule) (S : DNAGenome) (L n s : ℕ) (hL : 2≤L) (hfull : L=S.len)
    (hn : 0<n) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (completeRule A L n s r) S)=0 := by
  subst L
  classical
  let m := n-1
  have hnm : 1+m=n := by dsimp [m]; omega
  let E := fun r : Fin (1+m) → DNARead S.len =>
    ¬IsRotation (composeSucc S.len_pos m (baseRule A S.len (1+m) s) r) S
  have hz : eventProb (circularReadPMF S S.len) (1+m) E=0 := by
    unfold eventProb
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : tupleLikelihood (circularReadPMF S S.len) (1+m) r=0
    · simp [hr]
    · have h := shortcut_succeeds_full_length S m r hr
      have hc : ¬E r := by
        dsimp [E,composeSucc]
        rw [ite_eq_left h.1]
        exact not_not_intro h.2
      rw [ite_eq_right hc]
  calc
    _ = eventProb (circularReadPMF S S.len) n (fun r => E (resize hnm r)) := by
      unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : E (resize hnm r)
      · have hr' : ¬IsRotation (completeRule A S.len n s r) S := by
          simpa only [completeRule,dite_eq_left S.len_pos,dite_eq_left hn,E,m] using hr
        rw [ite_eq_left hr,ite_eq_left hr']
      · have hr' : ¬¬IsRotation (completeRule A S.len n s r) S := by
          simpa only [completeRule,dite_eq_left S.len_pos,dite_eq_left hn,E,m] using hr
        rw [ite_eq_right hr,ite_eq_right hr']
    _ = _ := by
      have h := resize_event (circularReadPMF S S.len) hnm E
      calc
        _ = eventProb (circularReadPMF S S.len) (1+m) E := by
          convert h using 1 <;> apply event_dec_eq
        _ = 0 := hz

theorem farRule_error (A : MainRule) (hA : Contract A) (S : DNAGenome) (L n s : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hn : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤n) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (completeRule A L n s r) S)≤ dyadic s := by
  classical
  obtain ⟨hg,hm⟩ := main_guard_success S.len L n s hL hLG hn
  have hnpos : 0<n := by have := hg.1; omega
  let m := n-1
  have hnm : 1+m=n := by dsimp [m]; omega
  have hn' : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤(1+m:ℕ) := by
    rw [hnm]
    exact hn
  let base := baseRule A L (1+m) s
  have hbase := baseRule_error A hA S L (1+m) s hL hLG hprim hfibre hn'
  have hLpos : 0<L := by omega
  let E := fun r : Fin (1+m) → DNARead L => ¬IsRotation (composeSucc hLpos m base r) S
  have hbound : eventProb (circularReadPMF S L) (1+m) E≤ dyadic s := by
    have h := composeSucc_budget S L m hLpos hLG hprim base ((s+4:ℕ):ℝ)
      (5*Real.exp (-((s+4:ℕ):ℝ))) (dyadic s) hm
      (by convert hbase using 1 <;> apply event_dec_eq)
      (by
        have h := dyadic_budget s
        unfold dyadic
        linarith)
    convert h using 1 <;> apply event_dec_eq
  have htransport : eventProb (circularReadPMF S L) n (fun r => E (resize hnm r))≤ dyadic s := by
    have h := resize_event (circularReadPMF S L) hnm E
    have he : eventProb (circularReadPMF S L) n (fun r => E (resize hnm r)) =
        eventProb (circularReadPMF S L) (1+m) E := by
      convert h using 1 <;> apply event_dec_eq
    exact he.le.trans hbound
  refine le_trans ?_ htransport
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : ¬IsRotation (completeRule A L n s r) S
  · have hr' : E (resize hnm r) := by
      simpa only [completeRule,dite_eq_left hLpos,dite_eq_left hnpos,E,base,m] using hr
    rw [ite_eq_left hr,ite_eq_left hr']
  · have hr' : ¬E (resize hnm r) := by
      simpa only [completeRule,dite_eq_left hLpos,dite_eq_left hnpos,E,base,m] using hr
    rw [ite_eq_right hr,ite_eq_right hr']


/-- Uniform minimax statistical competitiveness for an implementation
whose main branch satisfies the exact candidate/score contract. -/
theorem competitive_rule (A : MainRule) (hA : Contract A)
    (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ)
    (hn : 10000000000*m≤n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (completeRule A L n (exponent δ) r) S)≤δ :=
  real_competitiveness (completeRule A) (fullRule_error A)
    (fun S L n s hL hLG hp hf _ hn => farRule_error A hA S L n s hL hLG hp hf hn)
    B L m n δ hL hLB hδ0 hδ hm hn

#print axioms main_error
#print axioms baseRule_error
#print axioms fullRule_error
#print axioms farRule_error
#print axioms competitive_rule
end AssemblyP1.CleanExecutableContract
