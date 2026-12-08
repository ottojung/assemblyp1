import AssemblyP1.CleanGuardedBounds
import AssemblyP1.CleanShortcutCompose
import AssemblyP1.CleanMinimaxBridge

/-! The complete mathematical estimator with the full-length shortcut,
zero-input fallback, and the actual length-blind split and guards. The
remaining parameters are the support-only representative scheme and the
bounded-precision score provider. -/
namespace AssemblyP1.CleanFullEstimator
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanAllLengthsStructure
open CleanGenomeFilter GenomeSpectrumFibre CleanGenomeSelection CleanPenaltyScore
open CleanCandidateFilter CleanEstimatorComposition CleanGuardedComposition
open CleanGuardSuccess CleanLinearRuntime CleanShortcutCompose CleanMinimaxBridge
open EmpiricalDivergence
open scoped Classical BigOperators

/-- The proof-level cast does not inspect or copy any read. -/
def resize {W : Type*} {a b : ℕ} (h : a=b) (r : Fin b → W) : Fin a → W :=
  fun i => r (Fin.cast h i)

theorem resize_event {W : Type*} [Fintype W] (p : W → ℝ) {a b : ℕ}
    (h : a=b) (E : (Fin a → W) → Prop) :
    eventProb p b (fun r => E (resize h r))=eventProb p a E := by
  subst b
  classical
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  have he : resize rfl r=r := by funext i; rfl
  by_cases hr : E r
  · have hr' : E (resize rfl r) := he.symm ▸ hr
    rw [ite_eq_left hr',ite_eq_left hr]
  · have hr' : ¬E (resize rfl r) := he.symm ▸ hr
    rw [ite_eq_right hr',ite_eq_right hr]

abbrev splitLen (n : ℕ) := n/3+(n/3+(n-2*(n/3)))

theorem splitLen_eq (n : ℕ) : splitLen n=n := by unfold splitLen; omega

abbrev ScoreProvider (L : ℕ) :=
  (n : ℕ) → Score L (n/3) (n/3) (n-2*(n/3))

abbrev MainGuard (L n s : ℕ) : Prop := 0<n/3 ∧ 64*L≤n ∧ s≤n

theorem main_guard_success (G L n s : ℕ) (hL : 2≤L) (hLG : L<G)
    (hn : sampleK*scale G L*((s+4:ℕ):ℝ)≤n) :
    MainGuard L n s ∧ (G:ℝ)*((s+4:ℕ):ℝ)≤(n-1:ℕ) := by
  have hF := scale_ge_G G L (by omega) hLG
  have hG : (3:ℝ)≤G := by exact_mod_cast (show 3≤G by omega)
  have hLr : (L:ℝ)≤G := by exact_mod_cast hLG.le
  have hs : (4:ℝ)≤((s+4:ℕ):ℝ) := by push_cast; exact le_add_of_nonneg_left (by positivity)
  have hm := mul_le_mul_of_nonneg_right hF (show 0≤((s+4:ℕ):ℝ) by positivity)
  have hfg : (1:ℝ)≤ scale G L := by linarith
  have hn1 : (1:ℝ)≤n := by unfold sampleK at hn; nlinarith
  have hn1' : 1≤n := by exact_mod_cast hn1
  have hn64 : 64*L≤n := by
    have h : (64:ℝ)*L≤n := by unfold sampleK at hn; nlinarith
    exact_mod_cast h
  have hsn : s≤n := by
    have h : (s:ℝ)≤n := by unfold sampleK at hn; push_cast at *; nlinarith
    exact_mod_cast h
  refine ⟨⟨by omega,hn64,hsn⟩,?_⟩
  rw [Nat.cast_sub hn1']
  push_cast at *
  unfold sampleK at hn
  nlinarith

noncomputable def base (L n s : ℕ) (R : RepFamily L) (rep : RepMap L)
    (approx : ScoreProvider L) (fallback : DNAGenome) (r : Fin n → DNARead L) : DNAGenome :=
  if h : MainGuard L n s then
    guardedEstimator L n (s+4) h.1 R rep (approx n) fallback (resize (splitLen_eq n) r)
  else fallback

noncomputable def complete (L n s : ℕ) (R : RepFamily L) (rep : RepMap L)
    (approx : ScoreProvider L) (fallback : DNAGenome) (r : Fin n → DNARead L) : DNAGenome :=
  if hL : 0<L then
    if hn : 0<n then
      composeSucc hL (n-1) (base L (1+(n-1)) s R rep approx fallback)
        (resize (by omega : 1+(n-1)=n) r)
    else fallback
  else fallback

theorem base_error (S : DNAGenome) (L n s : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (R : RepFamily L) (rep : RepMap L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hrep : ∀ D : DNAGenome,∀ w∈supportEdges D L,
      rep (supportEdges D L) w∈R (supportEdges D L) ∧
      readCount D L w=readCount D L (rep (supportEdges D L) w))
    (hbudget : ∑ w∈R (supportEdges S L),readCount S L w≤9*(S.len-L))
    (hn : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤n)
    (approx : ScoreProvider L) (fallback : DNAGenome)
    (happrox : ∀ x y D z,D.len≤n+L →
      tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 →
      |approx n x y D z-score (circularReadPMF D L) (n-2*(n/3)) z D.len|≤1/8) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (base L n s R rep approx fallback r) S)≤
      5*Real.exp (-((s+4:ℕ):ℝ)) := by
  classical
  have hg := (main_guard_success S.len L n s hL hLG hn).1
  have hh := guarded_confidence S L n (s+4) hg.1 hL hLG hprim hfibre hcard R rep
    hR hunit hrep hbudget (by omega) hn (approx n) fallback (fun x y D hD z hz => happrox x y D z
      (CleanGuardedBounds.retain_len_cap L n (s+4) hg.1 R rep x y D hD) hz)
  let E := fun r : Fin (splitLen n) → DNARead L =>
    ¬IsRotation (guardedEstimator L n (s+4) hg.1 R rep (approx n) fallback r) S
  have he := resize_event (circularReadPMF S L) (splitLen_eq n) E
  refine le_trans ?_ (he.le.trans ?_)
  · unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    have hb : base L n s R rep approx fallback r =
        guardedEstimator L n (s+4) hg.1 R rep (approx n) fallback (resize (splitLen_eq n) r) := by
      unfold base
      rw [dite_eq_left hg]
    by_cases hr : ¬IsRotation (base L n s R rep approx fallback r) S
    · have hr' : E (resize (splitLen_eq n) r) := by
        unfold E
        rw [←hb]
        exact hr
      rw [ite_eq_left hr,ite_eq_left hr']
    · have hr' : ¬E (resize (splitLen_eq n) r) := by
        unfold E
        rw [←hb]
        exact hr
      rw [ite_eq_right hr,ite_eq_right hr']
  · convert hh using 1 <;> apply event_dec_eq

/-- At the full read length, the shortcut recovers the true rotation on
every positive-likelihood tuple, so no main-branch hypotheses are needed. -/
theorem full_error (S : DNAGenome) (L n s : ℕ) (hL : 2≤L) (hfull : L=S.len)
    (hn : 0<n) (R : RepFamily L) (rep : RepMap L)
    (approx : ScoreProvider L) (fallback : DNAGenome) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (complete L n s R rep approx fallback r) S)=0 := by
  subst L
  classical
  let m := n-1
  have hnm : 1+m=n := by dsimp [m]; omega
  let E := fun r : Fin (1+m) → DNARead S.len =>
    ¬IsRotation (composeSucc S.len_pos m (base S.len (1+m) s R rep approx fallback) r) S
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
      · have hr' : ¬IsRotation (complete S.len n s R rep approx fallback r) S := by
          simpa only [complete,dite_eq_left S.len_pos,dite_eq_left hn,E,m] using hr
        rw [ite_eq_left hr,ite_eq_left hr']
      · have hr' : ¬¬IsRotation (complete S.len n s R rep approx fallback r) S := by
          simpa only [complete,dite_eq_left S.len_pos,dite_eq_left hn,E,m] using hr
        rw [ite_eq_right hr,ite_eq_right hr']
    _ = _ := by
      have h := resize_event (circularReadPMF S S.len) hnm E
      calc
        _ = eventProb (circularReadPMF S S.len) (1+m) E := by
          convert h using 1 <;> apply event_dec_eq
        _ = 0 := hz

/-- Uniform guarantee away from the full-length boundary, for the actual
shortcut-first estimator, with no sample-count transport assumptions. -/
theorem far_error (S : DNAGenome) (L n s : ℕ)
    (hL : 2≤L) (hLG : L<S.len) (hprim : S.IsPrimitive)
    (hfibre : spectrumFibreCard S L=1)
    (hcard : L+1≤(supportEdges S L).card)
    (R : RepFamily L) (rep : RepMap L)
    (hR : R (supportEdges S L)⊆supportEdges S L)
    (hunit : ∃ w∈R (supportEdges S L),readCount S L w=1)
    (hrep : ∀ D : DNAGenome,∀ w∈supportEdges D L,
      rep (supportEdges D L) w∈R (supportEdges D L) ∧
      readCount D L w=readCount D L (rep (supportEdges D L) w))
    (hbudget : ∑ w∈R (supportEdges S L),readCount S L w≤9*(S.len-L))
    (hn : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤n)
    (approx : ScoreProvider L) (fallback : DNAGenome)
    (happrox : ∀ k x y D z,D.len≤k+L →
      tupleLikelihood (circularReadPMF D L) (k-2*(k/3)) z≠0 →
      |approx k x y D z-score (circularReadPMF D L) (k-2*(k/3)) z D.len|≤1/8) :
    eventProb (circularReadPMF S L) n
      (fun r => ¬IsRotation (complete L n s R rep approx fallback r) S)≤ dyadic s := by
  classical
  obtain ⟨hg,hm⟩ := main_guard_success S.len L n s hL hLG hn
  have hnpos : 0<n := by have := hg.1; omega
  let m := n-1
  have hnm : 1+m=n := by dsimp [m]; omega
  have hn' : sampleK*scale S.len L*((s+4:ℕ):ℝ)≤(1+m:ℕ) := by
    rw [hnm]
    exact hn
  let A := base L (1+m) s R rep approx fallback
  have hbase := base_error S L (1+m) s hL hLG hprim hfibre hcard R rep hR hunit hrep hbudget
    hn' approx fallback (happrox (1+m))
  have hLpos : 0<L := by omega
  let E := fun r : Fin (1+m) → DNARead L => ¬IsRotation (composeSucc hLpos m A r) S
  have hbound : eventProb (circularReadPMF S L) (1+m) E≤ dyadic s := by
    have h := composeSucc_budget S L m hLpos hLG hprim A ((s+4:ℕ):ℝ)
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
  by_cases hr : ¬IsRotation (complete L n s R rep approx fallback r) S
  · have hr' : E (resize hnm r) := by
      simpa only [complete,dite_eq_left hLpos,dite_eq_left hnpos,E,A,m] using hr
    rw [ite_eq_left hr,ite_eq_left hr']
  · have hr' : ¬E (resize hnm r) := by
      simpa only [complete,dite_eq_left hLpos,dite_eq_left hnpos,E,A,m] using hr
    rw [ite_eq_right hr,ite_eq_right hr']

/-- Every selected output, even from arbitrary input or a fallback path,
has length at most n+L, provided the explicit fallback does. -/
theorem base_len (L n s : ℕ) (R : RepFamily L) (rep : RepMap L)
    (approx : ScoreProvider L) (fallback : DNAGenome) (hf : fallback.len≤n+L)
    (r : Fin n → DNARead L) :
    (base L n s R rep approx fallback r).len≤n+L := by
  classical
  unfold base
  split_ifs with h
  · exact CleanGuardedBounds.guarded_output_len L n (s+4) h.1 R rep (approx n)
      fallback hf (resize (splitLen_eq n) r)
  · exact hf

theorem complete_len (L n s : ℕ) (R : RepFamily L) (rep : RepMap L)
    (approx : ScoreProvider L) (fallback : DNAGenome) (hf : fallback.len≤n+L)
    (r : Fin n → DNARead L) :
    (complete L n s R rep approx fallback r).len≤n+L := by
  classical
  unfold complete
  split_ifs with hL hn
  · unfold composeSucc
    split_ifs
    · change L≤n+L
      omega
    · have hN : 1+(n-1)=n := by omega
      have hf' : fallback.len≤1+(n-1)+L := by omega
      have h := base_len L (1+(n-1)) s R rep approx fallback hf'
        (resize hN r)
      omega
  · exact hf
  · exact hf

#print axioms base_len
#print axioms complete_len
#print axioms far_error
#print axioms resize_event
#print axioms main_guard_success
#print axioms base_error
#print axioms full_error
end AssemblyP1.CleanFullEstimator
