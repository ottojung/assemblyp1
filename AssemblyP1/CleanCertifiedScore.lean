import AssemblyP1.CleanStatisticalTheorem
import AssemblyP1.CleanScoreFixed
import AssemblyP1.CleanLogPrecision

/-! The concrete integer score, scaled only for the statistical proof. -/
namespace AssemblyP1.CleanCertifiedScore
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanPenaltyScore
open CleanFullEstimator CleanStatisticalTheorem CleanScoreFixed CleanLogPrecision
open scoped Classical BigOperators

def intScore (L n : ℕ) (D : DNAGenome) (z : Fin (n-2*(n/3)) → DNARead L) : ℤ :=
  approxScore Finset.univ (fun _ => 1) (fun i => readCount D L (z i))
    (fun j => logTable (n+L) j) (n-2*(n/3)) D.len 0

noncomputable def provider (L : ℕ) : ScoreProvider L :=
  fun n _ _ D z => (intScore L n D z:ℝ)/scaleInt (n+L)

theorem provider_certified : CertifiedScore provider := by
  intro L n x y D z hlen hlik
  classical
  let H := max 2 (n+L)
  let m := n-2*(n/3)
  have hpos (i : Fin m) : 0<readCount D L (z i) := by
    by_contra! h
    have hz : readCount D L (z i)=0 := by omega
    have hp : circularReadPMF D L (z i)=0 := by
      rw [circularReadPMF_eq_count]
      change (readCount D L (z i):ℝ)/D.len=0
      simp [hz]
    apply hlik
    unfold tupleLikelihood
    exact Finset.prod_eq_zero (Finset.mem_univ i) hp
  have hcap (i : Fin m) : readCount D L (z i)≤H := by
    unfold readCount
    have hh := Finset.card_le_card (Finset.filter_subset (fun t : Fin D.len => D.window L t = z i) Finset.univ)
    simp at hh
    exact hh.trans (hlen.trans (le_max_right _ _))
  have ht : LogTable (scaleInt (n+L)) (fun j => logTable (n+L) j) H ((1/2:ℝ)^bits (n+L)) := by
    intro j hj hjH
    push_cast
    exact logTable_error (n+L) j hj hjH
  have herr := approxScore_error (scaleInt (n+L)) H _ _ ht
    (Finset.univ : Finset (Fin m)) (fun _ => 1) (fun i => readCount D L (z i)) m D.len 0
    (by simp) (fun i _ => hpos i) (fun i _ => hcap i) D.len_pos
    (hlen.trans (le_max_right _ _)) (le_max_left _ _) (Nat.zero_le _)
  have hmath : mathScore (Finset.univ : Finset (Fin m)) (fun _ => 1)
      (fun i => readCount D L (z i)) m D.len 0 =
      score (circularReadPMF D L) m z D.len := by
    unfold mathScore score
    have hlog (i : Fin m) :
        Real.log (circularReadPMF D L (z i)) =
        Real.log (readCount D L (z i):ℝ)-Real.log D.len := by
      rw [circularReadPMF_eq_count]
      change Real.log ((readCount D L (z i):ℝ)/D.len)=_
      rw [Real.log_div (by exact_mod_cast (hpos i).ne') (by exact_mod_cast D.len_pos.ne')]
    simp_rw [hlog,Finset.sum_sub_distrib]
    simp only [Nat.cast_one,one_mul,Nat.cast_zero,sub_zero,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
    push_cast
    ring
  rw [hmath] at herr
  have hb : (64:ℝ)*(n+L)≤(2:ℝ)^bits (n+L) := by
    exact_mod_cast precision_budget (n+L)
  have hcoeff : 2*(m:ℝ)+6*(D.len:ℝ)≤8*((n:ℝ)+L) := by
    have hm : (m:ℝ)≤n := by exact_mod_cast Nat.sub_le n (2*(n/3))
    have hd : (D.len:ℝ)≤(n:ℝ)+L := by exact_mod_cast hlen
    nlinarith
  have he : (1/2:ℝ)^bits (n+L)=1/(2:ℝ)^bits (n+L) := by rw [div_pow,one_pow]
  have hfin : (1/2:ℝ)^bits (n+L)*(2*(m:ℝ)+6*(D.len:ℝ))≤1/8 := by
    rw [he,one_div,mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  change |(intScore L n D z:ℝ)/scaleInt (n+L)-score (circularReadPMF D L) m z D.len|≤1/8
  unfold intScore
  exact herr.trans (by simpa using hfin)

noncomputable def estimator := withScore provider

theorem integer_competitive (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : CleanMinimaxDefinition.Feasible B L m δ)
    (hn : 10000000000*m≤n) :
    ∀ S, CleanBoundaryL.InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (estimator L n (CleanMinimaxDefinition.exponent δ) r) S)≤δ :=
  competitive_withScore provider provider_certified B L m n δ hL hLB hδ0 hδ hm hn

#print axioms provider_certified
#print axioms integer_competitive
end AssemblyP1.CleanCertifiedScore
