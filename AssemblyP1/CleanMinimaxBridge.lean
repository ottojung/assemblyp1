import AssemblyP1.CleanBoundaryL
import AssemblyP1.CleanGuardSuccess
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The comparator reduction is uniform in both the genome length ceiling
and the read length. The confidence exponent is the algorithm's input;
the ceiling is used only in the evaluation class. -/
namespace AssemblyP1.CleanMinimaxBridge

open Finset SourceFaithfulIs ResearchQuestions FiniteReadRecovery
open FiniteReadRecoveryGenome GenomeSpectrumFibre CleanGenomeSelection
open CleanBoundaryL CleanGuardSuccess
open scoped Classical BigOperators

noncomputable def dyadic (s : ℕ) : ℝ := 1/(2:ℝ)^s

theorem dyadic_pos (s : ℕ) : 0 < dyadic s := by
  unfold dyadic
  positivity

theorem dyadic_le_eighth (s : ℕ) (hs : 3 ≤ s) : dyadic s ≤ 1/8 := by
  unfold dyadic
  apply one_div_le_one_div_of_le (by norm_num)
  calc (8:ℝ) = 2^3 := by norm_num
    _ ≤ 2^s := pow_le_pow_right₀ (by norm_num) hs

theorem log_dyadic (s : ℕ) : Real.log (1/dyadic s) = (s:ℝ)*Real.log 2 := by
  unfold dyadic
  rw [one_div, one_div, inv_inv, Real.log_pow]

theorem scale_monotone (G B L : ℕ) (hGB : G ≤ B) :
    scale G L ≤ scale B L := by
  unfold scale
  have h1 : (G:ℝ) ≤ B := by exact_mod_cast hGB
  have h2 : ((G-L:ℕ):ℝ) ≤ ((B-L:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hGB L
  gcongr

/-- A fixed absolute factor suffices to turn *any* valid randomized
comparator sample size into the clean algorithm's sufficient budget. -/
theorem comparator_pays_sample (B L s m n : ℕ)
    (hL : 2 ≤ L) (hBL : L < B) (hs : 3 ≤ s)
    (A : (Fin m → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (hsup : ∀ S, InClass B L S →
      ∑ r, tupleLikelihood (circularReadPMF S L) m r * errorMass A C r S ≤ dyadic s)
    (hn : 10000000000*m ≤ n) :
    sampleK*scale B L*((s+4:ℕ):ℝ) ≤ n := by
  let g := B-1
  have hg : L≤ g := by dsimp [g]; omega
  have hgb : g+1= B := by dsimp [g]; omega
  have hlower := clean_randomized_minimax_lower g L hL hg (dyadic s)
    (dyadic_pos s) (dyadic_le_eighth s hs) m A C hA (by
      intro S hS
      rw [hgb] at hS
      exact hsup S hS)
  rw [hgb] at hlower
  change scale B L * Real.log (1/dyadic s)/24 ≤ m at hlower
  rw [log_dyadic] at hlower
  have hsR : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hlog : (1/2:ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hS : 0 ≤ scale B L := by unfold scale; positivity
  have hss : 0 ≤ (s:ℝ) := by positivity
  have hlow2 : scale B L*(s:ℝ)/48 ≤ m := by
    have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg hS hss)
    nlinarith
  have hnR : (10000000000:ℝ)*m ≤ n := by exact_mod_cast hn
  have hfac : (60000000:ℝ)*((s:ℝ)+4) ≤ (10000000000:ℝ)*(s:ℝ)/48 := by linarith
  have hbound := mul_le_mul_of_nonneg_left hfac hS
  unfold sampleK
  push_cast
  nlinarith

/-- The sufficient sample budget is monotone in the ceiling. -/
theorem comparator_pays_truth (G B L s n : ℕ) (hGB : G≤ B)
    (hbudget : sampleK*scale B L*((s+4:ℕ):ℝ)≤ n) :
    sampleK*scale G L*((s+4:ℕ):ℝ)≤ n := by
  have h := scale_monotone G B L hGB
  have hK : 0≤ sampleK := by norm_num [sampleK]
  have hT : 0≤((s+4:ℕ):ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK) hT).trans hbudget

/-- A uniform sufficient pointwise theorem plus exact full-length recovery
implies uniform constant-factor statistical competitiveness against every
finite-output randomized comparator. This theorem does not assert a
runtime bound or assume that the estimator knows the ceiling. -/
theorem competitiveness
    (E : (L n s : ℕ) → (Fin n → DNARead L) → DNAGenome)
    (hfull : ∀ (S : DNAGenome) (L n s : ℕ), 2≤ L → L= S.len → 0< n →
      eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (E L n s r) S)=0)
    (hfar : ∀ (S : DNAGenome) (L n s : ℕ), 2≤ L → L< S.len →
      S.IsPrimitive → spectrumFibreCard S L=1 → 3≤ s →
      sampleK*scale S.len L*((s+4:ℕ):ℝ)≤ n →
      eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (E L n s r) S)≤ dyadic s)
    (B L s m n : ℕ) (hL : 2≤ L) (hLB : L≤ B) (hs : 3≤ s)
    (A : (Fin m → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0 ≤ A r D) ∧ ∑ D ∈ C, A r D = 1)
    (hsup : ∀ S, InClass B L S →
      ∑ r, tupleLikelihood (circularReadPMF S L) m r * errorMass A C r S ≤ dyadic s)
    (hn : 10000000000*m≤ n) :
    ∀ S, InClass B L S →
      eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (E L n s r) S)≤ dyadic s := by
  classical
  have hm : 0< m := by
    by_contra h
    have hm : m=0 := by omega
    subst m
    have hs1 := runGenome_mem_class L hL
    have hs2 := runGenomeSym_mem_class L hL
    have hclass (T : DNAGenome) (hT : InClass L L T) : InClass B L T :=
      ⟨hT.1,hT.2.1,hT.2.2.1.trans hLB,hT.2.2.2⟩
    have h1 := hsup _ (hclass _ hs1)
    have h2 := hsup _ (hclass _ hs2)
    let r0 : Fin 0 → DNARead L := fun i => i.elim0
    have hu : (Finset.univ : Finset (Fin 0 → DNARead L)) = {r0} := by
      ext r
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact Subsingleton.elim _ _
    have he (T : DNAGenome) :
        (∑ r, tupleLikelihood (circularReadPMF T L) 0 r * errorMass A C r T) =
          errorMass A C r0 T := by
      rw [hu,Finset.sum_singleton]
      have hl : tupleLikelihood (circularReadPMF T L) 0 r0=1 := by
        unfold tupleLikelihood
        simp
      rw [hl,one_mul]
    rw [he] at h1 h2
    exact zero_read_randomized_impossible L hL (dyadic s) (dyadic_le_eighth s hs) A C hA
      (max_le h1 h2)
  have hnpos : 0< n := by omega
  intro S hS
  rcases eq_or_lt_of_le hS.2.1 with h|h
  · rw [hfull S L n s hL h hnpos]
    exact (dyadic_pos s).le
  · have hB : L< B := h.trans_le hS.2.2.1
    have hb := comparator_pays_sample B L s m n hL hB hs A C hA hsup hn
    exact hfar S L n s hL h hS.1 hS.2.2.2 hs
      (comparator_pays_truth S.len B L s n hS.2.2.1 hb)

#print axioms comparator_pays_sample
#print axioms comparator_pays_truth
#print axioms competitiveness
end AssemblyP1.CleanMinimaxBridge
