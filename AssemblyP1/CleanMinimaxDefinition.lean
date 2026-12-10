import AssemblyP1.CleanMinimaxBridge
import AssemblyP1.CleanFullLength

/-! Definition of the exact minimax sample threshold in the finite-output
randomized experiment, and the real-confidence to dyadic-confidence
reduction. These do not assert an algorithmic runtime guarantee. -/
namespace AssemblyP1.CleanMinimaxDefinition
open Finset SourceFaithfulIs ResearchQuestions FiniteReadRecovery
open FiniteReadRecoveryGenome GenomeSpectrumFibre CleanGenomeSelection
open CleanBoundaryL CleanGuardSuccess CleanMinimaxBridge
open scoped Classical BigOperators

/-- The least integer confidence exponent whose dyadic error target is at
most the requested real error. This is a mathematical evaluation parameter;
the algorithm receives the integer exponent, not an arbitrary real. -/
noncomputable def exponent (δ : ℝ) : ℕ := ⌈Real.log (1/δ)/Real.log 2⌉₊

theorem exponent_bounds (δ : ℝ) (hδ0 : 0<δ) (hδ : δ≤1/8) :
    3≤ exponent δ ∧ dyadic (exponent δ)≤δ ∧
      ((exponent δ+4:ℕ):ℝ)≤6*Real.log (1/δ) := by
  let x := Real.log (1/δ)
  let y := Real.log 2
  have hy : (1/2:ℝ)≤ y := by dsimp [y]; linarith [Real.log_two_gt_d9]
  have hypos : 0< y := by linarith
  have h8 : (8:ℝ)≤1/δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hx : 3*y≤ x := by
    have h := Real.log_le_log (by norm_num : 0<(8:ℝ)) h8
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at h
    simpa [x,y] using h
  have hxpos : 0≤ x := by linarith
  have hratio : 3≤ x/y := (le_div_iff₀ hypos).mpr (by linarith)
  have hc := Nat.le_ceil (x/y)
  have ht := Nat.ceil_lt_add_one (show 0≤ x/y by positivity)
  change x/y≤(exponent δ:ℝ) at hc
  change (exponent δ:ℝ)< x/y+1 at ht
  have hs : 3≤ exponent δ := by exact_mod_cast hratio.trans hc
  have hlog : x≤(exponent δ:ℝ)*y := (div_le_iff₀ hypos).mp hc
  have hpow : 1/δ≤(2:ℝ)^exponent δ := by
    have h := Real.exp_le_exp.mpr hlog
    dsimp [x,y] at h
    rw [Real.exp_log (by positivity : 0<1/δ),Real.exp_nat_mul,
      Real.exp_log (by norm_num : 0<(2:ℝ))] at h
    exact h
  have hdy : dyadic (exponent δ)≤δ := by
    unfold dyadic
    have h := one_div_le_one_div_of_le (by positivity : 0<1/δ) hpow
    simpa using h
  have hxy : x/y≤2*x := by
    apply (div_le_iff₀ hypos).mpr
    nlinarith [mul_nonneg hxpos (sub_nonneg.mpr hy)]
  have hxe : (3/2:ℝ)≤ x := by linarith
  refine ⟨hs,hdy,?_⟩
  push_cast
  linarith

/-- The input-exponent budget is paid by any comparator at the original
(non-necessarily dyadic) confidence, not just a comparator required to
meet the stronger rounded target. -/
theorem real_comparator_pays (B L m n : ℕ) (δ : ℝ)
    (hL : 2≤ L) (hBL : L< B) (hδ0 : 0<δ) (hδ : δ≤1/8)
    (A : (Fin m → DNARead L) → DNAGenome → ℝ) (C : Finset DNAGenome)
    (hA : ∀ r, (∀ D, 0≤ A r D) ∧ ∑ D∈C,A r D=1)
    (hsup : ∀ S, InClass B L S →
      ∑ r,tupleLikelihood (circularReadPMF S L) m r*errorMass A C r S≤δ)
    (hn : 10000000000*m≤ n) :
    sampleK*scale B L*((exponent δ+4:ℕ):ℝ)≤ n := by
  let g := B-1
  have hg : L≤ g := by dsimp [g]; omega
  have hgb : g+1=B := by dsimp [g]; omega
  have hlower := clean_randomized_minimax_lower g L hL hg δ hδ0 hδ m A C hA (by
    intro S hS
    rw [hgb] at hS
    exact hsup S hS)
  rw [hgb] at hlower
  change scale B L * Real.log (1/δ)/24≤ m at hlower
  have ht := (exponent_bounds δ hδ0 hδ).2.2
  have hS : 0≤ scale B L := by unfold scale; positivity
  have hlog : 0≤ Real.log (1/δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ0]
    linarith
  have hmul := mul_le_mul_of_nonneg_left ht hS
  have hnR : (10000000000:ℝ)*m≤ n := by exact_mod_cast hn
  unfold sampleK
  nlinarith [mul_nonneg hS hlog]

/-- A valid comparator is a finite probability kernel, with no computation
or runtime restriction. Its parameters may depend on the ceiling. -/
def Feasible (B L n : ℕ) (δ : ℝ) : Prop :=
  ∃ (C : Finset DNAGenome) (A : (Fin n → DNARead L) → DNAGenome → ℝ),
    (∀ r, (∀ D, 0≤ A r D) ∧ ∑ D∈C,A r D=1) ∧
    ∀ S, InClass B L S →
      ∑ r,tupleLikelihood (circularReadPMF S L) n r*errorMass A C r S≤δ

theorem deterministic_feasible (B L n : ℕ) (δ : ℝ)
    (A : (Fin n → DNARead L) → DNAGenome)
    (hA : ∀ S, InClass B L S →
      eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (A r) S)≤δ) :
    Feasible B L n δ := by
  classical
  let C := Finset.univ.image A
  let K := fun r D => if D=A r then (1:ℝ) else 0
  have hmem (r : Fin n → DNARead L) : A r∈C :=
    Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  refine ⟨C,K,?_,?_⟩
  · intro r
    refine ⟨fun D => by dsimp [K]; split_ifs <;> norm_num,?_⟩
    dsimp [K]
    rw [Finset.sum_ite_eq',ite_eq_left (hmem r)]
  · intro S hS
    have he (r : Fin n → DNARead L) :
        errorMass K C r S=(if IsRotation (A r) S then 0 else 1) := by
      unfold errorMass
      rw [Finset.sum_eq_single (A r)]
      · simp [K]
      · intro D _ hD
        simp [K,hD]
      · exact fun h => False.elim (h (hmem r))
    simp_rw [he]
    have hh := hA S hS
    refine le_trans ?_ hh
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : IsRotation (A r) S <;> simp [hr]

theorem feasible_zero_impossible (B L : ℕ) (δ : ℝ)
    (hL : 2≤ L) (hLB : L≤ B) (hδ : δ≤1/8) :
    ¬Feasible B L 0 δ := by
  classical
  intro h
  obtain ⟨C,A,hA,hsup⟩ := h
  have hs1 := runGenome_mem_class L hL
  have hs2 := runGenomeSym_mem_class L hL
  have hclass (T : DNAGenome) (hT : InClass L L T) : InClass B L T :=
    ⟨hT.1,hT.2.1,hT.2.2.1.trans hLB,hT.2.2.2⟩
  have h1 := hsup _ (hclass _ hs1)
  have h2 := hsup _ (hclass _ hs2)
  let r0 : Fin 0 → DNARead L := fun i => i.elim0
  have hu : (Finset.univ : Finset (Fin 0 → DNARead L))={r0} := by
    ext r
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subsingleton.elim _ _
  have he (T : DNAGenome) :
      (∑ r,tupleLikelihood (circularReadPMF T L) 0 r*errorMass A C r T)=
        errorMass A C r0 T := by
    rw [hu,Finset.sum_singleton]
    have hl : tupleLikelihood (circularReadPMF T L) 0 r0=1 := by
      unfold tupleLikelihood
      simp
    rw [hl,one_mul]
  rw [he] at h1 h2
  exact zero_read_randomized_impossible L hL δ hδ A C hA (max_le h1 h2)

/-- The exact minimum exists whenever the feasibility set is nonempty.
The existential witness is logically irrelevant and not algorithmic data. -/
noncomputable def Nstar (B L : ℕ) (δ : ℝ) (h : ∃ n,Feasible B L n δ) : ℕ :=
  Nat.find h

theorem Nstar_feasible (B L : ℕ) (δ : ℝ) (h : ∃ n,Feasible B L n δ) :
    Feasible B L (Nstar B L δ h) δ := Nat.find_spec h

theorem Nstar_le (B L : ℕ) (δ : ℝ) (h : ∃ n,Feasible B L n δ)
    (n : ℕ) (hn : Feasible B L n δ) : Nstar B L δ h≤ n := Nat.find_min' h hn

/-- Explicit uniform comparison for arbitrary requested confidence. -/
theorem real_competitiveness
    (E : (L n s : ℕ) → (Fin n → DNARead L) → DNAGenome)
    (hfull : ∀ (S : DNAGenome) (L n s : ℕ), 2≤ L → L=S.len → 0< n →
      eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (E L n s r) S)=0)
    (hfar : ∀ (S : DNAGenome) (L n s : ℕ), 2≤ L → L< S.len →
      S.IsPrimitive → spectrumFibreCard S L=1 → 3≤ s →
      sampleK*scale S.len L*((s+4:ℕ):ℝ)≤ n →
      eventProb (circularReadPMF S L) n (fun r => ¬IsRotation (E L n s r) S)≤ dyadic s)
    (B L m n : ℕ) (δ : ℝ) (hL : 2≤ L) (hLB : L≤ B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ)
    (hn : 10000000000*m≤ n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n
        (fun r => ¬IsRotation (E L n (exponent δ) r) S)≤δ := by
  classical
  have hmpos : 0< m := by
    by_contra h
    have hz : m=0 := by omega
    subst m
    exact feasible_zero_impossible B L δ hL hLB hδ hm
  have hnpos : 0< n := by omega
  obtain ⟨hs,hdy,_⟩ := exponent_bounds δ hδ0 hδ
  intro S hS
  rcases eq_or_lt_of_le hS.2.1 with h|h
  · rw [hfull S L n (exponent δ) hL h hnpos]
    exact hδ0.le
  · obtain ⟨C,A,hA,hsup⟩ := hm
    have hB : L< B := h.trans_le hS.2.2.1
    have hb := real_comparator_pays B L m n δ hL hB hδ0 hδ A C hA hsup hn
    exact (hfar S L n (exponent δ) hL h hS.1 hS.2.2.2 hs
      (comparator_pays_truth S.len B L (exponent δ) n hS.2.2.1 hb)).trans hdy

#print axioms exponent_bounds
#print axioms real_comparator_pays
#print axioms deterministic_feasible
#print axioms feasible_zero_impossible
#print axioms Nstar_feasible
#print axioms Nstar_le
#print axioms real_competitiveness
end AssemblyP1.CleanMinimaxDefinition
