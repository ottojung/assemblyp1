import AssemblyP1.RationalBalancedDensity
import AssemblyP1.BalancedSampleAttainment

/-! The real balanced-flow polytope is compact and the sample product is
continuous. Its positive maximum is the supremum over all circular
genomes. Exact attainment requires a rational connected maximizing law. -/
namespace AssemblyP1.UnrestrictedFlowSupremum
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity PopulationReduction
open UnrestrictedRationalRealization UnrestrictedRationalFlowMax RationalBalancedDensity
open scoped BigOperators Topology
open Set

variable {α : Type} [DecidableEq α] [Fintype α]

def sampleProduct (L n : ℕ) (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ) : ℝ := ∏ i,p (t i)

omit [DecidableEq α] [Fintype α] in
theorem sampleProduct_continuous (L n : ℕ) (t : Fin n → Fin L → α) :
    Continuous (sampleProduct L n t) := by
  unfold sampleProduct
  fun_prop

theorem isCompact_balanced (L : ℕ) :
    IsCompact {q : (Fin L → α) → ℝ | RealBalancedLaw L q} := by
  classical
  have hbox : IsCompact (Set.Icc (fun _ : Fin L → α => (0:ℝ)) (fun _ => 1)) :=
    isCompact_Icc
  apply hbox.of_isClosed_subset (real_balanced_closed L)
  intro q hq
  refine ⟨hq.1,fun e => ?_⟩
  have hle := Finset.single_le_sum (f:=q) (fun i _ => hq.1 i) (Finset.mem_univ e)
  exact hq.2.1 ▸ hle

theorem exists_real_max (S : Genome α) (L n : ℕ) (hL : 1<L)
    (t : Fin n → Fin L → α) :
    ∃ p : (Fin L → α) → ℝ, RealBalancedLaw L p ∧
      (∀ q, RealBalancedLaw L q → sampleProduct L n t q ≤ sampleProduct L n t p) ∧
      0 < sampleProduct L n t p := by
  classical
  obtain ⟨u,hu,hup⟩ := exists_positive_balanced S L hL
  let q : (Fin L → α) → ℝ := fun e => (u e:ℝ)
  have hq : RealBalancedLaw L q := realBalanced_cast L u hu
  obtain ⟨p,hp,hm⟩ := (isCompact_balanced L).exists_isMaxOn ⟨q,hq⟩
    (sampleProduct_continuous L n t).continuousOn
  refine ⟨p,hp,fun r hr => hm hr,?_⟩
  have hpos : 0 < sampleProduct L n t q := by
    unfold sampleProduct
    exact Finset.prod_pos (fun i _ => by dsimp [q]; exact_mod_cast hup (t i))
  exact lt_of_lt_of_le hpos (hm hq)

/-- Upper bounds on genome likelihood products extend to every real
balanced law by density and continuity, even if the latter is irrational. -/
theorem bound_extends_to_real (S : Genome α) (L n : ℕ) (hL : 1<L)
    (t : Fin n → Fin L → α) (b : ℝ)
    (hb : ∀ D : Genome α, (iidLikelihood D L n t:ℝ) ≤ b)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p) :
    sampleProduct L n t p ≤ b := by
  have hclosed : IsClosed {q | sampleProduct L n t q ≤ b} :=
    isClosed_le (sampleProduct_continuous L n t) continuous_const
  have hsub : Set.range (fun D : Genome α => fun e => (readMass D L e:ℝ)) ⊆
      {q | sampleProduct L n t q ≤ b} := by
    rintro _ ⟨D,rfl⟩
    change sampleProduct L n t (fun e => (readMass D L e:ℝ)) ≤ b
    unfold sampleProduct
    have hh := hb D
    unfold iidLikelihood at hh
    simpa only [Rat.cast_prod] using hh
  exact closure_minimal hsub hclosed (real_balanced_in_closure S L hL p hp)

theorem genome_product_le_real_max (L n : ℕ) (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ)
    (hm : ∀ q, RealBalancedLaw L q → sampleProduct L n t q ≤ sampleProduct L n t p)
    (D : Genome α) :
    (iidLikelihood D L n t:ℝ) ≤ sampleProduct L n t p := by
  have h := hm (fun e => (readMass D L e:ℝ))
    (realBalanced_cast L (readMass D L) (readMass_balancedLaw D L))
  unfold sampleProduct at h
  unfold iidLikelihood sampleProduct
  simpa only [Rat.cast_prod] using h

/-- The maximum over real balanced laws is the least upper bound of
the genome likelihood products. -/
theorem real_max_is_genome_supremum (S : Genome α) (L n : ℕ) (hL : 1<L)
    (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p)
    (hm : ∀ q, RealBalancedLaw L q → sampleProduct L n t q ≤ sampleProduct L n t p) :
    IsLUB (Set.range (fun D : Genome α => (iidLikelihood D L n t:ℝ)))
      (sampleProduct L n t p) := by
  constructor
  · rintro _ ⟨D,rfl⟩
    exact genome_product_le_real_max L n t p hm D
  · intro b hb
    exact bound_extends_to_real S L n hL t b (fun D => hb ⟨D,rfl⟩) p hp

def rationalSupport (L : ℕ) (q : (Fin L → α) → ℚ) : Finset (Fin L → α) :=
  Finset.univ.filter (fun e => 0<q e)

theorem rationalSupport_nonempty (L : ℕ) (q : (Fin L → α) → ℚ)
    (hq : BalancedLaw L q) : (rationalSupport L q).Nonempty := by
  classical
  by_contra! hn
  have hz : ∀ e,q e=0 := by
    intro e
    have hnp : ¬ 0<q e := by
      intro he
      have hmem : e ∈ rationalSupport L q := by simp [rationalSupport,he]
      rw [hn] at hmem
      exact Finset.notMem_empty e hmem
    exact le_antisymm (le_of_not_gt hnp) (hq.1 e)
  have hh := hq.2.1
  simp [hz] at hh

/-- Attainment is equivalent to the existence of one maximizing rational
flow with connected positive support; not all real optimizers need have
that property. -/
theorem genome_max_exists_iff_rational_connected (S : Genome α) (L n : ℕ)
    (hL : 1<L) (t : Fin n → Fin L → α) :
    (∃ G : Genome α, ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood G L n t) ↔
      ∃ q : (Fin L → α) → ℚ, BalancedLaw L q ∧
        (∀ p, RealBalancedLaw L p →
          sampleProduct L n t p ≤ sampleProduct L n t (fun e => (q e:ℝ))) ∧
        WeakConn winPrefix winSuffix (rationalSupport L q) := by
  classical
  constructor
  · rintro ⟨G,hG⟩
    refine ⟨readMass G L,readMass_balancedLaw G L,?_,?_⟩
    · intro p hp
      have hh := bound_extends_to_real S L n hL t (iidLikelihood G L n t:ℝ)
        (fun D => by exact_mod_cast hG D) p hp
      unfold iidLikelihood at hh
      unfold sampleProduct at hh ⊢
      simpa only [Rat.cast_prod] using hh
    · obtain ⟨hs,_,hc⟩ := readMass_support G L
      have heq : support (L:=L) G.len_pos G.sym = rationalSupport L (readMass G L) := by
        ext e
        rw [hs e]
        simp [rationalSupport]
      rw [← heq]
      exact hc
  · rintro ⟨q,hq,hm,hc⟩
    have hne := rationalSupport_nonempty L q hq
    obtain ⟨h0,h1,hb⟩ := hq
    obtain ⟨m,hmp,D,hD⟩ := rational_law_realized S.len_pos S.sym hL q h0 h1 hb
      (rationalSupport L q) (fun e => by simp [rationalSupport])
      hne hc
    let G : Genome α := ⟨m,hmp,D⟩
    have heq : readMass G L=q := funext hD
    refine ⟨G,fun A => ?_⟩
    have h := genome_product_le_real_max L n t (fun e => (q e:ℝ)) hm A
    unfold sampleProduct at h
    rw [← heq] at h
    have h' : (iidLikelihood A L n t:ℝ) ≤ (iidLikelihood G L n t:ℝ) := by
      unfold iidLikelihood at h ⊢
      simpa only [Rat.cast_prod] using h
    exact_mod_cast h'

/-- A complete ordered-sample statement of supremum and exact attainment. -/
theorem unrestricted_flow_supremum (S : Genome α) (L n : ℕ) (hL : 1<L)
    (t : Fin n → Fin L → α) :
    ∃ p : (Fin L → α) → ℝ, RealBalancedLaw L p ∧
      (∀ q, RealBalancedLaw L q → sampleProduct L n t q ≤ sampleProduct L n t p) ∧
      0 < sampleProduct L n t p ∧
      IsLUB (Set.range (fun D : Genome α => (iidLikelihood D L n t:ℝ)))
        (sampleProduct L n t p) := by
  obtain ⟨p,hp,hm,hpos⟩ := exists_real_max S L n hL t
  exact ⟨p,hp,hm,hpos,real_max_is_genome_supremum S L n hL t p hp hm⟩

/-- Logarithm extended by the actual zero-likelihood value minus infinity. -/
noncomputable def extendedLog (x : ℝ) : WithBot ℝ :=
  if 0<x then (Real.log x : WithBot ℝ) else ⊥

theorem extendedLog_mono : Monotone extendedLog := by
  intro x y h
  by_cases hx : 0<x
  · have hy := lt_of_lt_of_le hx h
    rw [extendedLog,ite_eq_left hx,extendedLog,ite_eq_left hy]
    exact WithBot.coe_le_coe.mpr (Real.log_le_log hx h)
  · rw [extendedLog,ite_eq_right hx]
    exact bot_le

theorem extendedLog_le_iff {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    extendedLog x ≤ extendedLog y ↔ x≤y := by
  constructor
  · intro h
    by_cases hx' : 0<x
    · by_cases hy' : 0<y
      · rw [extendedLog,ite_eq_left hx',extendedLog,ite_eq_left hy'] at h
        exact (Real.log_le_log_iff hx' hy').mp (WithBot.coe_le_coe.mp h)
      · rw [extendedLog,ite_eq_left hx',extendedLog,ite_eq_right hy'] at h
        exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (Real.log x)) h)
    · have hzero : x=0 := le_antisymm (le_of_not_gt hx') hx
      rw [hzero]
      exact hy
  · exact fun h => extendedLog_mono h

/-- A positive least upper bound is transported by the extended logarithm,
even when the score set contains zero. -/
theorem extendedLog_isLUB {A : Set ℝ} {a : ℝ}
    (ha : 0<a) (hm : IsLUB A a) :
    IsLUB (extendedLog '' A) (extendedLog a) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact extendedLog_mono (hm.1 hx)
  · intro b hb
    cases b with
    | bot =>
      have hbound : ∀ x∈A,x≤0 := by
        intro x hx
        by_contra! hpos
        have h := hb (show extendedLog x ∈ extendedLog '' A from ⟨x,hx,rfl⟩)
        rw [extendedLog,ite_eq_left hpos] at h
        exact (not_le_of_gt (WithBot.bot_lt_coe (Real.log x))) h
      exact False.elim (not_le_of_gt ha (hm.2 hbound))
    | coe b =>
      have hbound : ∀ x∈A,x≤Real.exp b := by
        intro x hx
        by_cases hpos : 0<x
        · have h := hb (show extendedLog x ∈ extendedLog '' A from ⟨x,hx,rfl⟩)
          rw [extendedLog,ite_eq_left hpos] at h
          exact (Real.log_le_iff_le_exp hpos).mp (WithBot.coe_le_coe.mp h)
        · exact le_trans (le_of_not_gt hpos) (Real.exp_pos b).le
      have hh := hm.2 hbound
      rw [extendedLog,ite_eq_left ha]
      exact WithBot.coe_le_coe.mpr ((Real.log_le_iff_le_exp ha).mpr hh)

noncomputable def flowLogScore (L n : ℕ) (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ) : WithBot ℝ :=
  extendedLog (sampleProduct L n t p)

theorem sampleProduct_nonneg (L n : ℕ) (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p) :
    0 ≤ sampleProduct L n t p :=
  Finset.prod_nonneg (fun i _ => hp.1 (t i))

/-- The extended sample-product logarithm is precisely the paper's
count-weighted objective, with a separate minus-infinity case. -/
theorem flowLogScore_eq_counts (L n : ℕ) (t : Fin n → Fin L → α)
    (p : (Fin L → α) → ℝ) (hp : RealBalancedLaw L p) :
    flowLogScore L n t p =
      if ∀ e, 0 < observedCount t e → 0 < p e then
        ((∑ e,(observedCount t e:ℝ)*Real.log (p e) : ℝ) : WithBot ℝ)
      else ⊥ := by
  classical
  unfold flowLogScore extendedLog
  by_cases h : ∀ e, 0 < observedCount t e → 0 < p e
  · have hpos : ∀ i,0<p (t i) := fun i =>
      h _ ((UnrestrictedPotentialCertificate.observed_pos_iff L n t _).mpr ⟨i,rfl⟩)
    have hh : 0<sampleProduct L n t p := Finset.prod_pos (fun i _ => hpos i)
    rw [ite_eq_left h,ite_eq_left hh]
    exact congrArg (fun x : ℝ => (x:WithBot ℝ)) (BalancedSampleAttainment.log_sample_product L n t p hpos)
  · have hz : ¬ 0<sampleProduct L n t p := by
      push Not at h
      obtain ⟨e,he,hneg⟩ := h
      obtain ⟨i,hi⟩ := (UnrestrictedPotentialCertificate.observed_pos_iff L n t e).mp he
      have heq : p (t i)=0 := by rw [hi]; exact le_antisymm hneg (hp.1 e)
      unfold sampleProduct
      rw [Finset.prod_eq_zero (Finset.mem_univ i) heq]
      exact lt_irrefl 0
    rw [ite_eq_right h,ite_eq_right hz]

/-- Exact extended-log version of the supremum theorem for ordered reads. -/
theorem unrestricted_log_supremum (S : Genome α) (L n : ℕ) (hL : 1<L)
    (t : Fin n → Fin L → α) :
    ∃ p : (Fin L → α) → ℝ, RealBalancedLaw L p ∧
      (∀ q, RealBalancedLaw L q → flowLogScore L n t q ≤ flowLogScore L n t p) ∧
      0 < sampleProduct L n t p ∧
      IsLUB (Set.range (fun D : Genome α =>
        extendedLog (iidLikelihood D L n t:ℝ))) (flowLogScore L n t p) := by
  obtain ⟨p,hp,hm,hpos,hlub⟩ := unrestricted_flow_supremum S L n hL t
  refine ⟨p,hp,fun q hq => extendedLog_mono (hm q hq),hpos,?_⟩
  have hh := extendedLog_isLUB hpos hlub
  rw [← Set.range_comp] at hh
  exact hh

theorem multinomialFactor_pos (L n : ℕ) (t : Fin n → Fin L → α) :
    0 < multinomialFactor L n t := by
  unfold multinomialFactor
  exact div_pos (by exact_mod_cast Nat.factorial_pos n)
    (Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos (observedCount t w)))

/-- Positive observation-only multinomial factors preserve all maximizers
and the supremum. -/
theorem unrestricted_multinomial_supremum (S : Genome α) (L n : ℕ) (hL : 1<L)
    (t : Fin n → Fin L → α) :
    ∃ p : (Fin L → α) → ℝ, RealBalancedLaw L p ∧
      (∀ q, RealBalancedLaw L q → sampleProduct L n t q ≤ sampleProduct L n t p) ∧
      0 < sampleProduct L n t p ∧
      IsLUB (Set.range (fun D : Genome α => (exactMultinomialLikelihood D L n t:ℝ)))
        ((multinomialFactor L n t:ℝ)*sampleProduct L n t p) := by
  obtain ⟨p,hp,hm,hpos,hlub⟩ := unrestricted_flow_supremum S L n hL t
  have hf : 0<(multinomialFactor L n t:ℝ) := by exact_mod_cast multinomialFactor_pos L n t
  refine ⟨p,hp,hm,hpos,?_,?_⟩
  · rintro _ ⟨D,rfl⟩
    have h := genome_product_le_real_max L n t p hm D
    unfold exactMultinomialLikelihood
    push_cast
    exact mul_le_mul_of_nonneg_left h hf.le
  · intro b hb
    have hbound : ∀ x∈Set.range (fun D : Genome α => (iidLikelihood D L n t:ℝ)),
        x≤b/(multinomialFactor L n t:ℝ) := by
      rintro _ ⟨D,rfl⟩
      have h := hb (show (exactMultinomialLikelihood D L n t:ℝ) ∈
        Set.range (fun D : Genome α => (exactMultinomialLikelihood D L n t:ℝ)) from ⟨D,rfl⟩)
      unfold exactMultinomialLikelihood at h
      push_cast at h
      apply (le_div_iff₀ hf).mpr
      simpa only [mul_comm] using h
    have h := (le_div_iff₀ hf).mp (hlub.2 hbound)
    simpa only [mul_comm] using h

/-- The unordered multinomial log supremum differs from the balanced
flow maximum by the logarithm of its observation-only factor. -/
theorem unrestricted_multinomial_log_supremum (S : Genome α) (L n : ℕ)
    (hL : 1<L) (t : Fin n → Fin L → α) :
    ∃ p : (Fin L → α) → ℝ, RealBalancedLaw L p ∧
      (∀ q, RealBalancedLaw L q → flowLogScore L n t q ≤ flowLogScore L n t p) ∧
      0 < sampleProduct L n t p ∧
      IsLUB (Set.range (fun D : Genome α =>
        extendedLog (exactMultinomialLikelihood D L n t:ℝ)))
        ((Real.log (multinomialFactor L n t:ℝ) + Real.log (sampleProduct L n t p) : ℝ) : WithBot ℝ) := by
  obtain ⟨p,hp,hm,hpos,hlub⟩ := unrestricted_multinomial_supremum S L n hL t
  have hf : 0<(multinomialFactor L n t:ℝ) := by exact_mod_cast multinomialFactor_pos L n t
  refine ⟨p,hp,fun q hq => extendedLog_mono (hm q hq),hpos,?_⟩
  have hh := extendedLog_isLUB (mul_pos hf hpos) hlub
  rw [extendedLog,ite_eq_left (mul_pos hf hpos),Real.log_mul hf.ne' hpos.ne'] at hh
  rw [← Set.range_comp] at hh
  exact hh

/-- Exact multinomial genome attainment iff a rational connected optimizer
of the real flow objective exists. -/
theorem multinomial_max_exists_iff_rational_connected (S : Genome α) (L n : ℕ)
    (hL : 1<L) (t : Fin n → Fin L → α) :
    (∃ G : Genome α, ∀ D : Genome α, exactMultinomialLikelihood D L n t ≤
        exactMultinomialLikelihood G L n t) ↔
      ∃ q : (Fin L → α) → ℚ, BalancedLaw L q ∧
        (∀ p, RealBalancedLaw L p →
          sampleProduct L n t p ≤ sampleProduct L n t (fun e => (q e:ℝ))) ∧
        WeakConn winPrefix winSuffix (rationalSupport L q) := by
  rw [← genome_max_exists_iff_rational_connected S L n hL t]
  have hf := multinomialFactor_pos L n t
  constructor
  · rintro ⟨G,hG⟩
    exact ⟨G,fun D => le_of_mul_le_mul_left (hG D) hf⟩
  · rintro ⟨G,hG⟩
    exact ⟨G,fun D => mul_le_mul_of_nonneg_left (hG D) hf.le⟩

#print axioms flowLogScore_eq_counts
#print axioms unrestricted_multinomial_log_supremum
#print axioms multinomial_max_exists_iff_rational_connected
#print axioms unrestricted_flow_supremum
#print axioms genome_max_exists_iff_rational_connected
end AssemblyP1.UnrestrictedFlowSupremum
