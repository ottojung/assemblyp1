import AssemblyP1.UnrestrictedRationalRealization
import AssemblyP1.DeBruijnExistence

/-! Extending unrestricted circular-genome maximality to the entire rational
normalized balanced flow space, including disconnected boundary laws. -/
namespace AssemblyP1.UnrestrictedRationalFlowMax

open SourceFaithfulIs ExactReadLikelihood OrientedRigidity PopulationReduction
open UnrestrictedRationalRealization
open scoped BigOperators Topology

variable {α : Type} [DecidableEq α] [Fintype α]

def BalancedLaw (L : ℕ) (q : (Fin L → α) → ℚ) : Prop :=
  (∀ e, 0 ≤ q e) ∧ (∑ e, q e = 1) ∧
    (∀ v : Fin (L-1) → α,
      (∑ e, if winPrefix e = v then q e else 0) =
        ∑ e, if winSuffix e = v then q e else 0)

theorem readMass_balancedLaw (S : Genome α) (L : ℕ) : BalancedLaw L (readMass S L) :=
  readMass_law S L

/-- A positive rational mixing coefficient preserves feasibility and
makes every coordinate positive when the second law is strictly positive. -/
theorem mix_balanced (L : ℕ) (p q : (Fin L → α) → ℚ)
    (hp : BalancedLaw L p) (hq : BalancedLaw L q)
    (r : ℚ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    BalancedLaw L (fun e => (1-r)*p e+r*q e) := by
  classical
  obtain ⟨hp0,hpm,hpb⟩ := hp
  obtain ⟨hq0,hqm,hqb⟩ := hq
  refine ⟨fun e => add_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (hp0 e)) (mul_nonneg hr (hq0 e)),?_,?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hpm,hqm]
    ring
  · intro v
    have hs (f : (Fin L → α) → (Fin (L-1) → α)) :
        (∑ e, if f e = v then (1-r)*p e+r*q e else 0) =
          (1-r)*(∑ e, if f e = v then p e else 0) +
            r*(∑ e, if f e = v then q e else 0) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
    rw [hs winPrefix,hs winSuffix,hpb v,hqb v]

theorem full_support_realization (S : Genome α) (L : ℕ) (hL : 1 < L)
    (q : (Fin L → α) → ℚ) (hq : BalancedLaw L q) (hpos : ∀ e, 0 < q e) :
    ∃ D : Genome α, readMass D L = q := by
  classical
  obtain ⟨hq0,hqm,hqb⟩ := hq
  have hconn : WeakConn (winPrefix (α:=α) (L:=L)) winSuffix Finset.univ := by
    intro u v _ _
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    exact reachable_to_upath winPrefix winSuffix Finset.Subset.rfl
      (DeBruijnExistence.all_edges_reachable m u v)
  obtain ⟨m,hm,D,hD⟩ := rational_law_realized S.len_pos S.sym hL q
    hq0 hqm hqb Finset.univ (fun e => by simp [hpos e])
    ⟨fun _ => S.sym ⟨0,S.len_pos⟩,Finset.mem_univ _⟩ hconn
  exact ⟨⟨m,hm,D⟩,funext hD⟩

/-- A positive law on every oriented word is obtained by normalizing the
constant-one circulation on the full overlap graph. -/
theorem exists_positive_balanced (S : Genome α) (L : ℕ) (hL : 1 < L) :
    ∃ q : (Fin L → α) → ℚ, BalancedLaw L q ∧ ∀ e, 0 < q e := by
  classical
  let _ : Nonempty α := ⟨S.sym ⟨0,S.len_pos⟩⟩
  let C := Fintype.card (Fin L → α)
  have hC : 0 < C := Fintype.card_pos
  let q : (Fin L → α) → ℚ := fun _ => 1 / C
  have hq : ∀ e, 0 < q e := fun _ => by
    dsimp [q]; positivity
  refine ⟨q,⟨fun e => (hq e).le,?_,?_⟩,hq⟩
  · simp only [q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (C:ℚ) * (1 / C) = 1
    field_simp
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    intro v
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    simp only [q,Finset.sum_const,nsmul_eq_mul]
    change ((eOut winPrefix v).card:ℚ)*(1/C) = ((eIn winSuffix v).card:ℚ)*(1/C)
    rw [DeBruijnExistence.prefix_fiber_card,DeBruijnExistence.suffix_fiber_card]

/-- A circular maximum is also maximal on all balanced rational laws.
Disconnected rational laws are approximated by positive laws obtained
by mixing with the uniform law. This argument does not assume the
boundary law itself is realizable by one circular genome. -/
theorem max_over_rational_balanced (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t)
    (q : (Fin L → α) → ℚ) (hq : BalancedLaw L q) :
    (∏ i, q (t i)) ≤ iidLikelihood S L n t := by
  classical
  obtain ⟨u,hu,huPos⟩ := exists_positive_balanced S L hL
  let F : ℝ → ℝ := fun r => ∏ i, ((1-r)*(q (t i):ℝ)+r*(u (t i):ℝ))
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hF0 : F 0 = (∏ i, q (t i) : ℚ) := by simp [F, Rat.cast_prod]
  by_contra! hn
  have hbad : (iidLikelihood S L n t : ℝ) < F 0 := by rw [hF0]; exact_mod_cast hn
  have hNear : ∀ᶠ r : ℝ in nhds 0, (iidLikelihood S L n t : ℝ) < F r :=
    (isOpen_lt continuous_const hF).mem_nhds hbad
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hNear
  let U : Set ℝ := Set.Ioo 0 (min δ 1)
  have hU : IsOpen U := isOpen_Ioo
  have hUne : U.Nonempty := ⟨min δ 1 / 2, by
    have h : 0 < min δ 1 := lt_min hδ zero_lt_one
    exact ⟨by positivity,by linarith⟩⟩
  obtain ⟨r,hr⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hU hUne
  have hr0 : 0 < r := by exact_mod_cast hr.1
  have hr1 : r < 1 := by exact_mod_cast (lt_of_lt_of_le hr.2 (min_le_right δ 1))
  have hrδ : (r : ℝ) < δ := lt_of_lt_of_le hr.2 (min_le_left δ 1)
  have hmem : (r : ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact hrδ
  have hmix := mix_balanced L q u hq hu r hr0.le hr1.le
  have hp : ∀ e, 0 < (1-r)*q e+r*u e := by
    intro e
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hq.1 e))
      (mul_pos hr0 (huPos e))
  obtain ⟨D,hD⟩ := full_support_realization S L hL _ hmix hp
  have hd := hmax D
  unfold iidLikelihood at hd
  rw [hD] at hd
  have hreal : F (r:ℝ) ≤ (iidLikelihood S L n t:ℝ) := by
    dsimp [F]
    exact_mod_cast hd
  exact (not_lt_of_ge hreal) (hball hmem)

/-- A maximum gives every observed word positive truth probability:
the uniform positive balanced law is a realizable competitor. -/
theorem observed_positive_of_max (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) :
    ∀ i, 0 < readMass S L (t i) := by
  classical
  obtain ⟨u,hu,hpos⟩ := exists_positive_balanced S L hL
  have h := max_over_rational_balanced S L n hL t hmax u hu
  have hprod : 0 < iidLikelihood S L n t :=
    lt_of_lt_of_le (Finset.prod_pos (fun i _ => hpos (t i))) h
  intro i
  have hnn := (readMass_law S L).1 (t i)
  by_contra! hi
  have hz := le_antisymm hi hnn
  unfold iidLikelihood at hprod
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at hprod
  exact (lt_irrefl 0) hprod

/-- The full one-sided relative-score condition, necessary even when a
competitor law introduces previously absent read types. -/
theorem relative_score_le_of_max (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t)
    (q : (Fin L → α) → ℚ) (hq : BalancedLaw L q) :
    ∑ i, (q (t i) : ℝ) / (readMass S L (t i) : ℝ) ≤ (n:ℝ) := by
  classical
  let p := readMass S L
  have hp := observed_positive_of_max S L n hL t hmax
  let a : Fin n → ℝ := fun i => p (t i)
  let b : Fin n → ℝ := fun i => (q (t i):ℝ)-a i
  have ha : ∀ i, 0 < a i := fun i => by dsimp [a,p]; exact_mod_cast hp i
  let F : ℝ → ℝ := fun r => ∏ i, (a i + r * b i)
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have h0 : F 0 = (iidLikelihood S L n t:ℝ) := by
    simp [F,a,p,iidLikelihood,Rat.cast_prod]
  have hrat (r : ℚ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      F r ≤ F 0 := by
    have h := max_over_rational_balanced S L n hL t hmax
      (fun e => (1-r)*p e+r*q e) (mix_balanced L p q (readMass_balancedLaw S L) hq r hr hr1)
    rw [h0]
    have hh : F r = ((∏ i : Fin n, ((1-r)*p (t i)+r*q (t i))) : ℚ) := by
      push_cast
      apply Finset.prod_congr rfl
      intro i _
      dsimp [F,a,b]
      ring
    rw [hh]
    exact_mod_cast h
  have hreal : ∀ r ∈ Set.Icc (0:ℝ) 1, F r ≤ F 0 := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h|h
    · rw [← h]
    rcases eq_or_lt_of_le hr.2 with h1|h1
    · subst r
      exact_mod_cast hrat 1 zero_le_one le_rfl
    · by_contra! hn
      let U := Set.Ioo (0:ℝ) 1 ∩ {r | F 0 < F r}
      have ho : IsOpen U := isOpen_Ioo.inter (isOpen_lt continuous_const hcont)
      obtain ⟨r',hr'⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨r,⟨⟨h,h1⟩,hn⟩⟩
      exact (not_lt_of_ge (hrat r' (by exact_mod_cast hr'.1.1.le)
        (by exact_mod_cast hr'.1.2.le))) hr'.2
  have hpos : ∀ᶠ r : ℝ in nhds 0, ∀ i, 0 < a i+r*b i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun r : ℝ => a i+r*b i) := by fun_prop
    apply (isOpen_lt continuous_const hc).mem_nhds
    simpa using ha i
  let f : ℝ → ℝ := fun r => ∑ i, Real.log (a i + r*b i)
  have hloc : IsLocalMaxOn f (Set.Icc (0:ℝ) 1) 0 := by
    change ∀ᶠ r in nhdsWithin 0 (Set.Icc (0:ℝ) 1), f r ≤ f 0
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with r hr hrmem
    have hle := hreal r hrmem
    have hFr : 0 < F r := Finset.prod_pos (fun i _ => hr i)
    have hF0 : 0 < F 0 := by
      dsimp [F]
      simpa using Finset.prod_pos (fun i _ => ha i)
    have hl := (Real.log_le_log_iff hFr hF0).mpr hle
    dsimp [F] at hl
    rw [Real.log_prod (fun i _ => ne_of_gt (hr i)),
        Real.log_prod (fun i _ => by simpa using ne_of_gt (ha i))] at hl
    exact hl
  have hd := UnrestrictedLikelihoodStationarity.affine_log_score_hasDerivAt a b ha
  have htangent : (1:ℝ) ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    simp
  have hderiv := hloc.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt htangent
  have hscore : ∑ i, b i/a i ≤ 0 := by simpa using hderiv
  have heq : (∑ i, b i/a i) = (∑ i, (q (t i):ℝ)/a i) - (n:ℝ) := by
    simp only [b,sub_div,div_self (ne_of_gt (ha _)),Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [heq] at hscore
  exact sub_nonpos.mp hscore

#print axioms observed_positive_of_max
#print axioms relative_score_le_of_max

#print axioms max_over_rational_balanced
end AssemblyP1.UnrestrictedRationalFlowMax
