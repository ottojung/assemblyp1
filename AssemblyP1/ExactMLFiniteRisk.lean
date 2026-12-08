import AssemblyP1.FiniteReadRecoveryGenome

/-!
# Elementary exact finite-sample strict-ML risk identities (#517)

The generic finite-PMF event probabilities use the same actual iid tuple
space as the existing recovery library. These lemmas do not claim an
executable exact-risk algorithm or a sharp large-deviation prefactor.
-/
namespace AssemblyP1.ExactMLFiniteRisk

open FiniteReadRecovery Finset
open scoped BigOperators Classical

variable {W : Type*} [Fintype W]

/-- The probability that every sampled word belongs to a fixed set. -/
theorem all_in_probability (p : W → ℝ) (A : W → Prop) (n : ℕ) :
    eventProb p n (fun r => ∀ i, A (r i)) =
      (∑ w : W, if A w then p w else 0) ^ n := by
  classical
  rw [← sum_tupleLikelihood (fun w => if A w then p w else 0) n]
  unfold eventProb tupleLikelihood
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : ∀ i, A (r i)
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [Fintype W] in
/-- For a true tuple of positive probability, if every nonzero competitor
mass is at least the true mass, likelihood comparison reduces to support. -/
theorem pairwise_support_iff (p q : W → ℝ) (n : ℕ) (r : Fin n → W)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hdom : ∀ w, 0 < p w → 0 < q w → p w ≤ q w)
    (hpos : 0 < tupleLikelihood p n r) :
    (tupleLikelihood p n r ≤ tupleLikelihood q n r) ↔
      ∀ i, 0 < q (r i) := by
  have hpi (i : Fin n) : 0 < p (r i) := by
    by_contra! h
    have hz : p (r i) = 0 := le_antisymm h (hp _)
    have he : tupleLikelihood p n r = 0 := by
      unfold tupleLikelihood
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  constructor
  · intro h i
    by_contra! hle
    have hz : q (r i) = 0 := le_antisymm hle (hq _)
    have he : tupleLikelihood q n r = 0 := by
      unfold tupleLikelihood
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  · intro h
    unfold tupleLikelihood
    exact Finset.prod_le_prod₀ (fun i _ => hp _) (fun i _ => hdom _ (hpi i) (h i))

/-- Exact pairwise risk, including likelihood ties, for the support-dominant
case. This includes a known-length clean truth with unit spectrum counts. -/
theorem pairwise_support_probability (p q : W → ℝ) (n : ℕ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hdom : ∀ w, 0 < p w → 0 < q w → p w ≤ q w) :
    eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) =
      (∑ w : W, if 0 < q w then p w else 0) ^ n := by
  classical
  rw [← all_in_probability p (fun w => 0 < q w) n]
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : 0 < tupleLikelihood p n r
  · simp only [pairwise_support_iff p q n r hp hq hdom h]
  · have hz : tupleLikelihood p n r = 0 :=
      le_antisymm (le_of_not_gt h) (tupleLikelihood_nonneg p n r hp)
    simp [hz]

/-- The entire strict-ML failure event agrees almost surely with the
union of competitor-support events under the same pointwise condition. -/
theorem family_support_probability (p : W → ℝ) (C : Finset (W → ℝ)) (n : ℕ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ q ∈ C, ∀ w, 0 ≤ q w)
    (hdom : ∀ q ∈ C, ∀ w, 0 < p w → 0 < q w → p w ≤ q w) :
    eventProb p n (wrongEvent p C n) =
      eventProb p n (fun r => ∃ q ∈ C, ∀ i, 0 < q (r i)) := by
  classical
  unfold eventProb
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : 0 < tupleLikelihood p n r
  · have he : wrongEvent p C n r ↔ ∃ q ∈ C, ∀ i, 0 < q (r i) := by
      unfold wrongEvent
      constructor
      · rintro ⟨q,hmem,hle⟩
        exact ⟨q,hmem,(pairwise_support_iff p q n r hp (hq q hmem) (hdom q hmem) h).mp hle⟩
      · rintro ⟨q,hmem,hs⟩
        exact ⟨q,hmem,(pairwise_support_iff p q n r hp (hq q hmem) (hdom q hmem) h).mpr hs⟩
    simp only [he]
  · have hz : tupleLikelihood p n r = 0 :=
      le_antisymm (le_of_not_gt h) (tupleLikelihood_nonneg p n r hp)
    simp [hz]

/-- Exact inclusion-exclusion identity on the actual iid event space. -/
theorem union_add_inter (p : W → ℝ) (n : ℕ) (A B : (Fin n → W) → Prop) :
    eventProb p n (fun r => A r ∨ B r) +
      eventProb p n (fun r => A r ∧ B r) =
        eventProb p n A + eventProb p n B := by
  classical
  unfold eventProb
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hA : A r <;> by_cases hB : B r <;> simp [hA,hB]

/-- Two support events have an exact closed-form union probability. -/
theorem two_support_union (p : W → ℝ) (n : ℕ) (A B : W → Prop) :
    eventProb p n (fun r => (∀ i, A (r i)) ∨ (∀ i, B (r i))) =
      (∑ w : W, if A w then p w else 0)^n +
      (∑ w : W, if B w then p w else 0)^n -
      (∑ w : W, if A w ∧ B w then p w else 0)^n := by
  classical
  have h : eventProb p n (fun r => (∀ i, A (r i)) ∨ (∀ i, B (r i))) +
      eventProb p n (fun r => ∀ i, A (r i) ∧ B (r i)) =
        eventProb p n (fun r => ∀ i, A (r i)) +
        eventProb p n (fun r => ∀ i, B (r i)) := by
    unfold eventProb
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have heq : (∀ i, A (r i) ∧ B (r i)) ↔
        ((∀ i, A (r i)) ∧ (∀ i, B (r i))) :=
      ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩, fun h i => ⟨h.1 i,h.2 i⟩⟩
    simp only [heq]
    by_cases hA : ∀ i, A (r i) <;> by_cases hB : ∀ i, B (r i) <;> simp [hA,hB]
  have hab : eventProb p n (fun r => ∀ i, A (r i) ∧ B (r i)) =
      (∑ w : W, if A w ∧ B w then p w else 0)^n := by
    convert all_in_probability p (fun w => A w ∧ B w) n using 1
    · unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : ∀ i, A (r i) ∧ B (r i) <;> simp [h]
    · congr 1
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : A w ∧ B w <;> simp [h]
  simp only [hab, all_in_probability] at h
  linarith

/-- Event probability monotonicity may ignore zero-probability tuples. -/
theorem positive_event_mono (p : W → ℝ) (n : ℕ) (A B : (Fin n → W) → Prop)
    [DecidablePred A] [DecidablePred B]
    (hp : ∀ w, 0 ≤ p w)
    (h : ∀ r, 0 < tupleLikelihood p n r → A r → B r) :
    eventProb p n A ≤ eventProb p n B := by
  classical
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hz : 0 < tupleLikelihood p n r
  · by_cases ha : A r
    · simp [ha,h r hz ha]
    · by_cases hb : B r <;> simp [ha,hb,tupleLikelihood_nonneg p n r hp]
  · have he : tupleLikelihood p n r = 0 :=
      le_antisymm (le_of_not_gt hz) (tupleLikelihood_nonneg p n r hp)
    simp [he]

/-- A directly checkable finite-sample bracket for a single competitor.
It is valid without any common-support assumption. -/
theorem favorable_support_bounds (p q : W → ℝ) (n : ℕ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w) :
    (∑ w : W, if p w ≤ q w then p w else 0)^n ≤
      eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) ∧
    eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) ≤
      (∑ w : W, if 0 < q w then p w else 0)^n := by
  classical
  rw [← all_in_probability p (fun w => p w ≤ q w) n,
    ← all_in_probability p (fun w => 0 < q w) n]
  constructor
  · apply positive_event_mono p n _ _ hp
    intro r _ h
    unfold tupleLikelihood
    exact Finset.prod_le_prod₀ (fun i _ => hp _) (fun i _ => h i)
  · apply positive_event_mono p n _ _ hp
    intro r hpos h i
    by_contra! hn
    have hz : q (r i) = 0 := le_antisymm hn (hq _)
    have he : tupleLikelihood q n r = 0 := by
      unfold tupleLikelihood
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith

/-- Pointwise rational score intervals give rigorous lower and upper
bounds for the whole iid likelihood comparison. No normalization of the
score envelopes is required. -/
theorem score_envelope_bounds (p q a b : W → ℝ) (n : ℕ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (ha : ∀ w, 0 ≤ a w) (_hb : ∀ w, 0 ≤ b w)
    (hlo : ∀ w, 0 < p w → p w * a w ≤ q w)
    (hhi : ∀ w, 0 < p w → q w ≤ p w * b w) :
    eventProb p n (fun r => 1 ≤ tupleLikelihood a n r) ≤
      eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) ∧
    eventProb p n (fun r => tupleLikelihood p n r ≤ tupleLikelihood q n r) ≤
      eventProb p n (fun r => 1 ≤ tupleLikelihood b n r) := by
  classical
  have hpi (r : Fin n → W) (hpos : 0 < tupleLikelihood p n r) (i : Fin n) :
      0 < p (r i) := by
    by_contra! h
    have hz : p (r i) = 0 := le_antisymm h (hp _)
    have he : tupleLikelihood p n r = 0 := by
      unfold tupleLikelihood
      exact Finset.prod_eq_zero (Finset.mem_univ i) hz
    linarith
  constructor
  · apply positive_event_mono p n _ _ hp
    intro r hpos hr
    have hm : (∏ i : Fin n, p (r i) * a (r i)) ≤ ∏ i : Fin n, q (r i) :=
      Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hp _) (ha _))
        (fun i _ => hlo _ (hpi r hpos i))
    rw [Finset.prod_mul_distrib] at hm
    change tupleLikelihood p n r * tupleLikelihood a n r ≤ tupleLikelihood q n r at hm
    exact (le_mul_of_one_le_right hpos.le hr).trans hm
  · apply positive_event_mono p n _ _ hp
    intro r hpos hr
    have hm : (∏ i : Fin n, q (r i)) ≤ ∏ i : Fin n, p (r i) * b (r i) :=
      Finset.prod_le_prod₀ (fun i _ => hq _) (fun i _ => hhi _ (hpi r hpos i))
    rw [Finset.prod_mul_distrib] at hm
    change tupleLikelihood q n r ≤ tupleLikelihood p n r * tupleLikelihood b n r at hm
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h hpos
    rw [mul_one] at hh
    exact (not_lt_of_ge (hr.trans hm)) hh

section Genome

open AssemblyP1.SourceFaithfulIs AssemblyP1.FiniteReadRecoveryGenome
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- The unit-spectrum condition implies the pointwise support domination
needed for the exact finite-sample formula, for actual circular genomes. -/
theorem unit_genome_dom (S D : Genome α) (L : ℕ) (hlen : D.len = S.len)
    (hunit : ∀ w : Fin L → α,
      (Finset.univ.filter (fun i : Fin S.len => S.window L i = w)).card ≤ 1)
    (w : Fin L → α) (_hp : 0 < circularReadPMF S L w)
    (hq : 0 < circularReadPMF D L w) :
    circularReadPMF S L w ≤ circularReadPMF D L w := by
  classical
  let cD := (Finset.univ.filter (fun i : Fin D.len => D.window L i = w)).card
  have hc : 0 < cD := by
    by_contra! hn
    have he : cD = 0 := Nat.eq_zero_of_le_zero hn
    rw [circularReadPMF_eq_count] at hq
    change 0 < (cD : ℝ) / (D.len : ℝ) at hq
    simp [he] at hq
  rw [circularReadPMF_eq_count, circularReadPMF_eq_count]
  have hlen' : (D.len : ℝ) = (S.len : ℝ) := by exact_mod_cast hlen
  rw [hlen']
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (hunit w).trans (Nat.succ_le_of_lt hc)

/-- Exact clean pairwise risk for a same-length circular truth with every
observed spectrum multiplicity at most one. -/
theorem unit_genome_pairwise_probability (S D : Genome α) (L n : ℕ)
    (hlen : D.len = S.len)
    (hunit : ∀ w : Fin L → α,
      (Finset.univ.filter (fun i : Fin S.len => S.window L i = w)).card ≤ 1) :
    eventProb (circularReadPMF S L) n
      (fun r => tupleLikelihood (circularReadPMF S L) n r ≤
        tupleLikelihood (circularReadPMF D L) n r) =
    (∑ w : Fin L → α, if 0 < circularReadPMF D L w then
      circularReadPMF S L w else 0)^n :=
  pairwise_support_probability _ _ n (circularReadPMF_isPmf S L).1
    (circularReadPMF_isPmf D L).1 (unit_genome_dom S D L hlen hunit)

/-- The corresponding whole-family reduction, with actual circular read laws. -/
theorem unit_genome_family_probability (S : Genome α) (C : Finset (Genome α)) (L n : ℕ)
    (hlen : ∀ D ∈ C, D.len = S.len)
    (hunit : ∀ w : Fin L → α,
      (Finset.univ.filter (fun i : Fin S.len => S.window L i = w)).card ≤ 1) :
    eventProb (circularReadPMF S L) n
      (wrongEvent (circularReadPMF S L) (readLawFamily C L) n) =
    eventProb (circularReadPMF S L) n
      (fun r => ∃ q ∈ readLawFamily C L, ∀ i, 0 < q (r i)) := by
  apply family_support_probability _ _ _ (circularReadPMF_isPmf S L).1
    (fun q hq => (readLawFamily_all_pmf C L q hq).1)
  intro q hq
  change q ∈ C.image (fun D => circularReadPMF D L) at hq
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hq
  exact unit_genome_dom S D L (hlen D hD) hunit

end Genome

#print axioms all_in_probability
#print axioms pairwise_support_probability
#print axioms family_support_probability
#print axioms two_support_union
#print axioms favorable_support_bounds
#print axioms score_envelope_bounds
#print axioms unit_genome_pairwise_probability
#print axioms unit_genome_family_probability

end AssemblyP1.ExactMLFiniteRisk
