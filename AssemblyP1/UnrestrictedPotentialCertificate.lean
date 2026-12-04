import AssemblyP1.UnrestrictedRationalFlowMax
import AssemblyP1.RationalDifferenceConstraints

/-! Exact unrestricted likelihood maximality iff a rational vertex
potential certificate exists. This proves the mathematical equivalence,
not a formal complexity bound for Bellman--Ford. -/
namespace AssemblyP1.UnrestrictedPotentialCertificate
open SourceFaithfulIs ExactReadLikelihood OrientedRigidity
open UnrestrictedRationalRealization UnrestrictedRationalFlowMax
open RationalDifferenceConstraints UnrestrictedLikelihoodStationarity
open scoped BigOperators

variable {α : Type} [DecidableEq α] [Fintype α]

def edgeCost (S : Genome α) (L n : ℕ) (t : Fin n → Fin L → α)
    (e : Fin L → α) : ℚ :=
  (n:ℚ) - (observedCount t e:ℚ)/readMass S L e

theorem score_sum (L n : ℕ) (t : Fin n → Fin L → α)
    (p q : (Fin L → α) → ℚ) :
    (∑ i, q (t i)/p (t i)) =
      ∑ e, q e * ((observedCount t e:ℚ)/p e) := by
  classical
  calc
    _ = ∑ i, ∑ e, if t i=e then q e/p e else 0 := by simp
    _ = ∑ e, ∑ i, if t i=e then q e/p e else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      unfold observedCount
      push_cast
      rw [Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> ring

/-- Nonnegative mean cost of every rational balanced law follows from
unrestricted maximality. -/
theorem mean_cost_nonneg (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t)
    (q : (Fin L → α) → ℚ) (hq : BalancedLaw L q) :
    0 ≤ ∑ e, q e * edgeCost S L n t e := by
  have hh := relative_score_le_of_max S L n hL t hmax q hq
  have hr : (∑ i, q (t i)/readMass S L (t i)) ≤ (n:ℚ) := by exact_mod_cast hh
  rw [score_sum L n t] at hr
  unfold edgeCost
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,hq.2.1,one_mul]
  exact sub_nonneg.mpr hr

/-- Every closed walk yields a balanced count vector. If it is nonzero,
normalization gives a rational balanced probability law. -/
theorem closed_walk_nonnegative (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t)
    (N : ℕ) (z : (Fin L → α) → ℤ)
    (hz : ∀ e, (z e:ℚ) = N*edgeCost S L n t e)
    (v : Fin (L-1) → α) (k : ℤ)
    (hw : WeightWalk winPrefix winSuffix z v v k) : 0 ≤ k := by
  classical
  obtain ⟨c,hc,hdiv⟩ := walk_counts winPrefix winSuffix z hw
  let C := ∑ e, c e
  by_cases hC : C=0
  · have hc0 : ∀ e, c e=0 := by
      intro e
      have he : c e ≤ C := Finset.single_le_sum (fun a _ => Nat.zero_le (c a)) (Finset.mem_univ e)
      omega
    simp [hc0] at hc
    omega
  have hCpos : 0 < C := Nat.pos_of_ne_zero hC
  have hCQ : (C:ℚ) ≠ 0 := by exact_mod_cast hC
  let q : (Fin L → α) → ℚ := fun e => (c e:ℚ)/C
  have hbalInt (x : Fin (L-1) → α) :
      (∑ e, if winPrefix e=x then (c e:ℤ) else 0) =
        ∑ e, if winSuffix e=x then (c e:ℤ) else 0 := by
    have hh := hdiv x
    simp only [sub_self,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero] at hh
    exact sub_eq_zero.mp hh
  have hq : BalancedLaw L q := by
    refine ⟨fun e => by dsimp [q]; positivity,?_,?_⟩
    · dsimp [q]
      rw [← Finset.sum_div]
      change (∑ e, (c e:ℚ))/C = 1
      have hsum : (∑ e, (c e:ℚ)) = C := by exact_mod_cast rfl
      rw [hsum, div_self hCQ]
    · intro x
      have hh : (∑ e, if winPrefix e=x then (c e:ℚ) else 0) =
          ∑ e, if winSuffix e=x then (c e:ℚ) else 0 := by exact_mod_cast hbalInt x
      dsimp [q]
      rw [← Finset.sum_filter, ← Finset.sum_filter] at hh ⊢
      rw [← Finset.sum_div,← Finset.sum_div,hh]
  have hmean := mean_cost_nonneg S L n hL t hmax q hq
  have hk : (0:ℚ) ≤ (k:ℚ) := by
    calc
      0 ≤ (N:ℚ)*(C:ℚ)*(∑ e, q e*edgeCost S L n t e) :=
        mul_nonneg (by positivity) hmean
      _ = ∑ e, (c e:ℚ)*(z e:ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [hz]
        dsimp [q]
        field_simp
      _ = k := by exact_mod_cast hc
  exact_mod_cast hk

/-- A rational potential exists which satisfies every edge inequality,
including edges outside the support. -/
theorem exists_potential_le (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) :
    ∃ φ : (Fin (L-1) → α) → ℚ,
      ∀ e, φ (winSuffix e)-φ (winPrefix e) ≤ edgeCost S L n t e := by
  classical
  obtain ⟨N,hN,z,hz⟩ := clear_signed (edgeCost S L n t)
  have hconn (u v : Fin (L-1) → α) :
      ∃ k, WeightWalk winPrefix winSuffix z u v k := by
    apply walk_of_reachable
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    exact DeBruijnExistence.all_edges_reachable m u v
  obtain ⟨φ,hφ⟩ := integer_potential winPrefix winSuffix z
    (fun _ => S.sym ⟨0,S.len_pos⟩) hconn
    (closed_walk_nonnegative S L n hL t hmax N z hz)
  refine ⟨fun v => (φ v:ℚ)/N,?_⟩
  intro e
  rw [← sub_div]
  apply (div_le_iff₀ (by exact_mod_cast hN : (0:ℚ)<N)).mpr
  rw [mul_comm,← hz]
  exact_mod_cast hφ e

/-- The mean cost under the truth is zero when all observed coordinates
have positive truth mass. -/
theorem truth_mean_cost_zero (S : Genome α) (L n : ℕ)
    (t : Fin n → Fin L → α) (hp : ∀ i, 0 < readMass S L (t i)) :
    (∑ e, readMass S L e*edgeCost S L n t e) = 0 := by
  classical
  have hsum := (score_sum L n t (readMass S L) (readMass S L)).symm
  have hh : (∑ i, readMass S L (t i)/readMass S L (t i)) = (n:ℚ) := by
    simp [div_self (ne_of_gt (hp _))]
  rw [hh] at hsum
  unfold edgeCost
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,(readMass_law S L).2.1,one_mul,hsum,sub_self]

/-- The complete necessary rational-potential certificate. The equality
on positive-support edges follows from zero mean slack. -/
theorem potential_certificate_of_max (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α)
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) :
    (∀ i, 0 < readMass S L (t i)) ∧
    ∃ φ : (Fin (L-1) → α) → ℚ, ∀ e,
      φ (winSuffix e)-φ (winPrefix e) ≤ edgeCost S L n t e ∧
      (0 < readMass S L e → φ (winSuffix e)-φ (winPrefix e) = edgeCost S L n t e) := by
  classical
  have hp := observed_positive_of_max S L n hL t hmax
  obtain ⟨φ,hφ⟩ := exists_potential_le S L n hL t hmax
  refine ⟨hp,φ,fun e => ⟨hφ e,?_⟩⟩
  intro he
  have hbal : ∀ v, (∑ e, if winPrefix e=v then (readMass S L e:ℝ) else 0) =
      ∑ e, if winSuffix e=v then (readMass S L e:ℝ) else 0 := by
    intro v
    have hb := (readMass_law S L).2.2 v
    rw [← Finset.sum_filter, ← Finset.sum_filter] at hb ⊢
    exact_mod_cast hb
  have hcancelR := balanced_potential_cancellation winPrefix winSuffix
    (fun e => (readMass S L e:ℝ)) (fun v => (φ v:ℝ)) hbal
  have hcancel : (∑ e, readMass S L e*(φ (winSuffix e)-φ (winPrefix e))) = 0 := by
    exact_mod_cast hcancelR
  let slack := fun e => readMass S L e*(edgeCost S L n t e-(φ (winSuffix e)-φ (winPrefix e)))
  have hslack : ∀ e, 0 ≤ slack e := fun e => mul_nonneg ((readMass_law S L).1 e) (sub_nonneg.mpr (hφ e))
  have htotal : (∑ e, slack e)=0 := by
    dsimp [slack]
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    simp_rw [mul_sub,Finset.sum_sub_distrib] at hcancel
    rw [truth_mean_cost_zero S L n t hp,hcancel,sub_self]
  have hle := Finset.single_le_sum (f:=slack) (fun e _ => hslack e) (Finset.mem_univ e)
  rw [htotal] at hle
  have hzero : slack e=0 := le_antisymm hle (hslack e)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (ne_of_gt he))).symm

/-- Exact equivalence in the oriented iid circular-genome model, with
no length bound and rational potentials on the entire overlap graph. -/
theorem unrestricted_max_iff_potential (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α) :
    (∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) ↔
      (∀ i, 0 < readMass S L (t i)) ∧
      ∃ φ : (Fin (L-1) → α) → ℚ, ∀ e,
        φ (winSuffix e)-φ (winPrefix e) ≤ edgeCost S L n t e ∧
        (0 < readMass S L e → φ (winSuffix e)-φ (winPrefix e) = edgeCost S L n t e) := by
  classical
  constructor
  · exact potential_certificate_of_max S L n hL t
  · rintro ⟨hp,φ,hφ⟩ D
    have ⟨hq,hm,hb⟩ := readMass_law D L
    have hpR : ∀ i, 0 < (readMass S L (t i):ℝ) := by intro i; exact_mod_cast hp i
    have hqR : ∀ e, 0 ≤ (readMass D L e:ℝ) := by intro e; exact_mod_cast hq e
    have hmR : (∑ e, (readMass D L e:ℝ))=1 := by exact_mod_cast hm
    have hbR : ∀ v, (∑ e, if winPrefix e=v then (readMass D L e:ℝ) else 0) =
        ∑ e, if winSuffix e=v then (readMass D L e:ℝ) else 0 := by
      intro v
      have hv := hb v
      rw [← Finset.sum_filter, ← Finset.sum_filter] at hv ⊢
      exact_mod_cast hv
    have hc : ∀ e, (∑ i, if t i=e then (1:ℝ) else 0)/(readMass S L e:ℝ) ≤
        (Fintype.card (Fin n):ℝ)-((φ (winSuffix e):ℝ)-(φ (winPrefix e):ℝ)) := by
      intro e
      have hh := (hφ e).1
      unfold edgeCost at hh
      have hq' : (observedCount t e:ℚ)/readMass S L e ≤
          (n:ℚ)-(φ (winSuffix e)-φ (winPrefix e)) := by linarith
      have hr : (observedCount t e:ℝ)/(readMass S L e:ℝ) ≤
          (n:ℝ)-((φ (winSuffix e):ℝ)-(φ (winPrefix e):ℝ)) := by exact_mod_cast hq'
      unfold observedCount at hr
      push_cast at hr
      simpa using hr
    have hh := product_le_of_potential_certificate winPrefix winSuffix
      (fun e => (readMass S L e:ℝ)) (fun e => (readMass D L e:ℝ)) t
      (fun v => (φ v:ℝ)) hpR hqR hmR hbR hc
    unfold iidLikelihood
    exact_mod_cast hh

omit [Fintype α] in
theorem observed_pos_iff (L n : ℕ) (t : Fin n → Fin L → α)
    (e : Fin L → α) : 0 < observedCount t e ↔ ∃ i, t i=e := by
  classical
  unfold observedCount
  constructor
  · intro h
    by_contra! hn
    simp [hn] at h
  · rintro ⟨i,hi⟩
    have hle : (if t i=e then (1:ℕ) else 0) ≤ ∑ j, if t j=e then (1:ℕ) else 0 :=
      Finset.single_le_sum (f:=fun j => if t j=e then (1:ℕ) else 0) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [ite_eq_left hi] at hle
    exact hle

/-- The paper's exact multinomial criterion, with separate support and
absent-edge constraints. -/
theorem exact_multinomial_max_iff_potential (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α) :
    (∀ D : Genome α, exactMultinomialLikelihood D L n t ≤ exactMultinomialLikelihood S L n t) ↔
      (∀ e, 0 < observedCount t e → 0 < readMass S L e) ∧
      ∃ φ : (Fin (L-1) → α) → ℚ,
        (∀ e, 0 < readMass S L e → φ (winSuffix e)-φ (winPrefix e) = edgeCost S L n t e) ∧
        (∀ e, readMass S L e=0 → φ (winSuffix e)-φ (winPrefix e) ≤ (n:ℚ)) := by
  classical
  have hf : 0 < multinomialFactor L n t := by
    unfold multinomialFactor
    exact div_pos (by exact_mod_cast Nat.factorial_pos n)
      (Finset.prod_pos (fun w _ => by exact_mod_cast Nat.factorial_pos (observedCount t w)))
  have hi : (∀ D : Genome α, exactMultinomialLikelihood D L n t ≤ exactMultinomialLikelihood S L n t) ↔
      (∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t) := by
    constructor <;> intro h D
    · exact le_of_mul_le_mul_left (h D) hf
    · exact mul_le_mul_of_nonneg_left (h D) (le_of_lt hf)
  rw [hi,unrestricted_max_iff_potential S L n hL t]
  constructor
  · rintro ⟨hp,φ,hφ⟩
    refine ⟨?_,φ,fun e he => (hφ e).2 he,fun e he => ?_⟩
    · intro e he
      obtain ⟨i,hi⟩ := (observed_pos_iff L n t e).mp he
      exact hi ▸ hp i
    · simpa [edgeCost,he] using (hφ e).1
  · rintro ⟨hp,φ,hpos,hzero⟩
    refine ⟨?_,φ,fun e => ⟨?_,hpos e⟩⟩
    · intro i
      exact hp _ ((observed_pos_iff L n t _).mpr ⟨i,rfl⟩)
    · by_cases he : 0 < readMass S L e
      · exact le_of_eq (hpos e he)
      · have hz : readMass S L e = 0 := le_antisymm (le_of_not_gt he) ((readMass_law S L).1 e)
        simpa [edgeCost,hz] using hzero e hz

#print axioms unrestricted_max_iff_potential
#print axioms exact_multinomial_max_iff_potential
end AssemblyP1.UnrestrictedPotentialCertificate
