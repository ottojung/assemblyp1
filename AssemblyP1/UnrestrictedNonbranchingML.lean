import AssemblyP1.NonbranchingSupportCycle
import AssemblyP1.FiniteCategoricalHoeffding
import AssemblyP1.UnrestrictedRationalRealization

/-! The nonbranching side of the unrestricted ML dichotomy:
the cycle's empirical potentials certify global ML maximality with high
probability. The entire ambient overlap graph is allowed. -/
namespace AssemblyP1.UnrestrictedNonbranchingML

open NonbranchingSupportCycle FiniteReadRecovery FiniteCategoricalHoeffding
open UnrestrictedLikelihoodStationarity
open scoped BigOperators Classical
open Finset

variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
variable {tail head : E → V} {supp : Finset E} {p : E → ℝ}

noncomputable def index (C : Presentation tail head supp p) (e : E) : ℕ :=
  if he : e ∈ supp then (C.edge.symm ⟨e,he⟩).val else supp.card

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem index_edge (C : Presentation tail head supp p) (i : Fin supp.card) :
    index C (C.edge i).val = i.val := by
  simp [index, (C.edge i).property]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem index_lt (C : Presentation tail head supp p) {e : E} (he : e ∈ supp) :
    index C e < supp.card := by
  simp [index, he]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem index_eq_iff (C : Presentation tail head supp p) (e : E) (i : Fin supp.card) :
    index C e = i.val ↔ e = (C.edge i).val := by
  constructor
  · intro h
    by_cases he : e ∈ supp
    · have hi : C.edge.symm ⟨e,he⟩ = i := by
        apply Fin.ext
        simpa [index, he] using h
      exact congrArg Subtype.val ((C.edge.apply_symm_apply ⟨e,he⟩).symm.trans
        (congrArg C.edge hi))
    · simp [index, he] at h
      omega
  · rintro rfl
    exact index_edge C i

noncomputable def arc (C : Presentation tail head supp p) (a b : ℕ) (e : E) : ℝ :=
  if a ≤ index C e ∧ index C e < b then 1 else 0

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem arc_bounds (C : Presentation tail head supp p) (a b : ℕ) (e : E) :
    0 ≤ arc C a b e ∧ arc C a b e ≤ 1 := by
  unfold arc
  split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
/-- The exact mass of an interval of cycle edges under the uniform law. -/
theorem arc_mass (C : Presentation tail head supp p)
    (hp : ∀ e, 0 ≤ p e) (hs : ∀ e, e ∈ supp ↔ 0 < p e)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ supp.card) :
    ∑ e, p e * arc C a b e = ((b : ℝ) - a) / supp.card := by
  classical
  have hrestrict : (∑ e ∈ supp, p e * arc C a b e) =
      ∑ e, p e * arc C a b e := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hz : p e = 0 := le_antisymm (le_of_not_gt (fun h => he ((hs e).mpr h))) (hp e)
    rw [hz, zero_mul]
  have henum : (∑ i : Fin supp.card, p (C.edge i).val * arc C a b (C.edge i).val) =
      ∑ e ∈ supp, p e * arc C a b e := by
    rw [C.edge.sum_comp (fun e : supp => p e.val * arc C a b e.val)]
    exact Finset.sum_attach supp (fun e => p e * arc C a b e)
  have hcard : (Finset.univ.filter (fun i : Fin supp.card => a ≤ i.val ∧ i.val < b)).card = b-a := by
    rw [← Nat.card_Ico a b]
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hj'.2 hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  rw [← hrestrict, ← henum]
  simp_rw [C.uniform _ (C.edge _).property, arc, index_edge]
  rw [← Finset.mul_sum]
  rw [Finset.sum_boole, hcard, Nat.cast_sub hab]
  ring

noncomputable def potential (C : Presentation tail head supp p)
    {n : ℕ} (r : Fin n → E) (k : ℕ) : ℝ :=
  (n : ℝ) * k - (supp.card : ℝ) * ∑ i, (if index C (r i) < k then (1 : ℝ) else 0)

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem potential_zero (C : Presentation tail head supp p) {n : ℕ} (r : Fin n → E) :
    potential C r 0 = 0 := by simp [potential]

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem potential_diff (C : Presentation tail head supp p) {n : ℕ} (r : Fin n → E)
    (a b : ℕ) (hab : a ≤ b) :
    potential C r b - potential C r a =
      (n : ℝ) * ((b : ℝ)-a) - (supp.card : ℝ) * ∑ i, arc C a b (r i) := by
  unfold potential
  have hsum :
      (∑ i, (if index C (r i) < b then (1 : ℝ) else 0)) -
      (∑ i, (if index C (r i) < a then (1 : ℝ) else 0)) =
      ∑ i, arc C a b (r i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold arc
    by_cases ha : index C (r i) < a
    · have hb : index C (r i) < b := lt_of_lt_of_le ha hab
      simp [ha, hb, Nat.not_le_of_lt ha]
    · have ha' : a ≤ index C (r i) := Nat.le_of_not_gt ha
      simp [ha, ha']
  rw [← hsum]
  ring

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem potential_end (C : Presentation tail head supp p) {n : ℕ} (r : Fin n → E)
    (hr : ∀ i, r i ∈ supp) : potential C r supp.card = 0 := by
  have hi : ∀ i, index C (r i) < supp.card := fun i => index_lt C (hr i)
  simp [potential, hi, mul_comm]

omit [Fintype E] [Fintype V] [DecidableEq V] in
/-- A forward step in the full support cycle has the required empirical
score difference, with the final step wrapping back to zero. -/
theorem potential_step (C : Presentation tail head supp p) {n : ℕ} (r : Fin n → E)
    (hr : ∀ i, r i ∈ supp) (i : Fin supp.card) :
    potential C r ((i.val+1)%supp.card) - potential C r i.val =
      (n : ℝ) - (supp.card : ℝ) *
        ∑ j, if r j = (C.edge i).val then (1 : ℝ) else 0 := by
  have hd := potential_diff C r i.val (i.val+1) (by omega)
  have hsum : (∑ j, arc C i.val (i.val+1) (r j)) =
      ∑ j, if r j = (C.edge i).val then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    unfold arc
    have h : (i.val ≤ index C (r j) ∧ index C (r j) < i.val+1) ↔
        r j = (C.edge i).val := by
      rw [← index_eq_iff C (r j) i]
      omega
    rw [if_congr h rfl rfl]
  rw [hsum] at hd
  push_cast at hd
  have hcast : ((i.val : ℝ) + 1 - (i.val : ℝ)) = 1 := by ring
  rw [hcast, mul_one] at hd
  by_cases hlt : i.val+1 < supp.card
  · simpa [Nat.mod_eq_of_lt hlt] using hd
  · have heq : i.val+1 = supp.card := by omega
    rw [heq, potential_end C r hr] at hd
    simpa [heq, potential_zero] using hd

/-- Extend the cycle potential to all ambient graph vertices. Off-support
vertices receive the value at index zero; no new restriction on the
candidate's support is introduced. -/
noncomputable def vertexPotential (C : Presentation tail head supp p)
    {n : ℕ} (r : Fin n → E) (v : V) : ℝ :=
  if h : ∃ i : Fin supp.card, tail (C.edge i).val = v
  then potential C r (Classical.choose h).val else 0

omit [Fintype E] [Fintype V] in
theorem vertexPotential_on_cycle (C : Presentation tail head supp p)
    {n : ℕ} (r : Fin n → E) (i : Fin supp.card) :
    vertexPotential C r (tail (C.edge i).val) = potential C r i.val := by
  unfold vertexPotential
  have h : ∃ j : Fin supp.card, tail (C.edge j).val = tail (C.edge i).val := ⟨i,rfl⟩
  rw [dite_eq_left h]
  rw [C.tail_injective (Classical.choose_spec h)]

omit [Fintype E] [Fintype V] in
theorem vertexPotential_in_range (C : Presentation tail head supp p)
    {n : ℕ} (r : Fin n → E) (v : V) :
    ∃ i : Fin supp.card, vertexPotential C r v = potential C r i.val := by
  by_cases h : ∃ i : Fin supp.card, tail (C.edge i).val = v
  · obtain ⟨i, rfl⟩ := h
    exact ⟨i, vertexPotential_on_cycle C r i⟩
  · refine ⟨⟨0,C.positive⟩, ?_⟩
    simp [vertexPotential, h, potential_zero]

/-- On the good-potential event every normalized balanced law has
likelihood no greater than the truth. This certifies competitors even
when they introduce previously unobserved edges. -/
theorem maximal_of_potential_range (C : Presentation tail head supp p)
    (hs : ∀ e, e ∈ supp ↔ 0 < p e) {n : ℕ} (r : Fin n → E)
    (_hn : 0 < n) (hr : ∀ i, r i ∈ supp)
    (hgood : ∀ i j : Fin supp.card, i ≠ j →
      potential C r j.val - potential C r i.val < (n : ℝ))
    (q : E → ℝ) (hq : IsPmf q)
    (hbal : ∀ v, (∑ e, if tail e = v then q e else 0) =
      ∑ e, if head e = v then q e else 0) :
    tupleLikelihood q n r ≤ tupleLikelihood p n r := by
  apply product_le_of_potential_certificate tail head p q r (vertexPotential C r)
    (fun i => (hs _).mp (hr i)) hq.1 hq.2 hbal
  intro e
  rw [Fintype.card_fin]
  by_cases he : e ∈ supp
  · let i := C.edge.symm ⟨e,he⟩
    have heq : (C.edge i).val = e := congrArg Subtype.val (C.edge.apply_symm_apply ⟨e,he⟩)
    rw [← heq, C.next_eq i, vertexPotential_on_cycle, vertexPotential_on_cycle,
      potential_step C r hr i, C.uniform _ (C.edge i).property]
    have hpos : (0 : ℝ) < supp.card := by exact_mod_cast C.positive
    field_simp
    ring_nf
    linarith
  · have hsum : (∑ i, if r i = e then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hne : r i ≠ e := fun h => he (h ▸ hr i)
      simp [hne]
    rw [hsum, zero_div]
    obtain ⟨i,hi⟩ := vertexPotential_in_range C r (tail e)
    obtain ⟨j,hj⟩ := vertexPotential_in_range C r (head e)
    rw [hi,hj]
    by_cases hij : i = j
    · subst j
      simp
    · linarith [hgood i j hij]

omit [DecidableEq E] in
/-- Event monotonicity in the exact finite iid probability model. -/
theorem prob_mono (p : E → ℝ) (hp : IsPmf p) (n : ℕ)
    (A B : (Fin n → E) → Prop) (h : ∀ r, A r → B r) :
    eventProb p n A ≤ eventProb p n B := by
  classical
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases ha : A r
  · simp [ha, h r ha]
  · by_cases hb : B r
    · simp [ha, hb, tupleLikelihood_nonneg p n r hp.1]
    · simp [ha,hb]

omit [DecidableEq E] in
/-- A union bound for arbitrary finite families of sample events. -/
theorem prob_union_le_sum {J : Type*} (p : E → ℝ) (hp : IsPmf p) (n : ℕ)
    (A : Finset J) (B : J → (Fin n → E) → Prop) :
    eventProb p n (fun r => ∃ j ∈ A, B j r) ≤
      ∑ j ∈ A, eventProb p n (B j) := by
  classical
  unfold eventProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  have hnon : ∀ j ∈ A, 0 ≤ (if B j r then tupleLikelihood p n r else 0) := by
    intro j _
    split_ifs
    · exact tupleLikelihood_nonneg p n r hp.1
    · rfl
  by_cases h : ∃ j ∈ A, B j r
  · obtain ⟨j,hj,hjr⟩ := h
    have hle := Finset.single_le_sum hnon hj
    simpa [hjr, show ∃ k ∈ A, B k r from ⟨j,hj,hjr⟩] using hle
  · simp [h, Finset.sum_nonneg hnon]

omit [Fintype V] [DecidableEq V] in
/-- Each ordered pair of cycle potentials violates the strict range
condition with probability at most exp(-2 n / m²). -/
theorem pair_potential_tail (C : Presentation tail head supp p)
    (hp : IsPmf p) (hs : ∀ e, e ∈ supp ↔ 0 < p e)
    (n : ℕ) (i j : Fin supp.card) (_hij : i ≠ j) :
    eventProb p n (fun r => (n : ℝ) ≤ potential C r j.val - potential C r i.val)
      ≤ Real.exp (-2 * (n : ℝ) / (supp.card : ℝ)^2) := by
  classical
  let m : ℝ := supp.card
  have hm : 0 < m := by dsimp [m]; exact_mod_cast C.positive
  have ordered (a b : Fin supp.card) (hab : a.val ≤ b.val) :
      (eventProb p n (fun r => (n : ℝ) ≤ potential C r b.val - potential C r a.val)
        ≤ Real.exp (-2 * (n : ℝ) / m^2)) ∧
      (eventProb p n (fun r => (n : ℝ) ≤ potential C r a.val - potential C r b.val)
        ≤ Real.exp (-2 * (n : ℝ) / m^2)) := by
    let μ := ((b.val : ℝ)-a.val) / m
    let X : E → ℝ := fun e => arc C a.val b.val e - μ
    let Y : E → ℝ := fun e => μ - arc C a.val b.val e
    have hX : ∀ e, -μ ≤ X e ∧ X e ≤ -μ + 1 := by
      intro e
      have h := arc_bounds C a.val b.val e
      dsimp [X]
      constructor <;> linarith [h.1,h.2]
    have hY : ∀ e, μ-1 ≤ Y e ∧ Y e ≤ (μ-1)+1 := by
      intro e
      have h := arc_bounds C a.val b.val e
      dsimp [Y]
      constructor <;> linarith [h.1,h.2]
    have hmass := arc_mass C hp.1 hs a.val b.val hab (Nat.le_of_lt b.isLt)
    have hXmean : ∑ e, p e * X e = 0 := by
      simp only [X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hp.2, one_mul, hmass]
      simp [μ, m]
    have hYmean : ∑ e, p e * Y e = 0 := by
      simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hp.2, one_mul, hmass]
      simp [μ, m]
    have hdiffX (r : Fin n → E) :
        potential C r a.val - potential C r b.val = m * ∑ k, X (r k) := by
      have hd := potential_diff C r a.val b.val hab
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hμ : m * μ = (b.val : ℝ)-a.val := by
        dsimp [μ]
        rw [mul_comm, div_mul_cancel₀ _ hm.ne']
      calc
        _ = m * (∑ k, arc C a.val b.val (r k)) -
            (n : ℝ) * ((b.val : ℝ)-a.val) := by dsimp [m] at *; linarith
        _ = _ := by rw [← hμ]; ring
    have hdiffY (r : Fin n → E) :
        potential C r b.val - potential C r a.val = m * ∑ k, Y (r k) := by
      have hd := potential_diff C r a.val b.val hab
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hμ : m * μ = (b.val : ℝ)-a.val := by
        dsimp [μ]
        rw [mul_comm, div_mul_cancel₀ _ hm.ne']
      calc
        _ = (n : ℝ) * ((b.val : ℝ)-a.val) -
            m * (∑ k, arc C a.val b.val (r k)) := hd
        _ = _ := by rw [← hμ]; ring
    have hboundX := eventProb_sum_ge p X hp (-μ) hX hXmean n (1/m) (by positivity)
    have hboundY := eventProb_sum_ge p Y hp (μ-1) hY hYmean n (1/m) (by positivity)
    have hexp : -2 * (n : ℝ) * (1/m)^2 = -2 * (n : ℝ) / m^2 := by ring
    rw [hexp] at hboundX hboundY
    constructor
    · apply le_trans (prob_mono p hp n _ _ (fun r hr => ?_)) hboundY
      rw [hdiffY r] at hr
      rw [show (n : ℝ) * (1/m) = n/m by ring]
      apply (div_le_iff₀ hm).mpr
      simpa [mul_comm] using hr
    · apply le_trans (prob_mono p hp n _ _ (fun r hr => ?_)) hboundX
      rw [hdiffX r] at hr
      rw [show (n : ℝ) * (1/m) = n/m by ring]
      apply (div_le_iff₀ hm).mpr
      simpa [mul_comm] using hr
  by_cases hle : i.val ≤ j.val
  · exact (ordered i j hle).1
  · exact (ordered j i (by omega)).2

/-- Any normalized nonnegative balanced law is a candidate. -/
def MaximalBalanced (tail head : E → V) (p : E → ℝ) (n : ℕ) (r : Fin n → E) : Prop :=
  ∀ q : E → ℝ, IsPmf q →
    (∀ v, (∑ e, if tail e = v then q e else 0) =
      ∑ e, if head e = v then q e else 0) →
    tupleLikelihood q n r ≤ tupleLikelihood p n r

/-- The nonbranching success estimate over *all* normalized balanced
laws. Off-support vertices and edges are allowed in the competitors. -/
theorem nonbranching_balanced_success (C : Presentation tail head supp p)
    (hp : IsPmf p) (hs : ∀ e, e ∈ supp ↔ 0 < p e) (n : ℕ) :
    1 - (supp.card : ℝ) * ((supp.card : ℝ)-1) *
        Real.exp (-2 * (n : ℝ) / (supp.card : ℝ)^2)
      ≤ eventProb p n (MaximalBalanced tail head p n) := by
  classical
  let A := (Finset.univ : Finset (Fin supp.card)).offDiag
  let B : (Fin supp.card × Fin supp.card) → (Fin n → E) → Prop :=
    fun ij r => (n : ℝ) ≤ potential C r ij.2.val - potential C r ij.1.val
  let Bad : (Fin n → E) → Prop := fun r => ∃ ij ∈ A, B ij r
  let R := Real.exp (-2 * (n : ℝ) / (supp.card : ℝ)^2)
  have hA : (A.card : ℝ) = (supp.card : ℝ) * ((supp.card : ℝ)-1) := by
    dsimp [A]
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub]
    · push_cast; ring
    · exact Nat.le_mul_of_pos_right _ C.positive
  have hbad : eventProb p n Bad ≤ (supp.card : ℝ) * ((supp.card : ℝ)-1) * R := by
    calc
      _ ≤ ∑ ij ∈ A, eventProb p n (B ij) := prob_union_le_sum p hp n A B
      _ ≤ ∑ _ij ∈ A, R := by
        apply Finset.sum_le_sum
        intro ij hij
        exact pair_potential_tail C hp hs n ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, hA]
  have hpoint (r : Fin n → E) :
      tupleLikelihood p n r ≤
        (if MaximalBalanced tail head p n r then tupleLikelihood p n r else 0) +
        (if Bad r then tupleLikelihood p n r else 0) := by
    have hnn := tupleLikelihood_nonneg p n r hp.1
    by_cases hz : ∀ i, r i ∈ supp
    · by_cases hb : Bad r
      · simp only [hb, ite_true]
        split_ifs <;> linarith
      · have hmax : MaximalBalanced tail head p n r := by
          intro q hq hbal
          by_cases hn : n = 0
          · subst n
            simp [tupleLikelihood]
          · apply maximal_of_potential_range C hs r (Nat.pos_of_ne_zero hn) hz _ q hq hbal
            intro i j hij
            by_contra! hbad'
            apply hb
            exact ⟨(i,j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,hij⟩, hbad'⟩
        simp [hmax,hb]
    · push Not at hz
      obtain ⟨i,hi⟩ := hz
      have hp0 : p (r i) = 0 := le_antisymm
        (le_of_not_gt (fun h => hi ((hs _).mpr h))) (hp.1 _)
      have hzero : tupleLikelihood p n r = 0 := by
        unfold tupleLikelihood
        exact Finset.prod_eq_zero (Finset.mem_univ i) hp0
      simp [hzero]
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hpoint r)
  rw [sum_tupleLikelihood p n, hp.2, one_pow, Finset.sum_add_distrib] at hsum
  change 1 ≤ eventProb p n (MaximalBalanced tail head p n) + eventProb p n Bad at hsum
  linarith

open AssemblyP1.SourceFaithfulIs AssemblyP1.OrientedRigidity
open AssemblyP1.ExactReadLikelihood AssemblyP1.FiniteReadRecoveryGenome
open AssemblyP1.UnrestrictedRationalRealization AssemblyP1.PopulationReduction

section GenomeEndpoint

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Real read laws obey the balance constraints on the full oriented
overlap graph. -/
theorem real_read_balance (S : Genome α) (L : ℕ) :
    ∀ v : Fin (L-1) → α,
      (∑ e, if winPrefix e = v then circularReadPMF S L e else 0) =
       ∑ e, if winSuffix e = v then circularReadPMF S L e else 0 := by
  classical
  intro v
  have hb := (readMass_law S L).2.2 v
  simp_rw [← readMass_eq_circularReadPMF]
  have hc := congrArg (fun x : ℚ => (x : ℝ)) hb
  simpa only [Rat.cast_sum, apply_ite, Rat.cast_zero] using hc

omit [Fintype α] in
/-- The exact iid likelihood and the real tuple likelihood agree. -/
theorem real_iid_eq (S : Genome α) (L n : ℕ) (r : Fin n → Fin L → α) :
    (iidLikelihood S L n r : ℝ) = tupleLikelihood (circularReadPMF S L) n r := by
  unfold iidLikelihood tupleLikelihood
  rw [Rat.cast_prod]
  simp_rw [readMass_eq_circularReadPMF]

/-- Paper Proposition: if the true circular read support does not
branch, the probability that truth is an unrestricted exact-ML
maximizer is at least 1 - m(m-1) exp(-2n/m²).
Competitors range over all positive circular genome lengths. -/
theorem unrestricted_nonbranching_success (S : Genome α) (L n : ℕ)
    (_hL : 2 ≤ L)
    (hnb : ScalarPrimitive.NonBranching (genomeNodes (L := L) S.len_pos S.sym)
      (support (L := L) S.len_pos S.sym) winPrefix winSuffix) :
    let m := (support (L := L) S.len_pos S.sym).card
    1 - (m : ℝ) * ((m : ℝ)-1) * Real.exp (-2 * (n : ℝ) / (m : ℝ)^2)
      ≤ eventProb (circularReadPMF S L) n
        (fun r => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r) := by
  classical
  let supp := support (L := L) S.len_pos S.sym
  let p := circularReadPMF S L
  have hp : IsPmf p := circularReadPMF_isPmf S L
  obtain ⟨hsq,hne,_⟩ := readMass_support S L
  have hs : ∀ e, e ∈ supp ↔ 0 < p e := by
    intro e
    change e ∈ support S.len_pos S.sym ↔ 0 < circularReadPMF S L e
    rw [← readMass_eq_circularReadPMF]
    exact (hsq e).trans (by exact_mod_cast (Iff.rfl : (0 : ℚ) < readMass S L e ↔ 0 < readMass S L e))
  have huniq : ∀ e ∈ supp, ∀ f ∈ supp, winPrefix e = winPrefix f → e = f := by
    intro e he f hf ht
    exact hnb (winPrefix e) e he f hf rfl ht.symm
  have hstrong : ∀ e ∈ supp, ∀ f ∈ supp,
      Reachable winPrefix winSuffix supp (winPrefix e) (winPrefix f) := by
    intro e he f hf
    exact truth_strongly_connected S.len_pos S.sym _ (mem_nodes_of_mem_support S.len_pos S.sym e he).1
      _ (mem_nodes_of_mem_support S.len_pos S.sym f hf).1
  let C := present winPrefix winSuffix supp p hne hp.1 hs hp.2
    (real_read_balance S L) huniq hstrong
  apply le_trans (nonbranching_balanced_success C hp hs n)
  apply prob_mono p hp n
  intro r hr D
  have hh := hr (circularReadPMF D L) (circularReadPMF_isPmf D L) (real_read_balance D L)
  rw [← real_iid_eq D, ← real_iid_eq S] at hh
  exact_mod_cast hh

end GenomeEndpoint

#print axioms arc_mass
#print axioms maximal_of_potential_range
#print axioms pair_potential_tail
#print axioms nonbranching_balanced_success
#print axioms unrestricted_nonbranching_success

end AssemblyP1.UnrestrictedNonbranchingML
