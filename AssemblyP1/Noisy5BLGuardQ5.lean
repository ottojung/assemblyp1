import AssemblyP1.Noisy5BLGuardQ4

/-!
# Closing the `(Q)` chain: block independence, `Qconj_tail` and the discharge of `hQ`
(#506 milestone 3, exactly `epsilon = 1/20`)

This module continues `AssemblyP1/Noisy5BLGuardQ4.lean`.  At `h = L` it proves

1. the block-factorization (independence) lemma: for a family of functions
   `f j` that depend only on pairwise disjoint coordinate sets `s j`, the
   product expectation factorizes, `E[prod_j f j] = prod_j E[f j]`;
2. the union bound `Pr[at least G_Q/2+1 bad groups] <=
   C(G_Q,G_Q/2+1) q^(G_Q/2+1)`;
3. `Qconj_tail`;
4. an `hQ`-free corollary of `PsiUc_accept_large_rotate` (the original
   statement is kept unchanged).

Exactly `epsilon = 1/20`; no other noise rate is considered.  No `sorry`,
`admit` or `axiom` is used.
-/

namespace AssemblyP1.Noisy5BLGuardQ5

open Finset
open scoped BigOperators Classical
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.Noisy5BLGuardLag
open AssemblyP1.Noisy5BLGuardQ2
open AssemblyP1.Noisy5BLGuardQ3
open AssemblyP1.Noisy5BLGuardQ4
open AssemblyP1.NoisyReadModel
open AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.FiniteReadRecovery

noncomputable section

/-! ## 1. Independence over disjoint coordinate blocks -/

/-- `f` depends only on the coordinates in `s`. -/
def DependsOnlyOn {W : Type*} {n : ℕ} (s : Finset (Fin n)) (f : (Fin n → W) → ℝ) : Prop :=
  ∀ r r' : Fin n → W, (∀ i ∈ s, r i = r' i) → f r = f r'

theorem dependsOnlyOn_const {W : Type*} {n : ℕ} (s : Finset (Fin n)) (c : ℝ) :
    DependsOnlyOn s (fun _ : Fin n → W => c) :=
  fun _ _ _ => rfl

/-- A function depending on `s` also depends on every superset of `s`. -/
theorem DependsOnlyOn.mono {W : Type*} {n : ℕ} {s t : Finset (Fin n)} {f : (Fin n → W) → ℝ}
    (h : DependsOnlyOn s f) (hst : s ⊆ t) : DependsOnlyOn t f :=
  fun r r' hrr => h r r' (fun i hi => hrr i (hst hi))

/-- Products of functions depending on subsets of one set depend on that set. -/
theorem dependsOnlyOn_prod {W : Type*} {n : ℕ} {ι : Type*} (T : Finset ι)
    (s : ι → Finset (Fin n)) (U : Finset (Fin n)) (hsU : ∀ j ∈ T, s j ⊆ U)
    (f : ι → (Fin n → W) → ℝ) (hf : ∀ j ∈ T, DependsOnlyOn (s j) (f j)) :
    DependsOnlyOn U (fun r => ∏ j ∈ T, f j r) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using dependsOnlyOn_const (W := W) U (1 : ℝ)
  | insert a T ha ih =>
      have hprod : (fun r : Fin n → W => ∏ j ∈ insert a T, f j r) =
          (fun r => f a r * ∏ j ∈ T, f j r) := by
        funext r
        rw [Finset.prod_insert ha]
      rw [hprod]
      intro r r' hrr
      have ha' : f a r = f a r' :=
        hf a (Finset.mem_insert_self a T) r r' (fun i hi => hrr i (hsU a (Finset.mem_insert_self a T) hi))
      have hT' : (∏ j ∈ T, f j r) = ∏ j ∈ T, f j r' :=
        ih (fun j hj => hsU j (Finset.mem_insert_of_mem hj))
          (fun j hj => hf j (Finset.mem_insert_of_mem hj)) r r' hrr
      show f a r * (∏ j ∈ T, f j r) = f a r' * (∏ j ∈ T, f j r')
      rw [ha', hT']

/-- Preimage of a set of `Fin (n+1)` under `Fin.succ`, as a set of `Fin n`. -/
def predSet {n : ℕ} (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.succ ∈ s)

theorem mem_predSet {n : ℕ} {s : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ predSet s ↔ i.succ ∈ s := by
  unfold predSet
  simp

theorem disjoint_predSet {n : ℕ} {s t : Finset (Fin (n + 1))} (hst : Disjoint s t) :
    Disjoint (predSet s) (predSet t) := by
  rw [Finset.disjoint_left] at hst ⊢
  intro i hi hi'
  exact hst (mem_predSet.mp hi) (mem_predSet.mp hi')

/-- **Two-block independence.**  If `f` depends only on `s`, `g` only on `t`,
and `s`, `t` are disjoint, then `E[f g] = E f * E g`. -/
theorem avgP_mul_indep {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) {s t : Finset (Fin n)} (hst : Disjoint s t)
    {f g : (Fin n → W) → ℝ} (hf : DependsOnlyOn s f) (hg : DependsOnlyOn t g) :
    avgP p (fun r => f r * g r) = avgP p f * avgP p g := by
  classical
  induction n with
  | zero =>
      obtain ⟨r0⟩ : Nonempty (Fin 0 → W) := ⟨fun i => i.elim0⟩
      have hf0 : f = fun _ => f r0 := by
        funext r
        exact hf r r0 (fun i _ => i.elim0)
      have hg0 : g = fun _ => g r0 := by
        funext r
        exact hg r r0 (fun i _ => i.elim0)
      rw [hf0, hg0]
      simp [avgP_const p hp]
  | succ n ih =>
      set pt : Fin n → W → ℝ := fun i => p i.succ with hpt
      have hpt' : ∀ i, IsPmf (pt i) := fun i => hp i.succ
      obtain ⟨x0, -, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (s := Finset.univ) (f := fun x : W => p 0 x) (by rw [(hp 0).2]; norm_num)
      have hsum1 : (∑ x : W, p 0 x) = 1 := (hp 0).2
      have key : ∀ (s t : Finset (Fin (n + 1))) (f g : (Fin (n + 1) → W) → ℝ),
          Disjoint s t → DependsOnlyOn s f → DependsOnlyOn t g → 0 ∈ s →
          avgP p (fun r => f r * g r) = avgP p f * avgP p g := by
        intro s t f g hst hf hg h0s
        have h0t : 0 ∉ t := fun h => Finset.disjoint_left.mp hst h0s h
        set s' := predSet s with hs'
        set t' := predSet t with ht'
        have hst' : Disjoint s' t' := disjoint_predSet hst
        have hgx : ∀ x r, g (Fin.cons x r) = g (Fin.cons x0 r) := by
          intro x r
          apply hg
          intro i hi
          cases i using Fin.cases with
          | zero => exact absurd hi h0t
          | succ j => rw [Fin.cons_succ, Fin.cons_succ]
        have hg'dep : DependsOnlyOn t' (fun r => g (Fin.cons x0 r)) := by
          intro r r' hrr
          apply hg
          intro i hi
          cases i using Fin.cases with
          | zero => exact absurd hi h0t
          | succ j => rw [Fin.cons_succ, Fin.cons_succ]; exact hrr j (mem_predSet.mpr hi)
        have hfxdep : ∀ x : W, DependsOnlyOn s' (fun r => f (Fin.cons x r)) := by
          intro x r r' hrr
          apply hf
          intro i hi
          cases i using Fin.cases with
          | zero => rw [Fin.cons_zero, Fin.cons_zero]
          | succ j => rw [Fin.cons_succ, Fin.cons_succ]; exact hrr j (mem_predSet.mpr hi)
        have hih : ∀ x : W,
            avgP pt (fun r => f (Fin.cons x r) * g (Fin.cons x r)) =
              avgP pt (fun r => f (Fin.cons x r)) * avgP pt (fun r => g (Fin.cons x0 r)) := by
          intro x
          have hfun : (fun r => f (Fin.cons x r) * g (Fin.cons x r)) =
              (fun r => f (Fin.cons x r) * g (Fin.cons x0 r)) := by
            funext r
            rw [hgx x r]
          rw [hfun]
          exact ih pt hpt' hst' (hfxdep x) hg'dep
        have htailg : avgP p g = avgP pt (fun r => g (Fin.cons x0 r)) := by
          rw [avgP_succ]
          simp only [hgx]
          rw [← Finset.sum_mul, hsum1, one_mul]
        calc avgP p (fun r => f r * g r)
            = ∑ x, p 0 x * avgP pt (fun r => f (Fin.cons x r) * g (Fin.cons x r)) :=
              avgP_succ p _
          _ = ∑ x, p 0 x * (avgP pt (fun r => f (Fin.cons x r)) *
                avgP pt (fun r => g (Fin.cons x0 r))) := by
              simp_rw [hih]
          _ = (∑ x, p 0 x * avgP pt (fun r => f (Fin.cons x r))) *
                avgP pt (fun r => g (Fin.cons x0 r)) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x _
              ring
          _ = avgP p f * avgP p g := by
              rw [← avgP_succ p f, htailg]
      by_cases h0s : 0 ∈ s
      · exact key s t f g hst hf hg h0s
      · by_cases h0t : 0 ∈ t
        · rw [show (fun r => f r * g r) = (fun r => g r * f r) by funext r; ring,
            key t s g f hst.symm hg hf h0t, mul_comm (avgP p g) (avgP p f)]
        · set s' := predSet s with hs'
          set t' := predSet t with ht'
          have hst' : Disjoint s' t' := disjoint_predSet hst
          have hfx : ∀ x r, f (Fin.cons x r) = f (Fin.cons x0 r) := by
            intro x r
            apply hf
            intro i hi
            cases i using Fin.cases with
            | zero => exact absurd hi h0s
            | succ j => rw [Fin.cons_succ, Fin.cons_succ]
          have hgx : ∀ x r, g (Fin.cons x r) = g (Fin.cons x0 r) := by
            intro x r
            apply hg
            intro i hi
            cases i using Fin.cases with
            | zero => exact absurd hi h0t
            | succ j => rw [Fin.cons_succ, Fin.cons_succ]
          have hf'dep : DependsOnlyOn s' (fun r => f (Fin.cons x0 r)) := by
            intro r r' hrr
            apply hf
            intro i hi
            cases i using Fin.cases with
            | zero => exact absurd hi h0s
            | succ j => rw [Fin.cons_succ, Fin.cons_succ]; exact hrr j (mem_predSet.mpr hi)
          have hg'dep : DependsOnlyOn t' (fun r => g (Fin.cons x0 r)) := by
            intro r r' hrr
            apply hg
            intro i hi
            cases i using Fin.cases with
            | zero => exact absurd hi h0t
            | succ j => rw [Fin.cons_succ, Fin.cons_succ]; exact hrr j (mem_predSet.mpr hi)
          have hih := ih pt hpt' hst' hf'dep hg'dep
          have htailf : avgP p f = avgP pt (fun r => f (Fin.cons x0 r)) := by
            rw [avgP_succ]
            simp only [hfx]
            rw [← Finset.sum_mul, hsum1, one_mul]
          have htailg : avgP p g = avgP pt (fun r => g (Fin.cons x0 r)) := by
            rw [avgP_succ]
            simp only [hgx]
            rw [← Finset.sum_mul, hsum1, one_mul]
          calc avgP p (fun r => f r * g r)
              = ∑ x, p 0 x * avgP pt (fun r => f (Fin.cons x r) * g (Fin.cons x r)) :=
                avgP_succ p _
            _ = ∑ x, p 0 x * avgP pt (fun r => f (Fin.cons x0 r) * g (Fin.cons x0 r)) := by
                apply Finset.sum_congr rfl
                intro x _
                simp only [hfx x, hgx x]
            _ = avgP pt (fun r => f (Fin.cons x0 r) * g (Fin.cons x0 r)) := by
                rw [← Finset.sum_mul, hsum1, one_mul]
            _ = avgP pt (fun r => f (Fin.cons x0 r)) *
                  avgP pt (fun r => g (Fin.cons x0 r)) := hih
            _ = avgP p f * avgP p g := by rw [htailf, htailg]

/-- **Block factorization** for a finite family of functions depending on
pairwise disjoint coordinate sets: the product expectation is the product of
the expectations. -/
theorem avgP_prod_indep {ι W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (hp : ∀ i, IsPmf (p i)) (T : Finset ι) (s : ι → Finset (Fin n))
    (hs : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (s j) (s j'))
    (f : ι → (Fin n → W) → ℝ) (hf : ∀ j ∈ T, DependsOnlyOn (s j) (f j)) :
    avgP p (fun r => ∏ j ∈ T, f j r) = ∏ j ∈ T, avgP p (f j) := by
  classical
  induction T using Finset.induction with
  | empty => simp [avgP_const p hp]
  | insert a T ha ih =>
      have hsT : ∀ j ∈ T, ∀ j' ∈ T, j ≠ j' → Disjoint (s j) (s j') :=
        fun j hj j' hj' hjj' => hs j (Finset.mem_insert_of_mem hj) j'
          (Finset.mem_insert_of_mem hj') hjj'
      have hdisj : Disjoint (s a) (T.biUnion s) := by
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        exact hs a (Finset.mem_insert_self a T) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj))
      have hrest : DependsOnlyOn (T.biUnion s) (fun r => ∏ j ∈ T, f j r) :=
        dependsOnlyOn_prod T s (T.biUnion s) (fun j hj => Finset.subset_biUnion_of_mem s hj)
          f (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hfa : DependsOnlyOn (s a) (f a) := hf a (Finset.mem_insert_self a T)
      simp only [Finset.prod_insert ha]
      rw [← ih hsT (fun j hj => hf j (Finset.mem_insert_of_mem hj)), ← avgP_mul_indep p hp hdisj hfa hrest]

/-- A product of `0/1` indicators is the indicator of the conjunction. -/
theorem prod_ite_one_zero {ι : Type*} (T : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∏ j ∈ T, (if P j then (1 : ℝ) else 0)) = if ∀ j ∈ T, P j then 1 else 0 := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
      rw [Finset.prod_insert ha, ih]
      by_cases h : P a <;> by_cases h' : ∀ j ∈ T, P j <;> simp [h, h']

/-- Nonnegativity of `avgP`. -/
theorem avgP_nonneg {W : Type*} [Fintype W] {n : ℕ} (p : Fin n → W → ℝ)
    (f : (Fin n → W) → ℝ) (hp : ∀ i, ∀ w, 0 ≤ p i w) (hf : ∀ r, 0 ≤ f r) :
    0 ≤ avgP p f := by
  unfold avgP
  exact Finset.sum_nonneg (fun r _ =>
    mul_nonneg (Finset.prod_nonneg (fun i _ => hp i (r i))) (hf r))

/-! ## 2. The balanced consecutive partition `qGroup` -/

theorem qStart_le_qStop (n G j : ℕ) : qStart n G j ≤ qStop n G j := by
  unfold qStart qStop
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))

theorem qStop_eq_qStart_succ (n G j : ℕ) : qStop n G j = qStart n G (j + 1) := rfl

theorem qStart_zero (n G : ℕ) : qStart n G 0 = 0 := by
  unfold qStart
  simp

theorem qStart_mono (n G : ℕ) {j j' : ℕ} (h : j ≤ j') : qStart n G j ≤ qStart n G j' := by
  unfold qStart
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n h)

theorem qStop_le {n G j : ℕ} (hj : j < G) : qStop n G j ≤ n := by
  unfold qStop
  have h0 : 0 < G := by omega
  have h1 : (j + 1) * n ≤ G * n := Nat.mul_le_mul_right n (by omega)
  calc (j + 1) * n / G ≤ G * n / G := Nat.div_le_div_right h1
    _ = n := Nat.mul_div_right n h0

theorem mem_qGroup {n G j : ℕ} {i : Fin n} :
    i ∈ qGroup n G j ↔ qStart n G j ≤ i.val ∧ i.val < qStop n G j := by
  unfold qGroup
  simp

/-- The `j`-th group of the balanced partition has `qStop - qStart` elements. -/
theorem qGroup_card {n G j : ℕ} (hj : j < G) :
    (qGroup n G j).card = qStop n G j - qStart n G j := by
  have hb : qStop n G j ≤ n := qStop_le hj
  have h : (qGroup n G j).card = (Finset.Ico (qStart n G j) (qStop n G j)).card := by
    apply Finset.card_bij (fun (i : Fin n) _ => i.val)
    · intro i hi
      exact Finset.mem_Ico.mpr (mem_qGroup.mp hi)
    · intro i _ i' _ h
      exact Fin.ext h
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
      exact ⟨⟨x, by omega⟩, mem_qGroup.mpr ⟨h1, h2⟩, rfl⟩
  rw [h, Nat.card_Ico]

/-- The groups of the balanced partition are ordered: a later group has
larger indices. -/
theorem qGroup_lt {n G j j' : ℕ} (hjj : j < j') {i i' : Fin n}
    (hi : i ∈ qGroup n G j) (hi' : i' ∈ qGroup n G j') : i.val < i'.val := by
  obtain ⟨h1, h2⟩ := mem_qGroup.mp hi
  obtain ⟨h1', h2'⟩ := mem_qGroup.mp hi'
  have h3 : qStop n G j ≤ qStart n G j' := by
    have h := qStart_mono n G (j := j + 1) (j' := j') (by omega)
    rwa [← qStop_eq_qStart_succ] at h
  omega

/-- Distinct groups of the balanced partition are disjoint. -/
theorem disjoint_qGroup {n G j j' : ℕ} (h : j ≠ j') :
    Disjoint (qGroup n G j) (qGroup n G j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have := qGroup_lt hlt hi hi'
    omega
  · have := qGroup_lt hgt hi' hi
    omega

/-- The group sizes sum to `n`. -/
theorem sum_qGroup_card {n G : ℕ} (hG : 0 < G) :
    ∑ j : Fin G, (qGroup n G j.val).card = n := by
  have hfin : ∀ j : Fin G, (qGroup n G j.val).card = qStop n G j.val - qStart n G j.val :=
    fun j => qGroup_card j.isLt
  simp only [hfin]
  rw [Fin.sum_univ_eq_sum_range (fun k => qStop n G k - qStart n G k) G]
  have htel : ∀ k, ∑ j ∈ Finset.range k, (qStart n G (j + 1) - qStart n G j) =
      qStart n G k - qStart n G 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : qStart n G k ≤ qStart n G (k + 1) := qStart_mono n G (Nat.le_succ k)
        have h0 : qStart n G 0 ≤ qStart n G k := qStart_mono n G (Nat.zero_le k)
        omega
  rw [Finset.sum_congr rfl (fun j _ => by rw [qStop_eq_qStart_succ]), htel G, qStart_zero,
    Nat.sub_zero]
  unfold qStart
  exact Nat.mul_div_right n hG

/-- A group of the balanced partition is nonempty when `G <= n`. -/
theorem qGroup_card_pos {n G j : ℕ} (hG : 0 < G) (hGn : G ≤ n) (hj : j < G) :
    0 < (qGroup n G j).card := by
  rw [qGroup_card hj]
  have hk : 1 ≤ n / G := Nat.one_le_div_iff hG |>.mpr hGn
  have hmain : n / G ≤ qStop n G j - qStart n G j := by
    have h := Nat.div_add_div_le_add_div (x := j * n) (y := n) (z := G)
    have e : j * n + n = (j + 1) * n := by ring
    rw [e] at h
    have h1 : qStart n G j = j * n / G := rfl
    have h3 : qStop n G j = (j + 1) * n / G := rfl
    have h2 : qStart n G j ≤ qStop n G j := qStart_le_qStop n G j
    omega
  omega

/-- A group of the balanced partition satisfies `n <= 2 G |group|` when
`G <= n`. -/
theorem qGroup_card_ge {n G j : ℕ} (hG : 0 < G) (hGn : G ≤ n) (hj : j < G) :
    n ≤ 2 * G * (qGroup n G j).card := by
  have hm : n / G ≤ (qGroup n G j).card := by
    rw [qGroup_card hj]
    have h := Nat.div_add_div_le_add_div (x := j * n) (y := n) (z := G)
    have e : j * n + n = (j + 1) * n := by ring
    rw [e] at h
    have h1 : qStart n G j = j * n / G := rfl
    have h3 : qStop n G j = (j + 1) * n / G := rfl
    have h2 : qStart n G j ≤ qStop n G j := qStart_le_qStop n G j
    omega
  have hk1 : 1 ≤ n / G := Nat.one_le_div_iff hG |>.mpr hGn
  have hm1 : 1 ≤ (qGroup n G j).card := le_trans hk1 hm
  have hmod : n = G * (n / G) + n % G := (Nat.div_add_mod n G).symm
  have hlt : n % G < G := Nat.mod_lt _ hG
  have hmul : G * (n / G) ≤ G * (qGroup n G j).card := Nat.mul_le_mul_left G hm
  have hGle : G ≤ G * (qGroup n G j).card := by
    have h := Nat.mul_le_mul_left G hm1
    rwa [Nat.mul_one] at h
  have h2 : n ≤ 2 * (G * (qGroup n G j).card) := by omega
  calc n ≤ 2 * (G * (qGroup n G j).card) := h2
    _ = 2 * G * (qGroup n G j).card := by ring

/-! ## 3. The group statistic depends only on its group -/

theorem dependsOnlyOn_groupA {L n : ℕ} (S : DNAGenome) (s : Finset (Fin n)) :
    DependsOnlyOn s (fun r : Fin n → DNARead L => groupA S r s) := by
  intro r r' hrr
  unfold groupA groupAvg
  have h : ∑ i ∈ s, Zstar S (r i) = ∑ i ∈ s, Zstar S (r' i) :=
    Finset.sum_congr rfl (fun i hi => by rw [hrr i hi])
  change (1 / (s.card : ℝ)) * ∑ i ∈ s, Zstar S (r i) =
    (1 / (s.card : ℝ)) * ∑ i ∈ s, Zstar S (r' i)
  rw [h]

theorem dependsOnlyOn_indicator {W : Type*} {n : ℕ} {s : Finset (Fin n)}
    {f : (Fin n → W) → ℝ} (hf : DependsOnlyOn s f) (P : ℝ → Prop) [DecidablePred P] :
    DependsOnlyOn s (fun r => if P (f r) then (1 : ℝ) else 0) := by
  intro r r' hrr
  change (if P (f r) then (1 : ℝ) else 0) = (if P (f r') then (1 : ℝ) else 0)
  rw [hf r r' hrr]

/-! ## 4. Bad groups, the union bound and `Qconj_tail` -/

/-- The `j`-th group is bad when its true-mean group average exceeds the
`(Q)` threshold. -/
def qBad {L n : ℕ} (S : DNAGenome) (u : ℕ) (r : Fin n → DNARead L) (j : Fin (GQ u)) : Prop :=
  29 * (L : ℝ) / 300 + tauQ L n u < groupA S r (qGroup n (GQ u) j.val)

theorem eventProb_mono {W : Type*} [Fintype W] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (n : ℕ)
    {E F : (Fin n → W) → Prop} [DecidablePred E] [DecidablePred F] (h : ∀ r, E r → F r) :
    eventProb p n E ≤ eventProb p n F := by
  unfold eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : E r
  · rw [ite_eq_left hr, ite_eq_left (h r hr)]
  · rw [ite_eq_right hr]
    split_ifs
    · exact tupleLikelihood_nonneg p n r hp
    · exact le_refl 0

/-- Failing `Qconj` forces at least `G_Q/2+1` bad groups. -/
theorem card_qBad_of_not_Qconj {L n u : ℕ} (S : DNAGenome) {r : Fin n → DNARead L}
    (h : ¬ Qconj u r) :
    GQ u / 2 + 1 ≤ (Finset.univ.filter (fun j : Fin (GQ u) => qBad S u r j)).card := by
  classical
  set G := GQ u with hGdef
  set t : ℝ := 29 * (L : ℝ) / 300 + tauQ L n u with ht
  have hgoodQ : (Finset.univ.filter (fun j : Fin G =>
      Qhat u r j ≤ t)).card < G / 2 + 1 := by
    have h' := (not_Qconj_iff u r).mp h
    simpa [G, t] using h'
  have hgoodA : (Finset.univ.filter (fun j : Fin G =>
      groupA S r (qGroup n G j.val) ≤ t)).card ≤
      (Finset.univ.filter (fun j : Fin G => Qhat u r j ≤ t)).card := by
    apply Finset.card_le_card
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hj
    exact le_trans (Qhat_le_groupA S r j) hj
  have hq : (Finset.univ.filter (fun j : Fin G => qBad S u r j)) =
      (Finset.univ.filter (fun j : Fin G =>
        ¬ groupA S r (qGroup n G j.val) ≤ t)) := by
    apply Finset.filter_congr
    intro j _
    simp only [qBad, t, not_le, hGdef]
  have hpart : (Finset.univ.filter (fun j : Fin G => qBad S u r j)).card +
      (Finset.univ.filter (fun j : Fin G =>
        groupA S r (qGroup n G j.val) ≤ t)).card = G := by
    rw [add_comm, hq, Finset.card_filter_add_card_filter_not]
    simp
  have hodd : G % 2 = 1 := GQ_odd u
  have hG2 : 2 * (G / 2) + 1 = G := by
    have h := Nat.div_add_mod G 2
    rw [hodd] at h
    omega
  have hgoodA' : (Finset.univ.filter (fun j : Fin G =>
      groupA S r (qGroup n G j.val) ≤ t)).card ≤ G / 2 := by omega
  have harith : G / 2 + 1 ≤ (Finset.univ.filter (fun j : Fin G => qBad S u r j)).card := by omega
  exact harith

/-- The bad-group indicator is a function of one group only. -/
theorem dependsOnlyOn_qBad {L n u : ℕ} (S : DNAGenome) (j : Fin (GQ u)) :
    DependsOnlyOn (qGroup n (GQ u) j.val)
      (fun r : Fin n → DNARead L => if qBad S u r j then (1 : ℝ) else 0) :=
  dependsOnlyOn_indicator (dependsOnlyOn_groupA S _) _

/-- **The union bound**: the probability of at least `G_Q/2+1` bad groups is
at most `C(G_Q, G_Q/2+1) q^(G_Q/2+1)` with `q = G_Q/(49(u+2))`. -/
theorem eventProb_card_qBad_le {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hu : 3 ≤ u) (hG : GQ u ≤ n) :
    eventProb (noisy5Law S L) n
        (fun r => GQ u / 2 + 1 ≤ (Finset.univ.filter (fun j : Fin (GQ u) => qBad S u r j)).card) ≤
      (Nat.choose (GQ u) (GQ u / 2 + 1) : ℝ) *
        ((GQ u : ℝ) / (49 * ((u : ℝ) + 2))) ^ (GQ u / 2 + 1) := by
  classical
  set G := GQ u with hGdef
  set k := G / 2 + 1 with hkdef
  set q : ℝ := (G : ℝ) / (49 * ((u : ℝ) + 2)) with hqdef
  have hGpos : 0 < G := by rw [hGdef]; unfold GQ; omega
  have hn0 : 0 < n := by omega
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hp' : ∀ i : Fin n, IsPmf ((fun _ : Fin n => noisy5Law S L) i) := fun _ => hp
  rw [eventProb_eq_avgP]
  have hpt : ∀ r : Fin n → DNARead L,
      (if k ≤ (Finset.univ.filter (fun j : Fin G => qBad S u r j)).card then (1 : ℝ) else 0) ≤
        ∑ T ∈ Finset.univ.powersetCard k,
          (if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0) := by
    intro r
    by_cases h : k ≤ (Finset.univ.filter (fun j : Fin G => qBad S u r j)).card
    · rw [ite_eq_left h]
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h
      have hT : T ∈ Finset.univ.powersetCard k := by
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ T, hTcard⟩
      have hterm : (if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0) = 1 := by
        rw [ite_eq_left]
        intro j hj
        have := hTsub hj
        simpa using this
      calc (1 : ℝ) = (if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0) := hterm.symm
        _ ≤ ∑ T' ∈ Finset.univ.powersetCard k,
              (if ∀ j ∈ T', qBad S u r j then (1 : ℝ) else 0) := by
            rw [← Finset.sum_erase_add _ _ hT]
            exact le_add_of_nonneg_left
              (Finset.sum_nonneg (fun T' _ => by positivity))
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg (fun T _ => by positivity)
  have hstep1 := avgP_le (fun _ : Fin n => noisy5Law S L) hp' hpt
  rw [avgP_sum _ hp'] at hstep1
  have hstep2 : ∀ T ∈ Finset.univ.powersetCard k,
      avgP (fun _ : Fin n => noisy5Law S L)
          (fun r => if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0) ≤ q ^ k := by
    intro T hT
    obtain ⟨-, hTcard⟩ := Finset.mem_powersetCard.mp hT
    have hprod : (fun r : Fin n → DNARead L =>
        (if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0)) =
        (fun r => ∏ j ∈ T, if qBad S u r j then (1 : ℝ) else 0) := by
      funext r
      have hgen : ∀ U : Finset (Fin (GQ u)),
          (∏ j ∈ U, (if qBad S u r j then (1 : ℝ) else 0)) =
            if ∀ j ∈ U, qBad S u r j then 1 else 0 := by
        intro U
        induction U using Finset.induction with
        | empty => simp
        | insert a U ha ih =>
            rw [Finset.prod_insert ha, ih]
            by_cases h : qBad S u r a
            · by_cases h' : ∀ j ∈ U, qBad S u r j
              · rw [ite_eq_left h, ite_eq_left h', ite_eq_left (by
                  intro j hj
                  rw [Finset.mem_insert] at hj
                  rcases hj with rfl | hj
                  · exact h
                  · exact h' j hj), one_mul]
              · rw [ite_eq_left h, ite_eq_right h']
                have : ¬ ∀ j ∈ insert a U, qBad S u r j := by
                  intro hc
                  exact h' (fun j hj => hc j (Finset.mem_insert_of_mem hj))
                rw [ite_eq_right this, mul_zero]
            · have : ¬ ∀ j ∈ insert a U, qBad S u r j := by
                intro hc
                exact h (hc a (Finset.mem_insert_self a U))
              rw [ite_eq_right h, ite_eq_right this, zero_mul]
      exact (hgen T).symm
    have hfac : avgP (fun _ : Fin n => noisy5Law S L)
        (fun r => if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0) =
        ∏ j ∈ T, avgP (fun _ : Fin n => noisy5Law S L)
          (fun r => if qBad S u r j then (1 : ℝ) else 0) := by
      simp only [hprod]
      exact avgP_prod_indep (fun _ => noisy5Law S L) hp' T (fun j : Fin G => qGroup n G j.val)
        (fun j hj j' hj' hjj' => by
          have hdisj : Disjoint (qGroup n G j.val) (qGroup n G j'.val) := by
            apply disjoint_qGroup
            intro h
            exact hjj' (Fin.ext h)
          exact hdisj)
        (fun j r => if qBad S u r j then (1 : ℝ) else 0)
        (fun j _ => dependsOnlyOn_qBad S j)
    rw [hfac]
    calc ∏ j ∈ T, avgP (fun _ : Fin n => noisy5Law S L)
          (fun r => if qBad S u r j then (1 : ℝ) else 0)
        ≤ ∏ j ∈ T, q := by
          apply Finset.prod_le_prod₀
          · intro j hj
            exact avgP_nonneg _ _
              (fun i w => (hp' i).1 w) (fun r => by positivity)
          · intro j hj
            have hqeq : q = (GQ u : ℝ) / (49 * ((u : ℝ) + 2)) := by rw [hqdef, hGdef]
            rw [hqeq]
            exact avgP_bad_group_le S hSL (qGroup n G j.val)
              (by
                have h := qGroup_card_pos hGpos hG j.isLt
                exact_mod_cast ne_of_gt h)
              hn0
              (by
                have h := qGroup_card_ge hGpos hG j.isLt
                exact_mod_cast h)
      _ = q ^ k := by rw [Finset.prod_const, hTcard]
  calc avgP (fun _ : Fin n => noisy5Law S L)
        (fun r => if k ≤ (Finset.univ.filter (fun j : Fin G => qBad S u r j)).card then (1 : ℝ) else 0)
      ≤ ∑ T ∈ Finset.univ.powersetCard k,
          avgP (fun _ : Fin n => noisy5Law S L)
            (fun r => if ∀ j ∈ T, qBad S u r j then (1 : ℝ) else 0) := hstep1
    _ ≤ ∑ T ∈ Finset.univ.powersetCard k, q ^ k := Finset.sum_le_sum hstep2
    _ = (Nat.choose G k : ℝ) * q ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Finset.card_univ,
          Fintype.card_fin]
    _ = (Nat.choose (GQ u) (GQ u / 2 + 1) : ℝ) *
          ((GQ u : ℝ) / (49 * ((u : ℝ) + 2))) ^ (GQ u / 2 + 1) := by rw [hGdef, hkdef, hqdef]

/-- **`Qconj_tail`**: the `(Q)` conjunct fails with probability at most
`2^-(u+2)`. -/
theorem Qconj_tail {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hu : 3 ≤ u) (hG : GQ u ≤ n) :
    eventProb (noisy5Law S L) n (fun r => ¬ Qconj u r) ≤ (1 / 2 : ℝ) ^ (u + 2) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hmono : eventProb (noisy5Law S L) n (fun r => ¬ Qconj u r) ≤
      eventProb (noisy5Law S L) n (fun r =>
        GQ u / 2 + 1 ≤ (Finset.univ.filter (fun j : Fin (GQ u) => qBad S u r j)).card) :=
    eventProb_mono _ (fun w => hp.1 w) n (fun r h => card_qBad_of_not_Qconj S h)
  exact hmono.trans ((eventProb_card_qBad_le S hSL hu hG).trans (binom_tail_le u hu))

/-- **`Qconj_tail`**, accept form: `Qconj` holds with probability at least
`1 - 2^-(u+2)`. -/
theorem Qconj_accept {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hu : 3 ≤ u) (hG : GQ u ≤ n) :
    1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Qconj u r) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have h := eventProb_compl (noisy5Law S L) hp n (fun r => Qconj u r)
  have ht := Qconj_tail S hSL hu hG
  linarith

/-! ## 5. Discharging `hQ` -/

/-- The gate implies `G_Q <= n`. -/
theorem GQ_le_of_gate {L u n : ℕ} (hL : 1 ≤ L) (hgate : gate L u n = true) :
    GQ u ≤ n := by
  have hgate' := (gate_eq_true_iff L u n).mp hgate
  have e1 : GQ u ≤ 10 ^ 7 * (u + 3) := by
    unfold GQ
    have : 10 ^ 7 * (u + 3) = 10 ^ 7 * u + 3 * 10 ^ 7 := by ring
    rw [this]
    omega
  have e2 : 10 ^ 7 * (u + 3) ≤ 10 ^ 7 * (u + ceilLog2 L + 3) := by
    apply Nat.mul_le_mul_left
    omega
  have e3 : 10 ^ 7 * (u + ceilLog2 L + 3) ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := by
    have h : 10 ^ 7 ≤ 10 ^ 7 * L := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right _ h
  omega

/-- `PsiUc_accept_large_rotate` with the `(Q)` accept hypothesis discharged
(the original statement with `BQ` and `hQ` is kept unchanged in
`Noisy5BLGuardLag`). -/
theorem PsiUc_accept_large_rotate_noQ {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 18 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (hgate : gate L u n = true) (hprim : primitiveOk g = true) :
    1 - (((1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 2) + (1 / 2 : ℝ) ^ (u + 3) +
        (1 / 2 : ℝ) ^ (u + 2)) + (1 / 2 : ℝ) ^ (u + 2)) ≤
      eventProb (noisy5Law S L) n (fun r => PsiUc u (by omega : 0 < L) Sconj g r = true) := by
  have hGn : GQ u ≤ n := GQ_le_of_gate (by omega) hgate
  have hQ : 1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Qconj u r) :=
    Qconj_accept S hSL hu hGn
  exact PsiUc_accept_large_rotate S hSL hL hn hu hnth28 hnth29 g d hg
    ((1 / 2 : ℝ) ^ (u + 2)) hQ Sconj hgate hprim

end

end AssemblyP1.Noisy5BLGuardQ5
