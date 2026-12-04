import Mathlib
import AssemblyP1.FiniteReadRecovery

/-! Qualitative anti-concentration for any nonconstant finitely supported
iid real score. This proves a limit, not the paper's sharp lattice rate.
A block containing k+1 different possible sums of positive mass forces
the maximal atom of the remaining convolution toward at most 1/(k+1). -/
namespace AssemblyP1.FiniteIidAntiConcentration

open FiniteReadRecovery Finset Filter
open scoped BigOperators Classical Topology

variable {W : Type*} [Fintype W]

def score (f : W → ℝ) {n : ℕ} (r : Fin n → W) : ℝ :=
  ∑ i, f (r i)

noncomputable def atom (p f : W → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  eventProb p n (fun r => score f r = z)

theorem atom_nonneg (p f : W → ℝ) (hp : IsPmf p) (n : ℕ) (z : ℝ) :
    0 ≤ atom p f n z := by
  unfold atom eventProb
  exact Finset.sum_nonneg (fun r _ => by split_ifs; exact tupleLikelihood_nonneg p n r hp.1; rfl)

theorem atom_le_one (p f : W → ℝ) (hp : IsPmf p) (n : ℕ) (z : ℝ) :
    atom p f n z ≤ 1 := by
  unfold atom eventProb
  calc
    _ ≤ ∑ r : Fin n → W, tupleLikelihood p n r :=
      Finset.sum_le_sum (fun r _ => by split_ifs; rfl; exact tupleLikelihood_nonneg p n r hp.1)
    _ = 1 := by rw [sum_tupleLikelihood p n, hp.2, one_pow]

/-- The sum of any finite family of distinct atom probabilities is at most one. -/
theorem sum_atoms_le_one {J : Type*} (p f : W → ℝ) (hp : IsPmf p)
    (n : ℕ) (A : Finset J) (z : J → ℝ) (hz : Set.InjOn z A) :
    ∑ j ∈ A, atom p f n (z j) ≤ 1 := by
  classical
  simp only [atom, eventProb]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ r : Fin n → W, tupleLikelihood p n r := by
      apply Finset.sum_le_sum
      intro r _
      by_cases h : ∃ j ∈ A, score f r = z j
      · obtain ⟨j,hj,heq⟩ := h
        rw [Finset.sum_eq_single_of_mem j hj]
        · simp [heq]
        · intro l hl hne
          have hne' : score f r ≠ z l := fun he => hne (hz hl hj (he.symm.trans heq))
          simp [hne']
      · have hall : ∀ j ∈ A, ¬score f r = z j := fun j hj he => h ⟨j,hj,he⟩
        rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (hall j hj))]
        exact tupleLikelihood_nonneg p n r hp.1
    _ = 1 := by rw [sum_tupleLikelihood p n, hp.2, one_pow]

def splitEquiv (k n : ℕ) : ((Fin k → W) × (Fin n → W)) ≃ (Fin (k+n) → W) where
  toFun r := Fin.append r.1 r.2
  invFun r := (fun i => r (Fin.castAdd n i), fun i => r (Fin.natAdd k i))
  left_inv r := by ext i <;> simp
  right_inv r := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Exact convolution by splitting an iid tuple into independent blocks. -/
theorem atom_add (p f : W → ℝ) (k n : ℕ) (z : ℝ) :
    atom p f (k+n) z =
      ∑ r : Fin k → W, tupleLikelihood p k r * atom p f n (z - score f r) := by
  classical
  unfold atom eventProb
  rw [← (splitEquiv (W := W) k n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hscore : score f (Fin.append r s) = score f r + score f s := by
    unfold score
    rw [Fin.sum_univ_add]
    simp
  have hlik : tupleLikelihood p (k+n) (Fin.append r s) =
      tupleLikelihood p k r * tupleLikelihood p n s := by
    unfold tupleLikelihood
    rw [Fin.prod_univ_add]
    simp
  change (if score f (Fin.append r s) = z then tupleLikelihood p (k+n) (Fin.append r s) else 0) = _
  rw [hscore, hlik]
  have he : score f r + score f s = z ↔ score f s = z - score f r := by constructor <;> intro h <;> linarith
  rw [if_congr he rfl rfl]
  split_ifs <;> ring

noncomputable def maxAtom (p f : W → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (atom p f n))

theorem atom_le_max (p f : W → ℝ) (hp : IsPmf p) (n : ℕ) (z : ℝ) :
    atom p f n z ≤ maxAtom p f n :=
  le_csSup ⟨1, fun _ ⟨v,hv⟩ => hv ▸ atom_le_one p f hp n v⟩ ⟨z,rfl⟩

theorem maxAtom_nonneg (p f : W → ℝ) (hp : IsPmf p) (n : ℕ) :
    0 ≤ maxAtom p f n := (atom_nonneg p f hp n 0).trans (atom_le_max p f hp n 0)

theorem maxAtom_anti (p f : W → ℝ) (hp : IsPmf p) :
    Antitone (maxAtom p f) := by
  intro n m hnm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm n k]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  rw [atom_add]
  calc
    _ ≤ ∑ r : Fin k → W, tupleLikelihood p k r * maxAtom p f n :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
        (atom_le_max p f hp n _) (tupleLikelihood_nonneg p k r hp.1))
    _ = _ := by rw [← Finset.sum_mul, sum_tupleLikelihood p k, hp.2, one_pow, one_mul]

/-- A finite positive-probability family of prefixes with distinct scores
implies a strict contraction of excess above the reciprocal family size. -/
theorem maxAtom_block (p f : W → ℝ) (hp : IsPmf p) (k n : ℕ)
    (A : Finset (Fin k → W)) (ha : Set.InjOn (fun r : Fin k → W => score f r) (↑A : Set (Fin k → W)))
    (c : ℝ) (hc : 0 < c) (hweight : ∀ r ∈ A, c ≤ tupleLikelihood p k r) :
    maxAtom p f (k+n) ≤ maxAtom p f n - c * ((A.card : ℝ) * maxAtom p f n - 1) := by
  classical
  let M := maxAtom p f n
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z,rfl⟩
  have hsum := sum_atoms_le_one p f hp n A (fun r => z - score f r) (by
    intro r hr s hs h
    apply ha hr hs
    linarith)
  have hnn : ∀ r : Fin k → W, 0 ≤ M - atom p f n (z - score f r) :=
    fun r => sub_nonneg.mpr (atom_le_max p f hp n _)
  have hsplit :
      M - atom p f (k+n) z =
      ∑ r : Fin k → W, tupleLikelihood p k r * (M - atom p f n (z - score f r)) := by
    rw [atom_add]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_tupleLikelihood p k, hp.2, one_pow, one_mul]
  have hbound :
      c * ((A.card : ℝ) * M - 1) ≤ M - atom p f (k+n) z := by
    rw [hsplit]
    calc
      _ ≤ c * ((A.card : ℝ) * M - ∑ r ∈ A, atom p f n (z - score f r)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = ∑ r ∈ A, c * (M - atom p f n (z - score f r)) := by
        simp [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
        ring
      _ ≤ ∑ r ∈ A, tupleLikelihood p k r * (M - atom p f n (z - score f r)) :=
        Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hweight r hr) (hnn r))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun r _ _ => mul_nonneg (tupleLikelihood_nonneg p k r hp.1) (hnn r))
  linarith

/-- A family of k+1 prefixes with pairwise distinct scores, made by
varying the number of copies of two distinct positive-probability symbols. -/
def specialPrefix (a b : W) (k : ℕ) (i : Fin (k+1)) : Fin k → W :=
  fun j => if j.val < i.val then a else b

omit [Fintype W] in
theorem special_score (f : W → ℝ) (a b : W) (k : ℕ) (i : Fin (k+1)) :
    score f (specialPrefix a b k i) =
      (i.val : ℝ) * (f a - f b) + (k : ℝ) * f b := by
  classical
  have hcard : (Finset.univ.filter (fun j : Fin k => j.val < i.val)).card = i.val := by
    calc
      _ = (Finset.range i.val).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j _ l _ heq
          exact Fin.ext heq
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          have hjk : j < k := by omega
          exact ⟨⟨j,hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩,rfl⟩
      _ = _ := Finset.card_range _
  unfold score specialPrefix
  have heq (j : Fin k) : f (if j.val < i.val then a else b) =
      (if j.val < i.val then (1 : ℝ) else 0) * (f a - f b) + f b := by
    split_ifs <;> ring
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_boole, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [Fintype W] in
theorem special_score_injective (f : W → ℝ) (a b : W) (hne : f a ≠ f b) (k : ℕ) :
    Function.Injective (fun i : Fin (k+1) => score f (specialPrefix a b k i)) := by
  intro i j h
  change score f (specialPrefix a b k i) = score f (specialPrefix a b k j) at h
  rw [special_score, special_score] at h
  have hmul : (i.val : ℝ) * (f a - f b) = (j.val : ℝ) * (f a - f b) := by linarith
  have heq := mul_right_cancel₀ (sub_ne_zero.mpr hne) hmul
  apply Fin.ext
  exact_mod_cast heq

/-- Nonconstant finite iid scores have maximal atom probability tending
to zero. No lattice assumption, central limit theorem, or additional
axiom is required for this qualitative result. -/
theorem maxAtom_tendsto_zero (p f : W → ℝ) (hp : IsPmf p)
    (a b : W) (ha : 0 < p a) (hb : 0 < p b) (hne : f a ≠ f b) :
    Tendsto (maxAtom p f) atTop (𝓝 0) := by
  classical
  let ℓ := ⨅ n, maxAtom p f n
  have hlim : Tendsto (maxAtom p f) atTop (𝓝 ℓ) :=
    tendsto_atTop_ciInf (maxAtom_anti p f hp)
      ⟨0,fun _ ⟨n,hn⟩ => hn ▸ maxAtom_nonneg p f hp n⟩
  have hℓ0 : 0 ≤ ℓ := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (maxAtom_nonneg p f hp))
  have hℓle (k : ℕ) : (k+1 : ℝ) * ℓ ≤ 1 := by
    let c := (min (p a) (p b))^k
    have hc : 0 < c := pow_pos (lt_min ha hb) k
    let A := Finset.univ.image (specialPrefix a b k)
    have hinj : Function.Injective (specialPrefix a b k) :=
      fun _ _ he => special_score_injective f a b hne k (congrArg (score f) he)
    have hcard : A.card = k+1 := by
      dsimp [A]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hscore : Set.InjOn (fun r : Fin k → W => score f r) (↑A : Set (Fin k → W)) := by
      intro r hr s hs he
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
      rw [special_score_injective f a b hne k he]
    have hweight : ∀ r ∈ A, c ≤ tupleLikelihood p k r := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      unfold tupleLikelihood
      have hbase : 0 ≤ min (p a) (p b) := (lt_min ha hb).le
      calc
        c = ∏ _j : Fin k, min (p a) (p b) := by simp [c]
        _ ≤ _ := by
          apply Finset.prod_le_prod₀ (fun _ _ => hbase)
          intro j _
          unfold specialPrefix
          split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
    have hbound (n : ℕ) := maxAtom_block p f hp k n A hscore c hc hweight
    have hleft : Tendsto (fun n => maxAtom p f (k+n)) atTop (𝓝 ℓ) := by
      simpa [Function.comp_def, Nat.add_comm] using hlim.comp (tendsto_add_atTop_nat k)
    have hright : Tendsto (fun n => maxAtom p f n -
        c * ((A.card : ℝ) * maxAtom p f n - 1)) atTop
        (𝓝 (ℓ - c * ((A.card : ℝ) * ℓ - 1))) :=
      hlim.sub (((hlim.const_mul (A.card : ℝ)).sub tendsto_const_nhds).const_mul c)
    have hle := le_of_tendsto_of_tendsto hleft hright (Filter.Eventually.of_forall hbound)
    rw [hcard, Nat.cast_add, Nat.cast_one] at hle
    by_contra! hgt
    have hpos := mul_pos hc (sub_pos.mpr hgt)
    linarith
  have hℓ : ℓ = 0 := by
    by_contra hne'
    have hpos : 0 < ℓ := lt_of_le_of_ne hℓ0 (Ne.symm hne')
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ℓ)
    have hk' : 1 < (k : ℝ)*ℓ := (div_lt_iff₀ hpos).mp hk
    have hh := hℓle k
    nlinarith
  rw [hℓ] at hlim
  exact hlim

theorem atom_tendsto_zero (p f : W → ℝ) (hp : IsPmf p)
    (a b : W) (ha : 0 < p a) (hb : 0 < p b) (hne : f a ≠ f b)
    (z : ℝ) :
    Tendsto (fun n => atom p f n z) atTop (𝓝 0) :=
  squeeze_zero (fun n => atom_nonneg p f hp n z)
    (fun n => atom_le_max p f hp n z) (maxAtom_tendsto_zero p f hp a b ha hb hne)

#print axioms atom_add
#print axioms maxAtom_block
#print axioms maxAtom_tendsto_zero
#print axioms atom_tendsto_zero

end AssemblyP1.FiniteIidAntiConcentration
