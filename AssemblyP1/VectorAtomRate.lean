import AssemblyP1.IndependentScoreAntiConcentration
import AssemblyP1.FiniteIidAntiConcentration

/-! From rectangular independent score blocks to arbitrary iid sample
sizes. No local limit theorem is needed. -/
namespace AssemblyP1.VectorAtomRate

open Finset FiniteReadRecovery FiniteIidAntiConcentration
open FiniteProductMass IndependentScoreAntiConcentration PairMaskLaw
open scoped BigOperators Classical Topology

variable {W M : Type*} [Fintype W] [DecidableEq W] [AddCommGroup M] [Module ℚ M]

omit [Fintype W] [DecidableEq W] in
def vectorScore (Y : W → M) {n : ℕ} (r : Fin n → W) : M := ∑ i, Y (r i)

noncomputable def vectorAtom (p : W → ℝ) (Y : W → M) (n : ℕ) (z : M) : ℝ :=
  eventProb p n (fun r => vectorScore Y r = z)

omit [DecidableEq W] [Module ℚ M] in
/-- Exact convolution in a vector-valued additive score. -/
theorem vectorAtom_add (p : W → ℝ) (Y : W → M) (k n : ℕ) (z : M) :
    vectorAtom p Y (k+n) z =
      ∑ r : Fin k → W, tupleLikelihood p k r * vectorAtom p Y n (z-vectorScore Y r) := by
  classical
  unfold vectorAtom eventProb
  rw [← (splitEquiv (W := W) k n).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hscore : vectorScore Y (Fin.append r s) = vectorScore Y r + vectorScore Y s := by
    unfold vectorScore
    rw [Fin.sum_univ_add]
    simp
  have hlik : tupleLikelihood p (k+n) (Fin.append r s) =
      tupleLikelihood p k r * tupleLikelihood p n s := by
    unfold tupleLikelihood
    rw [Fin.prod_univ_add]
    simp
  change (if vectorScore Y (Fin.append r s) = z then tupleLikelihood p (k+n) (Fin.append r s) else 0) = _
  rw [hscore,hlik]
  have he : vectorScore Y r + vectorScore Y s = z ↔ vectorScore Y s = z-vectorScore Y r := by
    constructor
    · intro h
      exact (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h))
    · intro h
      simpa [add_comm] using (eq_sub_iff_add_eq.mp h)
  rw [if_congr he rfl rfl]
  split_ifs <;> ring

def gridEquiv (d k : ℕ) : (Fin d → Fin k → W) ≃ (Fin (d*k) → W) where
  toFun r i := r (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun r j i := r (finProdFinEquiv (j,i))
  left_inv r := by
    funext j i
    simp
  right_inv r := by
    funext i
    change r (finProdFinEquiv (finProdFinEquiv.symm i)) = r i
    rw [Equiv.apply_symm_apply]

omit [Fintype W] [DecidableEq W] [Module ℚ M] in
theorem gridEquiv_score (Y : W → M) (d k : ℕ) (r : Fin d → Fin k → W) :
    vectorScore Y (gridEquiv d k r) = gridScore Y r := by
  unfold vectorScore gridScore
  rw [← (finProdFinEquiv (m:=d) (n:=k)).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change Y (r (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2) = Y (r j i)
  rw [Equiv.symm_apply_apply]

omit [Fintype W] [DecidableEq W] in
theorem gridEquiv_weight (p : W → ℝ) (d k : ℕ) (r : Fin d → Fin k → W) :
    tupleLikelihood p (d*k) (gridEquiv d k r) =
      weight (fun _ : Fin d => weight (fun _ : Fin k => p)) r := by
  unfold tupleLikelihood weight
  rw [← (finProdFinEquiv (m:=d) (n:=k)).prod_comp,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  change p (r (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2) = p (r j i)
  rw [Equiv.symm_apply_apply]

theorem vectorAtom_rectangle (p : W → ℝ) (Y : W → M) (d k : ℕ)
    (a : Fin d → W) (b : W) (hp : IsPmf p) (ha : ∀ j, 0 < p (a j)) (hb : 0 < p b)
    (hLI : LinearIndependent ℚ (fun j => Y (a j)-Y b)) (z : M) :
    vectorAtom p Y (d*k) z ≤
      ∏ j, Real.sqrt (2 / (((k:ℝ)+1)*maskLaw p (a j) b none)) := by
  classical
  unfold vectorAtom eventProb
  rw [← (gridEquiv (W:=W) d k).sum_comp]
  simp_rw [gridEquiv_score,gridEquiv_weight]
  exact rectangle_bound p Y a b hp.1 hp.2 ha hb hLI k z

/-- For arbitrary positive n, divide the draws into d equal blocks and
a remainder. Conditioning on the remainder cannot increase the bound. -/
theorem vectorAtom_rate (p : W → ℝ) (Y : W → M) (d : ℕ) (hd : 0 < d)
    (a : Fin d → W) (b : W) (hp : IsPmf p) (ha : ∀ j, 0 < p (a j)) (hb : 0 < p b)
    (hLI : LinearIndependent ℚ (fun j => Y (a j)-Y b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ z : M,
      vectorAtom p Y n z ≤ C * (n:ℝ)^(-(d:ℝ)/2) := by
  classical
  let θ (j : Fin d) := maskLaw p (a j) b none
  have hθ (j : Fin d) : 0 < θ j := mask_active_pos p (a j) b (ha j) hb
  let C := ∏ j : Fin d, Real.sqrt (2*(d:ℝ)/θ j)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hC : 0 < C := by
    dsimp [C]
    apply Finset.prod_pos
    intro j _
    have hj := hθ j
    exact Real.sqrt_pos_of_pos (by positivity)
  refine ⟨C,hC,?_⟩
  intro n hn z
  let k := n/d
  let R := ∏ j : Fin d, Real.sqrt (2/(((k:ℝ)+1)*θ j))
  have hrem : n % d + d*k = n := by
    dsimp [k]; exact Nat.mod_add_div n d
  have hrect (v : M) : vectorAtom p Y (d*k) v ≤ R :=
    vectorAtom_rectangle p Y d k a b hp ha hb hLI v
  have hfull : vectorAtom p Y n z ≤ R := by
    calc
      _ = vectorAtom p Y (n%d+d*k) z := congrArg (fun x => vectorAtom p Y x z) hrem.symm
      _ = ∑ r : Fin (n%d) → W, tupleLikelihood p (n%d) r *
          vectorAtom p Y (d*k) (z-vectorScore Y r) := vectorAtom_add p Y _ _ _
      _ ≤ ∑ r : Fin (n%d) → W, tupleLikelihood p (n%d) r * R :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hrect _) (tupleLikelihood_nonneg p _ r hp.1))
      _ = R := by rw [← Finset.sum_mul,sum_tupleLikelihood,hp.2,one_pow,one_mul]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hnk : (n:ℝ) ≤ (d:ℝ)*((k:ℝ)+1) := by
    have hh : n ≤ d*(k+1) := Nat.le_of_lt (Nat.lt_mul_div_succ n hd)
    exact_mod_cast hh
  have hterm (j : Fin d) :
      Real.sqrt (2/(((k:ℝ)+1)*θ j)) ≤ Real.sqrt (2*(d:ℝ)/θ j)/Real.sqrt (n:ℝ) := by
    have hj := hθ j
    rw [← Real.sqrt_div (by positivity : 0 ≤ 2*(d:ℝ)/θ j)]
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ (by positivity : 0 < ((k:ℝ)+1)*θ j)).mpr
    have hcancel : (2*(d:ℝ)/θ j/(n:ℝ))*(((k:ℝ)+1)*θ j) =
        2*((d:ℝ)*((k:ℝ)+1))/(n:ℝ) := by
      field_simp [hj.ne',hnR.ne']
    rw [hcancel]
    apply (le_div_iff₀ hnR).mpr
    linarith
  have hpow : (Real.sqrt (n:ℝ))^d = (n:ℝ)^((d:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc
    _ ≤ R := hfull
    _ ≤ ∏ j : Fin d, Real.sqrt (2*(d:ℝ)/θ j)/Real.sqrt (n:ℝ) := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact Real.sqrt_nonneg _
      · intro j _
        exact hterm j
    _ = C/(Real.sqrt (n:ℝ))^d := by
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = _ := by
      rw [hpow,show -(d:ℝ)/2 = -((d:ℝ)/2) by ring,Real.rpow_neg (by positivity)]
      rw [div_eq_mul_inv]

#print axioms vectorAtom_rate

end AssemblyP1.VectorAtomRate
