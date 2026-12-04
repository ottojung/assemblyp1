import AssemblyP1.GeometricMAPConsistency

/-! The finite length-window estimator on actual rotation classes.
Only the truth is primitive P2; candidates have no structural restriction. -/
namespace AssemblyP1.BoundedLengthOrbitML

open LengthPriorMAP GeometricMAPConsistency GenomeOrbitAdapter
open SourceFaithfulIs FiniteReadRecovery FiniteReadRecoveryGenome
open PopulationReduction MeasureTheory IidStreamMeasure CountableMAPConsistency
open Finset
open scoped BigOperators Classical

variable {α : Type} [Fintype α] [DecidableEq α]

def BoundedOrbit (α : Type) [Fintype α] [DecidableEq α] (B : ℕ) :=
  Σ k : Fin B, OrbitAt α k.val

instance (B : ℕ) : Fintype (BoundedOrbit α B) := by
  unfold BoundedOrbit
  infer_instance

def forgetBound {B : ℕ} (o : BoundedOrbit α B) : OrbitSpace α :=
  ⟨o.1.val,o.2⟩

def truthBounded (B k : ℕ) (hk : k < B) (S : ZMod (k+1) → α) :
    BoundedOrbit α B := ⟨⟨k,hk⟩,Quotient.mk (rotSetoid α (k+1)) S⟩

theorem forgetBound_injective (B : ℕ) :
    Function.Injective (forgetBound (α:=α) (B:=B)) := by
  intro a b h
  obtain ⟨i,oa⟩ := a
  obtain ⟨j,ob⟩ := b
  have he : i.val=j.val := congrArg Sigma.fst h
  have hij : i=j := Fin.ext he
  subst j
  have hs : oa=ob := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  subst ob
  rfl

noncomputable def boundedLaw (L B : ℕ) (o : BoundedOrbit α B) : (Fin L → α) → ℝ :=
  orbitLaw L (forgetBound o)

theorem boundedLaw_isPmf (L B : ℕ) (o : BoundedOrbit α B) :
    IsPmf (boundedLaw L B o) := orbitLaw_isPmf L _

theorem bounded_truth_distinct (L B k : ℕ) (hL : 2 ≤ L)
    (hk : k < B) (hB : B < 2*(k+1)) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    (d : BoundedOrbit α B) (hd : d ≠ truthBounded B k hk S) :
    boundedLaw L B d ≠ boundedLaw L B (truthBounded B k hk S) := by
  intro he
  have hne : forgetBound d ≠ orbitOf k S := fun h =>
    hd (forgetBound_injective B h)
  have hh := other_twin_ge_double L k hL S hPrim hP2 (forgetBound d) hne he
  change 2*(k+1) ≤ d.1.val+1 at hh
  have := d.1.isLt
  omega

/-- Exact ML on the full bounded rotation-class space attains a maximum
for every finite read sample. -/
theorem exists_bounded_ML (L B k n : ℕ) (hk : k < B) (S : ZMod (k+1) → α)
    (r : Fin n → Fin L → α) :
    ∃ m : BoundedOrbit α B, ∀ d : BoundedOrbit α B,
      tupleLikelihood (boundedLaw L B d) n r ≤ tupleLikelihood (boundedLaw L B m) n r := by
  classical
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (BoundedOrbit α B))
    (fun d => tupleLikelihood (boundedLaw L B d) n r) ⟨truthBounded B k hk S,Finset.mem_univ _⟩
  exact ⟨m,fun d => hm d (Finset.mem_univ _)⟩

/-- The actual finite length-window ML estimator eventually recovers
the truth almost surely, with no P2 assumption on competitors. -/
theorem ae_bounded_ML_unique (L B k : ℕ) (hL : 2 ≤ L)
    (hk : k < B) (hB : B < 2*(k+1)) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    [MeasurableSpace (Fin L → α)] [MeasurableSingletonClass (Fin L → α)] :
    ∀ᵐ x ∂streamMeasure (boundedLaw L B (truthBounded B k hk S)) (boundedLaw_isPmf L B _),
      ∃ N : ℕ, ∀ n ≥ N, ∀ d : BoundedOrbit α B, d ≠ truthBounded B k hk S →
        tupleLikelihood (boundedLaw L B d) n (readPrefix n x) <
          tupleLikelihood (boundedLaw L B (truthBounded B k hk S)) n (readPrefix n x) := by
  have h := ae_eventual_unique_MAP (boundedLaw L B) (boundedLaw_isPmf L B)
    (fun _ => (1:ℝ)) (fun _ => zero_le_one)
    (hasSum_fintype (fun _ : BoundedOrbit α B => (1:ℝ))).summable
    (truthBounded B k hk S) zero_lt_one
    (fun d hd he => False.elim (bounded_truth_distinct L B k hL hk hB S hPrim hP2 d hd he))
  simpa only [one_mul] using h

/-- The pairwise gap on the actual bounded rotation class. -/
theorem bounded_gap (L B k : ℕ) (hL : 2 ≤ L)
    (hk : k < B) (hB : B < 2*(k+1)) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    (d : BoundedOrbit α B) (hd : d ≠ truthBounded B k hk S) :
    1/(8*((k+1:ℕ):ℝ)^2*(B:ℝ)^2) ≤
      1-hellinger (boundedLaw L B (truthBounded B k hk S)) (boundedLaw L B d) := by
  have hne := bounded_truth_distinct L B k hL hk hB S hPrim hP2 d hd
  obtain ⟨m,o⟩ := d
  induction o using Quotient.inductionOn with
  | _ D =>
    have he : boundedLaw L B (truthBounded B k hk S) =
        circularReadPMF (mkGenome (by omega : 0 < k+1) (finSpelling S)) L :=
      orbitLaw_mk L k S
    have hd' : boundedLaw L B ⟨m,Quotient.mk _ D⟩ =
        circularReadPMF (mkGenome (by omega : 0 < m.val+1) (finSpelling D)) L :=
      orbitLaw_mk L m.val D
    rw [he,hd'] at hne ⊢
    let T := mkGenome (by omega : 0 < k+1) (finSpelling S)
    let U := mkGenome (by omega : 0 < m.val+1) (finSpelling D)
    obtain ⟨w,hw⟩ := PrimitiveP2UniformSeparation.readLaw_separation T U L (Ne.symm hne)
    have hh := PrimitiveP2UniformSeparation.one_sub_hellinger_ge_of_gap _ _
      (circularReadPMF_isPmf T L) (circularReadPMF_isPmf U L) _ _
      (by exact_mod_cast T.len_pos) (by exact_mod_cast U.len_pos) w hw
    apply le_trans _ hh
    have hT : 0 < (T.len:ℝ) := by exact_mod_cast T.len_pos
    have hU : 0 < (U.len:ℝ) := by exact_mod_cast U.len_pos
    have hUB : (U.len:ℝ) ≤ B := by
      have hh : U.len ≤ B := by change m.val+1 ≤ B; omega
      exact_mod_cast hh
    have hp := mul_le_mul_of_nonneg_left hUB hT.le
    have hsq := pow_le_pow_left₀ (mul_nonneg hT.le hU.le) hp 2
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_pow] at hsq
    rw [mul_pow]
    have hlen : (T.len:ℝ) = ((k+1:ℕ):ℝ) := rfl
    rw [mul_pow] at hsq
    rw [hlen] at hsq ⊢
    nlinarith
/-- The finite sample error bound for the entire bounded rotation class,
with the truth excluded from the count of competitors. -/
theorem bounded_ML_error (L B k n : ℕ) (hL : 2 ≤ L)
    (hk : k < B) (hB : B < 2*(k+1)) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S)) :
    eventProb (boundedLaw L B (truthBounded B k hk S)) n
      (fun r => ∃ d : BoundedOrbit α B, d ≠ truthBounded B k hk S ∧
        tupleLikelihood (boundedLaw L B (truthBounded B k hk S)) n r ≤
        tupleLikelihood (boundedLaw L B d) n r) ≤
      ((Fintype.card (BoundedOrbit α B)-1 : ℕ):ℝ) *
        Real.exp (-(n:ℝ)/(8*((k+1:ℕ):ℝ)^2*(B:ℝ)^2)) := by
  classical
  let s := truthBounded B k hk S
  let p := boundedLaw L B s
  let C := (Finset.univ : Finset (BoundedOrbit α B)).erase s
  let Θ := C.image (boundedLaw L B)
  let t : ℝ := 1/(8*((k+1:ℕ):ℝ)^2*(B:ℝ)^2)
  have hEq : (fun r => ∃ d : BoundedOrbit α B, d ≠ s ∧
      tupleLikelihood p n r ≤ tupleLikelihood (boundedLaw L B d) n r) =
      wrongEvent p Θ n := by
    funext r
    apply propext
    constructor
    · rintro ⟨d,hd,hr⟩
      exact ⟨boundedLaw L B d,Finset.mem_image.mpr ⟨d,by simp [C,hd],rfl⟩,hr⟩
    · rintro ⟨q,hq,hr⟩
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨d,(Finset.mem_erase.mp hd).1,hr⟩
  have hρ : ∀ q ∈ Θ, hellinger p q ≤ 1-t := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
    have hh := bounded_gap L B k hL hk hB S hPrim hP2 d (Finset.mem_erase.mp hd).1
    change t ≤ 1-hellinger p (boundedLaw L B d) at hh
    linarith
  have hq : ∀ q ∈ Θ, IsPmf q := by
    intro q hq
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hq
    exact boundedLaw_isPmf L B d
  have hG : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos k)
  have hB1 : (1:ℝ) ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have ht : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<8*((k+1:ℕ):ℝ)^2*(B:ℝ)^2)).mpr
    have hG2 := one_le_pow₀ hG (n:=2)
    have hB2 := one_le_pow₀ hB1 (n:=2)
    nlinarith [mul_le_mul hG2 hB2 (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤((k+1:ℕ):ℝ)^2)]
  have hpow : (1-t)^n ≤ Real.exp (-(n:ℝ)*t) := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr ht) (Real.one_sub_le_exp_neg t) n
    rw [← Real.exp_nat_mul] at h
    convert h using 2
    ring
  have hC : C.card = Fintype.card (BoundedOrbit α B)-1 := by simp [C]
  have hcard : (Θ.card:ℝ) ≤ (C.card:ℝ) := by exact_mod_cast Finset.card_image_le
  change eventProb p n _ ≤ _
  calc
    _ = eventProb p n (wrongEvent p Θ n) := by
      unfold eventProb
      apply Finset.sum_congr rfl
      intro r _
      have he := congrFun hEq r
      by_cases h : wrongEvent p Θ n r
      · have h' : ∃ d : BoundedOrbit α B, d ≠ s ∧
            tupleLikelihood p n r ≤ tupleLikelihood (boundedLaw L B d) n r :=
          he.mpr h
        rw [ite_eq_left h',ite_eq_left h]
      · have h' : ¬ ∃ d : BoundedOrbit α B, d ≠ s ∧
            tupleLikelihood p n r ≤ tupleLikelihood (boundedLaw L B d) n r :=
          fun hd => h (he.mp hd)
        rw [ite_eq_right h',ite_eq_right h]
    _ ≤ (Θ.card:ℝ)*(1-t)^n :=
      eventProb_wrong_le_card p Θ n (1-t) (boundedLaw_isPmf L B s) hq hρ
    _ ≤ (Θ.card:ℝ)*Real.exp (-(n:ℝ)*t) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ (C.card:ℝ)*Real.exp (-(n:ℝ)*t) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = _ := by rw [hC]; simp [t,div_eq_mul_inv]

#print axioms bounded_ML_error
#print axioms bounded_gap
#print axioms exists_bounded_ML
#print axioms ae_bounded_ML_unique

end AssemblyP1.BoundedLengthOrbitML
