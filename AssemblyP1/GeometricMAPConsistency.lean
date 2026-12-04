import AssemblyP1.LengthPriorMAP
import AssemblyP1.CountableMAPConsistency
import AssemblyP1.OneSidedP2LengthWindow

/-! The fixed-truth consistency theorem for the actual rotation-class
prior and unrestricted oriented circular-genome candidate space. -/
namespace AssemblyP1.GeometricMAPConsistency

open LengthPriorMAP GenomeOrbitAdapter SourceFaithfulIs
open FiniteReadRecovery FiniteReadRecoveryGenome PopulationReduction
open MeasureTheory Filter IidStreamMeasure CountableMAPConsistency
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

def finSpelling {G : ℕ} (S : ZMod G → α) : Fin G → α :=
  fun i => S (i.val : ZMod G)

omit [Fintype α] [DecidableEq α] in
theorem zmod_window_eq {G L : ℕ} (hG : 0 < G) [NeZero G] (S : ZMod G → α)
    (z : ZMod G) :
    GenomeOrbitAdapter.window (L:=L) S z =
      OrientedRigidity.window hG (finSpelling S) ⟨z.val,ZMod.val_lt z⟩ := by
  funext i
  unfold GenomeOrbitAdapter.window OrientedRigidity.window OrientedRigidity.cyc finSpelling
  change S (z+(i.val:ZMod G)) = S (((z.val+i.val)%G:ℕ):ZMod G)
  rw [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val]

omit [Fintype α] in
theorem zmod_law_eq {G L : ℕ} (hG : 0 < G) [NeZero G] (S : ZMod G → α) :
    readPmf (L:=L) S = circularReadPMF (mkGenome hG (finSpelling S)) L := by
  classical
  funext w
  rw [circularReadPMF_eq_count]
  unfold readPmf mult
  change ((Finset.univ.filter (fun z : ZMod G => GenomeOrbitAdapter.window S z = w)).card:ℝ)/G =
    ((Finset.univ.filter (fun t : Fin G => OrientedRigidity.window hG (finSpelling S) t = w)).card:ℝ)/G
  have hcard :
      (Finset.univ.filter (fun z : ZMod G => GenomeOrbitAdapter.window S z = w)).card =
      (Finset.univ.filter (fun t : Fin G => OrientedRigidity.window hG (finSpelling S) t = w)).card := by
    apply Finset.card_bij (fun z _ => (⟨z.val,ZMod.val_lt z⟩ : Fin G))
    · intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [← zmod_window_eq hG S z]
      exact (Finset.mem_filter.mp hz).2
    · intro a ha b hb he
      exact ZMod.val_injective G (congrArg Fin.val he)
    · intro t ht
      let z : ZMod G := t.val
      have hz : z.val=t.val := by
        dsimp [z]
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt t.isLt]
      have ht' : (⟨z.val,ZMod.val_lt z⟩ : Fin G)=t := Fin.ext hz
      refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,ht'⟩
      rw [zmod_window_eq hG S z,ht']
      exact (Finset.mem_filter.mp ht).2
  rw [hcard]

/-- A rotation in the Fin-indexed structural theorem is equality in
the actual ZMod rotation quotient. -/
theorem fin_rotation_quotient_eq {G : ℕ} (hG : 0 < G) [NeZero G]
    (D S : ZMod G → α) (hrot : RotEquiv hG (finSpelling D) (finSpelling S)) :
    (Quotient.mk (rotSetoid α G) D) = Quotient.mk (rotSetoid α G) S := by
  obtain ⟨t,ht⟩ := hrot
  apply Quotient.sound
  refine ⟨(t:ZMod G),?_⟩
  funext z
  have hh := ht ⟨z.val,ZMod.val_lt z⟩
  change D (((z.val+t)%G:ℕ):ZMod G) = S (z.val:ZMod G) at hh
  rw [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] at hh
  exact hh.symm

def orbitOf (k : ℕ) (S : ZMod (k+1) → α) : OrbitSpace α :=
  ⟨k,Quotient.mk (rotSetoid α (k+1)) S⟩

noncomputable def orbitLaw (L : ℕ) (o : OrbitSpace α) : (Fin L → α) → ℝ :=
  orbitReadPmf (o.1+1) L o.2

theorem orbitLaw_isPmf (L : ℕ) (o : OrbitSpace α) : IsPmf (orbitLaw L o) := by
  constructor
  · intro w
    obtain ⟨k,c⟩ := o
    induction c using Quotient.inductionOn with
    | _ S =>
      change 0 ≤ readPmf S w
      unfold readPmf
      positivity
  · exact orbitReadPmf_sum_one _ _ _

theorem orbitLaw_mk (L k : ℕ) (S : ZMod (k+1) → α) :
    orbitLaw L (orbitOf k S) =
      circularReadPMF (mkGenome (by omega : 0 < k+1) (finSpelling S)) L :=
  zmod_law_eq (by omega) S

/-- Every distinct law-equivalent rotation class is at least twice as
long as the primitive-P2 truth, even without competitor P2. -/
theorem other_twin_ge_double (L k : ℕ) (hL : 2 ≤ L) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    (d : OrbitSpace α) (hd : d ≠ orbitOf k S)
    (hlaw : orbitLaw L d = orbitLaw L (orbitOf k S)) :
    2*(k+1) ≤ d.1+1 := by
  classical
  obtain ⟨m,o⟩ := d
  induction o using Quotient.inductionOn with
  | _ D =>
    change orbitLaw L (orbitOf m D) = orbitLaw L (orbitOf k S) at hlaw
    change 2*(k+1) ≤ m+1
    by_contra! hlt
    have hl := hlaw.symm
    rw [orbitLaw_mk,orbitLaw_mk] at hl
    obtain ⟨hlen,hrot⟩ := OneSidedP2LengthWindow.equal_read_laws_below_double
      (mkGenome (by omega : 0 < k+1) (finSpelling S))
      (mkGenome (by omega : 0 < m+1) (finSpelling D)) L hL hPrim hP2 hlt hl
    change k+1=m+1 at hlen
    have hm : m=k := by omega
    subst m
    have hr : RotEquiv (by omega : 0 < k+1) (finSpelling D) (finSpelling S) := hrot
    exact hd (congrArg (Sigma.mk (β:=OrbitAt α) k) (fin_rotation_quotient_eq (by omega) D S hr))

theorem twin_lower_weight (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1)
    (L k : ℕ) (hL : 2 ≤ L) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    (d : OrbitSpace α) (hd : d ≠ orbitOf k S)
    (hlaw : orbitLaw L d = orbitLaw L (orbitOf k S)) :
    orbitWeight β d < orbitWeight β (orbitOf k S) := by
  have hh := other_twin_ge_double L k hL S hPrim hP2 d hd hlaw
  have hlen : k+1 < d.1+1 := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hlen.le
  have hj0 : j ≠ 0 := by omega
  change β^(d.1+1) < β^(k+1)
  rw [hj,pow_add]
  have h := mul_lt_mul_of_pos_left (pow_lt_one₀ hβ.le hβ1 hj0) (pow_pos hβ (k+1))
  simpa using h

/-- Almost surely the true rotation class is the unique exact MAP
estimate for every sufficiently large number of oriented iid reads. -/
theorem fixed_truth_eventual_MAP (β : ℝ) (hβ : 0 < β)
    (hq : 2 ≤ Fintype.card α) (hgeom : (Fintype.card α:ℝ)*β < 1)
    (L k : ℕ) (hL : 2 ≤ L) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    [MeasurableSpace (Fin L → α)] [MeasurableSingletonClass (Fin L → α)] :
    ∀ᵐ x ∂streamMeasure (orbitLaw L (orbitOf k S)) (orbitLaw_isPmf L _),
      ∃ N : ℕ, ∀ n ≥ N, ∀ d : OrbitSpace α, d ≠ orbitOf k S →
        orbitScore β L n (readPrefix n x) d <
          orbitScore β L n (readPrefix n x) (orbitOf k S) := by
  have hβ1 : β < 1 := by
    have hq' : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hq
    nlinarith
  have : Countable (OrbitSpace α) := by unfold OrbitSpace; infer_instance
  exact ae_eventual_unique_MAP (orbitLaw L) (orbitLaw_isPmf L) (orbitWeight β)
    (fun o => pow_nonneg hβ.le _) (orbitWeight_summable β hβ hgeom)
    (orbitOf k S) (pow_pos hβ _)
    (twin_lower_weight β hβ hβ1 L k hL S hPrim hP2)

/-- The normalization of the actual geometric class weights is a proper
prior; no spelling multiplicity is included. -/
noncomputable def geometricPrior (β : ℝ) (o : OrbitSpace α) : ℝ :=
  orbitWeight β o / (∑' d : OrbitSpace α, orbitWeight β d)

theorem prior_normalizer_pos (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α:ℝ)*β < 1) (s : OrbitSpace α) :
    0 < ∑' d : OrbitSpace α, orbitWeight β d :=
  (orbitWeight_summable β hβ hgeom).tsum_pos (fun _o => pow_nonneg hβ.le _) s (pow_pos hβ _)

theorem geometricPrior_sum_one (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α:ℝ)*β < 1) (s : OrbitSpace α) :
    ∑' o : OrbitSpace α, geometricPrior β o = 1 := by
  unfold geometricPrior
  rw [tsum_div_const]
  exact div_self (prior_normalizer_pos β hβ hgeom s).ne'

/-- The posterior is the normalized score; every positive true
likelihood makes its normalizing marginal positive. -/
noncomputable def orbitPosterior (β : ℝ) (L n : ℕ)
    (r : Fin n → Fin L → α) (d : OrbitSpace α) : ℝ :=
  orbitScore β L n r d / (∑' e, orbitScore β L n r e)

theorem orbitScore_nonneg (β : ℝ) (hβ : 0 < β) (L n : ℕ)
    (r : Fin n → Fin L → α) (d : OrbitSpace α) :
    0 ≤ orbitScore β L n r d :=
  mul_nonneg (pow_nonneg hβ.le _) (tupleLikelihood_nonneg _ _ r (orbitLaw_isPmf L d).1)

theorem marginal_pos_of_true_likelihood (β : ℝ) (hβ : 0 < β)
    (hgeom : (Fintype.card α:ℝ)*β < 1) (L n : ℕ)
    (r : Fin n → Fin L → α) (s : OrbitSpace α)
    (hs : 0 < tupleLikelihood (orbitLaw L s) n r) :
    0 < ∑' d, orbitScore β L n r d :=
  (orbitScore_summable β hβ hgeom L n r).tsum_pos
    (orbitScore_nonneg β hβ L n r) s (mul_pos (pow_pos hβ _) hs)

/-- Normalized-posterior form of the manuscript theorem. Along almost
every true iid stream the posterior is defined at every prefix and
the true rotation class is its unique mode eventually. -/
theorem fixed_truth_eventual_posterior_MAP (β : ℝ) (hβ : 0 < β)
    (hq : 2 ≤ Fintype.card α) (hgeom : (Fintype.card α:ℝ)*β < 1)
    (L k : ℕ) (hL : 2 ≤ L) (S : ZMod (k+1) → α)
    (hPrim : PopulationReduction.IsPrimitive (finSpelling S))
    (hP2 : P2 (by omega : 0 < k+1) L (finSpelling S))
    [MeasurableSpace (Fin L → α)] [MeasurableSingletonClass (Fin L → α)] :
    ∀ᵐ x ∂streamMeasure (orbitLaw L (orbitOf k S)) (orbitLaw_isPmf L _),
      (∀ n, 0 < ∑' d, orbitScore β L n (readPrefix n x) d) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ d : OrbitSpace α, d ≠ orbitOf k S →
        orbitPosterior β L n (readPrefix n x) d <
          orbitPosterior β L n (readPrefix n x) (orbitOf k S) := by
  filter_upwards [fixed_truth_eventual_MAP β hβ hq hgeom L k hL S hPrim hP2,
    ae_positive_likelihood (orbitLaw L (orbitOf k S)) (orbitLaw_isPmf L _)] with x hx hp
  have hm (n : ℕ) := marginal_pos_of_true_likelihood β hβ hgeom L n
    (readPrefix n x) (orbitOf k S) (hp n)
  obtain ⟨N,hN⟩ := hx
  exact ⟨hm,N,fun n hn d hd => div_lt_div_of_pos_right (hN n hn d hd) (hm n)⟩

#print axioms geometricPrior_sum_one
#print axioms fixed_truth_eventual_posterior_MAP
#print axioms other_twin_ge_double
#print axioms fixed_truth_eventual_MAP

end AssemblyP1.GeometricMAPConsistency
