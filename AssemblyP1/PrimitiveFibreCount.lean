import AssemblyP1.SpectrumBEST

/-! # Primitive rotation classes and Möbius enumeration

The count uses the same circular genomes and rotation action as
SpectrumFibreBurnside. The divisor inclusion-exclusion is applied to
each individual spelling's actual rotation stabilizer.
-/
namespace AssemblyP1.PrimitiveFibreCount
open SpectrumFibreBurnside GenomeSpectrumFibre GenomeOrbitAdapter GeometricMAPConsistency
open ArithmeticFunction
open scoped Classical BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

variable {α : Type} [Fintype α] [DecidableEq α]

def PrimitiveFibre (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) :=
  {S : Fibre G L c // PopulationReduction.IsPrimitive (finSpelling S.val)}

noncomputable instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype (PrimitiveFibre G L c) := by
  unfold PrimitiveFibre
  infer_instance

omit [Fintype α] in
theorem primitive_vadd {G L : ℕ} [NeZero G] {c : (Fin L → α) → ℕ}
    (S : Fibre G L c) (hS : PopulationReduction.IsPrimitive (finSpelling S.val))
    (j : ZMod G) : PopulationReduction.IsPrimitive (finSpelling (j +ᵥ S).val) := by
  apply (primitive_iff_free_rotations _).mpr
  intro k hk
  have he : rotWord S.val k = S.val := by
    change rotWord (rotWord S.val j) k = rotWord S.val j at hk
    have hh := congrArg (fun W => rotWord W (-j)) hk
    simp only [rotWord_add] at hh
    rw [show (j+k)+ -j = k by abel,add_neg_cancel,rotWord_zero] at hh
    exact hh
  exact (primitive_iff_free_rotations _).mp hS k he

instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    AddAction (ZMod G) (PrimitiveFibre G L c) where
  vadd j S := ⟨j +ᵥ S.val,primitive_vadd S.val S.property j⟩
  zero_vadd S := Subtype.ext (zero_vadd _ S.val)
  add_vadd j k S := Subtype.ext (add_vadd j k S.val)

/-- Actual rotation classes of primitive spellings. -/
def PrimitiveOrbit (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) :=
  Quotient (AddAction.orbitRel (ZMod G) (PrimitiveFibre G L c))

noncomputable instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype (PrimitiveOrbit G L c) := by
  unfold PrimitiveOrbit
  infer_instance

/-- A primitive orbit contains exactly G linear spellings. -/
theorem primitive_linear_card {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype.card (PrimitiveFibre G L c) = Fintype.card (PrimitiveOrbit G L c)*G := by
  classical
  have he := Fintype.card_congr (AddAction.selfEquivSigmaOrbits (ZMod G) (PrimitiveFibre G L c))
  rw [Fintype.card_sigma] at he
  have h (o : PrimitiveOrbit G L c) :
      Fintype.card (AddAction.orbit (ZMod G) o.out) = G := by
    have hs : Fintype.card (AddAction.stabilizer (ZMod G) o.out) = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨0,(AddAction.stabilizer (ZMod G) o.out).zero_mem⟩,?_⟩
      intro j
      apply Subtype.ext
      have hf := (primitive_iff_free_rotations _).mp o.out.property
      exact hf j.val (congrArg (fun S : PrimitiveFibre G L c => S.val.val) j.property)
    have hh := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (ZMod G) o.out
    rwa [hs,mul_one,ZMod.card] at hh
  change _ = _ at he
  rw [he]
  change (∑ o : PrimitiveOrbit G L c, Fintype.card (AddAction.orbit (ZMod G) o.out)) = _
  simp_rw [h]
  simp

omit [Fintype α] [DecidableEq α] in
/-- Divisor d corresponds to the rotation by G/d starts. -/
theorem order_divisor_rotation {G d : ℕ} [NeZero G] (hd : d ∈ G.divisors) :
    addOrderOf ((G/d:ℕ):ZMod G) = d := by
  have hdvd := Nat.dvd_of_mem_divisors hd
  rw [ZMod.addOrderOf_coe _ (NeZero.ne G),Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),
    Nat.div_div_self hdvd (NeZero.ne G)]

omit [Fintype α] in
/-- The actual fixing rotations form a cyclic subgroup, so a rotation
of order d fixes the word precisely when d divides the stabilizer size. -/
theorem fixed_iff_dvd_stabilizer {G L : ℕ} [NeZero G] {c : (Fin L → α) → ℕ}
    (S : Fibre G L c) (j : ZMod G) :
    j +ᵥ S = S ↔ addOrderOf j ∣ Nat.card (AddAction.stabilizer (ZMod G) S) := by
  rw [← AddAction.mem_stabilizer_iff,← AddSubgroup.zmultiples_le,
    IsAddCyclic.addSubgroup_le_iff_card_dvd,Nat.card_zmultiples]

omit [Fintype α] in
theorem primitive_iff_stabilizer_one {G L : ℕ} [NeZero G] {c : (Fin L → α) → ℕ}
    (S : Fibre G L c) :
    PopulationReduction.IsPrimitive (finSpelling S.val) ↔
      Nat.card (AddAction.stabilizer (ZMod G) S) = 1 := by
  rw [Nat.card_eq_fintype_card]
  constructor
  · exact primitive_stabilizer_card_one c S
  · intro h
    obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
    apply (primitive_iff_free_rotations _).mpr
    intro j hj
    let a : AddAction.stabilizer (ZMod G) S := ⟨j,Subtype.ext hj⟩
    let z : AddAction.stabilizer (ZMod G) S := 0
    exact congrArg Subtype.val ((hx a).trans (hx z).symm)

theorem moebius_indicator (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n=1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]

omit [Fintype α] in
/-- Inclusion-exclusion on the exact stabilizer of one spelling. -/
theorem spelling_moebius_indicator {G L : ℕ} [NeZero G] {c : (Fin L → α) → ℕ}
    (S : Fibre G L c) :
    (∑ d ∈ G.divisors, if ((G/d:ℕ):ZMod G) +ᵥ S = S then moebius d else 0) =
      if PopulationReduction.IsPrimitive (finSpelling S.val) then 1 else 0 := by
  let m := Nat.card (AddAction.stabilizer (ZMod G) S)
  have hm : 0 < m := Nat.card_pos
  have hmd : m ∣ G := by
    have h := (AddAction.stabilizer (ZMod G) S).card_addSubgroup_dvd_card
    rw [show Nat.card (ZMod G) = G by rw [Nat.card_eq_fintype_card,ZMod.card]] at h
    exact h
  have he : ∑ d ∈ G.divisors, (if ((G/d:ℕ):ZMod G) +ᵥ S = S then moebius d else 0) =
      ∑ d ∈ G.divisors, if d ∣ m then moebius d else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [fixed_iff_dvd_stabilizer,order_divisor_rotation hd]
    simp [m]
  rw [he,← Finset.sum_filter]
  have hfilter : G.divisors.filter (fun d => d ∣ m) = m.divisors := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨_,h⟩
      exact ⟨h,hm.ne'⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨dvd_trans h hmd,NeZero.ne G⟩,h⟩
  rw [hfilter,moebius_indicator,primitive_iff_stabilizer_one]
  simp [m]

/-- The Möbius formula first counts primitive linear words, without any
assumed primitive-root decomposition. -/
theorem primitive_linear_moebius {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    (Fintype.card (PrimitiveFibre G L c):ℤ) =
      ∑ d ∈ G.divisors, moebius d * (dividedCount G L c d:ℤ) := by
  classical
  have he : (Fintype.card (PrimitiveFibre G L c):ℤ) =
      ∑ S : Fibre G L c, if PopulationReduction.IsPrimitive (finSpelling S.val) then 1 else 0 := by
    have hcard := Fintype.card_subtype (fun S : Fibre G L c => PopulationReduction.IsPrimitive (finSpelling S.val))
    change Fintype.card (PrimitiveFibre G L c) = _ at hcard
    rw [hcard,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp
  rw [he]
  simp_rw [← spelling_moebius_indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hfix : (Fintype.card (AddAction.fixedBy (Fibre G L c) ((G/d:ℕ):ZMod G)):ℤ) =
      ∑ S : Fibre G L c, if ((G/d:ℕ):ZMod G) +ᵥ S = S then 1 else 0 := by
    rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : ((G/d:ℕ):ZMod G) +ᵥ S = S <;> simp [AddAction.mem_fixedBy,hs]
  rw [fixed_card_eq_dividedCount,order_divisor_rotation hd] at hfix
  rw [hfix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

/-- Exact count of primitive rotation classes at any positive length.
Incompatible divisors contribute zero. -/
theorem primitive_orbit_moebius_raw {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    (Fintype.card (PrimitiveOrbit G L c):ℤ)*G =
      ∑ d ∈ G.divisors, moebius d * (dividedCount G L c d:ℤ) := by
  rw [← Nat.cast_mul,← primitive_linear_card c]
  exact primitive_linear_moebius c

/-- Divisors incompatible with the complete spectrum contribute zero,
so the relevant divisor lattice is the gcd of the spectrum. -/
theorem primitive_orbit_moebius_gcd_raw {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hsum : ∑ w, c w=G) :
    (Fintype.card (PrimitiveOrbit G L c):ℤ)*G =
      ∑ d ∈ (spectrumGcd c).divisors, moebius d * (dividedCount G L c d:ℤ) := by
  rw [primitive_orbit_moebius_raw]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd)
      (spectrumGcd_dvd_length c hsum),NeZero.ne G⟩
  · intro d _ hd
    have hn : ¬ (∀ w, d ∣ c w) := by
      intro h
      exact hd (Nat.mem_divisors.mpr ⟨(dvd_spectrumGcd_iff c).mpr h,
        (spectrumGcd_pos c (Nat.pos_of_ne_zero (NeZero.ne G)) hsum).ne'⟩)
    rw [dividedCount,dite_eq_right (fun hh => hn hh.2),Nat.cast_zero,mul_zero]

/-- The normalized Möbius formula counts primitive orbits themselves,
not linear spellings or all rotation classes. -/
theorem primitive_orbit_moebius {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hsum : ∑ w, c w=G) :
    (Fintype.card (PrimitiveOrbit G L c):ℚ) =
      ∑ d ∈ (spectrumGcd c).divisors, (moebius d:ℚ)/d *
        linearWeight (G/d) L (fun w => c w/d) := by
  have hraw := primitive_orbit_moebius_gcd_raw c hsum
  have hq : (Fintype.card (PrimitiveOrbit G L c):ℚ)*G =
      ∑ d ∈ (spectrumGcd c).divisors, (moebius d:ℚ)*(dividedCount G L c d:ℚ) := by
    exact_mod_cast hraw
  have hG : 0 < G := Nat.pos_of_ne_zero (NeZero.ne G)
  have hGq : (G:ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  have h1 : (Fintype.card (PrimitiveOrbit G L c):ℚ) =
      ∑ d ∈ (spectrumGcd c).divisors, (moebius d:ℚ)*(dividedCount G L c d:ℚ)/G := by
    rw [← Finset.sum_div,← hq]
    field_simp
  rw [h1]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdd := Nat.dvd_of_mem_divisors hd
  have hdG := dvd_trans hdd (spectrumGcd_dvd_length c hsum)
  have hm := Nat.div_pos (Nat.le_of_dvd hG hdG) hdpos
  have hcw := (dvd_spectrumGcd_iff c).mp hdd
  unfold linearWeight dividedCount
  rw [dite_eq_left hm,dite_eq_left (show 0 < G/d ∧ ∀ w, d ∣ c w from ⟨hm,hcw⟩)]
  unfold weightedCount
  rw [Nat.cast_div hdG hdq]
  field_simp

open SpectrumBEST

omit [DecidableEq α] in
theorem ray_gcd {G L : ℕ} (c : (Fin L → α) → ℕ) (hG : 0 < G)
    (hsum : ∑ w, c w=G) (k : ℕ) :
    spectrumGcd (rayCapacity c k)=k := by
  have hex : ∃ w, c w ≠ 0 := by
    by_contra! h
    simp [h] at hsum
    omega
  obtain ⟨w,hw⟩ := hex
  change (Finset.univ.gcd fun w => c w / Finset.univ.gcd c * k) = k
  rw [Finset.gcd_mul_right,Finset.gcd_div_eq_one (Finset.mem_univ w) hw]
  simp

/-- Number of primitive circular rotation classes at a level of the
gcd-one spectrum ray. -/
noncomputable def primitiveLevelCount {L : ℕ} (G : ℕ) (c : (Fin L → α) → ℕ)
    (h : ℕ) : ℕ :=
  if hp : 0 < (G/spectrumGcd c)*h then
    letI : NeZero ((G/spectrumGcd c)*h) := ⟨hp.ne'⟩
    Fintype.card (PrimitiveOrbit ((G/spectrumGcd c)*h) L (rayCapacity c h))
  else 0

/-- This is the paper's P_h formula for all positive levels, with P_h
counting actual primitive circular rotation classes. -/
theorem primitive_level_moebius {G L : ℕ} (c : (Fin L → α) → ℕ)
    (hG : 0 < G) (hsum : ∑ w, c w=G) (h : ℕ) (hh : 0 < h) :
    (primitiveLevelCount G c h:ℚ) =
      ∑ d ∈ h.divisors, (moebius d:ℚ)/d * levelWeight G L c (h/d) := by
  have hg := spectrumGcd_pos c hG hsum
  have hd := spectrumGcd_dvd_length c hsum
  have hm : 0 < (G/spectrumGcd c)*h :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hG hd) hg) hh
  unfold primitiveLevelCount
  rw [dite_eq_left hm]
  let _ : NeZero ((G/spectrumGcd c)*h) := ⟨hm.ne'⟩
  rw [primitive_orbit_moebius (rayCapacity c h) (ray_sum c hG hsum h),
    ray_gcd c hG hsum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdd := Nat.dvd_of_mem_divisors hd
  unfold levelWeight rayCapacity
  rw [Nat.mul_div_assoc _ hdd]
  have he : (fun w => c w/spectrumGcd c*h/d) =
      (fun w => c w/spectrumGcd c*(h/d)) := by
    funext w
    exact Nat.mul_div_assoc _ hdd
  rw [he]

/-- The graph-factorial form of P_h, with the classical weighted tree
count evaluated by the internal BEST proof. -/
theorem primitive_level_best {G L : ℕ} (c : (Fin L → α) → ℕ)
    (hG : 0 < G) (hL : 0 < L) (hsum : ∑ w, c w=G)
    (hb : balancedCapacity c) (r : Fin (L-1) → α)
    (hr : 0 < capacityDegree c r) (h : ℕ) (hh : 0 < h) :
    (primitiveLevelCount G c h:ℚ) =
      ∑ d ∈ h.divisors, (moebius d:ℚ)/d * bestWeight (rayCapacity c (h/d)) r := by
  rw [primitive_level_moebius c hG hsum h hh]
  apply Finset.sum_congr rfl
  intro d hd
  rw [levelWeight_best c hG hL hsum hb r hr (h/d)
    (Nat.div_pos (Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd))]

/-- The intermediate stabilizer-weighted count is the divisor sum of
actual primitive orbit counts. This is the paper's B_h identity. -/
theorem levelWeight_primitive_sum {G L : ℕ} (c : (Fin L → α) → ℕ)
    (hG : 0 < G) (hsum : ∑ w, c w=G) (h : ℕ) (hh : 0 < h) :
    levelWeight G L c h =
      (1/(h:ℚ))*∑ j ∈ h.divisors, (j:ℚ)*(primitiveLevelCount G c j:ℚ) := by
  let f : ℕ → ℚ := fun j => (j:ℚ)*(primitiveLevelCount G c j:ℚ)
  let g : ℕ → ℚ := fun j => (j:ℚ)*levelWeight G L c j
  have hi : ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1:ℚ)*g x.2 = f n := by
    intro n hn
    rw [FibreCount.sum_antidiagonal_eq_sum_divisors
      (fun a b => (moebius a:ℚ)*g b) hn.ne',
      FibreCount.sum_divisors_inv_mul_eq (fun a b => (moebius a:ℚ)*g b) hn.ne']
    dsimp [f,g]
    rw [primitive_level_moebius c hG hsum n hn,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hdq]
    ring
  have hsum' := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=f) (g:=g)).mpr hi h hh
  dsimp [f,g] at hsum'
  rw [hsum']
  have hq : (h:ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

/-- Summing the actual primitive orbit counts over the spectrum gcd's
divisor levels counts the original full rotation fibre exactly. -/
theorem fibre_count_primitive_sum {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hsum : ∑ w, c w=G) :
    (Fintype.card (FibreOrbit G L c):ℚ) =
      ∑ h ∈ (spectrumGcd c).divisors, (primitiveLevelCount G c h:ℚ) := by
  have hG := Nat.pos_of_ne_zero (NeZero.ne G)
  have hg := spectrumGcd_pos c hG hsum
  rw [fibre_count_totient_weighted c hsum]
  symm
  exact FibreCount.fibre_totient
    (fun h hh => levelWeight_primitive_sum c hG hsum h hh)
    (spectrumGcd c) hg

/-- Primitive classes on the original truth's spectrum ray, expressed
in the paper's graph-factorial notation. -/
theorem genome_primitive_level_best {α : Type} [Fintype α] [DecidableEq α]
    (S : SourceFaithfulIs.Genome α) (L : ℕ) (hL : 0 < L)
    (r : Fin (L-1) → α) (hr : 0 < capacityDegree (ExactReadLikelihood.readCount S L) r)
    (h : ℕ) (hh : 0 < h) :
    (primitiveLevelCount S.len (ExactReadLikelihood.readCount S L) h:ℚ) =
      ∑ d ∈ h.divisors, (moebius d:ℚ)/d *
        bestWeight (rayCapacity (ExactReadLikelihood.readCount S L) (h/d)) r := by
  apply primitive_level_best _ S.len_pos hL _ (truth_capacity_balanced S L) r hr h hh
  rw [GenomeSpectrumFibre.readCount_eq_spec]
  exact PopulationReduction.spec_sum_total S.len_pos S.sym

theorem genome_fibre_primitive_sum (S : SourceFaithfulIs.Genome α) (L : ℕ) :
    (spectrumFibreCard S L:ℚ) =
      ∑ h ∈ (spectrumGcd (ExactReadLikelihood.readCount S L)).divisors,
        (primitiveLevelCount S.len (ExactReadLikelihood.readCount S L) h:ℚ) := by
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  unfold spectrumFibreCard
  apply fibre_count_primitive_sum
  rw [GenomeSpectrumFibre.readCount_eq_spec]
  exact PopulationReduction.spec_sum_total S.len_pos S.sym

#print axioms levelWeight_primitive_sum
#print axioms genome_fibre_primitive_sum
#print axioms genome_primitive_level_best
#print axioms primitive_level_moebius
#print axioms primitive_level_best
#print axioms primitive_orbit_moebius_raw
end AssemblyP1.PrimitiveFibreCount
