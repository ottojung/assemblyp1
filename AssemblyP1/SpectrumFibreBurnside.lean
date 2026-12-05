import AssemblyP1.GeometricMAPConsistency
import AssemblyP1.FibreCountArithmetic

/-!
# Exact spectrum fibres and rotation counting

We count actual oriented circular words, restricted by the complete integer
spectrum, and take the quotient by genuine rotations. The Burnside step is
independent of any Euler-tour or matrix-tree enumeration formula.
-/
namespace AssemblyP1.SpectrumFibreBurnside
open GenomeOrbitAdapter GeometricMAPConsistency
open scoped Classical BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

def Fibre (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) :=
  { S : ZMod G → α // ∀ w, mult S w = c w }

noncomputable instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype (Fibre G L c) := by
  unfold Fibre
  infer_instance

instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    AddAction (ZMod G) (Fibre G L c) where
  vadd j S := ⟨rotWord S.val j, fun w => (mult_rotWord S.val j w).trans (S.property w)⟩
  zero_vadd S := Subtype.ext (rotWord_zero S.val)
  add_vadd j k S := by
    apply Subtype.ext
    change rotWord S.val (j+k) = rotWord (rotWord S.val k) j
    rw [rotWord_add,add_comm]

/-- The quotient consists of precisely the rotation classes in the spectrum fibre. -/
def FibreOrbit (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) :=
  Quotient (AddAction.orbitRel (ZMod G) (Fibre G L c))

noncomputable instance {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype (FibreOrbit G L c) := by
  unfold FibreOrbit
  infer_instance

omit [Fintype α] in
theorem fibre_orbit_iff {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ)
    (S T : Fibre G L c) :
    Quotient.mk (AddAction.orbitRel (ZMod G) (Fibre G L c)) S =
      Quotient.mk (AddAction.orbitRel (ZMod G) (Fibre G L c)) T ↔
      ∃ j : ZMod G, S.val = rotWord T.val j := by
  rw [Quotient.eq,AddAction.orbitRel_apply,AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(congrArg Subtype.val hj).symm⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,Subtype.ext hj.symm⟩

/-- Exact orbit count by fixed rotations on the actual spectrum fibre. -/
theorem orbit_count_burnside {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    (∑ j : ZMod G, Fintype.card (AddAction.fixedBy (Fibre G L c) j)) =
      Fintype.card (FibreOrbit G L c) * G := by
  classical
  simpa only [FibreOrbit,ZMod.card] using
    AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod G) (Fibre G L c)

/-- A linear spelling count at a given spectrum, divided by its length.
This is the combinatorial quantity which BEST evaluates. -/
noncomputable def weightedCount (G L : ℕ) [NeZero G] (c : (Fin L → α) → ℕ) : ℚ :=
  (Fintype.card (Fibre G L c):ℚ) / G

omit [Fintype α] in
/-- Multiplicity transport from the ZMod model to the finite-start model. -/
theorem mult_eq_specCount {G L : ℕ} [NeZero G] (S : ZMod G → α) :
    mult (L:=L) S =
      OrientedRigidity.specCount (Nat.pos_of_ne_zero (NeZero.ne G)) (finSpelling S) := by
  classical
  funext w
  unfold mult OrientedRigidity.specCount
  apply Finset.card_bij (fun z _ => (⟨z.val,ZMod.val_lt z⟩ : Fin G))
  · intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [← zmod_window_eq (Nat.pos_of_ne_zero (NeZero.ne G)) S z]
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
    rw [zmod_window_eq (Nat.pos_of_ne_zero (NeZero.ne G)) S z,ht']
    exact (Finset.mem_filter.mp ht).2

omit [Fintype α] in
/-- Inflation of a shorter spelling by a positive factor repeats its
spectrum by exactly that factor, not merely its normalized law. -/
theorem mult_inflation {G m L : ℕ} [NeZero G] [NeZero m]
    (d : ℕ) (hG : m*d=G) (U : ZMod m → α) :
    mult (G:=G) (L:=L) (U ∘ ZMod.castHom (show m ∣ G from ⟨d,hG.symm⟩) (ZMod m)) =
      fun w => d * mult U w := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hpos : 0 < G := Nat.pos_of_ne_zero (NeZero.ne G)
  have he : finSpelling (U ∘ ZMod.castHom (show m ∣ G from ⟨d,hG.symm⟩) (ZMod m)) =
      PopulationReduction.repWord hm (finSpelling U) d G := by
    funext i
    unfold finSpelling PopulationReduction.repWord Function.comp
    congr 1
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,
      Nat.mod_eq_of_lt i.isLt]
    change (i.val:ZMod m) = ((i.val % m:ℕ):ZMod m)
    rw [ZMod.natCast_mod]
  rw [mult_eq_specCount,he,PopulationReduction.power_spec_rep hm (finSpelling U) d hpos hG L]
  simp only [mult_eq_specCount]

/-- Rotations fixing a circular word are an additive subgroup. -/
def periods {G : ℕ} (S : ZMod G → α) : AddSubgroup (ZMod G) where
  carrier := {j | rotWord S j = S}
  zero_mem' := rotWord_zero S
  add_mem' := by
    intro j k hj hk
    change rotWord S (j+k) = S
    rw [← rotWord_add,show rotWord S j=S from hj,show rotWord S k=S from hk]
  neg_mem' := by
    intro j hj
    change rotWord S (-j)=S
    calc
      rotWord S (-j) = rotWord (rotWord S j) (-j) := congrArg (fun W => rotWord W (-j)) (show rotWord S j = S from hj).symm
      _ = S := rotWord_neg S j

omit [Fintype α] [DecidableEq α] in
theorem gcd_is_period {G : ℕ} [NeZero G] (S : ZMod G → α) (j : ZMod G)
    (hj : rotWord S j = S) :
    ((G.gcd j.val : ℕ):ZMod G) ∈ periods S := by
  have h : ((G.gcd j.val : ℕ):ZMod G) = (Nat.gcdB G j.val) • j := by
    have he := congrArg (fun a : ℤ => (a:ZMod G)) (Nat.gcd_eq_gcd_ab G j.val)
    push_cast at he
    rw [ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_zmod_val] at he
    rw [zsmul_eq_mul,mul_comm]
    exact he
  rw [h]
  exact (periods S).zsmul_mem hj _

omit [Fintype α] [DecidableEq α] in
/-- A word fixed by a rotation is inflated from a word of length the gcd
of the rotation index and the original length. -/
theorem factor_of_fixed {G : ℕ} [NeZero G] (S : ZMod G → α) (j : ZMod G)
    (hj : rotWord S j = S) :
    let m := G.gcd j.val
    letI : NeZero m := ⟨(Nat.gcd_pos_of_pos_left j.val (Nat.pos_of_ne_zero (NeZero.ne G))).ne'⟩
    ∃ U : ZMod m → α, S = U ∘ ZMod.castHom (Nat.gcd_dvd_left G j.val) (ZMod m) := by
  dsimp only
  let m := G.gcd j.val
  have hm : 0 < m := Nat.gcd_pos_of_pos_left j.val (Nat.pos_of_ne_zero (NeZero.ne G))
  let _ : NeZero m := ⟨hm.ne'⟩
  let U : ZMod m → α := fun a => S (a.val:ZMod G)
  refine ⟨U,?_⟩
  funext z
  have hval : (ZMod.castHom (Nat.gcd_dvd_left G j.val) (ZMod m) z).val = z.val % m := by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  change S z = S (((ZMod.castHom (Nat.gcd_dvd_left G j.val) (ZMod m) z).val:ℕ):ZMod G)
  rw [hval]
  have hp : ((m:ℕ):ZMod G) ∈ periods S := gcd_is_period S j hj
  have hmul : (z.val/m) • (m:ZMod G) ∈ periods S := (periods S).nsmul_mem hp _
  have hfix := congrFun (show rotWord S ((z.val/m) • (m:ZMod G))=S from hmul)
    (((z.val%m:ℕ):ZMod G))
  unfold rotWord at hfix
  have he : (((z.val%m:ℕ):ZMod G)) + (z.val/m) • (m:ZMod G) = z := by
    rw [nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,mul_comm (z.val/m),Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  rwa [he] at hfix

omit [Fintype α] [DecidableEq α] in
theorem inflation_fixed {G m : ℕ} [NeZero G] (h : m ∣ G) (j : ZMod G)
    (hj : m ∣ j.val) (U : ZMod m → α) :
    rotWord (U ∘ ZMod.castHom h (ZMod m)) j = U ∘ ZMod.castHom h (ZMod m) := by
  funext z
  unfold rotWord Function.comp
  rw [map_add]
  have hz : ZMod.castHom h (ZMod m) j = 0 := by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact hj
  rw [hz,add_zero]

/-- The words of length m whose inflation by d has the prescribed spectrum. -/
def ScaledFibre (m L d : ℕ) [NeZero m] (c : (Fin L → α) → ℕ) :=
  { U : ZMod m → α // ∀ w, d * mult U w = c w }

noncomputable instance {m L d : ℕ} [NeZero m] (c : (Fin L → α) → ℕ) :
    Fintype (ScaledFibre m L d c) := by
  unfold ScaledFibre
  infer_instance

/-- A fixed rotation at length G is equivalent to a shorter spelling with
the appropriately scaled spectrum. This is the crucial periodic term in
the Burnside sum. -/
noncomputable def fixedEquivScaled {G L m : ℕ} [NeZero G] [NeZero m]
    (c : (Fin L → α) → ℕ) (j : ZMod G) (d : ℕ)
    (hm : m = G.gcd j.val) (hG : m*d=G) :
    AddAction.fixedBy (Fibre G L c) j ≃ ScaledFibre m L d c := by
  let f := ZMod.castHom (show m ∣ G from ⟨d,hG.symm⟩) (ZMod m)
  have hsurj : Function.Surjective f := ZMod.castHom_surjective _
  have hfactor (S : AddAction.fixedBy (Fibre G L c) j) :
      ∃ U : ZMod m → α, S.val.val = U ∘ f := by
    have hfix : rotWord S.val.val j = S.val.val :=
      congrArg (fun T : Fibre G L c => T.val) (AddAction.mem_fixedBy.mp S.property)
    subst m
    exact factor_of_fixed S.val.val j hfix
  have hscale (U : ZMod m → α) (w : Fin L → α) :
      mult (U ∘ f) w = d * mult U w :=
    congrFun (mult_inflation d hG U) w
  let forward : AddAction.fixedBy (Fibre G L c) j → ScaledFibre m L d c :=
    fun S => ⟨Classical.choose (hfactor S),fun w => by
      rw [← hscale,← Classical.choose_spec (hfactor S)]
      exact S.val.property w⟩
  let backward : ScaledFibre m L d c → AddAction.fixedBy (Fibre G L c) j :=
    fun U => ⟨⟨U.val ∘ f,fun w => (hscale U.val w).trans (U.property w)⟩,
      AddAction.mem_fixedBy.mpr (Subtype.ext (inflation_fixed _ j
        (by rw [hm]; exact Nat.gcd_dvd_right G j.val) U.val))⟩
  refine ⟨forward,backward,?_,?_⟩
  · intro S
    apply Subtype.ext
    apply Subtype.ext
    exact (Classical.choose_spec (hfactor S)).symm
  · intro U
    apply Subtype.ext
    funext x
    obtain ⟨z,rfl⟩ := hsurj x
    exact (congrFun (Classical.choose_spec (hfactor (backward U))) z).symm

/-- With positive d and pointwise divisibility, the scaled fibre is
precisely the shorter spectrum fibre obtained by dividing every count. -/
def scaledEquivDiv {m L d : ℕ} [NeZero m] (hd : 0 < d)
    (c : (Fin L → α) → ℕ) (hc : ∀ w, d ∣ c w) :
    ScaledFibre m L d c ≃ Fibre m L (fun w => c w / d) where
  toFun U := ⟨U.val,fun w => by
    change mult U.val w = c w / d
    rw [← U.property w,Nat.mul_div_cancel_left _ hd]⟩
  invFun U := ⟨U.val,fun w => by
    rw [U.property w,mul_comm,Nat.div_mul_cancel (hc w)]⟩
  left_inv U := Subtype.ext rfl
  right_inv U := Subtype.ext rfl

theorem scaled_card_zero {m L d : ℕ} [NeZero m] (c : (Fin L → α) → ℕ)
    (hc : ¬∀ w, d ∣ c w) :
    Fintype.card (ScaledFibre m L d c) = 0 := by
  let _ : IsEmpty (ScaledFibre m L d c) := ⟨fun U => hc (fun w => ⟨mult U.val w,(U.property w).symm⟩)⟩
  exact Fintype.card_eq_zero

/-- Number of shorter words after exact division of the spectrum by d.
Incompatible divisions contribute zero. -/
noncomputable def dividedCount (G L : ℕ) (c : (Fin L → α) → ℕ) (d : ℕ) : ℕ :=
  if h : 0 < G/d ∧ (∀ w, d ∣ c w) then
    letI : NeZero (G/d) := ⟨h.1.ne'⟩
    Fintype.card (Fibre (G/d) L (fun w => c w / d))
  else 0

theorem fixed_card_eq_dividedCount {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ)
    (j : ZMod G) :
    Fintype.card (AddAction.fixedBy (Fibre G L c) j) =
      dividedCount G L c (addOrderOf j) := by
  let m := G.gcd j.val
  let d := addOrderOf j
  have hG : 0 < G := Nat.pos_of_ne_zero (NeZero.ne G)
  have hm : 0 < m := Nat.gcd_pos_of_pos_left j.val hG
  let _ : NeZero m := ⟨hm.ne'⟩
  have hmd : m ∣ G := Nat.gcd_dvd_left G j.val
  have hd : d = G/m := by
    dsimp [d,m]
    have h := ZMod.addOrderOf_coe j.val (NeZero.ne G)
    rwa [ZMod.natCast_zmod_val] at h
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.div_pos (Nat.le_of_dvd hG hmd) hm
  have hprod : m*d=G := by rw [hd,mul_comm,Nat.div_mul_cancel hmd]
  have hdiv : G/d=m := by rw [hd,Nat.div_div_self hmd hG.ne']
  have hcard := Fintype.card_congr (fixedEquivScaled c j d rfl hprod)
  change _ = dividedCount G L c d
  rw [hcard]
  unfold dividedCount
  by_cases hc : ∀ w, d ∣ c w
  · have hh : 0 < G/d ∧ (∀ w, d ∣ c w) := ⟨by rw [hdiv]; exact hm,hc⟩
    rw [dite_eq_left hh]
    have he := Fintype.card_congr (scaledEquivDiv hdpos c hc : ScaledFibre m L d c ≃ _)
    rw [he]
    congr <;> first | exact hdiv.symm | exact proof_irrel_heq _ _
  · rw [dite_eq_right (fun hh => hc hh.2),scaled_card_zero c hc]

/-- Burnside grouped by the additive order of the fixing rotation.
This is an exact, entirely internal counting formula, including zero
contributions when a spectrum cannot be divided by a candidate period. -/
theorem fibre_count_totient_raw {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    Fintype.card (FibreOrbit G L c) * G =
      ∑ d ∈ G.divisors, d.totient * dividedCount G L c d := by
  classical
  rw [← orbit_count_burnside c]
  simp_rw [fixed_card_eq_dividedCount]
  have hm : ∀ j ∈ (Finset.univ : Finset (ZMod G)), addOrderOf j ∈ G.divisors := by
    intro j _
    apply Nat.mem_divisors.mpr
    refine ⟨?_,NeZero.ne G⟩
    have h : addOrderOf j ∣ Fintype.card (ZMod G) := addOrderOf_dvd_card
    rwa [ZMod.card] at h
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun j => dividedCount G L c (addOrderOf j))]
  apply Finset.sum_congr rfl
  intro d hd
  have he : (∑ j ∈ Finset.univ.filter (fun j : ZMod G => addOrderOf j=d),
      dividedCount G L c (addOrderOf j)) =
      ∑ _j ∈ Finset.univ.filter (fun j : ZMod G => addOrderOf j=d),
      dividedCount G L c d := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  congr 1
  apply IsAddCyclic.card_addOrderOf_eq_totient
  rw [ZMod.card]
  exact Nat.dvd_of_mem_divisors hd

/-- GCD of all integer read multiplicities (zero entries do not matter). -/
def spectrumGcd {L : ℕ} (c : (Fin L → α) → ℕ) : ℕ :=
  Finset.univ.gcd c

omit [DecidableEq α] in
theorem dvd_spectrumGcd_iff {L d : ℕ} (c : (Fin L → α) → ℕ) :
    d ∣ spectrumGcd c ↔ ∀ w, d ∣ c w := by
  unfold spectrumGcd
  rw [Finset.dvd_gcd_iff]
  simp

omit [DecidableEq α] in
theorem spectrumGcd_dvd_length {G L : ℕ} (c : (Fin L → α) → ℕ)
    (hsum : ∑ w, c w = G) :
    spectrumGcd c ∣ G := by
  rw [← hsum]
  exact Finset.dvd_sum (fun w _ => (dvd_spectrumGcd_iff c).mp dvd_rfl w)

omit [DecidableEq α] in
theorem spectrumGcd_pos {G L : ℕ} (c : (Fin L → α) → ℕ)
    (hG : 0 < G) (hsum : ∑ w, c w = G) :
    0 < spectrumGcd c :=
  Nat.pos_of_dvd_of_pos (spectrumGcd_dvd_length c hsum) hG

/-- Only divisors of the spectrum gcd can contribute to Burnside's sum. -/
theorem fibre_count_gcd_raw {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ)
    (hsum : ∑ w, c w = G) :
    Fintype.card (FibreOrbit G L c) * G =
      ∑ d ∈ (spectrumGcd c).divisors, d.totient * dividedCount G L c d := by
  rw [fibre_count_totient_raw]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) (spectrumGcd_dvd_length c hsum),NeZero.ne G⟩
  · intro d _ hd
    have hn : ¬ (∀ w, d ∣ c w) := by
      intro hh
      exact hd (Nat.mem_divisors.mpr
        ⟨(dvd_spectrumGcd_iff c).mpr hh,(spectrumGcd_pos c
          (Nat.pos_of_ne_zero (NeZero.ne G)) hsum).ne'⟩)
    rw [dividedCount,dite_eq_right (fun hh => hn hh.2),mul_zero]

/-- Number of linear spellings at a spectrum divided by their positive
length. At length zero we use zero, so this definition is total. -/
noncomputable def linearWeight (G L : ℕ) (c : (Fin L → α) → ℕ) : ℚ :=
  if h : 0 < G then
    letI : NeZero G := ⟨h.ne'⟩
    weightedCount G L c
  else 0

/-- The normalized raw spelling count at level k of the primitive
integer spectrum ray. This is B_k in the paper. -/
noncomputable def levelWeight (G L : ℕ) (c : (Fin L → α) → ℕ) (k : ℕ) : ℚ :=
  linearWeight ((G/spectrumGcd c)*k) L (fun w => (c w/spectrumGcd c)*k)

omit [DecidableEq α] in
private theorem division_at_level {G L k : ℕ} (c : (Fin L → α) → ℕ)
    (hsum : ∑ w, c w = G) (hk : k ∈ (spectrumGcd c).divisors) :
    G/(spectrumGcd c/k) = (G/spectrumGcd c)*k ∧
      (fun w => c w/(spectrumGcd c/k)) = fun w => (c w/spectrumGcd c)*k := by
  let g := spectrumGcd c
  have hkd : k ∣ g := Nat.dvd_of_mem_divisors hk
  have hg : g ≠ 0 := (Nat.mem_divisors.mp hk).2
  have hd : 0 < g/k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hkd)
    (Nat.pos_of_mem_divisors hk)
  have haux (a : ℕ) (ha : g ∣ a) : a/(g/k) = (a/g)*k := by
    have h1 : g/k*k=g := Nat.div_mul_cancel hkd
    have h2 : a/g*g=a := Nat.div_mul_cancel ha
    have he : a = (g/k)*((a/g)*k) := by
      calc
        a = a/g*g := h2.symm
        _ = (a/g)*(g/k*k) := congrArg (fun x => (a/g)*x) h1.symm
        _ = (g/k)*((a/g)*k) := by ac_rfl
    calc
      a/(g/k) = ((g/k)*((a/g)*k))/(g/k) := congrArg (fun x => x/(g/k)) he
      _ = _ := Nat.mul_div_cancel_left _ hd
  refine ⟨haux G (spectrumGcd_dvd_length c hsum),?_⟩
  funext w
  exact haux (c w) ((dvd_spectrumGcd_iff c).mp dvd_rfl w)

/-- The paper's totient formula with B_k interpreted as the normalized
linear spelling count. The separate graph-theoretic evaluation of B_k
via BEST is proved in SpectrumBEST.lean. -/
theorem fibre_count_totient_weighted {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hsum : ∑ w, c w = G) :
    (Fintype.card (FibreOrbit G L c):ℚ) =
      ∑ k ∈ (spectrumGcd c).divisors,
        (Nat.totient (spectrumGcd c/k):ℚ)/((spectrumGcd c/k:ℕ):ℚ)*levelWeight G L c k := by
  classical
  let g := spectrumGcd c
  have hG : 0 < G := Nat.pos_of_ne_zero (NeZero.ne G)
  have hg : 0 < g := spectrumGcd_pos c hG hsum
  have hraw := fibre_count_gcd_raw c hsum
  have hrawQ : (Fintype.card (FibreOrbit G L c):ℚ)*(G:ℚ) =
      ∑ d ∈ g.divisors, (d.totient:ℚ)*(dividedCount G L c d:ℚ) := by exact_mod_cast hraw
  have h1 : (Fintype.card (FibreOrbit G L c):ℚ) =
      ∑ d ∈ g.divisors, (d.totient:ℚ)*(dividedCount G L c d:ℚ)/(G:ℚ) := by
    rw [← Finset.sum_div,← hrawQ]
    field_simp
  change _ = ∑ k ∈ g.divisors, (Nat.totient (g/k):ℚ)/((g/k:ℕ):ℚ)*levelWeight G L c k
  rw [h1,← FibreCount.sum_divisors_inv_mul_eq
    (fun a _ => (a.totient:ℚ)*(dividedCount G L c a:ℚ)/(G:ℚ)) hg.ne']
  apply Finset.sum_congr rfl
  intro k hk
  let d := g/k
  have hdd : d ∣ g := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk)
  have hdG : d ∣ G := dvd_trans hdd (spectrumGcd_dvd_length c hsum)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdG hG
  have hm : 0 < G/d := Nat.div_pos (Nat.le_of_dvd hG hdG) hd
  have hcw : ∀ w, d ∣ c w := (dvd_spectrumGcd_iff c).mp hdd
  obtain ⟨hLen,hSpec⟩ := division_at_level c hsum hk
  have hweight : levelWeight G L c k =
      (dividedCount G L c d:ℚ)/(G/d:ℕ) := by
    unfold levelWeight linearWeight dividedCount
    have hpos : 0 < G/g*k := by
      change 0 < G/spectrumGcd c*k
      rw [← hLen]
      exact hm
    rw [dite_eq_left hpos,dite_eq_left (show 0 < G/d ∧ (∀ w, d ∣ c w) from ⟨hm,hcw⟩)]
    unfold weightedCount
    congr <;> first | exact hLen.symm | exact hSpec.symm | exact proof_irrel_heq _ _
  change (d.totient:ℚ)*(dividedCount G L c d:ℚ)/(G:ℚ) =
    (d.totient:ℚ)/d*levelWeight G L c k
  rw [hweight,Nat.cast_div hdG (by exact_mod_cast hd.ne')]
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hGq : (G:ℚ) ≠ 0 := by exact_mod_cast hG.ne'
  field_simp

/-- The spectrum descended to the same full rotation quotient used by
the statistical model. -/
def orbitSpectrum {G L : ℕ} [NeZero G] :
    Quotient (rotSetoid α G) → (Fin L → α) → ℕ :=
  Quotient.lift (fun S => mult S) (by
    intro S T h
    obtain ⟨j,rfl⟩ := h
    funext w
    exact (mult_rotWord S j w).symm)

/-- The restricted orbit quotient and the fibre of the full orbit-spectrum
map count exactly the same classes. -/
noncomputable def fibreOrbitEquiv {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    FibreOrbit G L c ≃ { o : Quotient (rotSetoid α G) // orbitSpectrum o = c } := by
  let f : FibreOrbit G L c → { o : Quotient (rotSetoid α G) // orbitSpectrum o = c } :=
    Quotient.lift (fun S : Fibre G L c =>
      ⟨Quotient.mk _ S.val,funext S.property⟩) (by
      intro S T h
      have he := (fibre_orbit_iff c S T).mp (Quotient.sound h)
      obtain ⟨j,hj⟩ := he
      apply Subtype.ext
      exact (Quotient.sound (show (rotSetoid α G).r T.val S.val from ⟨j,hj⟩)).symm)
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | _ S =>
      induction y using Quotient.inductionOn with
      | _ T =>
        have he : Quotient.mk (rotSetoid α G) S.val = Quotient.mk _ T.val :=
          congrArg Subtype.val h
        obtain ⟨j,hj⟩ := Quotient.exact he.symm
        exact (fibre_orbit_iff c S T).mpr ⟨j,hj⟩
  · rintro ⟨o,ho⟩
    induction o using Quotient.inductionOn with
    | _ S =>
      refine ⟨Quotient.mk _ ⟨S,congrFun ho⟩,?_⟩
      exact Subtype.ext rfl

/-- The stabilizer-weighted interpretation of the normalized linear
spelling count. This is precisely the paper's intermediate B quantity. -/
theorem weightedCount_stabilizers {G L : ℕ} [NeZero G] (c : (Fin L → α) → ℕ) :
    weightedCount G L c =
      ∑ o : FibreOrbit G L c,
        1/(Fintype.card (AddAction.stabilizer (ZMod G) o.out):ℚ) := by
  classical
  have he := Fintype.card_congr (AddAction.selfEquivSigmaOrbits (ZMod G) (Fibre G L c))
  rw [Fintype.card_sigma] at he
  unfold weightedCount
  rw [he,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  have hs := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (ZMod G) o.out
  rw [ZMod.card] at hs
  have hsQ : (Fintype.card (AddAction.orbit (ZMod G) o.out):ℚ) *
      (Fintype.card (AddAction.stabilizer (ZMod G) o.out):ℚ) = G := by exact_mod_cast hs
  have hG : (G:ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne G)
  have hn : (Fintype.card (AddAction.stabilizer (ZMod G) o.out):ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (AddAction.stabilizer (ZMod G) o.out) ≠ 0)
  exact (div_eq_div_iff hG hn).mpr (by simpa using hsQ)

#print axioms fibreOrbitEquiv
#print axioms weightedCount_stabilizers
#print axioms fibre_count_totient_weighted
#print axioms fibre_count_totient_raw
#print axioms fixedEquivScaled
#print axioms factor_of_fixed
#print axioms orbit_count_burnside
#print axioms mult_inflation
end AssemblyP1.SpectrumFibreBurnside
