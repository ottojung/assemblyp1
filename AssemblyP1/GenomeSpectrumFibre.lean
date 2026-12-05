import AssemblyP1.SpectrumFibreBurnside
import AssemblyP1.DNAReadModel

/-! The fibre-count formula in the shared genome model, and its singleton
criterion. -/
namespace AssemblyP1.GenomeSpectrumFibre
open SourceFaithfulIs ExactReadLikelihood ResearchQuestions ResearchStatistics
open GenomeOrbitAdapter GeometricMAPConsistency SpectrumFibreBurnside
open OrientedRigidity PopulationReduction ScalarPrimitive
open scoped Classical BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The genuine same-length circular rotation classes with exactly the
truth's integer spectrum. -/
noncomputable def spectrumFibreCard (S : Genome α) (L : ℕ) : ℕ :=
  letI : NeZero S.len := ⟨S.len_pos.ne'⟩
  Fintype.card (FibreOrbit S.len L (readCount S L))

omit [Fintype α] in
/-- The integer spectrum agrees with the finite-index structural model. -/
theorem readCount_eq_spec (S : Genome α) (L : ℕ) :
    readCount S L = specCount (L:=L) S.len_pos S.sym := by
  rfl

theorem spectrumFibre_formula (S : Genome α) (L : ℕ) :
    (spectrumFibreCard S L:ℚ) =
      ∑ k ∈ (spectrumGcd (readCount S L)).divisors,
        (Nat.totient (spectrumGcd (readCount S L)/k):ℚ)/
          ((spectrumGcd (readCount S L)/k:ℕ):ℚ) *
          levelWeight S.len L (readCount S L) k := by
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  unfold spectrumFibreCard
  apply fibre_count_totient_weighted
  rw [readCount_eq_spec]
  exact spec_sum_total S.len_pos S.sym

/-- Convert any finite-index spelling to a ZMod spelling. -/
def zWord {G : ℕ} [NeZero G] (s : Fin G → α) : ZMod G → α :=
  fun z => s ⟨z.val,z.val_lt⟩

omit [Fintype α] [DecidableEq α] in
theorem finSpelling_zWord {G : ℕ} [NeZero G] (s : Fin G → α) :
    finSpelling (zWord s) = s := by
  funext i
  unfold finSpelling zWord
  congr 1
  apply Fin.ext
  change ((i.val:ZMod G).val) = i.val
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]

omit [Fintype α] [DecidableEq α] in
theorem fin_rotation_of_zmod {G : ℕ} [NeZero G] (hG : 0 < G)
    (D S : ZMod G → α) (j : ZMod G) (h : S = rotWord D j) :
    RotEquiv hG (finSpelling D) (finSpelling S) := by
  refine ⟨j.val,?_⟩
  intro i
  unfold finSpelling
  rw [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val,h]
  rfl

omit [Fintype α] in
theorem mult_zWord {G L : ℕ} [NeZero G] (s : Fin G → α) :
    mult (L:=L) (zWord s) = specCount (L:=L)
      (Nat.pos_of_ne_zero (NeZero.ne G)) s := by
  rw [mult_eq_specCount,finSpelling_zWord]

theorem spectrumFibre_nonempty (S : Genome α) (L : ℕ) :
    0 < spectrumFibreCard S L := by
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  unfold spectrumFibreCard
  apply Fintype.card_pos_iff.mpr
  refine ⟨Quotient.mk _ ⟨zWord S.sym,?_⟩⟩
  intro w
  rw [mult_zWord,readCount_eq_spec]

omit [Fintype α] [DecidableEq α] in
/-- A primitive circular word is precisely one with no nonidentity
rotation fixing it. This connects the paper's power convention with the
group action used in Burnside counting. -/
theorem primitive_iff_free_rotations {G : ℕ} [NeZero G] (S : ZMod G → α) :
    PopulationReduction.IsPrimitive (finSpelling S) ↔
      ∀ j : ZMod G, rotWord S j = S → j = 0 := by
  constructor
  · intro hp j hj
    by_contra hn
    let m := G.gcd j.val
    have hG : 0 < G := Nat.pos_of_ne_zero (NeZero.ne G)
    have hm : 0 < m := Nat.gcd_pos_of_pos_left j.val hG
    let _ : NeZero m := ⟨hm.ne'⟩
    have hmd : m ∣ G := Nat.gcd_dvd_left G j.val
    have hjpos : 0 < j.val := by
      by_contra h
      apply hn
      apply ZMod.val_injective G
      simp [Nat.eq_zero_of_not_pos h]
    have hmle : m ≤ j.val := Nat.le_of_dvd hjpos (Nat.gcd_dvd_right G j.val)
    have hmlt : m < G := lt_of_le_of_lt hmle j.val_lt
    let q := G/m
    have hmul : m*q=G := by rw [mul_comm,Nat.div_mul_cancel hmd]
    have hq : 1 < q := by
      by_contra h
      have hqle : q ≤ 1 := Nat.le_of_not_gt h
      have hh := Nat.mul_le_mul_left m hqle
      rw [hmul,mul_one] at hh
      omega
    obtain ⟨U,hU⟩ := factor_of_fixed S j hj
    apply hp
    refine ⟨m,hm,finSpelling U,q,hq,hmul,?_⟩
    intro i
    unfold finSpelling
    rw [hU]
    unfold Function.comp
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,
      Nat.mod_eq_of_lt i.isLt,ZMod.natCast_mod]
  · intro hf hn
    obtain ⟨H,hH,U,q,hq,hlen,hrep⟩ := hn
    let _ : NeZero H := ⟨hH.ne'⟩
    have hHG : H < G := by nlinarith
    have he : S = zWord U ∘ ZMod.castHom (show H ∣ G from ⟨q,hlen.symm⟩) (ZMod H) := by
      funext z
      have h := hrep ⟨z.val,z.val_lt⟩
      unfold finSpelling at h
      rw [ZMod.natCast_zmod_val] at h
      simpa only [Function.comp_apply,zWord,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast] using h
    have hj : ((H:ℕ):ZMod G).val = H := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hHG]
    have hfix := inflation_fixed (show H ∣ G from ⟨q,hlen.symm⟩)
      ((H:ℕ):ZMod G) (by rw [hj]) (zWord U)
    rw [← he] at hfix
    have hz := congrArg ZMod.val (hf _ hfix)
    rw [hj,ZMod.val_zero] at hz
    omega

/-- Gcd-one integer spectra cannot be proper powers, independently
of the overlap graph or repeat hypotheses. -/
theorem primitive_of_spectrumGcd_one {G L : ℕ} (hG : 0 < G)
    (S : Fin G → α) (hg : spectrumGcd (specCount (L:=L) hG S) = 1) :
    PopulationReduction.IsPrimitive S := by
  intro hn
  obtain ⟨H,hH,U,q,hq,hlen,hrep⟩ := hn
  have he : S = repWord hH U q G := funext hrep
  have hs := power_spec_rep hH U q hG hlen L
  have hd : q ∣ spectrumGcd (specCount (L:=L) hG S) := by
    apply (dvd_spectrumGcd_iff _).mpr
    intro w
    rw [he,hs]
    exact dvd_mul_right q _
  rw [hg] at hd
  have h1 := Nat.dvd_one.mp hd
  omega

/-- The primitive-spectrum criterion applies to every genome in the
same complete spectrum fibre, not only the designated truth. -/
theorem all_fibre_primitive_of_gcd_one {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hg : spectrumGcd c = 1)
    (S : Fibre G L c) :
    PopulationReduction.IsPrimitive (finSpelling S.val) := by
  apply primitive_of_spectrumGcd_one (Nat.pos_of_ne_zero (NeZero.ne G))
    (L:=L)
  rw [← mult_eq_specCount,funext S.property,hg]

omit [Fintype α] in
/-- A primitive orbit contributes exactly one to the normalized
linear-spelling count, because its rotation stabilizer is trivial. -/
theorem primitive_stabilizer_card_one {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (S : Fibre G L c)
    (hp : PopulationReduction.IsPrimitive (finSpelling S.val)) :
    Fintype.card (AddAction.stabilizer (ZMod G) S) = 1 := by
  have hf := (primitive_iff_free_rotations S.val).mp hp
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨0,?_⟩,?_⟩
  · exact (AddAction.stabilizer (ZMod G) S).zero_mem
  · intro x
    apply Subtype.ext
    exact hf x.val (congrArg (fun T : Fibre G L c => T.val) x.property)

/-- In the gcd-one case the normalized linear spelling count is the
unweighted count of primitive rotation classes. -/
theorem gcd_one_weightedCount {G L : ℕ} [NeZero G]
    (c : (Fin L → α) → ℕ) (hg : spectrumGcd c = 1) :
    weightedCount G L c = (Fintype.card (FibreOrbit G L c) : ℚ) := by
  rw [weightedCount_stabilizers]
  have he : ∀ o : FibreOrbit G L c,
      Fintype.card (AddAction.stabilizer (ZMod G) o.out) = 1 :=
    fun o => primitive_stabilizer_card_one c o.out (all_fibre_primitive_of_gcd_one c hg o.out)
  simp only [he,Nat.cast_one,div_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

/-- Nonbranching support forces a singleton spectrum fibre, even for
nonprimitive truths. -/
theorem spectrumFibre_nonbranching (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hnb : Nonbranching S L) :
    spectrumFibreCard S L = 1 := by
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  have hpos := spectrumFibre_nonempty S L
  unfold spectrumFibreCard at *
  apply Nat.le_antisymm _ (by omega)
  apply Fintype.card_le_one_iff.mpr
  intro x y
  induction x using Quotient.inductionOn with
  | _ A =>
    induction y using Quotient.inductionOn with
    | _ B =>
      have hA : specCount (L:=L) S.len_pos (finSpelling A.val) =
          specCount (L:=L) S.len_pos S.sym := by
        rw [← mult_eq_specCount,funext A.property,readCount_eq_spec]
      have hB : specCount (L:=L) S.len_pos (finSpelling B.val) =
          specCount (L:=L) S.len_pos S.sym := by
        rw [← mult_eq_specCount,funext B.property,readCount_eq_spec]
      have hnb' : NonBranching (genomeNodes (L:=L) S.len_pos (finSpelling A.val))
          (support (L:=L) S.len_pos (finSpelling A.val)) winPrefix winSuffix := by
        have he : support (L:=L) S.len_pos (finSpelling A.val) =
            support (L:=L) S.len_pos S.sym := by
          ext w
          rw [mem_support_iff,mem_support_iff,congrFun hA w]
        unfold Nonbranching at hnb
        unfold NonBranching at *
        rwa [he]
      have hrot := rotEquiv_of_specCount_eq S.len_pos (hL:=show 1 < L by omega)
        (finSpelling A.val) (finSpelling B.val) hnb' (hA.trans hB.symm)
      have he := fin_rotation_quotient_eq S.len_pos B.val A.val hrot
      obtain ⟨j,hj⟩ := Quotient.exact he
      exact (fibre_orbit_iff _ A B).mpr ⟨j,hj⟩

/-- A branching spectrum divisible by g>1 has a primitive spelling and
a proper-power spelling at the same original length. -/
theorem branching_divisible_two_spellings {G L : ℕ} (hG : 0 < G)
    (S : Fin G → α) (hL : 1 < L) (g : ℕ) (hg : 1 < g)
    (hdiv : ∀ w : Fin L → α, g ∣ specCount (L:=L) hG S w)
    (hb : Branching (genomeNodes (L:=L) hG S) (support (L:=L) hG S)
      winPrefix winSuffix) :
    ∃ D E : Fin G → α,
      specCount (L:=L) hG D = specCount (L:=L) hG S ∧
      specCount (L:=L) hG E = specCount (L:=L) hG S ∧
      PopulationReduction.IsPrimitive D ∧ ¬ PopulationReduction.IsPrimitive E := by
  obtain ⟨m,hm,U,hU,hlen⟩ := spell_exists_divided hG S hL g hg hdiv
  let c := specCount (L:=L) hm U
  have hscale (w : Fin L → α) : g*c w = specCount (L:=L) hG S w := by
    dsimp [c]
    rw [hU]
    exact Nat.mul_div_cancel' (hdiv w)
  have hvan (w : Fin L → α) (hw : w ∉ support (L:=L) hG S) : c w = 0 := by
    have hz : specCount (L:=L) hG S w = 0 := by
      by_contra hn
      exact hw ((mem_support_iff hG S w).mpr (Nat.pos_of_ne_zero hn))
    have he := hscale w
    rw [hz,Nat.mul_eq_zero] at he
    exact he.resolve_left (by omega)
  have hpos (w : Fin L → α) (hw : w ∈ support (L:=L) hG S) : 0 < c w := by
    have hh := (mem_support_iff hG S w).mp hw
    rw [← hscale w] at hh
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at hh)
  obtain ⟨u,hu⟩ := truth_trail_closed (L:=L) (hG:=hm) U
  obtain ⟨A,B,v,hA,hB,hAne,hBne,hAB,hclosed,huse,hprim⟩ :=
    branching_primitive_spellings hu c (truth_trail_spectrum U)
      (genomeNodes (L:=L) hG S) (support (L:=L) hG S) hb hvan hpos g (by omega)
  let T := nCopies A g ++ nCopies B g
  have hTlen : T.length = G := by
    have h := length_eq_sum_edgeUse T
    rw [h]
    calc
      ∑ w, edgeUse T w = ∑ w : Fin L → α, specCount (L:=L) hG S w := by
        apply Finset.sum_congr rfl
        intro w _
        exact (huse w).trans (hscale w)
      _ = G := spec_sum_total hG S
  have hTne : T ≠ [] := by
    intro he
    rw [he] at hTlen
    simp at hTlen
    omega
  obtain ⟨u',hu'⟩ := hclosed
  obtain ⟨W,hW,hwin⟩ := word_of_closed_trail hu' hTne hL
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hTne
  have hcyc : ∀ r : Fin T.length, window (L:=L) hTpos W r = cycEdge T hTpos r.val := by
    intro r
    rw [hwin r]
    unfold cycEdge
    congr 1
    apply Fin.ext
    exact (Nat.mod_eq_of_lt r.isLt).symm
  have hWprim := isPrimitive_of_primitiveTrail hTpos W T rfl hcyc hprim
  have hWspec : specCount (L:=L) hTpos W = specCount (L:=L) hG S := by
    rw [hW]
    funext w
    exact (huse w).trans (hscale w)
  let E := repWord hm U g G
  have hE : specCount (L:=L) hG E = specCount (L:=L) hG S := by
    rw [power_spec_rep hm U g hG hlen L]
    funext w
    exact hscale w
  have hEnp := power_nonprim hm U g hlen hg
  -- Transport W from its trail length to the original length.
  have transport (H : ℕ) (hp : 0 < H) (V : Fin H → α) (he : H = G)
      (hs : specCount (L:=L) hp V = specCount (L:=L) hG S)
      (hprim : PopulationReduction.IsPrimitive V) :
      ∃ D : Fin G → α, specCount (L:=L) hG D = specCount (L:=L) hG S ∧
        PopulationReduction.IsPrimitive D := by
    subst H
    exact ⟨V,hs,hprim⟩
  have hD := transport T.length hTpos W hTlen hWspec hWprim
  obtain ⟨D,hD,hDp⟩ := hD
  exact ⟨D,E,hD,hE,hDp,hEnp⟩

theorem spectrumFibre_branching_multiple (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hbr : ¬ Nonbranching S L)
    (hg : 1 < spectrumGcd (readCount S L)) :
    2 ≤ spectrumFibreCard S L := by
  let _ : NeZero S.len := ⟨S.len_pos.ne'⟩
  let g := spectrumGcd (readCount S L)
  have hd (w : Fin L → α) : g ∣ specCount (L:=L) S.len_pos S.sym w := by
    rw [← readCount_eq_spec]
    exact (dvd_spectrumGcd_iff (readCount S L)).mp dvd_rfl w
  have hb : Branching (genomeNodes (L:=L) S.len_pos S.sym)
      (support (L:=L) S.len_pos S.sym) winPrefix winSuffix := by
    unfold Nonbranching NonBranching at hbr
    unfold Branching
    push Not at hbr
    obtain ⟨v,a,ha,b,hb,h1,h2,hne⟩ := hbr
    exact ⟨v,a,ha,b,hb,hne,h1,h2⟩
  obtain ⟨D,E,hD,hE,hDp,hEnp⟩ :=
    branching_divisible_two_spellings S.len_pos S.sym (by omega) g hg hd hb
  let d : Fibre S.len L (readCount S L) := ⟨zWord D,fun w => by
    rw [mult_zWord,hD,readCount_eq_spec]⟩
  let e : Fibre S.len L (readCount S L) := ⟨zWord E,fun w => by
    rw [mult_zWord,hE,readCount_eq_spec]⟩
  have hne : (Quotient.mk (AddAction.orbitRel (ZMod S.len) (Fibre S.len L (readCount S L))) d) ≠
      Quotient.mk _ e := by
    intro he
    obtain ⟨j,hj⟩ := (fibre_orbit_iff (readCount S L) d e).mp he
    have hrot := fin_rotation_of_zmod S.len_pos (zWord E) (zWord D) j hj
    rw [finSpelling_zWord,finSpelling_zWord] at hrot
    exact hEnp (rot_prim S.len_pos hrot hDp)
  by_contra hn
  have hle : spectrumFibreCard S L ≤ 1 := by omega
  unfold spectrumFibreCard at hle
  exact hne ((Fintype.card_le_one_iff.mp hle) _ _)

theorem spectrumFibre_gcd_one (S : Genome α) (L : ℕ)
    (hg : spectrumGcd (readCount S L) = 1) :
    (spectrumFibreCard S L:ℚ) = levelWeight S.len L (readCount S L) 1 := by
  rw [spectrumFibre_formula,hg]
  norm_num

/-- Full singleton criterion expressed using the internal normalized
spelling-count quantity; a separate classical BEST evaluation gives its
graph-factorial expression. -/
theorem spectrumFibre_singleton_iff (S : Genome α) (L : ℕ) (hL : 2 ≤ L) :
    spectrumFibreCard S L = 1 ↔
      Nonbranching S L ∨
        (spectrumGcd (readCount S L) = 1 ∧ levelWeight S.len L (readCount S L) 1 = 1) := by
  have hg : 0 < spectrumGcd (readCount S L) := by
    apply spectrumGcd_pos (G:=S.len) _ S.len_pos
    rw [readCount_eq_spec]
    exact spec_sum_total S.len_pos S.sym
  constructor
  · intro h
    by_cases hb : Nonbranching S L
    · exact Or.inl hb
    · have hg1 : spectrumGcd (readCount S L) = 1 := by
        by_contra hn
        have he := spectrumFibre_branching_multiple S L hL hb (by omega)
        omega
      right
      refine ⟨hg1,?_⟩
      have he := spectrumFibre_gcd_one S L hg1
      rw [h] at he
      exact he.symm
  · rintro (hb | ⟨hg1,hw⟩)
    · exact spectrumFibre_nonbranching S L hL hb
    · have he := spectrumFibre_gcd_one S L hg1
      rw [hw] at he
      exact_mod_cast he

#print axioms primitive_iff_free_rotations
#print axioms all_fibre_primitive_of_gcd_one
#print axioms gcd_one_weightedCount
#print axioms spectrumFibre_singleton_iff
#print axioms branching_divisible_two_spellings
#print axioms spectrumFibre_formula
#print axioms spectrumFibre_nonbranching
end AssemblyP1.GenomeSpectrumFibre
