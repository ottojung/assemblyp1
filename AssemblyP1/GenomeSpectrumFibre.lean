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

#print axioms spectrumFibre_singleton_iff
#print axioms branching_divisible_two_spellings
#print axioms spectrumFibre_formula
#print axioms spectrumFibre_nonbranching
end AssemblyP1.GenomeSpectrumFibre
