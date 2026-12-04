import AssemblyP1.CirculationTangentDimension
import AssemblyP1.FiniteIidAntiConcentration
import AssemblyP1.UnrestrictedNonbranchingML

/-! The branching half of the qualitative unrestricted ML dichotomy.
The quantitative O(n^(-d/2)) rate remains a separate theorem. -/
namespace AssemblyP1.UnrestrictedBranchingLimit

open SourceFaithfulIs OrientedRigidity PopulationReduction ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome
open UnrestrictedRationalRealization UnrestrictedNonbranchingML
open CirculationTangentDimension FiniteIidAntiConcentration
open Finset Filter
open scoped BigOperators Classical Topology

variable {α : Type} [DecidableEq α] [Fintype α]

section Extension

variable {E : Type} [DecidableEq E] [Fintype E]

def extend (A : Finset E) (f : A → ℚ) (e : E) : ℚ :=
  if he : e ∈ A then f ⟨e,he⟩ else 0

theorem extend_sum (A : Finset E) (f : A → ℚ) :
    ∑ e, extend A f e = ∑ e : A, f e := by
  classical
  have hsub : (∑ e ∈ A, extend A f e) = ∑ e, extend A f e :=
    Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by simp [extend,he])
  rw [← hsub, ← Finset.sum_attach]
  change (∑ e ∈ (Finset.univ : Finset A), extend A f e.val) = ∑ e : A, f e
  apply Finset.sum_congr rfl
  intro e _
  simp [extend,e.property]

end Extension

/-- A nonzero rational tangent vector of the complete read support, extended
by zero to all read types. The hypothesis is the paper's branching excess. -/
theorem branching_direction (S : Genome α) (L : ℕ)
    (hbranch : (genomeNodes (L := L) S.len_pos S.sym).card <
      (support (L := L) S.len_pos S.sym).card) :
    ∃ h : (Fin L → α) → ℚ, h ≠ 0 ∧
      (∀ e, readMass S L e = 0 → h e = 0) ∧
      (∑ e, h e = 0) ∧
      (∀ v : Fin (L-1) → α,
        (∑ e, if winPrefix e = v then h e else 0) =
         ∑ e, if winSuffix e = v then h e else 0) := by
  classical
  let A := support (L := L) S.len_pos S.sym
  let B := genomeNodes (L := L) S.len_pos S.sym
  obtain ⟨hs,hne,_⟩ := readMass_support S L
  let t : A → B := fun e => ⟨winPrefix e.val,
    (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).1⟩
  let u : A → B := fun e => ⟨winSuffix e.val,
    (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).2⟩
  let e0 : A := ⟨hne.choose,hne.choose_spec⟩
  have hcard : Fintype.card B < Fintype.card A := by
    simpa [A,B] using hbranch
  obtain ⟨f,hf,hm,hd⟩ := exists_nonzero_tangent t u (t e0) hcard
  let h := extend A f
  refine ⟨h,?_,?_,?_,?_⟩
  · intro hz
    apply hf
    funext e
    have he := congrFun hz e.val
    simpa [h,extend,e.property] using he
  · intro e he
    have hn : e ∉ A := by
      intro ha
      have hp := (hs e).mp ha
      rw [he] at hp
      exact (lt_irrefl (0 : ℚ)) hp
    simp [h,extend,hn]
  · rw [extend_sum]
    exact hm
  · intro v
    have hext (g : (Fin L → α) → (Fin (L-1) → α)) :
        (∑ e, if g e = v then h e else 0) =
          ∑ e : A, if g e.val = v then f e else 0 := by
      calc
        _ = ∑ e, extend A (fun e => if g e.val = v then f e else 0) e := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ A <;> simp [h,extend,he]
        _ = _ := extend_sum _ _
    rw [hext winPrefix, hext winSuffix]
    by_cases hv : v ∈ B
    · have hh := hd ⟨v,hv⟩
      unfold divergence at hh
      have hh' := sub_eq_zero.mp hh
      simpa [t,u,Subtype.ext_iff] using hh'
    · have h1 : ∀ e : A, winPrefix e.val ≠ v := fun e he => hv
        (he ▸ (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).1)
      have h2 : ∀ e : A, winSuffix e.val ≠ v := fun e he => hv
        (he ▸ (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).2)
      simp [h1,h2]

/-- A nonzero mass-zero tangent supported on the truth gives a nonconstant
score under the truth. Otherwise h would be proportional to the read law,
and its zero total mass would force h=0. -/
theorem score_nonconstant (S : Genome α) (L : ℕ) (h : (Fin L → α) → ℚ)
    (hne : h ≠ 0) (hz : ∀ e, readMass S L e = 0 → h e = 0)
    (hm : ∑ e, h e = 0) :
    ∃ a b : Fin L → α, 0 < circularReadPMF S L a ∧ 0 < circularReadPMF S L b ∧
      (h a : ℝ) / (readMass S L a : ℝ) ≠ (h b : ℝ) / (readMass S L b : ℝ) := by
  classical
  let p := circularReadPMF S L
  let f : (Fin L → α) → ℝ := fun e => (h e : ℝ) / (readMass S L e : ℝ)
  have hp := circularReadPMF_isPmf S L
  obtain ⟨hs,hn,_⟩ := readMass_support S L
  let a := hn.choose
  have haQ := (hs a).mp hn.choose_spec
  have ha : 0 < p a := by
    dsimp [p]
    rw [← readMass_eq_circularReadPMF]
    exact_mod_cast haQ
  by_contra! hall
  have hprop : ∀ e, (h e : ℝ) = f a * p e := by
    intro e
    by_cases he : 0 < p e
    · have hfe : f e = f a := hall e a he ha
      have hpos : 0 < (readMass S L e : ℝ) := by
        rw [readMass_eq_circularReadPMF]
        exact he
      have hmul := (div_eq_iff hpos.ne').mp hfe
      rwa [readMass_eq_circularReadPMF] at hmul
    · have hpe : p e = 0 := le_antisymm (le_of_not_gt he) (hp.1 e)
      have hpeQ : readMass S L e = 0 := by
        have hh : (readMass S L e : ℝ) = 0 := (readMass_eq_circularReadPMF S L e).trans hpe
        exact_mod_cast hh
      simp [hz e hpeQ,hpe]
  have hsum : (∑ e, (h e : ℝ)) = 0 := by exact_mod_cast hm
  simp_rw [hprop] at hsum
  rw [← Finset.mul_sum, hp.2, mul_one] at hsum
  apply hne
  funext e
  have he := hprop e
  rw [hsum,zero_mul] at he
  exact_mod_cast he

/-- For every fixed branching truth, the probability of being a maximum
over all positive circular genome lengths tends to zero. The statement is
about maximality, not uniqueness; ties are counted as successes. -/
theorem unrestricted_branching_success_tendsto_zero (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L)
    (hbranch : (genomeNodes (L := L) S.len_pos S.sym).card <
      (support (L := L) S.len_pos S.sym).card) :
    Tendsto (fun n => eventProb (circularReadPMF S L) n
      (fun r => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r))
      atTop (𝓝 0) := by
  classical
  obtain ⟨h,hne,hzero,hmass,hbal⟩ := branching_direction S L hbranch
  obtain ⟨a,b,ha,hb,hneq⟩ := score_nonconstant S L h hne hzero hmass
  let p := circularReadPMF S L
  let f : (Fin L → α) → ℝ := fun e => (h e : ℝ) / (readMass S L e : ℝ)
  have hp := circularReadPMF_isPmf S L
  have hlim := atom_tendsto_zero p f hp a b ha hb hneq 0
  apply squeeze_zero _ _ hlim
  · intro n
    unfold eventProb
    apply Finset.sum_nonneg
    intro r _
    split_ifs
    · exact tupleLikelihood_nonneg p n r hp.1
    · rfl
  · intro n
    unfold atom eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases hpos : ∀ i, 0 < readMass S L (r i)
    · by_cases hmax : ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r
      · have hscore : score f r = 0 :=
          score_zero_of_unrestricted_ML S L n (by omega) r h hpos hmax hzero hmass hbal
        simp [hmax,hscore,p]
      · simp only [hmax,ite_false]
        split_ifs
        · exact tupleLikelihood_nonneg p n r hp.1
        · rfl
    · push Not at hpos
      obtain ⟨i,hi⟩ := hpos
      have hzQ : readMass S L (r i) = 0 :=
        le_antisymm hi ((readMass_law S L).1 _)
      have hzR : p (r i) = 0 := by
        dsimp [p]
        rw [← readMass_eq_circularReadPMF,hzQ,Rat.cast_zero]
      have hz : tupleLikelihood p n r = 0 := by
        unfold tupleLikelihood
        exact Finset.prod_eq_zero (Finset.mem_univ i) hzR
      have hz' : tupleLikelihood (circularReadPMF S L) n r = 0 := hz
      simp [hz,hz']

omit [Fintype α] in
/-- Every observed vertex is the prefix of a support edge. Thus the edge
excess is positive exactly when the support branches. -/
theorem support_card_relation (S : Genome α) (L : ℕ) :
    let A := support (L := L) S.len_pos S.sym
    let B := genomeNodes (L := L) S.len_pos S.sym
    B.card ≤ A.card ∧
      (ScalarPrimitive.NonBranching B A winPrefix winSuffix ↔ B.card = A.card) := by
  classical
  dsimp only
  let A := support (L := L) S.len_pos S.sym
  let B := genomeNodes (L := L) S.len_pos S.sym
  let t : A → B := fun e => ⟨winPrefix e.val,
    (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).1⟩
  have hsurj : Function.Surjective t := by
    intro ⟨v,hv⟩
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hv
    refine ⟨⟨OrientedRigidity.window S.len_pos S.sym r,
      Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩⟩,Subtype.ext ?_⟩
    exact hr
  have hle : B.card ≤ A.card := by
    simpa using Fintype.card_le_of_surjective t hsurj
  change B.card ≤ A.card ∧ (ScalarPrimitive.NonBranching B A winPrefix winSuffix ↔ B.card = A.card)
  refine ⟨hle, ?_⟩
  constructor
  · intro hnb
    have hinj : Function.Injective t := by
      intro e f h
      apply Subtype.ext
      exact hnb (winPrefix e.val) e.val e.property f.val f.property rfl
        (congrArg Subtype.val h).symm
    simpa using (Fintype.card_congr (Equiv.ofBijective t ⟨hinj, hsurj⟩)).symm
  · intro heq
    have hinj : Function.Injective t := by
      by_contra hn
      have hlt := Fintype.card_lt_of_surjective_not_injective t hsurj hn
      have hlt' : B.card < A.card := by simpa using hlt
      omega
    intro v e he f hf hte htf
    have ht : t ⟨e,he⟩ = t ⟨f,hf⟩ := Subtype.ext (hte.trans htf.symm)
    exact congrArg Subtype.val (hinj ht)

/-- In the nonbranching case the exact finite-sample bound implies
convergence of the truth-maximality probability to one. -/
theorem unrestricted_nonbranching_success_tendsto_one (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L)
    (hnb : ScalarPrimitive.NonBranching (genomeNodes (L := L) S.len_pos S.sym)
      (support (L := L) S.len_pos S.sym) winPrefix winSuffix) :
    Tendsto (fun n => eventProb (circularReadPMF S L) n
      (fun r => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r))
      atTop (𝓝 1) := by
  classical
  let m : ℝ := (support (L := L) S.len_pos S.sym).card
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast (Finset.card_pos.mpr (readMass_support S L).2.1)
  have hpos : 0 < 2 / m^2 := by positivity
  have hlin : Tendsto (fun n : ℕ => (2/m^2)*(n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hpos
  have hneg := tendsto_neg_atTop_atBot.comp hlin
  have hExp : Tendsto (fun n : ℕ => Real.exp (-2*(n:ℝ)/m^2)) atTop (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp hneg using 1
    funext n
    dsimp [Function.comp_def]
    congr 1
    ring
  have h := (hExp.const_mul (m*(m-1))).const_sub 1
  simp only [mul_zero, sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro n
    exact unrestricted_nonbranching_success S L n hL hnb
  · intro n
    have hp := circularReadPMF_isPmf S L
    unfold eventProb
    calc
      _ ≤ ∑ r : Fin n → Fin L → α, tupleLikelihood (circularReadPMF S L) n r := by
        apply Finset.sum_le_sum
        intro r _
        split_ifs
        · rfl
        · exact tupleLikelihood_nonneg _ n r hp.1
      _ = 1 := by rw [sum_tupleLikelihood, hp.2, one_pow]

/-- The qualitative dichotomy, with no candidate length restriction. -/
theorem unrestricted_ML_dichotomy (S : Genome α) (L : ℕ) (hL : 2 ≤ L) :
    Tendsto (fun n => eventProb (circularReadPMF S L) n
      (fun r => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r))
      atTop (𝓝 (if ScalarPrimitive.NonBranching (genomeNodes (L := L) S.len_pos S.sym)
        (support (L := L) S.len_pos S.sym) winPrefix winSuffix then (1 : ℝ) else 0)) := by
  classical
  by_cases hnb : ScalarPrimitive.NonBranching (genomeNodes (L := L) S.len_pos S.sym)
      (support (L := L) S.len_pos S.sym) winPrefix winSuffix
  · simpa [hnb] using unrestricted_nonbranching_success_tendsto_one S L hL hnb
  · have hc := support_card_relation S L
    have hne := fun he => hnb (hc.2.mpr he)
    have hlt := lt_of_le_of_ne hc.1 hne
    simpa [hnb] using unrestricted_branching_success_tendsto_zero S L hL hlt

#print axioms support_card_relation
#print axioms unrestricted_nonbranching_success_tendsto_one
#print axioms unrestricted_ML_dichotomy

#print axioms branching_direction
#print axioms score_nonconstant
#print axioms unrestricted_branching_success_tendsto_zero

end AssemblyP1.UnrestrictedBranchingLimit
