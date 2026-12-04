import AssemblyP1.UnrestrictedBranchingLimit
import AssemblyP1.TangentScoreDirections
import AssemblyP1.VectorAtomRate

/-! The paper's full polynomial branching rate. The proof uses independent
rational score directions and a discrete masked-coin bound instead of
multivariate Fourier inversion. -/
namespace AssemblyP1.UnrestrictedBranchingRate

open SourceFaithfulIs OrientedRigidity PopulationReduction ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome
open UnrestrictedRationalRealization UnrestrictedBranchingLimit
open CirculationTangentDimension TangentScoreDirections VectorAtomRate
open Finset Filter
open scoped BigOperators Classical Topology Asymptotics

variable {α : Type} [DecidableEq α] [Fintype α]

section Extension

variable {E : Type} [DecidableEq E]

noncomputable def extendLinear (A : Finset E) : (A → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun := extend A
  map_add' f g := by
    funext e
    by_cases he : e ∈ A <;> simp [extend,he]
  map_smul' c f := by
    funext e
    by_cases he : e ∈ A <;> simp [extend,he]

theorem extendLinear_inj (A : Finset E) : Function.Injective (extendLinear A) := by
  intro f g h
  funext e
  have he := congrFun h e.val
  simpa [extendLinear,extend,e.property] using he

end Extension

def excess (S : Genome α) (L : ℕ) : ℕ :=
  (support (L := L) S.len_pos S.sym).card - (genomeNodes (L := L) S.len_pos S.sym).card

/-- Select d independent rational mass-zero balanced perturbations, all
vanishing outside the truth's positive support. -/
theorem tangent_family (S : Genome α) (L : ℕ) :
    ∃ h : Fin (excess S L) → (Fin L → α) → ℚ,
      LinearIndependent ℚ h ∧
      (∀ j e, readMass S L e = 0 → h j e = 0) ∧
      (∀ j, ∑ e, h j e = 0) ∧
      (∀ j (v : Fin (L-1) → α),
        (∑ e, if winPrefix e = v then h j e else 0) =
          ∑ e, if winSuffix e = v then h j e else 0) := by
  classical
  let A := support (L := L) S.len_pos S.sym
  let B := genomeNodes (L := L) S.len_pos S.sym
  obtain ⟨hs,hne,_⟩ := readMass_support S L
  let t : A → B := fun e => ⟨winPrefix e.val,
    (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).1⟩
  let u : A → B := fun e => ⟨winSuffix e.val,
    (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).2⟩
  let e0 : A := ⟨hne.choose,hne.choose_spec⟩
  let K := (constraints t u (t e0)).ker
  have hdim : excess S L ≤ Module.finrank ℚ K := by
    have hh := tangent_finrank_lower t u (t e0)
    simpa [excess,A,B,K] using hh
  let basis := Module.finBasis ℚ K
  let emb : Fin (excess S L) → Fin (Module.finrank ℚ K) := Fin.castLE hdim
  have hemb : Function.Injective emb := (Fin.castLEEmb hdim).injective
  let f : Fin (excess S L) → (A → ℚ) := fun j => (basis (emb j)).val
  have hf : LinearIndependent ℚ f :=
    (basis.linearIndependent.comp emb hemb).map' K.subtype K.ker_subtype
  let h : Fin (excess S L) → (Fin L → α) → ℚ := fun j => extend A (f j)
  have hh : LinearIndependent ℚ h :=
    hf.map' (extendLinear A) (LinearMap.ker_eq_bot.mpr (extendLinear_inj A))
  refine ⟨h,hh,?_,?_,?_⟩
  · intro j e he
    have hn : e ∉ A := by
      intro ha
      have hp := (hs e).mp ha
      rw [he] at hp
      exact (lt_irrefl (0 : ℚ)) hp
    simp [h,extend,hn]
  · intro j
    have hj := (mem_tangent_iff t u (t e0) (f j)).mp (basis (emb j)).property
    change (∑ e, extend A (f j) e) = 0
    rw [extend_sum]
    exact hj.1
  · intro j v
    have hj := (mem_tangent_iff t u (t e0) (f j)).mp (basis (emb j)).property
    have hext (g : (Fin L → α) → (Fin (L-1) → α)) :
        (∑ e, if g e = v then h j e else 0) =
          ∑ e : A, if g e.val = v then f j e else 0 := by
      calc
        _ = ∑ e, extend A (fun e => if g e.val = v then f j e else 0) e := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ A <;> simp [h,extend,he]
        _ = _ := extend_sum _ _
    rw [hext winPrefix, hext winSuffix]
    by_cases hv : v ∈ B
    · have hbal := hj.2 ⟨v,hv⟩
      unfold divergence at hbal
      have hbal' := sub_eq_zero.mp hbal
      simpa [t,u,Subtype.ext_iff] using hbal'
    · have h1 : ∀ e : A, winPrefix e.val ≠ v := fun e he => hv
        (he ▸ (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).1)
      have h2 : ∀ e : A, winSuffix e.val ≠ v := fun e he => hv
        (he ▸ (mem_nodes_of_mem_support S.len_pos S.sym e.val e.property).2)
      simp [h1,h2]

/-- Truth maximality probability in the exact iid model, counting ties
as successes and allowing all positive circular competitor lengths. -/
noncomputable def successProb (S : Genome α) (L n : ℕ) : ℝ :=
  eventProb (circularReadPMF S L) n
    (fun r => ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r)

theorem successProb_nonneg (S : Genome α) (L n : ℕ) : 0 ≤ successProb S L n := by
  classical
  unfold successProb eventProb
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · exact tupleLikelihood_nonneg _ n r (circularReadPMF_isPmf S L).1
  · rfl

/-- Explicit form of the branching rate: one fixed constant controls all
positive sample sizes with exponent d/2. -/
theorem unrestricted_branching_rate_bound (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hd : 0 < excess S L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      successProb S L n ≤ C * (n:ℝ)^(-(excess S L:ℝ)/2) := by
  classical
  obtain ⟨h,hlin,hzero,hmass,hbal⟩ := tangent_family S L
  let p := readMass S L
  let Y := scoreVector p h
  have hp0 : ∀ e, 0 ≤ p e := (readMass_law S L).1
  have hp1 : ∑ e, p e = 1 := (readMass_law S L).2.1
  obtain ⟨a,b,hb,ha,hLI⟩ :=
    exists_independent_score_differences p h hp0 hp1 hzero hmass hlin
  have hpa : ∀ j, 0 < circularReadPMF S L (a j) := by
    intro j
    rw [← readMass_eq_circularReadPMF]
    exact_mod_cast ha j
  have hpb : 0 < circularReadPMF S L b := by
    rw [← readMass_eq_circularReadPMF]
    exact_mod_cast hb
  obtain ⟨C,hC,hbound⟩ := vectorAtom_rate (circularReadPMF S L) Y
    (excess S L) hd a b (circularReadPMF_isPmf S L) hpa hpb hLI
  refine ⟨C,hC,?_⟩
  intro n hn
  apply le_trans _ (hbound n hn 0)
  unfold successProb vectorAtom eventProb
  apply Finset.sum_le_sum
  intro r _
  by_cases hpos : ∀ i, 0 < readMass S L (r i)
  · by_cases hmax : ∀ D : Genome α, iidLikelihood D L n r ≤ iidLikelihood S L n r
    · have hz : vectorScore Y r = 0 := by
        funext j
        have hscore := score_zero_of_unrestricted_ML S L n (by omega) r (h j)
          hpos hmax (hzero j) (hmass j) (hbal j)
        change (∑ i, Y (r i)) j = 0
        rw [Finset.sum_apply]
        change ∑ i, h j (r i) / readMass S L (r i) = 0
        exact_mod_cast hscore
      simp [hmax,hz]
    · simp only [hmax,ite_false]
      split_ifs
      · exact tupleLikelihood_nonneg _ n r (circularReadPMF_isPmf S L).1
      · rfl
  · push Not at hpos
    obtain ⟨i,hi⟩ := hpos
    have hzQ : readMass S L (r i) = 0 :=
      le_antisymm hi ((readMass_law S L).1 _)
    have hzR : circularReadPMF S L (r i) = 0 := by
      rw [← readMass_eq_circularReadPMF,hzQ,Rat.cast_zero]
    have hz : tupleLikelihood (circularReadPMF S L) n r = 0 := by
      unfold tupleLikelihood
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzR
    simp [hz]

/-- The paper's exact asymptotic statement, with d = |E|-|V|. -/
theorem unrestricted_branching_rate (S : Genome α) (L : ℕ)
    (hL : 2 ≤ L) (hd : 0 < excess S L) :
    (fun n : ℕ => successProb S L n) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(-(excess S L:ℝ)/2)) := by
  obtain ⟨C,_,hC⟩ := unrestricted_branching_rate_bound S L hL hd
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (successProb_nonneg S L n),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact hC n (by omega)

#print axioms tangent_family
#print axioms unrestricted_branching_rate_bound
#print axioms unrestricted_branching_rate

end AssemblyP1.UnrestrictedBranchingRate
