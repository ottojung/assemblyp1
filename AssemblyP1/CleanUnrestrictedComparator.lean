import AssemblyP1.CleanMinimaxResult

/-! The bounded truth class has only finitely many linear genome words.
An arbitrary summable randomized output kernel can move all mass on
out-of-class lengths to a single default word without decreasing its
success on any truth in the class. Thus the finite-support minimax
comparison imposes no restriction on the randomized comparator. -/
set_option autoImplicit false
namespace AssemblyP1.CleanUnrestrictedComparator
open Finset SourceFaithfulIs ResearchQuestions
open FiniteReadRecovery FiniteReadRecoveryGenome CleanBoundaryL CleanMinimaxDefinition
open scoped Classical BigOperators

noncomputable def boundedGenomes (B : ℕ) : Finset DNAGenome :=
  (Finset.range B).biUnion fun h =>
    Finset.univ.image (fun s : Fin (h+1) → DNA => (⟨h+1,by omega,s⟩ : DNAGenome))

theorem mem_bounded (B : ℕ) (D : DNAGenome) :
    D∈boundedGenomes B ↔ D.len≤B := by
  constructor
  · intro h
    obtain ⟨k,hk,hs⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s,_,he⟩ := Finset.mem_image.mp hs
    have hlen := congrArg Genome.len he
    have hk' := Finset.mem_range.mp hk
    dsimp at hlen
    omega
  · intro h
    cases D with
    | mk len hp sym =>
      cases len with
      | zero => omega
      | succ k =>
        apply Finset.mem_biUnion.mpr
        refine ⟨k,Finset.mem_range.mpr (by simpa using h),?_⟩
        exact Finset.mem_image.mpr ⟨sym,Finset.mem_univ _,rfl⟩

noncomputable def fullError {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (r : Fin n → DNARead L) (S : DNAGenome) : ℝ :=
  ∑' D, A r D*(if IsRotation D S then 0 else 1)

/-- Arbitrary countably supported output laws, not restricted to a
finite output set. The comparator can depend on B, with no time bound. -/
def Feasible (B L n : ℕ) (δ : ℝ) : Prop :=
  ∃ A : (Fin n → DNARead L) → DNAGenome → ℝ,
    (∀ r, (∀ D,0≤A r D) ∧ Summable (A r) ∧ ∑' D,A r D=1) ∧
    ∀ S,InClass B L S →
      ∑ r,tupleLikelihood (circularReadPMF S L) n r*fullError A r S≤δ

theorem full_error_eq {L n : ℕ} (A : (Fin n → DNARead L) → DNAGenome → ℝ)
    (r : Fin n → DNARead L) (S : DNAGenome) (C : Finset DNAGenome)
    (ha : ∀ D,0≤A r D) (hs : Summable (A r)) (h1 : ∑' D,A r D=1)
    (hc : ∀ D,IsRotation D S → D∈C) :
    fullError A r S=1-outputMass A C r S := by
  let good := fun D => A r D*(if IsRotation D S then (1:ℝ) else 0)
  let bad := fun D => A r D*(if IsRotation D S then (0:ℝ) else 1)
  have hg : Summable good := hs.of_nonneg_of_le (by intro D; dsimp [good]; split_ifs <;> simp [ha])
    (by intro D; dsimp [good]; split_ifs <;> simp [ha])
  have hb : Summable bad := hs.of_nonneg_of_le (by intro D; dsimp [bad]; split_ifs <;> simp [ha])
    (by intro D; dsimp [bad]; split_ifs <;> simp [ha])
  have hsum : (∑' D, (good D+bad D))=1 := by
    have he : (fun D=>good D+bad D)=A r := by
      funext D
      dsimp [good,bad]
      split_ifs <;> simp
    rw [he]
    exact h1
  rw [hg.tsum_add hb] at hsum
  have hgood : ∑' D,good D=outputMass A C r S := by
    unfold outputMass
    apply tsum_eq_sum
    intro D hD
    have hn : ¬IsRotation D S := fun hr=>hD (hc D hr)
    simp [good,hn]
  rw [hgood] at hsum
  change (∑' D,bad D)=1-outputMass A C r S
  linarith

theorem finite_of_unrestricted (B L n : ℕ) (δ : ℝ)
    (h : Feasible B L n δ) : CleanMinimaxDefinition.Feasible B L n δ := by
  obtain ⟨A,hA,herr⟩ := h
  let d := CleanStatisticalTheorem.fallback 1
  let C := insert d (boundedGenomes B)
  let extra := fun r => 1-∑ D∈C,A r D
  let A' := fun r D=>A r D+(if D=d then extra r else 0)
  have hd : d∈C := Finset.mem_insert_self _ _
  have hextra (r : Fin n → DNARead L) : 0≤extra r := by
    have hl := (hA r).2.1.sum_le_tsum C (fun D _=>(hA r).1 D)
    rw [(hA r).2.2] at hl
    unfold extra
    linarith
  have hA' (r : Fin n → DNARead L) : (∀ D,0≤A' r D) ∧ ∑ D∈C,A' r D=1 := by
    constructor
    · intro D
      unfold A'
      apply add_nonneg ((hA r).1 D)
      split_ifs
      · exact hextra r
      · exact le_rfl
    · unfold A'
      rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left hd]
      unfold extra
      ring
  refine ⟨C,A',hA',?_⟩
  intro S hS
  apply le_trans _ (herr S hS)
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left
  · rw [errorMass_eq_one_sub A' C hA',full_error_eq A r S C
      (hA r).1 (hA r).2.1 (hA r).2.2]
    · apply sub_le_sub_left
      unfold outputMass
      apply Finset.sum_le_sum
      intro D _
      apply mul_le_mul_of_nonneg_right
      · unfold A'
        have hx : 0≤(if D=d then extra r else 0) := by split_ifs <;> simp [hextra]
        linarith
      · split_ifs <;> norm_num
    · intro D hr
      apply Finset.mem_insert_of_mem
      apply (mem_bounded B D).mpr
      exact hr.choose.trans_le hS.2.2.1
  · apply tupleLikelihood_nonneg
    intro w
    unfold circularReadPMF
    positivity

theorem unrestricted_of_finite (B L n : ℕ) (δ : ℝ)
    (h : CleanMinimaxDefinition.Feasible B L n δ) : Feasible B L n δ := by
  obtain ⟨C,A,hA,herr⟩ := h
  let A' := fun r D=>if D∈C then A r D else 0
  have hs (r : Fin n → DNARead L) : ∀ D∉C,A' r D=0 := by
    intro D hD
    simp [A',hD]
  refine ⟨A',?_,?_⟩
  · intro r
    refine ⟨?_,summable_of_ne_finset_zero (hs r),?_⟩
    · intro D
      unfold A'
      split_ifs
      · exact (hA r).1 D
      · exact le_rfl
    · rw [tsum_eq_sum (hs r)]
      calc
        ∑ D∈C,A' r D=∑ D∈C,A r D := by
          apply Finset.sum_congr rfl
          intro D hD
          simp [A',hD]
        _=1 := (hA r).2
  · intro S hS
    have he (r : Fin n → DNARead L) : fullError A' r S=errorMass A C r S := by
      unfold fullError errorMass
      rw [tsum_eq_sum (s:=C) (by intro D hD; simp [A',hD])]
      apply Finset.sum_congr rfl
      intro D hD
      simp [A',hD]
    simp_rw [he]
    exact herr S hS

theorem feasible_iff (B L n : ℕ) (δ : ℝ) :
    Feasible B L n δ ↔ CleanMinimaxDefinition.Feasible B L n δ :=
  ⟨finite_of_unrestricted B L n δ,unrestricted_of_finite B L n δ⟩

#print axioms feasible_iff
end AssemblyP1.CleanUnrestrictedComparator
