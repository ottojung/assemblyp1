import AssemblyP1.CleanExecutableContract

/-! Proof-only key saturation. An actual Euler spelling need not be the
same word as the classical witness used in the mathematical generator.
Use a finite proof-only set of all realizations of the generated keys.
No such set is constructed or traversed by the executable estimator. -/
namespace AssemblyP1.CleanKeySaturation
open Finset SourceFaithfulIs ResearchQuestions ExactReadLikelihood
open FiniteReadRecovery FiniteReadRecoveryGenome CleanCandidateKeys
open CleanCandidateFilter CleanCandidateKeyTransfer CleanThreeBlockRule
open CleanEstimatorComposition CleanCertifiedScore CleanLogPrecision
open EmpiricalDivergence CleanExecutableContract
open scoped Classical

noncomputable def saturate (L H : ℕ) (C : Finset DNAGenome) : Finset DNAGenome :=
  (PrimitiveP2FiniteClass.shortGenomes H).filter (fun D => ∃ T∈C,key L D=key L T)

theorem mem_saturate (L H : ℕ) (C : Finset DNAGenome) (D : DNAGenome) :
    D∈saturate L H C ↔ D.len≤ H ∧ ∃ T∈C,key L D=key L T := by
  simp [saturate,PrimitiveP2FiniteClass.mem_shortGenomes]

theorem sameKeys_saturate (L H : ℕ) (C : Finset DNAGenome)
    (hc : ∀ D∈C,D.len≤ H) : SameKeys L (saturate L H C) C := by
  constructor
  · intro D hD
    exact ((mem_saturate L H C D).mp hD).2
  · intro D hD
    exact ⟨D,(mem_saturate L H C D).mpr ⟨hc D hD,D,hD,rfl⟩,rfl⟩

/-- A key-maximizer is enough: the output need not be exactly one of the
chosen mathematical representatives. The existential witness is proof
data and cannot require enumerating genomes. -/
def KeyRuleValid (L n t : ℕ) (ha : 0 < n/3)
    (A : Rule L (n/3) (n/3) (n-2*(n/3))) : Prop :=
  ∀ x y T, T∈retain L (R L) (fun w => freq w (n/3) y) (x ⟨0,ha⟩)
      (CleanNearGuarded.guarded L n t x ∪ CleanLargeGuarded.guarded L n t (R L) (rep L) x y) →
    ∀ z, tupleLikelihood (circularReadPMF T L) (n-2*(n/3)) z≠0 →
    ∃ D∈retain L (R L) (fun w => freq w (n/3) y) (x ⟨0,ha⟩)
      (CleanNearGuarded.guarded L n t x ∪ CleanLargeGuarded.guarded L n t (R L) (rep L) x y),
      key L (A x y z)=key L D ∧ tupleLikelihood (circularReadPMF D L) (n-2*(n/3)) z≠0 ∧
      intScore L n T z≤ intScore L n D z

theorem ruleValid_of_key (L n t : ℕ) (ha : 0 < n/3)
    (A : Rule L (n/3) (n/3) (n-2*(n/3))) (hA : KeyRuleValid L n t ha A) :
    RuleValid L (n/3) (n/3) (n-2*(n/3)) ha
      (fun x _ => saturate L (n+L) (CleanNearGuarded.guarded L n t x))
      (fun x y => saturate L (n+L) (CleanLargeGuarded.guarded L n t (R L) (rep L) x y))
      (R L) (provider L n) A := by
  classical
  intro x y T hT z hp
  obtain ⟨hTmem,hTk⟩ := Finset.mem_filter.mp hT
  have ht : ∃ U∈CleanNearGuarded.guarded L n t x ∪
      CleanLargeGuarded.guarded L n t (R L) (rep L) x y,key L T=key L U := by
    rcases Finset.mem_union.mp hTmem with h|h
    · obtain ⟨U,hu,hkey⟩ := ((mem_saturate L (n+L) _ T).mp h).2
      exact ⟨U,Finset.mem_union.mpr (Or.inl hu),hkey⟩
    · obtain ⟨U,hu,hkey⟩ := ((mem_saturate L (n+L) _ T).mp h).2
      exact ⟨U,Finset.mem_union.mpr (Or.inr hu),hkey⟩
  obtain ⟨U,hu,hku⟩ := ht
  have hu' : U∈retain L (R L) (fun w => freq w (n/3) y) (x ⟨0,ha⟩)
      (CleanNearGuarded.guarded L n t x ∪ CleanLargeGuarded.guarded L n t (R L) (rep L) x y) :=
    Finset.mem_filter.mpr ⟨hu,(key_keep L _ _ _ T U hku).mp hTk⟩
  have hpU : tupleLikelihood (circularReadPMF U L) (n-2*(n/3)) z≠0 := by
    rw [←key_law hku]
    exact hp
  obtain ⟨D,hD,hkey,hpD,hs⟩ := hA x y U hu' z hpU
  obtain ⟨hd,hdk⟩ := Finset.mem_filter.mp hD
  refine ⟨Finset.mem_filter.mpr ⟨?_,(key_keep L _ _ _ (A x y z) D hkey).mpr hdk⟩,?_,?_⟩
  · rcases Finset.mem_union.mp hd with h|h
    · apply Finset.mem_union.mpr
      left
      apply (mem_saturate L (n+L) _ _).mpr
      exact ⟨(key_len hkey).trans_le (CleanGuardedBounds.near_len_cap L n t x D h),D,h,hkey⟩
    · apply Finset.mem_union.mpr
      right
      apply (mem_saturate L (n+L) _ _).mpr
      exact ⟨(key_len hkey).trans_le ((CleanGuardedBounds.large_len_cap L n t _ _ x y D h).trans (by omega)),D,h,hkey⟩
  · rw [key_law hkey]
    exact hpD
  · unfold provider
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (scaleInt (n+L)))
    exact_mod_cast (calc intScore L n T z = intScore L n U z := key_score L n T U hku z
      _ ≤ intScore L n D z := hs
      _ = intScore L n (A x y z) z := (key_score L n _ _ hkey z).symm)

theorem contract_of_key (A : MainRule)
    (hA : ∀ L n t (ha : 0 < n/3),2≤ L → KeyRuleValid L n t ha (A L n t)) :
    Contract A := by
  intro L n t ha hL
  refine ⟨fun x _ => saturate L (n+L) (CleanNearGuarded.guarded L n t x),
    fun x y => saturate L (n+L) (CleanLargeGuarded.guarded L n t (R L) (rep L) x y),?_,?_,?_⟩
  · intro x y
    exact sameKeys_saturate L _ _ (CleanGuardedBounds.near_len_cap L n t x)
  · intro x y
    exact sameKeys_saturate L _ _ (fun D hd => (CleanGuardedBounds.large_len_cap L n t _ _ x y D hd).trans (by omega))
  · exact ruleValid_of_key L n t ha _ (hA L n t ha hL)

#print axioms sameKeys_saturate
#print axioms ruleValid_of_key
#print axioms contract_of_key
end AssemblyP1.CleanKeySaturation
