import AssemblyP1.CleanRAMVerified
import AssemblyP1.CleanUnrestrictedComparator

/-! Closed clean milestone: the exact same fixed RAM estimator attains
the uniform sample guarantee against arbitrary randomized output laws.
The evaluation ceiling is a parameter of the comparison alone. -/
set_option autoImplicit false
namespace AssemblyP1.CleanRAMMinimax
open SourceFaithfulIs ResearchQuestions FiniteReadRecovery FiniteReadRecoveryGenome
open CleanBoundaryL CleanExplicitOutput CleanRAMMachine CleanRAMMachineStep
open CleanRAMEndToEnd CleanRAMVerified
open CleanRAMDecode (regVal)
open CleanRAMOutput CleanUnrestrictedComparator
open scoped Classical BigOperators

theorem feasible_exists (B L : ℕ) (δ : ℝ) (hL : 2≤L)
    (hδ0 : 0<δ) (hδ : δ≤1/8) : ∃ n,Feasible B L n δ := by
  obtain ⟨n,hn⟩ := CleanMinimaxResult.feasible_exists B L δ hL hδ0 hδ
  exact ⟨n,(feasible_iff B L n δ).mpr hn⟩

/-- The unrestricted minimax sample threshold, with the existence proof
supplied by the verified finite-output upper bound. -/
noncomputable def Nstar (B L : ℕ) (δ : ℝ) (h : ∃ n,Feasible B L n δ) : ℕ :=
  Nat.find h

theorem Nstar_feasible (B L : ℕ) (δ : ℝ) (h : ∃ n,Feasible B L n δ) :
    Feasible B L (Nstar B L δ h) δ := Nat.find_spec h

theorem threshold_eq (B L : ℕ) (δ : ℝ) (h : ∃ n,Feasible B L n δ)
    (hf : ∃ n,CleanMinimaxDefinition.Feasible B L n δ) :
    Nstar B L δ h=CleanMinimaxDefinition.Nstar B L δ hf := by
  unfold Nstar CleanMinimaxDefinition.Nstar
  apply Nat.le_antisymm
  · exact Nat.find_min' h ((feasible_iff B L _ δ).mpr (Nat.find_spec hf))
  · exact Nat.find_min' hf ((feasible_iff B L _ δ).mp (Nat.find_spec h))

theorem boundary_one (L : ℕ) (δ : ℝ) (hL : 2≤L)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ n,Feasible L L n δ) :
    Nstar L L δ he=1 := by
  rw [threshold_eq L L δ he (CleanMinimaxResult.feasible_exists L L δ hL hδ0 hδ)]
  exact CleanMinimaxResult.boundary_one L δ hL hδ0 hδ _

theorem minimax_bounds (B L : ℕ) (δ : ℝ) (hL : 2≤L) (hBL : L<B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ n,Feasible B L n δ) :
    CleanGenomeSelection.scale B L*Real.log (1/δ)/24≤Nstar B L δ he ∧
      Nstar B L δ he≤⌈360000000*CleanGenomeSelection.scale B L*Real.log (1/δ)⌉₊+1 := by
  rw [threshold_eq B L δ he (CleanMinimaxResult.feasible_exists B L δ hL hδ0 hδ)]
  exact ⟨CleanMinimaxResult.minimax_lower B L δ hL hBL hδ0 hδ _,
    CleanMinimaxResult.minimax_upper B L δ hL hδ0 hδ _⟩

theorem competitive_unrestricted (B L m n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (hm : Feasible B L m δ) (hn : 10000000000*m≤n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n (fun r=>
        ¬IsRotation (estimate CleanRAMComplete.code constant
          (CleanRAMConfidence.encode (CleanMinimaxDefinition.exponent δ)) (materialize r)) S)≤δ :=
  competitive_machine B L m n δ hL hLB hδ0 hδ (finite_of_unrestricted B L m δ hm) hn

theorem competitive_minimum (B L n : ℕ) (δ : ℝ) (hL : 2≤L) (hLB : L≤B)
    (hδ0 : 0<δ) (hδ : δ≤1/8) (he : ∃ m,Feasible B L m δ)
    (hn : 10000000000*Nstar B L δ he≤n) :
    ∀ S,InClass B L S →
      eventProb (circularReadPMF S L) n (fun r=>
        ¬IsRotation (estimate CleanRAMComplete.code constant
          (CleanRAMConfidence.encode (CleanMinimaxDefinition.exponent δ)) (materialize r)) S)≤δ :=
  competitive_unrestricted B L (Nstar B L δ he) n δ hL hLB hδ0 hδ (Nstar_feasible B L δ he) hn

theorem uniform_clean_machine :
    ∃ (program : Code) (C : ℕ), 0<C ∧
      (∀ (n L : ℕ) (bs : List Bool) (r : Input n L),
        2≤L → CleanRAMConfidence.Normalized bs →
        ∃ t k,advance k ([program],initial r bs)=some ([],t) ∧
          k≤C*max 1 n*L ∧
          runState program C bs r=some t ∧
          regVal t 27=(estimate program C bs r).len ∧
          OutputAt t 0 (Array.ofFn (estimate program C bs r).sym)) ∧
      (∀ (B L m n : ℕ) (δ : ℝ),
        2≤L → L≤B → 0<δ → δ≤1/8 → Feasible B L m δ →
        10000000000*m≤n →
        ∀ S,InClass B L S →
          eventProb (circularReadPMF S L) n (fun r=>
            ¬IsRotation (estimate program C
              (CleanRAMConfidence.encode (CleanMinimaxDefinition.exponent δ)) (materialize r)) S)≤δ) := by
  obtain ⟨program,C,hC,hRuntime,hStat⟩ := CleanRAMVerified.uniform_clean_machine
  refine ⟨program,C,hC,hRuntime,?_⟩
  intro B L m n δ hL hLB hδ0 hδ hm hn
  exact hStat B L m n δ hL hLB hδ0 hδ (finite_of_unrestricted B L m δ hm) hn

#print axioms threshold_eq
#print axioms boundary_one
#print axioms minimax_bounds
#print axioms competitive_minimum
#print axioms uniform_clean_machine
end AssemblyP1.CleanRAMMinimax
