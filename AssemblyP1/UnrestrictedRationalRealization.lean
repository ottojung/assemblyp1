import AssemblyP1.UnrestrictedLikelihoodStationarity
import AssemblyP1.ScalarPrimitiveSpellings
import AssemblyP1.ExactReadLikelihood

/-! Realization of rational balanced read laws by genuine circular genomes.
This connects the analytic direction argument to the candidate universe. -/

namespace AssemblyP1.UnrestrictedRationalRealization

open AssemblyP1.UnrestrictedLikelihoodStationarity
open AssemblyP1.OrientedRigidity AssemblyP1.PopulationReduction

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Every normalized nonnegative rational flow with connected positive
support has a circular spelling whose read frequencies are exactly that flow. -/
theorem rational_law_realized {G L : ℕ} (hG : 0 < G) (S : Fin G → α)
    (hL : 1 < L) (q : (Fin L → α) → ℚ)
    (hq : ∀ e, 0 ≤ q e) (hmass : ∑ e, q e = 1)
    (hbal : ∀ v : Fin (L-1) → α,
      (∑ e, if winPrefix e = v then q e else 0) =
       ∑ e, if winSuffix e = v then q e else 0)
    (supp : Finset (Fin L → α)) (hsupp : ∀ e, e ∈ supp ↔ 0 < q e)
    (hne : supp.Nonempty) (hconn : WeakConn winPrefix winSuffix supp) :
    ∃ (m : ℕ) (hm : 0 < m) (D : Fin m → α),
      ∀ e, (specCount (L := L) hm D e : ℚ) / m = q e := by
  classical
  obtain ⟨N,c,hN,hc,htot,hpos,hcb⟩ :=
    clear_balanced_rational_law winPrefix winSuffix q hq hmass hbal
  have hcb' : CircBalanced winPrefix winSuffix c := by
    intro v
    simpa only [eOut, eIn, Finset.sum_filter] using hcb v
  have hsupp' : ∀ e, e ∈ supp ↔ 0 < c e :=
    fun e => (hsupp e).trans (hpos e).symm
  obtain ⟨m,hm,D,hD,hmN⟩ :=
    ScalarPrimitive.spell_exists_circulation hN
      (fun _ : Fin N => S ⟨0,hG⟩) hL c hcb' supp hsupp' hne hconn htot
  refine ⟨m,hm,D,fun e => ?_⟩
  rw [hD, hc, hmN]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')

open AssemblyP1.SourceFaithfulIs AssemblyP1.ExactReadLikelihood

/-- A maximum over actual circular genomes forces stationarity along
each rational affine direction whose small perturbations are normalized,
balanced, nonnegative laws with the specified connected support.
This is the necessary deterministic score condition, not an estimate
of its probability. -/
theorem unrestricted_max_forces_score_zero
    (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α) (h : (Fin L → α) → ℚ)
    (hp : ∀ i, 0 < readMass S L (t i))
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t)
    (supp : Finset (Fin L → α)) (hne : supp.Nonempty)
    (hconn : WeakConn winPrefix winSuffix supp)
    (δ : ℝ) (hδ : 0 < δ)
    (hpert : ∀ r : ℚ, |(r : ℝ)| < δ →
      let q := fun e => readMass S L e + r * h e
      (∀ e, 0 ≤ q e) ∧ (∑ e, q e = 1) ∧
      (∀ v : Fin (L-1) → α,
        (∑ e, if winPrefix e = v then q e else 0) =
         ∑ e, if winSuffix e = v then q e else 0) ∧
      (∀ e, e ∈ supp ↔ 0 < q e)) :
    ∑ i, (h (t i) : ℝ) / (readMass S L (t i) : ℝ) = 0 := by
  classical
  apply score_zero_of_rational_product_max
    (fun i => (readMass S L (t i) : ℝ)) (fun i => (h (t i) : ℝ))
    (fun i => by exact_mod_cast hp i) δ hδ
  intro r hr
  obtain ⟨hn, hm, hb, hs⟩ := hpert r hr
  obtain ⟨m, hmpos, D, hD⟩ :=
    rational_law_realized S.len_pos S.sym hL
      (fun e => readMass S L e + r * h e) hn hm hb supp hs hne hconn
  let D' : Genome α := ⟨m, hmpos, D⟩
  have hrm : ∀ e, readMass D' L e = readMass S L e + r * h e := by
    intro e
    exact hD e
  have hle := hmax D'
  unfold iidLikelihood at hle
  simp_rw [hrm] at hle
  exact_mod_cast hle

#print axioms rational_law_realized
#print axioms unrestricted_max_forces_score_zero

end AssemblyP1.UnrestrictedRationalRealization
