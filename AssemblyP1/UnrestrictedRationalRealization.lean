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

/-- The circular read count is a nonnegative integer circulation on the
complete overlap graph, including all zero-count edges. -/
theorem readCount_balanced (S : Genome α) (L : ℕ) :
    CircBalanced winPrefix winSuffix (readCount S L) := by
  classical
  have hCount : readCount S L = specCount (L := L) S.len_pos S.sym := rfl
  rw [hCount]
  intro v
  unfold eOut eIn
  have hz : ∀ e : Fin L → α, e ∉ support S.len_pos S.sym →
      specCount S.len_pos S.sym e = 0 := by
    intro e he
    exact Nat.eq_zero_of_not_pos (fun hp => he ((mem_support_iff S.len_pos S.sym e).mpr hp))
  have hreduce (f : (Fin L → α) → (Fin (L-1) → α)) :
      (∑ e ∈ (Finset.univ.filter (fun e => f e = v)),
        specCount S.len_pos S.sym e) =
      ∑ e ∈ ((support S.len_pos S.sym).filter (fun e => f e = v)),
        specCount S.len_pos S.sym e := by
    symm
    apply Finset.sum_subset
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
    · intro e he hnot
      apply hz
      intro hs
      exact hnot (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp he).2⟩)
  rw [hreduce winPrefix, hreduce winSuffix]
  by_cases hv : v ∈ genomeNodes (L := L) S.len_pos S.sym
  · exact truth_balanced S.len_pos S.sym v hv
  · have hzero (f : (Fin L → α) → (Fin (L-1) → α))
        (hf : ∀ e ∈ support S.len_pos S.sym, f e ∈ genomeNodes (L := L) S.len_pos S.sym) :
        (∑ e ∈ ((support S.len_pos S.sym).filter (fun e => f e = v)),
          specCount S.len_pos S.sym e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have h := Finset.mem_filter.mp he
      exact False.elim (hv (h.2 ▸ hf e h.1))
    rw [hzero winPrefix (fun e he => (mem_nodes_of_mem_support S.len_pos S.sym e he).1),
      hzero winSuffix (fun e he => (mem_nodes_of_mem_support S.len_pos S.sym e he).2)]

/-- Exact rational uniform-start laws have total mass one and satisfy
every overlap-balance equation, including off-support vertices. -/
theorem readMass_law (S : Genome α) (L : ℕ) :
    (∀ e, 0 ≤ readMass S L e) ∧ (∑ e, readMass S L e = 1) ∧
    (∀ v : Fin (L-1) → α,
      (∑ e, if winPrefix e = v then readMass S L e else 0) =
       ∑ e, if winSuffix e = v then readMass S L e else 0) := by
  classical
  refine ⟨fun e => by unfold readMass; positivity, ?_, ?_⟩
  · have h := (FiniteReadRecoveryGenome.circularReadPMF_isPmf S L).2
    simp_rw [← readMass_eq_circularReadPMF] at h
    exact_mod_cast h
  · intro v
    have h := readCount_balanced S L v
    unfold eOut eIn at h
    have hc : (∑ e ∈ (Finset.univ.filter (fun e => winPrefix e = v)),
        (readCount S L e : ℚ)) =
        ∑ e ∈ (Finset.univ.filter (fun e => winSuffix e = v)),
        (readCount S L e : ℚ) := by exact_mod_cast h
    unfold readMass
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_div, hc]

omit [Fintype α] in
/-- The positive read support of a circular genome is nonempty and weakly
connected, with no restriction on read length. -/
theorem readMass_support (S : Genome α) (L : ℕ) :
    let supp := support (L := L) S.len_pos S.sym
    (∀ e, e ∈ supp ↔ 0 < readMass S L e) ∧
    supp.Nonempty ∧ WeakConn winPrefix winSuffix supp := by
  classical
  dsimp
  refine ⟨?_, ScalarPrimitive.support_ne_nil_of_truth S.sym, ?_⟩
  · intro e
    rw [mem_support_iff]
    unfold readMass
    have hden : (0 : ℚ) < S.len := by exact_mod_cast S.len_pos
    rw [div_pos_iff_of_pos_right hden]
    exact Nat.cast_pos.symm
  · intro u v hu hv
    obtain ⟨eu,heu,hue⟩ := hu
    obtain ⟨ev,hev,hve⟩ := hv
    have hmu := mem_nodes_of_mem_support S.len_pos S.sym eu heu
    have hmv := mem_nodes_of_mem_support S.len_pos S.sym ev hev
    have huN : u ∈ genomeNodes (L := L) S.len_pos S.sym := by
      rcases hue with h | h
      · rw [← h]; exact hmu.1
      · rw [← h]; exact hmu.2
    have hvN : v ∈ genomeNodes (L := L) S.len_pos S.sym := by
      rcases hve with h | h
      · rw [← h]; exact hmv.1
      · rw [← h]; exact hmv.2
    exact reachable_to_upath winPrefix winSuffix Finset.Subset.rfl
      (truth_strongly_connected S.len_pos S.sym u huN v hvN)

/-- Every rational tangent vector with zero mass, zero divergence, and
zero coordinates outside the truth support is a feasible two-sided local
perturbation. This discharges the realizability hypotheses of the previous
stationarity theorem for the actual unrestricted candidate universe. -/
theorem score_zero_of_unrestricted_ML
    (S : Genome α) (L n : ℕ) (hL : 1 < L)
    (t : Fin n → Fin L → α) (h : (Fin L → α) → ℚ)
    (hp : ∀ i, 0 < readMass S L (t i))
    (hmax : ∀ D : Genome α, iidLikelihood D L n t ≤ iidLikelihood S L n t)
    (hzero : ∀ e, readMass S L e = 0 → h e = 0)
    (hmass : ∑ e, h e = 0)
    (hbal : ∀ v : Fin (L-1) → α,
      (∑ e, if winPrefix e = v then h e else 0) =
       ∑ e, if winSuffix e = v then h e else 0) :
    ∑ i, (h (t i) : ℝ) / (readMass S L (t i) : ℝ) = 0 := by
  classical
  obtain ⟨hn, hm, hb⟩ := readMass_law S L
  obtain ⟨hs, hne, hc⟩ := readMass_support S L
  let p := readMass S L
  have hlocal : ∀ᶠ x : ℝ in nhds 0, ∀ e, 0 < p e →
      0 < (p e : ℝ) + x * (h e : ℝ) := by
    rw [Filter.eventually_all]
    intro e
    by_cases he : 0 < p e
    · have hcont : Continuous (fun x : ℝ => (p e : ℝ) + x * (h e : ℝ)) := by fun_prop
      have ho : IsOpen {x : ℝ | 0 < (p e : ℝ) + x * (h e : ℝ)} :=
        isOpen_lt continuous_const hcont
      have hmem : (0 : ℝ) ∈ {x : ℝ | 0 < (p e : ℝ) + x * (h e : ℝ)} := by
        simp only [Set.mem_ofPred_eq, zero_mul, add_zero]
        exact_mod_cast he
      filter_upwards [ho.mem_nhds hmem] with x hx _
      exact hx
    · exact Filter.Eventually.of_forall (fun _ hpos => False.elim (he hpos))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  apply unrestricted_max_forces_score_zero S L n hL t h hp hmax
    (support S.len_pos S.sym) hne hc δ hδ
  intro r hr
  have hmem : (r : ℝ) ∈ Metric.ball 0 δ := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr
  have hpos : ∀ e, 0 < p e → 0 < p e + r * h e := by
    intro e he
    have := hball hmem e he
    exact_mod_cast this
  have hvan : ∀ e, ¬ 0 < p e → p e + r * h e = 0 := by
    intro e he
    have hz : p e = 0 := le_antisymm (le_of_not_gt he) (hn e)
    rw [hz, hzero e hz, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e
    by_cases he : 0 < p e
    · exact le_of_lt (hpos e he)
    · exact le_of_eq (hvan e he).symm
  · change ∑ e, (p e + r * h e) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_zero, add_zero]
    exact hm
  · intro v
    change (∑ e, if winPrefix e = v then p e + r * h e else 0) =
      ∑ e, if winSuffix e = v then p e + r * h e else 0
    have hsplit (f : (Fin L → α) → Fin (L-1) → α) :
        (∑ e, if f e = v then p e + r * h e else 0) =
          (∑ e, if f e = v then p e else 0) +
          r * (∑ e, if f e = v then h e else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> simp
    rw [hsplit winPrefix, hsplit winSuffix, hb v, hbal v]
  · intro e
    rw [hs e]
    constructor
    · exact hpos e
    · intro he
      by_contra hn'
      have hz := hvan e hn'
      exact (lt_irrefl (0 : ℚ)) (hz ▸ he)

#print axioms rational_law_realized
#print axioms unrestricted_max_forces_score_zero
#print axioms readMass_law
#print axioms readMass_support
#print axioms score_zero_of_unrestricted_ML

end AssemblyP1.UnrestrictedRationalRealization
