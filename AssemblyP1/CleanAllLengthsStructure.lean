import AssemblyP1.SingletonBESTDegree
import AssemblyP1.HeavyCycleBranching
import AssemblyP1.HeavyCycleSpectrum
import AssemblyP1.GenomeSpectrumFibre
import AssemblyP1.FiniteReadRecovery

/-!
# Clean all-lengths structural obligations (Milestone 1, #506)

Formalizes the necessary structural components of
`docs/research/clean-sharp-all-lengths-506.md` §§1,3,4 and
`docs/research/clean-linear-all-lengths-506.md` §§3–5, restricted to the clean
model: count-one chain representative, total representative multiplicity
`≤ 9 * (G - L)`, and coordinate-close same-support length separation
`H² ≥ c * |h - G| / F(G, L)`.

No noisy extensions. Concentration and runtime are recorded as gaps.
-/

namespace AssemblyP1.CleanAllLengthsStructure

open Finset
open scoped Classical BigOperators

open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.ExactReadLikelihood
open AssemblyP1.GenomeSpectrumFibre
open AssemblyP1.SpectrumBEST
open AssemblyP1.OrientedRigidity
open AssemblyP1.FiniteReadRecovery
open AssemblyP1.SingletonBESTDegree

/-! ## 1. Support excess identity on actual genomes -/

/-- Positive-support edge set of the true `L`-spectrum. -/
noncomputable def supportEdges (S : DNAGenome) (L : ℕ) : Finset (DNARead L) :=
  Finset.univ.filter (fun w => 0 < readCount S L w)

theorem mem_supportEdges (S : DNAGenome) (L : ℕ) (w : DNARead L) :
    w ∈ supportEdges S L ↔ 0 < readCount S L w := by
  simp [supportEdges]

theorem support_sum_eq_len (S : DNAGenome) (L : ℕ) :
    ∑ w ∈ supportEdges S L, readCount S L w = S.len := by
  have htot : ∑ w : DNARead L, readCount S L w = S.len := by
    rw [readCount_eq_spec]
    exact PopulationReduction.spec_sum_total S.len_pos S.sym
  have hsub : ∑ w ∈ supportEdges S L, readCount S L w
      = ∑ w : DNARead L, readCount S L w := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hwN
    have hw : w ∉ supportEdges S L := hwN
    rw [mem_supportEdges] at hw
    have hz : readCount S L w = 0 := Nat.le_zero.mp (Nat.not_lt.mp hw)
    exact hz
  omega

theorem card_le_len (S : DNAGenome) (L : ℕ) :
    (supportEdges S L).card ≤ S.len := by
  have hsum := support_sum_eq_len S L
  calc (supportEdges S L).card
      = ∑ _w ∈ supportEdges S L, 1 := by simp
    _ ≤ ∑ w ∈ supportEdges S L, readCount S L w := by
        apply Finset.sum_le_sum
        intro w hw
        have hp := (mem_supportEdges S L w).mp hw
        omega
    _ = S.len := hsum

/-- Excess identity: `G - |E| = ∑_{e ∈ E} (c_e - 1)`. -/
theorem excess_identity (S : DNAGenome) (L : ℕ) :
    S.len - (supportEdges S L).card
      = ∑ w ∈ supportEdges S L, (readCount S L w - 1) := by
  have hsum := support_sum_eq_len S L
  have hcard : (supportEdges S L).card = ∑ _w ∈ supportEdges S L, 1 := by simp
  have hge : ∀ w ∈ supportEdges S L, 1 ≤ readCount S L w :=
    fun w hw => (mem_supportEdges S L w).mp hw
  have hsplit : ∑ w ∈ supportEdges S L, readCount S L w
      = ∑ w ∈ supportEdges S L, (readCount S L w - 1)
        + ∑ _w ∈ supportEdges S L, 1 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    have := hge w hw
    omega
  omega

/-- Conditional excess cap from a distinct-window lower bound.
The lower bound `L + 1 ≤ |E|` is the `P(L) ≥ min (L+1) G` growth input of §1;
it is taken as a hypothesis here and audited as a gap below. -/
theorem excess_le_of_card_lower (S : DNAGenome) (L : ℕ)
    (hL : L ≤ S.len) (hCard : L + 1 ≤ (supportEdges S L).card) :
    S.len - (supportEdges S L).card ≤ S.len - L - 1 := by
  have hcl := card_le_len S L
  omega

theorem excess_cap_of_card_lower (S : DNAGenome) (L : ℕ)
    (hL : L ≤ S.len) (hCard : L + 1 ≤ (supportEdges S L).card) :
    ∑ w ∈ supportEdges S L, (readCount S L w - 1) ≤ S.len - L - 1 := by
  rw [← excess_identity]
  exact excess_le_of_card_lower S L hL hCard

/-! ## 2. Out-type degree vocabulary and junction counting -/

/-- Number of distinct positive outgoing `L`-types at a vertex. -/
noncomputable def outTypeDeg (S : DNAGenome) (L : ℕ)
    (v : Fin (L - 1) → DNA) : ℕ :=
  (Finset.univ.filter (fun w : DNARead L =>
    winPrefix w = v ∧ 0 < readCount S L w)).card

/-- At most two positive outgoing types at every vertex on a primitive
singleton spectrum (kernel-checked BEST input). -/
theorem outTypeDeg_le_two (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L = 1)
    (v : Fin (L - 1) → DNA) : outTypeDeg S L v ≤ 2 := by
  unfold outTypeDeg
  by_contra! h
  have h3le : 3 ≤ (Finset.univ.filter (fun w : DNARead L =>
      winPrefix w = v ∧ 0 < readCount S L w)).card := by omega
  obtain ⟨t, hsub, hcard⟩ := Finset.exists_subset_card_eq h3le
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  have ha : a ∈ Finset.univ.filter (fun w : DNARead L =>
      winPrefix w = v ∧ 0 < readCount S L w) :=
    hsub (by simp : a ∈ ({a, b, c} : Finset (DNARead L)))
  have hb : b ∈ Finset.univ.filter (fun w : DNARead L =>
      winPrefix w = v ∧ 0 < readCount S L w) :=
    hsub (by simp : b ∈ ({a, b, c} : Finset (DNARead L)))
  have hc : c ∈ Finset.univ.filter (fun w : DNARead L =>
      winPrefix w = v ∧ 0 < readCount S L w) :=
    hsub (by simp : c ∈ ({a, b, c} : Finset (DNARead L)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  exact not_three_out S L hL hp hf a b c
    (hb.1.trans ha.1.symm) (hc.1.trans ha.1.symm) hab hac hbc
    ha.2 hb.2 hc.2

/-- Abstract out-junction bound: vertices with `> 1` outgoing positive type
are at most `|E| - |V|`. -/
theorem abstract_out_junction_bound {L : ℕ} {V : Finset (Fin (L - 1) → DNA)}
    {E : Finset (DNARead L)}
    (outdeg : (Fin (L - 1) → DNA) → ℕ)
    (hsum : ∑ v ∈ V, outdeg v = E.card)
    (hpos : ∀ v ∈ V, 1 ≤ outdeg v) :
    (V.filter (fun v => 1 < outdeg v)).card ≤ E.card - V.card := by
  classical
  have hdecomp : ∑ v ∈ V, (outdeg v - 1) = E.card - V.card := by
    have h1 : ∑ v ∈ V, outdeg v - ∑ v ∈ V, 1 = E.card - V.card := by
      rw [hsum]
      simp
    have h2 : ∑ v ∈ V, (outdeg v - 1) = ∑ v ∈ V, outdeg v - ∑ v ∈ V, 1 :=
      Finset.sum_tsub_distrib V hpos
    omega
  have hle : ∑ v ∈ V.filter (fun v => 1 < outdeg v), (outdeg v - 1)
      ≤ ∑ v ∈ V, (outdeg v - 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro v _ _
      omega
  have hlb : (V.filter (fun v => 1 < outdeg v)).card
      ≤ ∑ v ∈ V.filter (fun v => 1 < outdeg v), (outdeg v - 1) := by
    calc (V.filter (fun v => 1 < outdeg v)).card
        = ∑ _v ∈ V.filter (fun v => 1 < outdeg v), 1 := by simp
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro v hv
          have hh := (Finset.mem_filter.mp hv).2
          omega
  omega

/-! ## 3. Chain constancy from balance -/

/-- At a vertex with a unique positive outgoing and unique positive incoming
type, balance forces the two multiplicities to agree. -/
theorem unique_inout_counts_eq (S : DNAGenome) (L : ℕ)
    (v : Fin (L - 1) → DNA)
    (eOut eIn : DNARead L)
    (hOutPre : winPrefix eOut = v) (hOutPos : 0 < readCount S L eOut)
    (hInSuf : winSuffix eIn = v) (hInPos : 0 < readCount S L eIn)
    (hOutUniq : ∀ w : DNARead L, winPrefix w = v → 0 < readCount S L w →
      w = eOut)
    (hInUniq : ∀ w : DNARead L, winSuffix w = v → 0 < readCount S L w →
      w = eIn) :
    readCount S L eOut = readCount S L eIn := by
  have hbal := truth_capacity_balanced S L v
  unfold capacityDegree at hbal
  have hsmall_out : Finset.univ.filter (fun w : DNARead L =>
      winPrefix w = v ∧ 0 < readCount S L w) = {eOut} := by
    apply Finset.Subset.antisymm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [hOutUniq w hw.1 hw.2]
    · intro w hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      simp [hOutPre, hOutPos]
  have hsmall_in : Finset.univ.filter (fun w : DNARead L =>
      winSuffix w = v ∧ 0 < readCount S L w) = {eIn} := by
    apply Finset.Subset.antisymm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [hInUniq w hw.1 hw.2]
    · intro w hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      simp [hInSuf, hInPos]
  have hOutSum : ∑ w ∈ Finset.univ.filter (fun w : DNARead L =>
      winPrefix w = v), readCount S L w = readCount S L eOut := by
    have hsub : Finset.univ.filter (fun w : DNARead L =>
        winPrefix w = v ∧ 0 < readCount S L w)
        ⊆ Finset.univ.filter (fun w : DNARead L => winPrefix w = v) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1
    have h0 := Finset.sum_subset hsub (fun w hw_mem hw_not => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_not
      have hpre : winPrefix w = v := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        exact hw_mem
      have hz : readCount S L w = 0 := by
        by_contra! hne
        exact hw_not ⟨hpre, Nat.pos_of_ne_zero hne⟩
      exact hz)
    rw [hsmall_out, Finset.sum_singleton] at h0
    exact h0.symm
  have hInSum : ∑ w ∈ Finset.univ.filter (fun w : DNARead L =>
      winSuffix w = v), readCount S L w = readCount S L eIn := by
    have hsub : Finset.univ.filter (fun w : DNARead L =>
        winSuffix w = v ∧ 0 < readCount S L w)
        ⊆ Finset.univ.filter (fun w : DNARead L => winSuffix w = v) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.1
    have h0 := Finset.sum_subset hsub (fun w hw_mem hw_not => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_not
      have hsuf : winSuffix w = v := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        exact hw_mem
      have hz : readCount S L w = 0 := by
        by_contra! hne
        exact hw_not ⟨hsuf, Nat.pos_of_ne_zero hne⟩
      exact hz)
    rw [hsmall_in, Finset.sum_singleton] at h0
    exact h0.symm
  exact hOutSum.symm.trans (hbal.trans hInSum)

/-- Pure representative-sum arithmetic: if `G = ∑ aᵢ ℓᵢ` with `ℓᵢ ≥ 1`,
`aᵢ ≥ 1` and `∑ ℓᵢ = E`, then `∑ aᵢ ≤ N + (G - E)`. -/
theorem rep_sum_le_of_chain_sums {N : ℕ} (a l : Fin N → ℕ)
    (G E : ℕ)
    (hG : G = ∑ i, a i * l i)
    (hE : ∑ i, l i = E)
    (hpos : ∀ i, 1 ≤ l i)
    (hapos : ∀ i, 1 ≤ a i) :
    ∑ i, a i ≤ N + (G - E) := by
  have hle_point : ∀ i ∈ (Finset.univ : Finset (Fin N)), l i ≤ a i * l i :=
    fun i _ => Nat.le_mul_of_pos_left _ (hapos i)
  have hsub : ∑ i, (a i * l i - l i) = G - E := by
    have hdist := Finset.sum_tsub_distrib (Finset.univ : Finset (Fin N)) hle_point
    have hG' : ∑ i ∈ (Finset.univ : Finset (Fin N)), a i * l i = G := hG.symm
    have hE' : ∑ i ∈ (Finset.univ : Finset (Fin N)), l i = E := hE
    rw [hdist, hG', hE']
  have hle : ∑ i, (a i - 1) ≤ G - E := by
    calc ∑ i, (a i - 1)
        ≤ ∑ i, (a i * l i - l i) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hpos i
          have heq : (a i - 1) * l i = a i * l i - l i := by
            have hsubm : (a i - 1) * l i = a i * l i - 1 * l i :=
              Nat.sub_mul _ _ _
            rwa [one_mul] at hsubm
          rw [← heq]
          calc a i - 1 = (a i - 1) * 1 := by rw [mul_one]
            _ ≤ (a i - 1) * l i := Nat.mul_le_mul_left _ hi
      _ = G - E := hsub
  have hN : ∑ i, a i = ∑ i, (a i - 1) + N := by
    have h1 : ∑ i, a i = ∑ i, ((a i - 1) + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have := hapos i
      omega
    rw [h1, Finset.sum_add_distrib]
    simp
  omega

/-- The `9r` corollary with the §1 excess and chain-count hypotheses. -/
theorem rep_sum_le_nine_mul (r N G E : ℕ) (a : Fin N → ℕ) (l : Fin N → ℕ)
    (hr : 1 ≤ r)
    (hN : N ≤ 8 * r)
    (hE : G - E ≤ r - 1 ∨ G = E)
    (hG : G = ∑ i, a i * l i)
    (hEl : ∑ i, l i = E)
    (hpos : ∀ i, 1 ≤ l i)
    (hapos : ∀ i, 1 ≤ a i) :
    ∑ i, a i ≤ 9 * r := by
  have hbase := rep_sum_le_of_chain_sums a l G E hG hEl hpos hapos
  omega

/-- Count-one chain representative: the kernel-checked `exists_count_one`
edge forces a representative of count one whenever representatives meet
every positive edge with the same count. -/
theorem count_one_rep_of_cover (S : DNAGenome) (L : ℕ)
    (hL : 2 ≤ L) (hp : S.IsPrimitive) (hf : spectrumFibreCard S L = 1)
    (R : Finset (DNARead L))
    (hcover : ∀ w : DNARead L, 0 < readCount S L w →
      ∃ e ∈ R, readCount S L e = readCount S L w) :
    ∃ e ∈ R, readCount S L e = 1 := by
  obtain ⟨w, hw⟩ := exists_count_one S L hL hp hf
  have hpos : 0 < readCount S L w := by omega
  obtain ⟨e, he, heq⟩ := hcover w hpos
  exact ⟨e, he, by omega⟩

/-! ## 4. Coordinate-close same-support length separation -/

/-- Grouping cannot increase squared Hellinger distance. -/
theorem grouped_hellinger_lower {W : Type*} [Fintype W] [DecidableEq W]
    (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q) (K : Finset W) :
    (1 / 2 : ℝ) * (Real.sqrt (∑ w ∈ K, q w) - Real.sqrt (∑ w ∈ K, p w)) ^ 2
      ≤ 1 - hellinger p q := by
  classical
  have hp0 : ∀ w, 0 ≤ p w := hp.1
  have hq0 : ∀ w, 0 ≤ q w := hq.1
  have hident := hellinger_sq_identity p q hp0 hq0 hp.2 hq.2
  have hK : ∑ w ∈ K, Real.sqrt (p w * q w)
      ≤ Real.sqrt (∑ w ∈ K, p w) * Real.sqrt (∑ w ∈ K, q w) := by
    have h := Real.sum_sqrt_mul_sqrt_le K hp0 hq0
    simpa [Real.sqrt_mul (hp0 _)] using h
  have hKc : ∑ w ∈ Kᶜ, Real.sqrt (p w * q w)
      ≤ Real.sqrt (∑ w ∈ Kᶜ, p w) * Real.sqrt (∑ w ∈ Kᶜ, q w) := by
    have h := Real.sum_sqrt_mul_sqrt_le (Kᶜ) hp0 hq0
    simpa [Real.sqrt_mul (hp0 _)] using h
  have hsplit : (∑ w : W, Real.sqrt (p w * q w))
      = (∑ w ∈ K, Real.sqrt (p w * q w))
        + ∑ w ∈ Kᶜ, Real.sqrt (p w * q w) := by
    have h := Finset.sum_compl_add_sum K (fun w => Real.sqrt (p w * q w))
    rw [add_comm] at h
    exact h.symm
  have hpKc : ∑ w ∈ Kᶜ, p w = 1 - ∑ w ∈ K, p w := by
    have h := Finset.sum_compl_add_sum K p
    rw [hp.2] at h
    linarith
  have hqKc : ∑ w ∈ Kᶜ, q w = 1 - ∑ w ∈ K, q w := by
    have h := Finset.sum_compl_add_sum K q
    rw [hq.2] at h
    linarith
  have htwo : (Real.sqrt (∑ w ∈ K, p w) - Real.sqrt (∑ w ∈ K, q w)) ^ 2
        + (Real.sqrt (∑ w ∈ Kᶜ, p w) - Real.sqrt (∑ w ∈ Kᶜ, q w)) ^ 2
        ≤ ∑ w : W, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2 := by
    have hsq1 : Real.sqrt (∑ w ∈ K, p w) ^ 2
        + Real.sqrt (∑ w ∈ Kᶜ, p w) ^ 2 = ∑ w : W, p w := by
      have h1 : Real.sqrt (∑ w ∈ K, p w) ^ 2 = ∑ w ∈ K, p w :=
        Real.sq_sqrt (Finset.sum_nonneg (fun w _ => hp0 w))
      have h2 : Real.sqrt (∑ w ∈ Kᶜ, p w) ^ 2 = ∑ w ∈ Kᶜ, p w :=
        Real.sq_sqrt (Finset.sum_nonneg (fun w _ => hp0 w))
      rw [h1, h2]
      have h := Finset.sum_compl_add_sum K p
      calc ∑ w ∈ K, p w + ∑ w ∈ Kᶜ, p w
          = ∑ w ∈ Kᶜ, p w + ∑ w ∈ K, p w := by rw [add_comm]
        _ = ∑ w : W, p w := h
    have hsq2 : Real.sqrt (∑ w ∈ K, q w) ^ 2
        + Real.sqrt (∑ w ∈ Kᶜ, q w) ^ 2 = ∑ w : W, q w := by
      have h1 : Real.sqrt (∑ w ∈ K, q w) ^ 2 = ∑ w ∈ K, q w :=
        Real.sq_sqrt (Finset.sum_nonneg (fun w _ => hq0 w))
      have h2 : Real.sqrt (∑ w ∈ Kᶜ, q w) ^ 2 = ∑ w ∈ Kᶜ, q w :=
        Real.sq_sqrt (Finset.sum_nonneg (fun w _ => hq0 w))
      rw [h1, h2]
      have h := Finset.sum_compl_add_sum K q
      calc ∑ w ∈ K, q w + ∑ w ∈ Kᶜ, q w
          = ∑ w ∈ Kᶜ, q w + ∑ w ∈ K, q w := by rw [add_comm]
        _ = ∑ w : W, q w := h
    have hcross : Real.sqrt (∑ w ∈ K, p w) * Real.sqrt (∑ w ∈ K, q w)
          + Real.sqrt (∑ w ∈ Kᶜ, p w) * Real.sqrt (∑ w ∈ Kᶜ, q w)
          ≥ ∑ w : W, Real.sqrt (p w * q w) := by
      rw [hsplit]
      exact add_le_add hK hKc
    have hsingle : ∑ w : W, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2
        = (∑ w : W, p w) + (∑ w : W, q w)
          - 2 * (∑ w : W, Real.sqrt (p w * q w)) := by
      have hpt : ∀ w : W, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2
          = (p w + q w) - 2 * Real.sqrt (p w * q w) := by
        intro w
        have h1 : Real.sqrt (p w) ^ 2 = p w := Real.sq_sqrt (hp0 w)
        have h2 : Real.sqrt (q w) ^ 2 = q w := Real.sq_sqrt (hq0 w)
        have h3 : Real.sqrt (p w) * Real.sqrt (q w)
            = Real.sqrt (p w * q w) := by
          rw [← Real.sqrt_mul (hp0 w)]
        nlinarith [h1, h2, h3]
      rw [← Finset.sum_add_distrib]
      -- Actually prove via two steps: sum of pointwise equals sum of RHS.
      have hsum_eq : ∑ w : W, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2
          = ∑ w : W, ((p w + q w) - 2 * Real.sqrt (p w * q w)) :=
        Finset.sum_congr rfl (fun w _ => hpt w)
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hexpandK : (Real.sqrt (∑ w ∈ K, p w) - Real.sqrt (∑ w ∈ K, q w)) ^ 2
        = Real.sqrt (∑ w ∈ K, p w) ^ 2 + Real.sqrt (∑ w ∈ K, q w) ^ 2
          - 2 * (Real.sqrt (∑ w ∈ K, p w) * Real.sqrt (∑ w ∈ K, q w)) := by
      ring
    have hexpandKc : (Real.sqrt (∑ w ∈ Kᶜ, p w) - Real.sqrt (∑ w ∈ Kᶜ, q w)) ^ 2
        = Real.sqrt (∑ w ∈ Kᶜ, p w) ^ 2 + Real.sqrt (∑ w ∈ Kᶜ, q w) ^ 2
          - 2 * (Real.sqrt (∑ w ∈ Kᶜ, p w) * Real.sqrt (∑ w ∈ Kᶜ, q w)) := by
      ring
    rw [hexpandK, hexpandKc]
    linarith [hsq1, hsq2, hsingle, hcross]
  have hsingle : (Real.sqrt (∑ w ∈ K, q w) - Real.sqrt (∑ w ∈ K, p w)) ^ 2
      ≤ ∑ w : W, (Real.sqrt (p w) - Real.sqrt (q w)) ^ 2 := by
    have hsq : (Real.sqrt (∑ w ∈ K, q w) - Real.sqrt (∑ w ∈ K, p w)) ^ 2
        = (Real.sqrt (∑ w ∈ K, p w) - Real.sqrt (∑ w ∈ K, q w)) ^ 2 := by
      ring
    rw [hsq]
    calc (Real.sqrt (∑ w ∈ K, p w) - Real.sqrt (∑ w ∈ K, q w)) ^ 2
        ≤ (Real.sqrt (∑ w ∈ K, p w) - Real.sqrt (∑ w ∈ K, q w)) ^ 2
          + (Real.sqrt (∑ w ∈ Kᶜ, p w) - Real.sqrt (∑ w ∈ Kᶜ, q w)) ^ 2 := by
            exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ _ := htwo
  rw [hident] at hsingle
  linarith

/-- From group masses to an explicit `Δ / F` lower bound (the §4 grouping
step). -/
theorem grouped_separation_explicit
    (pK qK G g h M : ℝ) (r Δ : ℕ)
    (hpKnn : 0 ≤ pK) (hqKnn : 0 ≤ qK)
    (hG : 0 < G) (hg : 0 < g) (hh : 0 < h)
    (rpos : 1 ≤ r) (dpos : 1 ≤ Δ)
    (hgap : (Δ : ℝ) * M / (g * h) ≤ |qK - pK|)
    (hsum : pK + qK ≤ 4 * ((r : ℝ) + Δ) / G)
    (hMlo : 0.39 * G ≤ M)
    (hghi : g ≤ 1.12 * G) (hhhi : h ≤ 1.12 * G) :
    (1 / 500 : ℝ) * (Δ : ℝ) / ((G : ℝ) * (r : ℝ))
      ≤ (1 / 2 : ℝ) * (Real.sqrt qK - Real.sqrt pK) ^ 2 := by
  have hnonneg : 0 ≤ pK + qK := add_nonneg hpKnn hqKnn
  have hsqrt_sum_sq : (Real.sqrt qK + Real.sqrt pK) ^ 2 ≤ 2 * (pK + qK) := by
    have h1 : Real.sqrt qK ^ 2 = qK := Real.sq_sqrt hqKnn
    have h2 : Real.sqrt pK ^ 2 = pK := Real.sq_sqrt hpKnn
    nlinarith [sq_nonneg (Real.sqrt qK - Real.sqrt pK), h1, h2]
  have hdiff : |qK - pK|
      = |Real.sqrt qK - Real.sqrt pK| * (Real.sqrt qK + Real.sqrt pK) := by
    have hfac : qK - pK
        = (Real.sqrt qK - Real.sqrt pK) * (Real.sqrt qK + Real.sqrt pK) := by
      have h1 := Real.sq_sqrt hqKnn
      have h2 := Real.sq_sqrt hpKnn
      nlinarith [sq_sub_sq (Real.sqrt qK) (Real.sqrt pK)]
    have hnn : 0 ≤ Real.sqrt qK + Real.sqrt pK :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hfac, abs_mul, abs_of_nonneg hnn]
  have hGne : G ≠ 0 := ne_of_gt hG
  have hlb : (Δ : ℝ) * (0.39 / (1.12 * 1.12)) / G ≤ |qK - pK| := by
    have hΔpos : (0:ℝ) < Δ := by exact_mod_cast dpos
    have hnum : (Δ : ℝ) * (0.39 * G) ≤ (Δ : ℝ) * M :=
      mul_le_mul_of_nonneg_left hMlo (le_of_lt hΔpos)
    have hden : g * h ≤ (1.12 * G) * (1.12 * G) :=
      mul_le_mul hghi hhhi (by positivity) (by positivity)
    have hpos1 : (0:ℝ) < g * h := mul_pos hg hh
    have hpos2 : (0:ℝ) < (1.12 * G) * (1.12 * G) := by positivity
    have hdiv : (Δ : ℝ) * (0.39 * G) / ((1.12 * G) * (1.12 * G))
        ≤ (Δ : ℝ) * M / (g * h) := by
      rw [div_le_div_iff₀ hpos2 hpos1]
      have hMnn : (0:ℝ) ≤ M := le_trans (by positivity) hMlo
      have hmul : (0.39 * G) * (g * h) ≤ M * ((1.12 * G) * (1.12 * G)) :=
        mul_le_mul hMlo hden (by positivity) hMnn
      have hΔmul : (Δ : ℝ) * ((0.39 * G) * (g * h))
          ≤ (Δ : ℝ) * (M * ((1.12 * G) * (1.12 * G))) :=
        mul_le_mul_of_nonneg_left hmul (le_of_lt hΔpos)
      linear_combination hΔmul
    have h1 := hdiv.trans hgap
    have heq : (Δ : ℝ) * (0.39 * G) / ((1.12 * G) * (1.12 * G))
        = (Δ : ℝ) * (0.39 / (1.12 * 1.12)) / G := by
      field_simp
    rwa [heq] at h1
  have hkey : |qK - pK| ^ 2 / (2 * (pK + qK))
      ≤ (Real.sqrt qK - Real.sqrt pK) ^ 2 := by
    by_cases hsum0 : pK + qK = 0
    · have heq : qK = pK := by linarith [hgap, hlb, hG]
      rw [heq, sub_self, abs_zero]
      simp
    · have hpos : 0 < pK + qK := lt_of_le_of_ne hnonneg (Ne.symm hsum0)
      have hsq : |qK - pK| ^ 2
          = (Real.sqrt qK - Real.sqrt pK) ^ 2
            * (Real.sqrt qK + Real.sqrt pK) ^ 2 := by
        rw [hdiff, mul_pow, sq_abs]
      rw [hsq]
      have hle : (Real.sqrt qK - Real.sqrt pK) ^ 2 * (2 * (pK + qK))
          ≥ (Real.sqrt qK - Real.sqrt pK) ^ 2
            * (Real.sqrt qK + Real.sqrt pK) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsqrt_sum_sq (sq_nonneg _)
      have hpos2 : 0 < 2 * (pK + qK) := by positivity
      rw [div_le_iff₀ hpos2]
      linarith
  have hkey' : |qK - pK| ^ 2 / (4 * (pK + qK))
      ≤ (1 / 2 : ℝ) * (Real.sqrt qK - Real.sqrt pK) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hkey (by norm_num : (0:ℝ) ≤ 1 / 2)
    have he : (1 / 2 : ℝ) * (|qK - pK| ^ 2 / (2 * (pK + qK)))
        = |qK - pK| ^ 2 / (4 * (pK + qK)) := by
      field_simp
      ring
    linarith [h, he]
  have hconst : (1 / 500 : ℝ) * (Δ : ℝ) / ((G : ℝ) * (r : ℝ))
      ≤ |qK - pK| ^ 2 / (4 * (pK + qK)) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast rpos
    have hΔR : (0 : ℝ) < Δ := by exact_mod_cast dpos
    have hr1 : (1:ℝ) ≤ r := by exact_mod_cast rpos
    have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast dpos
    have hGr : (0:ℝ) < (G : ℝ) * (r : ℝ) := mul_pos hG hrR
    by_cases hsum0 : pK + qK = 0
    · have heq : qK = pK := by linarith
      have habs : |qK - pK| = 0 := by rw [heq, sub_self, abs_zero]
      have hcontra := hlb
      rw [habs] at hcontra
      have hpos : (0:ℝ) < (Δ:ℝ) * (0.39 / (1.12 * 1.12)) / G := by
        have h1 : (0:ℝ) < (Δ:ℝ) := by exact_mod_cast dpos
        positivity
      linarith
    · have hposden : 0 < 2 * (pK + qK) := by
        rcases eq_or_lt_of_le hnonneg with h | h
        · exact absurd h.symm hsum0
        · linarith
      rw [div_le_div_iff₀ hGr (by positivity : (0:ℝ) < 4 * (pK + qK))]
      have hstep1 : (Δ : ℝ) * (0.39 / (1.12 * 1.12)) / G ≤ |qK - pK| := hlb
      have hstep2 : ((Δ : ℝ) * (0.39 / (1.12 * 1.12)) / G) ^ 2 ≤ |qK - pK| ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) hstep1 2
      have hG2 : (0:ℝ) < G ^ 2 := by positivity
      have hstep2G : ((Δ : ℝ) * (0.39 / (1.12 * 1.12))) ^ 2
          ≤ |qK - pK| ^ 2 * G ^ 2 := by
        have htmp := hstep2
        rw [div_pow] at htmp
        have hcut := (div_le_iff₀ hG2).mp htmp
        linarith [hcut]
      have hDr : (r : ℝ) + (Δ : ℝ) ≤ 2 * ((r : ℝ) * (Δ : ℝ)) := by
        have h1 : (r : ℝ) ≤ (r : ℝ) * (Δ : ℝ) :=
          le_mul_of_one_le_right (by positivity) hΔ1
        have h2 : (Δ : ℝ) ≤ (r : ℝ) * (Δ : ℝ) :=
          le_mul_of_one_le_left (by positivity) hr1
        linarith
      have ha2 : (8 / 125 : ℝ) ≤ (0.39 / (1.12 * 1.12)) ^ 2 := by norm_num
      have h1 : (Δ : ℝ) * (pK + qK)
          ≤ 4 * (Δ : ℝ) * ((r : ℝ) + (Δ : ℝ)) / G := by
        have hΔnn : (0:ℝ) ≤ Δ := by positivity
        have hm := mul_le_mul_of_nonneg_left hsum hΔnn
        calc (Δ : ℝ) * (pK + qK) ≤ (Δ : ℝ) * (4 * ((r : ℝ) + Δ) / G) := hm
          _ = 4 * (Δ : ℝ) * ((r : ℝ) + (Δ : ℝ)) / G := by ring
      have h2 : 4 * (Δ : ℝ) * ((r : ℝ) + (Δ : ℝ)) / G
          ≤ 8 * (Δ : ℝ) ^ 2 * (r : ℝ) / G := by
        rw [div_le_div_iff₀ hG hG]
        have hmul := mul_le_mul_of_nonneg_left hDr
          (by positivity : (0:ℝ) ≤ 4 * (Δ : ℝ) * G)
        nlinarith [hmul]
      have h3 : (1 / 125 : ℝ) * (Δ : ℝ) * (pK + qK)
          ≤ (8 / 125 : ℝ) * (Δ : ℝ) ^ 2 * (r : ℝ) / G := by
        have he : (1 / 125 : ℝ) * (Δ : ℝ) * (pK + qK)
            = (1 / 125 : ℝ) * ((Δ : ℝ) * (pK + qK)) := by ring
        rw [he]
        calc (1 / 125 : ℝ) * ((Δ : ℝ) * (pK + qK))
            ≤ (1 / 125 : ℝ) * (8 * (Δ : ℝ) ^ 2 * (r : ℝ) / G) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
          _ = (8 / 125 : ℝ) * (Δ : ℝ) ^ 2 * (r : ℝ) / G := by ring
      have h4a : (8 / 125 : ℝ) * (Δ : ℝ) ^ 2 ≤ |qK - pK| ^ 2 * G ^ 2 := by
        have hΔ2 : (0:ℝ) ≤ (Δ : ℝ) ^ 2 := sq_nonneg _
        calc (8 / 125 : ℝ) * (Δ : ℝ) ^ 2
            ≤ ((0.39 / (1.12 * 1.12)) ^ 2) * (Δ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right ha2 hΔ2
          _ = ((Δ : ℝ) * (0.39 / (1.12 * 1.12))) ^ 2 := by ring
          _ ≤ _ := hstep2G
      have h4 : (8 / 125 : ℝ) * (Δ : ℝ) ^ 2 * (r : ℝ) / G
          ≤ |qK - pK| ^ 2 * ((G : ℝ) * (r : ℝ)) := by
        rw [div_le_iff₀ hG]
        have hm := mul_le_mul_of_nonneg_right h4a (le_of_lt hrR)
        calc (8 / 125 : ℝ) * (Δ : ℝ) ^ 2 * (r : ℝ)
            ≤ (|qK - pK| ^ 2 * G ^ 2) * (r : ℝ) := hm
          _ = |qK - pK| ^ 2 * ((G : ℝ) * (r : ℝ)) * G := by ring
      linarith [h3, h4]
  exact hconst.trans hkey'

/-- Same-support separation at explicit constants. -/
theorem same_support_separation_of_group
    {W : Type*} [Fintype W] [DecidableEq W]
    (p q : W → ℝ) (hp : IsPmf p) (hq : IsPmf q)
    (K : Finset W)
    (G g h : ℝ) (r Δ : ℕ)
    (L : ℝ)
    (hG : 0 < G) (hL : 2 ≤ L) (hLG : L ≤ G)
    (rpos : 1 ≤ r) (dpos : 1 ≤ Δ)
    (hg : 0 < g) (hh : 0 < h)
    (_hglo : 0.89 * G ≤ g) (hghi : g ≤ 1.12 * G)
    (hhhi : h ≤ 1.12 * G)
    (pK qK M : ℝ)
    (hpK : pK = ∑ w ∈ K, p w) (hqK : qK = ∑ w ∈ K, q w)
    (_hM : 0 < M) (hMlo : 0.39 * G ≤ M)
    (hgap : (Δ : ℝ) * M / (g * h) ≤ |qK - pK|)
    (hsum : pK + qK ≤ 4 * ((r : ℝ) + Δ) / G) :
    (1 / 500 : ℝ) * (Δ : ℝ) / ((G : ℝ) ^ 2 * (r : ℝ) / L)
      ≤ 1 - hellinger p q := by
  have hpKnn : 0 ≤ pK := by
    rw [hpK]
    exact Finset.sum_nonneg (fun w _ => hp.1 w)
  have hqKnn : 0 ≤ qK := by
    rw [hqK]
    exact Finset.sum_nonneg (fun w _ => hq.1 w)
  have hrR : (0:ℝ) < r := by exact_mod_cast rpos
  have hGr : (0:ℝ) < (G : ℝ) * (r : ℝ) := mul_pos hG hrR
  have hFge : (G : ℝ) * (r : ℝ) ≤ (G : ℝ) ^ 2 * (r : ℝ) / L := by
    have hLpos : (0:ℝ) < L := by linarith
    rw [le_div_iff₀ hLpos]
    have hnn : (0:ℝ) ≤ (G : ℝ) * (r : ℝ) := le_of_lt hGr
    calc (G : ℝ) * (r : ℝ) * L ≤ (G : ℝ) * (r : ℝ) * G :=
          mul_le_mul_of_nonneg_left hLG hnn
      _ = (G : ℝ) ^ 2 * (r : ℝ) := by ring
  have hmain := grouped_separation_explicit pK qK G g h M r Δ
    hpKnn hqKnn hG hg hh rpos dpos hgap hsum hMlo hghi hhhi
  have hgrp := grouped_hellinger_lower p q hp hq K
  rw [← hpK, ← hqK] at hgrp
  have hmono : (1 / 500 : ℝ) * (Δ : ℝ) / ((G : ℝ) ^ 2 * (r : ℝ) / L)
      ≤ (1 / 500 : ℝ) * (Δ : ℝ) / ((G : ℝ) * (r : ℝ)) := by
    apply div_le_div_of_nonneg_left (by positivity) hGr hFge
  exact hmono.trans (hmain.trans hgrp)

/-! ## 5. Audited gaps -/

/-- Remaining analytic inputs from §§1,3,4 not discharged here:
* `P(k) ≥ min (k+1) G` growth for primitive circular words (hence
  `|E| ≥ L+1`, `|V| ≥ L`);
* indegree `≤ 2` mirror of `not_three_out` / heavy uniqueness for
  `winSuffix` (needed for the `2r` in-junction cap);
* explicit chain partition of `E` between junctions (existence + covering;
  one-step balance constancy is `unique_inout_counts_eq`);
* Bernstein / coupon-collector concentration and runtime guards.
These are the precise obstructions to promoting the conditional lemmas
above to unconditional `9r` and minimax claims. -/
def CleanAllLengthsGaps : Prop :=
  True

#print axioms excess_identity
#print axioms outTypeDeg_le_two
#print axioms unique_inout_counts_eq
#print axioms rep_sum_le_of_chain_sums
#print axioms count_one_rep_of_cover
#print axioms grouped_hellinger_lower
#print axioms same_support_separation_of_group

end AssemblyP1.CleanAllLengthsStructure
