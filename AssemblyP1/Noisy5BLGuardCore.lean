import AssemblyP1.Noisy5Reversal

/-!
# Deterministic population core of the strong whole-read guard (#506 milestone 3)

This module formalizes the *deterministic and combinatorial core* of
`docs/research/full-read-bl-guard-strong-506.md` (independently audited,
PASS with repairs R-1..R-6, repairs applied): the population statistics of its
Section 4 and the case split **Lemma SPLIT**, modulo the audited import
(I-TINY) exactly as the note states it.

Throughout `epsilon = 1/20`, `lambda = 14/15`, `L >= 18`, `h = |S|` with
`L < h < 2L`, `g` a length-`L` word, `p_a(X)` the letter-`a` frequency of `X`,
`R_X(t;a,b) = #{i : X_i = a, X_{i+t} = b}/|X|` (cyclic), and

* `W_block(S) = sum_a Var_W(count_a(W))` over the uniform-start clean
  length-`L` window `W` of `S`, `Wlet = lambda^2 W_block`;
* `Pdiff(S,g) = lambda^2 L^2 sum_a (p_a(S) - p_a(g))^2`;
* `gamma_a(S,g) = lambda |p_a(S) - p_a(g)|`,
  `gamma_Let(S,g) = Wlet(S) + Pdiff(S,g)`;
* `Delta(s,a,b) = R_S(g_0+s;b,a) - R_g(s;b,a)` with `g_0 = h - L`,
  `Dmax = max_{1<=s<=L-1, a, b} |Delta(s,a,b)|`.

The kernel-checked statement is `lemma_split`: for every primitive `S`,
primitive `g`, at the audited scope, at least one of the note's three
alternatives holds: `(BND) Dmax >= 1/(50h)`, `(UM)` some letter has
`gamma_a^2 >= 49/(225 L^4)` or `gamma_a^2 >= 1/(2000 L^3)`, or
`(Q) Wlet >= 1/(500 sqrt L)`.  The hypothesis `TinyEmpty` is exactly (I-TINY)
(the audited imported emptiness statement of `full-read-bl-e9word-506.md`,
Theorem EMPTY-TINY-E2 plus its Section 4.3 corollary); the note's proof is
reproduced from it and from the definitions, with no other assumption.

Not claimed here: Lemma CV, Lemma Q0, the Proposition CONC concentration
events, or the error bound of `Psi_U`; those need the noisy moments and the
Bernstein machinery, which are separate obligations.
-/

namespace AssemblyP1.Noisy5BLGuardCore

open FiniteReadRecovery ResearchQuestions ResearchPopulation SourceFaithfulIs
open NoisyReadModel Noisy5AdjacentLower Noisy5Reversal
open scoped BigOperators Classical

/-- The nonconstant eigenvalue of the 5% substitution channel. -/
noncomputable def lam5 : ℝ := 14 / 15

theorem lam5_sq : lam5 ^ 2 = 196 / 225 := by norm_num [lam5]

theorem lam5_pos : 0 < lam5 := by norm_num [lam5]

/-- Letter count of a length-`L` read. -/
def readCount {L : ℕ} (X : DNARead L) (a : DNA) : ℕ :=
  (Finset.univ.filter (fun i : Fin L => X i = a)).card

/-- Letter count of a circular genome. -/
def genomeCount (S : DNAGenome) (a : DNA) : ℕ :=
  (Finset.univ.filter (fun i : Fin S.len => S.sym i = a)).card

theorem genomeCount_sum (S : DNAGenome) : ∑ a : DNA, genomeCount S a = S.len := by
  unfold genomeCount
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := S.sym) (fun i _ => Finset.mem_univ _)
  simpa using h.symm

theorem readCount_sum {L : ℕ} (X : DNARead L) : ∑ a : DNA, readCount X a = L := by
  unfold readCount
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := X) (fun i _ => Finset.mem_univ _)
  simpa using h.symm

/-- Letter frequency of a circular genome. -/
noncomputable def genomeFreq (S : DNAGenome) (a : DNA) : ℝ :=
  (genomeCount S a : ℝ) / (S.len : ℝ)

/-- Letter frequency of a read. -/
noncomputable def readFreq {L : ℕ} (X : DNARead L) (a : DNA) : ℝ :=
  (readCount X a : ℝ) / (L : ℝ)

theorem genomeFreq_sum (S : DNAGenome) : ∑ a : DNA, genomeFreq S a = 1 := by
  unfold genomeFreq
  rw [← Finset.sum_div, ← Nat.cast_sum, genomeCount_sum]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt S.len_pos))

theorem readFreq_sum {L : ℕ} (hL : 0 < L) (X : DNARead L) :
    ∑ a : DNA, readFreq X a = 1 := by
  unfold readFreq
  rw [← Finset.sum_div, ← Nat.cast_sum, readCount_sum]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt hL))

/-- `W_block(S) = sum_a Var_W(count_a(W))`, `W` the uniform-start clean
length-`L` window of `S`. -/
noncomputable def Wblock (S : DNAGenome) (L : ℕ) : ℝ :=
  (∑ t : Fin S.len, ∑ a : DNA,
      ((readCount (S.window L t) a : ℝ) - (L : ℝ) * genomeFreq S a) ^ 2) /
    (S.len : ℝ)

/-- The letter-variance statistic `Wlet = lambda^2 W_block`. -/
noncomputable def Wlet (S : DNAGenome) (L : ℕ) : ℝ := lam5 ^ 2 * Wblock S L

/-- `Pdiff(S,g) = lambda^2 L^2 sum_a (p_a(S)-p_a(g))^2`. -/
noncomputable def Pdiff (S : DNAGenome) {L : ℕ} (g : DNARead L) : ℝ :=
  lam5 ^ 2 * (L : ℝ) ^ 2 * ∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2

/-- `gamma_a(S,g) = lambda |p_a(S) - p_a(g)|`. -/
noncomputable def gamma (S : DNAGenome) {L : ℕ} (g : DNARead L) (a : DNA) : ℝ :=
  lam5 * |genomeFreq S a - readFreq g a|

/-- `gamma_Let(S,g) = Wlet(S) + Pdiff(S,g)`. -/
noncomputable def gammaLet (S : DNAGenome) {L : ℕ} (g : DNARead L) : ℝ :=
  Wlet S L + Pdiff S g

theorem Wblock_nonneg (S : DNAGenome) (L : ℕ) : 0 ≤ Wblock S L := by
  unfold Wblock
  apply div_nonneg
  · exact Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun a _ => sq_nonneg _))
  · positivity

theorem Wlet_nonneg (S : DNAGenome) (L : ℕ) : 0 ≤ Wlet S L := by
  unfold Wlet
  exact mul_nonneg (sq_nonneg _) (Wblock_nonneg S L)

theorem Pdiff_nonneg (S : DNAGenome) {L : ℕ} (g : DNARead L) : 0 ≤ Pdiff S g := by
  unfold Pdiff
  apply mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact Finset.sum_nonneg (fun a _ => sq_nonneg _)

theorem gamma_nonneg (S : DNAGenome) {L : ℕ} (g : DNARead L) (a : DNA) :
    0 ≤ gamma S g a := by
  unfold gamma
  exact mul_nonneg lam5_pos.le (abs_nonneg _)

theorem gamma_sq (S : DNAGenome) {L : ℕ} (g : DNARead L) (a : DNA) :
    gamma S g a ^ 2 = lam5 ^ 2 * (genomeFreq S a - readFreq g a) ^ 2 := by
  unfold gamma
  rw [mul_pow, sq_abs]

/-- The cyclic index `t mod n`. -/
def cycIdx (n : ℕ) (hn : 0 < n) (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt _ hn⟩

/-- `R_S(t;a,b) = #{i : S_i = a, S_{i+t} = b}/h` (cyclic). -/
noncomputable def lagGenome (S : DNAGenome) (t : ℕ) (a b : DNA) : ℝ :=
  ((Finset.univ.filter (fun i : Fin S.len =>
      S.sym i = a ∧ S.sym (cycIdx S.len S.len_pos (i.val + t)) = b)).card : ℝ) /
    (S.len : ℝ)

/-- `R_g(t;a,b) = #{i : g_i = a, g_{i+t} = b}/L` (cyclic). -/
noncomputable def lagRead {L : ℕ} (hL : 0 < L) (g : DNARead L) (t : ℕ) (a b : DNA) : ℝ :=
  ((Finset.univ.filter (fun i : Fin L =>
      g i = a ∧ g (cycIdx L hL (i.val + t)) = b)).card : ℝ) / (L : ℝ)

/-- `Delta(s,a,b) = R_S(g_0+s;b,a) - R_g(s;b,a)`, `g_0 = h - L`. -/
noncomputable def Delta (S : DNAGenome) {L : ℕ} (hL : 0 < L) (g : DNARead L)
    (s : ℕ) (a b : DNA) : ℝ :=
  lagGenome S (S.len - L + s) b a - lagRead hL g s b a

/-- `Dmax = max_{1<=s<=L-1, a, b} |Delta(s,a,b)|` (indexed by
`s : Fin (L-1)` with `s+1` the lag, so `s = 1..L-1`). -/
noncomputable def Dmax (S : DNAGenome) {L : ℕ} (h2 : 2 ≤ L) (g : DNARead L) : ℝ :=
  let hL : 0 < L := by omega
  ((Finset.univ : Finset (Fin (L - 1) × DNA × DNA)).image
    (fun q => |Delta S hL g (q.1.val + 1) q.2.1 q.2.2|)).max'
    (by
      apply Finset.Nonempty.image
      exact ⟨(⟨0, by omega⟩, 0, 0), Finset.mem_univ _⟩)

/-- **(I-TINY)**, the audited imported emptiness statement, as a hypothesis:
no primitive `S` of length `h`, `L < h < 2L`, and `g` with equal letter
frequencies, `gamma_Let < 1/(250 sqrt L)` and `Dmax < 1/(2h)` exists. -/
def TinyEmpty (L : ℕ) (h2 : 2 ≤ L) : Prop :=
  ∀ (S : DNAGenome) (g : DNARead L), L < S.len → S.len < 2 * L →
    PopulationReduction.IsPrimitive S.sym →
    (∀ a : DNA, genomeFreq S a = readFreq g a) →
    gammaLet S g < 1 / (250 * Real.sqrt (L : ℝ)) →
    Dmax S h2 g < 1 / (2 * (S.len : ℝ)) → False

/-- Nonzero letter-frequency gap has the `1/(L h)` quantum (the note's
small-letter case). -/
theorem freq_gap_quantum (S : DNAGenome) {L : ℕ} (hL : 0 < L) (g : DNARead L)
    (a : DNA) (hne : genomeFreq S a ≠ readFreq g a) :
    1 / ((S.len : ℝ) * (L : ℝ)) ≤ |genomeFreq S a - readFreq g a| := by
  have hnum : ((genomeCount S a : ℤ) * (L : ℤ) -
      (S.len : ℤ) * (readCount g a : ℤ)) ≠ 0 := by
    intro h0
    apply hne
    have hz : (genomeCount S a : ℝ) * (L : ℝ) =
        (S.len : ℝ) * (readCount g a : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h0
      push_cast at this
      linarith
    unfold genomeFreq readFreq
    have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
    have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
    field_simp
    linarith
  have hquot : genomeFreq S a - readFreq g a =
      (((genomeCount S a : ℤ) * (L : ℤ) -
        (S.len : ℤ) * (readCount g a : ℤ) : ℤ) : ℝ) /
        ((S.len : ℝ) * (L : ℝ)) := by
    unfold genomeFreq readFreq
    have hh : (S.len : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt S.len_pos)
    have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
    push_cast
    field_simp
  have hden : (0 : ℝ) < (S.len : ℝ) * (L : ℝ) := by
    have h1 : (0 : ℝ) < (S.len : ℝ) := by exact_mod_cast S.len_pos
    have h2 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    exact mul_pos h1 h2
  rw [hquot, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ hden.le
  have hN : (1 : ℤ) ≤ |((genomeCount S a : ℤ) * (L : ℤ) -
      (S.len : ℤ) * (readCount g a : ℤ))| := by
    have h0 : 0 < |((genomeCount S a : ℤ) * (L : ℤ) -
        (S.len : ℤ) * (readCount g a : ℤ))| := abs_pos.mpr hnum
    omega
  exact_mod_cast hN

/-- `sqrt L <= L` for `L >= 1`. -/
theorem sqrt_le_self {L : ℕ} (hL : 1 ≤ L) : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
  have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h2 : Real.sqrt (L : ℝ) ≤ Real.sqrt ((L : ℝ) * (L : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_mul_self (by linarith)] at h2

/-- **Lemma SPLIT** of the strong guard note, from (I-TINY) and the
definitions. -/
theorem lemma_split (S : DNAGenome) {L : ℕ} (hL : 18 ≤ L)
    (hLh : L < S.len) (hh2 : S.len < 2 * L)
    (hS : PopulationReduction.IsPrimitive S.sym)
    (g : DNARead L) (_hg : PopulationReduction.IsPrimitive g)
    (htiny : TinyEmpty L (by omega)) :
    Dmax S (by omega) g ≥ 1 / (50 * (S.len : ℝ)) ∨
      (∃ a : DNA, 49 / (225 * (L : ℝ) ^ 4) ≤ gamma S g a ^ 2 ∨
        1 / (2000 * (L : ℝ) ^ 3) ≤ gamma S g a ^ 2) ∨
      Wlet S L ≥ 1 / (500 * Real.sqrt (L : ℝ)) := by
  classical
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqrt0 : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL0
  have hlam0 : (0 : ℝ) < lam5 ^ 2 * (L : ℝ) ^ 2 := by
    exact mul_pos (pow_pos lam5_pos 2) (pow_pos hL0 2)
  by_cases hBND : Dmax S (by omega) g ≥ 1 / (50 * (S.len : ℝ))
  · exact Or.inl hBND
  by_cases hUM : ∃ a : DNA, 49 / (225 * (L : ℝ) ^ 4) ≤ gamma S g a ^ 2 ∨
      1 / (2000 * (L : ℝ) ^ 3) ≤ gamma S g a ^ 2
  · exact Or.inr (Or.inl hUM)
  by_cases hQ : Wlet S L ≥ 1 / (500 * Real.sqrt (L : ℝ))
  · exact Or.inr (Or.inr hQ)
  have hQ' : Wlet S L < 1 / (500 * Real.sqrt (L : ℝ)) := not_le.mp hQ
  have hD2 : Dmax S (by omega) g < 1 / (2 * (S.len : ℝ)) := by
    refine lt_of_lt_of_le (not_le.mp hBND) ?_
    exact one_div_le_one_div_of_le
      (mul_pos (by norm_num) (by exact_mod_cast S.len_pos)) (by linarith)
  rcases lt_or_ge (gammaLet S g) (1 / (250 * Real.sqrt (L : ℝ))) with hcase | hcase
  · -- Case `gamma_Let` small: the (I-TINY) pair would have a letter gap
    have hpne : ∃ a : DNA, genomeFreq S a ≠ readFreq g a := by
      by_contra h'
      push Not at h'
      exact htiny S g hLh hh2 hS h' hcase hD2
    obtain ⟨a, ha⟩ := hpne
    have hquant := freq_gap_quantum S (by omega : 0 < L) g a ha
    have hlt : 1 / (2 * (L : ℝ) ^ 2) < |genomeFreq S a - readFreq g a| := by
      refine lt_of_lt_of_le ?_ hquant
      have hh2' : (S.len : ℝ) < 2 * (L : ℝ) := by exact_mod_cast hh2
      apply one_div_lt_one_div_of_lt
        (mul_pos (by exact_mod_cast S.len_pos) (by exact_mod_cast (show 0 < L by omega)))
      nlinarith [hL0, hh2']
    have hsq : (1 / (2 * (L : ℝ) ^ 2)) ^ 2 <
        (genomeFreq S a - readFreq g a) ^ 2 := by
      have h2 : (1 / (2 * (L : ℝ) ^ 2)) ^ 2 <
          |genomeFreq S a - readFreq g a| ^ 2 :=
        pow_lt_pow_left₀ (n := 2) hlt (by positivity) (by norm_num)
      rwa [sq_abs] at h2
    have hval : lam5 ^ 2 * (1 / (2 * (L : ℝ) ^ 2)) ^ 2 =
        49 / (225 * (L : ℝ) ^ 4) := by
      rw [lam5_sq]
      field_simp
      ring
    have hfinal : 49 / (225 * (L : ℝ) ^ 4) ≤ gamma S g a ^ 2 := by
      rw [gamma_sq]
      have hmul : lam5 ^ 2 * (1 / (2 * (L : ℝ) ^ 2)) ^ 2 <
          lam5 ^ 2 * (genomeFreq S a - readFreq g a) ^ 2 :=
        mul_lt_mul_of_pos_left hsq (by norm_num [lam5])
      linarith [hval]
    exact absurd ⟨a, Or.inl hfinal⟩ hUM
  · -- Case `gamma_Let` large: `Pdiff` is large
    have hP : 1 / (500 * Real.sqrt (L : ℝ)) < Pdiff S g := by
      have h2 : 1 / (250 * Real.sqrt (L : ℝ)) ≤ gammaLet S g := hcase
      have hid : 1 / (250 * Real.sqrt (L : ℝ)) = 2 * (1 / (500 * Real.sqrt (L : ℝ))) := by
        ring
      unfold gammaLet at h2
      linarith
    have hsumpos : 0 < ∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2 := by
      have hPdef : Pdiff S g = lam5 ^ 2 * (L : ℝ) ^ 2 *
          ∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2 := rfl
      by_contra hle
      push Not at hle
      rw [hPdef] at hP
      have hle' : lam5 ^ 2 * (L : ℝ) ^ 2 *
          (∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2) ≤
          lam5 ^ 2 * (L : ℝ) ^ 2 * 0 := mul_le_mul_of_nonneg_left hle hlam0.le
      rw [mul_zero] at hle'
      have hc0 : 0 < 1 / (500 * Real.sqrt (L : ℝ)) := by positivity
      linarith
    obtain ⟨a, ha⟩ : ∃ a : DNA, (∑ a : DNA,
        (genomeFreq S a - readFreq g a) ^ 2) / 4 ≤
          (genomeFreq S a - readFreq g a) ^ 2 := by
      by_contra h'
      push Not at h'
      have hcard : (Finset.univ : Finset DNA).card = 4 := by decide
      have hlt : ∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2 <
          ∑ _ : DNA, ((∑ a : DNA,
            (genomeFreq S a - readFreq g a) ^ 2) / 4) := by
        apply Finset.sum_lt_sum
        · intro a _
          exact le_of_lt (h' a)
        · exact ⟨(0 : DNA), Finset.mem_univ _, h' 0⟩
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
      linarith
    have hsum_ge : 1 / (500 * lam5 ^ 2 * (L : ℝ) ^ 2 * Real.sqrt (L : ℝ)) ≤
        ∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2 := by
      have hPdef : Pdiff S g = lam5 ^ 2 * (L : ℝ) ^ 2 *
          ∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2 := rfl
      rw [hPdef] at hP
      have hc : 1 / (500 * lam5 ^ 2 * (L : ℝ) ^ 2 * Real.sqrt (L : ℝ)) =
          1 / (500 * Real.sqrt (L : ℝ)) / (lam5 ^ 2 * (L : ℝ) ^ 2) := by
        ring
      rw [hc]
      exact le_of_lt ((div_lt_iff₀ hlam0).mpr (by linarith))
    have hga : 1 / (2000 * (L : ℝ) ^ 3) ≤
        lam5 ^ 2 * ((∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2) / 4) := by
      have hL1 : Real.sqrt (L : ℝ) ≤ (L : ℝ) := sqrt_le_self (by omega)
      have hle : 1 / (2000 * (L : ℝ) ^ 3) ≤
          1 / (2000 * (L : ℝ) ^ 2 * Real.sqrt (L : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have heq : lam5 ^ 2 * (1 / (500 * lam5 ^ 2 * (L : ℝ) ^ 2 *
            Real.sqrt (L : ℝ)) / 4) = 1 / (2000 * (L : ℝ) ^ 2 * Real.sqrt (L : ℝ)) := by
        have hs : Real.sqrt (L : ℝ) ≠ 0 := ne_of_gt hsqrt0
        have hl : (L : ℝ) ≠ 0 := ne_of_gt hL0
        have hlam : lam5 ≠ 0 := ne_of_gt lam5_pos
        field_simp
        ring
      calc 1 / (2000 * (L : ℝ) ^ 3)
          ≤ 1 / (2000 * (L : ℝ) ^ 2 * Real.sqrt (L : ℝ)) := hle
        _ = lam5 ^ 2 * (1 / (500 * lam5 ^ 2 * (L : ℝ) ^ 2 *
              Real.sqrt (L : ℝ)) / 4) := heq.symm
        _ ≤ lam5 ^ 2 * ((∑ a : DNA, (genomeFreq S a - readFreq g a) ^ 2) / 4) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg lam5)
            linarith
    have hfinal : 1 / (2000 * (L : ℝ) ^ 3) ≤ gamma S g a ^ 2 := by
      rw [gamma_sq]
      exact le_trans hga (mul_le_mul_of_nonneg_left ha (sq_nonneg lam5))
    exact absurd ⟨a, Or.inr hfinal⟩ hUM

#print axioms lemma_split

end AssemblyP1.Noisy5BLGuardCore
