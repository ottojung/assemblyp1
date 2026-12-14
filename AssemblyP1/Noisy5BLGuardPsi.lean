import AssemblyP1.Noisy5BLGuardRandomRepair
import AssemblyP1.Noisy5BLUpperConcentration

/-!
# The remaining conjuncts of the random-half length guard `Psi_U'` (#506 milestone 3)

`docs/research/full-read-bl-guard-strong-506.md` Section 3 defines the strong
whole-read length guard `Psi_U`; `docs/research/full-read-bl-guard-repair-506.md`
Section 4 adds the variance-excess conjunct `U' > Theta` and calls the result
`Psi_U'`.  This module gives the guard a candidate argument and defines the
remaining conjuncts at the note's exact constants, reusing the existing
repository definitions (`readCount`, `genomeFreq`, `readFreq`, `Xbar`, `Ustat`,
`Theta`, `Wblock`, `lam5`, `M5R`, `lagRead`, `lagGenome`, `Delta`):

* the gate `n < 10^7 L (u + ceil(log2 L) + 3)`;
* primitivity of the candidate;
* `(V)`, the per-letter variance test;
* `(UM)`, the letter-mean test;
* `(BND)`, the all-boundary-lag test with `xi_{s,a,b}`;
* `(Q)`, the median-of-means letter statistic (in threshold form);
* `(S)`, the small-`L` imported test, kept as an explicit abstract predicate;
* `(U')`, the variance-excess decision `Udecide`.

The assembled decision is `PsiUc`; its soundness in the variance-excess range
and its completeness union bound are proved from the existing `PsiU_sound` and
`PsiU_accept`.  The concentration of `(V)`, `(UM)`, `(BND)` and `(Q)` is not
proved here: those are the imported audited statements of the source note and
remain explicit hypotheses where needed.  No `sorry`, `admit` or `axiom` is
used.
-/

namespace AssemblyP1.Noisy5BLGuardPsi

open Finset
open scoped BigOperators

open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLUpperConcentration
open AssemblyP1.Noisy5BLStatistic
open AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.NoisyReadModel
open AssemblyP1.FiniteReadRecovery
open AssemblyP1.FiniteBoundedDifferences
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.PopulationReduction

noncomputable section

/-! ## The gate -/

/-- `ceil(log2 L)`, the integer appearing in the guard gate. -/
def ceilLog2 (L : ℕ) : ℕ := Nat.clog 2 L

/-- Step 0 of `Psi_U`: reject below `10^7 L (u + ceil(log2 L) + 3)` reads. -/
def gate (L u n : ℕ) : Bool :=
  decide (10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n)

theorem gate_eq_true_iff (L u n : ℕ) :
    gate L u n = true ↔ 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := by
  simp [gate]

theorem gate_eq_false_iff (L u n : ℕ) :
    gate L u n = false ↔ ¬ 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := by
  simp [gate]

/-! ## Primitivity of the candidate -/

/-- Step 1 of `Psi_U`: the candidate must be primitive. -/
noncomputable def primitiveOk {L : ℕ} (g : DNARead L) : Bool := by
  classical
  exact decide (PopulationReduction.IsPrimitive g)

theorem primitiveOk_eq_true_iff {L : ℕ} (g : DNARead L) :
    primitiveOk g = true ↔ PopulationReduction.IsPrimitive g := by
  simp [primitiveOk]

theorem primitiveOk_eq_false_iff {L : ℕ} (g : DNARead L) :
    primitiveOk g = false ↔ ¬ PopulationReduction.IsPrimitive g := by
  simp [primitiveOk]

/-! ## `(V)`: the per-letter variance test -/

/-- The per-letter unbiased sample variance of the read counts; `Ustat` is
the sum of these four values.  This is the `U'` statistic's decomposition,
not the `(V)` statistic: the guard's `(V)` conjunct uses `Varhat` below,
which is the source note's divisor-`n` empirical variance. -/
noncomputable def Vhat {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) : ℝ :=
  (1 / ((n : ℝ) - 1)) *
    ∑ i : Fin n, ((readCount (r i) a : ℝ) - Xbar r a) ^ 2

/-- The per-letter empirical variance `(1/n) sum_i (X_{i,a} - Xbar_a)^2` of
guard2 Section 3.1, the statistic of the `(V)` conjunct (restated in
`docs/research/full-read-bl-guard-long-506.md` Section 3).  It differs from
the unbiased `Vhat` above by the factor `n/(n-1)`. -/
noncomputable def Varhat {L n : ℕ} (r : Fin n → DNARead L) (a : DNA) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ i : Fin n, ((readCount (r i) a : ℝ) - Xbar r a) ^ 2

theorem Ustat_eq_sum_Vhat {L n : ℕ} (r : Fin n → DNARead L) :
    Ustat r = ∑ a : DNA, Vhat r a := by
  unfold Ustat Vhat Xbar
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem Vhat_nonneg {L n : ℕ} (hn : 2 ≤ n) (r : Fin n → DNARead L) (a : DNA) :
    0 ≤ Vhat r a := by
  unfold Vhat
  apply mul_nonneg _ (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  positivity

/-- The candidate value `V_a(g) = 19 c_a(g)/400 + 59 (L-c_a(g))/3600`. -/
noncomputable def Va {L : ℕ} (g : DNARead L) (a : DNA) : ℝ :=
  19 * (readCount g a : ℝ) / 400 + 59 * ((L - readCount g a : ℕ) : ℝ) / 3600

theorem Va_nonneg {L : ℕ} (g : DNARead L) (a : DNA) : 0 ≤ Va g a := by
  unfold Va
  positivity

/-- The four candidate values sum to `29L/300`, the null expectation of
`U'`. -/
theorem sum_Va {L : ℕ} (g : DNARead L) :
    (∑ a : DNA, Va g a) = 29 * (L : ℝ) / 300 := by
  have hsum : (∑ a : DNA, (readCount g a : ℝ)) = (L : ℝ) := by
    rw [← Nat.cast_sum, readCount_sum]
  have hsum' : (∑ a : DNA, ((L - readCount g a : ℕ) : ℝ)) = 3 * (L : ℝ) := by
    have hterm : ∀ a : DNA, ((L - readCount g a : ℕ) : ℝ) =
        (L : ℝ) - (readCount g a : ℝ) := by
      intro a
      rw [Nat.cast_sub (readCount_le g a)]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card DNA = 4 := by decide
    rw [hcard, nsmul_eq_mul]
    ring
  have h1 : (∑ a : DNA, 19 * (readCount g a : ℝ) / 400) = 19 * (L : ℝ) / 400 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum]
  have h2 : (∑ a : DNA, 59 * ((L - readCount g a : ℕ) : ℝ) / 3600) =
      59 * (3 * (L : ℝ)) / 3600 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum']
  unfold Va
  rw [Finset.sum_add_distrib, h1, h2]
  ring

/-- The four candidate values are `Theta - 49L/450`. -/
theorem sum_Va_eq_Theta {L : ℕ} (g : DNARead L) :
    (∑ a : DNA, Va g a) = Theta L - 49 * (L : ℝ) / 450 := by
  rw [sum_Va]
  unfold Theta
  ring

/-- The variance-test threshold `tau(n,v) = 6L sqrt(0.05 L v / n)`. -/
noncomputable def tauV (L n u : ℕ) : ℝ :=
  6 * (L : ℝ) * Real.sqrt (0.05 * (L : ℝ) * (u : ℝ) / (n : ℝ))

theorem tauV_nonneg (L n u : ℕ) : 0 ≤ tauV L n u := by
  unfold tauV
  positivity

theorem tauV_sq (L n u : ℕ) :
    tauV L n u ^ 2 = 36 * (L : ℝ) ^ 2 * (0.05 * (L : ℝ) * (u : ℝ) / (n : ℝ)) := by
  unfold tauV
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- `(V)` at exponent `v`: every letter's empirical variance is at most
`V_a(g) + tau(n,v)`, using guard2's divisor-`n` statistic `Varhat`.
The guard runs it at `v = u + 2`. -/
def Vconj {L n : ℕ} (v : ℕ) (g : DNARead L) (r : Fin n → DNARead L) : Prop :=
  ∀ a : DNA, Varhat r a ≤ Va g a + tauV L n v

/-! ## `(UM)`: the letter-mean test -/

/-- The letter-mean threshold `tau_UM^2 = 256(u+3)/(nL)`. -/
noncomputable def tauUM (L n u : ℕ) : ℝ :=
  Real.sqrt (256 * ((u + 3 : ℕ) : ℝ) / ((n : ℝ) * (L : ℝ)))

theorem tauUM_sq (L n u : ℕ) :
    tauUM L n u ^ 2 = 256 * ((u + 3 : ℕ) : ℝ) / ((n : ℝ) * (L : ℝ)) := by
  unfold tauUM
  rw [Real.sq_sqrt]
  positivity

theorem tauUM_nonneg (L n u : ℕ) : 0 ≤ tauUM L n u := Real.sqrt_nonneg _

/-- The population mean of `Xbar_a / L` is exactly the centre used by
`(UM)`: `lambda p_a(S) + 1/60`. -/
theorem avg_Xbar_div (S : DNAGenome) {n : ℕ} (hn : 1 ≤ n) {L : ℕ} (hL : 0 < L) (a : DNA) :
    avg (noisy5Law S L) n (fun r : Fin n → DNARead L => Xbar r a / (L : ℝ)) =
      lam5 * genomeFreq S a + 1 / 60 := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact_mod_cast Nat.ne_of_gt this
  have hL0 : (L : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hL
  have hexp : (∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) / (L : ℝ))) =
      lam5 * genomeFreq S a + 1 / 60 := by
    have hm := expect_readCount_eq_mLetter S L a
    unfold AssemblyP1.Noisy5BLGuardRandom.expect at hm
    calc (∑ y : DNARead L, noisy5Law S L y * ((readCount y a : ℝ) / (L : ℝ)))
        = (∑ y : DNARead L, noisy5Law S L y * (readCount y a : ℝ)) / (L : ℝ) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro y _
          ring
      _ = mLetter S L a / (L : ℝ) := by rw [hm]
      _ = lam5 * genomeFreq S a + 1 / 60 := by
          unfold mLetter
          field_simp
          ring
  have hpoint : ∀ r : Fin n → DNARead L,
      Xbar r a / (L : ℝ) =
        (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) / (L : ℝ)) := by
    intro r
    unfold Xbar
    have hsd : (∑ i : Fin n, ((readCount (r i) a : ℝ) / (L : ℝ))) =
        (∑ i : Fin n, (readCount (r i) a : ℝ)) / (L : ℝ) := by
      simpa using (Finset.sum_div (Finset.univ : Finset (Fin n))
        (fun i => (readCount (r i) a : ℝ)) (L : ℝ)).symm
    rw [hsd]
    ring
  simp_rw [hpoint]
  rw [avg_mul]
  rw [show avg (noisy5Law S L) n
      (fun r : Fin n → DNARead L => ∑ i : Fin n, ((readCount (r i) a : ℝ) / (L : ℝ))) =
      ∑ i : Fin n, avg (noisy5Law S L) n
        (fun r : Fin n → DNARead L => ((readCount (r i) a : ℝ) / (L : ℝ))) from
    avg_sum (noisy5Law S L) hp n Finset.univ
      (fun i (r : Fin n → DNARead L) => ((readCount (r i) a : ℝ) / (L : ℝ)))]
  simp_rw [avg_coord (noisy5Law S L) hp n _ (fun y : DNARead L => ((readCount y a : ℝ) / (L : ℝ)))]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp]
  field_simp

/-- The population mean of the per-letter empirical variance `Vhat_a` is
`Var(X_a)` under the noisy read law. -/
theorem avg_Vhat {L n : ℕ} (S : DNAGenome) (hn : 2 ≤ n) (a : DNA) :
    avg (noisy5Law S L) n (fun r : Fin n → DNARead L => Vhat r a) =
      varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) := by
  unfold Vhat Xbar
  exact avg_sampleVar (noisy5Law S L) (noisy5Law_isPmf S L) n hn
    (fun y => (readCount y a : ℝ))


/-- `(UM)`: every letter's empirical mean is within `tau_UM` of the
candidate population value `lambda p_a(g) + 1/60`. -/
def UMconj {L n : ℕ} (u : ℕ) (g : DNARead L) (r : Fin n → DNARead L) : Prop :=
  ∀ a : DNA,
    |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)| ≤ tauUM L n u

/-! ## `(BND)`: the all-boundary-lag test -/

/-- The debiasing score of a read position: `xi_{s,a,b}(Y) = M(a,Y_0) M(b,Y_{L-s})`. -/
noncomputable def xi {L : ℕ} (hL : 0 < L) (Y : DNARead L) (s : Fin (L - 1))
    (a b : DNA) : ℝ :=
  M5R a (Y ⟨0, hL⟩) * M5R b (Y ⟨L - (s.val + 1), by omega⟩)

/-- The empirical mean `xibar_{s,a,b} = (1/n) sum_i xi_{s,a,b}(Y_i)`. -/
noncomputable def xibar {L n : ℕ} (hL : 0 < L) (r : Fin n → DNARead L)
    (s : Fin (L - 1)) (a b : DNA) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, xi hL (r i) s a b

/-- The boundary threshold `tau_B^2 = 64(u+4+ceil(log2(16L)))/n`. -/
noncomputable def tauB (L n u : ℕ) : ℝ :=
  Real.sqrt (64 * ((u + 4 + ceilLog2 (16 * L) : ℕ) : ℝ) / (n : ℝ))

theorem tauB_sq (L n u : ℕ) :
    tauB L n u ^ 2 = 64 * ((u + 4 + ceilLog2 (16 * L) : ℕ) : ℝ) / (n : ℝ) := by
  unfold tauB
  rw [Real.sq_sqrt]
  positivity

theorem tauB_nonneg (L n u : ℕ) : 0 ≤ tauB L n u := Real.sqrt_nonneg _

/-- `(BND)`: every boundary coordinate is within `tau_B` of the candidate
value `R_g(s;b,a) = lagRead g s b a`. -/
def BNDconj {L n : ℕ} (u : ℕ) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) : Prop :=
  ∀ s : Fin (L - 1), ∀ a b : DNA,
    |xibar hL r s a b - lagRead hL g (s.val + 1) b a| ≤ tauB L n u
/-- The population mean of the boundary score `xi_{s,a,b}` is the cyclic lag
pair count `R_S(L-(s+1);a,b)`. -/
theorem expect_xi (S : DNAGenome) {L : ℕ} (hL : 0 < L) (s : Fin (L - 1)) (a b : DNA) :
    AssemblyP1.Noisy5BLGuardRandom.expect (L := L) S
        (fun Y : DNARead L => xi hL Y s a b) =
      lagGenome S (L - (s.val + 1)) a b := by
  classical
  let t : Fin 2 → Fin L := ![⟨0, hL⟩, ⟨L - (s.val + 1), by omega⟩]
  let c : Fin 2 → DNA := ![a, b]
  have ht : Function.Injective t := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hs : s.val < L - 1 := s.isLt
    fin_cases i <;> fin_cases j <;> simp [t] at hval ⊢ <;> omega
  have hz : ∀ x : Fin L, (⟨0, hL⟩ + x : Fin L) = x := by
    intro x
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt x.isLt]
  have hZ : ∀ Y : DNARead L, Zstat c t ⟨0, hL⟩ Y = xi hL Y s a b := by
    intro Y
    simp [Zstat, xi, c, t, Fin.prod_univ_two, hz]
  have hchan : ∀ u : DNARead L,
      (∑ Y : DNARead L, readChannel (1 / 20) u Y * xi hL Y s a b) =
        (if u (t 0) = c 0 then (1 : ℝ) else 0) *
          (if u (t 1) = c 1 then (1 : ℝ) else 0) := by
    intro u
    have h := expect_Zstat c t ht u ⟨0, hL⟩
    rw [Fin.prod_univ_two] at h
    simp only [hz] at h
    have hsum : (∑ Y : DNARead L, readChannel (1 / 20) u Y * Zstat c t ⟨0, hL⟩ Y) =
        ∑ Y : DNARead L, readChannel (1 / 20) u Y * xi hL Y s a b := by
      apply Finset.sum_congr rfl
      intro Y _
      rw [hZ Y]
    rw [hsum] at h
    exact h
  unfold AssemblyP1.Noisy5BLGuardRandom.expect
  calc (∑ Y : DNARead L, noisy5Law S L Y * xi hL Y s a b)
      = ∑ Y : DNARead L,
          ((1 / (S.len : ℝ)) * ∑ t : Fin S.len,
            readChannel (1 / 20) (S.window L t) Y) * xi hL Y s a b := by
        simp_rw [noisy5Law_eq_window]
    _ = ∑ Y : DNARead L, (1 / (S.len : ℝ)) *
          ∑ t : Fin S.len, readChannel (1 / 20) (S.window L t) Y * xi hL Y s a b := by
        apply Finset.sum_congr rfl
        intro Y _
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / (S.len : ℝ)) *
          ∑ Y : DNARead L, ∑ t : Fin S.len,
            readChannel (1 / 20) (S.window L t) Y * xi hL Y s a b := by
        rw [Finset.mul_sum]
    _ = (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
          ∑ Y : DNARead L, readChannel (1 / 20) (S.window L t) Y * xi hL Y s a b := by
        rw [Finset.sum_comm]
    _ = (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
          (if S.window L t ⟨0, hL⟩ = a ∧
            S.window L t ⟨L - (s.val + 1), by omega⟩ = b then (1 : ℝ) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro st _
        rw [hchan]
        by_cases h1 : S.window L st ⟨0, hL⟩ = a <;>
          by_cases h2 : S.window L st ⟨L - (s.val + 1), by omega⟩ = b <;>
          simp [t, c, h1, h2]
    _ = lagGenome S (L - (s.val + 1)) a b := by
        have hsum : (∑ t : Fin S.len,
              (if S.window L t ⟨0, hL⟩ = a ∧
                S.window L t ⟨L - (s.val + 1), by omega⟩ = b then (1 : ℝ) else 0)) =
            ((Finset.univ.filter (fun t : Fin S.len =>
              S.window L t ⟨0, hL⟩ = a ∧
                S.window L t ⟨L - (s.val + 1), by omega⟩ = b)).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          apply Finset.sum_congr rfl
          intro t _
          by_cases h : (S.window L t ⟨0, hL⟩ = a ∧
              S.window L t ⟨L - (s.val + 1), by omega⟩ = b) <;> simp [h]
        rw [hsum]
        unfold lagGenome
        have hcard : (Finset.univ.filter (fun t : Fin S.len =>
            S.window L t ⟨0, hL⟩ = a ∧
              S.window L t ⟨L - (s.val + 1), by omega⟩ = b)) =
            (Finset.univ.filter (fun i : Fin S.len =>
              S.sym i = a ∧
                S.sym (cycIdx S.len S.len_pos (i.val + (L - (s.val + 1)))) = b)) := by
          apply Finset.filter_congr
          intro i _
          simp [SourceFaithfulIs.Genome.window, SourceFaithfulIs.Genome.cycl, cycIdx,
            Nat.mod_eq_of_lt i.isLt]
        rw [hcard]
        ring

/-! ## `(Q)`: the median-of-means letter statistic -/

/-- The number of groups `G_Q = 6u + 25` (odd). -/
def GQ (u : ℕ) : ℕ := 6 * u + 25

/-- Start of the `j`-th consecutive group of the balanced partition. -/
def qStart (n G j : ℕ) : ℕ := j * n / G

/-- End of the `j`-th consecutive group of the balanced partition. -/
def qStop (n G j : ℕ) : ℕ := (j + 1) * n / G

/-- The `j`-th consecutive group: indices `i` with
`j*n/G <= i < (j+1)*n/G`.  The group sizes are `floor(n/G)` or `ceil(n/G)`. -/
def qGroup (n G j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => qStart n G j ≤ i.val ∧ i.val < qStop n G j)

/-- The group letter mean. -/
noncomputable def groupXbar {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n))
    (a : DNA) : ℝ :=
  (1 / (s.card : ℝ)) * ∑ i ∈ s, (readCount (r i) a : ℝ)

/-- The group statistic `Qhat_j`: the sum over letters of the group sample
variances (the group-mean-centred second moment). -/
noncomputable def groupQhat {L n : ℕ} (r : Fin n → DNARead L) (s : Finset (Fin n)) : ℝ :=
  (1 / (s.card : ℝ)) *
    ∑ i ∈ s, ∑ a : DNA, ((readCount (r i) a : ℝ) - groupXbar r s a) ^ 2

/-- The `j`-th group statistic `Qhat_j`. -/
noncomputable def Qhat {L n : ℕ} (u : ℕ) (r : Fin n → DNARead L) (j : Fin (GQ u)) : ℝ :=
  groupQhat r (qGroup n (GQ u) j.val)

/-- The `(Q)` threshold `tau_Q^2 = 49 L^2 (u+2)/n`. -/
noncomputable def tauQ (L n u : ℕ) : ℝ :=
  Real.sqrt (49 * (L : ℝ) ^ 2 * ((u + 2 : ℕ) : ℝ) / (n : ℝ))

theorem tauQ_sq (L n u : ℕ) :
    tauQ L n u ^ 2 = 49 * (L : ℝ) ^ 2 * ((u + 2 : ℕ) : ℝ) / (n : ℝ) := by
  unfold tauQ
  rw [Real.sq_sqrt]
  positivity

theorem tauQ_nonneg (L n u : ℕ) : 0 ≤ tauQ L n u := Real.sqrt_nonneg _

/-- `(Q)`, in threshold form.  Since `G_Q = 6u+25` is odd, the median
`Qmed` satisfies `Qmed <= t` iff at least `(G_Q+1)/2` groups have
`Qhat_j <= t`; this is exactly the note's median test. -/
def Qconj {L n : ℕ} (u : ℕ) (r : Fin n → DNARead L) : Prop :=
  (GQ u) / 2 + 1 ≤
    (Finset.univ.filter (fun j : Fin (GQ u) => Qhat u r j ≤ 29 * (L : ℝ) / 300 + tauQ L n u)).card

theorem GQ_odd (u : ℕ) : GQ u % 2 = 1 := by
  unfold GQ
  omega

/-! ## The assembled candidate guard -/

/-- The non-`U'` conjuncts of `Psi_U'`.  `(S)` is the imported small-`L`
test, kept as an explicit predicate `Sconj`; `(V)` is always present, and for
`L >= 18` the conjuncts `(UM)`, `(BND)`, `(Q)` are added. -/
def otherConj {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) (g : DNARead L)
    (r : Fin n → DNARead L) : Prop :=
  Vconj (u + 2) g r ∧
    (L ≤ 17 → Sconj r) ∧
    (18 ≤ L → UMconj u g r ∧ BNDconj u hL g r ∧ Qconj u r)

/-- The full non-`U'` conjunction of `Psi_U'`: gate, primitivity and the
conjuncts of `otherConj`. -/
def OtherFull {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) (g : DNARead L)
    (r : Fin n → DNARead L) : Prop :=
  gate L u n = true ∧ primitiveOk g = true ∧ otherConj u hL Sconj g r

/-- Classical decidability of the assembled non-`U'` conjunction. -/
instance decidablePred_otherConj {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj] (g : DNARead L) :
    DecidablePred (otherConj u hL Sconj g) :=
  fun _r => Classical.propDecidable _

/-- Classical decidability of the full non-`U'` conjunction. -/
instance decidablePred_otherFull {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj] (g : DNARead L) :
    DecidablePred (OtherFull u hL Sconj g) :=
  fun _r => Classical.propDecidable _

/-- The candidate guard `Psi_U'`: the `U'` decision together with the full
non-`U'` conjunction (gate, primitivity and `otherConj`). -/
noncomputable def PsiUc {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (r : Fin n → DNARead L) : Bool :=
  PsiU (OtherFull u hL Sconj g) r

theorem PsiUc_eq_true {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (r : Fin n → DNARead L) :
    PsiUc u hL Sconj g r = true ↔
      gate L u n = true ∧ primitiveOk g = true ∧
        otherConj u hL Sconj g r ∧ Udecide r = true := by
  rw [PsiUc, PsiU_eq_true]
  simp only [OtherFull]
  tauto

theorem PsiUc_reject_of_gate {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (r : Fin n → DNARead L) (h : gate L u n = false) :
    PsiUc u hL Sconj g r = false := by
  have hnot : ¬ PsiUc u hL Sconj g r = true := by
    intro htrue
    have h2 := (PsiUc_eq_true u hL Sconj g r).mp htrue
    rw [h] at h2
    exact Bool.noConfusion h2.1
  cases hb : PsiUc u hL Sconj g r <;> simp_all

theorem PsiUc_reject_of_not_primitive {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (r : Fin n → DNARead L) (h : primitiveOk g = false) :
    PsiUc u hL Sconj g r = false := by
  have hnot : ¬ PsiUc u hL Sconj g r = true := by
    intro htrue
    have h2 := (PsiUc_eq_true u hL Sconj g r).mp htrue
    rw [h] at h2
    exact Bool.noConfusion h2.2.1
  cases hb : PsiUc u hL Sconj g r <;> simp_all

/-- Soundness of the assembled guard in the variance-excess range: when
`W_block(S) > L/4`, the `U'` conjunct alone rejects every candidate. -/
theorem PsiUc_sound {L n u : ℕ} (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (S : DNAGenome) (hL2 : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 200 * (L : ℝ) ^ 3 * u / 52500 ≤ (n : ℝ))
    (hD : (L : ℝ) / 4 < Wblock S L) :
    eventProb (noisy5Law S L) n (fun r => PsiUc u hL Sconj g r = true) ≤
      (1 / 2 : ℝ) ^ (u + 2) :=
  PsiU_sound (OtherFull u hL Sconj g) S hL2 hn hu hnth hD

/-- Completeness of the assembled guard: if the non-`U'` conjuncts fail with
probability at most `A`, the assembled guard accepts with probability at least
`1 - A - 2^{-u}` at `h = L`. -/
theorem PsiUc_accept {L n u : ℕ} (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (S : DNAGenome) (hSL : S.len = L) (hL2 : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (A : ℝ) (hOther : 1 - A ≤ eventProb (noisy5Law S L) n (OtherFull u hL Sconj g)) :
    1 - (A + (1 / 2 : ℝ) ^ u) ≤
      eventProb (noisy5Law S L) n (fun r => PsiUc u hL Sconj g r = true) :=
  PsiU_accept (OtherFull u hL Sconj g) S hSL hL2 hn hu hnth A hOther

/-! ## Strengthening the accept side of the `U'` decision -/

/-- The accept side of the variance-excess decision at `h = L`, with the
stronger `2^{-(u+2)}` tail of `U_tail` (Lemma VE item 4). -/
theorem Udecide_accept_strong {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    1 - (1 / 2 : ℝ) ^ (u + 2) ≤
      eventProb (noisy5Law S L) n (fun r => Udecide r = true) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have htail := U_tail S hSL hL hn hu hnth
  have hcompl := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl
    (noisy5Law S L) hp n (fun r => Theta L < Ustat r)
  simp only [not_lt] at hcompl
  have hcongr : eventProb (noisy5Law S L) n (fun r => Ustat r ≤ Theta L) =
      eventProb (noisy5Law S L) n (fun r => Udecide r = true) := by
    apply eventProb_congr
    intro r
    simp [Udecide]
  linarith [hcompl, htail, hcongr]

/-! ## Deterministic consequences of the statistical conjuncts -/

/-- If two numbers are each within `t` of a common centre, they are within
`2t` of each other. -/
theorem abs_sub_le_two {x y z t : ℝ} (h1 : |x - y| ≤ t) (h2 : |x - z| ≤ t) :
    |z - y| ≤ 2 * t := by
  calc |z - y| = |(z - x) + (x - y)| := by ring_nf
    _ ≤ |z - x| + |x - y| := abs_add_le _ _
    _ = |x - z| + |x - y| := by rw [abs_sub_comm z x]
    _ ≤ t + t := add_le_add h2 h1
    _ = 2 * t := by ring

/-- Acceptance of `(UM)` plus the letter-mean concentration event forces the
population letter gap to be at most `2 tau_UM`. -/
theorem UM_gap_le {L n u : ℕ} (S : DNAGenome) (g : DNARead L)
    (r : Fin n → DNARead L) (hacc : UMconj u g r)
    (hmean : ∀ a : DNA,
      |Xbar r a / (L : ℝ) - (lam5 * genomeFreq S a + 1 / 60)| ≤ tauUM L n u) :
    ∀ a : DNA, gamma S g a ≤ 2 * tauUM L n u := by
  intro a
  have h1 := hacc a
  have h2 := hmean a
  have h3 := abs_sub_le_two h1 h2
  have h4 : (lam5 * genomeFreq S a + 1 / 60) - (lam5 * readFreq g a + 1 / 60) =
      lam5 * (genomeFreq S a - readFreq g a) := by ring
  rw [h4] at h3
  have h5 : lam5 * |genomeFreq S a - readFreq g a| =
      |lam5 * (genomeFreq S a - readFreq g a)| := by
    rw [abs_mul, abs_of_nonneg lam5_pos.le]
  unfold gamma
  rw [h5]
  exact h3

/-- Acceptance of `(BND)` plus the truth-mean concentration event forces the
population boundary gap `Delta` to be at most `2 tau_B`. -/
theorem BND_gap_le {L n u : ℕ} (S : DNAGenome) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (hacc : BNDconj u hL g r)
    (hmean : ∀ (s : Fin (L - 1)) (a b : DNA),
      |xibar hL r s a b - lagGenome S (S.len - L + (s.val + 1)) b a| ≤ tauB L n u) :
    ∀ (s : Fin (L - 1)) (a b : DNA),
      |Delta S hL g (s.val + 1) a b| ≤ 2 * tauB L n u := by
  intro s a b
  have h1 := hacc s a b
  have h2 := hmean s a b
  have h3 := abs_sub_le_two h1 h2
  unfold Delta
  exact h3

/-- If `L <= |S|` and `|S| != L` then `L < |S|`: the soundness case is the
strict one. -/
theorem len_gt_of_ne {S : DNAGenome} {L : ℕ} (hL : L ≤ S.len) (hne : S.len ≠ L) :
    L < S.len :=
  lt_of_le_of_ne hL (Ne.symm hne)

/-! ## Reject forms and per-component contradictions -/

theorem not_Vconj_iff {L n : ℕ} (v : ℕ) (g : DNARead L) (r : Fin n → DNARead L) :
    ¬ Vconj v g r ↔ ∃ a : DNA, Va g a + tauV L n v < Varhat r a := by
  unfold Vconj
  simp only [not_forall, not_le]

theorem not_UMconj_iff {L n : ℕ} (u : ℕ) (g : DNARead L) (r : Fin n → DNARead L) :
    ¬ UMconj u g r ↔ ∃ a : DNA,
      tauUM L n u < |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)| := by
  unfold UMconj
  simp only [not_forall, not_le]

theorem not_BNDconj_iff {L n : ℕ} (u : ℕ) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) :
    ¬ BNDconj u hL g r ↔ ∃ (s : Fin (L - 1)) (a b : DNA),
      tauB L n u < |xibar hL r s a b - lagRead hL g (s.val + 1) b a| := by
  unfold BNDconj
  simp only [not_forall, not_le]

theorem not_Qconj_iff {L n : ℕ} (u : ℕ) (r : Fin n → DNARead L) :
    ¬ Qconj u r ↔
      (Finset.univ.filter
        (fun j : Fin (GQ u) => Qhat u r j ≤ 29 * (L : ℝ) / 300 + tauQ L n u)).card <
        (GQ u) / 2 + 1 := by
  unfold Qconj
  exact not_le

theorem GQ_pos (u : ℕ) : 0 < GQ u := by
  unfold GQ
  omega

/-- The median threshold form uses `(G_Q+1)/2` groups, the median rank for
odd `G_Q`. -/
theorem GQ_half_succ (u : ℕ) : GQ u / 2 + 1 = (GQ u + 1) / 2 := by
  unfold GQ
  omega

/-- Acceptance of `(BND)` and the truth-mean event contradict a boundary gap
of the size separated by Lemma SPLIT, provided `2 tau_B` is smaller than the
gap scale. -/
theorem BND_contra {L n u : ℕ} (S : DNAGenome) (hL : 0 < L) (g : DNARead L)
    (r : Fin n → DNARead L) (hacc : BNDconj u hL g r)
    (hmean : ∀ (s : Fin (L - 1)) (a b : DNA),
      |xibar hL r s a b - lagGenome S (S.len - L + (s.val + 1)) b a| ≤ tauB L n u)
    (hsep : 2 * tauB L n u < 1 / (50 * (S.len : ℝ)))
    (hgap : ∃ (s : Fin (L - 1)) (a b : DNA),
      1 / (50 * (S.len : ℝ)) ≤ |Delta S hL g (s.val + 1) a b|) : False := by
  obtain ⟨s, a, b, hg⟩ := hgap
  have h := BND_gap_le S hL g r hacc hmean s a b
  linarith

/-- Acceptance of `(UM)` and the truth-mean event contradict a letter gap
above `2 tau_UM`. -/
theorem UM_contra {L n u : ℕ} (S : DNAGenome) (g : DNARead L)
    (r : Fin n → DNARead L) (a : DNA) (hacc : UMconj u g r)
    (hmean : ∀ a : DNA,
      |Xbar r a / (L : ℝ) - (lam5 * genomeFreq S a + 1 / 60)| ≤ tauUM L n u)
    (hsep : 4 * tauUM L n u ^ 2 < gamma S g a ^ 2) : False := by
  have h := UM_gap_le S g r hacc hmean a
  have ht : 0 ≤ tauUM L n u := tauUM_nonneg _ _ _
  have hg : 0 ≤ gamma S g a := gamma_nonneg S g a
  nlinarith [h, ht, hg]

/-! ## Strong accept side and deterministic gate/primitivity reduction -/

/-- The accept side of the assembled guard with the stronger `2^{-(u+2)}`
variance-excess tail; this is `PsiU_accept` with `U_tail` in place of the
weaker `2^{-u}` decision. -/
theorem PsiU_accept_strong {L n u : ℕ} (Other : (Fin n → DNARead L) → Prop)
    [DecidablePred Other] (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (A : ℝ) (hOther : 1 - A ≤ eventProb (noisy5Law S L) n Other) :
    1 - (A + (1 / 2 : ℝ) ^ (u + 2)) ≤
      eventProb (noisy5Law S L) n (fun r => PsiU Other r = true) := by
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hacc := Udecide_accept_strong S hSL hL hn hu hnth
  have hc1 := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl
    (noisy5Law S L) hp n Other
  have hc2 := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl
    (noisy5Law S L) hp n (fun r => Udecide r = true)
  have hc3 := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl
    (noisy5Law S L) hp n (fun r => PsiU Other r = true)
  have hor := AssemblyP1.DirectSpectrumRecovery.eventProb_or_le (noisy5Law S L) hp n
    (fun r => ¬ Other r) (fun r => ¬ (Udecide r = true))
  have hmono : eventProb (noisy5Law S L) n (fun r => ¬ PsiU Other r = true) ≤
      eventProb (noisy5Law S L) n (fun r => ¬ Other r ∨ ¬ (Udecide r = true)) := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro r _
    by_cases h : ¬ PsiU Other r = true
    · have h2 : ¬ Other r ∨ ¬ (Udecide r = true) := by
        rw [PsiU_eq_true] at h
        exact not_and_or.mp h
      rw [ite_eq_left h, ite_eq_left h2]
    · rw [ite_eq_right h]
      by_cases h2 : ¬ Other r ∨ ¬ (Udecide r = true)
      · rw [ite_eq_left h2]
        exact tupleLikelihood_nonneg _ _ _ hp.1
      · rw [ite_eq_right h2]
  have hor' : eventProb (noisy5Law S L) n (fun r => ¬ Other r ∨ ¬ (Udecide r = true)) ≤
      (eventProb (noisy5Law S L) n (fun r => ¬ Other r) +
        eventProb (noisy5Law S L) n (fun r => ¬ (Udecide r = true))) := by
    unfold eventProb
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases h1 : ¬ Other r <;> by_cases h2 : ¬ (Udecide r = true)
    · simp [h1, h2]
      exact tupleLikelihood_nonneg _ _ _ hp.1
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hfail : eventProb (noisy5Law S L) n (fun r => ¬ PsiU Other r = true) ≤
      A + (1 / 2 : ℝ) ^ (u + 2) := by
    have hle := le_trans hmono hor'
    linarith
  linarith

/-- The gate and primitivity are deterministic functions of `(n,L,u)` and
`g`, so when both hold the full conjunction has the same probability as the
`otherConj` alone. -/
theorem eventProb_OtherFull_eq {L n : ℕ} (u : ℕ) (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj] (g : DNARead L)
    (S : DNAGenome) (hgate : gate L u n = true) (hprim : primitiveOk g = true) :
    eventProb (noisy5Law S L) n (OtherFull u hL Sconj g) =
      eventProb (noisy5Law S L) n (otherConj u hL Sconj g) := by
  apply AssemblyP1.Noisy5BLUpperConcentration.eventProb_congr
  intro r
  unfold OtherFull
  rw [hgate, hprim]
  simp

/-- Completeness of the assembled guard from completeness of `otherConj`
alone, once the deterministic gate and primitivity hold. -/
theorem PsiUc_accept_of_other {L n u : ℕ} (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (S : DNAGenome) (hSL : S.len = L) (hL2 : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hgate : gate L u n = true) (hprim : primitiveOk g = true)
    (A : ℝ) (hOther : 1 - A ≤ eventProb (noisy5Law S L) n (otherConj u hL Sconj g)) :
    1 - (A + (1 / 2 : ℝ) ^ u) ≤
      eventProb (noisy5Law S L) n (fun r => PsiUc u hL Sconj g r = true) := by
  apply PsiUc_accept hL Sconj g S hSL hL2 hn hu hnth A
  convert hOther using 1
  exact eventProb_OtherFull_eq u hL Sconj g S hgate hprim

/-- The strong accept side of the assembled guard. -/
theorem PsiUc_accept_strong {L n u : ℕ} (hL : 0 < L)
    (Sconj : (Fin n → DNARead L) → Prop) [DecidablePred Sconj]
    (g : DNARead L) (S : DNAGenome) (hSL : S.len = L) (hL2 : 2 ≤ L) (hn : 2 ≤ n)
    (hu : 3 ≤ u)
    (hnth : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (A : ℝ) (hOther : 1 - A ≤ eventProb (noisy5Law S L) n (OtherFull u hL Sconj g)) :
    1 - (A + (1 / 2 : ℝ) ^ (u + 2)) ≤
      eventProb (noisy5Law S L) n (fun r => PsiUc u hL Sconj g r = true) :=
  PsiU_accept_strong (OtherFull u hL Sconj g) S hSL hL2 hn hu hnth A hOther

end

end AssemblyP1.Noisy5BLGuardPsi
