import AssemblyP1.Noisy5BLGuardQ6
import AssemblyP1.Noisy5BLTail
import AssemblyP1.OrientedRigidity

/-!
# The concrete small-`L` test `Psi_{L-1}` and its completeness (#506 milestone 3, exactly `eps = 1/20`)

`docs/research/full-read-bl-guard3-506.md` Proposition 3.3 defines, for
`2 <= L <= 17`, the test `Psi_{L-1}` at order `k = L-1`: linear
`(L-1)`-mer inverse-channel frequencies on `supp_{L-1}(g)` with thresholds
`tau_w^2 = 10^5 (F_w + 1/L)(u + B_w)/n`, `B_w = ceil(log2(2/F_w))`, plus the
letter-mean test at `Lambda_1 = 256`, behind the gate `C_G = 10^6`.
`docs/research/full-read-bl-guard-long-506.md` Section 3 uses it as the `(S)`
conjunct of `Psi_long` at exponent `u+34`, with completeness `2^-(u+34)`.

The previous Lean assembly (`AssemblyP1/Noisy5BLGuardQ6.lean`) kept `(S)` as an
abstract predicate `Sconj` with the completeness hypothesis `hS`.  This module
defines the concrete test `SconjSmall` at the note's exact statistic,
thresholds and constants, and proves its completeness at `h = L` for
`g` a rotation of `S`:

* `expect_prod_M`: the mean of a product of inverse-channel scores over one
  noisy read is the average of its match indicators over the cyclic windows;
* `expect_Tsmall`: `E[T_w] = F_w(g)` at `h = L`, i.e. the linear statistic is
  exactly centred at the candidate frequency;
* `abs_Tsmall_le`: the crude uniform bound `|T_w| <= alpha^{L-1} <= 3`;
* `lin_tail`: Bernstein at the note's threshold `tau_w`, failure `2^-(u+5)`;
* `um_letter_tail`: the letter-mean part, failure `2^-(u+5)` per letter;
* `gateSmall_of_threshold`: the gate is implied at the `2^29` sample scale;
* `SconjSmall_accept`: `Pr[Psi_{L-1} accepts] >= 1 - 2^-u` at
  `n >= 10^6 L (u + ln L)`;
* `PsiUc_accept_rotate_le_noS`: the `hS`-free corollary of
  `PsiUc_accept_rotate_le` with `Sconj := SconjSmall u g`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

namespace AssemblyP1.Noisy5BLGuardQ7

open Finset
open scoped BigOperators

open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardRandom
open AssemblyP1.Noisy5BLGuardRandomRepair
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLStatistic
open AssemblyP1.Noisy5BLUpperConcentration
open AssemblyP1.Noisy5BLTail
open AssemblyP1.Noisy5BLGuardLag
open AssemblyP1.Noisy5BLGuardConc
open AssemblyP1.Noisy5BLGuardQ6
open AssemblyP1.Noisy5BLGuardQ5
open AssemblyP1.Noisy5AdjacentLower
open AssemblyP1.NoisyReadModel
open AssemblyP1.FiniteReadRecovery
open AssemblyP1.SourceFaithfulIs
open AssemblyP1.ResearchQuestions
open AssemblyP1.OrientedRigidity

noncomputable section

variable {L : ℕ}

/-! ## 1. The concrete test `Psi_{L-1}` -/

/-- The order-`(L-1)` words: `(L-1)`-mers over `DNA`. -/
abbrev Kmer (L : ℕ) := DNARead (L - 1)

/-- The `j`-th coordinate of a linear `(L-1)`-window of a length-`L` read. -/
def kIdx (j : Fin (L - 1)) : Fin L :=
  ⟨j.val, by have := j.isLt; omega⟩

/-- The `x`-th start of a linear `(L-1)`-window, as a position in `Fin L`. -/
def xIdx (hL : 2 ≤ L) (x : Fin 2) : Fin L :=
  ⟨x.val, by have := x.isLt; omega⟩

/-- The `j`-th coordinate of the linear `(L-1)`-window starting at `x`. -/
def linPos (hL : 2 ≤ L) (x : Fin 2) (j : Fin (L - 1)) : Fin L :=
  ⟨x.val + j.val, by
    have hx := x.isLt
    have hj := j.isLt
    omega⟩

theorem linPos_injective (hL : 2 ≤ L) (x : Fin 2) :
    Function.Injective (linPos (L := L) hL x) := by
  intro j1 j2 h
  have hv := congrArg Fin.val h
  simp only [linPos] at hv
  exact Fin.ext (by omega)

/-- `xIdx` is `linPos` at `j = 0`. -/
theorem xIdx_eq_linPos_zero (hL : 2 ≤ L) (x : Fin 2) :
    xIdx hL x = linPos hL x ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [xIdx, linPos]

/-- The two-start linear `(L-1)`-mer score `Z_x(Y) = prod_j M(w_j, Y_{x+j})`. -/
def Zsmall (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) : ℝ :=
  ∏ j : Fin (L - 1), M5R (w j) (Y (linPos hL x j))

/-- The read statistic `T_w = (Z_0 + Z_1)/2` of the small-`L` test. -/
def Tsmall (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) : ℝ :=
  (Zsmall w Y hL 0 + Zsmall w Y hL 1) / 2

/-- The uniform bound `|Z_x| <= alpha^{L-1}`. -/
theorem abs_Zsmall_le (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) (x : Fin 2) :
    |Zsmall w Y hL x| ≤ alpha5 ^ (L - 1) := by
  unfold Zsmall
  calc |∏ j : Fin (L - 1), M5R (w j) (Y (linPos hL x j))|
      = ∏ j : Fin (L - 1), |M5R (w j) (Y (linPos hL x j))| := Finset.abs_prod _ _
    _ ≤ ∏ _j : Fin (L - 1), alpha5 :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => M5R_abs_le _ _)
    _ = alpha5 ^ (L - 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The uniform bound `|T_w| <= alpha^{L-1}`. -/
theorem abs_Tsmall_le (w : Kmer L) (Y : DNARead L) (hL : 2 ≤ L) :
    |Tsmall w Y hL| ≤ alpha5 ^ (L - 1) := by
  unfold Tsmall
  have h0 := abs_Zsmall_le w Y hL 0
  have h1 := abs_Zsmall_le w Y hL 1
  have h2 : |Zsmall w Y hL 0 + Zsmall w Y hL 1| ≤
      alpha5 ^ (L - 1) + alpha5 ^ (L - 1) := by
    calc |Zsmall w Y hL 0 + Zsmall w Y hL 1|
        ≤ |Zsmall w Y hL 0| + |Zsmall w Y hL 1| := abs_add_le _ _
      _ ≤ alpha5 ^ (L - 1) + alpha5 ^ (L - 1) := add_le_add h0 h1
  have hd2 : |(2 : ℝ)| = 2 := by norm_num
  calc |(Zsmall w Y hL 0 + Zsmall w Y hL 1) / 2|
      = |Zsmall w Y hL 0 + Zsmall w Y hL 1| / 2 := by rw [abs_div, hd2]
    _ ≤ (alpha5 ^ (L - 1) + alpha5 ^ (L - 1)) / 2 := by linarith
    _ = alpha5 ^ (L - 1) := by ring

/-- The support `supp_{L-1}(g)` of cyclic `(L-1)`-windows of the candidate. -/
def suppSmall (hL : 0 < L) (g : DNARead L) : Finset (Kmer L) :=
  OrientedRigidity.genomeNodes (L := L) hL g

/-- The multiplicity `c_{L-1}(w;g)` of a cyclic `(L-1)`-window. -/
def countSmall (hL : 0 < L) (g : DNARead L) (w : Kmer L) : ℕ :=
  OrientedRigidity.nodeCount (L := L) hL g w

/-- The candidate frequency `F_w(g) = c_{L-1}(w;g)/L`. -/
def Fsmall (hL : 0 < L) (g : DNARead L) (w : Kmer L) : ℝ :=
  (countSmall hL g w : ℝ) / (L : ℝ)

/-- `B_w = ceil(log2(2/F_w))`, written as `clog 2 (ceil (2 L / c))` for
`c = c_{L-1}(w;g) >= 1`; `2/F_w = 2L/c` and
`ceil(log2 x) = clog 2 (ceil x)` for `x > 0`.  Off the support (`c = 0`) the
value is irrelevant. -/
def Bsmall (hL : 0 < L) (g : DNARead L) (w : Kmer L) : ℕ :=
  Nat.clog 2 ((2 * L + countSmall hL g w - 1) / countSmall hL g w)

/-- The linear-test threshold `tau_w^2 = 10^5 (F_w + 1/L)(u + B_w)/n`. -/
def tauLin (hL : 0 < L) (u n : ℕ) (g : DNARead L) (w : Kmer L) : ℝ :=
  Real.sqrt (10 ^ 5 * (Fsmall hL g w + 1 / (L : ℝ)) *
    ((u : ℝ) + (Bsmall hL g w : ℝ)) / (n : ℝ))

/-- The linear inverse-channel estimate `fhat_w`, the average over reads of
`T_w`. -/
def fhatSmall (hL : 2 ≤ L) {n : ℕ} (w : Kmer L) (r : Fin n → DNARead L) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Tsmall w (r i) hL

/-- The letter-mean test of `Psi_{L-1}` at exponent `u`:
`|xbar_a - (lambda p_a(g) + 1/60)| <= sqrt(256 u/(nL))`. -/
def UMsmall (u n : ℕ) (g : DNARead L) (r : Fin n → DNARead L) : Prop :=
  ∀ a : DNA,
    |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)| ≤
      Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)))

/-- The gate `n >= 10^6 L (u + ceil(log2 L) + 1)` of the small-`L` test. -/
def gateSmall (L u n : ℕ) : Bool :=
  decide (10 ^ 6 * L * (u + ceilLog2 L + 1) ≤ n)

theorem gateSmall_eq_true_iff (L u n : ℕ) :
    gateSmall L u n = true ↔ 10 ^ 6 * L * (u + ceilLog2 L + 1) ≤ n := by
  simp [gateSmall]

/-- The concrete `(S)` conjunct: `Psi_{L-1}` at exponent `u`, tested against
the candidate `g`. -/
def SconjSmall (hL : 0 < L) (hL2 : 2 ≤ L) (u n : ℕ) (g : DNARead L)
    (r : Fin n → DNARead L) : Prop :=
  gateSmall L u n = true ∧ UMsmall u n g r ∧
    ∀ w ∈ suppSmall hL g, |fhatSmall hL2 w r - Fsmall hL g w| ≤ tauLin hL u n g w

instance (hL : 0 < L) (hL2 : 2 ≤ L) (u n : ℕ) (g : DNARead L) :
    DecidablePred (SconjSmall hL hL2 u n g) := fun _ => Classical.propDecidable _

/-! ## 2. Support facts -/

theorem mem_suppSmall {hL : 0 < L} {g : DNARead L} {w : Kmer L} :
    w ∈ suppSmall hL g ↔ ∃ r : Fin L, w = OrientedRigidity.nodeWindow (L := L) hL g r := by
  unfold suppSmall
  simp only [OrientedRigidity.genomeNodes, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.symm⟩

theorem countSmall_pos_of_mem {hL : 0 < L} {g : DNARead L} {w : Kmer L}
    (hw : w ∈ suppSmall hL g) : 1 ≤ countSmall hL g w := by
  obtain ⟨r, rfl⟩ := mem_suppSmall.mp hw
  unfold countSmall
  exact Finset.card_pos.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem Fsmall_pos {hL : 0 < L} {g : DNARead L} {w : Kmer L}
    (hw : w ∈ suppSmall hL g) : 0 < Fsmall hL g w := by
  unfold Fsmall
  have h := countSmall_pos_of_mem hw
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1 : (0 : ℝ) < (countSmall hL g w : ℝ) := by exact_mod_cast h
  positivity

theorem Fsmall_ge_inv {hL : 0 < L} {g : DNARead L} {w : Kmer L}
    (hw : w ∈ suppSmall hL g) : 1 / (L : ℝ) ≤ Fsmall hL g w := by
  unfold Fsmall
  have h := countSmall_pos_of_mem hw
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1 : (1 : ℝ) ≤ (countSmall hL g w : ℝ) := by exact_mod_cast h
  exact div_le_div_of_nonneg_right h1 hL0.le

theorem Fsmall_le_one {hL : 0 < L} (g : DNARead L) (w : Kmer L) :
    Fsmall hL g w ≤ 1 := by
  unfold Fsmall
  have hc : countSmall hL g w ≤ L := by
    unfold countSmall
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hL0 : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [div_le_one hL0]
  exact_mod_cast hc

/-- On the support, `B_w <= 6` for `L <= 17`: `2/F_w <= 2L <= 34 <= 2^6`. -/
theorem Bsmall_le_six {hL : 0 < L} {g : DNARead L} {w : Kmer L}
    (hw : w ∈ suppSmall hL g) (hL17 : L ≤ 17) : Bsmall hL g w ≤ 6 := by
  unfold Bsmall
  rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
  have hc : 1 ≤ countSmall hL g w := countSmall_pos_of_mem hw
  have hcL : countSmall hL g w ≤ L := by
    unfold countSmall
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have h1 : (2 * L + countSmall hL g w - 1) / countSmall hL g w ≤
      2 * L + countSmall hL g w - 1 := Nat.div_le_self _ _
  have h2 : 2 * L + countSmall hL g w - 1 ≤ 3 * L - 1 := by omega
  have h3 : 3 * L - 1 ≤ 50 := by omega
  calc (2 * L + countSmall hL g w - 1) / countSmall hL g w
      ≤ 2 * L + countSmall hL g w - 1 := h1
    _ ≤ 3 * L - 1 := h2
    _ ≤ 50 := h3
    _ ≤ 2 ^ 6 := by norm_num

theorem tauLin_nonneg (hL : 0 < L) (u n : ℕ) (g : DNARead L) (w : Kmer L) :
    0 ≤ tauLin hL u n g w := Real.sqrt_nonneg _

theorem tauLin_sq (hL : 0 < L) (u n : ℕ) (g : DNARead L) (w : Kmer L) :
    tauLin hL u n g w ^ 2 =
      10 ^ 5 * (Fsmall hL g w + 1 / (L : ℝ)) *
        ((u : ℝ) + (Bsmall hL g w : ℝ)) / (n : ℝ) := by
  unfold tauLin
  rw [Real.sq_sqrt]
  have hF : 0 ≤ Fsmall hL g w :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ (Bsmall hL g w : ℝ) := Nat.cast_nonneg _
  positivity

/-! ## 3. Expectation of a product of inverse-channel scores -/

/-- For distinct coordinates `k i`, the noisy-read expectation of
`prod_i M(c_i, Y_{k i})` is the window average of the match indicators. -/
theorem expect_prod_M (S : DNAGenome) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → DNA) (k : ι → Fin L) (hk : Function.Injective k) :
    AssemblyP1.Noisy5BLGuardRandom.expect S
        (fun Y : DNARead L => ∏ i : ι, M5R (c i) (Y (k i))) =
      (1 / (S.len : ℝ)) * ∑ t : Fin S.len,
        ∏ i : ι, (if S.window L t (k i) = c i then (1 : ℝ) else 0) := by
  classical
  rw [AssemblyP1.Noisy5BLGuardRandom.expect_eq_window]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [sum_readChannel_mul_prod (S.window L t) k hk (fun i a => M5R (c i) a)]
  apply Finset.prod_congr rfl
  intro i _
  exact channel_expect_score (S.window L t (k i)) (c i)

/-- A product of `0/1` indicators is the indicator of the conjunction. -/
theorem prod_ite_one {ι : Type*} [Fintype ι] (b : ι → Prop) [DecidablePred b] :
    (∏ i : ι, (if b i then (1 : ℝ) else 0)) = if (∀ i, b i) then 1 else 0 := by
  classical
  by_cases h : ∀ i, b i
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_left (h i)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (if b i then (1 : ℝ) else 0) = 0 := by
      rw [ite_eq_right hi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz

/-- A sum of `0/1` indicators is the cardinality of the filtering set. -/
theorem sum_ite_one {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∑ i : ι, (if P i then (1 : ℝ) else 0)) = ((Finset.univ.filter P).card : ℝ) := by
  classical
  have hcast : (∑ i : ι, (if P i then (1 : ℝ) else 0)) =
      ((∑ i : ι, (if P i then 1 else 0) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> norm_num
  rw [hcast]
  have hcard : (∑ i : ι, (if P i then 1 else 0)) = (Finset.univ.filter P).card := by
    rw [Finset.card_filter]
  rw [hcard]

/-- Summing an indicator over a cyclic shift of `Fin h` does not change it. -/
theorem sum_ite_one_shift {h : ℕ} (hh : 0 < h) (P : Fin h → Prop) [DecidablePred P]
    (d : ℕ) :
    (∑ t : Fin h,
        (if P ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩ then (1 : ℝ) else 0)) =
      ((Finset.univ.filter P).card : ℝ) := by
  classical
  have hcast : (∑ t : Fin h,
        (if P ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩ then (1 : ℝ) else 0)) =
      ((∑ t : Fin h,
        (if P ⟨(t.val + d) % h, Nat.mod_lt _ hh⟩ then 1 else 0) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> norm_num
  rw [hcast, AssemblyP1.Noisy5BLGuardRandomRepair.sum_fin_shift hh
    (fun i : Fin h => if P i then 1 else 0) d]
  have hcard : (∑ i : Fin h, (if P i then 1 else 0)) = (Finset.univ.filter P).card := by
    rw [Finset.card_filter]
  rw [hcard]

/-- `S.cycl` only sees the residue: shifting the start by a multiple of the
genome length does not change the cyclic letter. -/
theorem cycl_mod_add (S : DNAGenome) (a b : ℕ) :
    S.cycl ((a % S.len) + b) = S.cycl (a + b) := by
  unfold SourceFaithfulIs.Genome.cycl
  congr 1
  apply Fin.ext
  show (a % S.len + b) % S.len = (a + b) % S.len
  exact Nat.mod_add_mod a S.len b

/-- `S.window` at a linear position is `S.cycl` at the corresponding cyclic
position. -/
theorem window_linPos_eq_cycl (S : DNAGenome) (hL : 2 ≤ L) (t : Fin S.len)
    (x : Fin 2) (j : Fin (L - 1)) :
    S.window L t (linPos hL x j) = S.cycl (t.val + x.val + j.val) := by
  unfold SourceFaithfulIs.Genome.window
  have hv : (linPos hL x j).val = x.val + j.val := rfl
  rw [hv]
  congr 1
  omega

/-- The truth-side cyclic `(L-1)`-window predicate. -/
def Pnode (S : DNAGenome) (w : Kmer L) (r : Fin S.len) : Prop :=
  ∀ j : Fin (L - 1), S.cycl (r.val + j.val) = w j

instance (S : DNAGenome) (w : Kmer L) : DecidablePred (Pnode (L := L) S w) :=
  fun _ => Classical.propDecidable _

/-- The expectation of `Z_x` is the truth-side cyclic `(L-1)`-window
frequency. -/
theorem expect_Zsmall_eq_card (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (w : Kmer L) (x : Fin 2) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (fun Y => Zsmall w Y hL x) =
      ((Finset.univ.filter (Pnode S w)).card : ℝ) / (S.len : ℝ) := by
  subst hSL
  classical
  unfold Zsmall
  rw [expect_prod_M S w (linPos hL x) (linPos_injective hL x)]
  have hprod : ∀ t : Fin S.len,
      (∏ j : Fin (S.len - 1),
          (if S.window S.len t (linPos hL x j) = w j then (1 : ℝ) else 0)) =
        if Pnode S w ⟨(t.val + x.val) % S.len, Nat.mod_lt _ S.len_pos⟩ then 1 else 0 := by
    intro t
    rw [prod_ite_one]
    congr 1
    apply propext
    constructor
    · intro h j
      have h1 := h j
      rw [window_linPos_eq_cycl S hL t x j] at h1
      rw [cycl_mod_add S (t.val + x.val) j.val]
      exact h1
    · intro h j
      have h1 := h j
      rw [window_linPos_eq_cycl S hL t x j]
      rw [← cycl_mod_add S (t.val + x.val) j.val]
      exact h1
  simp_rw [hprod]
  rw [sum_ite_one_shift S.len_pos (Pnode S w) x.val]
  ring

/-! ## 4. The mean identity at `h = L` -/

/-- The `j`-th coordinate of the cyclic `(L-1)`-window of `g` at start `r`,
written through a rotation of the truth `S`. -/
theorem nodeWindow_rotate_apply (S : DNAGenome) (hSL : S.len = L) (g : DNARead L)
    (d : ℕ) (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (hL : 0 < L) (r : Fin L) (j : Fin (L - 1)) :
    OrientedRigidity.nodeWindow (L := L) hL g r j = S.cycl (r.val + j.val + d) := by
  subst hSL
  unfold OrientedRigidity.nodeWindow OrientedRigidity.cyc
  rw [hg]
  unfold cycIdx SourceFaithfulIs.Genome.cycl
  congr 1
  apply Fin.ext
  show ((r.val + j.val) % S.len + d) % S.len = (r.val + j.val + d) % S.len
  rw [Nat.mod_add_mod]

/-- At `h = L`, the candidate `(L-1)`-mer multiplicity equals the truth-side
cyclic window count. -/
theorem countSmall_eq_card_Pnode (S : DNAGenome) (hSL : S.len = L)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (hL : 0 < L) (w : Kmer L) :
    countSmall hL g w = (Finset.univ.filter (Pnode S w)).card := by
  subst hSL
  classical
  unfold countSmall OrientedRigidity.nodeCount
  have hfilter : (Finset.univ.filter (fun r : Fin S.len =>
      OrientedRigidity.nodeWindow (L := S.len) S.len_pos g r = w)) =
      Finset.univ.filter (fun r : Fin S.len =>
        Pnode S w (cycIdx S.len S.len_pos (r.val + d))) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · intro h j
      have hj := congrFun h j
      rw [nodeWindow_rotate_apply S rfl g d hg S.len_pos r j] at hj
      have h2 : S.cycl ((cycIdx S.len S.len_pos (r.val + d)).val + j.val) =
          S.cycl (r.val + j.val + d) := by
        have hv : (cycIdx S.len S.len_pos (r.val + d)).val = (r.val + d) % S.len := rfl
        rw [hv, cycl_mod_add]
        congr 1
        omega
      rw [h2]
      exact hj
    · intro h
      funext j
      have hj := h j
      rw [nodeWindow_rotate_apply S rfl g d hg S.len_pos r j]
      have h2 : S.cycl ((cycIdx S.len S.len_pos (r.val + d)).val + j.val) =
          S.cycl (r.val + j.val + d) := by
        have hv : (cycIdx S.len S.len_pos (r.val + d)).val = (r.val + d) % S.len := rfl
        rw [hv, cycl_mod_add]
        congr 1
        omega
      rw [h2] at hj
      exact hj
  rw [hfilter]
  exact AssemblyP1.Noisy5BLGuardLag.card_filter_shift S.len_pos d (Pnode S w)

/-- **The linear statistic is exactly centred at `h = L`:**
`E[T_w] = F_w(g)` for `g` a rotation of `S`. -/
theorem expect_Tsmall (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (w : Kmer L) :
    AssemblyP1.Noisy5BLGuardRandom.expect S (fun Y => Tsmall w Y hL) =
      Fsmall (by omega : 0 < L) g w := by
  have h0 := expect_Zsmall_eq_card S hSL hL w 0
  have h1 := expect_Zsmall_eq_card S hSL hL w 1
  have hsum : AssemblyP1.Noisy5BLGuardRandom.expect S (fun Y => Tsmall w Y hL) =
      (AssemblyP1.Noisy5BLGuardRandom.expect S (fun Y => Zsmall w Y hL 0) +
        AssemblyP1.Noisy5BLGuardRandom.expect S (fun Y => Zsmall w Y hL 1)) / 2 := by
    have hhalf : (fun Y => Tsmall w Y hL) =
        fun Y => (1 / 2 : ℝ) * (Zsmall w Y hL 0 + Zsmall w Y hL 1) := by
      funext Y
      unfold Tsmall
      ring
    rw [hhalf, expect_mul_const, expect_add]
    ring
  rw [hsum, h0, h1]
  have hc := countSmall_eq_card_Pnode S hSL g d hg (by omega : 0 < L) w
  unfold Fsmall
  rw [hc]
  have hlen : (S.len : ℝ) = (L : ℝ) := by rw [hSL]
  rw [hlen]
  ring

/-! ## 5. Bernstein tails at the note's thresholds -/

/-- `alpha^{L-1} <= 3` for `L <= 17`. -/
theorem alpha5_pow_le_three {L : ℕ} (hL17 : L ≤ 17) : alpha5 ^ (L - 1) ≤ 3 := by
  have h1 : alpha5 ^ (L - 1) ≤ alpha5 ^ 16 :=
    pow_le_pow_right₀ alpha5_ge_one (by omega)
  have h2 : alpha5 ^ 16 < 3 := by unfold alpha5; norm_num
  linarith

/-- The centred linear statistic is bounded by `4`. -/
theorem abs_Tsmall_sub_Fsmall_le {L : ℕ} (hL : 2 ≤ L) (hL17 : L ≤ 17)
    (g : DNARead L) (w : Kmer L) (Y : DNARead L) :
    |Tsmall w Y hL - Fsmall (by omega : 0 < L) g w| ≤ 4 := by
  have h1 : |Tsmall w Y hL| ≤ 3 :=
    (abs_Tsmall_le w Y hL).trans (alpha5_pow_le_three hL17)
  have h2 : |Fsmall (by omega : 0 < L) g w| ≤ 1 := by
    rw [abs_of_nonneg]
    · exact Fsmall_le_one g w
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc |Tsmall w Y hL - Fsmall (by omega : 0 < L) g w|
      ≤ |Tsmall w Y hL| + |Fsmall (by omega : 0 < L) g w| := by
        simpa using abs_sub_le (Tsmall w Y hL) 0 (Fsmall (by omega : 0 < L) g w)
    _ ≤ 3 + 1 := add_le_add h1 h2
    _ = 4 := by norm_num

/-- `(1/2)^k = exp(-k log 2)`. -/
theorem half_pow_eq_exp (k : ℕ) :
    (1 / 2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2)) := by
  have h : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h, ← Real.exp_nat_mul]
  congr 1
  ring

/-- `n tau^2 >= 10^5 (2/L) u` at the note's threshold. -/
theorem lin_tau_mul_sq {L n u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (w : Kmer L) (hw : w ∈ suppSmall (by omega : 0 < L) g) :
    (2 : ℝ) * 10 ^ 5 * (u : ℝ) / (L : ℝ) ≤
      (n : ℝ) * tauLin (by omega : 0 < L) u n g w ^ 2 := by
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℝ) < (10 : ℝ) ^ 6 * (L : ℝ) := by positivity
    have h2 : (0 : ℝ) < (u : ℝ) + Real.log (L : ℝ) := by
      have hlog := Real.log_nonneg (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
      have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      linarith
    nlinarith [mul_pos h1 h2, hnth6]
  have hFinv : 1 / (L : ℝ) ≤ Fsmall hL0 g w := Fsmall_ge_inv hw
  have hF0 : 0 ≤ Fsmall hL0 g w :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [tauLin_sq]
  have hrw : (n : ℝ) * (10 ^ 5 * (Fsmall hL0 g w + 1 / (L : ℝ)) *
        ((u : ℝ) + (Bsmall hL0 g w : ℝ)) / (n : ℝ)) =
      10 ^ 5 * (Fsmall hL0 g w + 1 / (L : ℝ)) * ((u : ℝ) + (Bsmall hL0 g w : ℝ)) := by
    field_simp
  rw [hrw]
  have hFL : 2 * (1 / (L : ℝ)) ≤ Fsmall hL0 g w + 1 / (L : ℝ) := by linarith
  have huB : (u : ℝ) ≤ (u : ℝ) + (Bsmall hL0 g w : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (Bsmall hL0 g w)]
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
  have hFL0 : 0 ≤ Fsmall hL0 g w + 1 / (L : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
    linarith
  have hmul := mul_le_mul hFL huB hu0 hFL0
  have hmul' : 10 ^ 5 * (2 * (1 / (L : ℝ)) * (u : ℝ)) ≤
      10 ^ 5 * ((Fsmall hL0 g w + 1 / (L : ℝ)) * ((u : ℝ) + (Bsmall hL0 g w : ℝ))) :=
    mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 10 ^ 5)
  have hgoal : (2 : ℝ) * 10 ^ 5 * (u : ℝ) / (L : ℝ) =
      10 ^ 5 * (2 * (1 / (L : ℝ)) * (u : ℝ)) := by ring
  rw [hgoal]
  calc 10 ^ 5 * (2 * (1 / (L : ℝ)) * (u : ℝ))
      ≤ 10 ^ 5 * ((Fsmall hL0 g w + 1 / (L : ℝ)) * ((u : ℝ) + (Bsmall hL0 g w : ℝ))) := hmul'
    _ = 10 ^ 5 * (Fsmall hL0 g w + 1 / (L : ℝ)) * ((u : ℝ) + (Bsmall hL0 g w : ℝ)) := by
        ring

/-- `tau <= 1/2` at the note's threshold. -/
theorem lin_tau_le_half {L n u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hL17 : L ≤ 17)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (w : Kmer L) (hw : w ∈ suppSmall (by omega : 0 < L) g) :
    tauLin (by omega : 0 < L) u n g w ≤ 1 / 2 := by
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℝ) < (10 : ℝ) ^ 6 * (L : ℝ) := by positivity
    have h2 : (0 : ℝ) < (u : ℝ) + Real.log (L : ℝ) := by
      have hlog := Real.log_nonneg (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
      have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      linarith
    nlinarith [mul_pos h1 h2, hnth6]
  have hsq : tauLin hL0 u n g w ^ 2 ≤ 1 / 4 := by
    rw [tauLin_sq]
    have hF1 : Fsmall hL0 g w ≤ 1 := Fsmall_le_one g w
    have hB : (Bsmall hL0 g w : ℝ) ≤ 6 := by
      have := Bsmall_le_six hw hL17
      exact_mod_cast this
    have huR : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hlogL : 0 ≤ Real.log (L : ℝ) :=
      Real.log_nonneg (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
    have h1 : Fsmall hL0 g w + 1 / (L : ℝ) ≤ 3 / 2 := by
      have hinv : 1 / (L : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hLpos]
        have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      linarith
    have h2 : (u : ℝ) + (Bsmall hL0 g w : ℝ) ≤ 3 * (u : ℝ) := by linarith
    have hnum : 10 ^ 5 * (Fsmall hL0 g w + 1 / (L : ℝ)) *
        ((u : ℝ) + (Bsmall hL0 g w : ℝ)) ≤
        10 ^ 5 * (3 / 2) * (3 * ((u : ℝ) + Real.log (L : ℝ))) := by
      have hA : 10 ^ 5 * (Fsmall hL0 g w + 1 / (L : ℝ)) ≤ 10 ^ 5 * (3 / 2) := by
        apply mul_le_mul_of_nonneg_left h1 (by norm_num)
      have hB' : (u : ℝ) + (Bsmall hL0 g w : ℝ) ≤ 3 * ((u : ℝ) + Real.log (L : ℝ)) := by
        calc (u : ℝ) + (Bsmall hL0 g w : ℝ) ≤ 3 * (u : ℝ) := h2
          _ ≤ 3 * ((u : ℝ) + Real.log (L : ℝ)) := by linarith
      exact mul_le_mul hA hB' (by positivity) (by positivity)
    have hratio : ((u : ℝ) + Real.log (L : ℝ)) / (n : ℝ) ≤ 1 / (10 ^ 6 * (L : ℝ)) := by
      rw [div_le_div_iff₀ hnpos (by positivity)]
      nlinarith [hnth6]
    calc 10 ^ 5 * (Fsmall hL0 g w + 1 / (L : ℝ)) *
          ((u : ℝ) + (Bsmall hL0 g w : ℝ)) / (n : ℝ)
        ≤ 10 ^ 5 * (3 / 2) * (3 * ((u : ℝ) + Real.log (L : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hnpos)
      _ = (10 ^ 5 * (3 / 2) * 3) * (((u : ℝ) + Real.log (L : ℝ)) / (n : ℝ)) := by ring
      _ ≤ (10 ^ 5 * (3 / 2) * 3) * (1 / (10 ^ 6 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = 9 / (20 * (L : ℝ)) := by
          field_simp
          ring
      _ ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 20 * (L : ℝ))]
          have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
          nlinarith
  have ht0 : 0 ≤ tauLin hL0 u n g w := tauLin_nonneg _ _ _ _ _
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsq' : tauLin hL0 u n g w ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    exact hsq
  have := (sq_le_sq.mp hsq')
  rwa [abs_of_nonneg ht0, abs_of_nonneg hhalf] at this

/-- The linear-coordinate Bernstein exponent is at least `(u+6) log 2` at
the note's threshold. -/
theorem lin_exponent {L n u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hL17 : L ≤ 17)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (w : Kmer L) (hw : w ∈ suppSmall (by omega : 0 < L) g) :
    ((u : ℝ) + 6) * Real.log 2 ≤
      (n : ℝ) * tauLin (by omega : 0 < L) u n g w ^ 2 /
        (32 + (8 / 3) * tauLin (by omega : 0 < L) u n g w) := by
  have hL0 : 0 < L := by omega
  have hnt : (2 : ℝ) * 10 ^ 5 * (u : ℝ) / (L : ℝ) ≤
      (n : ℝ) * tauLin hL0 u n g w ^ 2 := lin_tau_mul_sq hL hu hnth6 g w hw
  have htt : tauLin hL0 u n g w ≤ 1 / 2 := lin_tau_le_half hL hu hL17 hnth6 g w hw
  have ht0 : 0 ≤ tauLin hL0 u n g w := tauLin_nonneg _ _ _ _ _
  have huR : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
  have hden : 32 + (8 / 3) * tauLin hL0 u n g w ≤ 100 / 3 := by linarith
  have hdenpos : 0 < 32 + (8 / 3) * tauLin hL0 u n g w := by linarith
  have hnt0 : 0 ≤ (n : ℝ) * tauLin hL0 u n g w ^ 2 := by
    have : (0 : ℝ) ≤ tauLin hL0 u n g w ^ 2 := sq_nonneg _
    positivity
  have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hstep1 : ((u : ℝ) + 6) * Real.log 2 ≤ ((u : ℝ) + 6) * (7 / 10) :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have hstep2 : ((u : ℝ) + 6) * (7 / 10) ≤ (21 / 10 : ℝ) * (u : ℝ) := by
    nlinarith [huR]
  have hstep3 : (21 / 10 : ℝ) * (u : ℝ) ≤
      (2 * 10 ^ 5 * (u : ℝ) / (L : ℝ)) / (100 / 3) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
    have hLle : (L : ℝ) ≤ 17 := by exact_mod_cast hL17
    have heq : (2 * 10 ^ 5 * (u : ℝ) / (L : ℝ)) / (100 / 3) =
        6000 * (u : ℝ) / (L : ℝ) := by
      field_simp
      ring
    rw [heq]
    rw [le_div_iff₀ hLpos]
    nlinarith
  have hstep4 : (2 * 10 ^ 5 * (u : ℝ) / (L : ℝ)) / (100 / 3) ≤
      (n : ℝ) * tauLin hL0 u n g w ^ 2 / (32 + (8 / 3) * tauLin hL0 u n g w) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100 / 3) hdenpos]
    calc (2 * 10 ^ 5 * (u : ℝ) / (L : ℝ)) * (32 + (8 / 3) * tauLin hL0 u n g w)
        ≤ ((n : ℝ) * tauLin hL0 u n g w ^ 2) * (32 + (8 / 3) * tauLin hL0 u n g w) := by
          apply mul_le_mul_of_nonneg_right hnt hdenpos.le
      _ ≤ ((n : ℝ) * tauLin hL0 u n g w ^ 2) * (100 / 3) := by
          apply mul_le_mul_of_nonneg_left hden hnt0
  linarith

/-- The linear-coordinate failure probability at the note's threshold. -/
theorem lin_tail {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 1 ≤ n) (hu : 3 ≤ u) (hL17 : L ≤ 17)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (w : Kmer L) (hw : w ∈ suppSmall (by omega : 0 < L) g) :
    eventProb (noisy5Law S L) n
      (fun r => tauLin (by omega : 0 < L) u n g w <
        |fhatSmall hL w r - Fsmall (by omega : 0 < L) g w|) ≤
      (1 / 2 : ℝ) ^ (u + 5) := by
  classical
  have hL0 : 0 < L := by omega
  have hn0 : 0 < n := by omega
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  set t := tauLin hL0 u n g w with ht
  have ht0 : 0 < t := by
    rw [ht]
    unfold tauLin
    apply Real.sqrt_pos.mpr
    have hF0 : 0 ≤ Fsmall hL0 g w :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpos1 : (0 : ℝ) < Fsmall hL0 g w + 1 / (L : ℝ) := by
      have : (0 : ℝ) < 1 / (L : ℝ) := by positivity
      linarith
    have hpos2 : (0 : ℝ) < (u : ℝ) + (Bsmall hL0 g w : ℝ) := by
      have : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (Bsmall hL0 g w)]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    exact div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 10 ^ 5) hpos1) hpos2) hnpos
  have hmean : ∑ Y : DNARead L,
      noisy5Law S L Y * (Tsmall w Y hL - Fsmall hL0 g w) = 0 := by
    have hsplit : ∑ Y : DNARead L,
        noisy5Law S L Y * (Tsmall w Y hL - Fsmall hL0 g w) =
        (∑ Y : DNARead L, noisy5Law S L Y * Tsmall w Y hL) -
          Fsmall hL0 g w * ∑ Y : DNARead L, noisy5Law S L Y := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro Y _
      ring
    rw [hsplit]
    have hE : (∑ Y : DNARead L, noisy5Law S L Y * Tsmall w Y hL) = Fsmall hL0 g w :=
      expect_Tsmall S hSL hL g d hg w
    rw [hE, hp.2]
    ring
  have hbound : ∀ Y : DNARead L, |Tsmall w Y hL - Fsmall hL0 g w| ≤ 4 :=
    fun Y => abs_Tsmall_sub_Fsmall_le hL hL17 g w Y
  have hvar : ∑ Y : DNARead L,
      noisy5Law S L Y * (Tsmall w Y hL - Fsmall hL0 g w) ^ 2 ≤ 16 := by
    have h2 : ∀ Y : DNARead L, (Tsmall w Y hL - Fsmall hL0 g w) ^ 2 ≤ 16 := by
      intro Y
      have h := hbound Y
      nlinarith [abs_nonneg (Tsmall w Y hL - Fsmall hL0 g w), sq_abs (Tsmall w Y hL - Fsmall hL0 g w)]
    calc ∑ Y : DNARead L, noisy5Law S L Y * (Tsmall w Y hL - Fsmall hL0 g w) ^ 2
        ≤ ∑ Y : DNARead L, noisy5Law S L Y * 16 := by
          apply Finset.sum_le_sum
          intro Y _
          exact mul_le_mul_of_nonneg_left (h2 Y) (hp.1 Y)
      _ = 16 := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hbern := bernstein_two_sided (noisy5Law S L)
    (fun Y : DNARead L => Tsmall w Y hL - Fsmall hL0 g w) hp hmean 4 16
    (by norm_num) hbound hvar n t ht0
  have hmono : eventProb (noisy5Law S L) n
      (fun r => t < |fhatSmall hL w r - Fsmall hL0 g w|) ≤
      eventProb (noisy5Law S L) n
        (fun r => (n : ℝ) * t ≤
          |∑ i : Fin n, (Tsmall w (r i) hL - Fsmall hL0 g w)|) := by
    apply eventProb_mono (noisy5Law S L) hp.1 n
    intro r hr
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
    have hsum : ∑ i : Fin n, Fsmall hL0 g w = (n : ℝ) * Fsmall hL0 g w := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : fhatSmall hL w r - Fsmall hL0 g w =
        (1 / (n : ℝ)) * ∑ i : Fin n, (Tsmall w (r i) hL - Fsmall hL0 g w) := by
      unfold fhatSmall
      rw [Finset.sum_sub_distrib, hsum]
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))] at hr
    have h2 : (1 / (n : ℝ)) *
        |∑ i : Fin n, (Tsmall w (r i) hL - Fsmall hL0 g w)| =
        |∑ i : Fin n, (Tsmall w (r i) hL - Fsmall hL0 g w)| / (n : ℝ) := by ring
    rw [h2, lt_div_iff₀ hnpos] at hr
    nlinarith [hr]
  calc eventProb (noisy5Law S L) n
        (fun r => t < |fhatSmall hL w r - Fsmall hL0 g w|)
      ≤ eventProb (noisy5Law S L) n
          (fun r => (n : ℝ) * t ≤
            |∑ i : Fin n, (Tsmall w (r i) hL - Fsmall hL0 g w)|) := hmono
    _ ≤ 2 * Real.exp (-((n : ℝ) * t ^ 2 / (32 + (8 / 3) * t))) := by
        have h := hbern
        have he : (-(n : ℝ)) * t ^ 2 / (2 * 16 + 2 * 4 * t / 3) =
            -((n : ℝ) * t ^ 2 / (32 + (8 / 3) * t)) := by ring
        rw [he] at h
        exact h
    _ ≤ (1 / 2 : ℝ) ^ (u + 5) := by
        have hexp := lin_exponent hL hu hL17 hnth6 g w hw
        have hexp' : ((u : ℝ) + 6) * Real.log 2 ≤
            (n : ℝ) * t ^ 2 / (32 + (8 / 3) * t) := hexp
        have h1 : Real.exp (-((n : ℝ) * t ^ 2 / (32 + (8 / 3) * t))) ≤
            Real.exp (-(((u : ℝ) + 6) * Real.log 2)) := by
          apply Real.exp_le_exp.mpr
          linarith
        calc 2 * Real.exp (-((n : ℝ) * t ^ 2 / (32 + (8 / 3) * t)))
            ≤ 2 * Real.exp (-(((u : ℝ) + 6) * Real.log 2)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 2 * (1 / 2 : ℝ) ^ (u + 6) := by
              rw [half_pow_eq_exp (u + 6)]
              congr 2
              push_cast
              ring
          _ = (1 / 2 : ℝ) ^ (u + 5) := by
              rw [show u + 6 = (u + 5) + 1 by omega, pow_succ]
              ring

/-! ## 6. The letter-mean part of `Psi_{L-1}` -/

/-- The letter-mean Bernstein exponent is at least `(u+6) log 2`. -/
theorem um_exponent {L n u : ℕ} (hL : 2 ≤ L) (hu : 3 ≤ u) (hL17 : L ≤ 17)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    ((u : ℝ) + 6) * Real.log 2 ≤
      (n : ℝ) * (Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)))) ^ 2 /
        (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3) := by
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (0 : ℝ) < (10 : ℝ) ^ 6 * (L : ℝ) := by positivity
    have h2 : (0 : ℝ) < (u : ℝ) + Real.log (L : ℝ) := by
      have hlog := Real.log_nonneg (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
      have hu0 : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      linarith
    nlinarith [mul_pos h1 h2, hnth6]
  set ε := Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hεsq : ε ^ 2 = 256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)) := by
    rw [hε]
    exact Real.sq_sqrt (by positivity)
  have hε1 : ε ≤ 1 := by
    have h2 : ε ^ 2 ≤ 1 := by
      rw [hεsq]
      rw [div_le_one (by positivity)]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
      have hlog : 0 ≤ Real.log (L : ℝ) :=
        Real.log_nonneg (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
      have hLu : (u : ℝ) ≤ (L : ℝ) * (u : ℝ) := by
        nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ (L : ℝ) - 1)]
      have h1 : (10 : ℝ) ^ 6 * (u : ℝ) ≤
          (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := by
        nlinarith [hLu, hlog, hu0]
      nlinarith [hnth6]
    nlinarith [hε0, h2]
  have hnt : 256 * (u : ℝ) / (L : ℝ) ≤ (n : ℝ) * ε ^ 2 := by
    rw [hεsq]
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    field_simp
    norm_num
  have hden : 2 * 1 + 2 * 1 * ε / 3 ≤ 8 / 3 := by linarith
  have hdenpos : 0 < 2 * 1 + 2 * 1 * ε / 3 := by linarith
  have hnt0 : 0 ≤ (n : ℝ) * ε ^ 2 := by
    have : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg _
    positivity
  have hstep1 : ((u : ℝ) + 6) * Real.log 2 ≤ ((u : ℝ) + 6) * (7 / 10) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  have hstep2 : ((u : ℝ) + 6) * (7 / 10) ≤ (29 / 10 : ℝ) * (u : ℝ) := by
    have huR : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    nlinarith
  have hstep3 : (29 / 10 : ℝ) * (u : ℝ) ≤ (256 * (u : ℝ) / (L : ℝ)) / (8 / 3) := by
    have hLle : (L : ℝ) ≤ 17 := by exact_mod_cast hL17
    rw [show (256 * (u : ℝ) / (L : ℝ)) / (8 / 3) = 96 * (u : ℝ) / (L : ℝ) by
      field_simp; ring]
    rw [le_div_iff₀ hLpos]
    nlinarith
  have hstep4 : (256 * (u : ℝ) / (L : ℝ)) / (8 / 3) ≤
      (n : ℝ) * ε ^ 2 / (2 * 1 + 2 * 1 * ε / 3) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8 / 3) hdenpos]
    calc (256 * (u : ℝ) / (L : ℝ)) * (2 * 1 + 2 * 1 * ε / 3)
        ≤ ((n : ℝ) * ε ^ 2) * (2 * 1 + 2 * 1 * ε / 3) :=
          mul_le_mul_of_nonneg_right hnt hdenpos.le
      _ ≤ ((n : ℝ) * ε ^ 2) * (8 / 3) := mul_le_mul_of_nonneg_left hden hnt0
  linarith

/-- The letter-mean failure probability for one letter. -/
theorem um_letter_tail {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 1 ≤ n) (hu : 3 ≤ u) (hL17 : L ≤ 17)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d))) (a : DNA) :
    eventProb (noisy5Law S L) n
      (fun r => Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
        |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) ≤
      (1 / 2 : ℝ) ^ (u + 5) := by
  classical
  have hL0 : 0 < L := by omega
  have hn0 : 0 < n := by omega
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL0
  have hcf : lam5 * readFreq g a + 1 / 60 = lam5 * genomeFreq S a + 1 / 60 := by
    have hrot : readCount g a = genomeCount S a := readCount_rotate S hSL g d hg a
    have hrf : readFreq g a = genomeFreq S a := by
      unfold readFreq genomeFreq
      rw [hrot, hSL]
    rw [hrf]
  set c := lam5 * readFreq g a + 1 / 60 with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    have h1 : 0 ≤ readFreq g a := by
      unfold readFreq
      positivity
    have h2 : 0 ≤ lam5 := le_of_lt lam5_pos
    nlinarith
  have hc1 : c ≤ 1 := by
    rw [hc]
    have hrf1 : readFreq g a ≤ 1 := by
      unfold readFreq
      rw [div_le_one hLpos]
      exact_mod_cast readCount_le g a
    have hlam : lam5 ≤ 14 / 15 := by unfold lam5; norm_num
    have h1 : 0 ≤ readFreq g a := by
      unfold readFreq
      positivity
    have hmul : lam5 * readFreq g a ≤ 14 / 15 := by
      calc lam5 * readFreq g a ≤ (14 / 15) * 1 :=
            mul_le_mul hlam hrf1 h1 (by norm_num)
        _ = 14 / 15 := by norm_num
    linarith
  have hmean : ∑ Y : DNARead L,
      noisy5Law S L Y * (readCount Y a / (L : ℝ) - c) = 0 := by
    have h1 : ∑ Y : DNARead L, noisy5Law S L Y * (readCount Y a / (L : ℝ) - c) =
        (1 / (L : ℝ)) * (∑ Y : DNARead L, noisy5Law S L Y * (readCount Y a : ℝ)) -
          c * ∑ Y : DNARead L, noisy5Law S L Y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro Y _
      ring
    rw [h1]
    have h2 : (∑ Y : DNARead L, noisy5Law S L Y * (readCount Y a : ℝ)) =
        mLetter S L a := expect_readCount_eq_mLetter S L a
    rw [h2, hcf, hp.2, mul_one]
    have hm : mLetter S L a = (L : ℝ) * (lam5 * genomeFreq S a + 1 / 60) := by
      unfold mLetter
      ring
    rw [hm]
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
    field_simp
    ring
  have hbound : ∀ Y : DNARead L, |readCount Y a / (L : ℝ) - c| ≤ 1 := by
    intro Y
    have h1 : (0 : ℝ) ≤ (readCount Y a : ℝ) / (L : ℝ) := by positivity
    have h2 : (readCount Y a : ℝ) / (L : ℝ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact_mod_cast readCount_le Y a
    rw [abs_le]
    constructor <;> linarith
  have hvar : ∑ Y : DNARead L,
      noisy5Law S L Y * (readCount Y a / (L : ℝ) - c) ^ 2 ≤ 1 := by
    have h2 : ∀ Y : DNARead L, (readCount Y a / (L : ℝ) - c) ^ 2 ≤ 1 := by
      intro Y
      have h := hbound Y
      nlinarith [abs_nonneg (readCount Y a / (L : ℝ) - c),
        sq_abs (readCount Y a / (L : ℝ) - c)]
    calc ∑ Y : DNARead L, noisy5Law S L Y * (readCount Y a / (L : ℝ) - c) ^ 2
        ≤ ∑ Y : DNARead L, noisy5Law S L Y * 1 := by
          apply Finset.sum_le_sum
          intro Y _
          exact mul_le_mul_of_nonneg_left (h2 Y) (hp.1 Y)
      _ = 1 := by
          simp only [mul_one]
          exact hp.2
  have hbern := bernstein_two_sided (noisy5Law S L)
    (fun Y : DNARead L => readCount Y a / (L : ℝ) - c) hp hmean 1 1
    (by norm_num) hbound hvar n
    (Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)))) (by
      apply Real.sqrt_pos.mpr
      positivity)
  have hmono : eventProb (noisy5Law S L) n
      (fun r => Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
        |Xbar r a / (L : ℝ) - c|) ≤
      eventProb (noisy5Law S L) n
        (fun r => (n : ℝ) * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ≤
          |∑ i : Fin n, (readCount (r i) a / (L : ℝ) - c)|) := by
    apply eventProb_mono (noisy5Law S L) hp.1 n
    intro r hr
    have hsum : ∑ i : Fin n, c = (n : ℝ) * c := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : Xbar r a / (L : ℝ) - c =
        (1 / (n : ℝ)) * ∑ i : Fin n, (readCount (r i) a / (L : ℝ) - c) := by
      unfold Xbar
      have hdiv : (1 / (n : ℝ)) * (∑ i : Fin n, (readCount (r i) a : ℝ)) / (L : ℝ) =
          (1 / (n : ℝ)) * ∑ i : Fin n, ((readCount (r i) a : ℝ) / (L : ℝ)) := by
        rw [mul_div_assoc]
        congr 1
        rw [Finset.sum_div]
      rw [hdiv, Finset.sum_sub_distrib, hsum]
      have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      field_simp
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))] at hr
    have h2 : (1 / (n : ℝ)) *
        |∑ i : Fin n, (readCount (r i) a / (L : ℝ) - c)| =
        |∑ i : Fin n, (readCount (r i) a / (L : ℝ) - c)| / (n : ℝ) := by ring
    rw [h2, lt_div_iff₀ hnpos] at hr
    nlinarith [hr]
  have hexp := um_exponent hL hu hL17 hnth6
  have hexp' : ((u : ℝ) + 6) * Real.log 2 ≤
      (n : ℝ) * (Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ)))) ^ 2 /
        (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3) := hexp
  calc eventProb (noisy5Law S L) n
        (fun r => Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
          |Xbar r a / (L : ℝ) - c|)
      ≤ eventProb (noisy5Law S L) n
          (fun r => (n : ℝ) * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ≤
            |∑ i : Fin n, (readCount (r i) a / (L : ℝ) - c)|) := hmono
    _ ≤ 2 * Real.exp (-((n : ℝ) *
          Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ^ 2 /
        (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3))) := by
        have h := hbern
        have he : (-(n : ℝ)) * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ^ 2 /
            (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3) =
            -((n : ℝ) * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ^ 2 /
              (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3)) := by ring
        rw [he] at h
        exact h
    _ ≤ (1 / 2 : ℝ) ^ (u + 5) := by
        have h1 : Real.exp (-((n : ℝ) *
              Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ^ 2 /
            (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3))) ≤
            Real.exp (-(((u : ℝ) + 6) * Real.log 2)) := by
          apply Real.exp_le_exp.mpr
          linarith [hexp']
        calc 2 * Real.exp (-((n : ℝ) *
              Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) ^ 2 /
            (2 * 1 + 2 * 1 * Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) / 3)))
            ≤ 2 * Real.exp (-(((u : ℝ) + 6) * Real.log 2)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 2 * (1 / 2 : ℝ) ^ (u + 6) := by
              rw [half_pow_eq_exp (u + 6)]
              congr 2
              push_cast
              ring
          _ = (1 / 2 : ℝ) ^ (u + 5) := by
              rw [show u + 6 = (u + 5) + 1 by omega, pow_succ]
              ring

/-! ## 7. Completeness of the concrete test and the `hS`-free corollary -/

/-- `eventProb_exists_le` with the decidability instance implicit. -/
theorem eventProb_exists_le' {W : Type*} [Fintype W] {ι : Type*} (p : W → ℝ)
    (hp : IsPmf p) (n : ℕ) (s : Finset ι) (E : ι → (Fin n → W) → Prop)
    [∀ i, DecidablePred (E i)] [DecidablePred (fun r => ∃ i ∈ s, E i r)] :
    eventProb p n (fun r => ∃ i ∈ s, E i r) ≤ ∑ i ∈ s, eventProb p n (E i) :=
  @AssemblyP1.Noisy5BLGuardConc.eventProb_exists_le W _ ι p hp n s E _ _

/-- The gate at exponent `u+34` is implied at the `2^29` sample scale
(`L <= 17`). -/
theorem gateSmall_of_threshold {L n u : ℕ} (hL : 2 ≤ L) (hL17 : L ≤ 17) (hu : 3 ≤ u)
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ)) :
    gateSmall L (u + 34) n = true := by
  rw [gateSmall_eq_true_iff]
  have hclog : ceilLog2 L ≤ 5 := by
    unfold ceilLog2
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    norm_num
    omega
  have huR : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu40 : (u : ℝ) + 40 ≤ 15 * (u : ℝ) := by linarith
  have hcast : ((u + 34 + ceilLog2 L + 1 : ℕ) : ℝ) ≤ (u : ℝ) + 40 := by
    push_cast
    have : (ceilLog2 L : ℝ) ≤ 5 := by exact_mod_cast hclog
    linarith
  have h1 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u + 34 + ceilLog2 L + 1 : ℕ) : ℝ) ≤
      (10 : ℝ) ^ 6 * (L : ℝ) * (15 * (u : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have h2 : (10 : ℝ) ^ 6 * (L : ℝ) * (15 * (u : ℝ)) ≤
      (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := by
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have hulog : (u : ℝ) ≤ (u : ℝ) + Real.log (L : ℝ) := by
      have hlog : 0 ≤ Real.log (L : ℝ) :=
        Real.log_nonneg (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
      linarith
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
    have hcoef : (10 : ℝ) ^ 6 * 15 ≤ (2 : ℝ) ^ 29 := by norm_num
    calc (10 : ℝ) ^ 6 * (L : ℝ) * (15 * (u : ℝ))
        = ((10 : ℝ) ^ 6 * 15) * ((L : ℝ) * (u : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ 29 * ((L : ℝ) * (u : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hL0 hu0)
      _ ≤ (2 : ℝ) ^ 29 * ((L : ℝ) * ((u : ℝ) + Real.log (L : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hulog hL0
      _ = (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) := by ring
  have hnat : 10 ^ 6 * L * (u + 34 + ceilLog2 L + 1) ≤ n := by
    have hreal : ((10 ^ 6 * L * (u + 34 + ceilLog2 L + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hcast' : ((10 ^ 6 * L * (u + 34 + ceilLog2 L + 1) : ℕ) : ℝ) =
          (10 : ℝ) ^ 6 * (L : ℝ) *
            ((u : ℝ) + 34 + (ceilLog2 L : ℝ) + 1) := by
        push_cast
        ring
      rw [hcast']
      calc (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + 34 + (ceilLog2 L : ℝ) + 1)
          = (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + (ceilLog2 L : ℝ) + 1 + 34) := by ring
        _ = (10 : ℝ) ^ 6 * (L : ℝ) * ((u + 34 + ceilLog2 L + 1 : ℕ) : ℝ) := by
            push_cast
            ring
        _ ≤ (10 : ℝ) ^ 6 * (L : ℝ) * (15 * (u : ℝ)) := h1
        _ ≤ _ := h2.trans hnth29
    exact_mod_cast hreal
  exact hnat

/-- Completeness of the concrete small-`L` test `Psi_{L-1}` at `h = L`. -/
theorem SconjSmall_accept {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hL17 : L ≤ 17) (hn : 1 ≤ n) (hu : 3 ≤ u)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hgate : gateSmall L u n = true)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d))) :
    1 - (1 / 2 : ℝ) ^ u ≤
      eventProb (noisy5Law S L) n (SconjSmall (by omega : 0 < L) hL u n g) := by
  classical
  have hL0 : 0 < L := by omega
  have hp : IsPmf (noisy5Law S L) := noisy5Law_isPmf S L
  have hn0 : 0 < n := by omega
  let UMfail : (Fin n → DNARead L) → Prop := fun r =>
    ∃ a : DNA,
      Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
        |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|
  let LINfail : (Fin n → DNARead L) → Prop := fun r =>
    ∃ w ∈ suppSmall hL0 g,
      tauLin hL0 u n g w < |fhatSmall hL w r - Fsmall hL0 g w|
  have hsub : ∀ r, ¬ SconjSmall hL0 hL u n g r → UMfail r ∨ LINfail r := by
    intro r hr
    unfold SconjSmall at hr
    rcases (not_and_or.mp hr) with h | h
    · rw [hgate] at h
      exact absurd rfl h
    · rcases (not_and_or.mp h) with h | h
      · left
        unfold UMsmall at h
        push Not at h
        exact h
      · right
        push Not at h
        exact h
  have h1 : eventProb (noisy5Law S L) n
      (fun r => ¬ SconjSmall hL0 hL u n g r) ≤
      eventProb (noisy5Law S L) n (fun r => UMfail r ∨ LINfail r) := by
    apply eventProb_mono (noisy5Law S L) hp.1 n
    intro r hr
    exact hsub r hr
  have h2 : eventProb (noisy5Law S L) n (fun r => UMfail r ∨ LINfail r) ≤
      eventProb (noisy5Law S L) n UMfail + eventProb (noisy5Law S L) n LINfail :=
    eventProb_union_le (noisy5Law S L) hp.1 n UMfail LINfail
  have hcongr_um : eventProb (noisy5Law S L) n UMfail =
      eventProb (noisy5Law S L) n
        (fun r => ∃ a ∈ (Finset.univ : Finset DNA),
          Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
            |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) := by
    apply eventProb_congr
    intro r
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Finset.mem_univ _, ha⟩
    · rintro ⟨a, _, ha⟩
      exact ⟨a, ha⟩
  have h3 : eventProb (noisy5Law S L) n UMfail ≤ (1 / 2 : ℝ) ^ (u + 3) := by
    rw [hcongr_um]
    have hle := eventProb_exists_le' (noisy5Law S L) hp n (Finset.univ : Finset DNA)
      (fun a r => Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
        |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|)
    have hper : ∀ a : DNA, eventProb (noisy5Law S L) n
        (fun r => Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
          |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) ≤
        (1 / 2 : ℝ) ^ (u + 5) :=
      fun a => um_letter_tail S hSL hL hn hu hL17 hnth6 g d hg a
    calc eventProb (noisy5Law S L) n
          (fun r => ∃ a ∈ (Finset.univ : Finset DNA),
            Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
              |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|)
        ≤ ∑ a ∈ (Finset.univ : Finset DNA), eventProb (noisy5Law S L) n
            (fun r => Real.sqrt (256 * (u : ℝ) / ((n : ℝ) * (L : ℝ))) <
              |Xbar r a / (L : ℝ) - (lam5 * readFreq g a + 1 / 60)|) := hle
      _ ≤ ∑ _a ∈ (Finset.univ : Finset DNA), (1 / 2 : ℝ) ^ (u + 5) :=
          Finset.sum_le_sum (fun a _ => hper a)
      _ = 4 * (1 / 2 : ℝ) ^ (u + 5) := by
          rw [Finset.sum_const, Finset.card_univ]
          have : Fintype.card DNA = 4 := by decide
          rw [this, nsmul_eq_mul]
          norm_num
      _ = (1 / 2 : ℝ) ^ (u + 3) := by
          have h1 : (1 / 2 : ℝ) ^ (u + 5) = (1 / 2) ^ (u + 3) * (1 / 4) := by
            rw [show u + 5 = (u + 3) + 2 by omega, pow_add]
            norm_num
          rw [h1]
          ring
  have hcongr_lin : eventProb (noisy5Law S L) n LINfail =
      eventProb (noisy5Law S L) n
        (fun r => ∃ w ∈ suppSmall hL0 g,
          tauLin hL0 u n g w < |fhatSmall hL w r - Fsmall hL0 g w|) := by
    rfl
  have h4 : eventProb (noisy5Law S L) n LINfail ≤
      17 * (1 / 2 : ℝ) ^ (u + 5) := by
    rw [hcongr_lin]
    have hle := eventProb_exists_le' (noisy5Law S L) hp n (suppSmall hL0 g)
      (fun w r => tauLin hL0 u n g w < |fhatSmall hL w r - Fsmall hL0 g w|)
    have hcard : (suppSmall hL0 g).card ≤ 17 := by
      unfold suppSmall OrientedRigidity.genomeNodes
      calc (Finset.univ.image (OrientedRigidity.nodeWindow (L := L) hL0 g)).card
          ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
        _ = L := by simp
        _ ≤ 17 := hL17
    calc eventProb (noisy5Law S L) n
          (fun r => ∃ w ∈ suppSmall hL0 g,
            tauLin hL0 u n g w < |fhatSmall hL w r - Fsmall hL0 g w|)
        ≤ ∑ w ∈ suppSmall hL0 g, eventProb (noisy5Law S L) n
            (fun r => tauLin hL0 u n g w < |fhatSmall hL w r - Fsmall hL0 g w|) := hle
      _ ≤ ∑ _w ∈ suppSmall hL0 g, (1 / 2 : ℝ) ^ (u + 5) := by
          apply Finset.sum_le_sum
          intro w hw
          exact lin_tail S hSL hL hn hu hL17 hnth6 g d hg w hw
      _ = (suppSmall hL0 g).card * (1 / 2 : ℝ) ^ (u + 5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 17 * (1 / 2 : ℝ) ^ (u + 5) := by
          have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (u + 5) := by positivity
          have hcardR : ((suppSmall hL0 g).card : ℝ) ≤ 17 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcardR h0
  have h5 : (1 / 2 : ℝ) ^ (u + 3) + 17 * (1 / 2 : ℝ) ^ (u + 5) ≤
      (1 / 2 : ℝ) ^ u := by
    have h1 : (1 / 2 : ℝ) ^ (u + 3) = (1 / 2) ^ u * (1 / 8) := by
      rw [show u + 3 = u + 3 by rfl, pow_add]
      norm_num
    have h2 : (1 / 2 : ℝ) ^ (u + 5) = (1 / 2) ^ u * (1 / 32) := by
      rw [show u + 5 = u + 5 by rfl, pow_add]
      norm_num
    rw [h1, h2]
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ u := pow_pos (by norm_num) u
    nlinarith
  have hfail : eventProb (noisy5Law S L) n
      (fun r => ¬ SconjSmall hL0 hL u n g r) ≤ (1 / 2 : ℝ) ^ u := by
    calc eventProb (noisy5Law S L) n (fun r => ¬ SconjSmall hL0 hL u n g r)
        ≤ eventProb (noisy5Law S L) n (fun r => UMfail r ∨ LINfail r) := h1
      _ ≤ eventProb (noisy5Law S L) n UMfail +
            eventProb (noisy5Law S L) n LINfail := h2
      _ ≤ (1 / 2 : ℝ) ^ (u + 3) + 17 * (1 / 2 : ℝ) ^ (u + 5) := add_le_add h3 h4
      _ ≤ (1 / 2 : ℝ) ^ u := h5
  have hcompl := AssemblyP1.Noisy5BLGuardRandomRepair.eventProb_compl
    (noisy5Law S L) hp n (SconjSmall hL0 hL u n g)
  linarith [hcompl, hfail]

/-- Completeness at the note's exact exponent `u+34`. -/
theorem SconjSmall_accept_34 {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hL17 : L ≤ 17) (hn : 1 ≤ n) (hu : 3 ≤ u)
    (hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * (((u + 34 : ℕ) : ℝ) + Real.log (L : ℝ)) ≤
      (n : ℝ))
    (hgate : gateSmall L (u + 34) n = true)
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d))) :
    1 - (1 / 2 : ℝ) ^ (u + 34) ≤
      eventProb (noisy5Law S L) n (SconjSmall (by omega : 0 < L) hL (u + 34) n g) :=
  SconjSmall_accept S hSL hL hL17 hn (by omega) hnth6 hgate g d hg

/-- The `(S)` completeness hypothesis `hS` of `PsiUc_accept_rotate_le`, in the
exact form used there: at the `2^29` threshold, for `L <= 17`. -/
theorem hS_small {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L) (hL : 2 ≤ L)
    (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d))) :
    L ≤ 17 → 1 - (1 / 2 : ℝ) ^ (u + 34) ≤
      eventProb (noisy5Law S L) n (SconjSmall (by omega : 0 < L) hL (u + 34) n g) := by
  intro hL17
  have hnth6 : (10 : ℝ) ^ 6 * (L : ℝ) * (((u + 34 : ℕ) : ℝ) + Real.log (L : ℝ)) ≤
      (n : ℝ) := by
    have h := small_threshold_le (L := L) (u := u) (by omega) hu
    push_cast at h ⊢
    linarith
  exact SconjSmall_accept_34 S hSL hL hL17 (by omega) hu hnth6
    (gateSmall_of_threshold hL hL17 hu hnth29) g d hg

/-- **The `hS`-free accept side at `h = L` for every `L >= 2`**: the `(S)`
conjunct is instantiated with the concrete `Psi_{L-1}` of
`AssemblyP1.Noisy5BLGuardQ7` and its completeness is proved, not assumed. -/
theorem PsiUc_accept_rotate_le_noS {L n u : ℕ} (S : DNAGenome) (hSL : S.len = L)
    (hL : 2 ≤ L) (hn : 2 ≤ n) (hu : 3 ≤ u)
    (hnth28 : (2 : ℝ) ^ 28 * (L : ℝ) * ((u : ℝ) + 2 + Real.log (L : ℝ)) ≤ (n : ℝ))
    (hnth29 : (2 : ℝ) ^ 29 * (L : ℝ) * ((u : ℝ) + Real.log (L : ℝ)) ≤ (n : ℝ))
    (g : DNARead L) (d : ℕ)
    (hg : ∀ i, g i = S.sym (cycIdx S.len S.len_pos (i.val + d)))
    (hgate : gate L u n = true) (hprim : primitiveOk g = true) :
    1 - (1 / 2 : ℝ) ^ u ≤
      eventProb (noisy5Law S L) n
        (fun r => PsiUc u (by omega : 0 < L)
          (fun r => SconjSmall (by omega : 0 < L) hL (u + 34) n g r) g r = true) := by
  exact PsiUc_accept_rotate_le S hSL hL hn hu hnth28 hnth29 g d hg _
    hgate hprim (hS_small S hSL hL hn hu hnth29 g d hg)

end

end AssemblyP1.Noisy5BLGuardQ7
