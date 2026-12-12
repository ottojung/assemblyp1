import AssemblyP1.Noisy5FullLengthLower
import AssemblyP1.StatisticalFano

/-! Two-defect family at `B = L` and the `ln L` Fano term at exactly 5%
noise (milestone 3 of #506, algorithm-independent part).

For `L >= 5` and `1 <= d <= (L-1)/2`, let `S_d` be the circular genome of
length `L` with `C` at positions `0` and `d` and `A` elsewhere. Writing
`P0` for the all-`A` product law and `Z_i = inc5 (y i)` for the centred
one-coordinate likelihood increment of the 5% channel,

  `q_d / P0 = 1 + (2/L) * sum_i Z_i + (1/L) * sum_i Z_i Z_{i+d}`,

the two-defect density of the source note
`docs/research/full-read-nstar-sharp-506.md` §3.3. The pair sums are
orthogonal for `d != e`, giving `E_P0[(q_d/P0 - q_e/P0)^2] = 2 v5^2 / L`
and hence `KL(q_d ‖ q_e) <= K2 / L` with `K2 = 4135405568/225`.

The final section turns a `Feasible5` comparator into a decoder of the
spacing family and applies `StatisticalFano.fano_of_pairwise_kl`, yielding
the combined `B = L` bound `10^-8 * L * (t + ln L) <= n` with
`t = log_2(1/delta)`.

No 5% upper bound, algorithm or runtime bound is claimed.
-/

namespace AssemblyP1.Noisy5TwoDefectLower

open Finset FiniteReadRecovery EmpiricalDivergence
open SourceFaithfulIs ResearchQuestions
open NoisyReadModel Noisy5AdjacentLower Noisy5UnrestrictedComparator CleanBoundaryL
open Noisy5FullLengthLower StatisticalFano
open scoped BigOperators Classical

/-! ## The two-defect genome -/

/-- The circular genome of length `L` with `C` at `0` and `d`, `A`
elsewhere. -/
def twoDefect (L d : ℕ) (hL : 0 < L) : DNAGenome :=
  ⟨L, hL, fun i => if i.val = 0 ∨ i.val = d then (1 : DNA) else 0⟩

@[simp] theorem twoDefect_len (L d : ℕ) (hL : 0 < L) :
    (twoDefect L d hL).len = L := rfl

@[simp] theorem twoDefect_sym (L d : ℕ) (hL : 0 < L) (i : Fin L) :
    (twoDefect L d hL).sym i = if i.val = 0 ∨ i.val = d then (1 : DNA) else 0 :=
  rfl

theorem twoDefect_sym_eq_one_iff {L d : ℕ} (hL : 0 < L) (i : Fin L) :
    (twoDefect L d hL).sym i = 1 ↔ i.val = 0 ∨ i.val = d := by
  rw [twoDefect_sym]
  split_ifs <;> simp_all

/-- A two-defect genome with `d != 0`, `d < L` and `2 d != L` is primitive:
a repetition factor would divide the two `C`s, hence be `2`, forcing the
two `C`s antipodal. -/
theorem twoDefect_primitive {L d : ℕ} (hL : 0 < L) (_hd0 : d ≠ 0) (_hdl : d < L)
    (h2d : 2 * d ≠ L) : (twoDefect L d hL).IsPrimitive := by
  rintro ⟨H, hH, U, q, hq, hlen0, hrep⟩
  have hlen : H * q = L := by simpa using hlen0
  have hHlt : H < L := by
    have h1 : H * 1 < H * q := Nat.mul_lt_mul_of_pos_left hq hH
    rw [mul_one, hlen] at h1
    exact h1
  have hU0 : U ⟨0, hH⟩ = (1 : DNA) := by
    have h0 := hrep ⟨0, hL⟩
    have h0' : (twoDefect L d hL).sym ⟨0, hL⟩ = (1 : DNA) := by
      simp [twoDefect]
    have hidx : (⟨(⟨0, hL⟩ : Fin L).val % H, Nat.mod_lt _ hH⟩ : Fin H) = ⟨0, hH⟩ := by
      apply Fin.ext
      simp
    rw [hidx] at h0
    exact h0.symm.trans h0'
  have hCH : (twoDefect L d hL).sym ⟨H, hHlt⟩ = 1 := by
    have h := hrep ⟨H, hHlt⟩
    have hidx : (⟨(⟨H, hHlt⟩ : Fin L).val % H, Nat.mod_lt _ hH⟩ : Fin H) = ⟨0, hH⟩ := by
      apply Fin.ext
      simp
    rw [hidx, hU0] at h
    exact h
  have hHd : H = d := by
    have h : H = 0 ∨ H = d := (twoDefect_sym_eq_one_iff hL ⟨H, hHlt⟩).mp hCH
    omega
  have hnot2 : ¬ 2 * H < L := by
    intro h2lt
    have hC2 : (twoDefect L d hL).sym ⟨2 * H, h2lt⟩ = 1 := by
      have h := hrep ⟨2 * H, h2lt⟩
      have hidx : (⟨(⟨2 * H, h2lt⟩ : Fin L).val % H, Nat.mod_lt _ hH⟩ : Fin H) =
          ⟨0, hH⟩ := by
        apply Fin.ext
        simp
      rw [hidx, hU0] at h
      exact h
    have h : 2 * H = 0 ∨ 2 * H = d :=
      (twoDefect_sym_eq_one_iff hL ⟨2 * H, h2lt⟩).mp hC2
    omega
  have hL2 : L = 2 * H := by
    have hq2 : 2 ≤ q := hq
    have hle : 2 * H ≤ L := by
      calc 2 * H = H * 2 := by ring
        _ ≤ H * q := Nat.mul_le_mul_left H hq2
        _ = L := hlen
    omega
  exact h2d (by rw [← hHd, ← hL2])

/-! ## Own-length spectrum fibre and class membership -/

/-- At its own length, an equal spectrum forces a rotation: the word
itself occurs among the rotations of any genome with the same spectrum
on the nose (the length-`L` spectrum of a length-`L` word is the multiset
of its rotations). -/
theorem isRotation_of_readCount_eq_ownLength {S D : DNAGenome}
    (hlen : D.len = S.len)
    (h : ExactReadLikelihood.readCount D S.len = ExactReadLikelihood.readCount S S.len) :
    IsRotation D S := by
  rcases S with ⟨G, hG, s⟩
  rcases D with ⟨K, hK, d⟩
  change K = G at hlen
  subst hlen
  have hwin0 : (⟨K, hK, d⟩ : DNAGenome).window K ⟨0, hK⟩ = d := by
    funext i
    dsimp [SourceFaithfulIs.Genome.window, SourceFaithfulIs.Genome.cycl]
    congr 1
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have hposD : 0 < ExactReadLikelihood.readCount ⟨K, hK, d⟩ K d := by
    unfold ExactReadLikelihood.readCount
    apply Finset.card_pos.mpr
    exact ⟨⟨0, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin0⟩⟩
  have hposS : 0 < ExactReadLikelihood.readCount ⟨K, hG, s⟩ K d := by
    rw [← h]
    exact hposD
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hposS
  have ht' : (⟨K, hG, s⟩ : DNAGenome).window K t = d := by
    simpa [ExactReadLikelihood.readCount] using ht
  have hrot := CleanFullLength.full_window_rotation ⟨K, hG, s⟩ t
  rw [ht'] at hrot
  exact hrot

/-- Every two-defect genome has singleton own-length `L`-spectrum fibre
(and in fact every length-`L` word does). -/
theorem twoDefect_fibre_card {L d : ℕ} (hL : 0 < L) :
    GenomeSpectrumFibre.spectrumFibreCard (twoDefect L d hL) L = 1 := by
  rw [KnownLengthIdentifiability.fibre_one_iff]
  intro D hlen hcount
  exact isRotation_of_readCount_eq_ownLength hlen hcount

/-- A primitive two-defect genome with `1 <= d`, `d < L`, `2 d != L` lies
in `InClass L L` at its own length. -/
theorem twoDefect_mem_class {L d : ℕ} (hL : 0 < L) (hd0 : d ≠ 0)
    (hdl : d < L) (h2d : 2 * d ≠ L) :
    InClass L L (twoDefect L d hL) :=
  ⟨twoDefect_primitive hL hd0 hdl h2d, le_rfl, le_rfl, twoDefect_fibre_card hL⟩

/-- Distinct two-defect spacings in `1..(L-1)/2` are not rotations of one
another: the cyclic gap `min d (L-d) = d` is rotation invariant. -/
theorem not_isRotation_twoDefect {L d e : ℕ} (hL : 0 < L)
    (hd1 : 1 ≤ d) (hd2 : d ≤ (L - 1) / 2) (he1 : 1 ≤ e) (he2 : e ≤ (L - 1) / 2)
    (hne : d ≠ e) :
    ¬ IsRotation (twoDefect L e hL) (twoDefect L d hL) := by
  rintro ⟨hlen, k, hk⟩
  have hdL : d < L := by omega
  have heL : e < L := by omega
  have hsum : d + e < L := by omega
  have hR0 : (twoDefect L d hL).sym ⟨0, hL⟩ = (1 : DNA) := by
    simp [twoDefect]
  have hRd : (twoDefect L d hL).sym ⟨d, hdL⟩ = (1 : DNA) := by
    simp [twoDefect]
  have h0 := hk ⟨0, hL⟩
  rw [hR0] at h0
  have hk0raw := (twoDefect_sym_eq_one_iff hL _).mp h0
  have hk0 : (k % L = 0) ∨ (k % L = e) := by
    simpa using hk0raw
  have hd := hk ⟨d, hdL⟩
  rw [hRd] at hd
  have hdk : ((d + k) % L = 0) ∨ ((d + k) % L = e) :=
    (twoDefect_sym_eq_one_iff hL _).mp hd
  rcases hk0 with hk0 | hk0
  · have hform : (d + k) % L = d := by
      rw [Nat.add_mod, hk0, Nat.mod_eq_of_lt hdL]
      simp [Nat.mod_eq_of_lt hdL]
    rw [hform] at hdk
    omega
  · have hform : (d + k) % L = d + e := by
      rw [Nat.add_mod, hk0, Nat.mod_eq_of_lt hdL, Nat.mod_eq_of_lt hsum]
    rw [hform] at hdk
    omega

/-! ## Cyclic shifts on read positions -/

/-- Cyclic shift of a read position by `d`. -/
def shiftFin {L : ℕ} (hL : 0 < L) (d : ℕ) (i : Fin L) : Fin L :=
  ⟨(i.val + d) % L, Nat.mod_lt _ hL⟩

@[simp] theorem shiftFin_val {L : ℕ} (hL : 0 < L) (d : ℕ) (i : Fin L) :
    (shiftFin hL d i).val = (i.val + d) % L := rfl

/-- Modular negation of a read position (`i ↦ -i`). -/
def negFin {L : ℕ} (hL : 0 < L) (t : Fin L) : Fin L :=
  ⟨(L - t.val) % L, Nat.mod_lt _ hL⟩

@[simp] theorem negFin_val {L : ℕ} (hL : 0 < L) (t : Fin L) :
    (negFin hL t).val = (L - t.val) % L := rfl

theorem negFin_involutive {L : ℕ} (hL : 0 < L) :
    Function.Involutive (negFin hL) := by
  intro t
  apply Fin.ext
  show (L - ((L - t.val) % L)) % L = t.val
  have htL := t.isLt
  by_cases ht : t.val = 0
  · rw [ht]
    simp [Nat.mod_self]
  · have h1 : (L - t.val) % L = L - t.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : L - (L - t.val) = t.val := by omega
    rw [h2]
    exact Nat.mod_eq_of_lt htL

/-- Shifting by a nonzero `d < L` moves every position. -/
theorem shiftFin_ne_self {L d : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (i : Fin L) : shiftFin hL d i ≠ i := by
  intro h
  have hval : (i.val + d) % L = i.val := congrArg Fin.val h
  have hmod : i.val + d ≡ i.val [MOD L] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt i.isLt]
    exact hval
  have hmod2 : i.val + d ≡ i.val + 0 [MOD L] := by
    rw [Nat.add_zero]
    exact hmod
  have hcan := Nat.ModEq.add_left_cancel' i.val hmod2
  have hd0' : d % L = 0 := by
    have htmp := hcan
    unfold Nat.ModEq at htmp
    simpa using htmp
  rw [Nat.mod_eq_of_lt hdL] at hd0'
  exact hd0 hd0'

/-- A shift determines its amount (for amounts `< L`). -/
theorem eq_of_shiftFin_eq {L d e : ℕ} (hL : 0 < L) (hdL : d < L) (heL : e < L)
    {i : Fin L} (h : shiftFin hL d i = shiftFin hL e i) : d = e := by
  have hval : (i.val + d) % L = (i.val + e) % L := congrArg Fin.val h
  have hmod : i.val + d ≡ i.val + e [MOD L] := hval
  have hcan := Nat.ModEq.add_left_cancel' i.val hmod
  have : d % L = e % L := hcan
  rwa [Nat.mod_eq_of_lt hdL, Nat.mod_eq_of_lt heL] at this

theorem shiftFin_injective {L : ℕ} (hL : 0 < L) (d : ℕ) :
    Function.Injective (shiftFin hL d) := by
  intro a b h
  have hval : (a.val + d) % L = (b.val + d) % L := congrArg Fin.val h
  have hmod : a.val + d ≡ b.val + d [MOD L] := hval
  have hcan := Nat.ModEq.add_right_cancel' d hmod
  apply Fin.ext
  have hle : a.val % L = b.val % L := hcan
  rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hle

theorem shiftFin_bijective {L : ℕ} (hL : 0 < L) (d : ℕ) :
    Function.Bijective (shiftFin hL d) :=
  (shiftFin_injective hL d).bijective_of_finite

theorem sum_shiftFin {L : ℕ} (hL : 0 < L) (d : ℕ) (f : Fin L → ℝ) :
    ∑ i : Fin L, f (shiftFin hL d i) = ∑ i : Fin L, f i :=
  Fintype.sum_bijective _ (shiftFin_bijective hL d) _ _ (fun _ => rfl)

theorem sum_negFin {L : ℕ} (hL : 0 < L) (f : Fin L → ℝ) :
    ∑ t : Fin L, f (negFin hL t) = ∑ i : Fin L, f i :=
  Fintype.sum_bijective _ (negFin_involutive hL).bijective _ _ (fun _ => rfl)

/-- Solving `(t + k) % L = d` for `k < L`. -/
theorem add_mod_eq_iff {L t k d : ℕ} (_hL : 0 < L) (ht : t < L) (hk : k < L)
    (hd : d < L) : (t + k) % L = d ↔ k = (d + L - t) % L := by
  by_cases htd : t ≤ d
  · have hR : (d + L - t) % L = d - t := by
      have heq : d + L - t = (d - t) + L := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases htk : t + k < L
    · rw [Nat.mod_eq_of_lt htk, hR]
      omega
    · have hLHS : (t + k) % L = t + k - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hLHS, hR]
      omega
  · have hR : (d + L - t) % L = d + L - t :=
      Nat.mod_eq_of_lt (by omega)
    by_cases htk : t + k < L
    · rw [Nat.mod_eq_of_lt htk, hR]
      omega
    · have hLHS : (t + k) % L = t + k - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hLHS, hR]
      omega

/-! ## Product expectations at three and four distinct coordinates -/

theorem prod_expect_triple5 {L : ℕ} (p : DNA → ℝ) (hp : ∑ a : DNA, p a = 1)
    (f g h : DNA → ℝ) {a b c : Fin L} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ y : DNARead L, (∏ i : Fin L, p (y i)) * f (y a) * g (y b) * h (y c) =
      (∑ x : DNA, p x * f x) * (∑ x : DNA, p x * g x) * (∑ x : DNA, p x * h x) := by
  classical
  have hfactor : ∀ y : DNARead L,
      (∏ i : Fin L, p (y i)) * f (y a) * g (y b) * h (y c) =
        ∏ i : Fin L, (p (y i) *
          ((if i = a then f (y i) else 1) * (if i = b then g (y i) else 1) *
            (if i = c then h (y i) else 1))) := by
    intro y
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  rw [Finset.sum_congr rfl (fun y _ => hfactor y),
    sum_product (fun i x => p x *
      ((if i = a then f x else 1) * (if i = b then g x else 1) *
        (if i = c then h x else 1)))]
  have hsum : ∀ i : Fin L,
      (∑ x : DNA, p x * ((if i = a then f x else 1) * (if i = b then g x else 1) *
        (if i = c then h x else 1))) =
        (if i = a then ∑ x : DNA, p x * f x else 1) *
          (if i = b then ∑ x : DNA, p x * g x else 1) *
          (if i = c then ∑ x : DNA, p x * h x else 1) := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [hab, hac]
    · by_cases hib : i = b
      · subst hib
        simp [Ne.symm hab, hbc]
      · by_cases hic : i = c
        · subst hic
          simp [Ne.symm hac, Ne.symm hbc]
        · simp [hia, hib, hic, hp]
  rw [Finset.prod_congr rfl (fun i _ => hsum i)]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true]

theorem prod_expect_quad5 {L : ℕ} (p : DNA → ℝ) (hp : ∑ a : DNA, p a = 1)
    (f g h j : DNA → ℝ) {a b c d : Fin L} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ y : DNARead L, (∏ i : Fin L, p (y i)) * f (y a) * g (y b) * h (y c) *
        j (y d) =
      (∑ x : DNA, p x * f x) * (∑ x : DNA, p x * g x) *
        (∑ x : DNA, p x * h x) * (∑ x : DNA, p x * j x) := by
  classical
  have hfactor : ∀ y : DNARead L,
      (∏ i : Fin L, p (y i)) * f (y a) * g (y b) * h (y c) * j (y d) =
        ∏ i : Fin L, (p (y i) *
          ((if i = a then f (y i) else 1) * (if i = b then g (y i) else 1) *
            (if i = c then h (y i) else 1) * (if i = d then j (y i) else 1))) := by
    intro y
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  rw [Finset.sum_congr rfl (fun y _ => hfactor y),
    sum_product (fun i x => p x *
      ((if i = a then f x else 1) * (if i = b then g x else 1) *
        (if i = c then h x else 1) * (if i = d then j x else 1)))]
  have hsum : ∀ i : Fin L,
      (∑ x : DNA, p x * ((if i = a then f x else 1) * (if i = b then g x else 1) *
        (if i = c then h x else 1) * (if i = d then j x else 1))) =
        (if i = a then ∑ x : DNA, p x * f x else 1) *
          (if i = b then ∑ x : DNA, p x * g x else 1) *
          (if i = c then ∑ x : DNA, p x * h x else 1) *
          (if i = d then ∑ x : DNA, p x * j x else 1) := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [hab, hac, had]
    · by_cases hib : i = b
      · subst hib
        simp [Ne.symm hab, hbc, hbd]
      · by_cases hic : i = c
        · subst hic
          simp [Ne.symm hac, Ne.symm hbc, hcd]
        · by_cases hid : i = d
          · subst hid
            simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
          · simp [hia, hib, hic, hid, hp]
  rw [Finset.prod_congr rfl (fun i _ => hsum i)]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true]

/-! ## The fourth moment of the centred increments -/

/-- Fourth moment under the all-`A` product law: `E[Z_a Z_b Z_c Z_w]` with
`a != b`, `c != w` is `v5^2` exactly when the unordered pairs `{a,b}` and
`{c,w}` agree, and `0` otherwise (some centred coordinate occurs to the
first power otherwise). -/
theorem quadZ5_expect {L : ℕ} {a b c w : Fin L} (hab : a ≠ b) (hcw : c ≠ w) :
    (∑ y : DNARead L, base5 L y *
        (inc5 (y a) * inc5 (y b) * inc5 (y c) * inc5 (y w))) =
      if (a = c ∧ b = w) ∨ (a = w ∧ b = c) then v5 ^ 2 else 0 := by
  classical
  have hp : ∑ x : DNA, baseChannel (1 / 20) 0 x = 1 := baseChannel_sum (1 / 20) 0
  by_cases hdir : (a = c ∧ b = w) ∨ (a = w ∧ b = c)
  · rw [ite_eq_left hdir]
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · calc (∑ y : DNARead L, base5 L y *
            (inc5 (y a) * inc5 (y b) * inc5 (y a) * inc5 (y b)))
          = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
              (fun x => (inc5 x) ^ 2) (y a) * (fun x => (inc5 x) ^ 2) (y b) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [base5_eq_prod]
            ring
        _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) *
              (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) :=
            prod_expect_pair _ hp (fun x => (inc5 x) ^ 2) (fun x => (inc5 x) ^ 2) hab
        _ = v5 ^ 2 := by rw [inc5_second, pow_two]
    · calc (∑ y : DNARead L, base5 L y *
            (inc5 (y a) * inc5 (y b) * inc5 (y b) * inc5 (y a)))
          = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
              (fun x => (inc5 x) ^ 2) (y a) * (fun x => (inc5 x) ^ 2) (y b) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [base5_eq_prod]
            ring
        _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) *
              (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) :=
            prod_expect_pair _ hp (fun x => (inc5 x) ^ 2) (fun x => (inc5 x) ^ 2) hab
        _ = v5 ^ 2 := by rw [inc5_second, pow_two]
  · rw [ite_eq_right hdir]
    by_cases hac : a = c
    · have hbw : b ≠ w := fun hb => hdir (Or.inl ⟨hac, hb⟩)
      subst hac
      calc (∑ y : DNARead L, base5 L y *
              (inc5 (y a) * inc5 (y b) * inc5 (y a) * inc5 (y w)))
          = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
              (fun x => (inc5 x) ^ 2) (y a) * inc5 (y b) * inc5 (y w) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [base5_eq_prod]
            ring
        _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) *
              (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
              (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) :=
            prod_expect_triple5 _ hp (fun x => (inc5 x) ^ 2) inc5 inc5 hab hcw hbw
        _ = 0 := by rw [inc5_second, inc5_mean]; simp
    · by_cases had : a = w
      · have hbc : b ≠ c := fun hb => hdir (Or.inr ⟨had, hb⟩)
        subst had
        calc (∑ y : DNARead L, base5 L y *
                (inc5 (y a) * inc5 (y b) * inc5 (y c) * inc5 (y a)))
            = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
                (fun x => (inc5 x) ^ 2) (y a) * inc5 (y b) * inc5 (y c) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [base5_eq_prod]
              ring
          _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) *
                (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
                (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) :=
              prod_expect_triple5 _ hp (fun x => (inc5 x) ^ 2) inc5 inc5 hab (Ne.symm hcw) hbc
          _ = 0 := by rw [inc5_second, inc5_mean]; simp
      · by_cases hbc : b = c
        · have haw : a ≠ w := had
          subst hbc
          calc (∑ y : DNARead L, base5 L y *
                  (inc5 (y a) * inc5 (y b) * inc5 (y b) * inc5 (y w)))
              = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
                  inc5 (y a) * (fun x => (inc5 x) ^ 2) (y b) * inc5 (y w) := by
                apply Finset.sum_congr rfl
                intro y _
                rw [base5_eq_prod]
                ring
            _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
                  (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) *
                  (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) :=
                prod_expect_triple5 _ hp inc5 (fun x => (inc5 x) ^ 2) inc5 hab haw hcw
            _ = 0 := by rw [inc5_second, inc5_mean]; simp
        · by_cases hbw : b = w
          · have hac2 : a ≠ c := hac
            subst hbw
            calc (∑ y : DNARead L, base5 L y *
                    (inc5 (y a) * inc5 (y b) * inc5 (y c) * inc5 (y b)))
                = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
                    inc5 (y a) * (fun x => (inc5 x) ^ 2) (y b) * inc5 (y c) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  rw [base5_eq_prod]
                  ring
              _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
                    (∑ x : DNA, baseChannel (1 / 20) 0 x * (inc5 x) ^ 2) *
                    (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) :=
                  prod_expect_triple5 _ hp inc5 (fun x => (inc5 x) ^ 2) inc5 hab hac2 (Ne.symm hcw)
              _ = 0 := by rw [inc5_second, inc5_mean]; simp
          · calc (∑ y : DNARead L, base5 L y *
                    (inc5 (y a) * inc5 (y b) * inc5 (y c) * inc5 (y w)))
                = ∑ y : DNARead L, (∏ i : Fin L, baseChannel (1 / 20) 0 (y i)) *
                    inc5 (y a) * inc5 (y b) * inc5 (y c) * inc5 (y w) := by
                  apply Finset.sum_congr rfl
                  intro y _
                  rw [base5_eq_prod]
                  ring
              _ = (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
                    (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
                    (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) *
                    (∑ x : DNA, baseChannel (1 / 20) 0 x * inc5 x) :=
                  prod_expect_quad5 _ hp inc5 inc5 inc5 inc5 hab hac had hbc hbw hcw
              _ = 0 := by rw [inc5_mean]; simp

/-! ## Pair-sum second moments -/

/-- The pair sum `U_d(y) = ∑_i Z_i Z_{i+d}` of centred increments. -/
noncomputable def pairZ5 {L : ℕ} (hL : 0 < L) (d : ℕ) (y : DNARead L) : ℝ :=
  ∑ i : Fin L, inc5 (y i) * inc5 (y (shiftFin hL d i))

/-- The transposed pair equality would force `d + e ≡ 0`, impossible for
`0 < d + e < L`. -/
theorem shift_transpose_false {L d e : ℕ} (hL : 0 < L) (hpos : 0 < d + e)
    (hlt : d + e < L) {i j : Fin L}
    (h1 : i = shiftFin hL e j) (h2 : shiftFin hL d i = j) : False := by
  have hv1 : i.val = (j.val + e) % L := congrArg Fin.val h1
  have hv2 : j.val = (i.val + d) % L := (congrArg Fin.val h2).symm
  have hmod : (i.val + (d + e)) % L = i.val := by
    calc (i.val + (d + e)) % L = ((i.val + d) % L + e) % L := by
            rw [show i.val + (d + e) = (i.val + d) + e by ring, Nat.add_mod,
              Nat.mod_eq_of_lt (show e < L by omega)]
      _ = (j.val + e) % L := by rw [← hv2]
      _ = i.val := hv1.symm
  have hme : i.val + (d + e) ≡ i.val + 0 [MOD L] := by
    unfold Nat.ModEq
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact hmod
  have hcan := Nat.ModEq.add_left_cancel' i.val hme
  have hdvd : L ∣ (d + e) := Nat.modEq_zero_iff_dvd.mp hcan
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- Cross moment of two pair sums, as a double sum of fourth moments. -/
theorem pairZ5_mul_expect {L d e : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (he0 : e ≠ 0) (heL : e < L) :
    (∑ y : DNARead L, base5 L y * (pairZ5 hL d y * pairZ5 hL e y)) =
      ∑ i : Fin L, ∑ j : Fin L,
        (if (i = j ∧ shiftFin hL d i = shiftFin hL e j) ∨
            (i = shiftFin hL e j ∧ shiftFin hL d i = j) then v5 ^ 2 else 0) := by
  classical
  have hterm : ∀ y : DNARead L,
      base5 L y * (pairZ5 hL d y * pairZ5 hL e y) =
        ∑ i : Fin L, ∑ j : Fin L, base5 L y *
          (inc5 (y i) * inc5 (y (shiftFin hL d i)) * inc5 (y j) *
            inc5 (y (shiftFin hL e j))) := by
    intro y
    unfold pairZ5
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc (∑ y : DNARead L, base5 L y * (pairZ5 hL d y * pairZ5 hL e y))
      = ∑ i : Fin L, ∑ j : Fin L, ∑ y : DNARead L, base5 L y *
          (inc5 (y i) * inc5 (y (shiftFin hL d i)) * inc5 (y j) *
            inc5 (y (shiftFin hL e j))) := by
        rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ i : Fin L, ∑ j : Fin L,
          (if (i = j ∧ shiftFin hL d i = shiftFin hL e j) ∨
              (i = shiftFin hL e j ∧ shiftFin hL d i = j) then v5 ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact quadZ5_expect (Ne.symm (shiftFin_ne_self hL hd0 hdL i))
          (Ne.symm (shiftFin_ne_self hL he0 heL j))
/-- `E[(U_d)^2] = L v5^2`. -/
theorem pairZ5_sq_expect {L d : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (h2d : 2 * d < L) :
    (∑ y : DNARead L, base5 L y * (pairZ5 hL d y) ^ 2) = (L : ℝ) * v5 ^ 2 := by
  classical
  have hmul := pairZ5_mul_expect hL hd0 hdL hd0 hdL (e := d)
  have hterm : ∀ i j : Fin L,
      (if (i = j ∧ shiftFin hL d i = shiftFin hL d j) ∨
          (i = shiftFin hL d j ∧ shiftFin hL d i = j) then v5 ^ 2 else 0) =
        if j = i then v5 ^ 2 else 0 := by
    intro i j
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left (Or.inl ⟨rfl, rfl⟩), ite_eq_left rfl]
    · rw [ite_eq_right hji, ite_eq_right]
      rintro (⟨hij, -⟩ | ⟨h1, h2⟩)
      · exact hji hij.symm
      · exact shift_transpose_false hL (by omega : 0 < d + d)
          (by omega : d + d < L) h1 h2
  calc (∑ y : DNARead L, base5 L y * (pairZ5 hL d y) ^ 2)
      = ∑ i : Fin L, ∑ j : Fin L,
          (if (i = j ∧ shiftFin hL d i = shiftFin hL d j) ∨
              (i = shiftFin hL d j ∧ shiftFin hL d i = j) then v5 ^ 2 else 0) := by
        rw [← hmul]
        apply Finset.sum_congr rfl
        intro y _
        rw [sq]
    _ = ∑ _i : Fin L, v5 ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_congr rfl (fun j _ => hterm i j)]
        simp
    _ = (L : ℝ) * v5 ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- `E[U_d U_e] = 0` for `d != e` (pair sets for distinct spacings in
`1..(L-1)/2` are disjoint; the transposed case would force `d + e ≡ 0`). -/
theorem pairZ5_cross_expect {L d e : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (he0 : e ≠ 0) (heL : e < L) (hne : d ≠ e) (hsum : d + e < L) :
    (∑ y : DNARead L, base5 L y * (pairZ5 hL d y * pairZ5 hL e y)) = 0 := by
  classical
  rw [pairZ5_mul_expect hL hd0 hdL he0 heL]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [ite_eq_right]
  rintro (⟨hij, hsh⟩ | ⟨h1, h2⟩)
  · subst hij
    exact hne (eq_of_shiftFin_eq hL hdL heL hsh)
  · exact shift_transpose_false hL (by omega) hsum h1 h2

/-! ## Density of the two-defect law -/

theorem twoDefect_window_apply {L d : ℕ} (hL : 0 < L) (t k : Fin L) :
    (twoDefect L d hL).window L t k =
      if (t.val + k.val) % L = 0 ∨ (t.val + k.val) % L = d then (1 : DNA) else 0 :=
  rfl

/-- In the length-`L` window starting at `t`, the two defects sit at read
positions `negFin t` and its `d`-shift. -/
theorem twoDefect_window_eq_one_iff {L d : ℕ} (hL : 0 < L) (hdL : d < L)
    (t k : Fin L) :
    (twoDefect L d hL).window L t k = 1 ↔
      k = negFin hL t ∨ k = shiftFin hL d (negFin hL t) := by
  have htL := t.isLt
  have hkL := k.isLt
  have hshiftval : ((L - t.val) % L + d) % L = (d + L - t.val) % L := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have h0 : (t.val + k.val) % L = 0 ↔ k.val = (L - t.val) % L := by
    simpa using add_mod_eq_iff hL htL hkL hL (d := 0)
  have hd := add_mod_eq_iff hL htL hkL hdL (d := d)
  rw [twoDefect_window_apply]
  simp only [Fin.ext_iff, negFin_val, shiftFin_val, hshiftval]
  constructor
  · intro h
    by_cases hc : (t.val + k.val) % L = 0 ∨ (t.val + k.val) % L = d
    · rw [ite_eq_left hc] at h
      rcases hc with hc | hc
      · exact Or.inl (h0.mp hc)
      · exact Or.inr (hd.mp hc)
    · rw [ite_eq_right hc] at h
      exact absurd h (by decide)
  · rintro (h | h)
    · rw [ite_eq_left (Or.inl (h0.mpr h))]
    · rw [ite_eq_left (Or.inr (hd.mpr h))]

/-- The channel factor of a two-defect window: ratios at the two defect
positions. -/
theorem readChannel_twoDefect_window {L d : ℕ} (hL : 0 < L) (hd0 : d ≠ 0)
    (hdL : d < L) (t : Fin L) (y : DNARead L) :
    readChannel (1 / 20) ((twoDefect L d hL).window L t) y =
      base5 L y * (ratio5 (y (negFin hL t)) *
        ratio5 (y (shiftFin hL d (negFin hL t)))) := by
  classical
  have hAB : negFin hL t ≠ shiftFin hL d (negFin hL t) :=
    Ne.symm (shiftFin_ne_self hL hd0 hdL (negFin hL t))
  have hfac : ∀ i : Fin L,
      baseChannel (1 / 20) ((twoDefect L d hL).window L t i) (y i) =
        baseChannel (1 / 20) (0 : DNA) (y i) *
          (if (twoDefect L d hL).window L t i = 1 then ratio5 (y i) else 1) := by
    intro i
    by_cases hi : (twoDefect L d hL).window L t i = 1
    · rw [ite_eq_left hi, hi]
      exact baseChannel_oneC_ratio (y i)
    · rw [ite_eq_right hi, mul_one]
      have h0 : (twoDefect L d hL).window L t i = 0 := by
        rw [twoDefect_window_apply]
        split_ifs with hc
        · exfalso
          apply hi
          rw [twoDefect_window_apply, ite_eq_left hc]
        · rfl
      rw [h0]
  have hprod2 : (∏ i : Fin L,
        (if (twoDefect L d hL).window L t i = 1 then ratio5 (y i) else 1)) =
      ratio5 (y (negFin hL t)) * ratio5 (y (shiftFin hL d (negFin hL t))) := by
    have hterm : ∀ i : Fin L,
        (if (twoDefect L d hL).window L t i = 1 then ratio5 (y i) else 1) =
          if i = negFin hL t ∨ i = shiftFin hL d (negFin hL t) then ratio5 (y i)
            else 1 := by
      intro i
      by_cases hi : (twoDefect L d hL).window L t i = 1
      · rw [ite_eq_left hi,
          ite_eq_left ((twoDefect_window_eq_one_iff hL hdL t i).mp hi)]
      · rw [ite_eq_right hi,
          ite_eq_right (fun h => hi ((twoDefect_window_eq_one_iff hL hdL t i).mpr h))]
    rw [Finset.prod_congr rfl (fun i _ => hterm i)]
    calc (∏ i : Fin L, (if i = negFin hL t ∨
            i = shiftFin hL d (negFin hL t) then ratio5 (y i) else 1))
        = ∏ i ∈ ({negFin hL t, shiftFin hL d (negFin hL t)} : Finset (Fin L)),
            (if i = negFin hL t ∨ i = shiftFin hL d (negFin hL t)
              then ratio5 (y i) else 1) := by
          symm
          apply Finset.prod_subset (Finset.subset_univ _)
          intro i _ hi
          rw [ite_eq_right]
          intro h
          rcases h with rfl | rfl <;> simp at hi
      _ = ∏ i ∈ ({negFin hL t, shiftFin hL d (negFin hL t)} : Finset (Fin L)),
            ratio5 (y i) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [ite_eq_left]
          simpa using hi
      _ = ratio5 (y (negFin hL t)) *
            ratio5 (y (shiftFin hL d (negFin hL t))) :=
          Finset.prod_pair hAB
  unfold readChannel base5
  calc ∏ i : Fin L, baseChannel (1 / 20) ((twoDefect L d hL).window L t i) (y i)
      = ∏ i : Fin L, (baseChannel (1 / 20) (0 : DNA) (y i) *
          (if (twoDefect L d hL).window L t i = 1 then ratio5 (y i) else 1)) :=
        Finset.prod_congr rfl (fun i _ => hfac i)
    _ = _ := by
        rw [Finset.prod_mul_distrib, hprod2]
        congr 1

/-- The noisy two-defect law as an average over read starts. -/
theorem noisy5Law_twoDefect_start_sum {L d : ℕ} (hL : 0 < L) (y : DNARead L) :
    noisy5Law (twoDefect L d hL) L y =
      ∑ t : Fin L, (1 / (L : ℝ)) *
        readChannel (1 / 20) ((twoDefect L d hL).window L t) y := by
  classical
  unfold AssemblyP1.Noisy5AdjacentLower.noisy5Law
    AssemblyP1.NoisyReadModel.noisyLaw AssemblyP1.NoisyReadModel.transform
    AssemblyP1.ResearchPopulation.readLaw
    AssemblyP1.FiniteReadRecoveryGenome.circularReadPMF
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hterm : ∀ w : DNARead L,
      (if (twoDefect L d hL).window L t = w then 1 / ((twoDefect L d hL).len : ℝ)
        else 0) * readChannel (1 / 20) w y =
        if w = (twoDefect L d hL).window L t then
          (1 / ((twoDefect L d hL).len : ℝ)) * readChannel (1 / 20) w y else 0 := by
    intro w
    by_cases hw : (twoDefect L d hL).window L t = w
    · rw [ite_eq_left hw, ite_eq_left hw.symm]
    · rw [ite_eq_right hw, ite_eq_right (fun h => hw h.symm)]
      simp
  rw [Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_ite_eq']
  simp

/-- Sum of two-point ratio products over read positions. -/
noncomputable def pairRatio5 {L : ℕ} (hL : 0 < L) (d : ℕ) (y : DNARead L) : ℝ :=
  ∑ i : Fin L, ratio5 (y i) * ratio5 (y (shiftFin hL d i))

/-- The two-defect density factor relative to `base5`. -/
noncomputable def twoDefectFactor5 {L : ℕ} (hL : 0 < L) (d : ℕ) (y : DNARead L) : ℝ :=
  1 + 2 * (Z5 y) / (L : ℝ) + pairZ5 hL d y / (L : ℝ)

theorem twoDefectFactor5_eq {L d : ℕ} (hL : 0 < L) (y : DNARead L) :
    twoDefectFactor5 hL d y = pairRatio5 hL d y / (L : ℝ) := by
  classical
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hexp : pairRatio5 hL d y =
      (L : ℝ) + (∑ i : Fin L, inc5 (y i)) + (∑ i : Fin L, inc5 (y i)) +
        (∑ i : Fin L, inc5 (y i) * inc5 (y (shiftFin hL d i))) := by
    have hterm : ∀ i : Fin L,
        ratio5 (y i) * ratio5 (y (shiftFin hL d i)) =
          1 + inc5 (y i) + inc5 (y (shiftFin hL d i)) +
            inc5 (y i) * inc5 (y (shiftFin hL d i)) := by
      intro i
      simp only [inc5]
      ring
    unfold pairRatio5
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp_rw [Finset.sum_add_distrib]
    have hsh := sum_shiftFin hL d (fun i => inc5 (y i))
    rw [hsh]
    simp
  unfold twoDefectFactor5
  rw [hexp]
  simp only [Z5, pairZ5]
  field_simp
  ring

/-- Density of the two-defect law: `q_d = P0 * (1 + 2Z/L + U_d/L)`. -/
theorem noisy5Law_twoDefect {L d : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (y : DNARead L) :
    noisy5Law (twoDefect L d hL) L y = base5 L y * twoDefectFactor5 hL d y := by
  classical
  calc noisy5Law (twoDefect L d hL) L y
      = ∑ t : Fin L, (1 / (L : ℝ)) * (base5 L y *
          (ratio5 (y (negFin hL t)) *
            ratio5 (y (shiftFin hL d (negFin hL t))))) := by
        rw [noisy5Law_twoDefect_start_sum hL y]
        apply Finset.sum_congr rfl
        intro t _
        rw [readChannel_twoDefect_window hL hd0 hdL t y]
    _ = base5 L y * ((1 / (L : ℝ)) * ∑ t : Fin L,
          (ratio5 (y (negFin hL t)) *
            ratio5 (y (shiftFin hL d (negFin hL t))))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = base5 L y * twoDefectFactor5 hL d y := by
        rw [twoDefectFactor5_eq hL y]
        have hre := sum_negFin hL
          (fun i => ratio5 (y i) * ratio5 (y (shiftFin hL d i)))
        rw [hre]
        unfold pairRatio5
        ring

/-- The density factor is at least `(1/57)^2`. -/
theorem twoDefectFactor5_ge {L d : ℕ} (hL : 0 < L) (y : DNARead L) :
    (1 / 57 : ℝ) ^ 2 ≤ twoDefectFactor5 hL d y := by
  classical
  have hterm : ∀ i : Fin L, (1 / 57 : ℝ) ^ 2 ≤
      ratio5 (y i) * ratio5 (y (shiftFin hL d i)) := by
    intro i
    rw [pow_two]
    exact mul_le_mul (ratio5_ge _) (ratio5_ge _) (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 1 / 57).trans (ratio5_ge _))
  have hsum : (L : ℝ) * (1 / 57 : ℝ) ^ 2 ≤ pairRatio5 hL d y := by
    have h1 : (L : ℝ) * (1 / 57 : ℝ) ^ 2 =
        ∑ _i : Fin L, (1 / 57 : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    unfold pairRatio5
    exact Finset.sum_le_sum (fun i _ => hterm i)
  rw [twoDefectFactor5_eq hL y,
    le_div_iff₀ (show (0 : ℝ) < (L : ℝ) by exact_mod_cast hL)]
  linarith

/-! ## Chi-square and KL bounds for two-defect spacings -/

/-- `E[(U_d - U_e)^2] = 2 L v5^2`. -/
theorem pairZ5_sub_sq_expect {L d e : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (he0 : e ≠ 0) (heL : e < L) (hne : d ≠ e) (h2d : 2 * d < L) (h2e : 2 * e < L)
    (hsum : d + e < L) :
    (∑ y : DNARead L, base5 L y * (pairZ5 hL d y - pairZ5 hL e y) ^ 2) =
      2 * (L : ℝ) * v5 ^ 2 := by
  classical
  have hsqd := pairZ5_sq_expect hL hd0 hdL h2d
  have hsqe := pairZ5_sq_expect hL he0 heL h2e
  have hcross := pairZ5_cross_expect hL hd0 hdL he0 heL hne hsum
  calc (∑ y : DNARead L, base5 L y * (pairZ5 hL d y - pairZ5 hL e y) ^ 2)
      = ∑ y : DNARead L, (base5 L y * (pairZ5 hL d y) ^ 2 -
          2 * (base5 L y * (pairZ5 hL d y * pairZ5 hL e y)) +
          base5 L y * (pairZ5 hL e y) ^ 2) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = (∑ y : DNARead L, base5 L y * (pairZ5 hL d y) ^ 2) -
          2 * (∑ y : DNARead L, base5 L y * (pairZ5 hL d y * pairZ5 hL e y)) +
          (∑ y : DNARead L, base5 L y * (pairZ5 hL e y) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * (L : ℝ) * v5 ^ 2 := by rw [hsqd, hsqe, hcross]; ring

/-- `E[(f_d - f_e)^2] = 2 v5^2 / L` for the density factors. -/
theorem twoDefectFactor_sub_sq_expect {L d e : ℕ} (hL : 0 < L) (hd0 : d ≠ 0)
    (hdL : d < L) (he0 : e ≠ 0) (heL : e < L) (hne : d ≠ e) (h2d : 2 * d < L)
    (h2e : 2 * e < L) (hsum : d + e < L) :
    (∑ y : DNARead L, base5 L y *
        (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) =
      2 * v5 ^ 2 / (L : ℝ) := by
  classical
  have hsub := pairZ5_sub_sq_expect hL hd0 hdL he0 heL hne h2d h2e hsum
  have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  calc (∑ y : DNARead L, base5 L y *
        (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2)
      = ∑ y : DNARead L, (1 / (L : ℝ) ^ 2) *
          (base5 L y * (pairZ5 hL d y - pairZ5 hL e y) ^ 2) := by
        apply Finset.sum_congr rfl
        intro y _
        unfold twoDefectFactor5
        field_simp
        ring
    _ = (1 / (L : ℝ) ^ 2) * (2 * (L : ℝ) * v5 ^ 2) := by
        rw [← Finset.mul_sum, hsub]
    _ = 2 * v5 ^ 2 / (L : ℝ) := by
        field_simp

/-- Chi-square bound for distinct two-defect spacings:
`chi^2(q_d, q_e) <= 57^2 * 2 v5^2 / L`. -/
theorem twoDefect_chiSq_le {L d e : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (he0 : e ≠ 0) (heL : e < L) (hne : d ≠ e) (h2d : 2 * d < L) (h2e : 2 * e < L)
    (hsum : d + e < L) :
    (∑ y : DNARead L,
        (noisy5Law (twoDefect L d hL) L y - noisy5Law (twoDefect L e hL) L y) ^ 2 /
          noisy5Law (twoDefect L e hL) L y) ≤
      (57 : ℝ) ^ 2 * 2 * v5 ^ 2 / (L : ℝ) := by
  classical
  have hf1 : ∀ y : DNARead L,
      noisy5Law (twoDefect L d hL) L y = base5 L y * twoDefectFactor5 hL d y :=
    fun y => noisy5Law_twoDefect hL hd0 hdL y
  have hf2 : ∀ y : DNARead L,
      noisy5Law (twoDefect L e hL) L y = base5 L y * twoDefectFactor5 hL e y :=
    fun y => noisy5Law_twoDefect hL he0 heL y
  have hterm : ∀ y : DNARead L,
      (noisy5Law (twoDefect L d hL) L y - noisy5Law (twoDefect L e hL) L y) ^ 2 /
          noisy5Law (twoDefect L e hL) L y ≤
        57 ^ 2 * (base5 L y *
          (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) := by
    intro y
    have hB : 0 < base5 L y := base5_pos L y
    have hu : (1 : ℝ) / 57 ^ 2 ≤ twoDefectFactor5 hL e y := by
      have h := twoDefectFactor5_ge hL y (d := e)
      have h57 : (1 / 57 : ℝ) ^ 2 = 1 / 57 ^ 2 := by norm_num
      rwa [h57] at h
    have hu0 : (0 : ℝ) < twoDefectFactor5 hL e y :=
      (by norm_num : (0 : ℝ) < 1 / 57 ^ 2).trans_le hu
    have hinv : (1 : ℝ) / twoDefectFactor5 hL e y ≤ 57 ^ 2 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 57 ^ 2) hu
      simpa using h
    have heq : (noisy5Law (twoDefect L d hL) L y -
          noisy5Law (twoDefect L e hL) L y) ^ 2 /
        noisy5Law (twoDefect L e hL) L y =
      (base5 L y * (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) *
        (1 / twoDefectFactor5 hL e y) := by
      rw [hf1 y, hf2 y]
      have hBne : base5 L y ≠ 0 := hB.ne'
      have hune : twoDefectFactor5 hL e y ≠ 0 := hu0.ne'
      field_simp
    rw [heq]
    have hnn : 0 ≤ base5 L y *
        (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2 := by positivity
    calc (base5 L y * (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) *
          (1 / twoDefectFactor5 hL e y)
        ≤ (base5 L y * (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) *
            57 ^ 2 :=
          mul_le_mul_of_nonneg_left hinv hnn
      _ = 57 ^ 2 * (base5 L y *
            (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) := by ring
  calc (∑ y : DNARead L,
        (noisy5Law (twoDefect L d hL) L y - noisy5Law (twoDefect L e hL) L y) ^ 2 /
          noisy5Law (twoDefect L e hL) L y)
      ≤ ∑ y : DNARead L, 57 ^ 2 * (base5 L y *
          (twoDefectFactor5 hL d y - twoDefectFactor5 hL e y) ^ 2) :=
        Finset.sum_le_sum (fun y _ => hterm y)
    _ = 57 ^ 2 * (2 * v5 ^ 2 / (L : ℝ)) := by
        rw [← Finset.mul_sum,
          twoDefectFactor_sub_sq_expect hL hd0 hdL he0 heL hne h2d h2e hsum]
    _ = (57 : ℝ) ^ 2 * 2 * v5 ^ 2 / (L : ℝ) := by ring

/-- Per-read KL bound for distinct two-defect spacings:
`KL(q_d ‖ q_e) <= (57^2 * 2 v5^2) / L`, with `57^2 * 2 v5^2 =
4135405568/225`. -/
theorem twoDefect_kl_le {L d e : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdL : d < L)
    (he0 : e ≠ 0) (heL : e < L) (hne : d ≠ e) (h2d : 2 * d < L) (h2e : 2 * e < L)
    (hsum : d + e < L) :
    divergence (noisy5Law (twoDefect L d hL) L) (noisy5Law (twoDefect L e hL) L) ≤
      (57 : ℝ) ^ 2 * 2 * v5 ^ 2 / (L : ℝ) :=
  (CleanSharpLower.kl_le_chiSq _ _ (noisy5Law_isPmf _ _) (noisy5Law_isPmf _ _)
    (fun _w _ => noisy5Law_pos _ _ _)).trans
    (twoDefect_chiSq_le hL hd0 hdL he0 heL hne h2d h2e hsum)

theorem divergence_self5 {W : Type*} [Fintype W] {p : W → ℝ} :
    divergence p p = 0 := by
  simp [divergence, scalarKL]

/-- The `ln L` (Fano) term at `B = L` for every `Feasible5` comparator:
with `M = (L-1)/2`, `(7/8) log M - h(1/8) <= n * (57^2 * 2 v5^2 / L)`. -/
theorem feasible5_full_length_log_term (L n : ℕ) (hL5 : 5 ≤ L)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5 L L n δ) :
    (7 / 8) * Real.log (((L - 1) / 2 : ℕ) : ℝ) - Real.binEntropy (1 / 8) ≤
      (n : ℝ) * ((57 : ℝ) ^ 2 * 2 * v5 ^ 2 / (L : ℝ)) := by
  classical
  obtain ⟨Cfin, A, hA, herr⟩ := h
  have hL : 0 < L := by omega
  set M : ℕ := (L - 1) / 2 with hMdef
  have hM : 0 < M := by omega
  set S : Fin M → DNAGenome := fun j => twoDefect L (j.val + 1) hL with hSdef
  have hspace : ∀ j : Fin M, 1 ≤ j.val + 1 ∧ j.val + 1 ≤ (L - 1) / 2 := by
    intro j
    have hj := j.isLt
    omega
  have hSclass : ∀ j : Fin M, InClass L L (S j) := by
    intro j
    have hj := j.isLt
    apply twoDefect_mem_class hL (by omega) (by omega) (by omega)
  have hnonrot : ∀ {a b : Fin M}, a ≠ b → ¬ IsRotation (S b) (S a) := by
    intro a b hab
    have ha := hspace a
    have hb := hspace b
    have hne : a.val + 1 ≠ b.val + 1 := by
      intro hvv
      apply hab
      apply Fin.ext
      omega
    exact not_isRotation_twoDefect hL ha.1 ha.2 hb.1 hb.2 hne
  -- the one-read laws and their tuple laws
  set q : Fin M → DNARead L → ℝ := fun j => noisy5Law (S j) L with hqdef
  have hexists : ∀ r : Fin n → DNARead L, ∃ j : Fin M,
      ∀ j' : Fin M, tupleLikelihood (q j') n r ≤ tupleLikelihood (q j) n r := by
    intro r
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
      (fun j => tupleLikelihood (q j) n r) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    exact ⟨j, fun j' => hj j' (Finset.mem_univ _)⟩
  set hat : (Fin n → DNARead L) → Fin M :=
    fun r => Classical.choose (hexists r) with hhatdef
  have hatspec : ∀ r j, tupleLikelihood (q j) n r ≤
      tupleLikelihood (q (hat r)) n r :=
    fun r j => Classical.choose_spec (hexists r) j
  -- sum of output masses over the spacing classes is at most 1
  have hsumout : ∀ r : Fin n → DNARead L,
      (∑ j : Fin M, outputMass A Cfin r (S j)) ≤ 1 := by
    intro r
    have hinner : ∀ D : DNAGenome,
        (∑ j : Fin M, (if IsRotation D (S j) then (1 : ℝ) else 0)) ≤ 1 := by
      intro D
      have hcard : (Finset.univ.filter (fun j : Fin M => IsRotation D (S j))).card ≤ 1 := by
        rw [Finset.card_le_one_iff]
        intro a b ha hb
        by_contra habne
        have ha' : IsRotation D (S a) := by
          simpa using (Finset.mem_filter.mp ha).2
        have hb' : IsRotation D (S b) := by
          simpa using (Finset.mem_filter.mp hb).2
        have hlaw : AssemblyP1.ResearchPopulation.readLaw (S b) L = AssemblyP1.ResearchPopulation.readLaw (S a) L :=
          (readLaw_eq_of_isRotation hb' L).symm.trans (readLaw_eq_of_isRotation ha' L)
        have hrot : IsRotation (S b) (S a) := by
          have hf := (KnownLengthIdentifiability.fibre_one_iff_law (S a) L).mp
            (twoDefect_fibre_card hL) (S b) rfl hlaw
          exact hf
        exact hnonrot habne hrot
      have hsumcard : (∑ j : Fin M, (if IsRotation D (S j) then (1 : ℝ) else 0)) =
          ((Finset.univ.filter (fun j : Fin M => IsRotation D (S j))).card : ℝ) := by
        calc (∑ j : Fin M, (if IsRotation D (S j) then (1 : ℝ) else 0))
            = ∑ _j ∈ Finset.univ.filter (fun j : Fin M => IsRotation D (S j)), (1 : ℝ) :=
              (Finset.sum_filter _ _).symm
          _ = ((Finset.univ.filter (fun j : Fin M => IsRotation D (S j))).card : ℝ) := by
              simp
      rw [hsumcard]
      exact_mod_cast hcard
    calc (∑ j : Fin M, outputMass A Cfin r (S j))
        = ∑ D ∈ Cfin, A r D *
            (∑ j : Fin M, (if IsRotation D (S j) then (1 : ℝ) else 0)) := by
          unfold outputMass
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro D _
          rw [Finset.mul_sum]
      _ ≤ ∑ D ∈ Cfin, A r D * 1 := by
          apply Finset.sum_le_sum
          intro D _
          exact mul_le_mul_of_nonneg_left (hinner D) ((hA r).1 D)
      _ = 1 := by simp [(hA r).2]
  -- per-observation MAP error <= randomized error
  have hper : ∀ r : Fin n → DNARead L,
      (∑ j : Fin M, tupleLikelihood (q j) n r *
          (if hat r = j then (0 : ℝ) else 1)) ≤
        ∑ j : Fin M, tupleLikelihood (q j) n r * errorMass A Cfin r (S j) := by
    intro r
    have hLHS : (∑ j : Fin M, tupleLikelihood (q j) n r *
          (if hat r = j then (0 : ℝ) else 1)) =
        (∑ j : Fin M, tupleLikelihood (q j) n r) -
          tupleLikelihood (q (hat r)) n r := by
      have hterm : ∀ j : Fin M, tupleLikelihood (q j) n r *
            (if hat r = j then (0 : ℝ) else 1) =
          tupleLikelihood (q j) n r -
            (if hat r = j then tupleLikelihood (q j) n r else 0) := by
        intro j
        by_cases hj : hat r = j <;> simp [hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single (hat r)]
      · simp
      · intro j _ hj
        rw [ite_eq_right (Ne.symm hj)]
      · intro hcon
        simp at hcon
    have hRHS : (∑ j : Fin M, tupleLikelihood (q j) n r * errorMass A Cfin r (S j)) =
        (∑ j : Fin M, tupleLikelihood (q j) n r) -
          ∑ j : Fin M, tupleLikelihood (q j) n r * outputMass A Cfin r (S j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [errorMass_eq_one_sub A Cfin hA r (S j)]
      ring
    rw [hLHS, hRHS]
    have hle1 : (∑ j : Fin M, tupleLikelihood (q j) n r *
          outputMass A Cfin r (S j)) ≤ tupleLikelihood (q (hat r)) n r := by
      calc (∑ j : Fin M, tupleLikelihood (q j) n r * outputMass A Cfin r (S j))
          ≤ ∑ j : Fin M, tupleLikelihood (q (hat r)) n r *
              outputMass A Cfin r (S j) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_right (hatspec r j)
              (outputMass_nonneg A Cfin hA r (S j))
        _ = tupleLikelihood (q (hat r)) n r *
              (∑ j : Fin M, outputMass A Cfin r (S j)) := by
            rw [Finset.mul_sum]
        _ ≤ tupleLikelihood (q (hat r)) n r * 1 :=
            mul_le_mul_of_nonneg_left (hsumout r)
              (tupleLikelihood_nonneg _ _ _ (noisy5Law_isPmf _ _).1)
        _ = tupleLikelihood (q (hat r)) n r := mul_one _
    linarith
  -- average error bound
  have hPe : errorProb (fun j t => tupleLikelihood (q j) n t) hat ≤ δ := by
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have herrEq : errorProb (fun j t => tupleLikelihood (q j) n t) hat =
        (1 / (M : ℝ)) * ∑ r : Fin n → DNARead L, ∑ j : Fin M,
          tupleLikelihood (q j) n r * (if hat r = j then (0 : ℝ) else 1) := by
      unfold errorProb
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [herrEq]
    have hstep : (1 / (M : ℝ)) * ∑ r : Fin n → DNARead L, ∑ j : Fin M,
          tupleLikelihood (q j) n r * (if hat r = j then (0 : ℝ) else 1) ≤
        (1 / (M : ℝ)) * ∑ j : Fin M, δ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (∑ r : Fin n → DNARead L, ∑ j : Fin M,
            tupleLikelihood (q j) n r * (if hat r = j then (0 : ℝ) else 1))
          ≤ ∑ r : Fin n → DNARead L, ∑ j : Fin M,
              tupleLikelihood (q j) n r * errorMass A Cfin r (S j) :=
            Finset.sum_le_sum (fun r _ => hper r)
        _ = ∑ j : Fin M, ∑ r : Fin n → DNARead L,
              tupleLikelihood (q j) n r * errorMass A Cfin r (S j) :=
            Finset.sum_comm
        _ ≤ ∑ _j : Fin M, δ :=
            Finset.sum_le_sum (fun j _ => herr (S j) (hSclass j))
    have hfinal : (1 / (M : ℝ)) * ∑ _j : Fin M, δ = δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    exact hstep.trans_eq hfinal
  -- pairwise KL bound
  have hKL : ∀ j k : Fin M, divergence (q j) (q k) ≤
      (57 : ℝ) ^ 2 * 2 * v5 ^ 2 / (L : ℝ) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      rw [divergence_self5]
      have hpos : (0 : ℝ) ≤ (57 : ℝ) ^ 2 * 2 * v5 ^ 2 / (L : ℝ) := by
        apply div_nonneg _ (by positivity)
        have hv : 0 ≤ v5 := v5_pos.le
        positivity
      exact hpos
    · have hj := hspace j
      have hk := hspace k
      have hne : j.val + 1 ≠ k.val + 1 := by
        intro hvv
        apply hjk
        apply Fin.ext
        omega
      exact twoDefect_kl_le hL (by omega) (by omega) (by omega) (by omega) hne
        (by omega) (by omega) (by omega)
  exact fano_of_pairwise_kl hM (fun j => noisy5Law_isPmf (S j) L)
    (fun j w => noisy5Law_pos (S j) L w) n hat (hPe.trans hδ) hKL

/-! ## Combined `B = L` bound -/

/-- `h(1/8) <= (7/16) ln 4`, equivalently `2^17 <= 7^7` after taking
exponentials (`8^8 < 14^7` in the source note). -/
theorem binEntropy_one_eighth_le :
    Real.binEntropy (1 / 8) ≤ (7 / 16) * Real.log 4 := by
  have hnat : (17 : ℝ) * Real.log 2 ≤ 7 * Real.log 7 := by
    have hle : ((2 ^ 17 : ℕ) : ℝ) ≤ ((7 ^ 7 : ℕ) : ℝ) := by norm_num
    have hlog := Real.log_le_log (by positivity) hle
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast
    ring
  have hexpr : Real.binEntropy (1 / 8) = 3 * Real.log 2 - (7 / 8) * Real.log 7 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show (1 - (1 / 8 : ℝ)) = 7 / 8 by norm_num, Real.negMulLog, Real.negMulLog]
    have h18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, Real.log_inv, hlog8]
      ring
    have h78 : Real.log (7 / 8 : ℝ) = Real.log 7 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), hlog8]
    rw [h18, h78]
    ring
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hexpr, hlog4]
  linarith

/-- The combined `B = L` lower bound for every `Feasible5` comparator:
`10^-8 * L * (t + ln L) <= n` with `t = log_2(1/delta)`. -/
theorem feasible5_full_length_combined (L n : ℕ) (hL : 2 ≤ L)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5 L L n δ) :
    (1 / 100000000 : ℝ) * (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ) := by
  classical
  set t : ℝ := Real.log (1 / δ) / Real.log 2 with htdef
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht3 : 3 ≤ t := by
    have h8 : (8 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hlog8 : Real.log 8 ≤ Real.log (1 / δ) :=
      Real.log_le_log (by norm_num) h8
    have hlog8' : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [htdef, le_div_iff₀ hlog2pos, ← hlog8']
    exact hlog8
  have htterm : (Real.log 2 / (3 * K1_5)) * (L : ℝ) * t ≤ (n : ℝ) :=
    feasible5_full_length_two_point_L L n hL δ hδ0 hδ h
  have hK1 : K1_5 = 29792 / 5 := by unfold K1_5 w5; norm_num
  have ha1 : (24 / 1000000000 : ℝ) ≤ Real.log 2 / (3 * K1_5) := by
    rw [hK1, le_div_iff₀ (by norm_num : (0 : ℝ) < 3 * (29792 / 5))]
    have hgt : (0.69 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    norm_num at hgt ⊢
    linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  by_cases hL64 : L ≤ 64
  · have hln : Real.log (L : ℝ) ≤ (7 / 5) * t := by
      have h1 : Real.log (L : ℝ) ≤ Real.log 64 :=
        Real.log_le_log hLpos (by exact_mod_cast hL64)
      have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
        push_cast
        ring
      have hlt : Real.log 2 < (0.7 : ℝ) := by
        have h := Real.log_two_lt_d9
        linarith
      linarith
    calc (1 / 100000000 : ℝ) * (L : ℝ) * (t + Real.log (L : ℝ))
        ≤ (1 / 100000000 : ℝ) * (L : ℝ) * ((12 / 5) * t) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = ((1 / 100000000 : ℝ) * (12 / 5)) * ((L : ℝ) * t) := by ring
      _ ≤ (Real.log 2 / (3 * K1_5)) * ((L : ℝ) * t) :=
          mul_le_mul_of_nonneg_right (by linarith [ha1]) (by positivity)
      _ = (Real.log 2 / (3 * K1_5)) * (L : ℝ) * t := by ring
      _ ≤ (n : ℝ) := htterm
  · push Not at hL64
    have hL5 : 5 ≤ L := by omega
    by_cases htln : Real.log (L : ℝ) ≤ t
    · calc (1 / 100000000 : ℝ) * (L : ℝ) * (t + Real.log (L : ℝ))
          ≤ (1 / 100000000 : ℝ) * (L : ℝ) * (2 * t) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = ((1 / 100000000 : ℝ) * 2) * ((L : ℝ) * t) := by ring
        _ ≤ (Real.log 2 / (3 * K1_5)) * ((L : ℝ) * t) :=
            mul_le_mul_of_nonneg_right (by linarith [ha1]) (by positivity)
        _ = (Real.log 2 / (3 * K1_5)) * (L : ℝ) * t := by ring
        _ ≤ (n : ℝ) := htterm
    · push Not at htln
      -- absorption case: ln L dominates t
      have hlogterm := feasible5_full_length_log_term L n hL5 δ hδ0 hδ h
      have hMge : Real.log (L : ℝ) - Real.log 4 ≤
          Real.log (((L - 1) / 2 : ℕ) : ℝ) := by
        have hnat : L ≤ 4 * ((L - 1) / 2) := by omega
        have hle : (L : ℝ) / 4 ≤ (((L - 1) / 2 : ℕ) : ℝ) := by
          have hcast : (L : ℝ) ≤ 4 * (((L - 1) / 2 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          linarith
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (L : ℝ) / 4) hle
        rwa [Real.log_div hLpos.ne' (by norm_num)] at h1
      set Kex : ℝ := (57 : ℝ) ^ 2 * 2 * v5 ^ 2 with hKdef
      have hKpos : 0 < Kex := by
        rw [hKdef]
        unfold v5
        positivity
      have hKlt : Kex < 21875000 := by
        rw [hKdef]
        unfold v5
        norm_num
      have hh4 : (7 / 8) * Real.log 4 + Real.binEntropy (1 / 8) ≤
          (7 / 16) * Real.log (L : ℝ) := by
        have h64 : Real.log (64 : ℝ) = 3 * Real.log 4 := by
          have e64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
            rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
            push_cast
            ring
          have e4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
            push_cast
            ring
          linarith [e64, e4]
        have hle64 : Real.log (64 : ℝ) ≤ Real.log (L : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 64 ≤ L))
        have hb := binEntropy_one_eighth_le
        linarith
      have hge : (7 / 8) * (Real.log (L : ℝ) - Real.log 4) -
            Real.binEntropy (1 / 8) ≤ (n : ℝ) * (Kex / (L : ℝ)) := by
        have hstep : (7 / 8) * (Real.log (L : ℝ) - Real.log 4) -
              Real.binEntropy (1 / 8) ≤
            (7 / 8) * Real.log (((L - 1) / 2 : ℕ) : ℝ) -
              Real.binEntropy (1 / 8) := by
          have := mul_le_mul_of_nonneg_left hMge (by norm_num : (0 : ℝ) ≤ 7 / 8)
          linarith
        exact hstep.trans hlogterm
      have hn1 : (7 / 16) * Real.log (L : ℝ) * (L : ℝ) / Kex ≤ (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hge
          (show (0 : ℝ) ≤ (L : ℝ) / Kex by positivity)
        have hfield : (n : ℝ) * (Kex / (L : ℝ)) * ((L : ℝ) / Kex) = (n : ℝ) := by
          field_simp
        rw [hfield] at hmul
        have hle2 : (7 / 16) * Real.log (L : ℝ) ≤
            (7 / 8) * (Real.log (L : ℝ) - Real.log 4) - Real.binEntropy (1 / 8) := by
          linarith [hh4]
        have hmul2 := mul_le_mul_of_nonneg_right hle2
          (show (0 : ℝ) ≤ (L : ℝ) / Kex by positivity)
        apply le_trans _ hmul
        convert hmul2 using 1
        field_simp
      have hb4 : (1 / 100000000 : ℝ) ≤ 7 / (32 * Kex) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 32 * Kex)]
        have h1 : (1 / 100000000 : ℝ) * (32 * Kex) ≤ 7 := by
          have := hKlt
          norm_num at this ⊢
          linarith
        exact h1
      calc (1 / 100000000 : ℝ) * (L : ℝ) * (t + Real.log (L : ℝ))
          ≤ (1 / 100000000 : ℝ) * (L : ℝ) * (2 * Real.log (L : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith [htln.le]
        _ = ((1 / 100000000 : ℝ) * 2) * ((L : ℝ) * Real.log (L : ℝ)) := by ring
        _ ≤ (7 / (16 * Kex)) * ((L : ℝ) * Real.log (L : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h2 : (1 / 100000000 : ℝ) * 2 ≤ 7 / (32 * Kex) * 2 := by
              have := hb4
              linarith
            have h3 : (7 : ℝ) / (16 * Kex) = 7 / (32 * Kex) * 2 := by
              field_simp
              ring
            rw [h3]
            exact h2
        _ = (7 / 16) * Real.log (L : ℝ) * (L : ℝ) / Kex := by
            field_simp
        _ ≤ (n : ℝ) := hn1

/-- The combined `B = L` bound for every `Feasible5U` comparator. -/
theorem feasible5U_full_length_combined (L n : ℕ) (hL : 2 ≤ L)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (h : Feasible5U L L n δ) :
    (1 / 100000000 : ℝ) * (L : ℝ) *
        (Real.log (1 / δ) / Real.log 2 + Real.log (L : ℝ)) ≤ (n : ℝ) :=
  feasible5_full_length_combined L n hL δ hδ0 hδ
    ((feasible5U_iff L L n δ).mp h)

#print axioms twoDefect_primitive
#print axioms twoDefect_mem_class
#print axioms twoDefect_kl_le
#print axioms feasible5_full_length_log_term
#print axioms feasible5_full_length_combined
#print axioms feasible5U_full_length_combined

end AssemblyP1.Noisy5TwoDefectLower
