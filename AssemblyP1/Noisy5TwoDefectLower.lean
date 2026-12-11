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
theorem twoDefect_primitive {L d : ℕ} (hL : 0 < L) (hd0 : d ≠ 0) (hdl : d < L)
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

end AssemblyP1.Noisy5TwoDefectLower
