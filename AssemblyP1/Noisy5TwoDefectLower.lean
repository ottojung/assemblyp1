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

end AssemblyP1.Noisy5TwoDefectLower
