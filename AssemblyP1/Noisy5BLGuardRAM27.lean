import AssemblyP1.Noisy5BLGuardRAM26

/-!
# Operational word-RAM refinement of the whole guard assembly, part 8
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q34 packet, on the fixed-`SB` obstruction of packet item (2):

* `SBw n L := Pw n L ^ 2` is a scratch base that depends on the word width;
* `nL_lt_SBw`: every low region (in particular the letter accumulators at
  `nL + 4`) is strictly below `SBw`, so the clash
  `SB + 3 = n L + 4` of `GuardIn20High.not_inhabited_at` cannot occur;
* `SBw_add_lt_width`: the high scratch cells `SBw + k`, `k < 32`, still fit
  a word (the same range as `SB_add_lt_width`; `GuardIn20` uses `SB + 16`);
* `ScratchBelowLayoutW`: the q33 address-only layout predicate with `SB`
  replaced by `SBw`;
* `exists_scratchBelowLayoutW`: it is satisfiable for every admissible
  `n, L` (`GateFacts`).

This is the arithmetic core of a width-dependent scratch base, not an
inhabited `GuardIn20` bundle: `GuardIn20` itself is still written with the
fixed `SB`, and no state is constructed here.  E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM27

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanScoreWidth (W nL_le_word)
open AssemblyP1.Noisy5BLGuardRAM7 (GB)
open AssemblyP1.Noisy5BLGuardPsi (GQ ceilLog2)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width)
open AssemblyP1.Noisy5BLGuardRAM2 (lePw_of_pow)
open AssemblyP1.Noisy5BLGuardRAM15 (width_ge_128)

/-! ## 1. A width-dependent scratch base -/

/-- The scratch base as a function of the word width: the square of the
word modulus.  It is far below `2 ^ width` and far above every low region. -/
def SBw (n L : ℕ) : ℕ := Pw n L ^ 2

/-- The first letter-accumulator cell `n L + 4` lies strictly below `SBw`.
Hence the fixed-`SB` clash `SB + 3 = n L + 4` cannot happen with a
width-dependent base. -/
theorem nL_lt_SBw (n L : ℕ) : n * L + 4 < SBw n L := by
  have h1 : n * L + L + 2 < Pw n L := nL_le_word n L
  have hP : 2 ≤ Pw n L := by omega
  have hx : n * L < Pw n L := by omega
  unfold SBw
  nlinarith [hP, hx]

/-- The clash that rules out the fixed `SB` at `n = 1`, `L = 2^100 - 1`
(from `GuardIn20High.not_inhabited_at`) is impossible for `SBw`. -/
theorem SBw_ne_acc (n L : ℕ) : SBw n L + 3 ≠ n * L + 4 := by
  have := nL_lt_SBw n L
  omega

/-- The fixed base does satisfy the clash hypothesis at the q33
obstruction instance: `2^100 + 3 = 1 * (2^100 - 1) + 4`. -/
theorem fixed_SB_clash_at : AssemblyP1.Noisy5BLGuardRAM19.SB + 3 = 1 * (2 ^ 100 - 1) + 4 := by
  unfold AssemblyP1.Noisy5BLGuardRAM19.SB
  norm_num

/-- The high scratch cells above `SBw` fit a word.  The bound is `k < 32`, the
same range as `SB_add_lt_width`: `GuardIn20` uses the cells `SB + 0` through
`SB + 16`, so `k < 16` would not cover `SB + 16`. -/
theorem SBw_add_lt_width (n L k : ℕ) (hk : k < 32) : SBw n L + k < 2 ^ width n L := by
  have hW8 : 8 ≤ W n L := by
    unfold W AssemblyP1.CleanTableCost.wordBits
    omega
  have hW1 : 1 ≤ W n L := by omega
  have hP8 : 256 ≤ Pw n L := by
    have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hW8
    simpa [Pw] using h
  have hk32 : k ≤ 32 := by omega
  have h32 : SBw n L + k ≤ Pw n L ^ 3 := by
    unfold SBw
    have hP2 : 2 ≤ Pw n L := by omega
    have h16 : Pw n L ^ 2 + 32 ≤ Pw n L ^ 3 := by
      calc Pw n L ^ 2 + 32 ≤ Pw n L ^ 2 + Pw n L ^ 2 := by
            have : 32 ≤ Pw n L ^ 2 := by nlinarith [hP8]
            omega
        _ = 2 * Pw n L ^ 2 := by ring
        _ ≤ Pw n L * Pw n L ^ 2 := Nat.mul_le_mul_right _ hP2
        _ = Pw n L ^ 3 := by ring
    omega
  exact lt_of_le_of_lt h32 (pw_pow_lt_width (by norm_num) hW1)

/-! ## 2. The address layout with the width-dependent base -/

/-- The address-only layout fields of `GuardIn20`, with the scratch region
below the `(BND)` table and the scratch base `SBw n L` depending on the
word width. -/
structure ScratchBelowLayoutW (n L u bndBase rb gb cb qbase gBase : ℕ) : Prop where
  hLow : 17 ≤ bndBase
  hSB : SBw n L + 32 ≤ bndBase
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  hAccW : n * L + 12 < 2 ^ width n L
  hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase
  hQw : qbase + 9 * GQ u < 2 ^ width n L
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase
  hGw : gBase + 2 * L < 2 ^ width n L

/-- The explicit layout: the table sits just above `SBw` and above every
low region, the read and genome regions above it. -/
def scratchBelowBaseW (n L u : ℕ) : ℕ :=
  SBw n L + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u)

set_option maxHeartbeats 800000 in
/-- **The width-dependent layout is not vacuous.**  For every admissible
`n, L` there are `bndBase`, `rb`, `gb`, `cb`, `qbase`, `gBase` satisfying
every address field of `GuardIn20` with the scratch region below the table
and the base `SBw n L`.  The fixed-`SB` clash of the q33 obstruction is
impossible here (`SBw_ne_acc`). -/
theorem exists_scratchBelowLayoutW {n L u : ℕ} (hF : GateFacts n L u) :
    ∃ bndBase rb gb cb qbase gBase : ℕ,
      ScratchBelowLayoutW n L u bndBase rb gb cb qbase gBase := by
  have hW := hF.hW
  have hW1 : 1 ≤ W n L := by omega
  have hP2 : 2 ≤ Pw n L := lePw_of_pow hW
  have hPpos : 0 < Pw n L := by omega
  have hP35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
  have hP301 : 301 ≤ Pw n L := (by norm_num : 301 ≤ 2 ^ 35).trans hP35
  -- the four summand bounds
  have hSB3 : SBw n L + 32 ≤ Pw n L ^ 3 := by
    unfold SBw
    have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
    calc Pw n L ^ 2 + 32 ≤ Pw n L ^ 2 + Pw n L := by omega
      _ ≤ Pw n L ^ 2 + Pw n L ^ 2 := by
          have : Pw n L ≤ Pw n L ^ 2 := by
            calc Pw n L = Pw n L ^ 1 := (pow_one _).symm
              _ ≤ Pw n L ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
          omega
      _ = 2 * Pw n L ^ 2 := by ring
      _ ≤ Pw n L * Pw n L ^ 2 := Nat.mul_le_mul_right _ hP2
      _ = Pw n L ^ 3 := by ring
  have hnL2 : n * L + 16 ≤ Pw n L ^ 2 := by
    have h16 : 16 ≤ Pw n L := (by norm_num : 16 ≤ 2 ^ 35).trans hP35
    calc n * L + 16 ≤ Pw n L + Pw n L := by
          have := hF.hnLP; omega
      _ = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have h2L2 : 2 * L + 32 ≤ Pw n L ^ 2 := by
    have h3 : 3 ≤ Pw n L := by omega
    calc 2 * L + 32 ≤ Pw n L + Pw n L + Pw n L := by
          have := hF.hLP
          have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
          omega
      _ = 3 * Pw n L := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (by omega) le_rfl
      _ = Pw n L ^ 2 := by ring
  have hGQ2 : 22 + 9 * GQ u ≤ Pw n L ^ 2 := by
    have huP := hF.huP
    have hGQ : GQ u ≤ 6 * Pw n L + 25 := by
      unfold GQ
      nlinarith
    calc 22 + 9 * GQ u ≤ 22 + 9 * (6 * Pw n L + 25) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 hGQ) 22
      _ = 54 * Pw n L + 247 := by ring
      _ ≤ 55 * Pw n L := by
          have h247 : 247 ≤ Pw n L := le_trans (by norm_num : 247 ≤ 301) hP301
          omega
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (by omega) le_rfl
      _ = Pw n L ^ 2 := by ring
  have hGB2 : 2 * GB L ≤ Pw n L ^ 2 := by
    have h32 : 32 ≤ Pw n L := le_trans (by norm_num : 32 ≤ 301) hP301
    have h32L : 32 * L ≤ Pw n L ^ 2 := by
      calc 32 * L ≤ Pw n L * Pw n L := Nat.mul_le_mul h32 hF.hLP
        _ = Pw n L ^ 2 := by ring
    have heq : 2 * GB L = 32 * (L - 1) := by unfold GB; ring
    rw [heq]
    exact (Nat.mul_le_mul_left 32 (by omega : L - 1 ≤ L)).trans h32L
  -- the table fits below the word: bndBase + 2 GB <= Pw^4
  have hbase4 : scratchBelowBaseW n L u + 2 * GB L ≤ Pw n L ^ 4 := by
    unfold scratchBelowBaseW
    have h5 : Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 ≤
        Pw n L ^ 4 := by
      have h1 : Pw n L ^ 2 ≤ Pw n L ^ 3 :=
        Nat.pow_le_pow_right hPpos (by norm_num : 2 ≤ 3)
      calc Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2
          ≤ Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 + Pw n L ^ 3 := by omega
        _ = 5 * Pw n L ^ 3 := by ring
        _ ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul_right _ (by omega : 5 ≤ Pw n L)
        _ = Pw n L ^ 4 := by ring
    have hsum : SBw n L + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u) + 2 * GB L ≤
        Pw n L ^ 3 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 + Pw n L ^ 2 := by
      have := hSB3
      have := hnL2
      have := h2L2
      have := hGQ2
      have := hGB2
      omega
    exact hsum.trans h5
  refine ⟨scratchBelowBaseW n L u, scratchBelowBaseW n L u + 2 * GB L,
    scratchBelowBaseW n L u + 2 * GB L + n * L, 17, 21, 25, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hLow
    unfold scratchBelowBaseW
    omega
  · -- hSB
    unfold scratchBelowBaseW
    omega
  · -- hBndDisjR
    omega
  · -- hDisjG
    omega
  · -- hBndW
    exact lt_of_le_of_lt hbase4 (pw_pow_lt_width (by norm_num) hW1)
  · -- hRbW
    have h6 : Pw n L ^ 4 + n * L + L ≤ Pw n L ^ 5 := by
      have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
      have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
        calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
          _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
          _ = Pw n L ^ 5 := by ring
      have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
        have h5 : Pw n L ^ 4 = Pw n L ^ 2 * Pw n L ^ 2 := by ring
        nlinarith [hP2, hPpos]
      omega
    have := hbase4
    exact lt_of_le_of_lt (show (scratchBelowBaseW n L u + 2 * GB L) + n * L + L ≤
        Pw n L ^ 5 by omega) (pw_pow_lt_width (by norm_num) hW1)
  · -- hGbW
    have h6 : Pw n L ^ 4 + n * L + L ≤ Pw n L ^ 5 := by
      have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
      have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
        calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
          _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
          _ = Pw n L ^ 5 := by ring
      have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
        have h5 : Pw n L ^ 4 = Pw n L ^ 2 * Pw n L ^ 2 := by ring
        nlinarith [hP2, hPpos]
      omega
    have := hbase4
    exact le_of_lt (lt_of_le_of_lt
      (show (scratchBelowBaseW n L u + 2 * GB L) + n * L + L ≤ Pw n L ^ 5 by omega)
      (pw_pow_lt_width (by norm_num) hW1))
  · -- hCbOut
    exact Or.inl (by unfold scratchBelowBaseW; omega)
  · -- hAcc4Out
    exact Or.inl (by unfold scratchBelowBaseW; omega)
  · -- hAcc8Out
    exact Or.inl (by unfold scratchBelowBaseW; omega)
  · -- hAccW
    have : n * L + 12 ≤ Pw n L ^ 2 := by
      calc n * L + 12 ≤ Pw n L + Pw n L := by have := hF.hnLP; omega
        _ = Pw n L * 2 := by ring
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 2 := by ring
    exact lt_of_le_of_lt this (pw_pow_lt_width (by norm_num) hW1)
  · -- hQOut
    exact Or.inl (by unfold scratchBelowBaseW; omega)
  · -- hQw
    have : 21 + 9 * GQ u ≤ Pw n L ^ 2 := by
      have := hGQ2
      omega
    exact lt_of_le_of_lt this (pw_pow_lt_width (by norm_num) hW1)
  · -- hGBaseOut
    exact Or.inl (by unfold scratchBelowBaseW; omega)
  · -- hGw
    have : 25 + 2 * L ≤ Pw n L ^ 2 := by
      have := h2L2
      omega
    exact lt_of_le_of_lt this (pw_pow_lt_width (by norm_num) hW1)

end AssemblyP1.Noisy5BLGuardRAM27
