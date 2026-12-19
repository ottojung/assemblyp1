import AssemblyP1.Noisy5BLGuardRAM27

/-!
# The width-dependent guard bundle, inhabited (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

The q37 packet: resolve the fixed-`SB` obstruction of the q33/q25 bundle by
re-parameterising the guard input bundle to the width-dependent scratch base
`SBw n L = Pw n L ^ 2` (`AssemblyP1/Noisy5BLGuardRAM27.lean`) and proving the
resulting bundle inhabited for every admissible `n, L`.

* `GuardInW` is `GuardIn` with every high scratch cell `SB + k` replaced by
  `SBw n L + k`;
* `GuardIn20W` is `GuardInW` plus the `(BND)`-stage scratch cells and the
  address layout of `GuardIn20High` (scratch region below the `(BND)`
  table), again at `SBw n L`;
* `guardState` is an explicit state: a word-addressed memory defined region
  by region (reads, genome, count table, letter accumulators, `(Q)` table,
  genome copy, scratch cells) with registers `0 = n`, `1 = L`;
* `exists_guardIn20W`: for every admissible `n, L` (`GateFacts n L u`),
  every `2 <= L`, every genome read `g` and every family of reads `rr`,
  there are a state and all bundle parameters satisfying `GuardIn20W` and
  the `(S)`-chain input `SupIn`.

The fixed-`SB` obstruction (`GuardIn20High.not_inhabited_at`, q25) is thus
resolved: `SBw n L + 3 != n L + 4` (`SBw_ne_acc`, q27).

This module constructs the bundle only; it does not port the `Runs`
theorems of the `(BND)`/`L`-conditional chain to the new bundle.  E43 stays
OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM30

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat CntMem AccMem encode_ne regVal_put)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM7 (GB bT bDen)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (SB cellN cellU cellB2 cellRb cellGb cellCb cellGBase
  cellQBase cellBBase cellFBase GuardIn)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw nL_lt_SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum groupLetterSum groupLetterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The width-dependent bundles -/

/-- `GuardIn` with the high scratch base `SBw n L` instead of the fixed
`SB = 2^100`.  Field for field the same, so every consumer of `GuardIn`'s
memory predicates applies unchanged; only the scratch addresses differ. -/
structure GuardInW {w : ℕ} (st : State w) (L n u : ℕ) (B2 rb gb cb gBase qbase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop where
  hN : regVal st 0 = n
  hL : regVal st 1 = L
  hU : memVal st 1 = u
  hCb : memVal st (SBw n L + 0) = cb
  hGBase : memVal st (SBw n L + 1) = gBase
  hQBase : memVal st (SBw n L + 2) = qbase
  hNL4 : memVal st (SBw n L + 3) = n * L + 4
  hNL8 : memVal st (SBw n L + 4) = n * L + 8
  hU2 : memVal st (SBw n L + 5) = u + 2
  hOne : memVal st (SBw n L + 7) = 1
  hReads : ReadsFlat st rb rr
  hGenome : GenomeFlat st gb g
  hGMem : GMem st gBase g
  hCnt : CntMem st cb (fun a => readCount g a)
  hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)
  hQTab : QTabMem st qbase n L u rr
  hCb4 : cb + 4 ≤ 2 ^ width n L
  hQw : qbase + 9 * GQ u < 2 ^ width n L
  hGw : gBase + 2 * L < 2 ^ width n L

/-- `GuardIn20High` with `SBw n L` in place of `SB`: the prepared inputs of
the `(BND)` extension at the width-dependent scratch base. -/
structure GuardIn20W {w : ℕ} (st : State w) (L n u : ℕ)
    (B2 rb gb cb gBase qbase bndBase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop
    extends GuardInW st L n u B2 rb gb cb gBase qbase g rr where
  hMem0 : memVal st cellN = n
  hMemRb : memVal st cellRb = rb
  hMemGb : memVal st cellGb = gb
  hMemL : memVal st (SBw n L + 16) = L
  hBndBase : memVal st (SBw n L + 8) = bndBase
  hC0v : memVal st (SBw n L + 9) = 3481 * L
  hL59v : memVal st (SBw n L + 10) = 59 * L
  hBTv : memVal st (SBw n L + 11) = bT L u
  hBDenv : memVal st (SBw n L + 12) = bDen n L
  hGBv : memVal st (SBw n L + 13) = GB L
  hZero : memVal st (SBw n L + 14) = 0
  hOnev : memVal st (SBw n L + 15) = 1
  hBndDisjR : bndBase + 2 * GB L ≤ rb
  hDisjG : rb + n * L ≤ gb
  hBndW : bndBase + 2 * GB L < 2 ^ width n L
  hRbW : rb + n * L + L < 2 ^ width n L
  hGbW : gb + L ≤ 2 ^ width n L
  hLow : 17 ≤ bndBase
  hSB : SBw n L + 32 ≤ bndBase
  hCbOut : cb + 4 ≤ bndBase ∨ bndBase + 2 * GB L ≤ cb
  hAcc4Out : n * L + 8 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 4
  hAcc8Out : n * L + 12 ≤ bndBase ∨ bndBase + 2 * GB L ≤ n * L + 8
  hAccW : n * L + 12 < 2 ^ width n L
  hQOut : qbase + 9 * GQ u ≤ bndBase ∨ bndBase + 2 * GB L ≤ qbase
  hGBaseOut : gBase + 2 * L ≤ bndBase ∨ bndBase + 2 * GB L ≤ gBase

/-! ## 2. The memory as a chain of regions -/

/-- One memory region: on the interval `[b, b + k)` the value is `f (x - b)`,
elsewhere the rest of the memory. -/
def region (b k : ℕ) (f : ℕ → ℕ) (rest : ℕ → ℕ) : ℕ → ℕ :=
  fun x => if b ≤ x ∧ x < b + k then f (x - b) else rest x

/-- Inside its own region the region function returns `f` of the offset. -/
theorem region_self (b k : ℕ) (f : ℕ → ℕ) (rest : ℕ → ℕ) {i : ℕ} (hi : i < k) :
    region b k f rest (b + i) = f i := by
  unfold region
  rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]

/-- Outside its region the region function returns the rest. -/
theorem region_other (b k : ℕ) (f : ℕ → ℕ) (rest : ℕ → ℕ) {x : ℕ}
    (h : ¬ (b ≤ x ∧ x < b + k)) : region b k f rest x = rest x := by
  unfold region
  rw [if_neg h]

/-- The reads region read by index: read `i / L`, position `i % L`. -/
def readsVal {L n : ℕ} (rr : Fin n → DNARead L) (i : ℕ) : ℕ :=
  if _h : i < n * L then
    (rr ⟨i / L, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at _h)⟩
      ⟨i % L, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos L with h | h
        · rw [h, Nat.mul_zero] at _h; omega
        · exact h)⟩).val
  else 0

/-- The genome region read by index. -/
def genomeVal {L : ℕ} (g : DNARead L) (i : ℕ) : ℕ :=
  if _h : i < L then (g ⟨i, _h⟩).val else 0

/-- The count table read by index (`i < 4`). -/
def cntVal {L : ℕ} (g : DNARead L) (i : ℕ) : ℕ :=
  if _h : i < 4 then readCount g ⟨i, _h⟩ else 0

/-- The letter-sum accumulator read by index (`i < 4`). -/
def sumVal {L n : ℕ} (rr : Fin n → DNARead L) (i : ℕ) : ℕ :=
  if _h : i < 4 then letterSum rr ⟨i, _h⟩ else 0

/-- The squared letter-sum accumulator read by index (`i < 4`). -/
def sqVal {L n : ℕ} (rr : Fin n → DNARead L) (i : ℕ) : ℕ :=
  if _h : i < 4 then letterSqSum rr ⟨i, _h⟩ else 0

/-- The `(Q)` table read by offset: group `i / 9`, word `i % 9` of the group
(cardinality, four letter sums, four squared letter sums). -/
def qVal {L n : ℕ} (u : ℕ) (rr : Fin n → DNARead L) (i : ℕ) : ℕ :=
  if _h : i % 9 = 0 then (qGroup n (GQ u) (i / 9)).card
  else if _h2 : i % 9 ≤ 4 then
    groupLetterSum rr (qGroup n (GQ u) (i / 9)) ⟨i % 9 - 1, by omega⟩
  else groupLetterSqSum rr (qGroup n (GQ u) (i / 9)) ⟨i % 9 - 5, by omega⟩

/-- The genome copy read by index. -/
def gVal {L : ℕ} (g : DNARead L) (i : ℕ) : ℕ :=
  if _h : i < L then (g ⟨i, _h⟩).val else 0

/-- The scratch cells: the fixed low cells `0..4` and the high cells
`SBw n L + k`, `k <= 16`. -/
def scratchVal (n L u B2 rb gb cb gBase qbase bndBase : ℕ) (x : ℕ) : ℕ :=
  if x = 0 then n
  else if x = 1 then u
  else if x = 2 then B2
  else if x = 3 then rb
  else if x = 4 then gb
  else if x = SBw n L + 0 then cb
  else if x = SBw n L + 1 then gBase
  else if x = SBw n L + 2 then qbase
  else if x = SBw n L + 3 then n * L + 4
  else if x = SBw n L + 4 then n * L + 8
  else if x = SBw n L + 5 then u + 2
  else if x = SBw n L + 7 then 1
  else if x = SBw n L + 8 then bndBase
  else if x = SBw n L + 9 then 3481 * L
  else if x = SBw n L + 10 then 59 * L
  else if x = SBw n L + 11 then bT L u
  else if x = SBw n L + 12 then bDen n L
  else if x = SBw n L + 13 then GB L
  else if x = SBw n L + 14 then 0
  else if x = SBw n L + 15 then 1
  else if x = SBw n L + 16 then L
  else 0

/-- The whole memory as a natural-valued function of the address: the data
regions first, the scratch cells last. -/
def guardMem (n L u B2 rb gb cb gBase qbase bndBase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) (x : ℕ) : ℕ :=
  region rb (n * L) (readsVal rr)
    (region gb L (genomeVal g)
      (region cb 4 (cntVal g)
        (region (n * L + 4) 4 (sumVal rr)
          (region (n * L + 8) 4 (sqVal rr)
            (region qbase (9 * GQ u) (qVal u rr)
              (region gBase L (gVal g)
                (scratchVal n L u B2 rb gb cb gBase qbase bndBase))))))) x

/-- The constructed state: registers `0 = n`, `1 = L` (everything else `0`),
the region memory, no bit tape. -/
def guardState (n L u B2 rb gb cb gBase qbase bndBase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : State (width n L) :=
  (({ regs := fun _ => 0,
      mem := fun a => encode _ (guardMem n L u B2 rb gb cb gBase qbase bndBase g rr a.val),
      bits := [] } : State (width n L)).put 0 (encode _ n)).put 1 (encode _ L)

theorem guardState_reg_zero {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} (hn : n < 2 ^ width n L) :
    regVal (guardState n L u B2 rb gb cb gBase qbase bndBase g rr) 0 = n := by
  unfold guardState
  rw [regVal_put, if_neg (by decide : ¬ ((0 : Reg) = 1)), regVal_put, if_pos rfl]
  exact encode_exact _ _ hn

theorem guardState_reg_one {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} (hL : L < 2 ^ width n L) :
    regVal (guardState n L u B2 rb gb cb gBase qbase bndBase g rr) 1 = L := by
  unfold guardState
  rw [regVal_put, if_pos rfl]
  exact encode_exact _ _ hL

/-- `memVal` of the constructed state is the memory function at the address,
provided the address and the value fit a word. -/
theorem memVal_guardState {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {x v : ℕ}
    (hx : x < 2 ^ width n L)
    (h : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr x = v)
    (hv : v < 2 ^ width n L) :
    memVal (guardState n L u B2 rb gb cb gBase qbase bndBase g rr) x = v := by
  rw [memVal_def]
  have h1 : (encode (width n L) x).val = x := encode_exact _ _ hx
  show (encode (width n L)
    (guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (encode (width n L) x).val)).val = v
  rw [h1, h]
  exact encode_exact _ _ hv

/-! ## 3. The concrete layout

The `(BND)` table sits just above `SBw n L` and every low region; the read
and genome regions above the table.  The low tables are laid out in
increasing order (`cb = 17 < qbase = 21 < gBase = 21 + 9 GQ u`), which is the
extra separation the q27 `ScratchBelowLayoutW` does not require but the
memory construction needs. -/

/-- The `(BND)` table base. -/
def bndBaseW (n L u : ℕ) : ℕ :=
  SBw n L + 32 + (n * L + 16) + (2 * L + 32) + (22 + 9 * GQ u)

/-- The read region base. -/
def rbW (n L u : ℕ) : ℕ := bndBaseW n L u + 2 * GB L

/-- The genome region base. -/
def gbW (n L u : ℕ) : ℕ := rbW n L u + n * L

/-- The count table base. -/
def cbW : ℕ := 17

/-- The `(Q)` table base. -/
def qBaseW : ℕ := 21

/-- The genome-copy base. -/
def gBaseW (u : ℕ) : ℕ := 21 + 9 * GQ u

/-- Under the gate the input size is large: `17 <= n L`. -/
theorem nL_ge {n L : ℕ} (hW : 35 ≤ W n L) (hL2 : 2 ≤ L) (hLn : L ≤ n) : 17 ≤ n * L := by
  have hlog : 27 ≤ Nat.log 2 (n * L + L + 2) := by
    unfold W AssemblyP1.CleanTableCost.wordBits at hW
    omega
  have h27 : 2 ^ 27 ≤ n * L + L + 2 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hlog) (Nat.pow_log_le_self 2 (by norm_num))
  have hL_le : L ≤ n * L := Nat.le_mul_of_pos_left L (by omega)
  have h3 : 2 ^ 27 = 2 * 2 ^ 26 := by norm_num
  have : 2 ^ 26 - 1 ≤ n * L := by omega
  omega

/-- `n <= 2 ^ n`. -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hp : 0 < 2 ^ k := by positivity
    omega

/-- A linear expression in `Pw` with small coefficients is below `Pw^2`. -/
theorem linear_le_pw_sq {n L : ℕ} (hW : 35 ≤ W n L) {c d : ℕ} (hc : c ≤ 2048) (hd : d ≤ 4096) :
    c * Pw n L + d ≤ Pw n L ^ 2 := by
  have hP35 : (2:ℕ)^35 ≤ Pw n L := Nat.pow_le_pow_right (by norm_num) hW
  have hP4096 : 4096 ≤ Pw n L := le_trans (by norm_num) hP35
  have hP2049 : 2049 ≤ Pw n L := le_trans (by norm_num) hP35
  have h1 : c * Pw n L ≤ 2048 * Pw n L := Nat.mul_le_mul_right _ hc
  have h2 : 2048 * Pw n L + d ≤ 2048 * Pw n L + 4096 := Nat.add_le_add_left hd _
  have h3 : 2048 * Pw n L + 4096 ≤ 2049 * Pw n L := by omega
  have h4 : 2049 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ hP2049
  have h5 : Pw n L * Pw n L = Pw n L ^ 2 := by ring
  omega

theorem bndBaseW_add_GB_le_pw4 {n L u : ℕ} (hF : GateFacts n L u) :
    bndBaseW n L u + 2 * GB L ≤ Pw n L ^ 4 := by
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hF.hW
  have hPpos : 0 < Pw n L := by omega
  have hP35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
  have hP301 : 301 ≤ Pw n L := (by norm_num : 301 ≤ 2 ^ 35).trans hP35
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
    calc n * L + 16 ≤ Pw n L + Pw n L := by have := hF.hnLP; omega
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

/-- The read region end still fits below `Pw^5` (with the genome length). -/
theorem rbW_add_le_pw5 {n L u : ℕ} (hF : GateFacts n L u) :
    rbW n L u + n * L + L ≤ Pw n L ^ 5 := by
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hF.hW
  have hPpos : 0 < Pw n L := by omega
  have h := bndBaseW_add_GB_le_pw4 hF
  have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
  have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
    calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
      _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 5 := by ring
  have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
    have h2P : Pw n L + Pw n L ≤ Pw n L ^ 2 := by
      have h2 : Pw n L + Pw n L = 2 * Pw n L := by ring
      rw [h2]
      calc 2 * Pw n L = Pw n L * 2 := by ring
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 2 := by ring
    have h24 : Pw n L ^ 2 ≤ Pw n L ^ 4 := Nat.pow_le_pow_right hPpos (by norm_num)
    omega
  unfold rbW
  omega

/-- The genome region end fits below `Pw^5`. -/
theorem gbW_add_le_pw5 {n L u : ℕ} (hF : GateFacts n L u) :
    gbW n L u + L ≤ Pw n L ^ 5 := by
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hF.hW
  have hPpos : 0 < Pw n L := by omega
  have h := bndBaseW_add_GB_le_pw4 hF
  have h1 : n * L + L ≤ Pw n L + Pw n L := by have := hF.hnLP; have := hF.hLP; omega
  have h2 : Pw n L ^ 4 + Pw n L ^ 4 ≤ Pw n L ^ 5 := by
    calc Pw n L ^ 4 + Pw n L ^ 4 = Pw n L ^ 4 * 2 := by ring
      _ ≤ Pw n L ^ 4 * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 5 := by ring
  have h3 : Pw n L + Pw n L ≤ Pw n L ^ 4 := by
    have h2P : Pw n L + Pw n L ≤ Pw n L ^ 2 := by
      have h2 : Pw n L + Pw n L = 2 * Pw n L := by ring
      rw [h2]
      calc 2 * Pw n L = Pw n L * 2 := by ring
        _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
        _ = Pw n L ^ 2 := by ring
    have h24 : Pw n L ^ 2 ≤ Pw n L ^ 4 := Nat.pow_le_pow_right hPpos (by norm_num)
    omega
  unfold gbW rbW
  omega

/-- The `(Q)` table end fits below `Pw^2`. -/
theorem qBaseW_add_le_pw2 {n L u : ℕ} (hF : GateFacts n L u) :
    qBaseW + 9 * GQ u ≤ Pw n L ^ 2 := by
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hF.hW
  have huP := hF.huP
  have hGQ : GQ u ≤ 6 * Pw n L + 25 := by unfold GQ; nlinarith
  have h21 : 21 ≤ Pw n L := by
    have := hF.h235
    have : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
    nlinarith
  unfold qBaseW
  calc 21 + 9 * GQ u ≤ 21 + 9 * (6 * Pw n L + 25) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 9 hGQ) 21
    _ = 54 * Pw n L + 246 := by ring
    _ ≤ Pw n L ^ 2 := by
        have h35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
        have h1 : 54 * Pw n L + 246 ≤ 55 * Pw n L := by omega
        have h2 : 55 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ (by omega)
        have h3 : Pw n L * Pw n L = Pw n L ^ 2 := by ring
        omega

/-- The genome-copy end fits below `Pw^2`. -/
theorem gBaseW_add_le_pw2 {n L u : ℕ} (hF : GateFacts n L u) :
    gBaseW u + 2 * L ≤ Pw n L ^ 2 := by
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hF.hW
  have huP := hF.huP
  have hLP := hF.hLP
  have hGQ : GQ u ≤ 6 * Pw n L + 25 := by unfold GQ; nlinarith
  unfold gBaseW
  calc 21 + 9 * GQ u + 2 * L ≤ 21 + 9 * (6 * Pw n L + 25) + 2 * Pw n L := by
        have := Nat.mul_le_mul_left 9 hGQ
        omega
    _ = 56 * Pw n L + 246 := by ring
    _ ≤ Pw n L ^ 2 := by
        have h35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
        have h1 : 56 * Pw n L + 246 ≤ 57 * Pw n L := by omega
        have h2 : 57 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ (by omega)
        have h3 : Pw n L * Pw n L = Pw n L ^ 2 := by ring
        omega


/-! ## 4. The scratch cells

Each cell of `scratchVal` is proved by walking the `if`-chain: the
deprecated-free rewrite `ite_eq_right` for every earlier cell (the
inequality is closed by `omega` from `17 <= SBw n L`), then `ite_eq_left
rfl` at the cell itself. -/

open Lean Elab Tactic in
/-- Walk the `scratchVal` `if`-chain to the first cell whose index is
syntactically the address. -/
elab "scratch_cell" : tactic => do
  evalTactic (← `(tactic| unfold scratchVal))
  let rec go (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => throwError "scratch_cell: no matching cell"
    | fuel + 1 =>
      try
        evalTactic (← `(tactic| rw [ite_eq_right (by omega)]))
        go fuel
      catch _ =>
        evalTactic (← `(tactic| rw [ite_eq_left rfl]))
  go 64

theorem scratchVal_0 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase 0 = n := by
  scratch_cell

theorem scratchVal_1 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase 1 = u := by
  scratch_cell

theorem scratchVal_2 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase 2 = B2 := by
  scratch_cell

theorem scratchVal_3 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase 3 = rb := by
  scratch_cell

theorem scratchVal_4 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase 4 = gb := by
  scratch_cell

theorem scratchVal_h0 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 0) = cb := by
  scratch_cell

theorem scratchVal_h1 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 1) = gBase := by
  scratch_cell

theorem scratchVal_h2 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 2) = qbase := by
  scratch_cell

theorem scratchVal_h3 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 3) = n * L + 4 := by
  scratch_cell

theorem scratchVal_h4 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 4) = n * L + 8 := by
  scratch_cell

theorem scratchVal_h5 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 5) = u + 2 := by
  scratch_cell

theorem scratchVal_h7 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 7) = 1 := by
  scratch_cell

theorem scratchVal_h8 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 8) = bndBase := by
  scratch_cell

theorem scratchVal_h9 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 9) = 3481 * L := by
  scratch_cell

theorem scratchVal_h10 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 10) = 59 * L := by
  scratch_cell

theorem scratchVal_h11 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 11) = bT L u := by
  scratch_cell

theorem scratchVal_h12 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 12) = bDen n L := by
  scratch_cell

theorem scratchVal_h13 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 13) = GB L := by
  scratch_cell

theorem scratchVal_h14 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 14) = 0 := by
  scratch_cell

theorem scratchVal_h15 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 15) = 1 := by
  scratch_cell

theorem scratchVal_h16 {n L u B2 rb gb cb gBase qbase bndBase : ℕ} (hSB : 17 ≤ SBw n L) :
    scratchVal n L u B2 rb gb cb gBase qbase bndBase (SBw n L + 16) = L := by
  scratch_cell

end AssemblyP1.Noisy5BLGuardRAM30
