import AssemblyP1.Noisy5BLGuardRAM27

/-!
# The width-dependent guard bundle (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

The q37 packet: resolve the fixed-`SB` obstruction of the q33/q25 bundle by
re-parameterising the guard input bundle to the width-dependent scratch base
`SBw n L = Pw n L ^ 2` (`AssemblyP1/Noisy5BLGuardRAM27.lean`) and defining the
resulting bundle at `SBw n L`.  The bundle is **not yet inhabited**: the
inhabitation theorem `exists_guardIn20W` is not finished (the record
assembly at `guardState` exceeds the elaboration budget).

* `GuardInW` is `GuardIn` with every high scratch cell `SB + k` replaced by
  `SBw n L + k`;
* `GuardIn20W` is `GuardInW` plus the `(BND)`-stage scratch cells and the
  address layout of `GuardIn20High` (scratch region below the `(BND)`
  table), again at `SBw n L`;
* `guardState` is an explicit state: a word-addressed memory defined region
  by region (reads, genome, count table, letter accumulators, `(Q)` table,
  genome copy, scratch cells) with registers `0 = n`, `1 = L`;
* `exists_guardIn20W` (**NOT DONE**): for every admissible `n, L`
  (`GateFacts n L u`), every `2 <= L`, every genome read `g` and every family
  of reads `rr`, there should be a state and all bundle parameters satisfying
  `GuardIn20W` and the `(S)`-chain input `SupIn`.  It is not proved here.

The fixed-`SB` obstruction (`GuardIn20High.not_inhabited_at`, q25) is thus
resolved at the level of the arithmetic and the definitions
(`SBw n L + 3 != n L + 4`, `SBw_ne_acc`, q27), not yet by an inhabitation
proof.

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
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width one_lt_pow_width)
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
theorem region_self {b k : ℕ} {f : ℕ → ℕ} {rest : ℕ → ℕ} {i : ℕ} (hi : i < k) :
    region b k f rest (b + i) = f i := by
  unfold region
  rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]

/-- Outside its region the region function returns the rest. -/
theorem region_other {b k : ℕ} {f : ℕ → ℕ} {rest : ℕ → ℕ} {x : ℕ}
    (h : ¬ (b ≤ x ∧ x < b + k)) : region b k f rest x = rest x := by
  unfold region
  rw [ite_eq_right h]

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

/-- The `(Q)` table read at the offset `k` from its base: group `k / 9`,
word `k % 9` of the group (cardinality, four letter sums, four squared letter
sums). -/
def qOff {L n : ℕ} (u : ℕ) (rr : Fin n → DNARead L) (k : ℕ) : ℕ :=
  if _h : k % 9 = 0 then (qGroup n (GQ u) (k / 9)).card
  else if _h2 : k % 9 ≤ 4 then
    groupLetterSum rr (qGroup n (GQ u) (k / 9)) ⟨k % 9 - 1, by omega⟩
  else groupLetterSqSum rr (qGroup n (GQ u) (k / 9)) ⟨k % 9 - 5, by omega⟩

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
            (region qbase (9 * GQ u) (qOff u rr)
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
  rw [regVal_put, ite_eq_right (by decide : ¬ ((0 : Reg) = 1)), regVal_put, ite_eq_left rfl]
  exact encode_exact _ _ hn

theorem guardState_reg_one {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} (hL : L < 2 ^ width n L) :
    regVal (guardState n L u B2 rb gb cb gBase qbase bndBase g rr) 1 = L := by
  unfold guardState
  rw [regVal_put, ite_eq_left rfl]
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

/-- The `(Q)` table base: just above the letter accumulators. -/
def qBaseW (n L : ℕ) : ℕ := n * L + 16

/-- The genome-copy base: just above the `(Q)` table. -/
def gBaseW (n L u : ℕ) : ℕ := n * L + 16 + 9 * GQ u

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

/-- `Pw n L` fits a word (the `a = 1` case of `pw_pow_lt_width`, kept separate
because unifying `Pw ^ 1` with `Pw` is expensive). -/
theorem Pw_lt_width {n L : ℕ} (hW : 1 ≤ W n L) : Pw n L < 2 ^ width n L := by
  have h : Pw n L ^ 1 < 2 ^ width n L :=
    pw_pow_lt_width (n := n) (L := L) (a := 1) (by norm_num) (by omega)
  rwa [pow_one] at h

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
    qBaseW n L + 9 * GQ u ≤ Pw n L ^ 2 := by
  have huP := hF.huP
  have hnLP := hF.hnLP
  have hGQ : GQ u ≤ 6 * Pw n L + 25 := by unfold GQ; nlinarith
  unfold qBaseW
  calc n * L + 16 + 9 * GQ u ≤ Pw n L + 16 + 9 * (6 * Pw n L + 25) := by
        have := Nat.mul_le_mul_left 9 hGQ
        omega
    _ = 55 * Pw n L + 241 := by ring
    _ ≤ Pw n L ^ 2 := by
        have h35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
        have h1 : 55 * Pw n L + 241 ≤ 56 * Pw n L := by omega
        have h2 : 56 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ (by omega)
        have h3 : Pw n L * Pw n L = Pw n L ^ 2 := by ring
        omega

/-- The genome-copy end fits below `Pw^2`. -/
theorem gBaseW_add_le_pw2 {n L u : ℕ} (hF : GateFacts n L u) :
    gBaseW n L u + 2 * L ≤ Pw n L ^ 2 := by
  have huP := hF.huP
  have hLP := hF.hLP
  have hnLP := hF.hnLP
  have hGQ : GQ u ≤ 6 * Pw n L + 25 := by unfold GQ; nlinarith
  unfold gBaseW
  calc n * L + 16 + 9 * GQ u + 2 * L ≤ Pw n L + 16 + 9 * (6 * Pw n L + 25) + 2 * Pw n L := by
        have := Nat.mul_le_mul_left 9 hGQ
        omega
    _ = 57 * Pw n L + 241 := by ring
    _ ≤ Pw n L ^ 2 := by
        have h35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
        have h1 : 57 * Pw n L + 241 ≤ 58 * Pw n L := by omega
        have h2 : 58 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ (by omega)
        have h3 : Pw n L * Pw n L = Pw n L ^ 2 := by ring
        omega


/-- The `(BND)` table end (with the table) fits a word. -/
theorem bndBaseW_lt_width {n L u : ℕ} (hF : GateFacts n L u) :
    bndBaseW n L u + 2 * GB L < 2 ^ width n L :=
  lt_of_le_of_lt (bndBaseW_add_GB_le_pw4 hF) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))

/-- The read region end fits a word. -/
theorem rbW_lt_width {n L u : ℕ} (hF : GateFacts n L u) :
    rbW n L u + n * L + L < 2 ^ width n L :=
  lt_of_le_of_lt (rbW_add_le_pw5 hF) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))

/-- The genome region end fits a word. -/
theorem gbW_lt_width {n L u : ℕ} (hF : GateFacts n L u) :
    gbW n L u + L ≤ 2 ^ width n L :=
  le_of_lt (lt_of_le_of_lt (gbW_add_le_pw5 hF) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega)))

/-- The `(Q)` table end fits a word. -/
theorem qBaseW_lt_width {n L u : ℕ} (hF : GateFacts n L u) :
    qBaseW n L + 9 * GQ u < 2 ^ width n L :=
  lt_of_le_of_lt (qBaseW_add_le_pw2 hF) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))

/-- The genome copy end fits a word. -/
theorem gBaseW_lt_width {n L u : ℕ} (hF : GateFacts n L u) :
    gBaseW n L u + 2 * L < 2 ^ width n L :=
  lt_of_le_of_lt (gBaseW_add_le_pw2 hF) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))


theorem bndBaseW_lt {n L u : ℕ} (hF : GateFacts n L u) :
    bndBaseW n L u < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_add_right (bndBaseW n L u) (2 * GB L)) (bndBaseW_lt_width hF)

theorem rbW_lt {n L u : ℕ} (hF : GateFacts n L u) : rbW n L u < 2 ^ width n L :=
  lt_of_le_of_lt
    (le_trans (Nat.le_add_right (rbW n L u) (n * L))
      (Nat.le_add_right (rbW n L u + n * L) L)) (rbW_lt_width hF)

theorem gbW_lt {n L u : ℕ} (hF : GateFacts n L u) (hL1 : 1 ≤ L) :
    gbW n L u < 2 ^ width n L :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right (by omega : 0 < L)) (gbW_lt_width hF)

theorem qBaseW_lt {n L u : ℕ} (hF : GateFacts n L u) : qBaseW n L < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_add_right (qBaseW n L) (9 * GQ u)) (qBaseW_lt_width hF)

theorem gBaseW_lt {n L u : ℕ} (hF : GateFacts n L u) : gBaseW n L u < 2 ^ width n L :=
  lt_of_le_of_lt (Nat.le_add_right (gBaseW n L u) (2 * L)) (gBaseW_lt_width hF)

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

/-! ## 5. The value lemmas of the regions -/

/-- The read offset of `(i, j)` is inside the read region. -/
theorem read_off_lt {L n : ℕ} (_hL0 : 0 < L) (i : Fin n) (j : Fin L) :
    i.val * L + j.val < n * L := by
  have h1 : i.val * L + j.val < i.val * L + L := by have := j.isLt; omega
  have h2 : i.val * L + L = (i.val + 1) * L := by ring
  have h3 : (i.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L (by have := i.isLt; omega)
  rw [h2] at h1
  exact lt_of_lt_of_le h1 h3

theorem readsVal_read {L n : ℕ} (rr : Fin n → DNARead L) (hL0 : 0 < L)
    (i : Fin n) (j : Fin L) : readsVal rr (i.val * L + j.val) = (rr i j).val := by
  have h : i.val * L + j.val < n * L := read_off_lt hL0 i j
  have h1 : (i.val * L + j.val) % L = j.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have h2 : (i.val * L + j.val) / L = i.val := by
    rw [Nat.mul_comm i.val L, Nat.mul_add_div hL0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  unfold readsVal
  rw [dite_eq_left h]
  simp only [h1, h2]

theorem genomeVal_genome {L : ℕ} (g : DNARead L) (j : Fin L) :
    genomeVal g j.val = (g j).val := by
  unfold genomeVal
  rw [dite_eq_left j.isLt]

theorem cntVal_cnt {L : ℕ} (g : DNARead L) (a : DNA) : cntVal g a.val = readCount g a := by
  unfold cntVal
  rw [dite_eq_left a.isLt]

theorem sumVal_sum {L n : ℕ} (rr : Fin n → DNARead L) (a : DNA) :
    sumVal rr a.val = letterSum rr a := by
  unfold sumVal
  rw [dite_eq_left a.isLt]

theorem sqVal_sq {L n : ℕ} (rr : Fin n → DNARead L) (a : DNA) :
    sqVal rr a.val = letterSqSum rr a := by
  unfold sqVal
  rw [dite_eq_left a.isLt]

theorem gVal_genome {L : ℕ} (g : DNARead L) (j : Fin L) : gVal g j.val = (g j).val := by
  unfold gVal
  rw [dite_eq_left j.isLt]

/-- The `(Q)` table read at a group word: the arithmetic of `k / 9` and `k % 9`
for `k = j * 9 + off`. -/
theorem qOff_of {L n u : ℕ} (rr : Fin n → DNARead L) (j off : ℕ) (hoff : off < 9) :
    qOff u rr (9 * j + off) =
      (if _h : off = 0 then (qGroup n (GQ u) j).card
       else if _h2 : off ≤ 4 then groupLetterSum rr (qGroup n (GQ u) j) ⟨off - 1, by omega⟩
       else groupLetterSqSum rr (qGroup n (GQ u) j) ⟨off - 5, by omega⟩) := by
  have hmod : (9 * j + off) % 9 = off := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hoff]
  have hdiv : (9 * j + off) / 9 = j := by
    rw [Nat.mul_add_div (by norm_num : 0 < 9), Nat.div_eq_of_lt hoff, Nat.add_zero]
  unfold qOff
  simp only [hdiv, hmod]

theorem qOff_card {L n u : ℕ} (rr : Fin n → DNARead L) (j : ℕ) :
    qOff u rr (9 * j + 0) = (qGroup n (GQ u) j).card := by
  rw [qOff_of rr j 0 (by norm_num), dite_eq_left rfl]

theorem qOff_sum {L n u : ℕ} (rr : Fin n → DNARead L) (j : ℕ) (a : DNA) :
    qOff u rr (9 * j + 1 + a.val) = groupLetterSum rr (qGroup n (GQ u) j) a := by
  have hoff : 1 + a.val < 9 := by have := a.isLt; omega
  rw [show 9 * j + 1 + a.val = 9 * j + (1 + a.val) by ring,
    qOff_of rr j (1 + a.val) hoff]
  rw [dite_eq_right (by omega), dite_eq_left (by have := a.isLt; omega)]
  congr 1
  exact Fin.ext (by show 1 + a.val - 1 = a.val; omega)

theorem qOff_sq {L n u : ℕ} (rr : Fin n → DNARead L) (j : ℕ) (a : DNA) :
    qOff u rr (9 * j + 5 + a.val) = groupLetterSqSum rr (qGroup n (GQ u) j) a := by
  have hoff : 5 + a.val < 9 := by have := a.isLt; omega
  rw [show 9 * j + 5 + a.val = 9 * j + (5 + a.val) by ring,
    qOff_of rr j (5 + a.val) hoff]
  rw [dite_eq_right (by omega), dite_eq_right (by have := a.isLt; omega)]
  congr 1
  exact Fin.ext (by show 5 + a.val - 5 = a.val; omega)

/-- The memory at an address inside a region, at the `State.mem` level. -/
theorem mem_guardState {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {x v : ℕ}
    (hx : x < 2 ^ width n L)
    (h : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr x = v) :
    (guardState n L u B2 rb gb cb gBase qbase bndBase g rr).mem (encode (width n L) x) =
      encode (width n L) v := by
  show encode (width n L)
    (guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (encode (width n L) x).val) =
      encode (width n L) v
  rw [encode_exact _ _ hx, h]

/-! ## 6. The bundle of numeric facts of the concrete layout -/

/-- Every numeric fact about the concrete layout that the bundle proof
uses, packaged so that each field can be established in a small context.
The base `SBw n L = Pw n L ^ 2` is above every low region and below the
`(BND)` table. -/
structure LayoutW (n L u : ℕ) : Prop where
  hSB17 : 17 ≤ SBw n L
  hLow : 17 ≤ bndBaseW n L u
  hSB : SBw n L + 32 ≤ bndBaseW n L u
  hBndDisjR : bndBaseW n L u + 2 * GB L ≤ rbW n L u
  hDisjG : rbW n L u + n * L ≤ gbW n L u
  hBndW : bndBaseW n L u + 2 * GB L < 2 ^ width n L
  hRbW : rbW n L u + n * L + L < 2 ^ width n L
  hGbW : gbW n L u + L ≤ 2 ^ width n L
  hCb4 : cbW + 4 ≤ 2 ^ width n L
  hCbW : cbW < 2 ^ width n L
  hQw : qBaseW n L + 9 * GQ u < 2 ^ width n L
  hGw : gBaseW n L u + 2 * L < 2 ^ width n L
  hAccW : n * L + 12 < 2 ^ width n L
  hnL12_SB : n * L + 12 ≤ SBw n L
  hq_SB : qBaseW n L + 9 * GQ u ≤ SBw n L
  hg_SB : gBaseW n L u + L ≤ SBw n L
  hrbSB : SBw n L + 32 ≤ rbW n L u
  hgbSB : SBw n L + 32 ≤ gbW n L u
  hrbW : rbW n L u < 2 ^ width n L
  hgbW : gbW n L u < 2 ^ width n L
  hbndW : bndBaseW n L u < 2 ^ width n L
  hqbW : qBaseW n L < 2 ^ width n L
  hgW : gBaseW n L u < 2 ^ width n L
  hnL4W : n * L + 4 < 2 ^ width n L
  hnL8W : n * L + 8 < 2 ^ width n L
  hu2W : u + 2 < 2 ^ width n L
  h3481W : 3481 * L < 2 ^ width n L
  h59W : 59 * L < 2 ^ width n L
  hbTW : bT L u < 2 ^ width n L
  hbDenW : bDen n L < 2 ^ width n L
  hGBW : GB L < 2 ^ width n L
  huW : u < 2 ^ width n L
  hnW : n < 2 ^ width n L
  hLW : L < 2 ^ width n L
  hNLW : n * L < 2 ^ width n L
  hPwW : Pw n L < 2 ^ width n L
  hPP : Pw n L + Pw n L ≤ Pw n L ^ 2
  hPw2W : Pw n L ^ 2 < 2 ^ width n L

/-- `a <= b` propagates through three additions. -/
theorem le_add3 {a b c d e : ℕ} (h : a ≤ b) : a ≤ b + c + d + e := by
  have h1 : b ≤ b + c := Nat.le_add_right b c
  have h2 : b + c ≤ b + c + d := Nat.le_add_right (b + c) d
  have h3 : b + c + d ≤ b + c + d + e := Nat.le_add_right (b + c + d) e
  exact le_trans h (le_trans h1 (le_trans h2 h3))

set_option maxHeartbeats 800000 in
/-- **The layout facts are all provable** for every admissible `n, L`.
Every field is a monotone combination of the region bounds of §3; the
`< 2^width` fields go through the standalone width lemmas above, which keep
the `Pw`-unification in a small context. -/
theorem layoutW_facts {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L) :
    LayoutW n L u := by
  have hnLP : n * L ≤ Pw n L := hF.hnLP
  have hLP : L ≤ Pw n L := hF.hLP
  have hP2 : 2 ≤ Pw n L := AssemblyP1.Noisy5BLGuardRAM2.lePw_of_pow hF.hW
  have hPpos : 0 < Pw n L := Nat.two_pow_pos (W n L)
  have hP35 : (2 : ℕ) ^ 35 ≤ Pw n L := hF.h235
  have hPP : Pw n L + Pw n L ≤ Pw n L ^ 2 := by
    have h3 : Pw n L + Pw n L = 2 * Pw n L := by ring
    rw [h3]
    calc 2 * Pw n L = Pw n L * 2 := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul_left _ hP2
      _ = Pw n L ^ 2 := by ring
  have hSB17 : 17 ≤ SBw n L := by
    unfold SBw
    calc 17 ≤ 2 ^ 35 := by norm_num
      _ ≤ Pw n L := hP35
      _ ≤ Pw n L ^ 2 := by
          calc Pw n L = Pw n L ^ 1 := (pow_one _).symm
            _ ≤ Pw n L ^ 2 := Nat.pow_le_pow_right hPpos (by norm_num)
  have hL1 : 1 ≤ L := by omega
  have hL2L : L ≤ 2 * L := by
    have h := Nat.le_add_left L L
    rwa [show L + L = 2 * L by ring] at h
  have hq2 := qBaseW_add_le_pw2 hF
  have hg2 := gBaseW_add_le_pw2 hF
  exact
    { hSB17 := hSB17
      hLow := by
        simp only [bndBaseW]
        exact le_add3 (le_trans hSB17 (Nat.le_add_right _ 32))
      hSB := by
        simp only [bndBaseW]
        exact le_add3 le_rfl
      hBndDisjR := by
        rw [rbW]
      hDisjG := by
        rw [gbW]
      hBndW := bndBaseW_lt_width hF
      hRbW := rbW_lt_width hF
      hGbW := gbW_lt_width hF
      hCb4 := by
        rw [show cbW = 17 from rfl]
        exact le_of_lt (lt_pow_width (by norm_num))
      hCbW := by
        rw [show cbW = 17 from rfl]
        exact lt_pow_width (by norm_num)
      hQw := qBaseW_lt_width hF
      hGw := gBaseW_lt_width hF
      hAccW := by
        have h12 : 12 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : n * L + 12 ≤ Pw n L + Pw n L := Nat.add_le_add hnLP h12
        exact lt_of_le_of_lt (le_trans h hPP) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))
      hnL12_SB := by
        rw [SBw]
        have h12 : 12 ≤ Pw n L := le_trans (by norm_num) hP35
        exact le_trans (Nat.add_le_add hnLP h12) hPP
      hq_SB := by
        rw [SBw]
        exact hq2
      hg_SB := by
        rw [SBw]
        exact le_trans (Nat.add_le_add_left hL2L (gBaseW n L u)) hg2
      hrbSB := by
        rw [rbW, bndBaseW]
        exact le_trans (le_add3 le_rfl) (Nat.le_add_right _ _)
      hgbSB := by
        rw [gbW, rbW, bndBaseW]
        exact le_trans (le_trans (le_add3 le_rfl) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      hrbW := rbW_lt hF
      hgbW := gbW_lt hF hL1
      hbndW := bndBaseW_lt hF
      hqbW := qBaseW_lt hF
      hgW := gBaseW_lt hF
      hnL4W := lt_of_le_of_lt (Nat.add_le_add_left (by norm_num : 4 ≤ 12) (n * L)) (by
        have h12 : 12 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : n * L + 12 ≤ Pw n L + Pw n L := Nat.add_le_add hnLP h12
        exact lt_of_le_of_lt (le_trans h hPP) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega)))
      hnL8W := lt_of_le_of_lt (Nat.add_le_add_left (by norm_num : 8 ≤ 12) (n * L)) (by
        have h12 : 12 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : n * L + 12 ≤ Pw n L + Pw n L := Nat.add_le_add hnLP h12
        exact lt_of_le_of_lt (le_trans h hPP) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega)))
      hu2W := by
        have h : u + 2 ≤ Pw n L + Pw n L := Nat.add_le_add hF.huP hP2
        exact lt_of_le_of_lt (le_trans h hPP) (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))
      h3481W := by
        have h3481 : 3481 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : 3481 * L ≤ Pw n L * Pw n L := Nat.mul_le_mul h3481 hLP
        rw [show Pw n L * Pw n L = Pw n L ^ 2 by ring] at h
        exact lt_of_le_of_lt h (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))
      h59W := by
        have h59 : 59 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : 59 * L ≤ Pw n L * Pw n L := Nat.mul_le_mul h59 hLP
        rw [show Pw n L * Pw n L = Pw n L ^ 2 by ring] at h
        exact lt_of_le_of_lt h (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))
      hbTW := by
        have hclog : AssemblyP1.Noisy5BLGuardPsi.ceilLog2 (16 * L) ≤ 16 * L :=
          Nat.clog_le_of_le_pow (le_two_pow (16 * L))
        have hclogPw : AssemblyP1.Noisy5BLGuardPsi.ceilLog2 (16 * L) ≤ 16 * Pw n L :=
          le_trans hclog (Nat.mul_le_mul_left 16 hLP)
        have hsum : u + 4 + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 (16 * L) ≤
            Pw n L + 4 + 16 * Pw n L :=
          Nat.add_le_add (Nat.add_le_add hF.huP le_rfl) hclogPw
        have h64 := Nat.mul_le_mul_left 64 hsum
        have h2 : 64 * (Pw n L + 4 + 16 * Pw n L) = 1088 * Pw n L + 256 := by ring
        have h1088 : 1088 * Pw n L + 256 ≤ 1089 * Pw n L := by omega
        have h1089 : 1089 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ (by omega)
        unfold bT
        calc 64 * (u + 4 + AssemblyP1.Noisy5BLGuardPsi.ceilLog2 (16 * L))
            ≤ 64 * (Pw n L + 4 + 16 * Pw n L) := h64
          _ = 1088 * Pw n L + 256 := h2
          _ ≤ Pw n L * Pw n L := le_trans h1088 h1089
          _ = Pw n L ^ 2 := by ring
          _ < 2 ^ width n L := pw_pow_lt_width (by norm_num) (by have := hF.hW; omega)
      hbDenW := by
        have h3136 : 3136 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : 3136 * n * L ≤ Pw n L * Pw n L := by
          calc 3136 * n * L = 3136 * (n * L) := by ring
            _ ≤ Pw n L * Pw n L := Nat.mul_le_mul h3136 hnLP
        unfold bDen
        rw [show Pw n L * Pw n L = Pw n L ^ 2 by ring] at h
        exact lt_of_le_of_lt h (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))
      hGBW := by
        have h16 : 16 ≤ Pw n L := le_trans (by norm_num) hP35
        have h : 16 * (L - 1) ≤ Pw n L * Pw n L :=
          calc 16 * (L - 1) ≤ 16 * L := Nat.mul_le_mul_left 16 (Nat.sub_le L 1)
            _ ≤ Pw n L * Pw n L := Nat.mul_le_mul h16 hLP
        unfold GB
        rw [show Pw n L * Pw n L = Pw n L ^ 2 by ring] at h
        exact lt_of_le_of_lt h (pw_pow_lt_width (by norm_num) (by have := hF.hW; omega))
      huW := lt_of_le_of_lt hF.huP (Pw_lt_width (by have := hF.hW; omega))
      hnW := lt_of_le_of_lt hF.hnP (Pw_lt_width (by have := hF.hW; omega))
      hLW := lt_of_le_of_lt hF.hLP (Pw_lt_width (by have := hF.hW; omega))
      hNLW := lt_of_le_of_lt hF.hnLP (Pw_lt_width (by have := hF.hW; omega))
      hPwW := Pw_lt_width (by have := hF.hW; omega)
      hPP := hPP
      hPw2W := pw_pow_lt_width (by norm_num) (by have := hF.hW; omega) }


/-! ## 7. Memory value bounds -/

/-- A region whose values and rest fit also fits. -/
theorem region_lt {n L b k : ℕ} {f rest : ℕ → ℕ}
    (hf : ∀ i, i < k → f i < 2 ^ width n L) (hrest : ∀ x, rest x < 2 ^ width n L) :
    ∀ x, region b k f rest x < 2 ^ width n L := by
  intro x
  unfold region
  split_ifs with h
  · exact hf _ (by omega)
  · exact hrest x

/-- A DNA letter fits a word. -/
theorem dna_lt {n L : ℕ} (d : DNA) : d.val < 2 ^ width n L :=
  lt_pow_width (by have := d.isLt; omega)

theorem readsVal_lt {L n : ℕ} (rr : Fin n → DNARead L) (x : ℕ) :
    readsVal rr x < 2 ^ width n L := by
  unfold readsVal
  split_ifs with h
  · exact dna_lt _
  · exact lt_pow_width (by norm_num)

theorem genomeVal_lt {L n : ℕ} (g : DNARead L) (x : ℕ) : genomeVal g x < 2 ^ width n L := by
  unfold genomeVal
  split_ifs with h
  · exact dna_lt _
  · exact lt_pow_width (by norm_num)

theorem gVal_lt {L n : ℕ} (g : DNARead L) (x : ℕ) : gVal g x < 2 ^ width n L := by
  unfold gVal
  split_ifs with h
  · exact dna_lt _
  · exact lt_pow_width (by norm_num)

/-! ## 8. The regions of `guardMem` at their addresses -/

theorem guardMem_reads {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {i : ℕ} (hi : i < n * L) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (rb + i) = readsVal rr i := by
  unfold guardMem
  rw [region_self (hi := hi)]

theorem guardMem_genome {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {j : ℕ} (hj : j < L) (h1 : rb + n * L ≤ gb) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (gb + j) = genomeVal g j := by
  unfold guardMem
  rw [region_other (by omega), region_self (hi := hj)]

theorem guardMem_cnt {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {a : ℕ} (ha : a < 4) (h1 : cb + 4 ≤ rb) (h2 : cb + 4 ≤ gb) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (cb + a) = cntVal g a := by
  unfold guardMem
  rw [region_other (by omega), region_other (by omega), region_self (hi := ha)]

theorem guardMem_sum {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {a : ℕ} (ha : a < 4)
    (h1 : n * L + 12 ≤ rb) (h2 : n * L + 12 ≤ gb) (h3 : cb + 4 ≤ n * L + 4) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (n * L + 4 + a) = sumVal rr a := by
  unfold guardMem
  rw [region_other (by omega), region_other (by omega), region_other (by omega),
    region_self (hi := ha)]

theorem guardMem_sq {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {a : ℕ} (ha : a < 4)
    (h1 : n * L + 12 ≤ rb) (h2 : n * L + 12 ≤ gb) (h3 : cb + 4 ≤ n * L + 8) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (n * L + 8 + a) = sqVal rr a := by
  unfold guardMem
  rw [region_other (by omega), region_other (by omega), region_other (by omega),
    region_other (by omega), region_self (hi := ha)]

theorem guardMem_q {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {j off : ℕ} (hj : j < GQ u) (hoff : off < 9)
    (h1 : qbase + 9 * GQ u ≤ rb) (h2 : qbase + 9 * GQ u ≤ gb)
    (h3 : n * L + 12 ≤ qbase) (_h4 : qbase + 9 * GQ u ≤ gBase) (h5 : cb + 4 ≤ qbase) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (qbase + (9 * j + off)) =
      qOff u rr (9 * j + off) := by
  unfold guardMem
  rw [region_other (by omega), region_other (by omega), region_other (by omega),
    region_other (by omega), region_other (by omega), region_self (hi := by omega)]

theorem guardMem_g {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {j : ℕ} (hj : j < L)
    (h1 : n * L + 12 ≤ gBase) (h2 : gBase + L ≤ rb) (h3 : gBase + L ≤ gb)
    (h4 : cb + 4 ≤ gBase) (h5 : qbase + 9 * GQ u ≤ gBase) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr (gBase + j) = gVal g j := by
  unfold guardMem
  rw [region_other (by omega), region_other (by omega), region_other (by omega),
    region_other (by omega), region_other (by omega), region_other (by omega),
    region_self (hi := hj)]

theorem guardMem_scratch {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {x : ℕ}
    (h1 : x < rb) (h2 : x < gb)
    (h3 : x < cb ∨ cb + 4 ≤ x)
    (h4 : x < n * L + 4 ∨ n * L + 12 ≤ x)
    (h5 : x < qbase ∨ qbase + 9 * GQ u ≤ x)
    (h6 : x < gBase ∨ gBase + L ≤ x) :
    guardMem n L u B2 rb gb cb gBase qbase bndBase g rr x =
      scratchVal n L u B2 rb gb cb gBase qbase bndBase x := by
  unfold guardMem
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;>
    rcases h6 with h6 | h6 <;>
    rw [region_other (by omega), region_other (by omega), region_other (by omega),
      region_other (by omega), region_other (by omega), region_other (by omega),
      region_other (by omega)]

/-! ## 9. Address fits with small contexts -/

theorem reads_fit {n L rb i : ℕ} (hRbW : rb + n * L + L < 2 ^ width n L) (hi : i < n * L) :
    rb + i < 2 ^ width n L := by omega

theorem genome_fit {n L gb j : ℕ} (hGbW : gb + L ≤ 2 ^ width n L) (hj : j < L) :
    gb + j < 2 ^ width n L := by omega

theorem cnt_fit {n L cb a : ℕ} (hCb4 : cb + 4 ≤ 2 ^ width n L) (ha : a < 4) :
    cb + a < 2 ^ width n L := by omega

theorem acc_fit {n L a : ℕ} (hAccW : n * L + 12 < 2 ^ width n L) (ha : a < 4) :
    n * L + 4 + a < 2 ^ width n L := by omega

theorem acc_fit2 {n L a : ℕ} (hAccW : n * L + 12 < 2 ^ width n L) (ha : a < 4) :
    n * L + 8 + a < 2 ^ width n L := by omega

theorem qtab_fit {n L qbase G j off : ℕ} (hQw : qbase + 9 * G < 2 ^ width n L)
    (hj : j < G) (hoff : off < 9) : qbase + 9 * j + off < 2 ^ width n L := by omega

theorem gmem_fit {n L gBase j : ℕ} (hGw : gBase + 2 * L < 2 ^ width n L) (hj : j < L) :
    gBase + j < 2 ^ width n L := by omega

theorem one_add_lt_nine (a : DNA) : 1 + a.val < 9 := by have := a.isLt; omega

theorem five_add_lt_nine (a : DNA) : 5 + a.val < 9 := by have := a.isLt; omega

end AssemblyP1.Noisy5BLGuardRAM30
