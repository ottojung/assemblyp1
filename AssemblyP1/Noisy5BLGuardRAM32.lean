import AssemblyP1.Noisy5BLGuardRAM30

/-!
# Inhabiting the width-dependent guard bundle (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

The q38 packet: assemble `GuardIn20W` and `SupIn` at `guardState` and prove
`exists_guardIn20W`, the inhabitation theorem the q37 review confirmed is an
elaboration limit rather than a missing ingredient.

Every field is proved as its own small theorem at the concrete layout of
`AssemblyP1/Noisy5BLGuardRAM30.lean` (`rb = rbW`, `gb = gbW`, `cb = cbW`,
`gBase = gBaseW`, `qbase = qBaseW`, `bndBase = bndBaseW`), taking the layout
facts as the bundled hypothesis `LayoutW n L u` (obtained once, from
`layoutW_facts`).  The record literals only refer to the proved lemmas, which
is what keeps the elaboration of the 44-field record within budget; no proof
unfolds `Pw = 2^W` and no global heartbeat limit is raised.

* the 21 high scratch cells `SBw + k` (`k <= 16`, `k != 6`) and the five low
  cells `0..4` are `memVal` lemmas;
* the six data regions (reads, genome, genome copy, count table, letter
  accumulators, `(Q)` table) are the `ReadsFlat`/`GenomeFlat`/`GMem`/
  `CntMem`/`AccMem`/`QTabMem` fields;
* `guardInW_at`, `guardIn20W_at` and `supIn_at` assemble the three bundles at
  `guardState`;
* `exists_guardIn20W` bundles them: for every admissible `n, L`
  (`GateFacts n L u`), every `2 <= L`, every `B2` that fits a word, every
  genome read `g` and every family of reads `rr`, some state and all bundle
  parameters satisfy `GuardIn20W` and the `(S)`-chain input `SupIn`.

This module does not port the `Runs` theorems of the `(BND)`/`L`-conditional
chain from `SB` to `SBw`; the existing `e43_runs` is still stated over the
fixed-`SB` bundle.  E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM32

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat CntMem AccMem encode_ne regVal_put)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM7 (GB bT bDen)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn memVal memVal_def lt_pow_width one_lt_pow_width sL)
open AssemblyP1.Noisy5BLGuardRAM19 (SB cellN cellU cellB2 cellRb cellGb cellCb cellGBase
  cellQBase cellBBase cellFBase GuardIn)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw nL_lt_SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw pw_pow_lt_width letterSum_le
  letterSqSum_le groupLetterSum_le groupLetterSqSum_le)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup)
open AssemblyP1.Noisy5BLGuardQ5 (qGroup_card)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum groupLetterSum groupLetterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.CleanScoreWidth (W)
open AssemblyP1.ResearchQuestions (DNA DNARead)
open AssemblyP1.Noisy5BLGuardRAM30

/-! ## 1. Generic arithmetic helpers (no layout term in the context) -/

/-- `A + k < B` for `k <= 16` from `A + 32 <= B`. -/
theorem add_lt_of_add32_le {A B k : ℕ} (h : A + 32 ≤ B) (hk : k ≤ 16) : A + k < B := by
  omega

/-- A positive offset is nonzero. -/
theorem add_ne_zero {A : ℕ} {k : ℕ} (hk : 0 < k) : A + k ≠ 0 := by omega

/-! ## 2. Layout consequences used by the scratch cells -/

theorem SBw_add_lt_width {n L u k : ℕ} (hLa : LayoutW n L u) (hk : k ≤ 16) :
    SBw n L + k < 2 ^ width n L := by
  have h1 := hLa.hSB
  have h2 := hLa.hbndW
  omega

theorem SBw_add_lt_rbW {n L u k : ℕ} (hLa : LayoutW n L u) (hk : k ≤ 16) :
    SBw n L + k < rbW n L u := by
  have h1 := hLa.hrbSB
  omega

theorem SBw_add_lt_gbW {n L u k : ℕ} (hLa : LayoutW n L u) (hk : k ≤ 16) :
    SBw n L + k < gbW n L u := by
  have h1 := hLa.hgbSB
  omega

/-- `SBw n L` is far above the count table: `Pw >= 2^35` under the gate. -/
theorem SBw_ge_21 {n L : ℕ} (hW : 35 ≤ W n L) : 21 ≤ SBw n L := by
  have hP : (2 : ℕ) ^ 35 ≤ Pw n L := Nat.pow_le_pow_right (by norm_num) hW
  have h21 : (21 : ℕ) ≤ 2 ^ 35 := by norm_num
  have hP21 : 21 ≤ Pw n L := le_trans h21 hP
  calc 21 ≤ Pw n L := hP21
    _ = Pw n L ^ 1 := (pow_one _).symm
    _ ≤ Pw n L ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem cbW_add4_le_SBw_add {n L k : ℕ} (h21 : 21 ≤ SBw n L) :
    cbW + 4 ≤ SBw n L + k := by
  unfold cbW
  omega

theorem nL_add12_le_SBw_add {n L u k : ℕ} (hLa : LayoutW n L u) :
    n * L + 12 ≤ SBw n L + k := by
  have h1 := hLa.hnL12_SB
  omega

theorem qBaseW_add_le_SBw_add {n L u k : ℕ} (hLa : LayoutW n L u) :
    qBaseW n L + 9 * GQ u ≤ SBw n L + k := by
  have h1 := hLa.hq_SB
  omega

theorem gBaseW_add_le_SBw_add {n L u k : ℕ} (hLa : LayoutW n L u) :
    gBaseW n L u + L ≤ SBw n L + k := by
  have h1 := hLa.hg_SB
  omega

/-- The genome-copy region ends below `SBw` (it fits `Pw^2`). -/
theorem gBaseW_add2L_le_SBw {n L u : ℕ} (hF : GateFacts n L u) :
    gBaseW n L u + 2 * L ≤ SBw n L :=
  gBaseW_add_le_pw2 hF

/-! ## 3. The scratch cells at `guardState` -/

/-- A scratch cell: from the six region exclusions, the value of `scratchVal`
and the word fits, `memVal` of the constructed state is that value. -/
theorem memVal_scratch {n L u B2 rb gb cb gBase qbase bndBase : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {x v : ℕ}
    (hxW : x < 2 ^ width n L)
    (h1 : x < rb) (h2 : x < gb)
    (h3 : x < cb ∨ cb + 4 ≤ x)
    (h4 : x < n * L + 4 ∨ n * L + 12 ≤ x)
    (h5 : x < qbase ∨ qbase + 9 * GQ u ≤ x)
    (h6 : x < gBase ∨ gBase + L ≤ x)
    (hscr : scratchVal n L u B2 rb gb cb gBase qbase bndBase x = v)
    (hv : v < 2 ^ width n L) :
    memVal (guardState n L u B2 rb gb cb gBase qbase bndBase g rr) x = v := by
  have hmem : guardMem n L u B2 rb gb cb gBase qbase bndBase g rr x = v := by
    rw [guardMem_scratch h1 h2 h3 h4 h5 h6, hscr]
  exact memVal_guardState hxW hmem hv

/-! The high cells `SBw + k`, `k <= 16`, `k != 6`. -/

theorem memVal_h0 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 0) = cbW :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h0 hLa.hSB17) (hLa.hCbW)

theorem memVal_h1 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 1) = gBaseW n L u :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h1 hLa.hSB17) (hLa.hgW)

theorem memVal_h2 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 2) = qBaseW n L :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h2 hLa.hSB17) (hLa.hqbW)

theorem memVal_h3 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 3) = n * L + 4 :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h3 hLa.hSB17) (hLa.hnL4W)

theorem memVal_h4 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 4) = n * L + 8 :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h4 hLa.hSB17) (hLa.hnL8W)

theorem memVal_h5 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 5) = u + 2 :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h5 hLa.hSB17) (hLa.hu2W)

theorem memVal_h7 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 7) = 1 :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h7 hLa.hSB17) (one_lt_pow_width n L)

theorem memVal_h8 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 8) = bndBaseW n L u :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h8 hLa.hSB17) (hLa.hbndW)

theorem memVal_h9 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 9) = 3481 * L :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h9 hLa.hSB17) (hLa.h3481W)

theorem memVal_h10 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 10) = 59 * L :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h10 hLa.hSB17) (hLa.h59W)

theorem memVal_h11 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 11) = bT L u :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h11 hLa.hSB17) (hLa.hbTW)

theorem memVal_h12 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 12) = bDen n L :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h12 hLa.hSB17) (hLa.hbDenW)

theorem memVal_h13 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 13) = GB L :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h13 hLa.hSB17) (hLa.hGBW)

theorem memVal_h14 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 14) = 0 :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h14 hLa.hSB17) (lt_pow_width (by norm_num))

theorem memVal_h15 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 15) = 1 :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h15 hLa.hSB17) (one_lt_pow_width n L)

theorem memVal_h16 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hW : 35 ≤ W n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (SBw n L + 16) = L :=
  memVal_scratch (SBw_add_lt_width hLa (by norm_num))
    (SBw_add_lt_rbW hLa (by norm_num)) (SBw_add_lt_gbW hLa (by norm_num))
    (Or.inr (cbW_add4_le_SBw_add (SBw_ge_21 hW)))
    (Or.inr (nL_add12_le_SBw_add hLa)) (Or.inr (qBaseW_add_le_SBw_add hLa))
    (Or.inr (gBaseW_add_le_SBw_add hLa))
    (scratchVal_h16 hLa.hSB17) (hLa.hLW)

/-! The low cells `0..4`. -/

/-- A low address `x <= 4` fits a word. -/
theorem low_lt_width {n L u x : ℕ} (hLa : LayoutW n L u) (hx : x ≤ 4) :
    x < 2 ^ width n L :=
  lt_of_lt_of_le (by have := hLa.hSB17; omega)
    (Nat.le_of_lt (SBw_add_lt_width hLa (by norm_num : 0 ≤ 16)))


theorem memVal_0 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hnL : 0 < n * L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) 0 = n :=
  memVal_scratch (low_lt_width hLa (by norm_num))
    (by have := hLa.hrbSB; have := hLa.hSB17; omega)
    (by have := hLa.hgbSB; have := hLa.hSB17; omega)
    (Or.inl (by unfold cbW; omega)) (Or.inl (by omega))
    (Or.inl (by unfold qBaseW; omega)) (Or.inl (by unfold gBaseW; omega))
    (scratchVal_0) hLa.hnW

theorem memVal_1 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hnL : 0 < n * L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) 1 = u :=
  memVal_scratch (low_lt_width hLa (by norm_num))
    (by have := hLa.hrbSB; have := hLa.hSB17; omega)
    (by have := hLa.hgbSB; have := hLa.hSB17; omega)
    (Or.inl (by unfold cbW; omega)) (Or.inl (by omega))
    (Or.inl (by unfold qBaseW; omega)) (Or.inl (by unfold gBaseW; omega))
    (scratchVal_1) hLa.huW

theorem memVal_2 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hnL : 0 < n * L) (hB2 : B2 < 2 ^ width n L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) 2 = B2 :=
  memVal_scratch (low_lt_width hLa (by norm_num))
    (by have := hLa.hrbSB; have := hLa.hSB17; omega)
    (by have := hLa.hgbSB; have := hLa.hSB17; omega)
    (Or.inl (by unfold cbW; omega)) (Or.inl (by omega))
    (Or.inl (by unfold qBaseW; omega)) (Or.inl (by unfold gBaseW; omega))
    (scratchVal_2) hB2

theorem memVal_3 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hnL : 0 < n * L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) 3 = rbW n L u :=
  memVal_scratch (low_lt_width hLa (by norm_num))
    (by have := hLa.hrbSB; have := hLa.hSB17; omega)
    (by have := hLa.hgbSB; have := hLa.hSB17; omega)
    (Or.inl (by unfold cbW; omega)) (Or.inl (by omega))
    (Or.inl (by unfold qBaseW; omega)) (Or.inl (by unfold gBaseW; omega))
    (scratchVal_3) hLa.hrbW

theorem memVal_4 {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hnL : 0 < n * L) :
    memVal (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) 4 = gbW n L u :=
  memVal_scratch (low_lt_width hLa (by norm_num))
    (by have := hLa.hrbSB; have := hLa.hSB17; omega)
    (by have := hLa.hgbSB; have := hLa.hSB17; omega)
    (Or.inl (by unfold cbW; omega)) (Or.inl (by omega))
    (Or.inl (by unfold qBaseW; omega)) (Or.inl (by unfold gBaseW; omega))
    (scratchVal_4) hLa.hgbW


/-! ## 4. The data regions at `guardState` -/

theorem reads_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) (hL0 : 0 < L) :
    ReadsFlat (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (rbW n L u) rr := by
  intro i j
  have hoff : i.val * L + j.val < n * L := read_off_lt hL0 i j
  have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
    have := hLa.hRbW
    omega
  have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr (rbW n L u + i.val * L + j.val) =
      (rr i j).val := by
    rw [show rbW n L u + i.val * L + j.val = rbW n L u + (i.val * L + j.val) by ring,
      guardMem_reads (hi := hoff), readsVal_read rr hL0 i j]
  exact mem_guardState hx hmem

theorem genome_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) :
    GenomeFlat (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (gbW n L u) g := by
  intro j
  have hx : gbW n L u + j.val < 2 ^ width n L := by
    have := hLa.hGbW
    have := j.isLt
    omega
  have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr (gbW n L u + j.val) = (g j).val := by
    rw [guardMem_genome (hj := j.isLt) (h1 := hLa.hDisjG), genomeVal_genome g j]
  exact mem_guardState hx hmem

theorem gmem_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L) :
    GMem (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (gBaseW n L u) g := by
  have h17 : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  intro j
  have hx : gBaseW n L u + j.val < 2 ^ width n L := by
    have := hLa.hGw
    have := j.isLt
    omega
  have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr (gBaseW n L u + j.val) = (g j).val := by
    rw [guardMem_g (hj := j.isLt)
      (h1 := by unfold gBaseW; omega)
      (h2 := by have := hLa.hg_SB; have := hLa.hrbSB; omega)
      (h3 := by have := hLa.hg_SB; have := hLa.hgbSB; omega)
      (h4 := by unfold cbW gBaseW; omega)
      (h5 := by unfold qBaseW gBaseW; omega), gVal_genome g j]
  exact mem_guardState hx hmem

theorem cnt_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : LayoutW n L u) :
    CntMem (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) cbW (fun a => readCount g a) := by
  intro a
  have hx : cbW + a.val < 2 ^ width n L := cnt_fit hLa.hCb4 a.isLt
  have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr (cbW + a.val) = readCount g a := by
    rw [guardMem_cnt (ha := a.isLt)
      (h1 := by have := hLa.hrbSB; have := hLa.hSB17; unfold cbW; omega)
      (h2 := by have := hLa.hgbSB; have := hLa.hSB17; unfold cbW; omega), cntVal_cnt g a]
  exact mem_guardState hx hmem

theorem acc_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L) :
    AccMem (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
  have h17 : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  constructor
  · intro a
    have hx : n * L + 4 + a.val < 2 ^ width n L := acc_fit hLa.hAccW a.isLt
    have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
        (qBaseW n L) (bndBaseW n L u) g rr (n * L + 4 + a.val) = letterSum rr a := by
      rw [guardMem_sum (ha := a.isLt)
        (h1 := by have := hLa.hnL12_SB; have := hLa.hrbSB; omega)
        (h2 := by have := hLa.hnL12_SB; have := hLa.hgbSB; omega)
        (h3 := by unfold cbW; omega), sumVal_sum rr a]
    exact mem_guardState hx hmem
  · intro a
    have hx : n * L + 8 + a.val < 2 ^ width n L := acc_fit2 hLa.hAccW a.isLt
    have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
        (qBaseW n L) (bndBaseW n L u) g rr (n * L + 8 + a.val) = letterSqSum rr a := by
      rw [guardMem_sq (ha := a.isLt)
        (h1 := by have := hLa.hnL12_SB; have := hLa.hrbSB; omega)
        (h2 := by have := hLa.hnL12_SB; have := hLa.hgbSB; omega)
        (h3 := by unfold cbW; omega), sqVal_sq rr a]
    exact mem_guardState hx hmem

theorem qtab_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L) :
    QTabMem (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) (qBaseW n L) n L u rr := by
  have h17 : 17 ≤ n * L := nL_ge hF.hW hL2 hF.hLN
  have hd1 : qBaseW n L + 9 * GQ u ≤ rbW n L u := by
    have := hLa.hq_SB; have := hLa.hrbSB; omega
  have hd2 : qBaseW n L + 9 * GQ u ≤ gbW n L u := by
    have := hLa.hq_SB; have := hLa.hgbSB; omega
  have hd3 : n * L + 12 ≤ qBaseW n L := by unfold qBaseW; omega
  have hd4 : qBaseW n L + 9 * GQ u ≤ gBaseW n L u := by unfold qBaseW gBaseW; omega
  have hd5 : cbW + 4 ≤ qBaseW n L := by unfold cbW qBaseW; omega
  intro j
  have hj := j.isLt
  refine ⟨?_, ?_, ?_⟩
  · have hx : qBaseW n L + 9 * j.val + 0 < 2 ^ width n L := by
      have := hLa.hQw
      omega
    have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
        (qBaseW n L) (bndBaseW n L u) g rr (qBaseW n L + 9 * j.val + 0) =
        (qGroup n (GQ u) j.val).card := by
      rw [show qBaseW n L + 9 * j.val + 0 = qBaseW n L + (9 * j.val + 0) by ring,
        guardMem_q (hj := hj) (hoff := by norm_num) hd1 hd2 hd3 hd4 hd5, qOff_card rr j.val]
    exact mem_guardState hx hmem
  · intro a
    have hoff : 1 + a.val < 9 := one_add_lt_nine a
    have hx : qBaseW n L + 9 * j.val + 1 + a.val < 2 ^ width n L := by
      have := hLa.hQw
      have := a.isLt
      omega
    have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
        (qBaseW n L) (bndBaseW n L u) g rr (qBaseW n L + 9 * j.val + 1 + a.val) =
        groupLetterSum rr (qGroup n (GQ u) j.val) a := by
      rw [show qBaseW n L + 9 * j.val + 1 + a.val = qBaseW n L + (9 * j.val + (1 + a.val)) by ring,
        guardMem_q (hj := hj) (hoff := hoff) hd1 hd2 hd3 hd4 hd5,
        show 9 * j.val + (1 + a.val) = 9 * j.val + 1 + a.val by ring, qOff_sum rr j.val a]
    exact mem_guardState hx hmem
  · intro a
    have hoff : 5 + a.val < 9 := five_add_lt_nine a
    have hx : qBaseW n L + 9 * j.val + 5 + a.val < 2 ^ width n L := by
      have := hLa.hQw
      have := a.isLt
      omega
    have hmem : guardMem n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
        (qBaseW n L) (bndBaseW n L u) g rr (qBaseW n L + 9 * j.val + 5 + a.val) =
        groupLetterSqSum rr (qGroup n (GQ u) j.val) a := by
      rw [show qBaseW n L + 9 * j.val + 5 + a.val = qBaseW n L + (9 * j.val + (5 + a.val)) by ring,
        guardMem_q (hj := hj) (hoff := hoff) hd1 hd2 hd3 hd4 hd5,
        show 9 * j.val + (5 + a.val) = 9 * j.val + 5 + a.val by ring, qOff_sq rr j.val a]
    exact mem_guardState hx hmem


/-! ## 5. The `GuardInW` bundle at `guardState` -/

theorem guardInW_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hF : GateFacts n L u) (hL2 : 2 ≤ L) :
    GuardInW (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) g rr := by
  have hLa := layoutW_facts hF hL2
  have hL0 : 0 < L := by omega
  have hn0 : 0 < n := hF.hn0
  have hnL : 0 < n * L := Nat.mul_pos hn0 hL0
  have hWd : 35 ≤ W n L := hF.hW
  exact
    { hN := guardState_reg_zero hLa.hnW
      hL := guardState_reg_one hLa.hLW
      hU := memVal_1 hLa hnL
      hCb := memVal_h0 hLa hWd
      hGBase := memVal_h1 hLa hWd
      hQBase := memVal_h2 hLa hWd
      hNL4 := memVal_h3 hLa hWd
      hNL8 := memVal_h4 hLa hWd
      hU2 := memVal_h5 hLa hWd
      hOne := memVal_h7 hLa hWd
      hReads := reads_at hLa hL0
      hGenome := genome_at hLa
      hGMem := gmem_at hF hLa hL2
      hCnt := cnt_at hLa
      hAcc := acc_at hF hLa hL2
      hQTab := qtab_at hF hLa hL2
      hCb4 := hLa.hCb4
      hQw := hLa.hQw
      hGw := hLa.hGw }


/-! ## 6. The `GuardIn20W` bundle at `guardState` -/

theorem guardIn20W_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hF : GateFacts n L u) (hL2 : 2 ≤ L) :
    GuardIn20W (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr := by
  have hLa := layoutW_facts hF hL2
  have hL0 : 0 < L := by omega
  have hn0 : 0 < n := hF.hn0
  have hnL : 0 < n * L := Nat.mul_pos hn0 hL0
  have hWd : 35 ≤ W n L := hF.hW
  exact
    { hN := guardState_reg_zero hLa.hnW
      hL := guardState_reg_one hLa.hLW
      hU := memVal_1 hLa hnL
      hCb := memVal_h0 hLa hWd
      hGBase := memVal_h1 hLa hWd
      hQBase := memVal_h2 hLa hWd
      hNL4 := memVal_h3 hLa hWd
      hNL8 := memVal_h4 hLa hWd
      hU2 := memVal_h5 hLa hWd
      hOne := memVal_h7 hLa hWd
      hReads := reads_at hLa hL0
      hGenome := genome_at hLa
      hGMem := gmem_at hF hLa hL2
      hCnt := cnt_at hLa
      hAcc := acc_at hF hLa hL2
      hQTab := qtab_at hF hLa hL2
      hCb4 := hLa.hCb4
      hQw := hLa.hQw
      hGw := hLa.hGw
      hMem0 := memVal_0 hLa hnL
      hMemRb := memVal_3 hLa hnL
      hMemGb := memVal_4 hLa hnL
      hMemL := memVal_h16 hLa hWd
      hBndBase := memVal_h8 hLa hWd
      hC0v := memVal_h9 hLa hWd
      hL59v := memVal_h10 hLa hWd
      hBTv := memVal_h11 hLa hWd
      hBDenv := memVal_h12 hLa hWd
      hGBv := memVal_h13 hLa hWd
      hZero := memVal_h14 hLa hWd
      hOnev := memVal_h15 hLa hWd
      hBndDisjR := hLa.hBndDisjR
      hDisjG := hLa.hDisjG
      hBndW := hLa.hBndW
      hRbW := hLa.hRbW
      hGbW := hLa.hGbW
      hLow := hLa.hLow
      hSB := hLa.hSB
      hCbOut := Or.inl (by have := hLa.hSB; have := hLa.hSB17; unfold cbW; omega)
      hAcc4Out := Or.inl (by have := hLa.hnL12_SB; have := hLa.hSB; omega)
      hAcc8Out := Or.inl (by have := hLa.hnL12_SB; have := hLa.hSB; omega)
      hAccW := hLa.hAccW
      hQOut := Or.inl (by have := hLa.hq_SB; have := hLa.hSB; omega)
      hGBaseOut := Or.inl (by have := gBaseW_add2L_le_SBw hF; have := hLa.hSB; omega) }

/-! ## 7. The `SupIn` bundle at `guardState` -/

theorem supIn_at {n L u B2 : ℕ} {g : DNARead L} {rr : Fin n → DNARead L}
    (hF : GateFacts n L u) (hL2 : 2 ≤ L) (hB2 : B2 < 2 ^ width n L) :
    SupIn (guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr) L n u B2 (rbW n L u) (gbW n L u) g rr := by
  have hLa := layoutW_facts hF hL2
  have hL0 : 0 < L := by omega
  have hn0 : 0 < n := hF.hn0
  have hnL : 0 < n * L := Nat.mul_pos hn0 hL0
  exact
    { hL := guardState_reg_one hLa.hLW
      h8r := by have := hLa.hrbSB; have := hLa.hSB17; omega
      h8g := by have := hLa.hgbSB; have := hLa.hSB17; omega
      hReads := reads_at hLa hL0
      hGenome := genome_at hLa
      hN := memVal_0 hLa hnL
      hU := memVal_1 hLa hnL
      hB2 := memVal_2 hLa hnL hB2
      hRb := memVal_3 hLa hnL
      hGb := memVal_4 hLa hnL }

/-! ## 8. Inhabitation -/

/-- **The bundle is inhabited** for every admissible `n, L`, every `B2` that
fits a word, every genome read and every family of reads: `guardState` at the
concrete layout carries both `GuardIn20W` and the `(S)`-chain input
`SupIn`. -/
theorem exists_guardIn20W {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (B2 : ℕ) (hB2 : B2 < 2 ^ width n L) (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ (st : State (width n L)) (rb gb cb gBase qbase bndBase : ℕ),
      GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr ∧
      SupIn st L n u B2 rb gb g rr :=
  ⟨guardState n L u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u) (qBaseW n L)
    (bndBaseW n L u) g rr, rbW n L u, gbW n L u, cbW, gBaseW n L u, qBaseW n L,
    bndBaseW n L u, guardIn20W_at hF hL2, supIn_at hF hL2 hB2⟩

/-- The inhabitant with the exact `B2` of the small-`L` branch:
`B2 = 2 * 56^(L-1)` fits a word for `L <= 17`. -/
theorem exists_guardIn20W_small {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (h17 : L ≤ 17) (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ (st : State (width n L)) (rb gb cb gBase qbase bndBase : ℕ),
      GuardIn20W st L n u (2 * 56 ^ (L - 1)) rb gb cb gBase qbase bndBase g rr ∧
      SupIn st L n u (2 * 56 ^ (L - 1)) rb gb g rr :=
  exists_guardIn20W hF hL2 _ (AssemblyP1.Noisy5BLGuardRAM15.b2_lt_width hF.hW h17) g rr

end AssemblyP1.Noisy5BLGuardRAM32
