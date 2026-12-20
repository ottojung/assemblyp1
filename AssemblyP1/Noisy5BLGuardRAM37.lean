import AssemblyP1.Noisy5BLGuardRAM36

/-!
# Preprocessing the derived tables of the guard, part 3: the bundle after the
pass and the explicit total cost (#506 milestone 3, exactly `epsilon = 1/20`,
E43)

`AssemblyP1/Noisy5BLGuardRAM36.lean` built the genome copy and the count
table with a proved pass `preCodeW` (`30 L + 43` steps) and an explicit
two-interval frame.  This module carries the guard input bundles through that
pass:

* the register frame of the pass (registers `0 = n` and `1 = L` are never
  written) and the memory frame lifted to the Word-level region predicates
  (`ReadsFlat`, `GenomeFlat`, `AccMem`, `QTabMem`);
* `GuardIn20W` and `SupIn` are re-established after the pass: every scalar
  cell is outside the two written intervals, the four region predicates are
  preserved by the frame, and the genome copy and count table are the ones
  the pass builds;
* `preCodeW_guard_runs`: the assembled pass with both bundles;
* `e43_total_runsW`: the exact E43 composition with the pass,
  `Runs (preCodeW; e43CodeW) st t (1 + (30 L + 43) + K)` with
  `K <= 800008 (nL + 1)` and the `psiOK` output, and `e43_total_boundW` with
  the explicit total constant `C = 800045`.

The letter accumulators, the `(Q)` table and the scratch constants (including
`B2`) are still prepared inputs of the bundle: the pass does not build them,
so E43 stays OPEN as a milestone item.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM37

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne rAdr rPtr rBase rCnt rTmp rA rAdr2 rTmp2
  ReadsFlat CntMem AccMem innerCode innerBody innerStep regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (SupIn sL memVal memVal_def lt_pow_width
  one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (cellN cellRb cellGb rLdTmp ldList outOK)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardRAM32 (guardIn20W_at supIn_at)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW e43_runsW_at)
open AssemblyP1.Noisy5BLGuardQ7 (gateSmall)
open AssemblyP1.Noisy5BLGuardPsi (gate)
open AssemblyP1.Noisy5BLGuardCost (GateFacts)
open AssemblyP1.Noisy5BLGuardRAM35 (OutFrame e43_after_pre_runs)
open AssemblyP1.Noisy5BLGuardRAM36 (preSetupW preTailW preCopyBodyW preCodeW preCodeW_runs)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr run_frame preserves_block)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup)
open AssemblyP1.Noisy5BLGuardExact (psiOK groupLetterSum groupLetterSqSum)
open AssemblyP1.Noisy5BLGuardRAM7 (GB bT bDen)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The register frame of the pass -/

/-- `preserves` decomposes over `block` concatenation. -/
theorem preserves_block_append {r : Reg} {is js : List Instr}
    (h1 : preserves r (block is)) (h2 : preserves r (block js)) :
    preserves r (block (is ++ js)) := by
  induction is generalizing js with
  | nil => simpa using h2
  | cons i is ih =>
      have h1' : preservesInstr r i ∧ preserves r (block is) := h1
      exact ⟨h1'.1, ih h1'.2 h2⟩

theorem preserves_preSetupW_zero (n L : ℕ) : preserves 0 (block (preSetupW n L)) := by
  have h1 : preserves 0 (block (ldList
      [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1), (rBase, cellGb)])) :=
    AssemblyP1.Noisy5BLGuardRAM19.ldList_preserves _ (by decide) (by
      show 0 ∉ [rCnt, rPtr, rBase]
      decide)
  have h2 : preserves 0 (block preTailW) := preserves_block 0 preTailW (by decide)
  exact preserves_block_append h1 h2

theorem preserves_preSetupW_one (n L : ℕ) : preserves 1 (block (preSetupW n L)) := by
  have h1 : preserves 1 (block (ldList
      [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1), (rBase, cellGb)])) :=
    AssemblyP1.Noisy5BLGuardRAM19.ldList_preserves _ (by decide) (by
      show 1 ∉ [rCnt, rPtr, rBase]
      decide)
  have h2 : preserves 1 (block preTailW) := preserves_block 1 preTailW (by decide)
  exact preserves_block_append h1 h2

theorem preserves_innerCode_zero : preserves 0 innerCode := by
  unfold AssemblyP1.Noisy5BLGuardRAM.innerCode AssemblyP1.Noisy5BLGuardRAM.innerBody
  exact preserves_block 0 innerStep (by decide)

theorem preserves_innerCode_one : preserves 1 innerCode := by
  unfold AssemblyP1.Noisy5BLGuardRAM.innerCode AssemblyP1.Noisy5BLGuardRAM.innerBody
  exact preserves_block 1 innerStep (by decide)

theorem preserves_preCodeW_zero (n L : ℕ) : preserves 0 (preCodeW n L) := by
  unfold preCodeW
  refine ⟨preserves_preSetupW_zero n L, ?_, ?_, preserves_innerCode_zero⟩
  · exact preserves_block 0 preCopyBodyW (by decide)
  · exact preserves_block 0 [.mov rPtr rBase] (by decide)

theorem preserves_preCodeW_one (n L : ℕ) : preserves 1 (preCodeW n L) := by
  unfold preCodeW
  refine ⟨preserves_preSetupW_one n L, ?_, ?_, preserves_innerCode_one⟩
  · exact preserves_block 1 preCopyBodyW (by decide)
  · exact preserves_block 1 [.mov rPtr rBase] (by decide)

/-- Registers `0` and `1` are unchanged by the pass. -/
theorem regVal_zero_one_of_runs {n L : ℕ} {st t : State (width n L)} {K : ℕ}
    (h : Runs (preCodeW n L) st t K) :
    regVal t 0 = regVal st 0 ∧ regVal t 1 = regVal st 1 :=
  ⟨regVal_of_preserves h (preserves_preCodeW_zero n L),
   regVal_of_preserves h (preserves_preCodeW_one n L)⟩

/-! ## 2. The memory frame at region predicates -/

/-- Word equality from `memVal` equality. -/
theorem mem_eq_of_memVal_eq {w : ℕ} {s t : State w} {x : ℕ}
    (h : memVal t x = memVal s x) :
    t.mem (encode w x) = s.mem (encode w x) :=
  Fin.ext h

/-- The frame shape of `preCodeW_runs`. -/
def PassFrame {n L : ℕ} (s t : State (width n L)) (gBase cb : ℕ) : Prop :=
  ∀ x : ℕ, x < 2 ^ width n L → ¬(gBase ≤ x ∧ x < gBase + L) →
    ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x

/-- A cell below `cb` is outside both written intervals. -/
theorem frame_below_cb {n L : ℕ} {s t : State (width n L)} {gBase cb x : ℕ}
    (hframe : PassFrame s t gBase cb) (hCbGBase : cb + 4 ≤ gBase)
    (hGBaseW : gBase < 2 ^ width n L) (hx : x < cb) :
    memVal t x = memVal s x := by
  apply hframe x (by omega) <;> omega


/-- A cell at or above `SBw n L` is outside both written intervals. -/
theorem frame_above_SBw {n L : ℕ} {s t : State (width n L)} {gBase cb x : ℕ}
    (hframe : PassFrame s t gBase cb) (hCbGBase : cb + 4 ≤ gBase)
    (hGBaseSB : gBase + L ≤ SBw n L) (hx : SBw n L ≤ x)
    (hxW : x < 2 ^ width n L) :
    memVal t x = memVal s x := by
  apply hframe x hxW <;> omega

/-- A scratch cell `SBw + k` is outside both written intervals. -/
theorem frame_scratch {n L : ℕ} {s t : State (width n L)} {gBase cb k : ℕ}
    (hframe : PassFrame s t gBase cb) (hCbGBase : cb + 4 ≤ gBase)
    (hGBaseSB : gBase + L ≤ SBw n L) (hk : k < 32) :
    memVal t (SBw n L + k) = memVal s (SBw n L + k) :=
  frame_above_SBw hframe hCbGBase hGBaseSB (by omega) (SBw_add_lt_width n L k hk)

/-- The read region survives the frame. -/
theorem readsFlat_frame {w L n : ℕ} {s t : State w} {rb gBase cb : ℕ}
    {rr : Fin n → DNARead L}
    (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →
      ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)
    (hRb : gBase + L ≤ rb) (hCbRb : cb + 4 ≤ rb)
    (hRbW : rb + n * L ≤ 2 ^ w) (h : ReadsFlat s rb rr) : ReadsFlat t rb rr := by
  intro i j
  have hi : i.val < n := i.isLt
  have hj : j.val < L := j.isLt
  have hx : rb + i.val * L + j.val < 2 ^ w := by
    have : i.val * L + j.val < n * L := by
      calc i.val * L + j.val < i.val * L + L := by omega
        _ = (i.val + 1) * L := by ring
        _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
    omega
  calc t.mem (encode w (rb + i.val * L + j.val))
      = s.mem (encode w (rb + i.val * L + j.val)) :=
        mem_eq_of_memVal_eq (hframe _ hx (by omega) (by omega))
    _ = encode w (rr i j).val := h i j

/-- The genome region survives the frame. -/
theorem genomeFlat_frame {w L : ℕ} {s t : State w} {gb gBase cb : ℕ} {g : DNARead L}
    (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →
      ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)
    (hGb : gBase + L ≤ gb) (hCbGb : cb + 4 ≤ gb)
    (hGbW : gb + L ≤ 2 ^ w) (h : GenomeFlat s gb g) : GenomeFlat t gb g := by
  intro j
  have hj : j.val < L := j.isLt
  have hx : gb + j.val < 2 ^ w := by omega
  calc t.mem (encode w (gb + j.val))
      = s.mem (encode w (gb + j.val)) :=
        mem_eq_of_memVal_eq (hframe _ hx (by omega) (by omega))
    _ = encode w (g j).val := h j

/-- The accumulator region survives the frame. -/
theorem accMem_frame {w L : ℕ} {s t : State w} {sumBase sqBase gBase cb : ℕ}
    {sums sqs : DNA → ℕ}
    (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →
      ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)
    (hSumGBase : sumBase + 4 ≤ gBase) (hSqGBase : sqBase + 4 ≤ gBase)
    (hCbSum : cb + 4 ≤ sumBase) (hCbSq : cb + 4 ≤ sqBase)
    (hSumW : sumBase + 4 ≤ 2 ^ w) (hSqW : sqBase + 4 ≤ 2 ^ w)
    (h : AccMem s sumBase sqBase sums sqs) : AccMem t sumBase sqBase sums sqs := by
  constructor
  · intro a
    have ha : a.val < 4 := a.isLt
    have hx : sumBase + a.val < 2 ^ w := by omega
    calc t.mem (encode w (sumBase + a.val))
        = s.mem (encode w (sumBase + a.val)) :=
          mem_eq_of_memVal_eq (hframe _ hx (by omega) (by omega))
      _ = encode w (sums a) := h.1 a
  · intro a
    have ha : a.val < 4 := a.isLt
    have hx : sqBase + a.val < 2 ^ w := by omega
    calc t.mem (encode w (sqBase + a.val))
        = s.mem (encode w (sqBase + a.val)) :=
          mem_eq_of_memVal_eq (hframe _ hx (by omega) (by omega))
      _ = encode w (sqs a) := h.2 a

/-- The `(Q)` table survives the frame. -/
theorem qTabMem_frame {w n L u : ℕ} {s t : State w} {qbase gBase cb : ℕ}
    {rr : Fin n → DNARead L}
    (hframe : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + L) →
      ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal s x)
    (hQBaseGBase : qbase + 9 * GQ u ≤ gBase) (hCbQBase : cb + 4 ≤ qbase)
    (hQw : qbase + 9 * GQ u < 2 ^ w)
    (h : QTabMem s qbase n L u rr) : QTabMem t qbase n L u rr := by
  intro j
  have hj : j.val < GQ u := j.isLt
  obtain ⟨hcard, hsum, hsq⟩ := h j
  have hx0 : qbase + 9 * j.val < 2 ^ w := by omega
  have hx1 : ∀ a : DNA, qbase + 9 * j.val + 1 + a.val < 2 ^ w := by
    intro a
    have ha : a.val < 4 := a.isLt
    omega
  have hx2 : ∀ a : DNA, qbase + 9 * j.val + 5 + a.val < 2 ^ w := by
    intro a
    have ha : a.val < 4 := a.isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · calc t.mem (encode w (qbase + 9 * j.val))
        = s.mem (encode w (qbase + 9 * j.val)) :=
          mem_eq_of_memVal_eq (hframe _ hx0 (by omega) (by omega))
      _ = encode w ((qGroup n (GQ u) j.val).card) := hcard
  · intro a
    calc t.mem (encode w (qbase + 9 * j.val + 1 + a.val))
        = s.mem (encode w (qbase + 9 * j.val + 1 + a.val)) :=
          mem_eq_of_memVal_eq (hframe _ (hx1 a) (by omega) (by omega))
      _ = encode w (groupLetterSum rr (qGroup n (GQ u) j.val) a) := hsum a
  · intro a
    calc t.mem (encode w (qbase + 9 * j.val + 5 + a.val))
        = s.mem (encode w (qbase + 9 * j.val + 5 + a.val)) :=
          mem_eq_of_memVal_eq (hframe _ (hx2 a) (by omega) (by omega))
      _ = encode w (groupLetterSqSum rr (qGroup n (GQ u) j.val) a) := hsq a

/-! ## 3. The disjointness bundle -/

/-- The address facts that place the low tables, the genome copy, the read
and genome regions and the scratch cells outside the two written intervals
`[gBase, gBase+L)` and `[cb, cb+4)` of the pass. -/
structure DataDisj (n L u cb gBase qbase rb gb : ℕ) : Prop where
  hCb5 : 5 ≤ cb
  hCbNL : cb ≤ n * L
  hQBaseNL : n * L + 4 ≤ qbase
  hGBaseGb : gBase + L ≤ gb
  hGBaseRb : gBase + L ≤ rb
  hAccGBase : n * L + 12 ≤ gBase
  hQBaseGBase : qbase + 9 * GQ u ≤ gBase
  hScratchGBase : gBase + L ≤ SBw n L

theorem DataDisj.cbGBase {n L u cb gBase qbase rb gb : ℕ}
    (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ gBase := by
  have h1 := h.hCbNL
  have h2 := h.hAccGBase
  omega

theorem DataDisj.cbGb {n L u cb gBase qbase rb gb : ℕ}
    (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ gb := by
  have h1 := h.hCbNL
  have h2 := h.hAccGBase
  have h3 := h.hGBaseGb
  omega

theorem DataDisj.cbRb {n L u cb gBase qbase rb gb : ℕ}
    (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ rb := by
  have h1 := h.hCbNL
  have h2 := h.hAccGBase
  have h3 := h.hGBaseRb
  omega

theorem DataDisj.cbQBase {n L u cb gBase qbase rb gb : ℕ}
    (h : DataDisj n L u cb gBase qbase rb gb) : cb + 4 ≤ qbase := by
  have h1 := h.hCbNL
  have h2 := h.hQBaseNL
  omega

theorem h5_lt_width (n L : ℕ) : (5 : ℕ) < 2 ^ width n L := lt_pow_width (by norm_num)

/-- **The guard bundle after the pass.**  If `GuardIn20W` holds at `st`, the
pass changes nothing outside `[gBase, gBase+L)` and `[cb, cb+4)`, the genome
copy and the count table are the ones it builds, and registers `0` and `1`
are preserved, then `GuardIn20W` holds at the final state. -/
theorem guardIn20W_frame {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st t : State (width n L)}
    (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hd : DataDisj n L u cb gBase qbase rb gb)
    (hframe : PassFrame st t gBase cb)
    (hGMem : GMem t gBase g)
    (hCnt : CntMem t cb (fun a => readCount g a))
    (hN : regVal t 0 = regVal st 0) (hL : regVal t 1 = regVal st 1) :
    GuardIn20W t L n u B2 rb gb cb gBase qbase bndBase g rr := by
  have hCbGBase : cb + 4 ≤ gBase := hd.cbGBase
  have hCbGb : cb + 4 ≤ gb := hd.cbGb
  have hCbRb : cb + 4 ≤ rb := hd.cbRb
  have hCbQBase : cb + 4 ≤ qbase := hd.cbQBase
  have hGBaseW : gBase < 2 ^ width n L := by have := h.hGw; omega
  exact
    { hN := hN.trans h.hN
      hL := hL.trans h.hL
      hU := (frame_below_cb hframe hCbGBase hGBaseW (x := 1) (by have := hd.hCb5; omega)).trans h.hU
      hCb := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 0) (by norm_num)).trans h.hCb
      hGBase := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 1) (by norm_num)).trans h.hGBase
      hQBase := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 2) (by norm_num)).trans h.hQBase
      hNL4 := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 3) (by norm_num)).trans h.hNL4
      hNL8 := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 4) (by norm_num)).trans h.hNL8
      hU2 := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 5) (by norm_num)).trans h.hU2
      hOne := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 7) (by norm_num)).trans h.hOne
      hReads := readsFlat_frame hframe hd.hGBaseRb hCbRb (by have := h.hRbW; omega) h.hReads
      hGenome := genomeFlat_frame hframe hd.hGBaseGb hCbGb (by have := h.hGbW; omega) h.hGenome
      hGMem := hGMem
      hCnt := hCnt
      hAcc := accMem_frame hframe (by have := hd.hAccGBase; omega)
        (by have := hd.hAccGBase; omega) (by have := hd.hCbNL; omega)
        (by have := hd.hCbNL; omega) (by have := h.hAccW; omega)
        (by have := h.hAccW; omega) h.hAcc
      hQTab := qTabMem_frame hframe hd.hQBaseGBase hCbQBase h.hQw h.hQTab
      hCb4 := h.hCb4
      hQw := h.hQw
      hGw := h.hGw
      hMem0 := (frame_below_cb hframe hCbGBase hGBaseW (x := 0) (by have := hd.hCb5; omega)).trans h.hMem0
      hMemRb := (frame_below_cb hframe hCbGBase hGBaseW (x := 3) (by have := hd.hCb5; omega)).trans h.hMemRb
      hMemGb := (frame_below_cb hframe hCbGBase hGBaseW (x := 4) (by have := hd.hCb5; omega)).trans h.hMemGb
      hMemL := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 16) (by norm_num)).trans h.hMemL
      hBndBase := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 8) (by norm_num)).trans h.hBndBase
      hC0v := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 9) (by norm_num)).trans h.hC0v
      hL59v := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 10) (by norm_num)).trans h.hL59v
      hBTv := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 11) (by norm_num)).trans h.hBTv
      hBDenv := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 12) (by norm_num)).trans h.hBDenv
      hGBv := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 13) (by norm_num)).trans h.hGBv
      hZero := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 14) (by norm_num)).trans h.hZero
      hOnev := (frame_scratch hframe hCbGBase hd.hScratchGBase (k := 15) (by norm_num)).trans h.hOnev
      hBndDisjR := h.hBndDisjR
      hDisjG := h.hDisjG
      hBndW := h.hBndW
      hRbW := h.hRbW
      hGbW := h.hGbW
      hLow := h.hLow
      hSB := h.hSB
      hCbOut := h.hCbOut
      hAcc4Out := h.hAcc4Out
      hAcc8Out := h.hAcc8Out
      hAccW := h.hAccW
      hQOut := h.hQOut
      hGBaseOut := h.hGBaseOut }

/-- **The `(S)`-chain input after the pass.** -/
theorem supIn_frame {n L u B2 rb gb cb gBase qbase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st t : State (width n L)}
    (h : SupIn st L n u B2 rb gb g rr)
    (hd : DataDisj n L u cb gBase qbase rb gb)
    (hframe : PassFrame st t gBase cb)
    (hRbW : rb + n * L ≤ 2 ^ width n L)
    (hGbW : gb + L ≤ 2 ^ width n L)
    (hL : regVal t 1 = regVal st 1) :
    SupIn t L n u B2 rb gb g rr := by
  have hCbGBase : cb + 4 ≤ gBase := hd.cbGBase
  have hCbGb : cb + 4 ≤ gb := hd.cbGb
  have hGBaseW : gBase < 2 ^ width n L := by
    have h1 := hd.hScratchGBase
    have h2 := SBw_add_lt_width n L 0 (by norm_num)
    omega
  exact
    { hL := hL.trans h.hL
      h8r := h.h8r
      h8g := h.h8g
      hReads := readsFlat_frame hframe hd.hGBaseRb hd.cbRb hRbW h.hReads
      hGenome := genomeFlat_frame hframe hd.hGBaseGb hCbGb hGbW h.hGenome
      hN := (frame_below_cb hframe hCbGBase hGBaseW (x := 0) (by have := hd.hCb5; omega)).trans h.hN
      hU := (frame_below_cb hframe hCbGBase hGBaseW (x := 1) (by have := hd.hCb5; omega)).trans h.hU
      hB2 := (frame_below_cb hframe hCbGBase hGBaseW (x := 2) (by have := hd.hCb5; omega)).trans h.hB2
      hRb := (frame_below_cb hframe hCbGBase hGBaseW (x := 3) (by have := hd.hCb5; omega)).trans h.hRb
      hGb := (frame_below_cb hframe hCbGBase hGBaseW (x := 4) (by have := hd.hCb5; omega)).trans h.hGb }

/-! ## 4. The assembled pass and the explicit total cost -/

/-- **The pass leaves both input bundles in place.**  Started from
`GuardIn20W` and `SupIn` at the concrete layout, `preCodeW` runs in exactly
`30 L + 43` steps and leaves both bundles true at the final state. -/
theorem preCodeW_guard_runs {n L u B2 : ℕ} {g : DNARead L}
    {rr : Fin n → DNARead L} {st : State (width n L)}
    (hLa : LayoutW n L u) (hL0 : 0 < L) (hnL : 17 ≤ n * L)
    (h : GuardIn20W st L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
      (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u B2 (rbW n L u) (gbW n L u) g rr) :
    ∃ t, Runs (preCodeW n L) st t (30 * L + 43) ∧
      GuardIn20W t L n u B2 (rbW n L u) (gbW n L u) cbW (gBaseW n L u)
        (qBaseW n L) (bndBaseW n L u) g rr ∧
      SupIn t L n u B2 (rbW n L u) (gbW n L u) g rr := by
  have hCbNL : cbW ≤ n * L := by unfold cbW; omega
  have hCbGBase : cbW + 4 ≤ gBaseW n L u := by unfold cbW gBaseW; omega
  have hGBaseGb : gBaseW n L u + L ≤ gbW n L u := by
    have h1 := hLa.hg_SB
    have h2 := hLa.hgbSB
    omega
  have hGenLt : gbW n L u + L < 2 ^ width n L := by
    have h1 := hLa.hRbW
    unfold gbW
    omega
  have hAccGBase : n * L + 12 ≤ gBaseW n L u := by unfold gBaseW; omega
  obtain ⟨t, K, hrun, hK, hGMem, hCnt, _hGenome, _hAcc, hframe⟩ :=
    preCodeW_runs (u := u) (_rb := rbW n L u) (_qbase := qBaseW n L)
      (_bndBase := bndBaseW n L u) hLa hL0 hnL hCbNL hCbGBase hGBaseGb hGenLt
      hAccGBase st hsup.hL h.hCb h.hGBase h.hMemGb h.hGenome h.hAcc
  have hCO := regVal_zero_one_of_runs hrun
  have hd : DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u) :=
    { hCb5 := by unfold cbW; norm_num
      hCbNL := hCbNL
      hQBaseNL := by unfold qBaseW; omega
      hGBaseGb := hGBaseGb
      hGBaseRb := by
        have h1 := hLa.hg_SB
        have h2 := hLa.hrbSB
        omega
      hAccGBase := hAccGBase
      hQBaseGBase := by unfold qBaseW gBaseW; omega
      hScratchGBase := hLa.hg_SB }
  exact ⟨t, hK ▸ hrun,
    guardIn20W_frame h hd hframe hGMem hCnt hCO.1 hCO.2,
    supIn_frame hsup hd hframe (by have := hLa.hRbW; omega)
      (by have := hLa.hGbW; omega) hCO.2⟩

/-- **The E43 composition with the real pass.**  The preprocessing cost
`30 L + 43` is added exactly and the guard's own bound and output are
unchanged. -/
theorem e43_total_runsW {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t (1 + (30 * L + 43) + K) ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hLa := AssemblyP1.Noisy5BLGuardRAM30.layoutW_facts hF hL2
  have hgateS : gateSmall L (u + 34) n = true :=
    AssemblyP1.Noisy5BLGuardRAM26.gateSmall_at_u34_of_gate hgate hL2
  have hUw : u + 34 < 2 ^ width n L := by
    have h34 : 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L := le_trans (by norm_num) hF.h235
    have h1 : u + 34 ≤ AssemblyP1.Noisy5BLGuardCost.Pw n L + AssemblyP1.Noisy5BLGuardCost.Pw n L :=
      Nat.add_le_add hF.huP h34
    exact lt_of_le_of_lt (le_trans h1 hLa.hPP) hLa.hPw2W
  have hCb1 : 1 < cbW := by unfold cbW; norm_num
  have hG6 : 6 ≤ gBaseW n L u := by unfold gBaseW; omega
  have hnL : 17 ≤ n * L := AssemblyP1.Noisy5BLGuardRAM30.nL_ge hF.hW hL2 hF.hLN
  obtain ⟨mid, hrun, hbin, hsup'⟩ := preCodeW_guard_runs hLa (by omega) hnL h hsup
  exact e43_after_pre_runs hLa hF.hn0 (by omega) hL2 hu3 hu6 hgate hgateS rfl
    (preCodeW n L) st mid (30 * L + 43) hrun hbin hsup' hCb1 hG6 hUw

/-- **The explicit total constant.**  `C = 800045` covers the pass, the
sequencing and the guard: `800045 (nL + 1) >= (30 L + 43) + 1 +
800008 (nL + 1)` for `n >= 1`, `L >= 2`. -/
theorem e43_total_boundW {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr)
    (hsup : SupIn st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) g rr) :
    ∃ t K, Runs (.seq (preCodeW n L) (e43CodeW n L)) st t K ∧
      K ≤ 800045 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ := e43_total_runsW hF hL2 hu3 hu6 hgate h hsup
  refine ⟨t, 1 + (30 * L + 43) + K, hrun, ?_, hout⟩
  have hn0 : 0 < n := hF.hn0
  have hL0 : 0 < L := by omega
  have hnL1 : 1 ≤ n * L := (Nat.mul_pos hn0 hL0)
  have hLx : L ≤ n * L := by
    calc L = 1 * L := (one_mul L).symm
      _ ≤ n * L := Nat.mul_le_mul_right L hn0
  omega

/-- **The concrete instance.**  At `guardState` (the inhabitant of both
bundles) the assembled program runs in at most `800045 (nL + 1)` steps and
outputs `psiOK`. -/
theorem e43_total_runsW_at {n L u : ℕ} (hF : GateFacts n L u) (hL2 : 2 ≤ L)
    (h17 : L ≤ 17) (hu3 : 3 ≤ u) (hu6 : 6 ≤ u) (hgate : gate L u n = true)
    (g : DNARead L) (rr : Fin n → DNARead L) :
    ∃ t K,
      Runs (.seq (preCodeW n L) (e43CodeW n L))
        (guardState n L u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
          (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) t K ∧
      K ≤ 800045 * (n * L + 1) ∧
      regVal t outOK = (if psiOK hF.hn0 (by omega) hL2 u g rr then 1 else 0) := by
  have hB2 : 2 * 56 ^ (L - 1) < 2 ^ width n L :=
    AssemblyP1.Noisy5BLGuardRAM15.b2_lt_width hF.hW h17
  exact e43_total_boundW hF hL2 hu3 hu6 hgate
    (guardIn20W_at (B2 := 2 * 56 ^ (L - 1)) hF hL2)
    (supIn_at hF hL2 hB2)

end AssemblyP1.Noisy5BLGuardRAM37
