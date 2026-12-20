import AssemblyP1.Noisy5BLGuardRAM37

/-!
# Preprocessing the derived tables of the guard, part 4: the letter
accumulators at `n L + 4` (#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM37.lean` carried both guard input bundles through
the proved genome pass and gave the explicit E43 total constant, with the
letter accumulators still a prepared input.  This module builds them:

* `outerBody_runs_disj`: the one-read body of the letter pass with the
  read/count arrangement as a disjunction (the library version only allows
  the count table above the reads, which is impossible when the count table
  is the guard's own `cb = 17` below the read region);
* `ReadsMem_frame_disj`: the corresponding read-frame lemma;
* `letterPassAt_runs`: the letter pass at an arbitrary count/sum/square base
  with the reads at `rb`, so the accumulators can be written directly at
  `n L + 4` and `n L + 8`;
* `zero4_runs`: a four-cell zeroing block;
* `letterAccCode` and `letterAcc_runs`: the register setup from the bundle
  cells (`ldList`), the zeroing of the count table and of the accumulator
  cells, the letter pass, and the genome pass `preCodeW` afterwards, with an
  explicit total cost.

The `(Q)` table and the scratch constants are still prepared inputs; E43
stays OPEN as a milestone item.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM38

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne rAdr rPtr rBase rCnt rTmp rA rAdr2 rTmp2
  rN rI rSumBase rSqBase rA2
  ReadsFlat ReadsMem CntMem AccMem innerCode innerBody innerStep setupCode outerCode
  outerBody letterPass encode_ne readsMem_ofFn regVal_write UWordFits sumL sqL
  sumL_ofFn sqL_ofFn sumL_le sqL_le readCount_le
  innerCode_runs afterCode_runs innerCode_preserves setup_runs regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_sub_val
  regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM14 (rL regVal_exec_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def load_memVal memVal_store_same
  memVal_store_other lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec rLdTmp)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardRAM35 (update4_zero update4_zero_other encode_zero)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The one-read body with a disjunctive read/count arrangement -/

/-- **The one-read body at a disjunctive arrangement.**  `outerBody_runs`
requires `start + L ≤ cb`; here the count table may also lie below the read,
which is what the concrete layout needs (`cb = 17` under `rb`). -/
theorem outerBody_runs_disj {w L : ℕ} (s : State w) (Y : DNARead L)
    (start cb sb qb i nn : ℕ) (sums sqs : DNA → ℕ)
    (hLw : L < 2 ^ w) (hstart : start + L < 2 ^ w)
    (hdisjRead : start + L ≤ cb ∨ cb + 4 ≤ start)
    (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)
    (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)
    (hLr : regVal s rL = L) (hNreg : regVal s rN = nn)
    (hPtr : regVal s rPtr = start) (hI : regVal s rI = i)
    (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)
    (hSqB : regVal s rSqBase = qb) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cb (fun _ => 0)) (hAcc : AccMem s sb qb sums sqs)
    (hRead : ∀ t : Fin L, s.mem (encode w (start + t.val)) = encode w (Y t).val)
    (hcsB : ∀ b : DNA, sums b + readCount Y b < 2 ^ w)
    (hqsB : ∀ b : DNA, sqs b + (readCount Y b) ^ 2 < 2 ^ w)
    (hc2 : L * L < 2 ^ w) (h4w : 4 < 2 ^ w) :
    ∃ t, Runs outerBody s t (16 * L + 135) ∧
      regVal t rI = i - 1 ∧ regVal t rPtr = start + L ∧
      AccMem t sb qb (fun b => sums b + readCount Y b) (fun b => sqs b + (readCount Y b) ^ 2) ∧
      CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧
      regVal t rL = L ∧ regVal t rN = nn ∧
      (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
        (∀ b : DNA, x ≠ encode w (sb + b.val)) →
        (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x) := by
  -- A: mov rJ rL
  let tA := execBlock [.mov rJ rL] s
  have hA : Runs (block [.mov rJ rL]) s tA 3 := block_runs [.mov rJ rL] s
  have hAJ : regVal tA rJ = L := by
    have h : regVal tA rJ = (s.get rL).val := at_put_same s rJ _
    rw [h]; exact hLr
  have hAPtr : regVal tA rPtr = start :=
    (at_put_other s rJ rPtr _ (by decide)).trans hPtr
  have hACnt : regVal tA rCnt = cb :=
    (at_put_other s rJ rCnt _ (by decide)).trans hCntR
  have hASumB : regVal tA rSumBase = sb :=
    (at_put_other s rJ rSumBase _ (by decide)).trans hSumB
  have hASqB : regVal tA rSqBase = qb :=
    (at_put_other s rJ rSqBase _ (by decide)).trans hSqB
  have hAOne : regVal tA rOne = 1 :=
    (at_put_other s rJ rOne _ (by decide)).trans hOne
  have hAI : regVal tA rI = i :=
    (at_put_other s rJ rI _ (by decide)).trans hI
  have hAL : regVal tA rL = L :=
    (at_put_other s rJ rL _ (by decide)).trans hLr
  have hAN : regVal tA rN = nn :=
    (at_put_other s rJ rN _ (by decide)).trans hNreg
  have hAmem : tA.mem = s.mem := rfl
  -- B: inner loop
  obtain ⟨tB, hB, hBJ, hBPtr, hBCnt, hBCntR, hBOne, hBRead, hBAcc, hBFrame⟩ :=
    innerCode_runs tA Y start cb sb qb sums sqs hLw hstart hcb4 hdisjRead
      hCS hCQ hsb4 hqb4 hAJ hAPtr hCnt0 hACnt hAOne hRead hAcc
  have hBSumB : regVal tB rSumBase = sb :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hASumB
  have hBSqB : regVal tB rSqBase = qb :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hASqB
  have hBL : regVal tB rL = L :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hAL
  have hBN : regVal tB rN = nn :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hAN
  have hBI : regVal tB rI = i :=
    (regVal_of_preserves hB (innerCode_preserves (by decide) (by decide) (by decide)
      (by decide) (by decide))).trans hAI
  -- C: imm rA2 4
  let tC := execBlock [.imm rA2 4] tB
  have hC : Runs (block [.imm rA2 4]) tB tC 3 := block_runs [.imm rA2 4] tB
  have hCA2 : regVal tC rA2 = 4 := by
    have h : regVal tC rA2 = (encode w 4).val := at_put_same tB rA2 _
    rw [h]
    exact encode_exact w 4 h4w
  have hCCnt : regVal tC rCnt = cb :=
    (at_put_other tB rA2 rCnt _ (by decide)).trans hBCntR
  have hCSumB : regVal tC rSumBase = sb :=
    (at_put_other tB rA2 rSumBase _ (by decide)).trans hBSumB
  have hCSqB : regVal tC rSqBase = qb :=
    (at_put_other tB rA2 rSqBase _ (by decide)).trans hBSqB
  have hCOne : regVal tC rOne = 1 :=
    (at_put_other tB rA2 rOne _ (by decide)).trans hBOne
  have hCPtr : regVal tC rPtr = start + L :=
    (at_put_other tB rA2 rPtr _ (by decide)).trans hBPtr
  have hCI : regVal tC rI = i :=
    (at_put_other tB rA2 rI _ (by decide)).trans hBI
  have hCL : regVal tC rL = L :=
    (at_put_other tB rA2 rL _ (by decide)).trans hBL
  have hCN : regVal tC rN = nn :=
    (at_put_other tB rA2 rN _ (by decide)).trans hBN
  have hCmem : tC.mem = tB.mem := rfl
  -- D: accumulation loop
  obtain ⟨tD, hD, hDA2, hDCnt, hDAcc, hDOne, hDFrame, hDPres⟩ :=
    afterCode_runs tC cb sb qb sums sqs (readCount Y) hCA2 hCCnt hCSumB hCSqB hCOne
      hBCnt hBAcc ⟨Or.inl hCS, Or.inl hCQ, Or.inl hSQ⟩ hcb4 hsb4 hqb4
      (fun b => lt_of_le_of_lt (readCount_le Y b) hLw) hcsB
      (fun b => lt_of_le_of_lt (Nat.mul_le_mul (readCount_le Y b) (readCount_le Y b)) hc2)
      hqsB
  have hDPtr : regVal tD rPtr = start + L :=
    (hDPres rPtr (by decide)).trans hCPtr
  have hDCntR : regVal tD rCnt = cb :=
    (hDPres rCnt (by decide)).trans hCCnt
  have hDSumB : regVal tD rSumBase = sb :=
    (hDPres rSumBase (by decide)).trans hCSumB
  have hDSqB : regVal tD rSqBase = qb :=
    (hDPres rSqBase (by decide)).trans hCSqB
  have hDL : regVal tD rL = L :=
    (hDPres rL (by decide)).trans hCL
  have hDN : regVal tD rN = nn :=
    (hDPres rN (by decide)).trans hCN
  have hDI : regVal tD rI = i :=
    (hDPres rI (by decide)).trans hCI
  -- E: sub rI
  let tE := execBlock [.bin .sub rI rI rOne] tD
  have hE : Runs (block [.bin .sub rI rI rOne]) tD tE 3 :=
    block_runs [.bin .sub rI rI rOne] tD
  have hEI : regVal tE rI = i - 1 := by
    have h : regVal tE rI = (Bin.sub.eval (tD.get rI) (tD.get rOne)).val :=
      at_put_same tD rI _
    rw [h]
    show (CleanRAMArithmetic.sub (tD.get rI) (tD.get rOne)).val = _
    rw [sub_exact]
    change regVal tD rI - regVal tD rOne = _
    rw [hDI, hDOne]
  have hEPtr : regVal tE rPtr = start + L :=
    (at_put_other tD rI rPtr _ (by decide)).trans hDPtr
  have hEOne : regVal tE rOne = 1 :=
    (at_put_other tD rI rOne _ (by decide)).trans hDOne
  have hECnt : regVal tE rCnt = cb :=
    (at_put_other tD rI rCnt _ (by decide)).trans hDCntR
  have hESumB : regVal tE rSumBase = sb :=
    (at_put_other tD rI rSumBase _ (by decide)).trans hDSumB
  have hESqB : regVal tE rSqBase = qb :=
    (at_put_other tD rI rSqBase _ (by decide)).trans hDSqB
  have hEL : regVal tE rL = L :=
    (at_put_other tD rI rL _ (by decide)).trans hDL
  have hEN : regVal tE rN = nn :=
    (at_put_other tD rI rN _ (by decide)).trans hDN
  have hEmem : tE.mem = tD.mem := rfl
  have hm0 : Runs outerBody s tE
      (1 + 3 + (1 + (16 * L + 1) + (1 + 3 + (1 + 121 + 3)))) :=
    Runs.seq hA (Runs.seq hB (Runs.seq hC (Runs.seq hD hE)))
  have hm : Runs outerBody s tE (16 * L + 135) := by
    have hcost : (1 + 3 + (1 + (16 * L + 1) + (1 + 3 + (1 + 121 + 3)))) = 16 * L + 135 := by ring
    rwa [hcost] at hm0
  refine ⟨tE, hm, hEI, hEPtr, hDAcc, hDCnt, hEOne, hECnt, hESumB, hESqB, hEL, hEN, ?_⟩
  intro x hc hs hq
  rw [hEmem, hDFrame x hc hs hq, hCmem, hBFrame x hc, hAmem]

/-! ## 2. The read frame with disjunctive read/base arrangements -/

/-- **The read frame at disjunctive arrangements.**  `ReadsMem_frame` requires
the reads to lie below all three bases; here each of the count table, the
sums and the square sums may lie either above or below the reads. -/
theorem ReadsMem_frame_disj {w L : ℕ} {s t : State w} {cb sb qb : ℕ}
    (hframe : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
      (∀ b : DNA, x ≠ encode w (sb + b.val)) →
      (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x)
    (hcb : ∀ b : DNA, cb + b.val < 2 ^ w) (hsb : ∀ b : DNA, sb + b.val < 2 ^ w)
    (hqb : ∀ b : DNA, qb + b.val < 2 ^ w) :
    ∀ {rs : List (DNARead L)} {start : ℕ},
      (start + rs.length * L ≤ cb ∨ cb + 4 ≤ start) →
      (start + rs.length * L ≤ sb ∨ sb + 4 ≤ start) →
      (start + rs.length * L ≤ qb ∨ qb + 4 ≤ start) →
      start + rs.length * L < 2 ^ w → ReadsMem s start rs → ReadsMem t start rs
  | [], _, _, _, _, _, _ => trivial
  | Y :: rs, start, hle, hse, hqe, hlt, hRead => by
      obtain ⟨hY, hRest⟩ := hRead
      have hlen : (Y :: rs).length * L = L + rs.length * L := by
        simp only [List.length_cons, Nat.add_mul, one_mul]
        ring
      refine ⟨?_, ?_⟩
      · intro j
        have hjlt : start + j.val < 2 ^ w := by
          rw [hlen] at hlt
          have := j.isLt
          omega
        have hne (b : DNA) : start + j.val ≠ cb + b.val := by
          rcases hle with h | h
          · rw [hlen] at h; have := j.isLt; have := b.isLt; omega
          · have := j.isLt; have := b.isLt; omega
        have hne' (b : DNA) : start + j.val ≠ sb + b.val := by
          rcases hse with h | h
          · rw [hlen] at h; have := j.isLt; have := b.isLt; omega
          · have := j.isLt; have := b.isLt; omega
        have hne'' (b : DNA) : start + j.val ≠ qb + b.val := by
          rcases hqe with h | h
          · rw [hlen] at h; have := j.isLt; have := b.isLt; omega
          · have := j.isLt; have := b.isLt; omega
        have h1 : ∀ b : DNA, encode w (start + j.val) ≠ encode w (cb + b.val) :=
          fun b => encode_ne hjlt (hcb b) (hne b)
        have h2 : ∀ b : DNA, encode w (start + j.val) ≠ encode w (sb + b.val) :=
          fun b => encode_ne hjlt (hsb b) (hne' b)
        have h3 : ∀ b : DNA, encode w (start + j.val) ≠ encode w (qb + b.val) :=
          fun b => encode_ne hjlt (hqb b) (hne'' b)
        rw [hframe _ h1 h2 h3]
        exact hY j
      · apply ReadsMem_frame_disj hframe hcb hsb hqb (rs := rs) (start := start + L)
        · rcases hle with h | h
          · left; rw [hlen] at h; omega
          · right; omega
        · rcases hse with h | h
          · left; rw [hlen] at h; omega
          · right; omega
        · rcases hqe with h | h
          · left; rw [hlen] at h; omega
          · right; omega
        · rw [hlen] at hlt
          omega
        · exact hRest

/-! ## 3. The letter pass at arbitrary bases -/

/-- **The letter pass at arbitrary count/sum/square bases.**  `letterPass_runs`
is tied to the read base (`rb + n L`, `rb + n L + 4`, `rb + n L + 8`); here the
three bases are parameters, each merely disjoint from the read region. -/
theorem letterPassAt_runs {w L n : ℕ} (s : State w) (r : Fin n → DNARead L)
    (rb cb sb qb : ℕ)
    (hLw : L < 2 ^ w) (hstartAll : rb + n * L + L < 2 ^ w) (h4w : 4 < 2 ^ w)
    (hfitS : n * L + L < 2 ^ w) (hfitQ : n * (L * L) + L * L < 2 ^ w)
    (hfit2 : L * L < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hdisjC : rb + n * L ≤ cb ∨ cb + 4 ≤ rb)
    (hdisjS : rb + n * L ≤ sb ∨ sb + 4 ≤ rb)
    (hdisjQ : rb + n * L ≤ qb ∨ qb + 4 ≤ rb)
    (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)
    (hCS : cb + 4 ≤ sb) (hCQ : cb + 4 ≤ qb) (hSQ : sb + 4 ≤ qb)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hBase : regVal s rBase = rb)
    (hCntR : regVal s rCnt = cb) (hSumB : regVal s rSumBase = sb)
    (hSqB : regVal s rSqBase = qb)
    (hReads : ReadsFlat s rb r) (hCnt0 : CntMem s cb (fun _ => 0))
    (hAcc0 : AccMem s sb qb (fun _ => 0) (fun _ => 0)) :
    ∃ t, Runs letterPass s t (16 * (n * L) + 136 * n + 13) ∧
      AccMem t sb qb (letterSum r) (letterSqSum r) ∧
      CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧
      regVal t rL = L ∧ regVal t rI = 0 ∧ regVal t rN = n := by
  obtain ⟨t0, hsetup, hI0, hJ0, hPtr0, hOne0, hCntR0, hSumB0, hSqB0, hL0, hN0, _hBase0,
      hmem0⟩ :=
    setup_runs s n L rb cb sb qb hN hLr hBase hCntR hSumB hSqB hw1
  have hReads0 : ReadsFlat t0 rb r := by
    intro i j
    rw [hmem0]
    exact hReads i j
  have hCnt00 : CntMem t0 cb (fun _ => 0) := by
    intro b
    rw [hmem0]
    exact hCnt0 b
  have hAcc00 : AccMem t0 sb qb (fun _ => 0) (fun _ => 0) := by
    constructor
    · intro b
      rw [hmem0]
      exact hAcc0.1 b
    · intro b
      rw [hmem0]
      exact hAcc0.2 b
  have readsMem0 : ReadsMem t0 rb (List.ofFn r) := readsMem_ofFn hReads0
  have aux : ∀ (rs : List (DNARead L)) (done : List (DNARead L)) (s : State w),
      done ++ rs = List.ofFn r → regVal s rI = rs.length →
      regVal s rPtr = rb + done.length * L → regVal s rCnt = cb →
      regVal s rSumBase = sb → regVal s rSqBase = qb →
      regVal s rL = L → regVal s rN = n → regVal s rOne = 1 →
      CntMem s cb (fun _ => 0) →
      AccMem s sb qb (fun a => sumL done a) (fun a => sqL done a) →
      ReadsMem s (rb + done.length * L) rs →
      ∃ t, Runs outerCode s t ((16 * L + 136) * rs.length + 1) ∧
        AccMem t sb qb (letterSum r) (letterSqSum r) ∧
        CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧
        regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧
        regVal t rL = L ∧ regVal t rI = 0 ∧ regVal t rN = n := by
    intro rs
    induction rs with
    | nil =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hNr hOne hCnt0 hAcc _hReads
        have hdone' : done = List.ofFn r := by simpa using hdone
        have hf1 : (fun a => sumL done a) = letterSum r :=
          funext fun a => by rw [hdone']; exact sumL_ofFn r a
        have hf2 : (fun a => sqL done a) = letterSqSum r :=
          funext fun a => by rw [hdone']; exact sqL_ofFn r a
        rw [hf1, hf2] at hAcc
        exact ⟨s, Runs.done hI, hAcc, hCnt0, hOne, hCntR, hSumB, hSqB, hLr, hI, hNr⟩
    | cons Y rs ih =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hNr hOne hCnt0 hAcc hReads
        obtain ⟨hYwords, hRest⟩ := hReads
        have hlen : done.length + (Y :: rs).length = n := by
          have h := congrArg List.length hdone
          simpa using h
        have hdn : done.length + 1 ≤ n := by
          have h := hlen
          simp only [List.length_cons] at h
          omega
        have hstartL : (rb + done.length * L) + L ≤ cb ∨ cb + 4 ≤ (rb + done.length * L) := by
          rcases hdisjC with h | h
          · left
            have h1 : (done.length + 1) * L ≤ n * L := Nat.mul_le_mul_right L hdn
            have h2 : (rb + done.length * L) + L = rb + (done.length + 1) * L := by ring
            omega
          · right
            omega
        obtain ⟨t1, hOuter, hI1, hPtr1, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1,
            hL1, hN1, hFrame1⟩ :=
          outerBody_runs_disj s Y (rb + done.length * L) cb sb qb
            ((Y :: rs).length) n (fun a => sumL done a) (fun a => sqL done a)
            hLw (by
              have h1 : (done.length + 1) * L ≤ n * L := Nat.mul_le_mul_right L hdn
              have h2 : rb + done.length * L + L = rb + (done.length + 1) * L := by ring
              omega)
            hstartL hcb4 hsb4 hqb4
            hCS hCQ hSQ hLr hNr hPtr hI hCntR hSumB hSqB hOne
            hCnt0 hAcc hYwords
            (fun b => by
              show sumL done b + readCount Y b < 2 ^ w
              have h1 := sumL_le done b
              have h2 := readCount_le Y b
              have h3 : done.length * L ≤ n * L := Nat.mul_le_mul_right L (by omega)
              omega)
            (fun b => by
              show sqL done b + (readCount Y b) ^ 2 < 2 ^ w
              have h1 := sqL_le done b
              have h2 : (readCount Y b) ^ 2 ≤ L * L := by
                rw [pow_two (readCount Y b)]
                exact Nat.mul_le_mul (readCount_le Y b) (readCount_le Y b)
              have h3 : done.length * (L * L) ≤ n * (L * L) :=
                Nat.mul_le_mul_right (L * L) (by omega)
              omega)
            hfit2 h4w
        have hAcc1' : AccMem t1 sb qb
            (fun a => sumL (done ++ [Y]) a) (fun a => sqL (done ++ [Y]) a) := by
          obtain ⟨hA1, hA2⟩ := hAcc1
          refine ⟨fun b => ?_, fun b => ?_⟩
          · rw [hA1 b]
            congr 1
            simp [sumL]
          · rw [hA2 b]
            congr 1
            simp [sqL]
        have hRest1 : ReadsMem t1 (rb + (done ++ [Y]).length * L) rs := by
          have hlen2 : rb + (done ++ [Y]).length * L = rb + done.length * L + L := by
            simp
            ring
          rw [hlen2]
          have hstartEq : (rb + done.length * L + L) + rs.length * L = rb + n * L := by
            have h2 : done.length + rs.length + 1 = n := by
              have h := hlen
              simp only [List.length_cons] at h
              omega
            calc (rb + done.length * L + L) + rs.length * L
                = rb + (done.length + rs.length + 1) * L := by ring
              _ = rb + n * L := by rw [h2]
          have key : ∀ k : ℕ, (rb + n * L ≤ k ∨ k + 4 ≤ rb) →
              ((rb + done.length * L + L) + rs.length * L ≤ k ∨
                k + 4 ≤ rb + done.length * L + L) := by
            intro k hk
            rw [hstartEq]
            rcases hk with h | h
            · left; exact h
            · right; omega
          exact ReadsMem_frame_disj hFrame1
            (fun b => by have := b.isLt; omega) (fun b => by have := b.isLt; omega)
            (fun b => by have := b.isLt; omega)
            (key cb hdisjC) (key sb hdisjS) (key qb hdisjQ) (by rw [hstartEq]; omega) hRest
        have hI1' : regVal t1 rI = rs.length := by
          rw [hI1]
          simp
        have hPtr1' : regVal t1 rPtr = rb + (done ++ [Y]).length * L := by
          rw [hPtr1]
          simp
          ring
        obtain ⟨t2, hRest2, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hI2, hN2⟩ :=
          ih (done ++ [Y]) t1 (by rw [List.append_assoc]; exact hdone) hI1' hPtr1'
            hCntR1 hSumB1 hSqB1 hL1 hN1 hOne1 hCnt1 hAcc1' hRest1
        have hne : (s.get rI).val ≠ 0 := by
          intro hh
          have h0 : regVal s rI = 0 := hh
          rw [hI] at h0
          simp at h0
        have hm0 : Runs outerCode s t2
            (1 + (16 * L + 135) + ((16 * L + 136) * rs.length + 1)) :=
          Runs.more hne hOuter hRest2
        have hm : Runs outerCode s t2 ((16 * L + 136) * (Y :: rs).length + 1) := by
          have hcost : (1 + (16 * L + 135) + ((16 * L + 136) * rs.length + 1)) =
              (16 * L + 136) * (Y :: rs).length + 1 := by
            simp only [List.length_cons]
            ring
          rwa [hcost] at hm0
        exact ⟨t2, hm, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hI2, hN2⟩
  have hAccInit : AccMem t0 sb qb
      (fun a => sumL ([] : List (DNARead L)) a) (fun a => sqL ([] : List (DNARead L)) a) := by
    simpa [sumL, sqL] using hAcc00
  obtain ⟨t1, houter, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hI1, hN1⟩ :=
    aux (List.ofFn r) [] t0 (by simp)
      (by rw [hI0]; simp) (by simpa using hPtr0) hCntR0 hSumB0 hSqB0 hL0 hN0 hOne0
      hCnt00 hAccInit (by simpa using readsMem0)
  have hm0 : Runs letterPass s t1 (1 + 11 + ((16 * L + 136) * (List.ofFn r).length + 1)) :=
    Runs.seq hsetup houter
  have hm : Runs letterPass s t1 (16 * (n * L) + 136 * n + 13) := by
    have hcost : (1 + 11 + ((16 * L + 136) * (List.ofFn r).length + 1)) =
        16 * (n * L) + 136 * n + 13 := by
      rw [List.length_ofFn]
      ring
    rwa [hcost] at hm0
  exact ⟨t1, hm, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hI1, hN1⟩

/-! ## 4. A four-cell zeroing block -/

/-- Zero the four cells `rAdr`, `rAdr+1`, `rAdr+2`, `rAdr+3` (the pointer
advances). -/
def zero4 : List Instr :=
  [.store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp]

theorem zero4_length : zero4.length = 7 := rfl

/-- **The four-cell zeroing block.**  With `rAdr = b`, `rOne = 1` and
`rTmp = 0`, the block zeroes `[b, b+4)` in 15 steps, leaves `rAdr = b + 3`
and changes nothing outside `[b, b+4)`. -/
theorem zero4_runs {w : ℕ} (s : State w) (b : ℕ)
    (hAdr : regVal s rAdr = b) (hOne : regVal s rOne = 1) (hTmp : regVal s rTmp = 0)
    (hb4 : b + 4 ≤ 2 ^ w) :
    ∃ t, Runs (block zero4) s t 15 ∧
      (∀ a : DNA, memVal t (b + a.val) = 0) ∧
      regVal t rAdr = b + 3 ∧ regVal t rOne = 1 ∧ regVal t rTmp = 0 ∧
      (∀ x, x < 2 ^ w → ¬(b ≤ x ∧ x < b + 4) → memVal t x = memVal s x) := by
  have hb : b < 2 ^ w := by omega
  let b0 := (Instr.store rAdr rTmp).exec s
  let b1 := (Instr.bin .add rAdr rAdr rOne).exec b0
  let b2 := (Instr.store rAdr rTmp).exec b1
  let b3 := (Instr.bin .add rAdr rAdr rOne).exec b2
  let b4 := (Instr.store rAdr rTmp).exec b3
  let b5 := (Instr.bin .add rAdr rAdr rOne).exec b4
  let b6 := (Instr.store rAdr rTmp).exec b5
  have hrun : Runs (block zero4) s b6 15 := by
    have h := block_runs zero4 s
    have he : execBlock zero4 s = b6 := rfl
    rw [he, zero4_length] at h
    exact h
  have h0adr : regVal b0 rAdr = b := by
    show regVal (s.write (s.get rAdr) (s.get rTmp)) rAdr = b
    rw [regVal_write]
    exact hAdr
  have h0one : regVal b0 rOne = 1 := by
    show regVal (s.write (s.get rAdr) (s.get rTmp)) rOne = 1
    rw [regVal_write]
    exact hOne
  have h0tmp : regVal b0 rTmp = 0 := by
    show regVal (s.write (s.get rAdr) (s.get rTmp)) rTmp = 0
    rw [regVal_write]
    exact hTmp
  have h1adr : regVal b1 rAdr = b + 1 :=
    bin_add_val b0 rAdr rAdr rOne b 1 h0adr h0one (by omega)
  have h1one : regVal b1 rOne = 1 :=
    (regVal_exec_of_preserves b0 (Instr.bin .add rAdr rAdr rOne) rOne (by decide)).trans h0one
  have h1tmp : regVal b1 rTmp = 0 :=
    (regVal_exec_of_preserves b0 (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)).trans h0tmp
  have h2adr : regVal b2 rAdr = b + 1 := by
    show regVal (b1.write (b1.get rAdr) (b1.get rTmp)) rAdr = b + 1
    rw [regVal_write]
    exact h1adr
  have h2one : regVal b2 rOne = 1 := by
    show regVal (b1.write (b1.get rAdr) (b1.get rTmp)) rOne = 1
    rw [regVal_write]
    exact h1one
  have h2tmp : regVal b2 rTmp = regVal b1 rTmp := by
    show regVal (b1.write (b1.get rAdr) (b1.get rTmp)) rTmp = regVal b1 rTmp
    rw [regVal_write]
  have h3adr : regVal b3 rAdr = b + 2 :=
    bin_add_val b2 rAdr rAdr rOne (b + 1) 1 h2adr h2one (by omega)
  have h3one := (regVal_exec_of_preserves b2 (Instr.bin .add rAdr rAdr rOne) rOne (by decide)).trans h2one
  have h3tmp : regVal b3 rTmp = 0 :=
    (regVal_exec_of_preserves b2 (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)).trans
      (h2tmp.trans h1tmp)
  have h4adr : regVal b4 rAdr = b + 2 := by
    show regVal (b3.write (b3.get rAdr) (b3.get rTmp)) rAdr = b + 2
    rw [regVal_write]
    exact h3adr
  have h4one : regVal b4 rOne = 1 := by
    show regVal (b3.write (b3.get rAdr) (b3.get rTmp)) rOne = 1
    rw [regVal_write]
    exact h3one
  have h5adr : regVal b5 rAdr = b + 3 :=
    bin_add_val b4 rAdr rAdr rOne (b + 2) 1 h4adr h4one (by omega)
  have hm0 : b0.mem = Function.update s.mem (encode w b) 0 := by
    show (s.write (s.get rAdr) (s.get rTmp)).mem = _
    rw [get_of_regVal s rAdr b hAdr hb, get_of_regVal s rTmp 0 hTmp (Nat.two_pow_pos w),
      encode_zero]
    rfl
  have hm1 : b1.mem = b0.mem := rfl
  have hm2 : b2.mem = Function.update b1.mem (encode w (b + 1)) 0 := by
    show (b1.write (b1.get rAdr) (b1.get rTmp)).mem = _
    rw [get_of_regVal b1 rAdr (b + 1) h1adr (by omega),
      get_of_regVal b1 rTmp 0 h1tmp (Nat.two_pow_pos w), encode_zero]
    rfl
  have hm3 : b3.mem = b2.mem := rfl
  have hm4 : b4.mem = Function.update b3.mem (encode w (b + 2)) 0 := by
    show (b3.write (b3.get rAdr) (b3.get rTmp)).mem = _
    rw [get_of_regVal b3 rAdr (b + 2) h3adr (by omega),
      get_of_regVal b3 rTmp 0 h3tmp (Nat.two_pow_pos w), encode_zero]
    rfl
  have hm5 : b5.mem = b4.mem := rfl
  have h6mem : b6.mem = Function.update (Function.update (Function.update
      (Function.update s.mem (encode w b) 0) (encode w (b + 1)) 0)
      (encode w (b + 2)) 0) (encode w (b + 3)) 0 := by
    show (b5.write (b5.get rAdr) (b5.get rTmp)).mem = _
    have h5tmp : regVal b5 rTmp = 0 :=
      (regVal_exec_of_preserves b4 (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)).trans
        ((regVal_write b3 _ _ rTmp).trans h3tmp)
    rw [get_of_regVal b5 rAdr (b + 3) h5adr (by omega),
      get_of_regVal b5 rTmp 0 h5tmp (Nat.two_pow_pos w), encode_zero]
    show Function.update b5.mem (encode w (b + 3)) 0 = _
    rw [show b5.mem = b4.mem from rfl, hm4, hm3, hm2, hm1, hm0]
  refine ⟨b6, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have ha : a.val < 4 := a.isLt
    show (b6.mem (encode w (b + a.val))).val = 0
    rw [h6mem]
    exact congrArg Fin.val (update4_zero s.mem b (b + a.val) hb4 (by omega) (by omega) (by omega))
  · show regVal (b5.write (b5.get rAdr) (b5.get rTmp)) rAdr = b + 3
    rw [regVal_write]
    exact h5adr
  · have hpresOne : preserves rOne (block zero4) := preserves_block rOne zero4 (by decide)
    exact (regVal_of_preserves hrun hpresOne).trans hOne
  · have hpresTmp : preserves rTmp (block zero4) := preserves_block rTmp zero4 (by decide)
    exact (regVal_of_preserves hrun hpresTmp).trans hTmp
  · intro x hx hout
    show (b6.mem (encode w x)).val = (s.mem (encode w x)).val
    rw [h6mem]
    exact congrArg Fin.val (update4_zero_other s.mem b x hb4 hx hout)

/-! ## 5. The concrete instance: the accumulators at `n L + 4` -/

/-- **The letter pass at the guard's bases.**  With the count table at
`cb = 17`, the sums at `n L + 4` and the square sums at `n L + 8`, the letter
pass builds the guard's accumulator predicate `AccMem ... (letterSum rr)
(letterSqSum rr)` in `16 (n L) + 136 n + 13` steps.  The register bases are
the only inputs left (the register setup is separate). -/
theorem letterPassAt_concrete {n L u : ℕ} (hLa : LayoutW n L u)
    (hF : UWordFits n L) (hnL : 17 ≤ n * L)
    (s : State (width n L)) (rr : Fin n → DNARead L) (rb : ℕ)
    (hSb : SBw n L + 32 ≤ rb) (hRbW : rb + n * L + L < 2 ^ width n L)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hBase : regVal s rBase = rb)
    (hCntR : regVal s rCnt = 17) (hSumB : regVal s rSumBase = n * L + 4)
    (hSqB : regVal s rSqBase = n * L + 8)
    (hReads : ReadsFlat s rb rr) (hCnt0 : CntMem s 17 (fun _ => 0))
    (hAcc0 : AccMem s (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0)) :
    ∃ t, Runs letterPass s t (16 * (n * L) + 136 * n + 13) ∧
      AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) ∧
      CntMem t 17 (fun _ => 0) ∧ regVal t rOne = 1 ∧
      regVal t rCnt = 17 ∧ regVal t rSumBase = n * L + 4 ∧
      regVal t rSqBase = n * L + 8 ∧ regVal t rL = L ∧ regVal t rI = 0 ∧
      regVal t rN = n := by
  have h12 : n * L + 12 ≤ rb := by
    have h1 : n * L + 12 ≤ SBw n L := hLa.hnL12_SB
    omega
  refine letterPassAt_runs s rr rb 17 (n * L + 4) (n * L + 8) hLa.hLW hRbW
    hF.h4w hF.hfitS hF.hfitQ hF.hfit2 hF.hw1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hN hLr hBase hCntR hSumB hSqB hReads hCnt0 hAcc0
  · right; omega
  · right; omega
  · right; omega
  · omega
  · exact hF.hsb4
  · exact hF.hqb4
  · omega
  · omega
  · omega

end AssemblyP1.Noisy5BLGuardRAM38
