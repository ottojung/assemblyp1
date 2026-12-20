import AssemblyP1.Noisy5BLGuardRAM38

/-!
# Preprocessing the derived tables of the guard, part 5: the register setup
and the zeroing of the letter accumulators (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM38.lean` proved the letter pass at arbitrary
count/sum/square bases (`letterPassAt_runs`) and its concrete instance at the
guard's bases (`letterPassAt_concrete`), plus the four-cell zeroing block
`zero4_runs`.  It left as prepared inputs the register setup from the bundle
cells, the zeroing of the count table and of the two accumulator regions, and
the assembly with `preCodeW`.  This module builds the first two:

* `letterSetup_runs`: an `ldList` prefix loads `rCnt`, `rSumBase`, `rSqBase`
  and `rBase` from `SBw + 0`, `SBw + 3`, `SBw + 4` and `cellRb`, the bundle
  cells, without touching memory;
* `zeroAll_runs`: the three `zero4` blocks at `cb`, `n * L + 4` and
  `n * L + 8`, with a reloaded address register between them, zero the count
  table and both letter accumulators and change nothing outside
  `[cb, cb+4) ∪ [n * L + 4, n * L + 12)`.

The assembly with `preCodeW` into `GuardIn20W`, the `(Q)` table and the
`56^(L-1)` loop are not yet done; the `(Q)` table and the scratch constants
remain prepared inputs and E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM39

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne rAdr rPtr rBase rCnt rTmp rA rAdr2 rTmp2
  rN rI rSumBase rSqBase rA2 ReadsFlat ReadsMem CntMem AccMem regVal_of_preserves
  letterPass outerCode encode_ne readsMem_ofFn sumL sqL sumL_ofFn sqL_ofFn sumL_le sqL_le
  readCount_le setup_runs UWordFits)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec ldList_preserves
  rLdTmp cellRb)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width nL_lt_SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardRAM35 (update4_zero update4_zero_other encode_zero)
open AssemblyP1.Noisy5BLGuardRAM36 (preCodeW preCodeW_runs)
open AssemblyP1.Noisy5BLGuardRAM37 (DataDisj guardIn20W_frame regVal_zero_one_of_runs
  PassFrame readsFlat_frame)
open AssemblyP1.Noisy5BLGuardRAM38 (zero4 zero4_length zero4_runs outerBody_runs_disj
  ReadsMem_frame_disj)
open AssemblyP1.Noisy5BLGuardPsi (GQ)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block run_frame)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 0. A generic `ldList` runner -/

/-- `ldList` as a `Runs` with its exact cost: it loads every listed register
from its cell and changes no memory. -/
theorem ldList_runs_of {w : ℕ} (s : State w) (xs : List (Reg × ℕ)) (v : Reg → ℕ)
    (K : ℕ) (hK : 4 * xs.length + 1 = K)
    (hnd : (xs.map Prod.fst).Nodup) (htmp : rLdTmp ∉ xs.map Prod.fst)
    (hfit : ∀ a, (∃ r, (r, a) ∈ xs) → a < 2 ^ w)
    (hm : ∀ r a, (r, a) ∈ xs → memVal s a = v r) :
    ∃ t, Runs (block (ldList xs)) s t K ∧
      (∀ r a, (r, a) ∈ xs → regVal t r = v r) ∧ t.mem = s.mem := by
  obtain ⟨h1, h2⟩ := ldList_spec s xs v hnd htmp hfit hm
  have hb := block_runs (ldList xs) s
  rw [ldList_length] at hb
  refine ⟨_, ?_, h1, h2⟩
  rwa [show 2 * (2 * xs.length) + 1 = K from by omega] at hb

/-! ## 1. The register setup from the bundle cells -/

/-- The setup prefix of the letter accumulator: the count base, the sum and
square-sum bases and the read base are read from the bundle cells. -/
def letterSetup (n L : ℕ) : List Instr :=
  ldList [(rCnt, SBw n L + 0), (rSumBase, SBw n L + 3),
    (rSqBase, SBw n L + 4), (rBase, cellRb)]

/-- **The register setup from explicit cells.**  `letterSetup` loads
`rCnt = cb`, `rSumBase = n L + 4`, `rSqBase = n L + 8` and `rBase = rb` in
`17` steps from the four cells and changes no memory. -/
theorem letterSetup_runs_of {n L : ℕ} {st : State (width n L)} {cb rb : ℕ}
    (hCb : memVal st (SBw n L + 0) = cb)
    (hNL4 : memVal st (SBw n L + 3) = n * L + 4)
    (hNL8 : memVal st (SBw n L + 4) = n * L + 8)
    (hRb : memVal st cellRb = rb) :
    ∃ t, Runs (block (letterSetup n L)) st t 17 ∧
      regVal t rCnt = cb ∧ regVal t rSumBase = n * L + 4 ∧
      regVal t rSqBase = n * L + 8 ∧ regVal t rBase = rb ∧ t.mem = st.mem := by
  have h0 : SBw n L + 0 < 2 ^ width n L := SBw_add_lt_width n L 0 (by norm_num)
  have h3 : SBw n L + 3 < 2 ^ width n L := SBw_add_lt_width n L 3 (by norm_num)
  have h4 : SBw n L + 4 < 2 ^ width n L := SBw_add_lt_width n L 4 (by norm_num)
  have hcell : cellRb < 2 ^ width n L := by
    unfold cellRb
    exact lt_pow_width (n := n) (L := L) (c := 3) (by norm_num)
  obtain ⟨hval, hmem0⟩ := ldList_spec st
    [(rCnt, SBw n L + 0), (rSumBase, SBw n L + 3), (rSqBase, SBw n L + 4),
      (rBase, cellRb)]
    (fun r => if r = rCnt then cb else if r = rSumBase then n * L + 4
      else if r = rSqBase then n * L + 8 else if r = rBase then rb else 0)
    (by show [rCnt, rSumBase, rSqBase, rBase].Nodup; decide)
    (by show rLdTmp ∉ [rCnt, rSumBase, rSqBase, rBase]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with h | h | h | h
      · obtain ⟨rfl, rfl⟩ := h; exact h0
      · obtain ⟨rfl, rfl⟩ := h; exact h3
      · obtain ⟨rfl, rfl⟩ := h; exact h4
      · obtain ⟨rfl, rfl⟩ := h; exact hcell)
    (by
      intro r a hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with h | h | h | h
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left rfl]
        exact hCb
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        exact hNL4
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
        exact hNL8
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl]
        exact hRb)
  let s0 := execBlock (ldList [(rCnt, SBw n L + 0), (rSumBase, SBw n L + 3),
    (rSqBase, SBw n L + 4), (rBase, cellRb)]) st
  have hrun : Runs (block (letterSetup n L)) st s0 17 := by
    have h := block_runs (letterSetup n L) st
    have he : execBlock (letterSetup n L) st = s0 := rfl
    have hl : (letterSetup n L).length = 8 := by rw [letterSetup, ldList_length]; rfl
    rw [he, hl] at h
    exact h
  refine ⟨s0, hrun, ?_, ?_, ?_, ?_, hmem0⟩
  · have := hval rCnt (SBw n L + 0) (by simp)
    rwa [ite_eq_left rfl] at this
  · have := hval rSumBase (SBw n L + 3) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_left rfl] at this
  · have := hval rSqBase (SBw n L + 4) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at this
  · have := hval rBase cellRb (by simp)
    rwa [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl] at this

/-- **The register setup.**  From the guard bundle. -/
theorem letterSetup_runs {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
    ∃ t, Runs (block (letterSetup n L)) st t 17 ∧
      regVal t rCnt = cb ∧ regVal t rSumBase = n * L + 4 ∧
      regVal t rSqBase = n * L + 8 ∧ regVal t rBase = rb ∧ t.mem = st.mem :=
  letterSetup_runs_of h.hCb h.hNL4 h.hNL8 h.hMemRb

/-! ## 2. The zeroing composition -/

/-- Zero the count table at `cb` and the two accumulator regions at
`n L + 4` and `n L + 8`: three `zero4` blocks with a reloaded address
register. -/
def zeroAll (n L : ℕ) : Code :=
  .seq (block (ldList [(rAdr, SBw n L + 0), (rTmp, SBw n L + 14), (rOne, SBw n L + 15)]))
    (.seq (block zero4)
      (.seq (block (ldList [(rAdr, SBw n L + 3)]))
        (.seq (block zero4)
          (.seq (block (ldList [(rAdr, SBw n L + 4)]))
            (block zero4)))))

/-- **The zeroing composition.**  From the guard bundle and `cb ≤ n L`, the
three zeroing blocks run in `73` steps, zero the count table at `cb` and both
letter accumulators, leave `rAdr = n L + 11`, `rTmp = 0`, `rOne = 1`, and
change nothing outside `[cb, cb+4) ∪ [n L+4, n L+12)`. -/
theorem zeroAll_runs {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr)
    (hCbNL : cb ≤ n * L) :
    ∃ t, Runs (zeroAll n L) st t 73 ∧
      CntMem t cb (fun _ => 0) ∧
      AccMem t (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0) ∧
      regVal t rAdr = n * L + 11 ∧ regVal t rTmp = 0 ∧ regVal t rOne = 1 ∧
      (∀ x, x < 2 ^ width n L → ¬(cb ≤ x ∧ x < cb + 4) →
        ¬(n * L + 4 ≤ x ∧ x < n * L + 12) → memVal t x = memVal st x) := by
  -- (A) rAdr = cb, rTmp = 0, rOne = 1
  obtain ⟨s1, hA, hAv, hAm⟩ :=
    ldList_runs_of st [(rAdr, SBw n L + 0), (rTmp, SBw n L + 14), (rOne, SBw n L + 15)]
      (fun r => if r = rAdr then cb else if r = rTmp then 0 else if r = rOne then 1 else 0)
      13 rfl
      (by show [rAdr, rTmp, rOne].Nodup; decide)
      (by show rLdTmp ∉ [rAdr, rTmp, rOne]; decide)
      (by
        intro a ha
        obtain ⟨r, hr⟩ := ha
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with h | h | h
        · obtain ⟨rfl, rfl⟩ := h; exact SBw_add_lt_width n L 0 (by norm_num)
        · obtain ⟨rfl, rfl⟩ := h; exact SBw_add_lt_width n L 14 (by norm_num)
        · obtain ⟨rfl, rfl⟩ := h; exact SBw_add_lt_width n L 15 (by norm_num))
      (by
        intro r a hr
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with h | h | h
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_left rfl]
          exact h.hCb
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_right (by decide), ite_eq_left rfl]
          exact h.hZero
        · obtain ⟨rfl, rfl⟩ := h
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
          exact h.hOnev)
  have hAadr : regVal s1 rAdr = cb := by
    have := hAv rAdr (SBw n L + 0) (by simp)
    rwa [ite_eq_left rfl] at this
  have hAtmp : regVal s1 rTmp = 0 := by
    have := hAv rTmp (SBw n L + 14) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_left rfl] at this
  have hAone : regVal s1 rOne = 1 := by
    have := hAv rOne (SBw n L + 15) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at this
  -- (B) zero the count table
  obtain ⟨s2, hB, hBz, hBadr, hBone, hBtmp, hBfr⟩ :=
    zero4_runs s1 cb hAadr hAone hAtmp h.hCb4
  have hSB : n * L + 4 < SBw n L := nL_lt_SBw n L
  have hcell3 : memVal s2 (SBw n L + 3) = n * L + 4 := by
    rw [hBfr _ (SBw_add_lt_width n L 3 (by norm_num)) (by omega), memVal_congr hAm]
    exact h.hNL4
  -- (C) rAdr = n L + 4
  obtain ⟨s3, hC, hCv, hCm⟩ :=
    ldList_runs_of s2 [(rAdr, SBw n L + 3)] (fun _ => n * L + 4) 5 rfl
      (by simp) (by show rLdTmp ∉ [rAdr]; decide)
      (by
        intro a ha
        obtain ⟨r, hr⟩ := ha
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact SBw_add_lt_width n L 3 (by norm_num))
      (by
        intro r a hr
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hcell3)
  have hCadr : regVal s3 rAdr = n * L + 4 := hCv rAdr (SBw n L + 3) (by simp)
  have hCone : regVal s3 rOne = 1 :=
    (regVal_of_preserves hC (ldList_preserves _ (by decide) (by show rOne ∉ [rAdr]; decide))).trans hBone
  have hCtmp : regVal s3 rTmp = 0 :=
    (regVal_of_preserves hC (ldList_preserves _ (by decide) (by show rTmp ∉ [rAdr]; decide))).trans hBtmp
  -- (D) zero the sums
  obtain ⟨s4, hD, hDz, hDadr, hDone, hDtmp, hDfr⟩ :=
    zero4_runs s3 (n * L + 4) hCadr hCone hCtmp (by have := h.hAccW; omega)
  have hcell4 : memVal s4 (SBw n L + 4) = n * L + 8 := by
    rw [hDfr _ (SBw_add_lt_width n L 4 (by norm_num)) (by omega),
      memVal_congr hCm, hBfr _ (SBw_add_lt_width n L 4 (by norm_num)) (by omega),
      memVal_congr hAm]
    exact h.hNL8
  -- (E) rAdr = n L + 8
  obtain ⟨s5, hE, hEv, hEm⟩ :=
    ldList_runs_of s4 [(rAdr, SBw n L + 4)] (fun _ => n * L + 8) 5 rfl
      (by simp) (by show rLdTmp ∉ [rAdr]; decide)
      (by
        intro a ha
        obtain ⟨r, hr⟩ := ha
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact SBw_add_lt_width n L 4 (by norm_num))
      (by
        intro r a hr
        simp only [List.mem_singleton, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hcell4)
  have hEadr : regVal s5 rAdr = n * L + 8 := hEv rAdr (SBw n L + 4) (by simp)
  have hEone : regVal s5 rOne = 1 :=
    (regVal_of_preserves hE (ldList_preserves _ (by decide) (by show rOne ∉ [rAdr]; decide))).trans hDone
  have hEtmp : regVal s5 rTmp = 0 :=
    (regVal_of_preserves hE (ldList_preserves _ (by decide) (by show rTmp ∉ [rAdr]; decide))).trans hDtmp
  -- (F) zero the square sums
  obtain ⟨s6, hF, hFz, hFadr, hFone, hFtmp, hFfr⟩ :=
    zero4_runs s5 (n * L + 8) hEadr hEone hEtmp (by have := h.hAccW; omega)
  have hAll : Runs (zeroAll n L) st s6 73 := by
    have h0 := Runs.seq hA (Runs.seq hB (Runs.seq hC (Runs.seq hD (Runs.seq hE hF))))
    have hc : 1 + 13 + (1 + 15 + (1 + 5 + (1 + 15 + (1 + 5 + 15)))) = 73 := by norm_num
    exact hc ▸ h0
  have hframe : ∀ x, x < 2 ^ width n L → ¬(cb ≤ x ∧ x < cb + 4) →
      ¬(n * L + 4 ≤ x ∧ x < n * L + 12) → memVal s6 x = memVal st x := by
    intro x hx hcb hacc
    have h6 : memVal s6 x = memVal s5 x := hFfr x hx (by omega)
    have h5 : memVal s5 x = memVal s4 x := memVal_congr hEm
    have h4 : memVal s4 x = memVal s3 x := hDfr x hx (by omega)
    have h3 : memVal s3 x = memVal s2 x := memVal_congr hCm
    have h2 : memVal s2 x = memVal s1 x := hBfr x hx hcb
    have h1 : memVal s1 x = memVal st x := memVal_congr hAm
    rw [h6, h5, h4, h3, h2, h1]
  refine ⟨s6, hAll, ?_, ?_, hFadr, hFtmp, hFone, hframe⟩
  · -- the count table is zero
    intro a
    have ha : a.val < 4 := a.isLt
    have hz : memVal s6 (cb + a.val) = 0 := by
      have h6 : memVal s6 (cb + a.val) = memVal s5 (cb + a.val) :=
        hFfr _ (by have := h.hCb4; omega) (by omega)
      have h5 : memVal s5 (cb + a.val) = memVal s4 (cb + a.val) := memVal_congr hEm
      have h4 : memVal s4 (cb + a.val) = memVal s3 (cb + a.val) :=
        hDfr _ (by have := h.hCb4; omega) (by omega)
      have h3 : memVal s3 (cb + a.val) = memVal s2 (cb + a.val) := memVal_congr hCm
      rw [h6, h5, h4, h3]
      exact hBz a
    apply Fin.ext
    show (s6.mem (encode (width n L) (cb + a.val))).val = (encode (width n L) 0).val
    rw [← memVal_def, hz, encode_zero]
    rfl
  · constructor
    · intro a
      have ha : a.val < 4 := a.isLt
      have hz : memVal s6 (n * L + 4 + a.val) = 0 := by
        have h6 : memVal s6 (n * L + 4 + a.val) = memVal s5 (n * L + 4 + a.val) :=
          hFfr _ (by have := h.hAccW; omega) (by omega)
        have h5 : memVal s5 (n * L + 4 + a.val) = memVal s4 (n * L + 4 + a.val) :=
          memVal_congr hEm
        rw [h6, h5]
        exact hDz a
      apply Fin.ext
      show (s6.mem (encode (width n L) (n * L + 4 + a.val))).val =
        (encode (width n L) 0).val
      rw [← memVal_def, hz, encode_zero]
      rfl
    · intro a
      have hz : memVal s6 (n * L + 8 + a.val) = 0 := hFz a
      apply Fin.ext
      show (s6.mem (encode (width n L) (n * L + 8 + a.val))).val =
        (encode (width n L) 0).val
      rw [← memVal_def, hz, encode_zero]
      rfl

/-! ## 3. The letter pass with a memory frame -/

/-- **The letter pass at arbitrary count/sum/square bases, with a memory
frame.**  The run of `letterPassAt_runs`, and additionally nothing outside
the count table and the two accumulator regions changes. -/
theorem letterPassAt_runs_frame {w L n : ℕ} (s : State w) (r : Fin n → DNARead L)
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
      regVal t rL = L ∧ regVal t rI = 0 ∧ regVal t rN = n ∧
      (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
        (∀ b : DNA, x ≠ encode w (sb + b.val)) →
        (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x) := by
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
      (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
        (∀ b : DNA, x ≠ encode w (sb + b.val)) →
        (∀ b : DNA, x ≠ encode w (qb + b.val)) → s.mem x = t0.mem x) →
      ∃ t, Runs outerCode s t ((16 * L + 136) * rs.length + 1) ∧
        AccMem t sb qb (letterSum r) (letterSqSum r) ∧
        CntMem t cb (fun _ => 0) ∧ regVal t rOne = 1 ∧
        regVal t rCnt = cb ∧ regVal t rSumBase = sb ∧ regVal t rSqBase = qb ∧
        regVal t rL = L ∧ regVal t rI = 0 ∧ regVal t rN = n ∧
        (∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
          (∀ b : DNA, x ≠ encode w (sb + b.val)) →
          (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = t0.mem x) := by
    intro rs
    induction rs with
    | nil =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hNr hOne hCnt0 hAcc _hReads hfr
        have hdone' : done = List.ofFn r := by simpa using hdone
        have hf1 : (fun a => sumL done a) = letterSum r :=
          funext fun a => by rw [hdone']; exact sumL_ofFn r a
        have hf2 : (fun a => sqL done a) = letterSqSum r :=
          funext fun a => by rw [hdone']; exact sqL_ofFn r a
        rw [hf1, hf2] at hAcc
        exact ⟨s, Runs.done hI, hAcc, hCnt0, hOne, hCntR, hSumB, hSqB, hLr, hI, hNr, hfr⟩
    | cons Y rs ih =>
        intro done s hdone hI hPtr hCntR hSumB hSqB hLr hNr hOne hCnt0 hAcc hReads hfr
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
        have hfr1 : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
            (∀ b : DNA, x ≠ encode w (sb + b.val)) →
            (∀ b : DNA, x ≠ encode w (qb + b.val)) → t1.mem x = t0.mem x := by
          intro x hc hs hq
          rw [hFrame1 x hc hs hq]
          exact hfr x hc hs hq
        obtain ⟨t2, hRest2, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hI2, hN2,
            hfr2⟩ :=
          ih (done ++ [Y]) t1 (by rw [List.append_assoc]; exact hdone) hI1' hPtr1'
            hCntR1 hSumB1 hSqB1 hL1 hN1 hOne1 hCnt1 hAcc1' hRest1 hfr1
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
        exact ⟨t2, hm, hAcc2, hCnt2, hOne2, hCntR2, hSumB2, hSqB2, hL2, hI2, hN2, hfr2⟩
  have hAccInit : AccMem t0 sb qb
      (fun a => sumL ([] : List (DNARead L)) a) (fun a => sqL ([] : List (DNARead L)) a) := by
    simpa [sumL, sqL] using hAcc00
  obtain ⟨t1, houter, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hI1, hN1, hfr1⟩ :=
    aux (List.ofFn r) [] t0 (by simp)
      (by rw [hI0]; simp) (by simpa using hPtr0) hCntR0 hSumB0 hSqB0 hL0 hN0 hOne0
      hCnt00 hAccInit (by simpa using readsMem0) (fun _ _ _ _ => rfl)
  have hm0 : Runs letterPass s t1 (1 + 11 + ((16 * L + 136) * (List.ofFn r).length + 1)) :=
    Runs.seq hsetup houter
  have hm : Runs letterPass s t1 (16 * (n * L) + 136 * n + 13) := by
    have hcost : (1 + 11 + ((16 * L + 136) * (List.ofFn r).length + 1)) =
        16 * (n * L) + 136 * n + 13 := by
      rw [List.length_ofFn]
      ring
    rwa [hcost] at hm0
  refine ⟨t1, hm, hAcc1, hCnt1, hOne1, hCntR1, hSumB1, hSqB1, hL1, hI1, hN1, ?_⟩
  intro x hc hs hq
  rw [hfr1 x hc hs hq, hmem0]

/-! ## 4. Register preservation of the zeroing block -/

theorem preserves_zero4 {r : Reg} (h : r ≠ rAdr) : preserves r (block zero4) := by
  apply preserves_block
  intro i hi
  simp only [zero4, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [preservesInstr, h]

theorem preserves_zeroAll_of {n L : ℕ} {r : Reg} (h1 : r ≠ rLdTmp)
    (h2 : r ≠ rAdr) (h3 : r ≠ rTmp) (h4 : r ≠ rOne) :
    preserves r (zeroAll n L) := by
  have hset : r ∉ [rAdr, rTmp, rOne] := by simp [h2, h3, h4]
  have hsingle : r ∉ [rAdr] := by simp [h2]
  unfold zeroAll
  exact ⟨ldList_preserves _ h1 hset, preserves_zero4 h2,
    ldList_preserves _ h1 hsingle, preserves_zero4 h2,
    ldList_preserves _ h1 hsingle, preserves_zero4 h2⟩

/-- A register untouched by the zeroing block keeps its value. -/
theorem regVal_zeroAll_of {n L : ℕ} {st t : State (width n L)} {r : Reg}
    (h : Runs (zeroAll n L) st t 73) (h1 : r ≠ rLdTmp) (h2 : r ≠ rAdr)
    (h3 : r ≠ rTmp) (h4 : r ≠ rOne) :
    regVal t r = regVal st r :=
  congrArg Fin.val (run_frame h (preserves_zeroAll_of h1 h2 h3 h4))

/-! ## 5. The assembled letter-accumulator pass -/

/-- The letter-accumulator preprocessing: zero the scratch regions, load the
bases from the bundle cells, then run the letter pass. -/
def letterAccCode (n L : ℕ) : Code :=
  .seq (zeroAll n L) (.seq (block (letterSetup n L)) letterPass)

/-- The disjointness bundle at the concrete layout. -/
theorem dataDisj_layout {n L u : ℕ} (hLa : LayoutW n L u) (hnL : 17 ≤ n * L) :
    DataDisj n L u cbW (gBaseW n L u) (qBaseW n L) (rbW n L u) (gbW n L u) :=
  { hCb5 := by unfold cbW; norm_num
    hCbNL := by unfold cbW; omega
    hQBaseNL := by unfold qBaseW; omega
    hGBaseGb := by have h1 := hLa.hg_SB; have h2 := hLa.hgbSB; omega
    hGBaseRb := by have h1 := hLa.hg_SB; have h2 := hLa.hrbSB; omega
    hAccGBase := by unfold gBaseW; omega
    hQBaseGBase := by unfold qBaseW gBaseW; omega
    hScratchGBase := hLa.hg_SB }

set_option maxHeartbeats 1000000 in
/-- **The assembled letter-accumulator pass.**  At the concrete layout it
builds `AccMem (letterSum rr) (letterSqSum rr)` at `n L + 4`, `n L + 8` in
`16 (n L) + 136 n + 105` steps, leaves the count table zero, sets the loop
registers, and changes nothing outside `[gBase, gBase+L) ∪ [cb, cb+4)`; the
accumulator cells `[n L+4, n L+12)` end equal to their assumed values. -/
theorem letterAcc_runs {n L u : ℕ} (hLa : LayoutW n L u) (hF : UWordFits n L)
    (hnL : 17 ≤ n * L) {g : DNARead L} {rr : Fin n → DNARead L}
    {st : State (width n L)}
    (h : GuardIn20W st L n u (2 * 56 ^ (L - 1)) (rbW n L u) (gbW n L u) cbW
      (gBaseW n L u) (qBaseW n L) (bndBaseW n L u) g rr) :
    ∃ t, Runs (letterAccCode n L) st t (16 * (n * L) + 136 * n + 105) ∧
      AccMem t (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) ∧
      CntMem t cbW (fun _ => 0) ∧
      regVal t 0 = n ∧ regVal t 1 = L ∧
      (∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
        ¬(cbW ≤ x ∧ x < cbW + 4) → memVal t x = memVal st x) := by
  have hd := dataDisj_layout hLa hnL
  have hCbNL : cbW ≤ n * L := hd.hCbNL
  have hSB : n * L + 4 < SBw n L := nL_lt_SBw n L
  have hnL12 : n * L + 12 ≤ SBw n L := hLa.hnL12_SB
  have hgSB : gBaseW n L u + L ≤ SBw n L := hLa.hg_SB
  have hrbSB : SBw n L + 32 ≤ rbW n L u := hLa.hrbSB
  have hSB17 : 17 ≤ SBw n L := hLa.hSB17
  have hCb17 : cbW = 17 := rfl
  -- 1. the zeroing
  obtain ⟨s1, h1, h1cnt, h1acc, _h1adr, _h1tmp, _h1one, h1fr⟩ := zeroAll_runs h hCbNL
  -- 2. the four bundle cells survive the zeroing
  have hout : ∀ x, x < 2 ^ width n L → ¬(n * L + 4 ≤ x ∧ x < n * L + 12) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → memVal s1 x = memVal st x := by
    intro x hx hacc hcb
    exact h1fr x hx hcb hacc
  have hc0 : memVal s1 (SBw n L + 0) = cbW := by
    rw [hout _ (SBw_add_lt_width n L 0 (by norm_num)) (by omega) (by omega)]
    exact h.hCb
  have hc3 : memVal s1 (SBw n L + 3) = n * L + 4 := by
    rw [hout _ (SBw_add_lt_width n L 3 (by norm_num)) (by omega) (by omega)]
    exact h.hNL4
  have hc4 : memVal s1 (SBw n L + 4) = n * L + 8 := by
    rw [hout _ (SBw_add_lt_width n L 4 (by norm_num)) (by omega) (by omega)]
    exact h.hNL8
  have hcrb : memVal s1 cellRb = rbW n L u := by
    rw [hout _ (by unfold cellRb; exact lt_pow_width (n := n) (L := L) (c := 3) (by norm_num))
      (by unfold cellRb; omega) (by unfold cellRb cbW; omega)]
    exact h.hMemRb
  -- 3. the register setup
  obtain ⟨s2, h2, h2cntR, h2sumB, h2sqB, h2base, h2mem⟩ :=
    letterSetup_runs_of hc0 hc3 hc4 hcrb
  have h2N : regVal s2 rN = n := by
    have hp : preserves rN (block (letterSetup n L)) :=
      ldList_preserves _ (by decide) (by show rN ∉ [rCnt, rSumBase, rSqBase, rBase]; decide)
    have h1N : regVal s1 rN = n :=
      (regVal_zeroAll_of h1 (r := rN) (by decide) (by decide) (by decide) (by decide)).trans
        h.hN
    exact (regVal_of_preserves h2 hp).trans h1N
  have h2L : regVal s2 rL = L := by
    have hp : preserves rL (block (letterSetup n L)) :=
      ldList_preserves _ (by decide) (by show rL ∉ [rCnt, rSumBase, rSqBase, rBase]; decide)
    have h1L : regVal s1 rL = L :=
      (regVal_zeroAll_of h1 (r := rL) (by decide) (by decide) (by decide) (by decide)).trans
        h.hL
    exact (regVal_of_preserves h2 hp).trans h1L
  -- 4. the read region survives the zeroing
  have hReads1 : ReadsFlat s1 (rbW n L u) rr := by
    intro i j
    have hi : i.val < n := i.isLt
    have hj : j.val < L := j.isLt
    have hx : rbW n L u + i.val * L + j.val < 2 ^ width n L := by
      have hw := h.hRbW
      have h1 : i.val * L + j.val < n * L := by
        calc i.val * L + j.val < i.val * L + L := by omega
          _ = (i.val + 1) * L := by ring
          _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)
      omega
    have h1 : memVal s1 (rbW n L u + i.val * L + j.val) =
        memVal st (rbW n L u + i.val * L + j.val) :=
      h1fr _ hx (by omega) (by omega)
    calc s1.mem (encode (width n L) (rbW n L u + i.val * L + j.val))
        = st.mem (encode (width n L) (rbW n L u + i.val * L + j.val)) := Fin.ext h1
      _ = encode (width n L) (rr i j) := h.hReads i j
  have hReads2 : ReadsFlat s2 (rbW n L u) rr := by
    intro i j
    rw [h2mem]
    exact hReads1 i j
  have hCnt2 : CntMem s2 cbW (fun _ => 0) := by
    intro a
    rw [h2mem]
    exact h1cnt a
  have hAcc2 : AccMem s2 (n * L + 4) (n * L + 8) (fun _ => 0) (fun _ => 0) := by
    constructor
    · intro a; rw [h2mem]; exact h1acc.1 a
    · intro a; rw [h2mem]; exact h1acc.2 a
  -- 5. the letter pass, with its frame
  obtain ⟨s3, h3, h3acc, h3cnt, _h3one, _h3cntR, _h3sumB, _h3sqB, h3L, _h3I, h3N, h3fr⟩ :=
    letterPassAt_runs_frame s2 rr (rbW n L u) cbW (n * L + 4) (n * L + 8)
      hLa.hLW h.hRbW hF.h4w hF.hfitS hF.hfitQ hF.hfit2 hF.hw1
      (by right; omega) (by right; omega) (by right; omega)
      h.hCb4 (by have := hLa.hAccW; omega) (by have := hLa.hAccW; omega)
      (by omega) (by omega) (by omega)
      h2N h2L h2base h2cntR h2sumB h2sqB hReads2 hCnt2 hAcc2
  -- 6. the frame from `st` to `s3`
  have haccEq : ∀ x, n * L + 4 ≤ x ∧ x < n * L + 12 → memVal s3 x = memVal st x := by
    intro x ⟨hx1, hx2⟩
    rcases lt_or_ge x (n * L + 8) with hx8 | hx8
    · have ha : x - (n * L + 4) < 4 := by omega
      have hxa : x = n * L + 4 + (⟨x - (n * L + 4), ha⟩ : DNA).val := by
        show x = n * L + 4 + (x - (n * L + 4)); omega
      rw [hxa]
      show (s3.mem (encode (width n L) (n * L + 4 + (⟨x - (n * L + 4), ha⟩ : DNA).val))).val =
        (st.mem (encode (width n L) (n * L + 4 + (⟨x - (n * L + 4), ha⟩ : DNA).val))).val
      rw [h3acc.1, h.hAcc.1]
    · have ha : x - (n * L + 8) < 4 := by omega
      have hxa : x = n * L + 8 + (⟨x - (n * L + 8), ha⟩ : DNA).val := by
        show x = n * L + 8 + (x - (n * L + 8)); omega
      rw [hxa]
      show (s3.mem (encode (width n L) (n * L + 8 + (⟨x - (n * L + 8), ha⟩ : DNA).val))).val =
        (st.mem (encode (width n L) (n * L + 8 + (⟨x - (n * L + 8), ha⟩ : DNA).val))).val
      rw [h3acc.2, h.hAcc.2]
  have hframe : ∀ x, x < 2 ^ width n L → ¬(gBaseW n L u ≤ x ∧ x < gBaseW n L u + L) →
      ¬(cbW ≤ x ∧ x < cbW + 4) → memVal s3 x = memVal st x := by
    intro x hx hg hcb
    by_cases hacc : n * L + 4 ≤ x ∧ x < n * L + 12
    · exact haccEq x hacc
    · have hnc : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (cbW + b.val) := by
        intro b
        have hb4 : cbW + b.val < 2 ^ width n L := by
          have := b.isLt; have := h.hCb4; omega
        exact encode_ne hx hb4 (by have := b.isLt; omega)
      have hns : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (n * L + 4 + b.val) := by
        intro b
        have hb4 : n * L + 4 + b.val < 2 ^ width n L := by
          have := b.isLt; have := hLa.hAccW; omega
        exact encode_ne hx hb4 (by have := b.isLt; omega)
      have hnq : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (n * L + 8 + b.val) := by
        intro b
        have hb4 : n * L + 8 + b.val < 2 ^ width n L := by
          have := b.isLt; have := hLa.hAccW; omega
        exact encode_ne hx hb4 (by have := b.isLt; omega)
      have h3' : memVal s3 x = memVal s2 x :=
        congrArg Fin.val (h3fr (encode (width n L) x) hnc hns hnq)
      have h2' : memVal s2 x = memVal s1 x := congrArg Fin.val (congrFun h2mem (encode (width n L) x))
      rw [h3', h2']
      exact h1fr x hx hcb hacc
  refine ⟨s3, ?_, h3acc, h3cnt, h3N, h3L, hframe⟩
  have h0 := Runs.seq h1 (Runs.seq h2 h3)
  have hc : 1 + 73 + (1 + 17 + (16 * (n * L) + 136 * n + 13)) =
      16 * (n * L) + 136 * n + 105 := by ring
  exact hc ▸ h0

end AssemblyP1.Noisy5BLGuardRAM39
