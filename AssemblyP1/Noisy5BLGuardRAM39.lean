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
  rN rI rSumBase rSqBase rA2 ReadsFlat ReadsMem CntMem AccMem regVal_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM19 (ldList ldList_length ldList_spec ldList_preserves
  rLdTmp cellRb)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width nL_lt_SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (GuardIn20W GuardInW LayoutW cbW qBaseW gBaseW rbW
  gbW bndBaseW guardState)
open AssemblyP1.Noisy5BLGuardRAM35 (update4_zero update4_zero_other encode_zero)
open AssemblyP1.Noisy5BLGuardRAM38 (zero4 zero4_length zero4_runs)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block)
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

/-- **The register setup.**  From the guard bundle, `letterSetup` loads
`rCnt = cb`, `rSumBase = n L + 4`, `rSqBase = n L + 8` and `rBase = rb` in
`17` steps and changes no memory. -/
theorem letterSetup_runs {n L u B2 rb gb cb gBase qbase bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L} {st : State (width n L)}
    (h : GuardIn20W st L n u B2 rb gb cb gBase qbase bndBase g rr) :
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
        exact h.hCb
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        exact h.hNL4
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
        exact h.hNL8
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
          ite_eq_left rfl]
        exact h.hMemRb)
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

end AssemblyP1.Noisy5BLGuardRAM39
