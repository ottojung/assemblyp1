import AssemblyP1.Noisy5BLGuardRAM18

/-!
# Operational word-RAM refinement of the whole guard assembly, first stages
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM18.lean` assembled the `(S)` branch for `L <= 17`.
This module starts the whole-guard short-circuit assembly of the refined
stages `vum`, `gate`, `prim`, `Q`, `BND`, `S` into one `Runs` whose output bit
is the conjunction of the stage bits of `psiOK`, with an explicit `O(nL)`
total cost.

The assembly is a chain of short-circuit branches.  Each stage is preceded by
a setup block that reloads its register inputs from the fixed scratch cells
`0..8` (`n, u, B2, rb, gb, _, cb, gBase, qbase`), because the stages were
refined in separate namespaces with different register files and clobber each
other's registers.  The memory regions (flat reads, genome, count table,
letter accumulators, Q table, BND table) are disjoint from the scratch cells,
so they survive every stage.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM19

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM (encode_inj encode_ne CntMem AccMem
  ReadsFlat regVal_of_preserves mem_put)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem primCode_runs)
open AssemblyP1.Noisy5BLGuardRAM2 (vumCode_runs imm_val load_val bin_add_val bin_mul_val bin_sub_val
  bin_lt_val bin_eq_val regVal_execBlock_of_preserves mem_execBlock_of_all preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ gateCode_runs)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM6 (memSafeCode memSafeCode_block QTabMem execBlock_append qCode_runs)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def load_memVal
  memVal_store_same memVal_store_other lt_pow_width one_lt_pow_width)
open AssemblyP1.ResearchQuestions (DNARead)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum primOK vConjOK umConjOK qConjOK)
open AssemblyP1.Noisy5BLGuardPsi (GQ gate gate_eq_true_iff ceilLog2)
open AssemblyP1.Noisy5BLGuardRAM18 (bit_eq_zero_of_eq_false bit_eq_one_of_eq_true
  umStage_preserves_one umStage_memSafe)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)

/-! ## 1. Fixed scratch layout and register aliases -/

/-- Scratch cell `0`: the read count `n`. -/
abbrev cellN : ℕ := 0
/-- Scratch cell `1`: the exponent `u`. -/
abbrev cellU : ℕ := 1
/-- Scratch cell `2`: `B2 = 2 * 56^(L-1)`. -/
abbrev cellB2 : ℕ := 2
/-- Scratch cell `3`: the read base `rb`. -/
abbrev cellRb : ℕ := 3
/-- Scratch cell `4`: the genome base `gb`. -/
abbrev cellGb : ℕ := 4
/-- Scratch cell `6`: the count-table base `cb`. -/
abbrev cellCb : ℕ := 6
/-- Scratch cell `7`: the genome base used by the primitivity stage. -/
abbrev cellGBase : ℕ := 7
/-- Scratch cell `8`: the `(Q)` table base. -/
abbrev cellQBase : ℕ := 8
/-- Scratch cell `9`: the `(BND)` table base. -/
abbrev cellBBase : ℕ := 9
/-- Scratch cell `10`: the `(BND)` failure array base. -/
abbrev cellFBase : ℕ := 10

/-- The final output register (`Noisy5BLGuardRAM.rOK = 12`). -/
abbrev outOK : Reg := AssemblyP1.Noisy5BLGuardRAM.rOK
/-- The address scratch register of every setup block. -/
abbrev rLdTmp : Reg := 30
/-- The arithmetic scratch registers of the setup blocks. -/
abbrev rArith1 : Reg := 31
abbrev rArith2 : Reg := 29
abbrev rArith3 : Reg := 28
abbrev rArith4 : Reg := 27

/-! ## 2. A generic "load these registers from these cells" block -/

/-- Load register `r` from the cell at address `a`, using `rLdTmp` as the
address scratch. -/
def ldFrom (r : Reg) (a : ℕ) : List Instr := [.imm rLdTmp a, .load r rLdTmp]

/-- A list of such loads. -/
def ldList : List (Reg × ℕ) → List Instr
  | [] => []
  | (r, a) :: xs => ldFrom r a ++ ldList xs

theorem ldFrom_length (r : Reg) (a : ℕ) : (ldFrom r a).length = 2 := rfl

theorem ldList_length (xs : List (Reg × ℕ)) : (ldList xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨r, a⟩ := p
    simp [ldList, ldFrom_length, ih, Nat.mul_add, Nat.add_comm]

/-- The two-instruction load block: it writes only `r` and `rLdTmp`, reads the
cell `a` into `r`, and does not touch memory. -/
theorem ldFrom_spec {w : ℕ} (st : State w) (r : Reg) (a v : ℕ)
    (ha : a < 2 ^ w) (hm : memVal st a = v) :
    regVal (execBlock (ldFrom r a) st) r = v ∧
      (execBlock (ldFrom r a) st).mem = st.mem := by
  have h0 : execBlock (ldFrom r a |>.take 1) st = (Instr.imm rLdTmp a).exec st := by
    rw [execBlock_succ (ldFrom r a) st 0 (by simp [ldFrom])]
    rfl
  have h1 : execBlock (ldFrom r a) st = (Instr.load r rLdTmp).exec
      (execBlock (ldFrom r a |>.take 1) st) := by
    have h := execBlock_succ (ldFrom r a) st 1 (by simp [ldFrom])
    rwa [show (ldFrom r a).take (1 + 1) = ldFrom r a from
      List.take_of_length_le (by simp [ldFrom])] at h
  constructor
  · rw [h1]
    exact load_memVal _ r rLdTmp a v (by rw [h0]; exact imm_val _ _ _ ha) hm
      (by rw [← hm]; exact (st.mem (encode w a)).isLt)
  · rw [h1]
    have hm1 : ((execBlock (ldFrom r a |>.take 1) st).put r
        ((execBlock (ldFrom r a |>.take 1) st).mem ((execBlock (ldFrom r a |>.take 1) st).get rLdTmp))).mem =
        (execBlock (ldFrom r a |>.take 1) st).mem :=
      funext (fun i => mem_put (execBlock (ldFrom r a |>.take 1) st) r _ i)
    have hm2 : ((st.put rLdTmp (encode w a))).mem = st.mem := funext (fun i => mem_put st rLdTmp _ i)
    show ((execBlock (ldFrom r a |>.take 1) st).put r
        ((execBlock (ldFrom r a |>.take 1) st).mem ((execBlock (ldFrom r a |>.take 1) st).get rLdTmp))).mem = st.mem
    rw [hm1, h0]
    show (st.put rLdTmp (encode w a)).mem = st.mem
    exact hm2

/-- `ldList` preserves every register it does not load into (and the address
scratch). -/
theorem ldList_preserves (xs : List (Reg × ℕ)) {r : Reg}
    (htmp : r ≠ rLdTmp) (hnot : r ∉ xs.map Prod.fst) :
    preserves r (block (ldList xs)) := by
  induction xs with
  | nil => trivial
  | cons p xs ih =>
    obtain ⟨r', a'⟩ := p
    have hnot' : r ∉ xs.map Prod.fst := by
      intro h
      exact hnot (by simp [h])
    have hne : r ≠ r' := by
      intro h
      exact hnot (by simp [h])
    have hih := ih hnot'
    show preserves r (.seq (.prim (Instr.imm rLdTmp a'))
      (.seq (.prim (Instr.load r' rLdTmp)) (block (ldList xs))))
    exact ⟨htmp, hne, hih⟩

/-- The setup block: every register in the list receives the value `v r` of
its cell, and the memory is untouched. -/
theorem ldList_spec {w : ℕ} (st : State w) (xs : List (Reg × ℕ)) (v : Reg → ℕ)
    (hnd : (xs.map Prod.fst).Nodup)
    (htmp : rLdTmp ∉ xs.map Prod.fst)
    (hfit : ∀ a, (∃ r, (r, a) ∈ xs) → a < 2 ^ w)
    (hm : ∀ r a, (r, a) ∈ xs → memVal st a = v r) :
    (∀ r a, (r, a) ∈ xs → regVal (execBlock (ldList xs) st) r = v r) ∧
      (execBlock (ldList xs) st).mem = st.mem := by
  induction xs generalizing st with
  | nil => exact ⟨by simp, rfl⟩
  | cons p xs ih =>
    obtain ⟨r', a'⟩ := p
    have hnd' : (xs.map Prod.fst).Nodup := by
      have h := hnd
      rw [show ((r', a') :: xs).map Prod.fst = r' :: xs.map Prod.fst from rfl,
        List.nodup_cons] at h
      exact h.2
    have hnot : r' ∉ xs.map Prod.fst := by
      have h := hnd
      rw [show ((r', a') :: xs).map Prod.fst = r' :: xs.map Prod.fst from rfl,
        List.nodup_cons] at h
      exact h.1
    have htmp' : rLdTmp ∉ xs.map Prod.fst := fun h => htmp (by simp [h])
    have hfit' : ∀ a, (∃ r, (r, a) ∈ xs) → a < 2 ^ w := by
      intro a h
      obtain ⟨r, hr⟩ := h
      exact hfit a ⟨r, List.mem_cons_of_mem _ hr⟩
    have h1 := ldFrom_spec st r' a' (v r') (hfit a' ⟨r', by simp⟩) (hm r' a' (by simp))
    have hrtmp : r' ≠ rLdTmp := by
      intro h
      exact htmp (by simp [h])
    have hm' : ∀ r a, (r, a) ∈ xs → memVal (execBlock (ldFrom r' a') st) a = v r := by
      intro r a h
      rw [memVal_congr h1.2]
      exact hm r a (List.mem_cons_of_mem _ h)
    have h2 := ih (execBlock (ldFrom r' a') st) hnd' htmp' hfit' hm'
    have happ : execBlock (ldList ((r', a') :: xs)) st =
        execBlock (ldList xs) (execBlock (ldFrom r' a') st) := by
      show execBlock (ldFrom r' a' ++ ldList xs) st = _
      exact execBlock_append _ _ _
    refine ⟨?_, ?_⟩
    · intro r a h
      rw [happ]
      rcases List.mem_cons.mp h with heq | hmem
      · obtain ⟨rfl, rfl⟩ := heq
        exact (regVal_of_preserves (block_runs (ldList xs) (execBlock (ldFrom r' a') st))
          (ldList_preserves xs hrtmp hnot)).trans h1.1
      · exact h2.1 r a hmem
    · rw [happ]
      exact h2.2.trans h1.2

/-! ## 3. The fixed high scratch region -/

/-- The fixed scratch region for derived setup values.  It is far above
every input region (all region bounds are below `2^100`). -/
abbrev SB : ℕ := 2 ^ 100

theorem SB_add_lt_width (n L k : ℕ) (hk : k < 32) : SB + k < 2 ^ width n L := by
  have h128 : SB + k < 2 ^ 128 := by
    have h1 : SB + 32 < 2 ^ 128 := by
      unfold SB
      norm_num
    omega
  exact lt_pow_width h128

/-- The values loaded by a setup list, as a register function. -/
def valsOf (xs : List (Reg × ℕ)) : Reg → ℕ :=
  fun r => match xs.find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

/-! ## 4. The input bundle -/

/-- The prepared inputs of the assembled guard fragment: the scratch cells
(`0..4` as in `SupIn`, and the derived constants at `SB + k`), the flat read
and genome regions, the count table, the letter accumulators, the `(Q)`
table and the address fits. -/
structure GuardIn {w : ℕ} (st : State w) (L n u : ℕ) (B2 rb gb cb gBase qbase : ℕ)
    (g : DNARead L) (rr : Fin n → DNARead L) : Prop where
  hN : regVal st 0 = n
  hL : regVal st 1 = L
  hU : memVal st 1 = u
  hCb : memVal st (SB + 0) = cb
  hGBase : memVal st (SB + 1) = gBase
  hQBase : memVal st (SB + 2) = qbase
  hNL4 : memVal st (SB + 3) = n * L + 4
  hNL8 : memVal st (SB + 4) = n * L + 8
  hU2 : memVal st (SB + 5) = u + 2
  hOne : memVal st (SB + 7) = 1
  hReads : ReadsFlat st rb rr
  hGenome : GenomeFlat st gb g
  hGMem : GMem st gBase g
  hCnt : CntMem st cb (fun a => readCount g a)
  hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)
  hQTab : QTabMem st qbase n L u rr
  hCb4 : cb + 4 ≤ 2 ^ width n L
  hQw : qbase + 9 * GQ u < 2 ^ width n L
  hGw : gBase + 2 * L < 2 ^ width n L

/-! ## 5. The setup blocks -/

/-- Before the gate: `rU := u`. -/
def gateSetup : List (Reg × ℕ) := [(2, 1)]

/-- Before `(Q)`: `rBase := qbase` (`rU = u` survives the gate). -/
def qSetup : List (Reg × ℕ) := [(10, SB + 2)]

/-- Before `(V)`/`(UM)`: `rV := u+2`, `rOne := 1`, `rSumBase := nL+4`,
`rSqBase := nL+8`, `rCntG := cb`. -/
def vumSetup : List (Reg × ℕ) :=
  [(2, SB + 5), (10, SB + 7), (15, SB + 3), (16, SB + 4), (17, SB + 0)]

/-- Before primitivity: `rG := gBase`. -/
def primSetup : List (Reg × ℕ) := [(2, SB + 1)]

/-- The gate setup as an instruction list. -/
abbrev gateSetupCode : List Instr := ldList gateSetup
/-- The `(Q)` setup as an instruction list. -/
abbrev qSetupCode : List Instr := ldList qSetup
/-- The `(V)`/`(UM)` setup as an instruction list. -/
abbrev vumSetupCode : List Instr := ldList vumSetup
/-- The primitivity setup as an instruction list. -/
abbrev primSetupCode : List Instr := ldList primSetup

theorem gateSetup_length : gateSetup.length = 1 := rfl
theorem qSetup_length : qSetup.length = 1 := rfl
theorem vumSetup_length : vumSetup.length = 5 := rfl
theorem primSetup_length : primSetup.length = 1 := rfl

/-- The values loaded by the gate setup. -/
def gateVals (u : ℕ) : Reg → ℕ :=
  fun r => match ([(2, u)] : List (Reg × ℕ)).find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

/-- The values loaded by the `(Q)` setup. -/
def qVals (qbase : ℕ) : Reg → ℕ :=
  fun r => match ([(10, qbase)] : List (Reg × ℕ)).find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

/-- The values loaded by the `(V)`/`(UM)` setup. -/
def vumVals (u nL cb : ℕ) : Reg → ℕ :=
  fun r => match ([(2, u + 2), (10, 1), (15, nL + 4), (16, nL + 8), (17, cb)] :
      List (Reg × ℕ)).find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

/-- The values loaded by the primitivity setup. -/
def primVals (gBase : ℕ) : Reg → ℕ :=
  fun r => match ([(2, gBase)] : List (Reg × ℕ)).find? (fun p => p.1 = r) with
    | some p => p.2
    | none => 0

theorem gateSetup_spec {L n u : ℕ} (st : State (width n L)) (hU : memVal st 1 = u) :
    regVal (execBlock (ldList gateSetup) st) 2 = u ∧
      (execBlock (ldList gateSetup) st).mem = st.mem := by
  have h := ldList_spec st gateSetup (gateVals u) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [gateSetup, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨_, rfl⟩ := hr
      exact lt_pow_width (by norm_num))
    (by
      intro r a hr
      simp only [gateSetup, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hU]
      rfl)
  refine ⟨?_, h.2⟩
  have h1 := h.1 2 1 (by simp [gateSetup])
  rwa [show gateVals u 2 = u from rfl] at h1

theorem qSetup_spec {L n qbase : ℕ} (st : State (width n L))
    (hQ : memVal st (SB + 2) = qbase) :
    regVal (execBlock (ldList qSetup) st) 10 = qbase ∧
      (execBlock (ldList qSetup) st).mem = st.mem := by
  have h := ldList_spec st qSetup (qVals qbase) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [qSetup, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨_, rfl⟩ := hr
      exact SB_add_lt_width n L 2 (by norm_num))
    (by
      intro r a hr
      simp only [qSetup, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hQ]
      rfl)
  refine ⟨?_, h.2⟩
  have h1 := h.1 10 (SB + 2) (by simp [qSetup])
  rwa [show qVals qbase 10 = qbase from rfl] at h1

theorem vumSetup_spec {L n u cb : ℕ} (st : State (width n L))
    (hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1)
    (hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8)
    (hCb : memVal st (SB + 0) = cb) :
    regVal (execBlock (ldList vumSetup) st) 2 = u + 2 ∧
      regVal (execBlock (ldList vumSetup) st) 10 = 1 ∧
      regVal (execBlock (ldList vumSetup) st) 15 = n * L + 4 ∧
      regVal (execBlock (ldList vumSetup) st) 16 = n * L + 8 ∧
      regVal (execBlock (ldList vumSetup) st) 17 = cb ∧
      (execBlock (ldList vumSetup) st).mem = st.mem := by
  have h := ldList_spec st vumSetup (vumVals u (n * L) cb) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [vumSetup, List.mem_cons, Prod.mk.injEq, or_false,
        List.not_mem_nil] at hr
      rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      all_goals exact lt_pow_width (by norm_num))
    (by
      intro r a hr
      simp only [vumSetup, List.mem_cons, Prod.mk.injEq, or_false,
        List.not_mem_nil] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hU2]; rfl
      · rw [hOne]; rfl
      · rw [hNL4]; rfl
      · rw [hNL8]; rfl
      · rw [hCb]; rfl)
  exact ⟨h.1 2 (SB + 5) (by simp [vumSetup]),
    h.1 10 (SB + 7) (by simp [vumSetup]),
    h.1 15 (SB + 3) (by simp [vumSetup]),
    h.1 16 (SB + 4) (by simp [vumSetup]),
    h.1 17 (SB + 0) (by simp [vumSetup]),
    h.2⟩

theorem primSetup_spec {L n gBase : ℕ} (st : State (width n L))
    (hG : memVal st (SB + 1) = gBase) :
    regVal (execBlock (ldList primSetup) st) 2 = gBase ∧
      (execBlock (ldList primSetup) st).mem = st.mem := by
  have h := ldList_spec st primSetup (primVals gBase) (by decide) (by decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [primSetup, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨_, rfl⟩ := hr
      exact SB_add_lt_width n L 1 (by norm_num))
    (by
      intro r a hr
      simp only [primSetup, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hG]
      rfl)
  refine ⟨?_, h.2⟩
  have h1 := h.1 2 (SB + 1) (by simp [primSetup])
  rwa [show primVals gBase 2 = gBase from rfl] at h1

/-! ## 6. Preservation and memory safety of the stages -/

theorem gateCode_preserves {r : Reg} (hr : r = 0 ∨ r = 1 ∨ r = 2) :
    preserves r AssemblyP1.Noisy5BLGuardRAM4.gateCode := by
  rcases hr with rfl | rfl | rfl
  all_goals
    unfold AssemblyP1.Noisy5BLGuardRAM4.gateCode AssemblyP1.Noisy5BLGuardRAM4.clogLoop
    refine ⟨preserves_block _ _ (by decide), ?_,
      preserves_block _ _ (by decide)⟩
    exact preserves_block _ _ (by decide)

theorem gateCode_memSafe :
    memSafeCode AssemblyP1.Noisy5BLGuardRAM4.gateCode := by
  unfold AssemblyP1.Noisy5BLGuardRAM4.gateCode AssemblyP1.Noisy5BLGuardRAM4.clogLoop
  refine ⟨memSafeCode_block (by decide), ?_, memSafeCode_block (by decide)⟩
  exact memSafeCode_block (by decide)

theorem qCode6_preserves {r : Reg} (hr : r = 0 ∨ r = 1) :
    preserves r AssemblyP1.Noisy5BLGuardRAM6.qCode6 := by
  rcases hr with rfl | rfl
  all_goals
    unfold AssemblyP1.Noisy5BLGuardRAM6.qCode6 AssemblyP1.Noisy5BLGuardRAM5.qPreCode
      AssemblyP1.Noisy5BLGuardRAM5.qLoop
    refine ⟨⟨preserves_block _ _ (by decide), preserves_block _ _ (by decide),
      preserves_block _ _ (by decide), preserves_block _ _ (by decide),
      preserves_block _ _ (by decide)⟩, ?_, preserves_block _ _ (by decide)⟩
    exact preserves_block _ _ (by decide)

theorem qCode6_memSafe : memSafeCode AssemblyP1.Noisy5BLGuardRAM6.qCode6 := by
  unfold AssemblyP1.Noisy5BLGuardRAM6.qCode6 AssemblyP1.Noisy5BLGuardRAM5.qPreCode
    AssemblyP1.Noisy5BLGuardRAM5.qLoop
  exact ⟨⟨memSafeCode_block (by decide), memSafeCode_block (by decide),
      memSafeCode_block (by decide), memSafeCode_block (by decide),
      memSafeCode_block (by decide)⟩, memSafeCode_block (by decide),
    memSafeCode_block (by decide)⟩

theorem vumCode_preserves_one : preserves 1 AssemblyP1.Noisy5BLGuardRAM2.vumCode := by
  have h := AssemblyP1.Noisy5BLGuardRAM18.umStage_preserves_one
  unfold AssemblyP1.Noisy5BLGuardRAM18.umStageCode at h
  unfold AssemblyP1.Noisy5BLGuardRAM2.vumCode
  exact ⟨h.1, h.2, preserves_block 1 AssemblyP1.Noisy5BLGuardRAM2.vumEpi (by decide)⟩

theorem vumCode_memSafe : memSafeCode AssemblyP1.Noisy5BLGuardRAM2.vumCode := by
  have h := AssemblyP1.Noisy5BLGuardRAM18.umStage_memSafe
  unfold AssemblyP1.Noisy5BLGuardRAM18.umStageCode at h
  unfold AssemblyP1.Noisy5BLGuardRAM2.vumCode
  exact ⟨h.1, h.2, memSafeCode_block (by decide)⟩

/-! ## 7. The assembly code -/

/-- The gate stage's output register (`Noisy5BLGuardRAM4.rOK = 3`). -/
abbrev gOK : Reg := AssemblyP1.Noisy5BLGuardRAM4.rOK
/-- The `(Q)` stage's output register (`Noisy5BLGuardRAM6.rOK = 3`). -/
abbrev qOK : Reg := AssemblyP1.Noisy5BLGuardRAM5.rOK
/-- The `(V)` bit (`Noisy5BLGuardRAM2.rOKV = 18`). -/
abbrev vOK : Reg := AssemblyP1.Noisy5BLGuardRAM2.rOKV
/-- The `(UM)` bit (`Noisy5BLGuardRAM2.rOKU = 19`). -/
abbrev uOKU : Reg := AssemblyP1.Noisy5BLGuardRAM2.rOKU
/-- The primitivity bit (`Noisy5BLGuardRAM3.rOK = 13`). -/
abbrev pOK : Reg := AssemblyP1.Noisy5BLGuardRAM3.rOK

/-- The failure leaf: clear the output. -/
def failCode : Code := block [.imm outOK 0]

/-- The success leaf: set the output. -/
def succCode : Code := block [.imm outOK 1]

theorem fail_runs {w : ℕ} (st : State w) :
    Runs failCode st (execBlock [.imm outOK 0] st) 3 := by
  have h := block_runs [Instr.imm outOK 0] st
  simpa [failCode] using h

theorem fail_val {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock [.imm outOK 0] st) outOK = 0 := by
  have h : execBlock [Instr.imm outOK 0] st = (Instr.imm outOK 0).exec st := rfl
  rw [h]
  exact imm_val _ _ _ (by positivity)

theorem succ_runs {w : ℕ} (st : State w) :
    Runs succCode st (execBlock [.imm outOK 1] st) 3 := by
  have h := block_runs [Instr.imm outOK 1] st
  simpa [succCode] using h

theorem succ_val {L n : ℕ} (st : State (width n L)) :
    regVal (execBlock [.imm outOK 1] st) outOK = 1 := by
  have h : execBlock [Instr.imm outOK 1] st = (Instr.imm outOK 1).exec st := rfl
  rw [h]
  exact imm_val _ _ _ (one_lt_pow_width n L)

/-- Success leaf of the primitivity branch. -/
def bPrim : Code := .branch pOK succCode failCode

/-- Run primitivity and its branch. -/
def afterPrim : Code := .seq (block primSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM3.primCode bPrim)

/-- Branch on the `(UM)` bit. -/
def bUM : Code := .branch uOKU afterPrim failCode

/-- Branch on the `(V)` bit. -/
def bV : Code := .branch vOK bUM failCode

/-- Run `(V)`/`(UM)` and its branches. -/
def afterVum : Code := .seq (block vumSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM2.vumCode bV)

/-- Branch on the `(Q)` bit. -/
def bQ : Code := .branch qOK afterVum failCode

/-- Run `(Q)` and its branch. -/
def afterQ : Code := .seq (block qSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM6.qCode6 bQ)

/-- Branch on the gate bit. -/
def bGate : Code := .branch gOK afterQ failCode

/-- The assembled guard fragment: gate, then (short-circuit) `(Q)`, then
`(V)`/`(UM)`, then primitivity. -/
def guardMidCode : Code := .seq (block gateSetupCode) (.seq AssemblyP1.Noisy5BLGuardRAM4.gateCode bGate)

/-! ## 8. Running the suffix from primitivity -/

/-- `afterPrim` runs primitivity from `gBase` and outputs its bit. -/
theorem afterPrim_runs {L n : ℕ} (hL : 2 ≤ L) (hn : 1 ≤ n)
    (st : State (width n L)) (g : DNARead L) (gBase : ℕ)
    (hLr : regVal st 1 = L) (hGBase : memVal st (SB + 1) = gBase)
    (hGw : gBase + 2 * L < 2 ^ width n L) (hGmem : GMem st gBase g) :
    ∃ t K, Runs afterPrim st t K ∧ K ≤ 64 * (n * L) + 200 ∧
      regVal t outOK = (if primOK g then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := primSetup_spec st hGBase
  have hrunS : Runs (block (ldList primSetup)) st (execBlock (ldList primSetup) st) 5 := by
    have h := block_runs (ldList primSetup) st
    rw [show 2 * (ldList primSetup).length + 1 = 5 by
      rw [ldList_length, primSetup_length]] at h
    exact h
  have hL1 : regVal (execBlock (ldList primSetup) st) 1 = L :=
    (regVal_of_preserves hrunS
      (ldList_preserves primSetup (r := 1) (by decide) (by decide))).trans hLr
  have hGmem1 : GMem (execBlock (ldList primSetup) st) gBase g := by
    intro j
    rw [hmem]
    exact hGmem j
  obtain ⟨t1, K1, hrun1, hOK1, hK1⟩ :=
    primCode_runs (execBlock (ldList primSetup) st) g gBase hn hL hL1 h2 hGw hGmem1
  have hK1le : K1 ≤ 64 * (n * L) + 64 := hK1
  cases hp : primOK g with
  | false =>
    have hOK0 : (t1.get pOK).val = 0 := hOK1.trans (bit_eq_zero_of_eq_false hp)
    have hrunB : Runs bPrim t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hOK0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hOK1v : (t1.get pOK).val = 1 := hOK1.trans (bit_eq_one_of_eq_true hp)
    have hrunB : Runs bPrim t1 (execBlock [Instr.imm outOK 1] t1) (1 + 3) :=
      Runs.yes (by rw [hOK1v]; norm_num) (succ_runs t1)
    refine ⟨_, _, Runs.seq hrunS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [succ_val]
    simp

/-! ## 9. Running the suffix from `(V)`/`(UM)` -/

/-- `afterVum` runs the `(V)`/`(UM)` stage and, on success, primitivity. -/
theorem afterVum_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 3 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase : ℕ)
    (hgate : gate L u n = true)
    (hN : regVal st 0 = n) (hLr : regVal st 1 = L)
    (hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1)
    (hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8)
    (hCb : memVal st (SB + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hGBase : memVal st (SB + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L)
    (hGmem : GMem st gBase g) :
    ∃ t K, Runs afterVum st t K ∧ K ≤ 64 * (n * L) + 800 ∧
      regVal t outOK = (if (vConjOK hn (u + 2) g rr && umConjOK hn hL0 u g rr && primOK g)
        then 1 else 0) := by
  obtain ⟨hV2, hOne', hSumB, hSqB, hCntG, hmem⟩ := vumSetup_spec st hU2 hOne hNL4 hNL8 hCb
  have hrunVS : Runs (block (ldList vumSetup)) st (execBlock (ldList vumSetup) st) 21 := by
    have h := block_runs (ldList vumSetup) st
    rw [show 2 * (ldList vumSetup).length + 1 = 21 by
      rw [ldList_length, vumSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList vumSetup) st) 0 = n :=
    (regVal_of_preserves hrunVS
      (ldList_preserves vumSetup (r := 0) (by decide) (by decide))).trans hN
  have hL1 : regVal (execBlock (ldList vumSetup) st) 1 = L :=
    (regVal_of_preserves hrunVS
      (ldList_preserves vumSetup (r := 1) (by decide) (by decide))).trans hLr
  have hCnt1 : CntMem (execBlock (ldList vumSetup) st) cb (fun a => readCount g a) := by
    intro a
    unfold CntMem at hCnt
    rw [hmem]
    exact hCnt a
  have hAcc1 : AccMem (execBlock (ldList vumSetup) st) (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    obtain ⟨hA1, hA2⟩ := hAcc
    exact ⟨fun a => by rw [hmem]; exact hA1 a, fun a => by rw [hmem]; exact hA2 a⟩
  obtain ⟨t1, hrun1, hOKV, hOKU, hK1⟩ :=
    vumCode_runs (execBlock (ldList vumSetup) st) g rr cb hn hL2 hu hgate hN1 hL1 hV2
      hOne' hSumB hSqB hCntG hcb4 hCnt1 hAcc1
  have hmemV : t1.mem = st.mem :=
    ((AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 vumCode_memSafe).trans hmem)
  have hL1' : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 vumCode_preserves_one).trans hL1
  have hGmem1 : GMem t1 gBase g := by
    intro j
    rw [hmemV]
    exact hGmem j
  have hGBase1 : memVal t1 (SB + 1) = gBase := (memVal_congr (a := SB + 1) hmemV).trans hGBase
  cases hv : vConjOK hn (u + 2) g rr with
  | false =>
    have hV0 : (t1.get vOK).val = 0 := hOKV.trans (bit_eq_zero_of_eq_false hv)
    have hrunB : Runs bV t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hV0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hV1 : (t1.get vOK).val = 1 := hOKV.trans (bit_eq_one_of_eq_true hv)
    cases hu' : umConjOK hn hL0 u g rr with
    | false =>
      have hU0 : (t1.get uOKU).val = 0 := hOKU.trans (bit_eq_zero_of_eq_false hu')
      have hrunB : Runs bV t1 (execBlock [Instr.imm outOK 0] t1) (1 + (1 + 3)) :=
        Runs.yes (by rw [hV1]; norm_num) (Runs.no hU0 (fail_runs t1))
      refine ⟨_, _, Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
      rw [fail_val]
      simp
    | true =>
      have hU1 : (t1.get uOKU).val = 1 := hOKU.trans (bit_eq_one_of_eq_true hu')
      obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
        afterPrim_runs hL2 (by omega) t1 g gBase hL1' hGBase1 hGw hGmem1
      have hrunB : Runs bV t1 t2 (1 + (1 + K2)) :=
        Runs.yes (by rw [hV1]; norm_num) (Runs.yes (by rw [hU1]; norm_num) hrun2)
      refine ⟨_, _, Runs.seq hrunVS (Runs.seq hrun1 hrunB), by omega, ?_⟩
      rw [hout2]
      simp

/-! ## 10. Running the suffix from `(Q)` -/

/-- `afterQ` runs the `(Q)` stage and, on success, the rest of the fragment. -/
theorem afterQ_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L) (cb gBase qbase : ℕ)
    (hgate : gate L u n = true)
    (hN : regVal st 0 = n) (hLr : regVal st 1 = L) (hU : regVal st 2 = u)
    (hQBase : memVal st (SB + 2) = qbase)
    (hQw : qbase + 9 * GQ u < 2 ^ width n L)
    (hQTab : QTabMem st qbase n L u rr)
    (hU2 : memVal st (SB + 5) = u + 2) (hOne : memVal st (SB + 7) = 1)
    (hNL4 : memVal st (SB + 3) = n * L + 4) (hNL8 : memVal st (SB + 4) = n * L + 8)
    (hCb : memVal st (SB + 0) = cb) (hcb4 : cb + 4 ≤ 2 ^ width n L)
    (hCnt : CntMem st cb (fun a => readCount g a))
    (hAcc : AccMem st (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr))
    (hGBase : memVal st (SB + 1) = gBase) (hGw : gBase + 2 * L < 2 ^ width n L)
    (hGmem : GMem st gBase g) :
    ∃ t K, Runs afterQ st t K ∧ K ≤ 3400 * (n * L) + 4000 ∧
      regVal t outOK = (if (qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨hBase, hmem⟩ := qSetup_spec st hQBase
  have hrunQS : Runs (block (ldList qSetup)) st (execBlock (ldList qSetup) st) 5 := by
    have h := block_runs (ldList qSetup) st
    rw [show 2 * (ldList qSetup).length + 1 = 5 by
      rw [ldList_length, qSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList qSetup) st) 0 = n :=
    (regVal_of_preserves hrunQS
      (ldList_preserves qSetup (r := 0) (by decide) (by decide))).trans hN
  have hL1 : regVal (execBlock (ldList qSetup) st) 1 = L :=
    (regVal_of_preserves hrunQS
      (ldList_preserves qSetup (r := 1) (by decide) (by decide))).trans hLr
  have hU1 : regVal (execBlock (ldList qSetup) st) 2 = u :=
    (regVal_of_preserves hrunQS
      (ldList_preserves qSetup (r := 2) (by decide) (by decide))).trans hU
  have hQTab1 : QTabMem (execBlock (ldList qSetup) st) qbase n L u rr := by
    intro j
    unfold QTabMem at hQTab
    rw [hmem]
    exact hQTab j
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    qCode_runs (execBlock (ldList qSetup) st) rr hgate hL2 (by omega) hn hN1 hL1 hU1 hBase hQw hQTab1
  have hN1' : regVal t1 0 = n :=
    (regVal_of_preserves hrun1 (qCode6_preserves (r := 0) (by decide))).trans hN1
  have hL1' : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 (qCode6_preserves (r := 1) (by decide))).trans hL1
  have hmemQ : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 qCode6_memSafe).trans hmem
  cases hq : qConjOK hn u rr with
  | false =>
    have hQ0 : (t1.get qOK).val = 0 := hOK1.trans (bit_eq_zero_of_eq_false hq)
    have hrunB : Runs bQ t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hQ0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hQ1 : (t1.get qOK).val = 1 := hOK1.trans (bit_eq_one_of_eq_true hq)
    have hU2' : memVal t1 (SB + 5) = u + 2 := (memVal_congr (a := SB + 5) hmemQ).trans hU2
    have hOne' : memVal t1 (SB + 7) = 1 := (memVal_congr (a := SB + 7) hmemQ).trans hOne
    have hNL4' : memVal t1 (SB + 3) = n * L + 4 := (memVal_congr (a := SB + 3) hmemQ).trans hNL4
    have hNL8' : memVal t1 (SB + 4) = n * L + 8 := (memVal_congr (a := SB + 4) hmemQ).trans hNL8
    have hCb' : memVal t1 (SB + 0) = cb := (memVal_congr (a := SB + 0) hmemQ).trans hCb
    have hGBase' : memVal t1 (SB + 1) = gBase := (memVal_congr (a := SB + 1) hmemQ).trans hGBase
    have hCnt' : CntMem t1 cb (fun a => readCount g a) := by
      intro a
      unfold CntMem at hCnt
      rw [hmemQ]
      exact hCnt a
    have hAcc' : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
      obtain ⟨hA1, hA2⟩ := hAcc
      exact ⟨fun a => by rw [hmemQ]; exact hA1 a, fun a => by rw [hmemQ]; exact hA2 a⟩
    have hGmem' : GMem t1 gBase g := by
      intro j
      rw [hmemQ]
      exact hGmem j
    have hu_nL : u ≤ n * L := by
      have h1 : u ≤ n := by
        have h := (gate_eq_true_iff L u n).mp hgate
        have hpos : 0 < 10 ^ 7 * L := Nat.mul_pos (by norm_num) (by omega)
        have h2 : u + ceilLog2 L + 3 ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := by
          calc u + ceilLog2 L + 3 = 1 * (u + ceilLog2 L + 3) := by ring
            _ ≤ 10 ^ 7 * L * (u + ceilLog2 L + 3) := Nat.mul_le_mul_right _ hpos
        omega
      calc u ≤ n := h1
        _ = n * 1 := by ring
        _ ≤ n * L := Nat.mul_le_mul_left n (by omega)
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterVum_runs hn hL0 hL2 (by omega) t1 g rr cb gBase hgate hN1' hL1' hU2' hOne'
        hNL4' hNL8' hCb' hcb4 hCnt' hAcc' hGBase' hGw hGmem'
    have hrunB : Runs bQ t1 t2 (1 + K2) :=
      Runs.yes (by rw [hQ1]; norm_num) hrun2
    refine ⟨_, _, Runs.seq hrunQS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

/-! ## 11. The assembled fragment -/

set_option maxHeartbeats 1600000 in
/-- **The assembled guard fragment.**  From the prepared inputs of `GuardIn`,
one run of `guardMidCode` costs at most `4000 * (nL + 1)` steps and leaves in
`outOK` the conjunction bit of the gate, `(Q)`, `(V)`, `(UM)` and primitivity
stages. -/
theorem guardMid_runs {L n u : ℕ} (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L) (hu : 6 ≤ u)
    (st : State (width n L)) (g : DNARead L) (rr : Fin n → DNARead L)
    (B2 rb gb cb gBase qbase : ℕ) (hin : GuardIn st L n u B2 rb gb cb gBase qbase g rr) :
    ∃ t K, Runs guardMidCode st t K ∧ K ≤ 4000 * (n * L + 1) ∧
      regVal t outOK = (if (gate L u n && qConjOK hn u rr && vConjOK hn (u + 2) g rr &&
        umConjOK hn hL0 u g rr && primOK g) then 1 else 0) := by
  obtain ⟨h2, hmem⟩ := gateSetup_spec st hin.hU
  have hrunGS : Runs (block (ldList gateSetup)) st (execBlock (ldList gateSetup) st) 5 := by
    have h := block_runs (ldList gateSetup) st
    rw [show 2 * (ldList gateSetup).length + 1 = 5 by
      rw [ldList_length, gateSetup_length]] at h
    exact h
  have hN1 : regVal (execBlock (ldList gateSetup) st) 0 = n :=
    (regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 0) (by decide) (by decide))).trans hin.hN
  have hL1 : regVal (execBlock (ldList gateSetup) st) 1 = L :=
    (regVal_of_preserves hrunGS
      (ldList_preserves gateSetup (r := 1) (by decide) (by decide))).trans hin.hL
  obtain ⟨t1, K1, hrun1, hOK1, hK1, hK1le⟩ :=
    gateCode_runs (execBlock (ldList gateSetup) st) (by omega) hL2 hN1 hL1 h2
  have hmemG : t1.mem = st.mem :=
    (AssemblyP1.Noisy5BLGuardRAM6.Runs.mem_eq hrun1 gateCode_memSafe).trans hmem
  have hN2 : regVal t1 0 = n :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans hN1
  have hL2r : regVal t1 1 = L :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans hL1
  have hU2 : regVal t1 2 = u :=
    (regVal_of_preserves hrun1 (gateCode_preserves (by decide))).trans h2
  cases hg : gate L u n with
  | false =>
    have hG0 : (t1.get gOK).val = 0 :=
      hOK1.trans (by rw [hg]; rfl)
    have hrunB : Runs bGate t1 (execBlock [Instr.imm outOK 0] t1) (1 + 3) :=
      Runs.no hG0 (fail_runs t1)
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [fail_val]
    simp
  | true =>
    have hG1 : (t1.get gOK).val = 1 :=
      hOK1.trans (by rw [hg]; rfl)
    have hQBase : memVal t1 (SB + 2) = qbase :=
      (memVal_congr (a := SB + 2) hmemG).trans hin.hQBase
    have hQTab : QTabMem t1 qbase n L u rr := by
      intro j
      rw [hmemG]
      exact hin.hQTab j
    have hU2' : memVal t1 (SB + 5) = u + 2 := (memVal_congr (a := SB + 5) hmemG).trans hin.hU2
    have hOne' : memVal t1 (SB + 7) = 1 := (memVal_congr (a := SB + 7) hmemG).trans hin.hOne
    have hNL4' : memVal t1 (SB + 3) = n * L + 4 := (memVal_congr (a := SB + 3) hmemG).trans hin.hNL4
    have hNL8' : memVal t1 (SB + 4) = n * L + 8 := (memVal_congr (a := SB + 4) hmemG).trans hin.hNL8
    have hCb' : memVal t1 (SB + 0) = cb := (memVal_congr (a := SB + 0) hmemG).trans hin.hCb
    have hGBase' : memVal t1 (SB + 1) = gBase :=
      (memVal_congr (a := SB + 1) hmemG).trans hin.hGBase
    have hCnt' : CntMem t1 cb (fun a => readCount g a) := by
      intro a
      rw [hmemG]
      exact hin.hCnt a
    have hAcc' : AccMem t1 (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr) := by
      obtain ⟨hA1, hA2⟩ := hin.hAcc
      exact ⟨fun a => by rw [hmemG]; exact hA1 a, fun a => by rw [hmemG]; exact hA2 a⟩
    have hGmem' : GMem t1 gBase g := by
      intro j
      rw [hmemG]
      exact hin.hGMem j
    obtain ⟨t2, K2, hrun2, hK2, hout2⟩ :=
      afterQ_runs hn hL0 hL2 hu t1 g rr cb gBase qbase hg hN2 hL2r hU2 hQBase
        hin.hQw hQTab hU2' hOne' hNL4' hNL8' hCb' hin.hCb4 hCnt' hAcc' hGBase' hin.hGw hGmem'
    have hrunB : Runs bGate t1 t2 (1 + K2) :=
      Runs.yes (by rw [hG1]; norm_num) hrun2
    have hnL2 : 2 ≤ n * L := by
      have h1 : 1 ≤ n := hn
      have h2 := Nat.mul_le_mul h1 hL2
      simpa using h2
    refine ⟨_, _, Runs.seq hrunGS (Runs.seq hrun1 hrunB), by omega, ?_⟩
    rw [hout2]
    simp

end AssemblyP1.Noisy5BLGuardRAM19
