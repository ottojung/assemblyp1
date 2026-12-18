import AssemblyP1.Noisy5BLGuardRAM27

/-!
# Operational word-RAM refinement of the whole guard assembly, part 9
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

The q35 packet: a memory footprint for the `(S)` chain.  The q34 review
recorded (R4, item 10) that `sConj_runs` returns no memory equation, so the
small-`L` branch could not be ordered around the `(S)` chain.  The `(S)`
branch stores only to the scratch cells `1` (`bumpU`) and `5` (`sLinSetup`,
`accBlock`); this module makes that usable:

* `scanBlock` walks an instruction list tracking the immediate constants of
  registers (an `imm` fixes a register, a `mov` copies, every other write
  forgets it) and fails at a store whose address is not a known member of
  the allowed set `A`;
* `codeScan` threads that knowledge through sequential composition, checks
  both arms of a branch and runs the body of a loop from the empty
  environment (a loop body may execute many times, so it must be safe with
  no knowledge of the incoming registers);
* `CodeWritesOnly A c` is the resulting syntactic condition on a `Code`;
* `scanBlock_frame` and `Runs.mem_frame`: a run of such a code preserves
  every memory cell outside `A` (as a natural address below `2 ^ w`);
* `sBranchCode_writesOnly` and `sBranch_mem_frame`: the `(S)` branch
  (`bumpU; sConjCode`) writes only the cells `1` and `5`, hence preserves
  the length cell `SB + 16`, the count cell `0`, the count table, the
  letter accumulators, the read region, the genome region and the
  primitivity genome copy.

This is a footprint lemma, not the small-`L` assembly: no `Runs` whose
output is `psiOK` on `L <= 17` is proved here.  E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM28

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same)
open AssemblyP1.Noisy5BLGuardRAM (regVal_put)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def)
open AssemblyP1.Noisy5BLGuardRAM (CntMem AccMem ReadsFlat)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. The footprint scan -/

/-- Walk an instruction list with a map of registers whose value is a known
constant.  An `imm` records its literal, a `mov` copies the source's record,
every other register write forgets the record.  A store is accepted only if
its address register is known and the value is a member of `A`.  `none`
means the scan found a store it cannot place. -/
def scanBlock (A : Finset ℕ) : (Reg → Option ℕ) → List Instr → Option (Reg → Option ℕ)
  | kn, [] => some kn
  | kn, .imm d k :: is => scanBlock A (Function.update kn d (some k)) is
  | kn, .mov d src :: is => scanBlock A (Function.update kn d (kn src)) is
  | kn, .bin _ d _ _ :: is => scanBlock A (Function.update kn d none) is
  | kn, .load d _ :: is => scanBlock A (Function.update kn d none) is
  | kn, .store a _ :: is =>
      match kn a with
      | some v => if v ∈ A then scanBlock A kn is else none
      | none => none
  | kn, .readBit d ok :: is =>
      scanBlock A (Function.update (Function.update kn d none) ok none) is

/-- Thread the tracked constants through a code.  A branch requires both
arms and forgets everything afterwards; a loop checks its body from the
empty environment and forgets everything afterwards. -/
def codeScan (A : Finset ℕ) : (Reg → Option ℕ) → Code → Option (Reg → Option ℕ)
  | kn, .skip => some kn
  | kn, .prim i => scanBlock A kn [i]
  | kn, .seq a b =>
      match codeScan A kn a with
      | some kn1 => codeScan A kn1 b
      | none => none
  | kn, .branch _ a b =>
      match codeScan A kn a, codeScan A kn b with
      | some _, some _ => some (fun _ => none)
      | _, _ => none
  | _kn, .loop _ body =>
      match codeScan A (fun _ => none) body with
      | some _ => some (fun _ => none)
      | none => none

/-- A code writes only inside `A`: every store in every reachable position
has an address register whose value is an immediate constant in `A`, checked
with no knowledge about the incoming registers.  Boolean-valued so that a
concrete code can be checked by evaluation. -/
def writesOnly (A : Finset ℕ) (c : Code) : Bool := (codeScan A (fun _ => none) c).isSome

/-- The propositional form of the footprint condition. -/
def CodeWritesOnly (A : Finset ℕ) (c : Code) : Prop := writesOnly A c = true

/-! ## 2. Scan correctness -/

/-- The scan is sound: from a state whose registers match the tracked
constants (for the values that matter, those in `A`), the executed block
keeps the tracked constants correct and leaves every cell outside `A`
unchanged. -/
theorem scanBlock_frame {w : ℕ} (A : Finset ℕ) (hA : ∀ v ∈ A, v < 2 ^ w) :
    ∀ (is : List Instr) (kn kn' : Reg → Option ℕ) (s : State w),
      scanBlock A kn is = some kn' →
      (∀ (r : Reg) (v : ℕ), kn r = some v → v ∈ A → regVal s r = v) →
      (∀ (r : Reg) (v : ℕ), kn' r = some v → v ∈ A → regVal (execBlock is s) r = v) ∧
      (∀ a, a < 2 ^ w → a ∉ A → memVal (execBlock is s) a = memVal s a) := by
  intro is
  induction is with
  | nil =>
      intro kn kn' s h hkn
      simp only [scanBlock, Option.some.injEq] at h
      subst h
      exact ⟨hkn, fun a _ _ => rfl⟩
  | cons i is ih =>
      intro kn kn' s h hkn
      cases i with
      | imm d k =>
          have h' : scanBlock A (Function.update kn d (some k)) is = some kn' := h
          have hkn' : ∀ (r : Reg) (v : ℕ),
              Function.update kn d (some k) r = some v → v ∈ A →
              regVal ((Instr.imm d k).exec s) r = v := by
            intro r v hv hvA
            by_cases hrd : r = d
            · rw [hrd] at hv ⊢
              rw [Function.update_self] at hv
              have hkv : k = v := Option.some.inj hv
              have hkw : k < 2 ^ w := hkv ▸ hA v hvA
              rw [show (Instr.imm d k).exec s = s.put d (encode w k) from rfl,
                at_put_same, encode_exact w k hkw]
              exact hkv
            · have hr : regVal ((Instr.imm d k).exec s) r = regVal s r := by
                rw [show (Instr.imm d k).exec s = s.put d (encode w k) from rfl,
                  regVal_put, ite_eq_right hrd]
              rw [hr]
              exact hkn r v (by rwa [Function.update_of_ne hrd] at hv) hvA
          obtain ⟨hreg, hmem⟩ := ih _ _ _ h' hkn'
          exact ⟨hreg, fun a ha haA => (hmem a ha haA).trans rfl⟩
      | mov d src =>
          have h' : scanBlock A (Function.update kn d (kn src)) is = some kn' := h
          have hkn' : ∀ (r : Reg) (v : ℕ),
              Function.update kn d (kn src) r = some v → v ∈ A →
              regVal ((Instr.mov d src).exec s) r = v := by
            intro r v hv hvA
            by_cases hrd : r = d
            · rw [hrd] at hv ⊢
              rw [Function.update_self] at hv
              rw [show (Instr.mov d src).exec s = s.put d (s.get src) from rfl, at_put_same]
              exact hkn src v hv hvA
            · have hr : regVal ((Instr.mov d src).exec s) r = regVal s r := by
                rw [show (Instr.mov d src).exec s = s.put d (s.get src) from rfl,
                  regVal_put, ite_eq_right hrd]
              rw [hr]
              exact hkn r v (by rwa [Function.update_of_ne hrd] at hv) hvA
          obtain ⟨hreg, hmem⟩ := ih _ _ _ h' hkn'
          exact ⟨hreg, fun a ha haA => (hmem a ha haA).trans rfl⟩
      | bin op d a b =>
          have h' : scanBlock A (Function.update kn d none) is = some kn' := h
          have hkn' : ∀ (r : Reg) (v : ℕ),
              Function.update kn d none r = some v → v ∈ A →
              regVal ((Instr.bin op d a b).exec s) r = v := by
            intro r v hv hvA
            have hrd : r ≠ d := by
              intro hd
              rw [hd, Function.update_self] at hv
              cases hv
            have hr : regVal ((Instr.bin op d a b).exec s) r = regVal s r := by
              rw [show (Instr.bin op d a b).exec s = s.put d (op.eval (s.get a) (s.get b))
                from rfl, regVal_put, ite_eq_right hrd]
            rw [hr]
            exact hkn r v (by rwa [Function.update_of_ne hrd] at hv) hvA
          obtain ⟨hreg, hmem⟩ := ih _ _ _ h' hkn'
          exact ⟨hreg, fun a ha haA => (hmem a ha haA).trans rfl⟩
      | load d a =>
          have h' : scanBlock A (Function.update kn d none) is = some kn' := h
          have hkn' : ∀ (r : Reg) (v : ℕ),
              Function.update kn d none r = some v → v ∈ A →
              regVal ((Instr.load d a).exec s) r = v := by
            intro r v hv hvA
            have hrd : r ≠ d := by
              intro hd
              rw [hd, Function.update_self] at hv
              cases hv
            have hr : regVal ((Instr.load d a).exec s) r = regVal s r := by
              rw [show (Instr.load d a).exec s = s.put d (s.mem (s.get a)) from rfl,
                regVal_put, ite_eq_right hrd]
            rw [hr]
            exact hkn r v (by rwa [Function.update_of_ne hrd] at hv) hvA
          obtain ⟨hreg, hmem⟩ := ih _ _ _ h' hkn'
          exact ⟨hreg, fun a ha haA => (hmem a ha haA).trans rfl⟩
      | store a src =>
          simp only [scanBlock] at h
          cases hka : kn a with
          | none =>
              simp only [hka] at h
              exact absurd h (by simp)
          | some v =>
              simp only [hka] at h
              by_cases hvA : v ∈ A
              · rw [ite_eq_left hvA] at h
                have h' : scanBlock A kn is = some kn' := h
                have ha : regVal s a = v := hkn a v hka hvA
                have hkn' : ∀ (r : Reg) (v' : ℕ), kn r = some v' → v' ∈ A →
                    regVal ((Instr.store a src).exec s) r = v' := by
                  intro r v' hv' hv'A
                  exact hkn r v' hv' hv'A
                obtain ⟨hreg, hmem⟩ := ih _ _ _ h' hkn'
                refine ⟨hreg, fun b hb hbA => ?_⟩
                have hne : encode w b ≠ s.get a := by
                  intro he
                  have hbv : b = v := by
                    have := congrArg Fin.val he
                    rw [show (s.get a).val = v from ha] at this
                    simpa [encode_exact w b hb] using this
                  exact hbA (hbv ▸ hvA)
                calc memVal (execBlock (Instr.store a src :: is) s) b
                    = memVal (execBlock is ((Instr.store a src).exec s)) b := rfl
                  _ = memVal ((Instr.store a src).exec s) b := hmem b hb hbA
                  _ = memVal s b := by
                      unfold memVal
                      rw [show (Instr.store a src).exec s = s.write (s.get a) (s.get src) from rfl,
                        mem_write_other _ _ _ _ hne]
              · rw [ite_eq_right hvA] at h
                exact absurd h (by simp)
      | readBit d ok =>
          have h' : scanBlock A (Function.update (Function.update kn d none) ok none) is =
              some kn' := h
          have hkn' : ∀ (r : Reg) (v : ℕ),
              Function.update (Function.update kn d none) ok none r = some v → v ∈ A →
              regVal ((Instr.readBit d ok).exec s) r = v := by
            intro r v hv hvA
            have hrok : r ≠ ok := by
              intro hok
              rw [hok, Function.update_self] at hv
              cases hv
            have hrd : r ≠ d := by
              intro hd
              rw [hd] at hv hrok
              rw [Function.update_of_ne hrok, Function.update_self] at hv
              cases hv
            have hr : regVal ((Instr.readBit d ok).exec s) r = regVal s r := by
              unfold Instr.exec
              cases s.bits with
              | nil => rw [regVal_put, ite_eq_right hrok, regVal_put, ite_eq_right hrd]
              | cons b bs =>
                  rw [regVal_put, ite_eq_right hrok, regVal_put, ite_eq_right hrd]
                  rfl
            rw [hr]
            exact hkn r v (by
              rw [Function.update_of_ne hrok, Function.update_of_ne hrd] at hv
              exact hv) hvA
          obtain ⟨hreg, hmem⟩ := ih _ _ _ h' hkn'
          refine ⟨hreg, fun a ha haA => ?_⟩
          have hmemread : ((Instr.readBit d ok).exec s).mem = s.mem := by
            unfold Instr.exec
            cases s.bits with
            | nil => rfl
            | cons b bs => rfl
          exact (hmem a ha haA).trans (by
            show memVal ((Instr.readBit d ok).exec s) a = memVal s a
            unfold memVal
            rw [hmemread])

/-! ## 3. The footprint of a run -/

/-- The empty environment satisfies the register invariant vacuously. -/
theorem none_invariant {w : ℕ} {A : Finset ℕ} {s : State w} :
    ∀ (r : Reg) (v : ℕ), (fun _ => none : Reg → Option ℕ) r = some v → v ∈ A →
      regVal s r = v :=
  fun r v hv _ => absurd hv (by simp)

/-- A loop whose scan succeeds has a body whose scan from the empty
environment succeeds. -/
theorem codeScan_loop_some {A : Finset ℕ} {kn kn' : Reg → Option ℕ} {r : Reg} {body : Code}
    (h : codeScan A kn (.loop r body) = some kn') :
    ∃ k1, codeScan A (fun _ => none) body = some k1 := by
  simp only [codeScan] at h
  cases h1 : codeScan A (fun _ => none) body with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some k1 => exact ⟨k1, rfl⟩

/-- A branch whose scan succeeds has a scanned yes-arm. -/
theorem codeScan_branch_left {A : Finset ℕ} {kn kn' : Reg → Option ℕ} {r : Reg} {a b : Code}
    (h : codeScan A kn (.branch r a b) = some kn') :
    ∃ k1, codeScan A kn a = some k1 := by
  simp only [codeScan] at h
  cases h1 : codeScan A kn a with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some k1 =>
      cases h2 : codeScan A kn b with
      | none => rw [h1, h2] at h; exact absurd h (by simp)
      | some k2 => exact ⟨k1, rfl⟩

/-- A branch whose scan succeeds has a scanned no-arm. -/
theorem codeScan_branch_right {A : Finset ℕ} {kn kn' : Reg → Option ℕ} {r : Reg} {a b : Code}
    (h : codeScan A kn (.branch r a b) = some kn') :
    ∃ k2, codeScan A kn b = some k2 := by
  simp only [codeScan] at h
  cases h1 : codeScan A kn a with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some k1 =>
      cases h2 : codeScan A kn b with
      | none => rw [h1, h2] at h; exact absurd h (by simp)
      | some k2 => exact ⟨k2, rfl⟩

/-- A run of a code whose stores are all placed inside `A` preserves every
cell outside `A`. -/
theorem Runs.mem_frame {w : ℕ} {c : Code} {s t : State w} {k : ℕ} (h : Runs c s t k)
    (A : Finset ℕ) (hA : ∀ v ∈ A, v < 2 ^ w) (hc : CodeWritesOnly A c) :
    ∀ a, a < 2 ^ w → a ∉ A → memVal t a = memVal s a := by
  obtain ⟨kn0, hkn0⟩ := Option.isSome_iff_exists.mp
    (show (codeScan A (fun _ => none) c).isSome = true from hc)
  suffices aux : ∀ (c : Code) (s t : State w) (k : ℕ), Runs c s t k →
      ∀ (kn kn' : Reg → Option ℕ), codeScan A kn c = some kn' →
      (∀ (r : Reg) (v : ℕ), kn r = some v → v ∈ A → regVal s r = v) →
      (∀ (r : Reg) (v : ℕ), kn' r = some v → v ∈ A → regVal t r = v) ∧
      (∀ a, a < 2 ^ w → a ∉ A → memVal t a = memVal s a) by
    exact (aux c s t k h (fun _ => none) kn0 hkn0 (fun r v hv _ => by cases hv)).2
  intro c s t k hrun
  induction hrun with
  | skip =>
      intro kn kn' hc' hkn
      simp only [codeScan, Option.some.injEq] at hc'
      subst hc'
      exact ⟨hkn, fun a _ _ => rfl⟩
  | prim i s =>
      intro kn kn' hc' hkn
      exact scanBlock_frame A hA [i] kn kn' s hc' hkn
  | seq ha hb iha ihb =>
      intro kn kn' hc' hkn
      simp only [codeScan] at hc'
      split at hc'
      · rename_i kn1 h1
        obtain ⟨hreg1, hframe1⟩ := iha kn kn1 h1 hkn
        obtain ⟨hreg2, hframe2⟩ := ihb kn1 kn' hc' hreg1
        exact ⟨hreg2, fun a ha haA => (hframe2 a ha haA).trans (hframe1 a ha haA)⟩
      · exact absurd hc' (by simp)
  | yes hne ha iha =>
      intro kn kn' hc' hkn
      obtain ⟨k1, h1⟩ := codeScan_branch_left hc'
      obtain ⟨k2, h2⟩ := codeScan_branch_right hc'
      simp only [codeScan, h1, h2, Option.some.injEq] at hc'
      refine ⟨?_, (iha kn k1 h1 hkn).2⟩
      intro r v hv
      rw [← hc'] at hv
      cases hv
  | no hz hb ihb =>
      intro kn kn' hc' hkn
      obtain ⟨k1, h1⟩ := codeScan_branch_left hc'
      obtain ⟨k2, h2⟩ := codeScan_branch_right hc'
      simp only [codeScan, h1, h2, Option.some.injEq] at hc'
      refine ⟨?_, (ihb kn k2 h2 hkn).2⟩
      intro r v hv
      rw [← hc'] at hv
      cases hv
  | done hz =>
      intro kn kn' hc' _
      obtain ⟨k1, h1⟩ := codeScan_loop_some hc'
      have hk' : (fun _ => none) = kn' := by
        simp only [codeScan, h1, Option.some.injEq] at hc'
        exact hc'
      refine ⟨?_, fun a _ _ => rfl⟩
      intro r v hv hvA
      rw [← hk'] at hv
      cases hv
  | more hne hbody hrest ihbody ihrest =>
      intro kn kn' hc' hkn
      obtain ⟨k1, h1⟩ := codeScan_loop_some hc'
      have hk' : (fun _ => none) = kn' := by
        simp only [codeScan, h1, Option.some.injEq] at hc'
        exact hc'
      obtain ⟨hreg1, hframe1⟩ := ihbody (fun _ => none) k1 h1 none_invariant
      obtain ⟨hreg2, hframe2⟩ := ihrest k1 (fun _ => none) (by
        simp only [codeScan]
        rw [h1]) hreg1
      refine ⟨?_, fun a ha haA => (hframe2 a ha haA).trans (hframe1 a ha haA)⟩
      intro r v hv hvA
      exact hreg2 r v (by rwa [← hk'] at hv) hvA

/-! ## 4. The `(S)` branch writes only the cells `1` and `5` -/

open AssemblyP1.Noisy5BLGuardRAM19 (SB SB_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM15 (lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM22 (sBranchCode)

/-- Every allowed address fits the word. -/
theorem one_five_lt_width (n L : ℕ) : ∀ v ∈ ({1, 5} : Finset ℕ), v < 2 ^ width n L := by
  intro v hv
  have h : v = 1 ∨ v = 5 := by simpa using hv
  rcases h with rfl | rfl <;> exact lt_pow_width (by norm_num)

/-- A number at least `6` is not one of the two written cells. -/
theorem not_mem_one_five {a : ℕ} (h : 6 ≤ a) : a ∉ ({1, 5} : Finset ℕ) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  push Not
  omega

/-- The scratch cell `SB + 16` is not one of the two written cells. -/
theorem SB16_not_mem_one_five : (SB + 16) ∉ ({1, 5} : Finset ℕ) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  push Not
  constructor <;> (unfold SB; omega)

/-- The `(S)` branch stores only to the exponent cell `1` (`bumpU`) and the
linear-test accumulator cell `5` (`sLinSetup`, `accBlock`). -/
theorem sBranchCode_writesOnly :
    CodeWritesOnly ({1, 5} : Finset ℕ) sBranchCode := by
  show writesOnly ({1, 5} : Finset ℕ) sBranchCode = true
  decide

/-- A run of the `(S)` branch preserves every memory cell except `1` and
`5`. -/
theorem sBranch_mem_frame {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) :
    ∀ a, a < 2 ^ width n L → a ∉ ({1, 5} : Finset ℕ) → memVal t a = memVal s a :=
  Runs.mem_frame h _ (one_five_lt_width n L) sBranchCode_writesOnly

/-- The `(S)` branch preserves the length scratch cell `SB + 16`. -/
theorem sBranch_memVal_SB16 {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) :
    memVal t (SB + 16) = memVal s (SB + 16) :=
  sBranch_mem_frame h (SB + 16) (SB_add_lt_width n L 16 (by norm_num)) SB16_not_mem_one_five

/-- The `(S)` branch preserves the count scratch cell `0`. -/
theorem sBranch_memVal_zero {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) :
    memVal t 0 = memVal s 0 :=
  sBranch_mem_frame h 0 (lt_pow_width (by norm_num))
    (by decide : (0 : ℕ) ∉ ({1, 5} : Finset ℕ))

/-- The `(S)` branch preserves any cell at least `6`. -/
theorem sBranch_memVal_of_six {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {a : ℕ} (ha : a < 2 ^ width n L) (h6 : 6 ≤ a) :
    memVal t a = memVal s a :=
  sBranch_mem_frame h a ha (not_mem_one_five h6)

/-! ## 5. Register destinations -/

/-- The registers written by an instruction. -/
def instrDests : Instr → List Reg
  | .imm d _ => [d]
  | .mov d _ => [d]
  | .bin _ d _ _ => [d]
  | .load d _ => [d]
  | .store _ _ => []
  | .readBit d ok => [d, ok]

/-- The registers written anywhere in a code. -/
def codeDests : Code → List Reg
  | .skip => []
  | .prim i => instrDests i
  | .seq a b => codeDests a ++ codeDests b
  | .branch _ a b => codeDests a ++ codeDests b
  | .loop _ b => codeDests b

/-- An instruction that does not write `r` leaves `r` alone. -/
theorem instr_get_dests {w : ℕ} (i : Instr) (s : State w) {r : Reg}
    (h : r ∉ instrDests i) : (i.exec s).get r = s.get r := by
  cases i with
  | imm d k => exact get_put_other _ _ _ _ (by simpa [instrDests] using h)
  | mov d src => exact get_put_other _ _ _ _ (by simpa [instrDests] using h)
  | bin op d a b => exact get_put_other _ _ _ _ (by simpa [instrDests] using h)
  | load d a => exact get_put_other _ _ _ _ (by simpa [instrDests] using h)
  | store a src => rfl
  | readBit d ok =>
      have h' : r ≠ d ∧ r ≠ ok := by simpa [instrDests] using h
      unfold Instr.exec
      cases s.bits with
      | nil => rw [get_put_other _ _ _ _ h'.2, get_put_other _ _ _ _ h'.1]
      | cons b bs =>
          rw [get_put_other _ _ _ _ h'.2, get_put_other _ _ _ _ h'.1]
          rfl

/-- A run of a code that never writes `r` leaves `r` alone. -/
theorem Runs.get_frame {w : ℕ} {c : Code} {s t : State w} {k : ℕ} (h : Runs c s t k) :
    ∀ r, r ∉ codeDests c → t.get r = s.get r := by
  induction h with
  | skip => intro r _; rfl
  | prim i s => intro r hr; exact instr_get_dests i s hr
  | seq ha hb iha ihb =>
      intro r hr
      rw [codeDests, List.mem_append, not_or] at hr
      exact (ihb r hr.2).trans (iha r hr.1)
  | yes hne ha iha =>
      intro r hr
      rw [codeDests, List.mem_append, not_or] at hr
      exact iha r hr.1
  | no hz hb ihb =>
      intro r hr
      rw [codeDests, List.mem_append, not_or] at hr
      exact ihb r hr.2
  | done hz => intro r _; rfl
  | more hne hbody hrest ihbody ihrest =>
      intro r hr
      exact (ihrest r hr).trans (ihbody r hr)

/-- The `(S)` branch preserves the length register `1`. -/
theorem sBranch_get_one {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) : t.get 1 = s.get 1 :=
  Runs.get_frame h 1 (by decide)

/-- The read-count register `0` is in the destination set of the `(S)`
branch (some instruction in the tree writes it). -/
theorem sBranch_dests_zero : (0 : Reg) ∈ codeDests sBranchCode := by decide

/-- The only register outside the destination set of the `(S)` branch is
register `1` (the read length), so `1` is the only register the uniform
destination analysis certifies as preserved on every run.  Every other
register has a write somewhere in the tree; a stash of four earlier decision
bits would need a per-path case analysis that this analysis does not
provide, so with it the small branch must run the `(S)` chain last. -/
theorem sBranch_preserved_regs :
    (List.finRange 32).filter (fun r => !(codeDests sBranchCode).contains r) = [1] := by
  decide

/-! ## 6. Memory transfer across the `(S)` branch -/

/-- A word is the encoding of its value. -/
theorem encode_val {w : ℕ} (x : Word w) : encode w x.val = x :=
  Fin.ext (encode_exact w x.val x.isLt)

/-- The `(S)` branch preserves one memory cell outside `{1, 5}`. -/
theorem sBranch_mem_addr {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {a : ℕ} (ha : a < 2 ^ width n L)
    (haA : a ∉ ({1, 5} : Finset ℕ)) :
    t.mem (encode (width n L) a) = s.mem (encode (width n L) a) := by
  have hv := sBranch_mem_frame h a ha haA
  calc t.mem (encode (width n L) a)
      = encode (width n L) (memVal t a) := (encode_val _).symm
    _ = encode (width n L) (memVal s a) := by rw [hv]
    _ = s.mem (encode (width n L) a) := encode_val _

/-- The `(S)` branch preserves a count table. -/
theorem sBranch_CntMem {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {base : ℕ} {c' : DNA → ℕ}
    (h6 : ∀ a : DNA, 6 ≤ base + a.val) (hw : ∀ a : DNA, base + a.val < 2 ^ width n L)
    (hm : CntMem s base c') : CntMem t base c' := by
  intro a
  rw [sBranch_mem_addr h (hw a) (not_mem_one_five (h6 a))]
  exact hm a

/-- The `(S)` branch preserves the two letter accumulators. -/
theorem sBranch_AccMem {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {sumBase sqBase : ℕ} {sums sqs : DNA → ℕ}
    (h6s : ∀ a : DNA, 6 ≤ sumBase + a.val) (hws : ∀ a : DNA, sumBase + a.val < 2 ^ width n L)
    (h6q : ∀ a : DNA, 6 ≤ sqBase + a.val) (hwq : ∀ a : DNA, sqBase + a.val < 2 ^ width n L)
    (hm : AccMem s sumBase sqBase sums sqs) : AccMem t sumBase sqBase sums sqs :=
  ⟨fun a => by
      rw [sBranch_mem_addr h (hws a) (not_mem_one_five (h6s a))]
      exact hm.1 a,
   fun a => by
      rw [sBranch_mem_addr h (hwq a) (not_mem_one_five (h6q a))]
      exact hm.2 a⟩

/-- The `(S)` branch preserves the primitivity genome copy. -/
theorem sBranch_GMem {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {gBase : ℕ} {g : DNARead L}
    (h6 : 6 ≤ gBase) (hw : gBase + L < 2 ^ width n L)
    (hm : GMem s gBase g) :
    GMem t gBase g := by
  intro j
  rw [sBranch_mem_addr h (by have := j.isLt; omega) (not_mem_one_five (by omega))]
  exact hm j

/-- The read-region index stays inside the read region. -/
theorem read_index_lt {n L : ℕ} (i : Fin n) (j : Fin L) : i.val * L + j.val < n * L := by
  have h1 : i.val * L + j.val < i.val * L + L := by have := j.isLt; omega
  have h2 : i.val * L + L = (i.val + 1) * L := by ring
  have h3 : (i.val + 1) * L ≤ n * L := Nat.mul_le_mul_right L (by have := i.isLt; omega)
  rw [h2] at h1
  exact lt_of_lt_of_le h1 h3

/-- The `(S)` branch preserves the flat read region. -/
theorem sBranch_ReadsFlat {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {rb : ℕ} {rr : Fin n → DNARead L}
    (h6 : 6 ≤ rb) (hw : rb + n * L < 2 ^ width n L)
    (hm : ReadsFlat s rb rr) :
    ReadsFlat t rb rr := by
  intro i j
  have hi := read_index_lt i j
  rw [sBranch_mem_addr h (by omega) (not_mem_one_five (by omega))]
  exact hm i j

/-- The `(S)` branch preserves the flat genome region. -/
theorem sBranch_GenomeFlat {L n : ℕ} {s t : State (width n L)} {k : ℕ}
    (h : Runs sBranchCode s t k) {gb : ℕ} {g : DNARead L}
    (h6 : 6 ≤ gb) (hw : gb + L < 2 ^ width n L)
    (hm : GenomeFlat s gb g) :
    GenomeFlat t gb g := by
  intro j
  rw [sBranch_mem_addr h (by have := j.isLt; omega) (not_mem_one_five (by omega))]
  exact hm j

end AssemblyP1.Noisy5BLGuardRAM28
