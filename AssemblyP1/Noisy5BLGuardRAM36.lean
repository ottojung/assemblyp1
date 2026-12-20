import AssemblyP1.Noisy5BLGuardRAM35

/-!
# Preprocessing the derived tables of the guard, part 2: a real genome pass
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM35.lean` fixed the composition shape: any
preprocessing prefix that establishes `GuardIn20W` is additive in E43.
This module builds two of the derived tables for real, in one pass over
the genome `g` of length `L`:

* the genome copy `GMem` at `gBase`;
* the count table `CntMem` at `cb` (the letter counts of `g`).

The pass `preCodeW n L` is a countdown loop: `rK` starts at `L`, the index
`rJ` starts at `0`, and each iteration copies `g j` to `gBase + j`, bumps
the counter `cb + g j`, increments `rJ` and decrements `rK`.  The invariant
`PreInvW` records the counters, the copied prefix, the counted prefix and
the two-interval frame `OutFrame`.

The remaining tables (letter accumulators, `(Q)` table, scratch constants)
are not built here; E43 stays OPEN.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM36

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rJ rOne rAdr rPtr rBase rCnt rTmp rA rAdr2 rTmp2
  encode_ne prefixCount
  prefixCount_zero prefixCount_succ CntMem AccMem)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_sub_val
  regVal_execBlock_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ mov_val)
open AssemblyP1.Noisy5BLGuardRAM6 (execBlock_append)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM14 (regVal_exec_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def load_memVal memVal_store_same
  memVal_store_other lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM19 (cellGb ldList ldList_length ldList_spec ldList_preserves
  rLdTmp)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw SBw_add_lt_width)
open AssemblyP1.Noisy5BLGuardRAM35 (OutFrame OutFrame_refl OutFrame_step update4_zero
  update4_zero_other encode_zero)
open AssemblyP1.ResearchQuestions (DNA DNARead)

/-! ## 1. Registers and the two blocks -/

/-- The countdown `L - j` of the genome pass (a scratch register not used by
`innerCode`). -/
abbrev rK : Reg := 21
/-- A count scratch register (not used by `innerCode`). -/
abbrev rT : Reg := 12

/-- The register part of the setup: zero the count cells and start the
index at zero with the countdown at `L`. -/
def preTailW : List Instr :=
  [.imm rOne 1, .imm rTmp 0,
   .store rCnt rTmp,
   .bin .add rAdr rCnt rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne, .store rAdr rTmp,
   .imm rJ 0, .mov rK AssemblyP1.Noisy5BLGuardRAM14.rL]

/-- The setup: load the three bases, then `preTailW`. -/
def preSetupW (n L : ℕ) : List Instr :=
  ldList [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1), (rBase, cellGb)] ++ preTailW

/-- The loop body: copy the genome letter, advance the pointer and the
index, and decrement the countdown. -/
def preCopyBodyW : List Instr :=
  [.bin .add rAdr rBase rJ,
   .load rA rAdr,
   .bin .add rAdr2 rPtr rJ,
   .store rAdr2 rA,
   .bin .add rJ rJ rOne,
   .bin .sub rK rK rOne]

/-- The preprocessing pass: the setup, the genome-copy loop, the pointer
reload and the counting loop `innerCode`. -/
def preCodeW (n L : ℕ) : Code :=
  .seq (block (preSetupW n L))
    (.seq (.loop rK (block preCopyBodyW))
      (.seq (block [.mov rPtr rBase]) AssemblyP1.Noisy5BLGuardRAM.innerCode))

theorem preTailW_length : preTailW.length = 11 := rfl

theorem preSetupW_length (n L : ℕ) : (preSetupW n L).length = 17 := by
  unfold preSetupW
  rw [List.length_append, ldList_length, preTailW_length]
  rfl

theorem preCopyBodyW_length : preCopyBodyW.length = 6 := rfl

/-! ## 2. Memory of a register operation -/

/-- A put changes no memory cell (word level). -/
theorem mem_put {w : ℕ} (s : State w) (r : Reg) (v : Word w) (β : Word w) :
    (s.put r v).mem β = s.mem β := rfl

/-- A put changes no memory value. -/
theorem memVal_put {w : ℕ} (s : State w) (r : Reg) (v : Word w) (β : ℕ) :
    memVal (s.put r v) β = memVal s β := rfl

/-- A non-store instruction changes no memory cell. -/
theorem memVal_exec_of_not_store {w : ℕ} (s : State w) (β : ℕ) (i : Instr)
    (h : ∀ a r, i ≠ .store a r) : memVal (i.exec s) β = memVal s β := by
  cases i with
  | imm d k => rfl
  | mov d r => rfl
  | bin op d a b => rfl
  | load d a => rfl
  | store a r => exact absurd rfl (h a r)
  | readBit d ok =>
      unfold Instr.exec
      cases s.bits <;> rfl

/-- A store writes exactly one cell (word level). -/
theorem mem_store {w : ℕ} (s : State w) (a r : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hr : regVal s r = x) :
    ((Instr.store a r).exec s).mem = Function.update s.mem (encode w α) (encode w x) := by
  show (s.write (s.get a) (s.get r)).mem = _
  rw [get_of_regVal s a α ha (ha ▸ (s.get a).isLt),
    get_of_regVal s r x hr (hr ▸ (s.get r).isLt)]
  rfl

/-! ## 3. The setup block -/

/-- **The setup block.**  It loads `cb`, `gBase` and `gb`, zeroes the four
count cells and starts `rJ = 0`, `rK = L`, in `35` steps, touching the
memory only on `[cb, cb+4)`. -/
theorem preSetupW_runs {n L cb gBase gb : ℕ} {g : DNARead L} (st : State (width n L))
    (hL : regVal st AssemblyP1.Noisy5BLGuardRAM14.rL = L)
    (hCb : memVal st (SBw n L + 0) = cb)
    (hGBase : memVal st (SBw n L + 1) = gBase)
    (hGb : memVal st cellGb = gb)
    (hCb4 : cb + 4 ≤ 2 ^ width n L) (_hGBaseW : gBase < 2 ^ width n L)
    (_hLw : L < 2 ^ width n L) (hGb2 : cb + 4 ≤ gb) (hGenW : gb + L ≤ 2 ^ width n L)
    (hGenome : GenomeFlat st gb g) :
    ∃ t, Runs (block (preSetupW n L)) st t 35 ∧
      regVal t rJ = 0 ∧ regVal t rK = L ∧ regVal t rBase = gb ∧
      regVal t rPtr = gBase ∧ regVal t rCnt = cb ∧ regVal t rOne = 1 ∧
      (∀ a : DNA, memVal t (cb + a.val) = 0) ∧
      OutFrame st.mem t.mem gBase 0 cb 4 ∧ GenomeFlat t gb g := by
  have h2w : 2 < 2 ^ width n L := lt_pow_width (n := n) (L := L) (c := 2) (by norm_num)
  have h32 : SBw n L + 0 < 2 ^ width n L := SBw_add_lt_width n L 0 (by norm_num)
  have h33 : SBw n L + 1 < 2 ^ width n L := SBw_add_lt_width n L 1 (by norm_num)
  have hcell : cellGb < 2 ^ width n L := by
    unfold cellGb
    exact lt_pow_width (n := n) (L := L) (c := 4) (by norm_num)
  obtain ⟨hval, hmem0⟩ := ldList_spec st
    [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1), (rBase, cellGb)]
    (fun r => if r = rCnt then cb else if r = rPtr then gBase else if r = rBase then gb else 0)
    (by show [rCnt, rPtr, rBase].Nodup; decide)
    (by show rLdTmp ∉ [rCnt, rPtr, rBase]; decide)
    (by
      intro a ha
      obtain ⟨r, hr⟩ := ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with h | h | h
      · obtain ⟨rfl, rfl⟩ := h; exact h32
      · obtain ⟨rfl, rfl⟩ := h; exact h33
      · obtain ⟨rfl, rfl⟩ := h; exact hcell)
    (by
      intro r a hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with h | h | h
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_left rfl]
        exact hCb
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        exact hGBase
      · obtain ⟨rfl, rfl⟩ := h
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
        exact hGb)
  let s0 := execBlock (ldList [(rCnt, SBw n L + 0), (rPtr, SBw n L + 1),
    (rBase, cellGb)]) st
  let b1 := (Instr.imm rOne 1).exec s0
  let b2 := (Instr.imm rTmp 0).exec b1
  let b3 := (Instr.store rCnt rTmp).exec b2
  let b4 := (Instr.bin .add rAdr rCnt rOne).exec b3
  let b5 := (Instr.store rAdr rTmp).exec b4
  let b6 := (Instr.bin .add rAdr rAdr rOne).exec b5
  let b7 := (Instr.store rAdr rTmp).exec b6
  let b8 := (Instr.bin .add rAdr rAdr rOne).exec b7
  let b9 := (Instr.store rAdr rTmp).exec b8
  let b10 := (Instr.imm rJ 0).exec b9
  let b11 := (Instr.mov rK AssemblyP1.Noisy5BLGuardRAM14.rL).exec b10
  have hrun1 : Runs (block (preSetupW n L)) st b11 35 := by
    have h := block_runs (preSetupW n L) st
    have he : execBlock (preSetupW n L) st = b11 := by
      unfold preSetupW
      rw [execBlock_append]
      rfl
    rw [he, preSetupW_length] at h
    exact h
  -- values after the load block
  have hcnt0 : regVal s0 rCnt = cb := by
    have := hval rCnt (SBw n L + 0) (by simp)
    rwa [ite_eq_left rfl] at this
  have hptr0 : regVal s0 rPtr = gBase := by
    have := hval rPtr (SBw n L + 1) (by simp)
    rwa [ite_eq_right (by decide), ite_eq_left rfl] at this
  have hbase0 : regVal s0 rBase = gb := by
    have := hval rBase cellGb (by simp)
    rwa [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at this
  have h1one : regVal b1 rOne = 1 := imm_val s0 rOne 1 (by omega)
  have h2tmp : regVal b2 rTmp = 0 := imm_val b1 rTmp 0 (by omega)
  have h2cnt : regVal b2 rCnt = cb := by
    rw [show regVal b2 rCnt = regVal b1 rCnt from
        regVal_exec_of_preserves b1 (Instr.imm rTmp 0) rCnt (by decide),
      show regVal b1 rCnt = regVal s0 rCnt from
        regVal_exec_of_preserves s0 (Instr.imm rOne 1) rCnt (by decide)]
    exact hcnt0
  have h3cnt : regVal b3 rCnt = cb := by
    rw [show regVal b3 rCnt = regVal b2 rCnt from
      regVal_exec_of_preserves b2 (Instr.store rCnt rTmp) rCnt (by decide)]
    exact h2cnt
  have h3one : regVal b3 rOne = 1 := by
    rw [show regVal b3 rOne = regVal b2 rOne from
      regVal_exec_of_preserves b2 (Instr.store rCnt rTmp) rOne (by decide),
      show regVal b2 rOne = regVal b1 rOne from
      regVal_exec_of_preserves b1 (Instr.imm rTmp 0) rOne (by decide)]
    exact h1one
  have h3tmp : regVal b3 rTmp = 0 := by
    rw [show regVal b3 rTmp = regVal b2 rTmp from
      regVal_exec_of_preserves b2 (Instr.store rCnt rTmp) rTmp (by decide)]
    exact h2tmp
  have h3mem : b3.mem = Function.update b2.mem (encode (width n L) cb) 0 := by
    show (b2.write (b2.get rCnt) (b2.get rTmp)).mem = _
    rw [get_of_regVal b2 rCnt cb h2cnt (by omega),
      get_of_regVal b2 rTmp 0 h2tmp (Nat.two_pow_pos _), encode_zero]
    rfl
  have h4adr : regVal b4 rAdr = cb + 1 :=
    bin_add_val b3 rAdr rCnt rOne _ _ h3cnt h3one (by omega)
  have h4one : regVal b4 rOne = 1 := by
    rw [show regVal b4 rOne = regVal b3 rOne from
      regVal_exec_of_preserves b3 (Instr.bin .add rAdr rCnt rOne) rOne (by decide)]
    exact h3one
  have h4tmp : regVal b4 rTmp = 0 := by
    rw [show regVal b4 rTmp = regVal b3 rTmp from
      regVal_exec_of_preserves b3 (Instr.bin .add rAdr rCnt rOne) rTmp (by decide)]
    exact h3tmp
  have h5adr : regVal b5 rAdr = cb + 1 := by
    rw [show regVal b5 rAdr = regVal b4 rAdr from
      regVal_exec_of_preserves b4 (Instr.store rAdr rTmp) rAdr (by decide)]
    exact h4adr
  have h5one : regVal b5 rOne = 1 := by
    rw [show regVal b5 rOne = regVal b4 rOne from
      regVal_exec_of_preserves b4 (Instr.store rAdr rTmp) rOne (by decide)]
    exact h4one
  have h5tmp : regVal b5 rTmp = 0 := by
    rw [show regVal b5 rTmp = regVal b4 rTmp from
      regVal_exec_of_preserves b4 (Instr.store rAdr rTmp) rTmp (by decide)]
    exact h4tmp
  have h5mem : b5.mem = Function.update b4.mem (encode (width n L) (cb + 1)) 0 := by
    show (b4.write (b4.get rAdr) (b4.get rTmp)).mem = _
    rw [get_of_regVal b4 rAdr (cb + 1) h4adr (by omega),
      get_of_regVal b4 rTmp 0 h4tmp (Nat.two_pow_pos _), encode_zero]
    rfl
  have h6adr : regVal b6 rAdr = cb + 2 :=
    bin_add_val b5 rAdr rAdr rOne (cb + 1) 1 h5adr h5one (by omega)
  have h6one : regVal b6 rOne = 1 := by
    rw [show regVal b6 rOne = regVal b5 rOne from
      regVal_exec_of_preserves b5 (Instr.bin .add rAdr rAdr rOne) rOne (by decide)]
    exact h5one
  have h6tmp : regVal b6 rTmp = 0 := by
    rw [show regVal b6 rTmp = regVal b5 rTmp from
      regVal_exec_of_preserves b5 (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)]
    exact h5tmp
  have h7adr : regVal b7 rAdr = cb + 2 := by
    rw [show regVal b7 rAdr = regVal b6 rAdr from
      regVal_exec_of_preserves b6 (Instr.store rAdr rTmp) rAdr (by decide)]
    exact h6adr
  have h7one : regVal b7 rOne = 1 := by
    rw [show regVal b7 rOne = regVal b6 rOne from
      regVal_exec_of_preserves b6 (Instr.store rAdr rTmp) rOne (by decide)]
    exact h6one
  have h7tmp : regVal b7 rTmp = 0 := by
    rw [show regVal b7 rTmp = regVal b6 rTmp from
      regVal_exec_of_preserves b6 (Instr.store rAdr rTmp) rTmp (by decide)]
    exact h6tmp
  have h7mem : b7.mem = Function.update b6.mem (encode (width n L) (cb + 2)) 0 := by
    show (b6.write (b6.get rAdr) (b6.get rTmp)).mem = _
    rw [get_of_regVal b6 rAdr (cb + 2) h6adr (by omega),
      get_of_regVal b6 rTmp 0 h6tmp (Nat.two_pow_pos _), encode_zero]
    rfl
  have h8adr : regVal b8 rAdr = cb + 3 :=
    bin_add_val b7 rAdr rAdr rOne (cb + 2) 1 h7adr h7one (by omega)
  have h8tmp : regVal b8 rTmp = 0 := by
    rw [show regVal b8 rTmp = regVal b7 rTmp from
      regVal_exec_of_preserves b7 (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)]
    exact h7tmp
  have h9mem : b9.mem = Function.update b8.mem (encode (width n L) (cb + 3)) 0 := by
    show (b8.write (b8.get rAdr) (b8.get rTmp)).mem = _
    rw [get_of_regVal b8 rAdr (cb + 3) h8adr (by omega),
      get_of_regVal b8 rTmp 0 h8tmp (Nat.two_pow_pos _), encode_zero]
    rfl
  have h4mem : b4.mem = b3.mem := funext (fun i => mem_put b3 rAdr _ i)
  have h6mem : b6.mem = b5.mem := funext (fun i => mem_put b5 rAdr _ i)
  have h8mem : b8.mem = b7.mem := funext (fun i => mem_put b7 rAdr _ i)
  have h10j : regVal b10 rJ = 0 := imm_val b9 rJ 0 (by omega)
  -- final register facts: the tail preserves what it does not write
  have h11k : regVal b11 rK = L := by
    show regVal (b10.put rK (b10.get AssemblyP1.Noisy5BLGuardRAM14.rL)) rK = L
    rw [at_put_same]
    have h := regVal_execBlock_of_preserves
      [.imm rOne 1, .imm rTmp 0,
       .store rCnt rTmp,
       .bin .add rAdr rCnt rOne, .store rAdr rTmp,
       .bin .add rAdr rAdr rOne, .store rAdr rTmp,
       .bin .add rAdr rAdr rOne, .store rAdr rTmp,
       .imm rJ 0] s0 AssemblyP1.Noisy5BLGuardRAM14.rL (by decide)
    exact h.trans hL
  have h11base : regVal b11 rBase = gb := by
    have h := regVal_execBlock_of_preserves preTailW s0 rBase (by decide)
    exact h.trans hbase0
  have h11ptr : regVal b11 rPtr = gBase := by
    have h := regVal_execBlock_of_preserves preTailW s0 rPtr (by decide)
    exact h.trans hptr0
  have h11cnt : regVal b11 rCnt = cb := by
    have h := regVal_execBlock_of_preserves preTailW s0 rCnt (by decide)
    exact h.trans hcnt0
  have h11one : regVal b11 rOne = 1 := by
    have h := regVal_execBlock_of_preserves
      [.imm rTmp 0,
       .store rCnt rTmp,
       .bin .add rAdr rCnt rOne, .store rAdr rTmp,
       .bin .add rAdr rAdr rOne, .store rAdr rTmp,
       .bin .add rAdr rAdr rOne, .store rAdr rTmp,
       .imm rJ 0, .mov rK AssemblyP1.Noisy5BLGuardRAM14.rL] b1 rOne (by decide)
    exact h.trans h1one
  have h2mem : b2.mem = s0.mem := by
    rw [show b2.mem = b1.mem from funext (fun i => mem_put b1 rTmp _ i),
      show b1.mem = s0.mem from funext (fun i => mem_put s0 rOne _ i)]
  have h11mem : b11.mem = Function.update (Function.update (Function.update
      (Function.update st.mem (encode (width n L) cb) 0) (encode (width n L) (cb + 1)) 0)
      (encode (width n L) (cb + 2)) 0) (encode (width n L) (cb + 3)) 0 := by
    rw [show b11.mem = b10.mem from funext (fun i => mem_put b10 rK _ i),
      show b10.mem = b9.mem from funext (fun i => mem_put b9 rJ _ i),
      h9mem, h8mem, h7mem, h6mem, h5mem, h4mem, h3mem, h2mem, hmem0]
  refine ⟨b11, hrun1, h10j, h11k, h11base, h11ptr, h11cnt, h11one, ?_, ?_, ?_⟩
  · intro a
    rw [memVal_def, h11mem]
    exact congrArg Fin.val (update4_zero st.mem cb (cb + a.val) hCb4 (by omega)
      (Nat.le_add_right _ _) (by have := a.isLt; omega))
  · intro x hx hx1 hx2
    rw [h11mem]
    exact update4_zero_other st.mem cb x hCb4 hx (by omega)
  · intro j
    have hx : gb + j.val < 2 ^ width n L := by
      have := j.isLt
      omega
    have hmem := update4_zero_other st.mem cb (gb + j.val) hCb4 hx (by omega)
    rw [h11mem]
    rw [hmem]
    exact hGenome j



/-! ## 4. The copy loop -/

/-- The invariant of the copy loop after `k` iterations: the index is `k`,
the countdown is `L - k`, the bases sit in their registers, the first `k`
genome letters are copied to `gBase`, and nothing outside `[gBase, gBase+k)`
has changed. -/
structure CopyInv {w : ℕ} (st0 st : State w) (L gb cb gBase : ℕ)
    (g : DNARead L) (k : ℕ) : Prop where
  hk : k ≤ L
  hJ : regVal st rJ = k
  hK : regVal st rK = L - k
  hBase : regVal st rBase = gb
  hPtr : regVal st rPtr = gBase
  hOne : regVal st rOne = 1
  hCnt : regVal st rCnt = cb
  hGenome : GenomeFlat st gb g
  hG : ∀ j : Fin L, j.val < k → memVal st (gBase + j.val) = (g j).val
  hFrame : ∀ x : ℕ, x < 2 ^ w → ¬(gBase ≤ x ∧ x < gBase + k) →
    st.mem (encode w x) = st0.mem (encode w x)

/-- The initial invariant. -/
theorem copyInv_init {n L gb cb gBase : ℕ} (st0 st : State (width n L))
    (g : DNARead L) (hGenome : GenomeFlat st gb g) (hOne : regVal st rOne = 1)
    (hJ : regVal st rJ = 0) (hK : regVal st rK = L) (hBase : regVal st rBase = gb)
    (hCnt : regVal st rCnt = cb) (hPtr : regVal st rPtr = gBase)
    (hFrame : ∀ x : ℕ, x < 2 ^ width n L → ¬(gBase ≤ x ∧ x < gBase + 0) →
      st.mem (encode (width n L) x) = st0.mem (encode (width n L) x)) :
    CopyInv st0 st L gb cb gBase g 0 := by
  refine ⟨Nat.zero_le _, hJ, ?_, hBase, hPtr, hOne, hCnt, hGenome, ?_, hFrame⟩
  · rw [hK, Nat.sub_zero]
  · intro j hj
    exact absurd hj (Nat.not_lt_zero _)

/-- Register carry from a kernel-reducible preservation check. -/
theorem regVal_execBlock_of_preservesB {w : ℕ} (is : List Instr) (s : State w) (r : Reg)
    (h : is.all (AssemblyP1.Noisy5BLGuardRAM35.preservesB r) = true) :
    regVal (execBlock is s) r = regVal s r := by
  apply regVal_execBlock_of_preserves
  have h' : is.all (fun i => decide (AssemblyP1.CleanRAMRegisterFrame.preservesInstr r i)) = true := by
    rw [AssemblyP1.Noisy5BLGuardRAM35.all_decide_preserves_eq]
    exact h
  exact AssemblyP1.Noisy5BLGuardRAM2.preserves_of_all h'

/-- A one-instruction execBlock. -/
theorem execBlock_one {w : ℕ} (i : Instr) (s : State w) :
    execBlock [i] s = i.exec s := rfl

/-- One step of the copy body.  `t` is the next state of the chain. -/
theorem preCopy_step {n L gb cb gBase : ℕ} (st0 st : State (width n L))
    (g : DNARead L) {k : ℕ} (hGenW : gb + L ≤ 2 ^ width n L)
    (hGw : gBase + L ≤ 2 ^ width n L) (hLw : L < 2 ^ width n L)
    (hDisj : gBase + L ≤ gb ∨ gb + L ≤ gBase)
    (inv : CopyInv st0 st L gb cb gBase g k) (hk : k < L) :
    ∃ t, Runs (block preCopyBodyW) st t 13 ∧ CopyInv st0 t L gb cb gBase g (k + 1) := by
  have hkaddr : gb + k < 2 ^ width n L := by omega
  have hkaddr2 : gBase + k < 2 ^ width n L := by omega
  have hletter : (g ⟨k, hk⟩).val < 4 := by have := (g ⟨k, hk⟩).isLt; omega
  have hletterW : (g ⟨k, hk⟩).val < 2 ^ width n L := by
    have h4 : 4 < 2 ^ width n L := lt_pow_width (n := n) (L := L) (c := 4) (by norm_num)
    omega
  have hne : gBase + k ≠ gb + k := by
    rcases hDisj with h | h <;> omega
  let b1 := (Instr.bin .add rAdr rBase rJ).exec st
  let b2 := (Instr.load rA rAdr).exec b1
  let b3 := (Instr.bin .add rAdr2 rPtr rJ).exec b2
  let b4 := (Instr.store rAdr2 rA).exec b3
  let b5 := (Instr.bin .add rJ rJ rOne).exec b4
  let b6 := (Instr.bin .sub rK rK rOne).exec b5
  have hrun : Runs (block preCopyBodyW) st b6 13 := by
    have h := block_runs preCopyBodyW st
    have he : execBlock preCopyBodyW st = b6 := rfl
    rw [he, preCopyBodyW_length] at h
    exact h
  have h1adr : regVal b1 rAdr = gb + k :=
    bin_add_val st rAdr rBase rJ gb k inv.hBase inv.hJ hkaddr
  have h2a : regVal b2 rA = (g ⟨k, hk⟩).val :=
    load_val b1 rA rAdr (gb + k) _ h1adr (inv.hGenome ⟨k, hk⟩) hletterW
  have h3adr2 : regVal b3 rAdr2 = gBase + k :=
    bin_add_val b2 rAdr2 rPtr rJ gBase k
      ((regVal_execBlock_of_preservesB ((preCopyBodyW.take 2)) st rPtr (by decide)).trans inv.hPtr)
      ((regVal_execBlock_of_preservesB ((preCopyBodyW.take 2)) st rJ (by decide)).trans inv.hJ)
      hkaddr2
  have h3a : regVal b3 rA = (g ⟨k, hk⟩).val := by
    rw [show regVal b3 rA = regVal b2 rA from
      regVal_exec_of_preserves b2 (Instr.bin .add rAdr2 rPtr rJ) rA (by decide)]
    exact h2a
  have h4mem : b4.mem = Function.update st.mem (encode (width n L) (gBase + k))
      (encode (width n L) (g ⟨k, hk⟩).val) := by
    have h3mem : b3.mem = st.mem := by
      rw [show b3.mem = b2.mem from funext (fun i => mem_put b2 rAdr2 _ i),
        show b2.mem = b1.mem from funext (fun i => mem_put b1 rA _ i),
        show b1.mem = st.mem from funext (fun i => mem_put st rAdr _ i)]
    rw [mem_store b3 rAdr2 rA (gBase + k) (g ⟨k, hk⟩).val h3adr2 h3a, h3mem]
  have h5j : regVal b5 rJ = k + 1 :=
    bin_add_val b4 rJ rJ rOne k 1
      ((regVal_execBlock_of_preservesB ((preCopyBodyW.take 4)) st rJ (by decide)).trans inv.hJ)
      ((regVal_execBlock_of_preservesB ((preCopyBodyW.take 4)) st rOne (by decide)).trans inv.hOne)
      (by omega)
  have h5k : regVal b5 rK = L - k :=
    (regVal_execBlock_of_preservesB ((preCopyBodyW.take 5)) st rK (by decide)).trans inv.hK
  have h5one : regVal b5 rOne = 1 :=
    (regVal_execBlock_of_preservesB ((preCopyBodyW.take 5)) st rOne (by decide)).trans inv.hOne
  have h6k : regVal b6 rK = L - (k + 1) := by
    have h := bin_sub_val b5 rK rK rOne (L - k) 1 h5k h5one
    rw [h]
    omega
  have h6mem : b6.mem = b4.mem := by
    rw [show b6.mem = b5.mem from funext (fun i => mem_put b5 rK _ i),
      show b5.mem = b4.mem from funext (fun i => mem_put b4 rJ _ i)]
  refine ⟨b6, hrun, by omega, h5j, h6k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show regVal b6 rBase = regVal st rBase from
      regVal_execBlock_of_preservesB (preCopyBodyW) st rBase (by decide)]
    exact inv.hBase
  · rw [show regVal b6 rPtr = regVal st rPtr from
      regVal_execBlock_of_preservesB (preCopyBodyW) st rPtr (by decide)]
    exact inv.hPtr
  · rw [show regVal b6 rOne = regVal st rOne from
      regVal_execBlock_of_preservesB (preCopyBodyW) st rOne (by decide)]
    exact inv.hOne
  · rw [show regVal b6 rCnt = regVal st rCnt from
      regVal_execBlock_of_preservesB (preCopyBodyW) st rCnt (by decide)]
    exact inv.hCnt
  · intro j
    have hxjW : gb + j.val < 2 ^ width n L := by omega
    apply Fin.ext
    show (b6.mem (encode (width n L) (gb + j.val))).val =
      (encode (width n L) (g j).val).val
    have h64 : (b6.mem (encode (width n L) (gb + j.val))).val =
        (b4.mem (encode (width n L) (gb + j.val))).val := by rw [h6mem]
    have h43 : (b4.mem (encode (width n L) (gb + j.val))).val =
        (b3.mem (encode (width n L) (gb + j.val))).val := by
      show (Function.update b3.mem (b3.get rAdr2) (b3.get rA)
        (encode (width n L) (gb + j.val))).val =
        (b3.mem (encode (width n L) (gb + j.val))).val
      rw [show b3.get rAdr2 = encode (width n L) (gBase + k) from
          get_of_regVal b3 rAdr2 (gBase + k) h3adr2 (by omega),
        show b3.get rA = encode (width n L) (g ⟨k, hk⟩).val from
          get_of_regVal b3 rA (g ⟨k, hk⟩).val h3a hletterW,
        Function.update_of_ne (encode_ne hxjW (by omega) (by omega))]
    have h32 : (b3.mem (encode (width n L) (gb + j.val))).val =
        (b2.mem (encode (width n L) (gb + j.val))).val := by
      show ((b2.put rAdr2 _).mem _).val = _; rfl
    have h21 : (b2.mem (encode (width n L) (gb + j.val))).val =
        (b1.mem (encode (width n L) (gb + j.val))).val := by
      show ((b1.put rA _).mem _).val = _; rfl
    have h10 : (b1.mem (encode (width n L) (gb + j.val))).val =
        (st.mem (encode (width n L) (gb + j.val))).val := by
      show ((st.put rAdr _).mem _).val = _; rfl
    rw [h64, h43, h32, h21, h10]
    exact congrArg Fin.val (inv.hGenome j)
  · intro j hj
    have hjL : j.val < L := j.isLt
    by_cases hjk : j.val = k
    · have hje : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [hje]
      have h64 : memVal b6 (gBase + k) = memVal b4 (gBase + k) := by
        show (b6.mem (encode (width n L) (gBase + k))).val =
          (b4.mem (encode (width n L) (gBase + k))).val
        rw [h6mem]
      rw [h64]
      exact memVal_store_same b3 rAdr2 rA (gBase + k) (g ⟨k, hk⟩).val h3adr2 h3a
    · have hxj : gBase + j.val < 2 ^ width n L := by omega
      have h64 : memVal b6 (gBase + j.val) = memVal b4 (gBase + j.val) := by
        show (b6.mem (encode (width n L) (gBase + j.val))).val =
          (b4.mem (encode (width n L) (gBase + j.val))).val
        rw [h6mem]
      have h43 : memVal b4 (gBase + j.val) = memVal b3 (gBase + j.val) :=
        memVal_store_other b3 rAdr2 rA (gBase + k) (g ⟨k, hk⟩).val (gBase + j.val)
          h3adr2 h3a (by omega) (by omega)
      rw [h64, h43]
      exact inv.hG j (by omega)
  · intro x hxW hxOut
    have hxne : x ≠ gBase + k := by
      intro h
      exact hxOut ⟨by omega, by omega⟩
    have h64 : b6.mem (encode (width n L) x) = b4.mem (encode (width n L) x) := by
      rw [h6mem]
    have h43 : b4.mem (encode (width n L) x) = b3.mem (encode (width n L) x) := by
      show (Function.update b3.mem (b3.get rAdr2) (b3.get rA)
        (encode (width n L) x)) = _
      rw [show b3.get rAdr2 = encode (width n L) (gBase + k) from
          get_of_regVal b3 rAdr2 (gBase + k) h3adr2 (by omega),
        Function.update_of_ne (encode_ne hxW (by omega) hxne)]
    have h32 : b3.mem (encode (width n L) x) = b2.mem (encode (width n L) x) := rfl
    have h21 : b2.mem (encode (width n L) x) = b1.mem (encode (width n L) x) := rfl
    have h10 : b1.mem (encode (width n L) x) = st.mem (encode (width n L) x) := rfl
    rw [h64, h43, h32, h21, h10]
    exact inv.hFrame x hxW (by omega)


/-- **The copy loop.**  From the invariant at `k` the countdown loop runs
`14 (L - k) + 1` steps and copies the whole genome to `gBase`. -/
theorem copyLoop_runs {n L gb cb gBase : ℕ} (st0 st : State (width n L))
    (g : DNARead L) (hGenW : gb + L ≤ 2 ^ width n L)
    (hGw : gBase + L ≤ 2 ^ width n L) (hLw : L < 2 ^ width n L)
    (hDisj : gBase + L ≤ gb ∨ gb + L ≤ gBase) {k : ℕ}
    (inv : CopyInv st0 st L gb cb gBase g k) :
    ∃ t K, Runs (.loop rK (block preCopyBodyW)) st t K ∧ K = 14 * (L - k) + 1 ∧
      CopyInv st0 t L gb cb gBase g L ∧ regVal t rK = 0 := by
  have aux : ∀ m (st : State (width n L)) (jj : ℕ), jj + m = L →
      CopyInv st0 st L gb cb gBase g jj →
      ∃ t K, Runs (.loop rK (block preCopyBodyW)) st t K ∧ K = 14 * m + 1 ∧
        CopyInv st0 t L gb cb gBase g L ∧ regVal t rK = 0 := by
    intro m
    induction m with
    | zero =>
        intro st jj hjm inv
        have hjj : jj = L := by omega
        have hk0 : regVal st rK = 0 := by rw [inv.hK, hjj, Nat.sub_self]
        exact ⟨st, 1, Runs.done hk0, by omega, by rwa [hjj] at inv, hk0⟩
    | succ m ih =>
        intro st jj hjm inv
        have hjjL : jj < L := by omega
        obtain ⟨t, hrun, invt⟩ := preCopy_step st0 st g hGenW hGw hLw hDisj inv hjjL
        have hne : regVal st rK ≠ 0 := by rw [inv.hK]; omega
        obtain ⟨t', K', hrest, hK', invF, hK0⟩ := ih t (jj + 1) (by
          rw [Nat.add_right_comm, Nat.add_assoc]
          exact hjm) invt
        exact ⟨t', 1 + 13 + K', Runs.more hne hrun hrest, by rw [hK']; ring, invF, hK0⟩
  have hk := inv.hk
  obtain ⟨t, K, hrun, hK, invF, hK0⟩ := aux (L - k) st k (by omega) inv
  exact ⟨t, K, hrun, by omega, invF, hK0⟩


/-! ## 6. The assembled preprocessing pass -/

/-- `memVal` equality at the `State.mem` level. -/
theorem memVal_eq_of_mem {w : ℕ} {s t : State w} (h : s.mem = t.mem) (a : ℕ) :
    memVal s a = memVal t a := by
  show (s.mem (encode w a)).val = (t.mem (encode w a)).val
  rw [h]

/-- `GMem` from pointwise natural values. -/
theorem gMem_of_memVal {w L : ℕ} {s : State w} {gBase : ℕ} (g : DNARead L)
    (h4 : 4 ≤ 2 ^ w)
    (h : ∀ j : Fin L, memVal s (gBase + j.val) = (g j).val) :
    AssemblyP1.Noisy5BLGuardRAM3.GMem s gBase g := by
  intro j
  apply Fin.ext
  show (s.mem (encode w (gBase + j.val))).val = (encode w (g j).val).val
  rw [show (s.mem (encode w (gBase + j.val))).val = memVal s (gBase + j.val) from rfl,
    h j, encode_exact _ _ (by have := (g j).isLt; omega)]

set_option maxHeartbeats 1600000 in
/-- **The preprocessing pass builds the genome copy and the count table.**
From the three scratch cells, the genome region, the letter accumulators and
`rL = L`, the pass runs in `30 L + 43` steps and leaves `GMem` at `gBase`,
`CntMem` at `cb` with the genome letter counts, the genome region and the
accumulators unchanged, and changes nothing outside `[gBase, gBase+L)` and
`[cb, cb+4)`. -/
theorem preCodeW_runs {n L u _rb gb cb gBase _qbase _bndBase : ℕ}
    {g : DNARead L} {rr : Fin n → DNARead L}
    (hLa : AssemblyP1.Noisy5BLGuardRAM30.LayoutW n L u)
    (hL0 : 0 < L) (_h17 : 17 ≤ n * L) (hCbNL : cb ≤ n * L) (hCbGBase : cb + 4 ≤ gBase)
    (hGBaseGb : gBase + L ≤ gb)
    (hGenLt : gb + L < 2 ^ width n L) (hAccGBase : n * L + 12 ≤ gBase)
    (st : State (width n L))
    (hLreg : regVal st AssemblyP1.Noisy5BLGuardRAM14.rL = L)
    (hCbCell : memVal st (SBw n L + 0) = cb)
    (hGBaseCell : memVal st (SBw n L + 1) = gBase)
    (hGbCell : memVal st cellGb = gb)
    (hGenome : GenomeFlat st gb g)
    (hAcc : AssemblyP1.Noisy5BLGuardRAM.AccMem st (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr)) :
    ∃ t K, Runs (preCodeW n L) st t K ∧ K = 30 * L + 43 ∧
      AssemblyP1.Noisy5BLGuardRAM3.GMem t gBase g ∧
      CntMem t cb (fun a => readCount g a) ∧
      GenomeFlat t gb g ∧
      AssemblyP1.Noisy5BLGuardRAM.AccMem t (n * L + 4) (n * L + 8)
        (letterSum rr) (letterSqSum rr) ∧
      (∀ x : ℕ, x < 2 ^ width n L → ¬(gBase ≤ x ∧ x < gBase + L) →
        ¬(cb ≤ x ∧ x < cb + 4) → memVal t x = memVal st x) := by
  have hLw : L < 2 ^ width n L := hLa.hLW
  have hGenW : gb + L ≤ 2 ^ width n L := le_of_lt hGenLt
  have hGbW : gb < 2 ^ width n L := by omega
  have hGw : gBase + L ≤ 2 ^ width n L := by omega
  have hGBaseW : gBase < 2 ^ width n L := by omega
  have hCb4 : cb + 4 ≤ 2 ^ width n L := by omega
  have hGBaseLt : gBase < gb := by omega
  have hDisj : gBase + L ≤ gb ∨ gb + L ≤ gBase := Or.inl hGBaseGb
  have hCbGb : cb + 4 ≤ gb := le_trans hCbGBase (le_of_lt hGBaseLt)
  -- 1. the setup
  obtain ⟨s1, hrun1, hJ1, hK1, hBase1, hPtr1, hCnt1, hOne1, hZero1, hFrame1, hGenome1⟩ :=
    preSetupW_runs (g := g) st hLreg hCbCell hGBaseCell hGbCell hCb4 hGBaseW hLw hCbGb
      hGenW hGenome
  -- 2. the copy loop
  have inv0 : CopyInv s1 s1 L gb cb gBase g 0 :=
    copyInv_init s1 s1 g hGenome1 hOne1 hJ1 hK1 hBase1 hCnt1 hPtr1 (by
      intro x _ _
      rfl)
  obtain ⟨s2, K2, hrun2, hK2, invF2, hK02⟩ :=
    copyLoop_runs s1 s1 g hGenW hGw hLw hDisj inv0
  -- 3. the pointer reload
  let s3 := execBlock [.mov rPtr rBase] s2
  have hrun3 : Runs (block [.mov rPtr rBase]) s2 s3 3 := by
    have h := block_runs [.mov rPtr rBase] s2
    have he : execBlock [.mov rPtr rBase] s2 = s3 := rfl
    rwa [he] at h
  have hPtr3 : regVal s3 rPtr = gb := by
    show regVal ((Instr.mov rPtr rBase).exec s2) rPtr = gb
    exact (AssemblyP1.Noisy5BLGuardRAM4.mov_val s2 rPtr rBase).trans invF2.hBase
  have hmem3 : s3.mem = s2.mem := rfl
  -- 4. the counting loop
  have hZero2 : ∀ a : DNA, memVal s2 (cb + a.val) = 0 := by
    intro a
    rw [show memVal s2 (cb + a.val) = memVal s1 (cb + a.val) from
      congrArg Fin.val (invF2.hFrame (cb + a.val) (by omega) (by omega))]
    exact hZero1 a
  have hCnt3 : CntMem s3 cb (fun _ => 0) := by
    intro a
    apply Fin.ext
    show (s3.mem (encode (width n L) (cb + a.val))).val = (encode (width n L) 0).val
    rw [show (s3.mem (encode (width n L) (cb + a.val))).val =
      memVal s2 (cb + a.val) from memVal_eq_of_mem hmem3 _,
      hZero2 a]
    exact (encode_exact _ _ (Nat.two_pow_pos _)).symm
  have hAcc2 : AssemblyP1.Noisy5BLGuardRAM.AccMem s2 (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := by
    constructor
    · intro a
      apply Fin.ext
      show (s2.mem (encode (width n L) (n * L + 4 + a.val))).val =
        (encode (width n L) (letterSum rr a)).val
      rw [show (s2.mem (encode (width n L) (n * L + 4 + a.val))).val =
        (s1.mem (encode (width n L) (n * L + 4 + a.val))).val from
        congrArg Fin.val (invF2.hFrame (n * L + 4 + a.val) (by have := hLa.hAccW; omega) (by omega))]
      exact congrArg Fin.val ((hFrame1 (n * L + 4 + a.val) (by have := hLa.hAccW; omega)
        (by omega) (by omega)).trans (hAcc.1 a))
    · intro a
      apply Fin.ext
      show (s2.mem (encode (width n L) (n * L + 8 + a.val))).val =
        (encode (width n L) (letterSqSum rr a)).val
      rw [show (s2.mem (encode (width n L) (n * L + 8 + a.val))).val =
        (s1.mem (encode (width n L) (n * L + 8 + a.val))).val from
        congrArg Fin.val (invF2.hFrame (n * L + 8 + a.val) (by have := hLa.hAccW; omega) (by omega))]
      exact congrArg Fin.val ((hFrame1 (n * L + 8 + a.val) (by have := hLa.hAccW; omega)
        (by omega) (by omega)).trans (hAcc.2 a))
  have hAcc3 : AssemblyP1.Noisy5BLGuardRAM.AccMem s3 (n * L + 4) (n * L + 8)
      (letterSum rr) (letterSqSum rr) := hAcc2
  have hRead3 : GenomeFlat s3 gb g := invF2.hGenome
  have hJ3 : regVal s3 AssemblyP1.Noisy5BLGuardRAM.rJ = L := by
    show regVal (s2.put rPtr (s2.get rBase)) AssemblyP1.Noisy5BLGuardRAM.rJ = L
    rw [at_put_other s2 rPtr AssemblyP1.Noisy5BLGuardRAM.rJ _ (by decide)]
    exact invF2.hJ
  have hOne3 : regVal s3 rOne = 1 := by
    show regVal (s2.put rPtr (s2.get rBase)) rOne = 1
    rw [at_put_other s2 rPtr rOne _ (by decide)]
    exact invF2.hOne
  have hCntReg3 : regVal s3 rCnt = cb := by
    show regVal (s2.put rPtr (s2.get rBase)) rCnt = cb
    rw [at_put_other s2 rPtr rCnt _ (by decide)]
    exact invF2.hCnt
  obtain ⟨t, hrun4, hJ4, hPtr4, hCnt4, hCntReg4, hOne4, hRead4, hAcc4, hFrame4⟩ :=
    AssemblyP1.Noisy5BLGuardRAM.innerCode_runs (w := width n L) s3 g gb cb
      (n * L + 4) (n * L + 8) (letterSum rr) (letterSqSum rr)
      hLw hGenLt hCb4 (Or.inr hCbGb) (by omega) (by omega)
      (by have := hLa.hAccW; omega) (by have := hLa.hAccW; omega)
      hJ3 hPtr3 hCnt3 hCntReg3 hOne3 hRead3 hAcc3
  -- 5. assemble
  have hGMem2 : ∀ j : Fin L, memVal s2 (gBase + j.val) = (g j).val :=
    fun j => invF2.hG j j.isLt

  refine ⟨t, 30 * L + 43, ?_, rfl, ?_, hCnt4, hRead4, hAcc4, ?_⟩
  · have h := Runs.seq hrun1 (Runs.seq hrun2 (Runs.seq hrun3 hrun4))
    have hC : 1 + 35 + (1 + K2 + (1 + 3 + (16 * L + 1))) = 30 * L + 43 := by
      rw [hK2, Nat.sub_zero]; ring
    rwa [hC] at h
  · apply gMem_of_memVal g (le_of_lt (lt_pow_width (n := n) (L := L) (c := 4) (by norm_num)))
    intro j
    rw [show memVal t (gBase + j.val) = memVal s3 (gBase + j.val) from by
      have hx : gBase + j.val < 2 ^ width n L := by
        have := j.isLt
        omega
      have hne : ∀ b : DNA, encode (width n L) (gBase + j.val) ≠
          encode (width n L) (cb + b.val) := by
        intro b
        exact encode_ne hx (by omega) (by omega)
      exact congrArg Fin.val (hFrame4 _ hne)]
    rw [show memVal s3 (gBase + j.val) = memVal s2 (gBase + j.val) from
      memVal_eq_of_mem hmem3 _]
    exact hGMem2 j
  · intro x hxW hx1 hx2
    have hne : ∀ b : DNA, encode (width n L) x ≠ encode (width n L) (cb + b.val) := by
      intro b
      exact encode_ne hxW (by omega) (by omega)
    rw [show memVal t x = memVal s3 x from congrArg Fin.val (hFrame4 _ hne)]
    rw [show memVal s3 x = memVal s2 x from memVal_eq_of_mem hmem3 _]
    rw [show memVal s2 x = memVal s1 x from congrArg Fin.val (invF2.hFrame x hxW hx1)]
    show (s1.mem (encode (width n L) x)).val = (st.mem (encode (width n L) x)).val
    rw [hFrame1 x hxW (by omega) (by omega)]

end AssemblyP1.Noisy5BLGuardRAM36
