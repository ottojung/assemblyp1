import AssemblyP1.Noisy5BLGuardRAM42
import AssemblyP1.Noisy5BLGuardRAM39

/-!
# Preprocessing the derived tables of the guard, part 8: the `(Q)` group loop
and the `QTabMem` assembly (#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM42.lean` proved the group read family, the
group-sum identity, the read loop and the cardinality block of the `(Q)`
table but not the group loop itself.  This module advances the group loop:

* `readsMem_subReads`/`readsMem_groupReads`: the group reads are a
  `ReadsMem` at the group's start in the flat read family;
* `zero8_runs`: the eight-word zeroing of one group (two `zero4` blocks);
* `qPreA2_runs`, `qPreB1_runs`, `qStore_runs`, `qPreD_runs`: the group
  register setup, the table pointer, the cardinality store and the read-loop
  bases;
* `qHalfCode_runs`, `qPreCode_runs`: the whole setup of one group, with the
  exact costs `73` and `87`;
* `QInv`: the invariant `mem (qbase + k) = qOff u rr k` for `k < 9 j`;
* `QInv_step` and `qtab_out`: the invariant step and the address fact it
  needs;
* `qTabMem_of_QInv`: `QInv (GQ u)` is `QTabMem`, by `qOff_card`, `qOff_sum`
  and `qOff_sq`;
* `qReadAdv_runs`: the read loop and the pointer advance of one group, in
  `(16 L + 136) * |qGroup j| + 7` steps, with the group words filled.

The group body `qBody` as a single `Runs` theorem (`qBody_runs`), the loop
over all `GQ u` groups (`qTabLoop_runs`) and the concrete table builder
`qTabCode_runs` are not done: the assembly of `qBody_runs` exceeds the
elaboration budget (see the q48 note).

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM43

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.Noisy5BLGuardRAM (rN rL rI rJ rPtr rBase rCnt rTmp rA rAdr rOne rTmp2
  rOK rA2 rAdr2 rSumBase rSqBase ReadsFlat ReadsMem CntMem AccMem sumL sqL
  sumL_cons sqL_cons sumL_ofFn sqL_ofFn sumL_le sqL_le readCount_le innerCode_runs
  innerCode innerBody innerStep afterCode_runs afterCode afterBody afterStep
  outerBody outerCode encode_ne encode_inj readsMem_ofFn)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_sub_val bin_mul_val
  regVal_execBlock_of_preserves mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM14 (regVal_exec_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem memSafeCode memSafeCode_block Runs.mem_eq)
open AssemblyP1.Noisy5BLGuardRAM19 (cellRb)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW cbW qBaseW gBaseW rbW gbW bndBaseW qOff
  qOff_card qOff_sum qOff_sq)
open AssemblyP1.Noisy5BLGuardRAM38 (outerBody_runs_disj ReadsMem_frame_disj zero4
  zero4_length zero4_runs)
open AssemblyP1.Noisy5BLGuardRAM42 (rG rGptr rGr rGt rU2 rCard QTabMemAt qTabMem_iff
  mem_of_memVal groupReads groupReads_length groupReads_get sumL_groupReads
  sqL_groupReads sumL_read_fit sqL_read_fit readLoop_runs qCardBlock
  qCardBlock_length qCardBlock_runs)
open AssemblyP1.Noisy5BLGuardPsi (GQ qGroup qStart qStop)
open AssemblyP1.Noisy5BLGuardQ5 (mem_qGroup qGroup_card qStart_zero qStop_eq_qStart_succ
  qStart_mono qStop_le qStart_le_qStop sum_qGroup_card)
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum groupLetterSum groupLetterSqSum)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardCost (GateFacts Pw mul_le_pw prod_le_pw sq_le_pw
  pw_pow_lt_width const_le_pw)
open AssemblyP1.CleanRAMRegisterFrame (preserves preservesInstr preserves_block run_frame)
open AssemblyP1.ResearchQuestions (DNA DNARead)
open scoped BigOperators

/-! ## 1. Registers of the table builder -/

/-- The `(Q)` table base, kept in a register. -/
abbrev rQBase : Reg := 26

/-- The constant `9` (group stride). -/
abbrev rNine : Reg := 27

/-! ## 2. The reads of a suffix of the read family -/

/-- The suffix of the read family from index `i`. -/
def subReads {n L : ℕ} (rr : Fin n → DNARead L) (i : ℕ) : Fin (n - i) → DNARead L :=
  fun k => rr ⟨i + k.val, by have := k.isLt; omega⟩

/-- The tail of a `ReadsMem` of an `ofFn` list. -/
theorem readsMem_ofFn_tail {w L : ℕ} {s : State w} {b m : ℕ} {f : Fin (m + 1) → DNARead L}
    (h : ReadsMem s b (List.ofFn f)) :
    ReadsMem s (b + L) (List.ofFn fun k : Fin m => f k.succ) := by
  rw [List.ofFn_succ] at h
  exact h.2

/-- **A suffix of the flat reads is a `ReadsMem` at the shifted base.**  From
`ReadsFlat s base rr` and `i + m = n`, the list of the reads `i, i+1, ..., n-1`
is a `ReadsMem` at `base + i * L`. -/
theorem readsMem_subReads {w L n : ℕ} {s : State w} {base : ℕ} {rr : Fin n → DNARead L}
    (h : ReadsFlat s base rr) :
    ∀ i m, i + m = n → ReadsMem s (base + i * L) (List.ofFn (subReads rr i)) := by
  intro i m
  induction m generalizing i with
  | zero =>
      intro hi
      have hz : n - i = 0 := by omega
      rw [List.ofFn_congr hz (subReads rr i)]
      exact trivial
  | succ m ih =>
      intro hi
      have hin : i < n := by omega
      have hm : n - i = m + 1 := by omega
      have hih := ih (i + 1) (by omega)
      rw [List.ofFn_congr hm (subReads rr i), List.ofFn_succ]
      constructor
      · intro j
        simpa [subReads] using h ⟨i, hin⟩ j
      · have hbase : base + i * L + L = base + (i + 1) * L := by ring
        have hlist : List.ofFn (fun k : Fin m => subReads rr i (Fin.cast hm.symm k.succ)) =
            List.ofFn (subReads rr (i + 1)) := by
          rw [List.ofFn_congr (show n - (i + 1) = m by omega) (subReads rr (i + 1))]
          apply List.ofFn_inj.mpr
          funext k
          unfold subReads
          congr 1
          apply Fin.ext
          simp [Fin.val_succ]
          omega
        rw [hbase, hlist]
        exact hih

/-- One more read: the suffix at `i` gives the suffix at `i+1`. -/
theorem readsMem_shift_succ {w L n : ℕ} {s : State w} {base : ℕ} {rr : Fin n → DNARead L}
    {i : ℕ} (hi : i < n)
    (h : ReadsMem s (base + i * L) (List.ofFn (subReads rr i))) :
    ReadsMem s (base + (i + 1) * L) (List.ofFn (subReads rr (i + 1))) := by
  have hm : n - i = (n - (i + 1)) + 1 := by omega
  have h' : ReadsMem s (base + i * L)
      (List.ofFn fun k : Fin ((n - (i + 1)) + 1) => subReads rr i (Fin.cast hm.symm k)) := by
    rwa [List.ofFn_congr hm (subReads rr i)] at h
  rw [List.ofFn_succ] at h'
  obtain ⟨_, htail⟩ := h'
  have hbase : base + i * L + L = base + (i + 1) * L := by ring
  rw [hbase] at htail
  convert htail using 2
  funext k
  unfold subReads
  congr 1
  apply Fin.ext
  simp [Fin.val_succ]
  omega

/-- The first `c` reads of the suffix at `i` are a `ReadsMem` at `base + i L`. -/
theorem readsMem_groupPrefix {w L n : ℕ} {s : State w} {base : ℕ} {rr : Fin n → DNARead L}
    (hflat : ReadsFlat s base rr) :
    ∀ {i c : ℕ} (hic : i + c ≤ n),
      ReadsMem s (base + i * L) (List.ofFn (subReads rr i)) →
      ReadsMem s (base + i * L) (List.ofFn fun k : Fin c => rr ⟨i + k.val, by omega⟩) := by
  intro i c hic
  induction c generalizing i with
  | zero => intro _; exact trivial
  | succ c ih =>
      intro h
      have hin : i < n := by omega
      have htail := readsMem_shift_succ hin h
      have hih := ih (i := i + 1) (by omega) htail
      rw [List.ofFn_succ]
      constructor
      · intro j
        simpa [subReads] using hflat ⟨i, hin⟩ j
      · have hbase : base + i * L + L = base + (i + 1) * L := by ring
        rw [hbase]
        convert hih using 2
        funext k
        congr 1
        apply Fin.ext
        simp [Fin.val_succ]
        omega

/-- **The group reads are a `ReadsMem` at the group's start.** -/
theorem readsMem_groupReads {w L n u : ℕ} {s : State w} {base : ℕ} {rr : Fin n → DNARead L}
    (hflat : ReadsFlat s base rr) (j : Fin (GQ u)) :
    ReadsMem s (base + qStart n (GQ u) j.val * L) (groupReads rr j) := by
  have hstop := qStop_le (n := n) (G := GQ u) (j := j.val) j.isLt
  have hstart := qStart_le_qStop n (GQ u) j.val
  have hshift := readsMem_subReads hflat (qStart n (GQ u) j.val) (n - qStart n (GQ u) j.val)
    (by omega)
  have hprefix := readsMem_groupPrefix (base := base) hflat
    (i := qStart n (GQ u) j.val) (c := qStop n (GQ u) j.val - qStart n (GQ u) j.val)
    (by omega) hshift
  convert hprefix using 2
  unfold groupReads
  apply List.ofFn_inj.mpr
  funext k
  congr 1

/-! ## 3. Memory frames -/

/-- Two states agree on a natural address except on the set `P`. -/
def MemEqExcept {w : ℕ} (s t : State w) (P : ℕ → Prop) : Prop :=
  ∀ x, x < 2 ^ w → ¬ P x → memVal t x = memVal s x

theorem memEqExcept_refl {w : ℕ} (s : State w) (P : ℕ → Prop) : MemEqExcept s s P :=
  fun _ _ _ => rfl

theorem memEqExcept_trans {w : ℕ} {s t r : State w} {P Q : ℕ → Prop}
    (h1 : MemEqExcept s t P) (h2 : MemEqExcept t r Q) :
    MemEqExcept s r (fun x => P x ∨ Q x) := by
  intro x hx hnot
  rw [h2 x hx (fun hq => hnot (Or.inr hq)), h1 x hx (fun hp => hnot (Or.inl hp))]

theorem memEqExcept_weaken {w : ℕ} {s t : State w} {P Q : ℕ → Prop}
    (hPQ : ∀ x, P x → Q x) (h : MemEqExcept s t P) : MemEqExcept s t Q :=
  fun x hx hQ => h x hx (fun hP => hQ (hPQ x hP))

theorem memEqExcept_of_mem_eq {w : ℕ} {s t : State w} (h : t.mem = s.mem) (P : ℕ → Prop) :
    MemEqExcept s t P := by
  intro x _ _
  unfold memVal
  rw [h]

theorem memEqExcept_of_frame {w : ℕ} {s t : State w} {b : ℕ}
    (h : ∀ x, x < 2 ^ w → ¬ (b ≤ x ∧ x < b + 4) → memVal t x = memVal s x) :
    MemEqExcept s t (fun x => b ≤ x ∧ x < b + 4) := h

/-- A single store agrees everywhere except at its address. -/
theorem memEqExcept_store {w : ℕ} (s : State w) (a r : Reg) (α x : ℕ)
    (ha : regVal s a = α) (hr : regVal s r = x) :
    MemEqExcept s ((Instr.store a r).exec s) (fun y => y = α) := by
  intro y hy hyne
  exact memVal_store_other s a r α x y ha hr (by omega) hy

/-- **Eight-word zeroing.**  Two `zero4` blocks with the address register
advanced in between zero `[b, b+8)`, leave `rAdr = b + 7`, `rOne = 1`,
`rTmp = 0`, and change nothing outside `[b, b+8)`. -/
def zero8 : Code :=
  .seq (block zero4) (.seq (.prim (.bin .add rAdr rAdr rOne)) (block zero4))

theorem zero8_runs {w : ℕ} (s : State w) (b : ℕ)
    (hAdr : regVal s rAdr = b) (hOne : regVal s rOne = 1) (hTmp : regVal s rTmp = 0)
    (hb8 : b + 8 ≤ 2 ^ w) :
    ∃ t, Runs zero8 s t 33 ∧
      (∀ a : ℕ, a < 8 → memVal t (b + a) = 0) ∧
      regVal t rAdr = b + 7 ∧ regVal t rOne = 1 ∧ regVal t rTmp = 0 ∧
      MemEqExcept s t (fun x => b ≤ x ∧ x < b + 8) := by
  have hb4 : b + 4 ≤ 2 ^ w := by omega
  obtain ⟨t1, h1, hz1, hadr1, hone1, htmp1, hfr1⟩ := zero4_runs s b hAdr hOne hTmp hb4
  let s2 := (Instr.bin .add rAdr rAdr rOne).exec t1
  have h2 : Runs (.prim (.bin .add rAdr rAdr rOne)) t1 s2 1 := Runs.prim _ _
  have hadr2 : regVal s2 rAdr = b + 4 := by
    have h := bin_add_val t1 rAdr rAdr rOne (b + 3) 1 hadr1 hone1 (by omega)
    rw [h]
  have hone2 : regVal s2 rOne = 1 :=
    (regVal_exec_of_preserves t1 (Instr.bin .add rAdr rAdr rOne) rOne (by decide)).trans hone1
  have htmp2 : regVal s2 rTmp = 0 :=
    (regVal_exec_of_preserves t1 (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)).trans htmp1
  obtain ⟨t3, h3, hz3, hadr3, hone3, htmp3, hfr3⟩ :=
    zero4_runs s2 (b + 4) hadr2 hone2 htmp2 (by omega)
  have hrun : Runs zero8 s t3 33 := by
    have h12 := Runs.seq h1 (Runs.seq h2 h3)
    have hc : 1 + 15 + (1 + 1 + 15) = 33 := by norm_num
    exact hc ▸ h12
  have hmem2 : MemEqExcept t1 s2 (fun _ => False) :=
    memEqExcept_of_mem_eq (s := t1) (t := s2) rfl _
  refine ⟨t3, hrun, ?_, hadr3, hone3, htmp3, ?_⟩
  · intro a ha
    rcases Nat.lt_or_ge a 4 with h4 | h4
    · have hz := hz1 ⟨a, h4⟩
      have h2' : memVal s2 (b + a) = memVal t1 (b + a) :=
        memEqExcept_of_mem_eq (s := t1) (t := s2) rfl (fun _ => False) (b + a) (by omega)
          (fun h => h)
      have h3' : memVal t3 (b + a) = memVal s2 (b + a) := by
        exact hfr3 (b + a) (by omega) (by omega)
      rw [h3', h2', hz]
    · have ha4 : a - 4 < 4 := by omega
      have hz := hz3 ⟨a - 4, ha4⟩
      have he : b + 4 + (a - 4) = b + a := by omega
      rwa [he] at hz
  · have h23 : MemEqExcept t1 t3 (fun x => b + 4 ≤ x ∧ x < b + 8) :=
      memEqExcept_weaken (fun x hx => by rcases hx with h | h; exact False.elim h; exact h)
        (memEqExcept_trans hmem2 hfr3)
    have h1' : MemEqExcept s t3 (fun x => (b ≤ x ∧ x < b + 4) ∨ (b + 4 ≤ x ∧ x < b + 8)) :=
      memEqExcept_trans hfr1 h23
    exact memEqExcept_weaken (fun x hx => by omega) h1'



/-- The registers written by one instruction. -/
def writtenReg : Instr → List Reg
  | .imm d _ => [d]
  | .mov d _ => [d]
  | .bin _ d _ _ => [d]
  | .load d _ => [d]
  | .store _ _ => []
  | .readBit d ok => [d, ok]

/-- The registers written by a code. -/
def writtenCode : Code → List Reg
  | .skip => []
  | .prim i => writtenReg i
  | .seq a b => writtenCode a ++ writtenCode b
  | .branch _ a b => writtenCode a ++ writtenCode b
  | .loop _ body => writtenCode body

/-- A code preserves a register exactly when it never writes it. -/
theorem preserves_iff (r : Reg) (c : Code) : preserves r c ↔ r ∉ writtenCode c := by
  induction c with
  | skip => simp [preserves, writtenCode]
  | prim i => cases i <;> simp [preserves, writtenCode, writtenReg, preservesInstr]
  | seq a b iha ihb =>
      simp [preserves, writtenCode, iha, ihb, List.mem_append, not_or]
  | branch reg a b iha ihb =>
      simp [preserves, writtenCode, iha, ihb, List.mem_append, not_or]
  | loop reg body ih => simpa [preserves, writtenCode] using ih

/-- If the written registers of a code are contained in `l` and `r ∉ l`, the
code preserves `r`. -/
theorem preserves_of_subset {r : Reg} {c : Code} {l : List Reg}
    (hsub : ∀ d, d ∈ writtenCode c → d ∈ l) (h : r ∉ l) : preserves r c :=
  (preserves_iff r c).mpr (fun hm => h (hsub r hm))

/-- The register frame of a run, as a `regVal` equality. -/
theorem regVal_of_run_frame {w : ℕ} {c : Code} {s t : State w} {k : ℕ}
    (h : Runs c s t k) {r : Reg} (hp : preserves r c) : regVal t r = regVal s r :=
  congrArg Fin.val (run_frame h hp)

/-- A `memVal` equality is a `State.mem` equality at the encoded address. -/
theorem mem_eq_of_memVal_eq {w : ℕ} {s t : State w} {a : ℕ} (h : memVal s a = memVal t a) :
    s.mem (encode w a) = t.mem (encode w a) := by
  unfold memVal at h
  exact Fin.ext h

/-- A register frame for a straight-line block, as a `regVal` equality. -/
theorem regVal_execBlock_of_preserves {w : ℕ} (is : List Instr) (s : State w) (r : Reg)
    (h : preserves r (block is)) : regVal (execBlock is s) r = regVal s r :=
  regVal_of_run_frame (block_runs is s) h

/-- `preserves` is decidable for a concrete code. -/
instance decidablePreserves (r : Reg) : ∀ c : Code, Decidable (preserves r c)
  | .skip => isTrue trivial
  | .prim i => by
      unfold preserves
      cases i <;> (unfold preservesInstr; infer_instance)
  | .seq a b => by
      haveI := decidablePreserves r a
      haveI := decidablePreserves r b
      unfold preserves
      infer_instance
  | .branch reg a b => by
      haveI := decidablePreserves r a
      haveI := decidablePreserves r b
      unfold preserves
      infer_instance
  | .loop reg body => decidablePreserves r body


/-! ## 4. The `(Q)` group setup -/

/-- `rTmp := rTmp * L` (the group start offset), `rPtr := rb + rTmp`,
`rI := rCard`, `rTmp := 0`. -/
def qPreA2 : List Instr :=
  [.bin .mul rTmp rTmp rL, .bin .add rPtr rTmp rBase, .mov rI rCard, .imm rTmp 0]

theorem qPreA2_length : qPreA2.length = 4 := rfl

theorem qPreA2_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (s : State (width n L)) (j : ℕ) (hj : j < GQ u)
    (hTmp : regVal s rTmp = qStart n (GQ u) j) (hLr : regVal s rL = L)
    (hBase : regVal s rBase = rbW n L u)
    (hCard : regVal s rCard = (qGroup n (GQ u) j).card) :
    ∃ t, Runs (block qPreA2) s t 9 ∧
      regVal t rPtr = rbW n L u + qStart n (GQ u) j * L ∧
      regVal t rI = (qGroup n (GQ u) j).card ∧ regVal t rTmp = 0 ∧
      (∀ r : Reg, r ∉ [rPtr, rI, rTmp] → regVal t r = regVal s r) ∧
      t.mem = s.mem := by
  have hstart_le : qStart n (GQ u) j ≤ n := by
    have h1 := qStart_le_qStop n (GQ u) j
    have h2 := qStop_le (n := n) (G := GQ u) (j := j) hj
    omega
  have hmul_le : qStart n (GQ u) j * L ≤ n * L := Nat.mul_le_mul_right L hstart_le
  have hmul_lt : qStart n (GQ u) j * L < 2 ^ width n L :=
    lt_of_le_of_lt (le_trans hmul_le hF.hnLP) hLa.hPwW
  have hadd_lt : qStart n (GQ u) j * L + rbW n L u < 2 ^ width n L := by
    have := hLa.hRbW; omega
  let s1 := (Instr.bin .mul rTmp rTmp rL).exec s
  let s2 := (Instr.bin .add rPtr rTmp rBase).exec s1
  let s3 := (Instr.mov rI rCard).exec s2
  let s4 := (Instr.imm rTmp 0).exec s3
  have hrun : Runs (block qPreA2) s s4 9 := by
    have h := block_runs qPreA2 s
    have he : execBlock qPreA2 s = s4 := rfl
    rw [he, qPreA2_length] at h
    exact h
  have h1 : regVal s1 rTmp = qStart n (GQ u) j * L :=
    bin_mul_val s rTmp rTmp rL _ _ hTmp hLr hmul_lt
  have h1base : regVal s1 rBase = rbW n L u :=
    (regVal_exec_of_preserves s (Instr.bin .mul rTmp rTmp rL) rBase (by decide)).trans hBase
  have h2 : regVal s2 rPtr = rbW n L u + qStart n (GQ u) j * L := by
    have h := bin_add_val s1 rPtr rTmp rBase (qStart n (GQ u) j * L) (rbW n L u) h1 h1base hadd_lt
    rw [h]; omega
  have h2card : regVal s2 rCard = (qGroup n (GQ u) j).card := by
    rw [show regVal s2 rCard = regVal s1 rCard from
      regVal_exec_of_preserves s1 (Instr.bin .add rPtr rTmp rBase) rCard (by decide)]
    rw [show regVal s1 rCard = regVal s rCard from
      regVal_exec_of_preserves s (Instr.bin .mul rTmp rTmp rL) rCard (by decide)]
    exact hCard
  have h3 : regVal s3 rI = (qGroup n (GQ u) j).card :=
    (mov_val s2 rI rCard).trans h2card
  have h4 : regVal s4 rTmp = 0 := imm_val s3 rTmp 0 (Nat.two_pow_pos _)
  refine ⟨s4, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show regVal s4 rPtr = regVal s3 rPtr from
      regVal_exec_of_preserves s3 (Instr.imm rTmp 0) rPtr (by decide)]
    rw [show regVal s3 rPtr = regVal s2 rPtr from
      regVal_exec_of_preserves s2 (Instr.mov rI rCard) rPtr (by decide)]
    exact h2
  · rw [show regVal s4 rI = regVal s3 rI from
      regVal_exec_of_preserves s3 (Instr.imm rTmp 0) rI (by decide)]
    exact h3
  · exact h4
  · intro r hr
    exact regVal_of_run_frame hrun (preserves_of_subset (by decide) hr)
  · show s4.mem = s.mem
    rfl


/-- `rGptr := qbase + 9 j`. -/
def qPreB1 : List Instr := [.bin .mul rGptr rG rNine, .bin .add rGptr rGptr rQBase]

theorem qPreB1_length : qPreB1.length = 2 := rfl

theorem qPreB1_runs {n L u : ℕ} (hLa : LayoutW n L u)
    (s : State (width n L)) (j : ℕ) (hj : j < GQ u)
    (hG : regVal s rG = j) (hNine : regVal s rNine = 9)
    (hQb : regVal s rQBase = qBaseW n L) :
    ∃ t, Runs (block qPreB1) s t 5 ∧ regVal t rGptr = qBaseW n L + 9 * j ∧
      (∀ r : Reg, r ∉ [rGptr] → regVal t r = regVal s r) ∧ t.mem = s.mem := by
  have h9G : j * 9 < 2 ^ width n L := by
    have := hLa.hQw
    have hj' : 9 * j ≤ 9 * GQ u := Nat.mul_le_mul_left 9 (by omega)
    omega
  have hqG : j * 9 + qBaseW n L < 2 ^ width n L := by
    have := hLa.hQw
    omega
  let s1 := (Instr.bin .mul rGptr rG rNine).exec s
  let s2 := (Instr.bin .add rGptr rGptr rQBase).exec s1
  have hrun : Runs (block qPreB1) s s2 5 := by
    have h := block_runs qPreB1 s
    have he : execBlock qPreB1 s = s2 := rfl
    rw [he, qPreB1_length] at h
    exact h
  have h1 : regVal s1 rGptr = j * 9 := bin_mul_val s rGptr rG rNine j 9 hG hNine h9G
  have h1q : regVal s1 rQBase = qBaseW n L :=
    regVal_exec_of_preserves s (Instr.bin .mul rGptr rG rNine) rQBase (by decide) |>.trans hQb
  have h2 : regVal s2 rGptr = qBaseW n L + 9 * j := by
    have h := bin_add_val s1 rGptr rGptr rQBase (j * 9) (qBaseW n L) h1 h1q hqG
    rw [h]; omega
  exact ⟨s2, hrun, h2, fun r hr => regVal_of_run_frame hrun (preserves_of_subset (by decide) hr), rfl⟩

/-- Store the cardinality and point `rAdr` at the next word. -/
def qStore : List Instr := [.store rGptr rCard, .mov rAdr rGptr, .bin .add rAdr rAdr rOne]

theorem qStore_length : qStore.length = 3 := rfl

theorem qStore_runs {n L u : ℕ}
    (s : State (width n L)) (j : ℕ)
    (hGptr : regVal s rGptr = qBaseW n L + 9 * j)
    (hCard : regVal s rCard = (qGroup n (GQ u) j).card)
    (hOne : regVal s rOne = 1)
    (hGptrW : qBaseW n L + 9 * j + 1 < 2 ^ width n L) :
    ∃ t, Runs (block qStore) s t 7 ∧
      memVal t (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card ∧
      regVal t rAdr = qBaseW n L + 9 * j + 1 ∧
      (∀ r : Reg, r ∉ [rAdr] → regVal t r = regVal s r) ∧
      MemEqExcept s t (fun x => x = qBaseW n L + 9 * j) := by
  let s1 := (Instr.store rGptr rCard).exec s
  let s2 := (Instr.mov rAdr rGptr).exec s1
  let s3 := (Instr.bin .add rAdr rAdr rOne).exec s2
  have hrun : Runs (block qStore) s s3 7 := by
    have h := block_runs qStore s
    have he : execBlock qStore s = s3 := rfl
    rw [he, qStore_length] at h
    exact h
  have h1 : memVal s1 (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card :=
    memVal_store_same s rGptr rCard (qBaseW n L + 9 * j) _ hGptr hCard
  have hadr2 : regVal s2 rAdr = qBaseW n L + 9 * j := mov_val s1 rAdr rGptr |>.trans hGptr
  have hadr3 : regVal s3 rAdr = qBaseW n L + 9 * j + 1 := by
    have h := bin_add_val s2 rAdr rAdr rOne (qBaseW n L + 9 * j) 1 hadr2 hOne (by omega)
    rw [h]
  refine ⟨s3, hrun, ?_, hadr3, (fun r hr => regVal_of_run_frame hrun (preserves_of_subset (by decide) hr)), ?_⟩
  · exact (memVal_congr (s := s1) (t := s3) rfl).trans h1
  · have hstore : MemEqExcept s s1 (fun x => x = qBaseW n L + 9 * j) :=
      memEqExcept_store s rGptr rCard _ _ hGptr hCard
    have htail : MemEqExcept s1 s3 (fun _ => False) :=
      memEqExcept_of_mem_eq (s := s1) (t := s3) rfl _
    exact memEqExcept_weaken (fun x hx => by
      rcases hx with h | h
      · exact h
      · exact False.elim h) (memEqExcept_trans hstore htail)


/-- Point the read loop at the group: count base, sum and square-sum bases. -/
def qPreD : List Instr :=
  [.imm rCnt cbW, .mov rSumBase rGptr, .bin .add rSumBase rSumBase rOne,
   .mov rSqBase rGptr, .imm rTmp2 5, .bin .add rSqBase rSqBase rTmp2]

theorem qPreD_length : qPreD.length = 6 := rfl

theorem qPreD_runs {n L u : ℕ} (hLa : LayoutW n L u) (s : State (width n L)) (j : ℕ)
    (hj : j < GQ u)
    (hGptr : regVal s rGptr = qBaseW n L + 9 * j) (hOne : regVal s rOne = 1) :
    ∃ t, Runs (block qPreD) s t 13 ∧ regVal t rCnt = cbW ∧
      regVal t rSumBase = qBaseW n L + 9 * j + 1 ∧
      regVal t rSqBase = qBaseW n L + 9 * j + 5 ∧
      regVal t rTmp2 = 5 ∧
      (∀ r : Reg, r ∉ [rCnt, rSumBase, rSqBase, rTmp2] → regVal t r = regVal s r) ∧
      t.mem = s.mem := by
  have h5w : 5 < 2 ^ width n L :=
    lt_of_lt_of_le (by norm_num : 5 < 2 ^ 128)
      (Nat.pow_le_pow_right (by norm_num) (AssemblyP1.Noisy5BLGuardRAM15.width_ge_128 n L))
  have hsum1 : qBaseW n L + 9 * j + 1 < 2 ^ width n L := by have := hLa.hQw; omega
  have hsum5 : qBaseW n L + 9 * j + 5 < 2 ^ width n L := by have := hLa.hQw; omega
  let s1 := (Instr.imm rCnt cbW).exec s
  let s2 := (Instr.mov rSumBase rGptr).exec s1
  let s3 := (Instr.bin .add rSumBase rSumBase rOne).exec s2
  let s4 := (Instr.mov rSqBase rGptr).exec s3
  let s5 := (Instr.imm rTmp2 5).exec s4
  let s6 := (Instr.bin .add rSqBase rSqBase rTmp2).exec s5
  have hrun : Runs (block qPreD) s s6 13 := by
    have h := block_runs qPreD s
    have he : execBlock qPreD s = s6 := rfl
    rw [he, qPreD_length] at h
    exact h
  have h1 : regVal s1 rCnt = cbW := imm_val s rCnt cbW hLa.hCbW
  have h1Gptr : regVal s1 rGptr = qBaseW n L + 9 * j :=
    (regVal_exec_of_preserves s (Instr.imm rCnt cbW) rGptr (by decide)).trans hGptr
  have h1One : regVal s1 rOne = 1 :=
    (regVal_exec_of_preserves s (Instr.imm rCnt cbW) rOne (by decide)).trans hOne
  have h2 : regVal s2 rSumBase = qBaseW n L + 9 * j := mov_val s1 rSumBase rGptr |>.trans h1Gptr
  have h2One : regVal s2 rOne = 1 :=
    (regVal_exec_of_preserves s1 (Instr.mov rSumBase rGptr) rOne (by decide)).trans h1One
  have h3 : regVal s3 rSumBase = qBaseW n L + 9 * j + 1 := by
    have h := bin_add_val s2 rSumBase rSumBase rOne (qBaseW n L + 9 * j) 1 h2 h2One (by omega)
    rw [h]
  have h3Gptr : regVal s3 rGptr = qBaseW n L + 9 * j :=
    (regVal_exec_of_preserves s2 (Instr.bin .add rSumBase rSumBase rOne) rGptr
      (by decide)).trans ((regVal_exec_of_preserves s1 (Instr.mov rSumBase rGptr) rGptr
        (by decide)).trans h1Gptr)
  have h4 : regVal s4 rSqBase = qBaseW n L + 9 * j := mov_val s3 rSqBase rGptr |>.trans h3Gptr
  have h5 : regVal s5 rTmp2 = 5 := imm_val s4 rTmp2 5 h5w
  have h4' : regVal s5 rSqBase = qBaseW n L + 9 * j :=
    (regVal_exec_of_preserves s4 (Instr.imm rTmp2 5) rSqBase (by decide)).trans h4
  have h6 : regVal s6 rSqBase = qBaseW n L + 9 * j + 5 := by
    have h := bin_add_val s5 rSqBase rSqBase rTmp2 (qBaseW n L + 9 * j) 5 h4' h5 (by omega)
    rw [h]
  -- the suffix frames
  have hcnt : regVal s6 rCnt = regVal s1 rCnt :=
    regVal_execBlock_of_preserves [Instr.mov rSumBase rGptr,
      Instr.bin .add rSumBase rSumBase rOne, Instr.mov rSqBase rGptr, Instr.imm rTmp2 5,
      Instr.bin .add rSqBase rSqBase rTmp2] s1 rCnt
      (preserves_block rCnt _ (by decide))
  have hsum : regVal s6 rSumBase = regVal s3 rSumBase :=
    regVal_execBlock_of_preserves [Instr.mov rSqBase rGptr, Instr.imm rTmp2 5,
      Instr.bin .add rSqBase rSqBase rTmp2] s3 rSumBase
      (preserves_block rSumBase _ (by decide))
  have htmp2 : regVal s6 rTmp2 = regVal s5 rTmp2 :=
    regVal_execBlock_of_preserves [Instr.bin .add rSqBase rSqBase rTmp2] s5 rTmp2
      (preserves_block rTmp2 _ (by decide))
  exact ⟨s6, hrun, hcnt.trans h1, hsum.trans h3, h6, htmp2.trans h5,
    (fun r hr => regVal_of_run_frame hrun (preserves_of_subset (by decide) hr)), rfl⟩


/-- The table setup before the read-loop bases: cardinality, start pointer,
table pointer, cardinality store and eight-word zeroing. -/
def qHalfCode : Code :=
  .seq (.seq (block qCardBlock) (block qPreA2))
    (.seq (.seq (block qPreB1) (block qStore))
      (.seq (block zero4)
        (.seq (.prim (Instr.bin .add rAdr rAdr rOne)) (block zero4))))

/-- The suffix of `qHalfCode` after the start pointer and read count. -/
def qAfterA : Code :=
  .seq (.seq (block qPreB1) (block qStore))
    (.seq (block zero4)
      (.seq (.prim (Instr.bin .add rAdr rAdr rOne)) (block zero4)))

/-- The whole group setup: the half above and the read-loop bases. -/
def qPreCode : Code := .seq qHalfCode (block qPreD)

/-- **The first half of the group setup.**  It computes the group start, the
cardinality, the table pointer, stores the cardinality, zeroes the eight
remaining words and leaves the first four sums zeroed. -/
theorem qHalfCode_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L)
    (s : State (width n L)) (j : ℕ) (hj : j < GQ u)
    (hG : regVal s rG = j)
    (hGt : regVal s rGt = GQ u) (hQb : regVal s rQBase = qBaseW n L)
    (hNine : regVal s rNine = 9) (hBase : regVal s rBase = rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = n) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cbW (fun _ => 0)) :
    ∃ t, Runs qHalfCode s t 73 ∧
      regVal t rI = (qGroup n (GQ u) j).card ∧
      regVal t rPtr = rbW n L u + qStart n (GQ u) j * L ∧
      regVal t rGptr = qBaseW n L + 9 * j ∧
      regVal t rAdr = qBaseW n L + 9 * j + 8 ∧
      regVal t rG = j ∧ regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧
      regVal t rNine = 9 ∧ regVal t rBase = rbW n L u ∧
      regVal t rL = L ∧ regVal t rN = n ∧ regVal t rOne = 1 ∧
      CntMem t cbW (fun _ => 0) ∧
      AccMem t (qBaseW n L + 9 * j + 1) (qBaseW n L + 9 * j + 5)
        (fun _ => 0) (fun _ => 0) ∧
      memVal t (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card ∧
      MemEqExcept s t (fun x => qBaseW n L + 9 * j ≤ x ∧ x < qBaseW n L + 9 * j + 9) := by
  -- A: the cardinality block
  obtain ⟨sA, hA1, hCardA, hTmpA, hTmp2A⟩ :=
    qCardBlock_runs hF hLa s j hj hG hOne hGt hNr
  have hA1mem : sA.mem = s.mem :=
    Runs.mem_eq hA1 (memSafeCode_block (by decide))
  have hA1fr : ∀ r : Reg, r ∉ [rCard, rTmp, rTmp2] → regVal sA r = regVal s r := by
    intro r hr
    exact regVal_of_run_frame hA1 (preserves_of_subset (by decide) hr)
  have hLrA : regVal sA rL = L := (hA1fr rL (by decide)).trans hLr
  have hBaseA : regVal sA rBase = rbW n L u := (hA1fr rBase (by decide)).trans hBase
  -- A2: start pointer, read count, zero scratch
  obtain ⟨sB, hA2, hPtrB, hIB, hTmpB, hA2fr, hA2mem⟩ :=
    qPreA2_runs hF hLa sA j hj hTmpA hLrA hBaseA hCardA
  -- B1: table pointer
  have hGB : regVal sB rG = j := (hA2fr rG (by decide)).trans (hA1fr rG (by decide) |>.trans hG)
  have hNineB : regVal sB rNine = 9 :=
    (hA2fr rNine (by decide)).trans ((hA1fr rNine (by decide)).trans hNine)
  have hQbB : regVal sB rQBase = qBaseW n L := by
    have := hA2fr rQBase (by decide)
    rw [this]
    exact (hA1fr rQBase (by decide)).trans hQb
  obtain ⟨sC, hB1run, hGptrC, hB1fr, hB1mem⟩ := qPreB1_runs hLa sB j hj hGB hNineB hQbB
  -- the store
  have hCardC : regVal sC rCard = (qGroup n (GQ u) j).card :=
    (hB1fr rCard (by decide)).trans ((hA2fr rCard (by decide)).trans hCardA)
  have hOneC : regVal sC rOne = 1 :=
    (hB1fr rOne (by decide)).trans ((hA2fr rOne (by decide)).trans ((hA1fr rOne (by decide)).trans hOne))
  obtain ⟨sD, hSrun, hMemD, hAdrD, hSfr, hSfrM⟩ := qStore_runs sC j hGptrC hCardC hOneC (by
    have := hLa.hQw
    omega)
  -- the first zero4
  have hTmpD : regVal sD rTmp = 0 :=
    (hSfr rTmp (by decide)).trans ((hB1fr rTmp (by decide)).trans hTmpB)
  have hOneD : regVal sD rOne = 1 := (hSfr rOne (by decide)).trans hOneC
  obtain ⟨sE, hZ1, hz1, hAdrE, hOneE, hTmpE, hZ1fr⟩ :=
    zero4_runs sD (qBaseW n L + 9 * j + 1) hAdrD hOneD hTmpD (by
      have := hLa.hQw; omega)
  -- advance the address
  let sF := (Instr.bin .add rAdr rAdr rOne).exec sE
  have hAD1 : Runs (.prim (Instr.bin .add rAdr rAdr rOne)) sE sF 1 := Runs.prim _ _
  have hAdrF : regVal sF rAdr = qBaseW n L + 9 * j + 5 := by
    have h := bin_add_val sE rAdr rAdr rOne (qBaseW n L + 9 * j + 4) 1 hAdrE hOneE (by
      have := hLa.hQw; omega)
    show regVal sF rAdr = qBaseW n L + 9 * j + 5
    rw [show sF = (Instr.bin .add rAdr rAdr rOne).exec sE from rfl, h]
  have hTmpF : regVal sF rTmp = 0 :=
    (regVal_exec_of_preserves sE (Instr.bin .add rAdr rAdr rOne) rTmp (by decide)).trans hTmpE
  have hOneF : regVal sF rOne = 1 :=
    (regVal_exec_of_preserves sE (Instr.bin .add rAdr rAdr rOne) rOne (by decide)).trans hOneE
  -- the second zero4
  obtain ⟨sG, hZ2, hz2, hAdrG, hOneG, hTmpG, hZ2fr⟩ :=
    zero4_runs sF (qBaseW n L + 9 * j + 5) hAdrF hOneF hTmpF (by
      have := hLa.hQw; omega)
  -- the composed run
  have hA : Runs (.seq (block qCardBlock) (block qPreA2)) s sB (1 + 15 + 9) := Runs.seq hA1 hA2
  have hB : Runs (.seq (block qPreB1) (block qStore)) sB sD (1 + 5 + 7) := Runs.seq hB1run hSrun
  have hC : Runs (.seq (block zero4) (.seq (.prim (Instr.bin .add rAdr rAdr rOne))
      (block zero4))) sD sG (1 + 15 + (1 + 1 + 15)) :=
    Runs.seq hZ1 (Runs.seq hAD1 hZ2)
  have hAfterA : Runs qAfterA sB sG
      (1 + (1 + 5 + 7) + (1 + 15 + (1 + 1 + 15))) := Runs.seq hB hC
  have hrun : Runs qHalfCode s sG 73 := by
    have hAll := Runs.seq hA hAfterA
    have hc : 1 + (1 + 15 + 9) + (1 + (1 + 5 + 7) + (1 + 15 + (1 + 1 + 15))) = 73 := by
      norm_num
    exact hc ▸ hAll
  -- registers at the end
  have hI_G : regVal sG rI = (qGroup n (GQ u) j).card :=
    (regVal_of_run_frame hAfterA (by decide : preserves rI qAfterA)).trans hIB
  have hPtr_G : regVal sG rPtr = rbW n L u + qStart n (GQ u) j * L :=
    (regVal_of_run_frame hAfterA (by decide : preserves rPtr qAfterA)).trans hPtrB
  have hG_G : regVal sG rG = j :=
    (regVal_of_run_frame hrun (by decide : preserves rG qHalfCode)).trans hG
  have hGt_G : regVal sG rGt = GQ u :=
    (regVal_of_run_frame hrun (by decide : preserves rGt qHalfCode)).trans hGt
  have hQb_G : regVal sG rQBase = qBaseW n L :=
    (regVal_of_run_frame hrun (by decide : preserves rQBase qHalfCode)).trans hQb
  have hNine_G : regVal sG rNine = 9 :=
    (regVal_of_run_frame hrun (by decide : preserves rNine qHalfCode)).trans hNine
  have hBase_G : regVal sG rBase = rbW n L u :=
    (regVal_of_run_frame hrun (by decide : preserves rBase qHalfCode)).trans hBase
  have hLr_G : regVal sG rL = L :=
    (regVal_of_run_frame hrun (by decide : preserves rL qHalfCode)).trans hLr
  have hNr_G : regVal sG rN = n :=
    (regVal_of_run_frame hrun (by decide : preserves rN qHalfCode)).trans hNr
  have hOne_G : regVal sG rOne = 1 :=
    (regVal_of_run_frame hrun (by decide : preserves rOne qHalfCode)).trans hOne
  have hGptr_G : regVal sG rGptr = qBaseW n L + 9 * j :=
    (regVal_of_run_frame hZ2 (by decide : preserves rGptr (block zero4))).trans
      ((regVal_of_run_frame hAD1 (by decide : preserves rGptr (.prim (Instr.bin .add rAdr rAdr rOne)))).trans
      ((regVal_of_run_frame hZ1 (by decide : preserves rGptr (block zero4))).trans
      ((hSfr rGptr (by decide)).trans hGptrC)))
  -- memory
  have hMemB : MemEqExcept sB sC (fun _ => False) :=
    memEqExcept_of_mem_eq (s := sB) (t := sC) (by rw [hB1mem]) _
  have hMemA : MemEqExcept s sB (fun _ => False) :=
    memEqExcept_of_mem_eq (s := s) (t := sB) (by rw [hA2mem, hA1mem]) _
  have hFrameD : MemEqExcept s sD (fun x => x = qBaseW n L + 9 * j) :=
    memEqExcept_weaken (fun x hx => by
      simp only [false_or, or_false] at hx
      exact hx) (memEqExcept_trans (memEqExcept_trans hMemA hMemB) hSfrM)
  have hZ1P : MemEqExcept sD sE (fun x => qBaseW n L + 9 * j + 1 ≤ x ∧
      x < qBaseW n L + 9 * j + 9) :=
    memEqExcept_weaken (fun x hx => ⟨hx.1, by have := hx.2; omega⟩) hZ1fr
  have hZ2P : MemEqExcept sF sG (fun x => qBaseW n L + 9 * j + 5 ≤ x ∧
      x < qBaseW n L + 9 * j + 9) :=
    memEqExcept_weaken (fun x hx => ⟨hx.1, by have := hx.2; omega⟩) hZ2fr
  have hEF : MemEqExcept sE sF (fun _ => False) := memEqExcept_of_mem_eq rfl _
  have hEG : MemEqExcept sE sG (fun x => qBaseW n L + 9 * j + 5 ≤ x ∧
      x < qBaseW n L + 9 * j + 9) :=
    memEqExcept_weaken (fun x hx => by
      rcases hx with h | h
      · exact False.elim h
      · exact h) (memEqExcept_trans hEF hZ2P)
  have hDG : MemEqExcept sD sG (fun x => qBaseW n L + 9 * j + 1 ≤ x ∧
      x < qBaseW n L + 9 * j + 9) :=
    memEqExcept_weaken (fun x hx => by
      simp only [false_or] at hx
      rcases hx with h | h
      · exact h
      · exact ⟨by omega, h.2⟩) (memEqExcept_trans hZ1P (memEqExcept_trans hEF hZ2P))
  have hFull : MemEqExcept s sG (fun x => qBaseW n L + 9 * j ≤ x ∧
      x < qBaseW n L + 9 * j + 9) :=
    memEqExcept_weaken (fun x hx => by
      rcases hx with h | h
      · rw [h]
        exact ⟨le_rfl, Nat.lt_add_of_pos_right (by norm_num)⟩
      · exact ⟨by omega, by omega⟩) (memEqExcept_trans hFrameD hDG)
  have hcbW : cbW = 17 := rfl
  have hqBW : qBaseW n L = n * L + 16 := rfl
  refine ⟨sG, hrun, hI_G, hPtr_G, hGptr_G, hAdrG, hG_G, hGt_G, hQb_G, hNine_G,
    hBase_G, hLr_G, hNr_G, hOne_G, ?_, ?_, ?_, hFull⟩
  · -- the count table is zero
    intro a
    have hnL : 17 ≤ n * L :=
      AssemblyP1.Noisy5BLGuardRAM30.nL_ge hF.hW hL2 hF.hLN
    have hqb : 33 ≤ qBaseW n L := by unfold qBaseW; omega
    have h := hFull (cbW + a.val) (by have := a.isLt; have := hLa.hCb4; omega) (by
      intro hx; omega)
    rw [mem_eq_of_memVal_eq h]
    exact hCnt0 a
  · -- the eight accumulator words are zero
    constructor
    · intro a
      have h := hEG (qBaseW n L + 9 * j + 1 + a.val)
          (by have := a.isLt; have := hLa.hQw; omega)
          (by intro hx; omega)
      rw [mem_eq_of_memVal_eq h]
      exact Fin.ext (hz1 a)
    · intro a
      exact Fin.ext (hz2 a)
  · -- the cardinality word
    have h := hDG (qBaseW n L + 9 * j) (by have := hLa.hQw; omega) (by omega)
    rw [h]
    exact hMemD

/-- **The whole group setup.**  Adds the read-loop bases to the half. -/
theorem qPreCode_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L)
    (s : State (width n L)) (j : ℕ) (hj : j < GQ u)
    (hG : regVal s rG = j)
    (hGt : regVal s rGt = GQ u) (hQb : regVal s rQBase = qBaseW n L)
    (hNine : regVal s rNine = 9) (hBase : regVal s rBase = rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = n) (hOne : regVal s rOne = 1)
    (hCnt0 : CntMem s cbW (fun _ => 0)) :
    ∃ t, Runs qPreCode s t 87 ∧
      regVal t rI = (qGroup n (GQ u) j).card ∧
      regVal t rPtr = rbW n L u + qStart n (GQ u) j * L ∧
      regVal t rGptr = qBaseW n L + 9 * j ∧
      regVal t rAdr = qBaseW n L + 9 * j + 8 ∧
      regVal t rCnt = cbW ∧
      regVal t rSumBase = qBaseW n L + 9 * j + 1 ∧
      regVal t rSqBase = qBaseW n L + 9 * j + 5 ∧
      CntMem t cbW (fun _ => 0) ∧
      AccMem t (qBaseW n L + 9 * j + 1) (qBaseW n L + 9 * j + 5)
        (fun _ => 0) (fun _ => 0) ∧
      memVal t (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card ∧
      MemEqExcept s t (fun x =>
        (qBaseW n L + 9 * j ≤ x ∧ x < qBaseW n L + 9 * j + 9) ∨
        (cbW ≤ x ∧ x < cbW + 4)) := by
  obtain ⟨sG, hHalf, hI, hPtr, hGptr, hAdr, hG1, hGt1, hQb1, hNine1, hBase1,
    hLr1, hNr1, hOne1, hCntG, hAccG, hCardG, hMemG⟩ :=
    qHalfCode_runs hF hLa hL2 s j hj hG hGt hQb hNine hBase hLr hNr hOne hCnt0
  obtain ⟨sH, hDrun, hCntH, hSumH, hSqH, hTmp2H, hDfr, hDmem⟩ :=
    qPreD_runs hLa sG j hj hGptr hOne1
  have hrun : Runs qPreCode s sH 87 := by
    have hc : 1 + 73 + 13 = 87 := by norm_num
    exact hc ▸ Runs.seq hHalf hDrun
  have hkeep (r : Reg) (hr : r ∉ [rCnt, rSumBase, rSqBase, rTmp2]) :
      regVal sH r = regVal sG r := hDfr r hr
  have hAdrH : regVal sH rAdr = qBaseW n L + 9 * j + 8 :=
    (hkeep rAdr (by decide)).trans hAdr
  have hI_H : regVal sH rI = (qGroup n (GQ u) j).card := (hkeep rI (by decide)).trans hI
  have hPtr_H : regVal sH rPtr = rbW n L u + qStart n (GQ u) j * L :=
    (hkeep rPtr (by decide)).trans hPtr
  have hGptr_H : regVal sH rGptr = qBaseW n L + 9 * j := (hkeep rGptr (by decide)).trans hGptr
  have hmem (a : ℕ) : sH.mem (encode (width n L) a) = sG.mem (encode (width n L) a) := by
    rw [hDmem]
  have hmemVal (a : ℕ) : memVal sH a = memVal sG a := memVal_congr hDmem
  refine ⟨sH, hrun, hI_H, hPtr_H, hGptr_H, hAdrH, hCntH, hSumH, hSqH, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hmem]
    exact hCntG a
  · constructor
    · intro a
      rw [hmem]
      exact hAccG.1 a
    · intro a
      rw [hmem]
      exact hAccG.2 a
  · rw [hmemVal]
    exact hCardG
  · have hMemH : MemEqExcept s sH (fun x => qBaseW n L + 9 * j ≤ x ∧
        x < qBaseW n L + 9 * j + 9) :=
      memEqExcept_weaken (fun x hx => by
        rcases hx with h | h
        · exact h
        · exact False.elim h)
        (memEqExcept_trans hMemG (memEqExcept_of_mem_eq (s := sG) (t := sH) hDmem (fun _ => False)))
    exact memEqExcept_weaken (fun x hx => Or.inl hx) hMemH


/-! ## 5. The `(Q)` table invariant -/

/-- The invariant of the `(Q)` table loop: the first `9 j` words hold `qOff`. -/
def QInv {w n L : ℕ} (s : State w) (qbase u : ℕ) (rr : Fin n → DNARead L) (j : ℕ) : Prop :=
  ∀ k, k < 9 * j → s.mem (encode w (qbase + k)) = encode w (qOff u rr k)

theorem QInv_zero {w n L : ℕ} (s : State w) (qbase u : ℕ) (rr : Fin n → DNARead L) :
    QInv s qbase u rr 0 := by
  intro k hk
  omega

theorem QInv.mono {w n L : ℕ} {s : State w} {qbase u : ℕ} {rr : Fin n → DNARead L}
    {j j' : ℕ} (h : j' ≤ j) (hInv : QInv s qbase u rr j) : QInv s qbase u rr j' :=
  fun k hk => hInv k (by omega)

/-- At the end of the loop the invariant is the `(Q)` table. -/
theorem qTabMem_of_QInv {w n L u : ℕ} {s : State w} {qbase : ℕ} {rr : Fin n → DNARead L}
    (h : QInv s qbase u rr (GQ u)) : QTabMem s qbase n L u rr := by
  rw [qTabMem_iff]
  intro j
  refine ⟨?_, ?_, ?_⟩
  · have hh := h (9 * j.val) (by have := j.isLt; omega)
    have hc : qOff u rr (9 * j.val) = (qGroup n (GQ u) j.val).card := by
      simpa using qOff_card (n := n) (L := L) (u := u) rr j.val
    rw [hc] at hh
    simpa only [Nat.add_assoc] using hh
  · intro a
    have hh := h (9 * j.val + 1 + a.val) (by have := j.isLt; have := a.isLt; omega)
    rw [qOff_sum (n := n) (L := L) (u := u) rr j.val a] at hh
    simpa only [Nat.add_assoc] using hh
  · intro a
    have hh := h (9 * j.val + 5 + a.val) (by have := j.isLt; have := a.isLt; omega)
    rw [qOff_sq (n := n) (L := L) (u := u) rr j.val a] at hh
    simpa only [Nat.add_assoc] using hh

/-- The `QInv` step: if the old words are untouched and the new group's nine
words hold the cardinality, the letter sums and the squared letter sums, the
invariant advances by one group. -/
theorem QInv_step {w n L u : ℕ} {s t : State w} {qbase : ℕ} {rr : Fin n → DNARead L}
    {j : ℕ} {P : ℕ → Prop}
    (hInv : QInv s qbase u rr j)
    (hFrame : MemEqExcept s t P)
    (hOut : ∀ k, k < 9 * j → qbase + k < 2 ^ w ∧ ¬ P (qbase + k))
    (hCard : t.mem (encode w (qbase + 9 * j)) = encode w (qGroup n (GQ u) j).card)
    (hSum : ∀ a : DNA, t.mem (encode w (qbase + 9 * j + 1 + a.val)) =
      encode w (groupLetterSum rr (qGroup n (GQ u) j) a))
    (hSq : ∀ a : DNA, t.mem (encode w (qbase + 9 * j + 5 + a.val)) =
      encode w (groupLetterSqSum rr (qGroup n (GQ u) j) a)) :
    QInv t qbase u rr (j + 1) := by
  intro k hk
  rcases Nat.lt_or_ge k (9 * j) with hk' | hk'
  · have hmem : memVal t (qbase + k) = memVal s (qbase + k) :=
      hFrame _ (hOut k hk').1 (hOut k hk').2
    exact (mem_eq_of_memVal_eq hmem).trans (hInv k hk')
  · obtain ⟨off, hoff⟩ : ∃ off, k = 9 * j + off := ⟨k - 9 * j, by omega⟩
    have hoff9 : off < 9 := by omega
    rw [hoff]
    rcases Nat.eq_zero_or_pos off with h0 | hpos
    · subst h0
      rw [Nat.add_zero]
      have hq : qOff u rr (9 * j) = (qGroup n (GQ u) j).card := by
        simpa using qOff_card (n := n) (L := L) (u := u) rr j
      rw [hq]
      exact hCard
    · rcases Nat.lt_or_ge off 5 with h5 | h5
      · have ha : off - 1 < 4 := by omega
        have hq : qOff u rr (9 * j + off) = groupLetterSum rr (qGroup n (GQ u) j) ⟨off - 1, ha⟩ := by
          rw [show 9 * j + off = 9 * j + 1 + (off - 1) by omega,
            qOff_sum (n := n) (L := L) (u := u) rr j ⟨off - 1, ha⟩]
        rw [hq]
        have he : qbase + (9 * j + off) = qbase + 9 * j + 1 + (off - 1) := by omega
        rw [he]
        exact hSum ⟨off - 1, ha⟩
      · have ha : off - 5 < 4 := by omega
        have hq : qOff u rr (9 * j + off) = groupLetterSqSum rr (qGroup n (GQ u) j) ⟨off - 5, ha⟩ := by
          rw [show 9 * j + off = 9 * j + 5 + (off - 5) by omega,
            qOff_sq (n := n) (L := L) (u := u) rr j ⟨off - 5, ha⟩]
        rw [hq]
        have he : qbase + (9 * j + off) = qbase + 9 * j + 5 + (off - 5) := by omega
        rw [he]
        exact hSq ⟨off - 5, ha⟩

/-- Every address of the first `9 j` table words is outside the group's nine
words and the count table. -/
theorem qtab_out {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u) (hL2 : 2 ≤ L)
    {j k : ℕ} (hj : j < GQ u) (hk : k < 9 * j) :
    qBaseW n L + k < 2 ^ width n L ∧
      ¬ (((qBaseW n L + 9 * j ≤ qBaseW n L + k ∧ qBaseW n L + k < qBaseW n L + 9 * j + 9) ∨
        (cbW ≤ qBaseW n L + k ∧ qBaseW n L + k < cbW + 4))) := by
  have hq := hLa.hQw
  have hnL := AssemblyP1.Noisy5BLGuardRAM30.nL_ge hF.hW hL2 hF.hLN
  have hcw : cbW = 17 := rfl
  have hqbW : qBaseW n L = n * L + 16 := rfl
  constructor
  · omega
  · intro h
    rcases h with h | h <;> omega

/-- The addresses of a read region are outside a Q-table frame. -/
theorem readsFlat_of_memEqExcept {w L n : ℕ} {s t : State w} {base : ℕ}
    {rr : Fin n → DNARead L} {P : ℕ → Prop} (h : ReadsFlat s base rr)
    (hfr : MemEqExcept s t P) (hbaseW : base + n * L ≤ 2 ^ w)
    (hdisj : ∀ x, base ≤ x → x < base + n * L → ¬ P x) :
    ReadsFlat t base rr := by
  intro i j
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · rw [hL, Nat.mul_zero] at hbaseW
      have := j.isLt
      omega
    · exact hL
  have hlt := AssemblyP1.Noisy5BLGuardRAM30.read_off_lt hL0 i j
  have hxW : base + i.val * L + j.val < 2 ^ w := by omega
  have hge : base ≤ base + i.val * L + j.val := by
    rw [Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hx : memVal t (base + i.val * L + j.val) = memVal s (base + i.val * L + j.val) :=
    hfr _ hxW (hdisj _ hge (by omega))
  rw [mem_eq_of_memVal_eq hx]
  exact h i j

/-- The read region is disjoint from the `(Q)` group words and the count table. -/
theorem reads_disj_qtab {n L u : ℕ} (hLa : LayoutW n L u) (j : ℕ) (hj : j < GQ u) :
    ∀ x, rbW n L u ≤ x → x < rbW n L u + n * L →
      ¬ ((qBaseW n L + 9 * j ≤ x ∧ x < qBaseW n L + 9 * j + 9) ∨
        (cbW ≤ x ∧ x < cbW + 4)) := by
  intro x h1 h2 hx
  have hq := hLa.hq_SB
  have hb := hLa.hrbSB
  have hcw : cbW = 17 := rfl
  have h9 : 9 * j + 9 ≤ 9 * GQ u := by
    have h : j + 1 ≤ GQ u := by omega
    have hh := Nat.mul_le_mul_left 9 h
    rwa [Nat.mul_add, Nat.mul_one] at hh
  rcases hx with hx | hx
  · omega
  · omega

/-- The read loop's start fits a word. -/
theorem qstart_reads_fit {n L u : ℕ} (hLa : LayoutW n L u) (j : Fin (GQ u)) :
    rbW n L u + qStart n (GQ u) j.val * L +
      (qStop n (GQ u) j.val - qStart n (GQ u) j.val) * L + L < 2 ^ width n L := by
  have hstop := qStop_le (n := n) (G := GQ u) (j := j.val) j.isLt
  have hstart := qStart_le_qStop n (GQ u) j.val
  have heq : (qStop n (GQ u) j.val - qStart n (GQ u) j.val) * L +
      qStart n (GQ u) j.val * L = qStop n (GQ u) j.val * L := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hstart]
  have h1 : rbW n L u + qStart n (GQ u) j.val * L +
      (qStop n (GQ u) j.val - qStart n (GQ u) j.val) * L + L =
      rbW n L u + qStop n (GQ u) j.val * L + L := by
    rw [← heq]
    ring
  rw [h1]
  have h2 : rbW n L u + qStop n (GQ u) j.val * L + L ≤ rbW n L u + n * L + L := by
    have := Nat.mul_le_mul_right L hstop
    omega
  exact lt_of_le_of_lt h2 hLa.hRbW

/-- The sum base fits a word. -/
theorem qsum1_fit {n L u : ℕ} (hLa : LayoutW n L u) (j : ℕ) (hj : j < GQ u) :
    qBaseW n L + 9 * j + 1 + 4 ≤ 2 ^ width n L := by
  have := hLa.hQw
  omega

/-- The square-sum base fits a word. -/
theorem qsum5_fit {n L u : ℕ} (hLa : LayoutW n L u) (j : ℕ) (hj : j < GQ u) :
    qBaseW n L + 9 * j + 5 + 4 ≤ 2 ^ width n L := by
  have := hLa.hQw
  omega

/-- The count table is below the sum base. -/
theorem cb_le_qsum {n L u : ℕ} (hnL : 17 ≤ n * L) (j : ℕ) :
    cbW + 4 ≤ qBaseW n L + 9 * j + 1 := by
  unfold cbW qBaseW
  omega

/-- The count table is below the read region. -/
theorem cb_le_rb {n L u : ℕ} (hLa : LayoutW n L u) : cbW + 4 ≤ rbW n L u := by
  have h1 := hLa.hSB17
  have h2 := hLa.hrbSB
  unfold cbW
  omega

/-- The sum and square bases are below the read region. -/
theorem qsum_le_rb {n L u : ℕ} (hLa : LayoutW n L u) (j : ℕ) (hj : j < GQ u) :
    qBaseW n L + 9 * j + 5 + 4 ≤ rbW n L u := by
  have h1 := hLa.hq_SB
  have h2 := hLa.hrbSB
  have h9 : 9 * j + 9 ≤ 9 * GQ u := by
    have h : j + 1 ≤ GQ u := by omega
    have hh := Nat.mul_le_mul_left 9 h
    rwa [Nat.mul_add, Nat.mul_one] at hh
  have h3 : qBaseW n L + 9 * j + 5 + 4 ≤ qBaseW n L + 9 * GQ u :=
    Nat.add_le_add_left h9 (qBaseW n L)
  have h4 : qBaseW n L + 9 * GQ u ≤ rbW n L u :=
    le_trans h1 (le_trans (Nat.le_add_right _ 32) h2)
  exact le_trans h3 h4

/-- The group count fits: a group has at most `n` reads. -/
theorem card_le_n {n u : ℕ} (j : Fin (GQ u)) : (qGroup n (GQ u) j.val).card ≤ n := by
  rw [qGroup_card j.isLt]
  have := qStop_le (n := n) (G := GQ u) (j := j.val) j.isLt
  have := qStart_le_qStop n (GQ u) j.val
  omega

/-- The read loop's memory frame, as a `MemEqExcept`. -/
theorem memEqExcept_of_readFrame {w : ℕ} {s t : State w} {cb sb qb : ℕ}
    (hcb4 : cb + 4 ≤ 2 ^ w) (hsb4 : sb + 4 ≤ 2 ^ w) (hqb4 : qb + 4 ≤ 2 ^ w)
    (h : ∀ x : Word w, (∀ b : DNA, x ≠ encode w (cb + b.val)) →
      (∀ b : DNA, x ≠ encode w (sb + b.val)) →
      (∀ b : DNA, x ≠ encode w (qb + b.val)) → t.mem x = s.mem x) :
    MemEqExcept s t (fun y => (∃ b : DNA, y = cb + b.val) ∨
      (∃ b : DNA, y = sb + b.val) ∨ (∃ b : DNA, y = qb + b.val)) := by
  intro y hy hnot
  have hcb : ∀ b : DNA, encode w y ≠ encode w (cb + b.val) := by
    intro b he
    exact hnot (Or.inl ⟨b, encode_inj hy (by omega) he⟩)
  have hsb : ∀ b : DNA, encode w y ≠ encode w (sb + b.val) := by
    intro b he
    exact hnot (Or.inr (Or.inl ⟨b, encode_inj hy (by omega) he⟩))
  have hqb : ∀ b : DNA, encode w y ≠ encode w (qb + b.val) := by
    intro b he
    exact hnot (Or.inr (Or.inr ⟨b, encode_inj hy (by omega) he⟩))
  have hm := h (encode w y) hcb hsb hqb
  unfold memVal
  rw [hm]

/-- The read loop's touched cells lie in the group's nine words or the count
table. -/
theorem acc_pred_sub (q cb j y : ℕ) :
    ((∃ b : DNA, y = cb + b.val) ∨ (∃ b : DNA, y = q + 9 * j + 1 + b.val) ∨
      (∃ b : DNA, y = q + 9 * j + 5 + b.val)) →
    ((q + 9 * j ≤ y ∧ y < q + 9 * j + 9) ∨ (cb ≤ y ∧ y < cb + 4)) := by
  intro h
  rcases h with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · right
    have hb := b.isLt
    omega
  · left
    have hb := b.isLt
    omega
  · left
    have hb := b.isLt
    omega

/-- Pointer advance after one group. -/
def qAdv : List Instr := [.bin .add rG rG rOne, .bin .sub rGr rGr rOne]

/-- One group of the `(Q)` table: setup, read loop and pointer advance. -/
def qBody : Code := .seq qPreCode (.seq (.loop rI outerBody) (block qAdv))


set_option maxHeartbeats 400000 in
/-- The registers written by the setup are among these. -/
theorem qPreCode_written_sub :
    ∀ d, d ∈ writtenCode qPreCode →
      d ∈ [rCard, rTmp, rTmp2, rPtr, rI, rGptr, rAdr, rCnt, rSumBase, rSqBase] := by
  decide

set_option maxHeartbeats 400000 in
/-- The count table is below the read start. -/
theorem cb_le_read_start {n L u : ℕ} (hLa : LayoutW n L u) (j : ℕ) :
    cbW + 4 ≤ rbW n L u + qStart n (GQ u) j * L := by
  have h1 := cb_le_rb hLa
  have h2 := Nat.le_add_right (rbW n L u) (qStart n (GQ u) j * L)
  omega

/-- The sum base is below the read region. -/
theorem qsum1_le_rb {n L u : ℕ} (hLa : LayoutW n L u) (j : ℕ) (hj : j < GQ u) :
    qBaseW n L + 9 * j + 1 + 4 ≤ rbW n L u := by
  have h := qsum_le_rb hLa j hj
  omega

set_option maxHeartbeats 400000 in
/-- **The read loop and the pointer advance of one group.** -/
theorem qReadAdv_runs {n L u : ℕ} (hF : GateFacts n L u) (hLa : LayoutW n L u)
    (hL2 : 2 ≤ L)
    (s : State (width n L)) (rr : Fin n → DNARead L) (j : ℕ) (hj : j < GQ u)
    (hReads : ReadsFlat s (rbW n L u) rr)
    (hG : regVal s rG = j) (hGr : regVal s rGr = GQ u - j)
    (hGt : regVal s rGt = GQ u) (hQb : regVal s rQBase = qBaseW n L)
    (hNine : regVal s rNine = 9) (hBase : regVal s rBase = rbW n L u)
    (hLr : regVal s rL = L) (hNr : regVal s rN = n) (hOne : regVal s rOne = 1)
    (hCntR : regVal s rCnt = cbW)
    (hSumB : regVal s rSumBase = qBaseW n L + 9 * j + 1)
    (hSqB : regVal s rSqBase = qBaseW n L + 9 * j + 5)
    (hCnt0 : CntMem s cbW (fun _ => 0))
    (hAcc0 : AccMem s (qBaseW n L + 9 * j + 1) (qBaseW n L + 9 * j + 5)
      (fun _ => 0) (fun _ => 0))
    (hCard0 : memVal s (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card)
    (hPtr : regVal s rPtr = rbW n L u + qStart n (GQ u) j * L)
    (hI0 : regVal s rI = (qGroup n (GQ u) j).card) :
    ∃ t, Runs (.seq (.loop rI outerBody) (block qAdv)) s t
        ((16 * L + 136) * (qGroup n (GQ u) j).card + 7) ∧
      regVal t rG = j + 1 ∧ regVal t rGr = GQ u - (j + 1) ∧
      regVal t rGt = GQ u ∧ regVal t rQBase = qBaseW n L ∧ regVal t rNine = 9 ∧
      regVal t rBase = rbW n L u ∧ regVal t rL = L ∧ regVal t rN = n ∧
      regVal t rOne = 1 ∧
      AccMem t (qBaseW n L + 9 * j + 1) (qBaseW n L + 9 * j + 5)
        (sumL (groupReads rr ⟨j, hj⟩)) (sqL (groupReads rr ⟨j, hj⟩)) ∧
      CntMem t cbW (fun _ => 0) ∧
      t.mem (encode (width n L) (qBaseW n L + 9 * j)) =
        encode (width n L) (qGroup n (GQ u) j).card ∧
      (∀ a : DNA, t.mem (encode (width n L) (qBaseW n L + 9 * j + 1 + a.val)) =
        encode (width n L) (groupLetterSum rr (qGroup n (GQ u) j) a)) ∧
      (∀ a : DNA, t.mem (encode (width n L) (qBaseW n L + 9 * j + 5 + a.val)) =
        encode (width n L) (groupLetterSqSum rr (qGroup n (GQ u) j) a)) ∧
      MemEqExcept s t (fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 9) ∨
        (cbW ≤ y ∧ y < cbW + 4)) := by
  have hnL : 17 ≤ n * L := AssemblyP1.Noisy5BLGuardRAM30.nL_ge hF.hW hL2 hF.hLN
  have hReadsM : ReadsMem s (rbW n L u + qStart n (GQ u) j * L) (groupReads rr ⟨j, hj⟩) :=
    readsMem_groupReads hReads ⟨j, hj⟩
  have hlen : (groupReads rr ⟨j, hj⟩).length = qStop n (GQ u) j - qStart n (GQ u) j :=
    groupReads_length rr ⟨j, hj⟩
  have hstartB : rbW n L u + qStart n (GQ u) j * L +
      (groupReads rr ⟨j, hj⟩).length * L + L < 2 ^ width n L := by
    rw [hlen]
    exact qstart_reads_fit hLa ⟨j, hj⟩
  have hFullN : (groupReads rr ⟨j, hj⟩).length ≤ n := by
    rw [hlen]
    simpa [qGroup_card hj] using card_le_n (u := u) ⟨j, hj⟩
  have hIeq : regVal s rI = (groupReads rr ⟨j, hj⟩).length := by
    rw [hI0, hlen, qGroup_card hj]
  have hCS : cbW + 4 ≤ qBaseW n L + 9 * j + 1 := cb_le_qsum (u := u) hnL j
  have hCQ : cbW + 4 ≤ qBaseW n L + 9 * j + 5 := le_trans hCS (by omega)
  have hSQ : qBaseW n L + 9 * j + 1 + 4 ≤ qBaseW n L + 9 * j + 5 := by omega
  have hdisj : rbW n L u + qStart n (GQ u) j * L +
      (groupReads rr ⟨j, hj⟩).length * L ≤ cbW ∨
      cbW + 4 ≤ rbW n L u + qStart n (GQ u) j * L := Or.inr (cb_le_read_start hLa j)
  have hrbStart : rbW n L u ≤ rbW n L u + qStart n (GQ u) j * L := Nat.le_add_right _ _
  have hsbR : qBaseW n L + 9 * j + 1 + 4 ≤ rbW n L u := qsum1_le_rb hLa j hj
  have hqbR : qBaseW n L + 9 * j + 5 + 4 ≤ rbW n L u := qsum_le_rb hLa j hj
  obtain ⟨sR, hRead, hI0', hPtrR, hAccR, hCntR, hOneR, hCntRR, hSumR, hSqR, hLrR, hNrR,
      hFrameR⟩ :=
    readLoop_runs (hF := hF) (hLa := hLa) (s := s) (full := groupReads rr ⟨j, hj⟩)
      (start := rbW n L u + qStart n (GQ u) j * L) (cb := cbW)
      (sb := qBaseW n L + 9 * j + 1) (qb := qBaseW n L + 9 * j + 5) (nn := n)
      hstartB hLa.hCb4 (qsum1_fit (u := u) hLa j hj) (qsum5_fit (u := u) hLa j hj) hCS hCQ hSQ hdisj hrbStart
      hFullN hsbR hqbR hLr hNr hIeq hPtr hCntR hSumB hSqB hOne hCnt0 hAcc0 hReadsM
  -- the read loop's frame
  have hReadFrame : MemEqExcept s sR (fun y => (∃ b : DNA, y = cbW + b.val) ∨
      (∃ b : DNA, y = qBaseW n L + 9 * j + 1 + b.val) ∨
      (∃ b : DNA, y = qBaseW n L + 9 * j + 5 + b.val)) :=
    memEqExcept_of_readFrame hLa.hCb4 (qsum1_fit (u := u) hLa j hj) (qsum5_fit (u := u) hLa j hj) hFrameR
  -- the pointer advance
  let sA := (Instr.bin .add rG rG rOne).exec sR
  let t := (Instr.bin .sub rGr rGr rOne).exec sA
  have hAdv : Runs (block qAdv) sR t 5 := by
    have h := block_runs qAdv sR
    have he : execBlock qAdv sR = t := rfl
    rw [he] at h
    exact h
  have hGtR : regVal sR rG = j :=
    (regVal_of_run_frame hRead (preserves_of_subset (fun d hd => hd) (by decide : rG ∉ writtenCode (Code.loop rI outerBody)))).trans hG
  have hGrR : regVal sR rGr = GQ u - j :=
    (regVal_of_run_frame hRead (preserves_of_subset (fun d hd => hd) (by decide : rGr ∉ writtenCode (Code.loop rI outerBody)))).trans hGr
  have hOneR' : regVal sR rOne = 1 := hOneR
  have hGA : regVal sA rG = j + 1 := by
    have h := bin_add_val sR rG rG rOne j 1 hGtR hOneR' (by omega)
    show regVal sA rG = j + 1
    rw [show sA = (Instr.bin .add rG rG rOne).exec sR from rfl, h]
  have hGrA : regVal sA rGr = GQ u - j :=
    (regVal_exec_of_preserves sR (Instr.bin .add rG rG rOne) rGr (by decide)).trans hGrR
  have hOneA : regVal sA rOne = 1 :=
    (regVal_exec_of_preserves sR (Instr.bin .add rG rG rOne) rOne (by decide)).trans hOneR'
  have hG_final : regVal t rG = j + 1 :=
    (regVal_exec_of_preserves sA (Instr.bin .sub rGr rGr rOne) rG (by decide)).trans hGA
  have hGr_final : regVal t rGr = GQ u - (j + 1) := by
    have h := bin_sub_val sA rGr rGr rOne (GQ u - j) 1 hGrA hOneA
    show regVal t rGr = GQ u - (j + 1)
    rw [show t = (Instr.bin .sub rGr rGr rOne).exec sA from rfl, h]
    omega
  have hconst (r : Reg) (hr : r ∉ [rG, rGr]) : regVal t r = regVal sR r :=
    regVal_execBlock_of_preserves qAdv sR r (preserves_of_subset (by decide) hr)
  have hGt_final : regVal t rGt = GQ u := by
    have h1 : regVal sR rGt = GQ u :=
      (regVal_of_run_frame hRead (preserves_of_subset (fun d hd => hd) (by decide : rGt ∉ writtenCode (Code.loop rI outerBody)))).trans hGt
    rw [hconst rGt (by decide), h1]
  have hQb_final : regVal t rQBase = qBaseW n L := by
    have h1 : regVal sR rQBase = qBaseW n L :=
      (regVal_of_run_frame hRead (preserves_of_subset (fun d hd => hd) (by decide : rQBase ∉ writtenCode (Code.loop rI outerBody)))).trans hQb
    rw [hconst rQBase (by decide), h1]
  have hNine_final : regVal t rNine = 9 := by
    have h1 : regVal sR rNine = 9 :=
      (regVal_of_run_frame hRead (preserves_of_subset (fun d hd => hd) (by decide : rNine ∉ writtenCode (Code.loop rI outerBody)))).trans hNine
    rw [hconst rNine (by decide), h1]
  have hBase_final : regVal t rBase = rbW n L u := by
    have h1 : regVal sR rBase = rbW n L u :=
      (regVal_of_run_frame hRead (preserves_of_subset (fun d hd => hd) (by decide : rBase ∉ writtenCode (Code.loop rI outerBody)))).trans hBase
    rw [hconst rBase (by decide), h1]
  have hLr_final : regVal t rL = L := hLrR
  have hNr_final : regVal t rN = n := hNrR
  have hOne_final : regVal t rOne = 1 := hOneR'
  -- memory
  have hMemR : MemEqExcept s sR (fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 9) ∨
      (cbW ≤ y ∧ y < cbW + 4)) :=
    memEqExcept_weaken (fun y hy => acc_pred_sub (qBaseW n L) cbW j y hy) hReadFrame
  have hMemT : MemEqExcept sR t (fun _ => False) :=
    memEqExcept_of_mem_eq (s := sR) (t := t) rfl _
  have hMemBody : MemEqExcept s t (fun y => (qBaseW n L + 9 * j ≤ y ∧ y < qBaseW n L + 9 * j + 9) ∨
      (cbW ≤ y ∧ y < cbW + 4)) :=
    memEqExcept_weaken (fun y hy => by
      simpa only [false_or, or_false] using hy) (memEqExcept_trans hMemR hMemT)
  -- the group words at t
  have hfit0 : qBaseW n L + 9 * j < 2 ^ width n L :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num : 0 < 1 + 4)) (qsum1_fit (u := u) hLa j hj)
  have hcbq : cbW + 4 ≤ qBaseW n L := by
    unfold cbW qBaseW
    omega
  have hnotread : ¬ ((∃ b : DNA, qBaseW n L + 9 * j = cbW + b.val) ∨
      (∃ b : DNA, qBaseW n L + 9 * j = qBaseW n L + 9 * j + 1 + b.val) ∨
      (∃ b : DNA, qBaseW n L + 9 * j = qBaseW n L + 9 * j + 5 + b.val)) := by
    rintro (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩)
    · have hbl := b.isLt
      have h1 : cbW + b.val < cbW + 4 := Nat.add_lt_add_left hbl cbW
      have h2 : cbW + 4 ≤ qBaseW n L := hcbq
      have h3 : qBaseW n L ≤ qBaseW n L + 9 * j := Nat.le_add_right _ _
      have hlt : cbW + b.val < qBaseW n L + 9 * j := lt_of_lt_of_le h1 (le_trans h2 h3)
      rw [← hb] at hlt
      exact Nat.lt_irrefl _ hlt
    · have hpos : 0 < 1 + b.val := by omega
      have hlt : qBaseW n L + 9 * j < qBaseW n L + 9 * j + 1 + b.val := by
        rw [Nat.add_assoc]
        exact Nat.lt_add_of_pos_right hpos
      rw [← hb] at hlt
      exact Nat.lt_irrefl _ hlt
    · have hpos : 0 < 5 + b.val := by omega
      have hlt : qBaseW n L + 9 * j < qBaseW n L + 9 * j + 5 + b.val := by
        rw [Nat.add_assoc]
        exact Nat.lt_add_of_pos_right hpos
      rw [← hb] at hlt
      exact Nat.lt_irrefl _ hlt
  have hCardT : t.mem (encode (width n L) (qBaseW n L + 9 * j)) =
      encode (width n L) (qGroup n (GQ u) j).card := by
    have hmemR : memVal sR (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card :=
      (hReadFrame _ hfit0 hnotread).trans hCard0
    have hmemT : memVal t (qBaseW n L + 9 * j) = (qGroup n (GQ u) j).card := by
      rw [memVal_congr (s := sR) (t := t) rfl]
      exact hmemR
    exact mem_of_memVal hmemT
  have hSumT : ∀ a : DNA, t.mem (encode (width n L) (qBaseW n L + 9 * j + 1 + a.val)) =
      encode (width n L) (groupLetterSum rr (qGroup n (GQ u) j) a) := by
    intro a
    have h := hAccR.1 a
    rw [sumL_groupReads] at h
    rwa [show t.mem = sR.mem from rfl]
  have hSqT : ∀ a : DNA, t.mem (encode (width n L) (qBaseW n L + 9 * j + 5 + a.val)) =
      encode (width n L) (groupLetterSqSum rr (qGroup n (GQ u) j) a) := by
    intro a
    have h := hAccR.2 a
    rw [sqL_groupReads] at h
    rwa [show t.mem = sR.mem from rfl]
  refine ⟨t, ?_, hG_final, hGr_final, hGt_final, hQb_final, hNine_final, hBase_final,
    hLr_final, hNr_final, hOne_final, ?_, hCntR, hCardT, hSumT, hSqT, hMemBody⟩
  · have hAll := Runs.seq hRead hAdv
    have hcost : 1 + ((16 * L + 136) * (groupReads rr ⟨j, hj⟩).length + 1) + 5 =
        (16 * L + 136) * (qGroup n (GQ u) j).card + 7 := by
      rw [groupReads_length, qGroup_card hj]
      ring
    exact hcost ▸ hAll
  · exact hAccR

end AssemblyP1.Noisy5BLGuardRAM43
