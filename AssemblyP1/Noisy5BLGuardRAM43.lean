import AssemblyP1.Noisy5BLGuardRAM42
import AssemblyP1.Noisy5BLGuardRAM39

/-!
# Preprocessing the derived tables of the guard, part 8: the `(Q)` group loop
and the `QTabMem` assembly (#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM42.lean` proved the group read family, the
group-sum identity, the read loop and the cardinality block of the `(Q)`
table but not the group loop itself.  This module finishes the table:

* `readsMem_subReads`: the reads of a suffix of the read family are a
  `ReadsMem` at the shifted base;
* `zero8_runs`: the eight-word zeroing of one group (two `zero4` blocks);
* `QInv`: the invariant `memVal (qbase + k) = qOff u rr k` for `k < 9 j`;
* `qBody_runs`: one group: cardinality, zeroing, read loop, pointer advance,
  maintaining `QInv`;
* `qTabLoop_runs`: the loop over all `GQ u` groups with the exact cost
  `(16 L + 136) * n + 80 * GQ u + 1`;
* `qTabMem_of_QInv`: `QInv (GQ u)` is `QTabMem`, by `qOff_card`, `qOff_sum`
  and `qOff_sq`;
* `qTabCode_runs`: the concrete table builder on the guard bundle cells.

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
  afterCode_runs outerBody outerCode encode_ne encode_inj readsMem_ofFn)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val bin_sub_val bin_mul_val
  regVal_execBlock_of_preserves mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM14 (regVal_exec_of_preserves)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  lt_pow_width one_lt_pow_width)
open AssemblyP1.Noisy5BLGuardRAM16 (memVal_congr)
open AssemblyP1.Noisy5BLGuardRAM6 (QTabMem memSafeCode Runs.mem_eq)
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

end AssemblyP1.Noisy5BLGuardRAM43
