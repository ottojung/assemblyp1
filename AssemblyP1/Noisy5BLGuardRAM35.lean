import AssemblyP1.Noisy5BLGuardRAM34
import AssemblyP1.Noisy5BLGuardRAM14

/-!
# Preprocessing the derived tables of the guard (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

The guard `Psi_U'` reads several derived tables that earlier packets took as
prepared inputs of `GuardIn20W`: the count table, the letter accumulators,
the `(Q)` table, the genome copy and the scratch constants.  This module does
not build them yet: it proves reusable infrastructure for a table-building
loop and the composition of the guard with an arbitrary preprocessing
prefix.  No table-building `Runs` derivation is proved here.

* `OutFrame`: the memory agrees with the start memory outside two intervals;
  `OutFrame_step` extends an interval by two stores.
* Section 1 defines the intended genome pass `preCode` (copy the genome to
  `gBase` and count its four letters into `cb`).  It is a sketch only: no
  `Runs` derivation for it is proved, and its loop counter starts at zero
  while the body increments it, so the loop exits at once (`Runs.done`) and
  the pass as written does nothing.  The loop has to be redesigned before it
  can be proved.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM35

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.Noisy5BLGuardRAM (rJ rA rAdr rOne rPtr rBase rCnt rTmp rAdr2 rTmp2 rA2
  CntMem prefixCount prefixCount_zero prefixCount_succ prefixCount_eq encode_ne)
open AssemblyP1.Noisy5BLGuardRAM3 (GMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def lt_pow_width one_lt_pow_width
  load_memVal memVal_store_same memVal_store_other)
open AssemblyP1.Noisy5BLGuardRAM19 (cellGb)
open AssemblyP1.Noisy5BLGuardRAM27 (SBw)
open AssemblyP1.Noisy5BLGuardRAM30 (LayoutW)
open AssemblyP1.Noisy5BLGuardRAM32 (SBw_add_lt_width)
open AssemblyP1.CleanRAMSparseAccum (get_of_regVal regVal at_put_same at_put_other)
open AssemblyP1.ResearchQuestions (DNA DNARead)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry)
open AssemblyP1.Noisy5BLGuardRAM20 (Runs.det)
open AssemblyP1.Noisy5BLGuardRAM34 (e43CodeW e43_runsW)
open AssemblyP1.Noisy5BLGuardRAM2 (imm_val load_val bin_add_val)
open AssemblyP1.CleanRAMRegisterFrame (preservesInstr)

/-- The zero word is the encoding of zero. -/
theorem encode_zero (w : ℕ) : encode w 0 = (0 : Word w) := rfl

/-! ## 0. A frame predicate for two written intervals -/

/-- The memory `t` agrees with the memory `s` on every address below
`2 ^ w` outside the two intervals `[A, A + k)` and `[B, B + m)`. -/
def OutFrame {w : ℕ} (s t : Word w → Word w) (A k B m : ℕ) : Prop :=
  ∀ x : ℕ, x < 2 ^ w → (x < A ∨ A + k ≤ x) → (x < B ∨ B + m ≤ x) →
    t (encode w x) = s (encode w x)

/-- A frame is reflexive. -/
theorem OutFrame_refl {w : ℕ} (s : Word w → Word w) (A k B m : ℕ) : OutFrame s s A k B m :=
  fun _ _ _ _ => rfl

/-- One step: storing at `A + k` and at `B + a` (`a < m`) extends the first
interval by one and keeps the frame. -/
theorem OutFrame_step {w : ℕ} {s t : Word w → Word w} {A k B m a : ℕ}
    (h : OutFrame s t A k B m) (hA : A + k < 2 ^ w) (hB : B + a < 2 ^ w)
    (ha : a < m) (u v : Word w) :
    OutFrame s (Function.update (Function.update t (encode w (A + k)) u)
      (encode w (B + a)) v) A (k + 1) B m := by
  intro x hx hx1 hx2
  have hxA : x ≠ A + k := by
    rcases hx1 with h' | h'
    · omega
    · omega
  have hxB : x ≠ B + a := by
    rcases hx2 with h' | h'
    · omega
    · omega
  have hneA : encode w x ≠ encode w (A + k) := encode_ne hx hA hxA
  have hneB : encode w x ≠ encode w (B + a) := encode_ne hx hB hxB
  rw [Function.update_of_ne hneB, Function.update_of_ne hneA]
  exact h x hx (by omega) hx2

/-! ## 1. One pass over the genome: the copy and the count table -/

/-- The setup loads the genome base from `cellGb`, the count base and the
copy base from the scratch cells `SBw + 0` and `SBw + 1`, zeroes the four
count cells and starts the index at zero. -/
def preSetup (n L : ℕ) : List Instr :=
  [.imm rAdr (SBw n L + 0), .load rAdr rAdr,
   .imm rTmp 0, .imm rOne 1, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne,
   .imm rTmp 0, .imm rOne 1, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne,
   .imm rTmp 0, .imm rOne 1, .store rAdr rTmp,
   .bin .add rAdr rAdr rOne,
   .imm rTmp 0, .imm rOne 1, .store rAdr rTmp,
   .imm rAdr cellGb, .load rBase rAdr,
   .imm rAdr (SBw n L + 0), .load rCnt rAdr,
   .imm rAdr (SBw n L + 1), .load rPtr rAdr,
   .imm rJ 0, .imm rOne 1]

/-- The loop body: read the genome letter, copy it, and bump its counter. -/
def preBody : List Instr :=
  [.bin .add rAdr rBase rJ,
   .load rA rAdr,
   .bin .add rAdr2 rPtr rJ,
   .store rAdr2 rA,
   .bin .add rAdr rCnt rA,
   .load rTmp rAdr,
   .bin .add rTmp rTmp rOne,
   .store rAdr rTmp,
   .bin .add rJ rJ rOne]

/-- The preprocessing pass. -/
def preCode (n L : ℕ) : Code :=
  .seq (block (preSetup n L)) (.loop rJ (block preBody))

/-- The register-preservation test as a directly computable boolean. -/
def preservesB (r : Reg) : Instr → Bool
  | .imm d _ => r != d
  | .mov d _ => r != d
  | .bin _ d _ _ => r != d
  | .load d _ => r != d
  | .store _ _ => true
  | .readBit d ok => r != d && r != ok

theorem decide_ne_bne {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (a b : α) :
    decide (a ≠ b) = (a != b) := by
  by_cases h : a = b <;> simp [h, bne]

theorem decide_preservesInstr (r : Reg) (i : Instr) :
    decide (preservesInstr r i) = preservesB r i := by
  cases i with
  | imm d k => exact decide_ne_bne r d
  | mov d a => exact decide_ne_bne r d
  | bin op d a b => exact decide_ne_bne r d
  | load d a => exact decide_ne_bne r d
  | store a r => rfl
  | readBit d ok =>
      show decide (r ≠ d ∧ r ≠ ok) = (r != d && r != ok)
      by_cases h1 : r = d <;> by_cases h2 : r = ok <;> simp [h1, h2, bne]

theorem all_decide_preserves_eq {is : List Instr} {r : Reg} :
    is.all (fun i => decide (preservesInstr r i)) = is.all (preservesB r) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.all_cons, List.all_cons, decide_preservesInstr, ih]

/-- A `List.all` of preservation facts survives `take` and `drop`. -/
theorem all_preserves_take_drop {is : List Instr} {r : Reg}
    (h : is.all (fun i => decide (preservesInstr r i)) = true) (j k : ℕ) :
    ((is.take k).drop j).all (fun i => decide (preservesInstr r i)) = true := by
  rw [List.all_eq_true] at h ⊢
  intro i hi
  exact h i (List.mem_of_mem_take (List.mem_of_mem_drop hi))

theorem preSetup_length (n L : ℕ) : (preSetup n L).length = 25 := rfl

theorem preBody_length : preBody.length = 9 := rfl

/-- The count of a letter in a prefix is at most the prefix length. -/
theorem prefixCount_le {L : ℕ} (g : DNARead L) (k : ℕ) (a : DNA) :
    prefixCount g k a ≤ k := by
  unfold AssemblyP1.Noisy5BLGuardRAM.prefixCount
  calc ((List.ofFn g).take k).count a ≤ ((List.ofFn g).take k).length :=
        List.count_le_length
    _ ≤ k := List.length_take_le k (List.ofFn g)

/-- Four zero stores at `b, b+1, b+2, b+3` leave zero on the whole interval. -/
theorem update4_zero {w : ℕ} (m : Word w → Word w) (b x : ℕ) (hb : b + 4 ≤ 2 ^ w)
    (hx : x < 2 ^ w) (h1 : b ≤ x) (h2 : x < b + 4) :
    Function.update (Function.update (Function.update (Function.update m
      (encode w b) 0) (encode w (b + 1)) 0) (encode w (b + 2)) 0)
      (encode w (b + 3)) 0 (encode w x) = 0 := by
  have hx' : x = b ∨ x = b + 1 ∨ x = b + 2 ∨ x = b + 3 := by omega
  rcases hx' with rfl | rfl | rfl | rfl
  · rw [Function.update_of_ne, Function.update_of_ne, Function.update_of_ne,
      Function.update_self]
    all_goals exact encode_ne hx (by omega) (by omega)
  · rw [Function.update_of_ne, Function.update_of_ne, Function.update_self]
    all_goals exact encode_ne hx (by omega) (by omega)
  · rw [Function.update_of_ne, Function.update_self]
    all_goals exact encode_ne hx (by omega) (by omega)
  · rw [Function.update_self]

/-- Four zero stores leave the memory outside `[b, b+4)` unchanged. -/
theorem update4_zero_other {w : ℕ} (m : Word w → Word w) (b x : ℕ) (hb : b + 4 ≤ 2 ^ w)
    (hx : x < 2 ^ w) (h : ¬ (b ≤ x ∧ x < b + 4)) :
    Function.update (Function.update (Function.update (Function.update m
      (encode w b) 0) (encode w (b + 1)) 0) (encode w (b + 2)) 0)
      (encode w (b + 3)) 0 (encode w x) = m (encode w x) := by
  rw [Function.update_of_ne, Function.update_of_ne, Function.update_of_ne,
    Function.update_of_ne]
  all_goals exact encode_ne hx (by omega) (by omega)

/-- The invariant of the genome pass after `k` iterations: the index is `k`,
the bases sit in their registers, the first `k` genome letters are copied,
the count table holds the letter counts of the genome prefix and the rest of
the memory is the start memory. -/
structure PreInv {w : ℕ} (st0 st : State w) (L : ℕ) (gb cb gBase : ℕ)
    (g : DNARead L) (k : ℕ) : Prop where
  hk : k ≤ L
  hJ : regVal st rJ = k
  hBase : regVal st rBase = gb
  hCnt : regVal st rCnt = cb
  hPtr : regVal st rPtr = gBase
  hOne : regVal st rOne = 1
  hGenome : GenomeFlat st0 gb g
  hG : ∀ j : Fin L, j.val < k → memVal st (gBase + j.val) = (g j).val
  hC : ∀ a : DNA, memVal st (cb + a.val) = prefixCount g k a
  hFrame : OutFrame st0.mem st.mem gBase k cb 4



/-! ## 2. E43 composes with any preprocessing prefix -/

/-- **E43 with a preprocessing prefix.**  If a program `pre` runs from `st`
to `mid` in `Kpre` steps and `mid` satisfies the guard bundle, then
`pre; e43CodeW n L` computes `psiOK` in `1 + Kpre + K` steps with
`K <= 800008 (nL + 1)`: the preprocessing cost is additive and the guard's
own bound is unchanged.  The preprocessing program itself is a parameter
here; building the tables in-program is what remains open. -/
theorem e43_after_pre_runs {L n u B2 rb gb cb gBase qbase bndBase : ℕ}
    (hLa : LayoutW n L u) (hn : 0 < n) (hL0 : 0 < L) (hL2 : 2 ≤ L)
    (hu3 : 3 ≤ u) (hu6 : 6 ≤ u)
    (hgate : AssemblyP1.Noisy5BLGuardPsi.gate L u n = true)
    (hgateS : AssemblyP1.Noisy5BLGuardQ7.gateSmall L (u + 34) n = true)
    {g : DNARead L} {rr : Fin n → DNARead L}
    (hB2def : B2 = 2 * 56 ^ (L - 1))
    (pre : Code) (st mid : State (width n L)) (Kpre : ℕ) (hpre : Runs pre st mid Kpre)
    (hbin : AssemblyP1.Noisy5BLGuardRAM30.GuardIn20W mid L n u B2 rb gb cb gBase qbase
      bndBase g rr)
    (hsup : AssemblyP1.Noisy5BLGuardRAM15.SupIn mid L n u B2 rb gb g rr)
    (hCb1 : 1 < cb) (hG6 : 6 ≤ gBase) (hUw : u + 34 < 2 ^ width n L) :
    ∃ t K, Runs (.seq pre (e43CodeW n L)) st t (1 + Kpre + K) ∧
      K ≤ 800008 * (n * L + 1) ∧
      regVal t AssemblyP1.Noisy5BLGuardRAM19.outOK =
        (if AssemblyP1.Noisy5BLGuardExact.psiOK hn hL0 hL2 u g rr then 1 else 0) := by
  obtain ⟨t, K, hrun, hK, hout⟩ :=
    e43_runsW hLa hn hL0 hL2 hu3 hu6 hgate hgateS mid g rr hB2def hbin hsup hCb1 hG6 hUw
  exact ⟨t, K, Runs.seq hpre hrun, hK, hout⟩

end AssemblyP1.Noisy5BLGuardRAM35
