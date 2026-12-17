import AssemblyP1.Noisy5BLGuardRAM5

/-!
# Operational word-RAM refinement of the guard's `(Q)` stage, composed
(#506 milestone 3, exactly `epsilon = 1/20`, E43)

`AssemblyP1/Noisy5BLGuardRAM5.lean` refined the `(Q)` prelude and the eight
per-group body segments separately.  This module composes them into the
whole `(Q)` stage:

* `Runs.det`: the operational derivation is deterministic (same code, same
  start state, same final state);
* `QTabMem`: the per-group table layout (nine words per group: the group
  cardinality, the four group letter sums and the four group squared letter
  sums of `qGroup n (GQ u) j` at `base + 9j`);
* `qBody_runs`: one group as a single `Runs` of the flat 52-instruction
  block `qBody` (cost `105`), leaving the passing count increased by the
  `(Q)` bit of the group and the remaining-group counter decremented;
* `groupBit_eq`: the arithmetic bridge from the word comparison to
  `groupOK` (an empty group passes, and for a nonempty group the saturated
  difference comparison is the `Frac.leSqrt` test);
* `qLoop_runs`: the `G_Q = 6u+25` group loop with the invariant
  `count = #{j < i | groupOK j}` (cost `106` per group plus one final test);
* `qFin_runs`: the final median comparison `G_Q/2+1 <= count`;
* `qCode_runs`: the assembled `(Q)` program: exact cost `636u+2703`,
  bounded by `3339 * (n*L)` under the gate, with output bit `qConjOK`.

This is an operational refinement of the `(Q)` stage only, not of the
whole guard; E43 stays OPEN.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM6

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other get_of_regVal)
open AssemblyP1.CleanRAMRegisterFrame
open AssemblyP1.Noisy5BLGuardRAM2 (AgreeExcept mulP mulPle addP constP lePw_of_pow
  imm_val load_val bin_add_val bin_mul_val bin_sub_val bin_lt_val
  memSafe mem_execBlock_of_all regVal_execBlock_of_preserves preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM5
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open scoped BigOperators

attribute [local simp] rN rL rU rOK rOne rT2 rG rHalf rRem rPtr rBase rCount rCard rC2
  rC4 rA rB rX rY rD rT rDen rLHS rRHS rS0 rS1 rS2 rS3 rQ0 rQ1 rQ2 rQ3

/-! ## 1. Determinism of the operational derivation -/

/-- A `Runs` derivation is determined by its code and start state: two
derivations of the same code from the same state end in the same state. -/
theorem Runs.det {w : ℕ} {c : Code} {s t₁ t₂ : State w} {k₁ k₂ : ℕ}
    (h₁ : Runs c s t₁ k₁) (h₂ : Runs c s t₂ k₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ k₂ with
  | skip => cases h₂; rfl
  | prim i s => cases h₂; rfl
  | seq ha hb iha ihb =>
      cases h₂ with
      | seq ha' hb' =>
          have e := iha ha'
          subst e
          exact ihb hb'
  | yes hne ha iha =>
      cases h₂ with
      | yes _ ha' => exact iha ha'
      | no hz _ => exact absurd hz hne
  | no hz ha iha =>
      cases h₂ with
      | yes hne _ => exact absurd hz hne
      | no _ ha' => exact iha ha'
  | done hz =>
      cases h₂ with
      | done _ => rfl
      | more hne _ _ => exact absurd hz hne
  | more hne hbody hrest ihbody ihrest =>
      cases h₂ with
      | done hz => exact absurd hz hne
      | more _ hbody' hrest' =>
          have e := ihbody hbody'
          subst e
          exact ihrest hrest'

/-- Executing a concatenation is executing the parts in order. -/
theorem execBlock_append {w : ℕ} (a b : List Instr) (s : State w) :
    execBlock (a ++ b) s = execBlock b (execBlock a s) :=
  List.foldl_append ..

/-- A code that never stores: its memory is untouched. -/
def memSafeCode : Code → Prop
  | .skip => True
  | .prim i => memSafe i = true
  | .seq a b => memSafeCode a ∧ memSafeCode b
  | .branch _ a b => memSafeCode a ∧ memSafeCode b
  | .loop _ b => memSafeCode b

/-- The bit-reading instruction does not touch the memory. -/
theorem readBit_mem {w : ℕ} (s : State w) (d ok : Reg) :
    ((Instr.readBit d ok).exec s).mem = s.mem := by
  simp only [Instr.exec]
  split <;> rfl

/-- A store-free code leaves the memory unchanged. -/
theorem Runs.mem_eq {w : ℕ} {c : Code} {s t : State w} {k : ℕ} (h : Runs c s t k) :
    memSafeCode c → t.mem = s.mem := by
  induction h with
  | skip => exact fun _ => rfl
  | prim i s =>
      cases i with
      | imm d k => exact fun _ => rfl
      | mov d src => exact fun _ => rfl
      | bin op d a b => exact fun _ => rfl
      | load d a => exact fun _ => rfl
      | store a src => exact fun hp => by simp [memSafeCode, memSafe] at hp
      | readBit d ok => exact fun _ => readBit_mem s d ok
  | seq ha hb iha ihb => exact fun hp => (ihb hp.2).trans (iha hp.1)
  | yes hne ha iha => exact fun hp => iha hp.1
  | no hz hb ihb => exact fun hp => ihb hp.2
  | done => exact fun _ => rfl
  | more hne hbody hrest ihbody ihrest => exact fun hp => (ihrest hp).trans (ihbody hp)

/-- A block of store-free instructions is memory-safe. -/
theorem memSafeCode_block {is : List Instr} (h : is.all memSafe = true) :
    memSafeCode (block is) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
      have hi : memSafe i = true := List.all_eq_true.mp h i (by simp)
      have his : is.all memSafe = true :=
        List.all_eq_true.mpr (fun j hj => List.all_eq_true.mp h j (by simp [hj]))
      exact ⟨hi, ih his⟩

/-- Two agreements compose, with the concatenated register list. -/
theorem agree_trans {w : ℕ} {s t u : State w} {l₁ l₂ : List Reg}
    (h1 : AgreeExcept s t l₁) (h2 : AgreeExcept t u l₂) : AgreeExcept s u (l₁ ++ l₂) := by
  intro r hr
  rw [List.mem_append, not_or] at hr
  exact (h2 r hr.2).trans (h1 r hr.1)

/-! ## 2. The per-group table layout -/

/-- The `(Q)` group table: group `j` occupies the nine words
`base + 9j .. base + 9j + 8`, holding the cardinality of
`qGroup n (GQ u) j`, the four group letter sums and the four group squared
letter sums. -/
def QTabMem {w : ℕ} (s : State w) (base : ℕ) (n L u : ℕ) (r : Fin n → DNARead L) : Prop :=
  ∀ j : Fin (GQ u),
    s.mem (encode w (base + 9 * j.val)) = encode w ((qGroup n (GQ u) j.val).card) ∧
    (∀ a : DNA, s.mem (encode w (base + 9 * j.val + 1 + a.val)) =
      encode w (groupLetterSum r (qGroup n (GQ u) j.val) a)) ∧
    (∀ a : DNA, s.mem (encode w (base + 9 * j.val + 5 + a.val)) =
      encode w (groupLetterSqSum r (qGroup n (GQ u) j.val) a))

theorem QTabMem.card {w n L u : ℕ} {s : State w} {base : ℕ} {r : Fin n → DNARead L}
    (h : QTabMem s base n L u r) (j : Fin (GQ u)) :
    s.mem (encode w (base + 9 * j.val)) = encode w ((qGroup n (GQ u) j.val).card) :=
  (h j).1

theorem QTabMem.sum {w n L u : ℕ} {s : State w} {base : ℕ} {r : Fin n → DNARead L}
    (h : QTabMem s base n L u r) (j : Fin (GQ u)) (a : DNA) :
    s.mem (encode w (base + 9 * j.val + 1 + a.val)) =
      encode w (groupLetterSum r (qGroup n (GQ u) j.val) a) :=
  (h j).2.1 a

theorem QTabMem.sq {w n L u : ℕ} {s : State w} {base : ℕ} {r : Fin n → DNARead L}
    (h : QTabMem s base n L u r) (j : Fin (GQ u)) (a : DNA) :
    s.mem (encode w (base + 9 * j.val + 5 + a.val)) =
      encode w (groupLetterSqSum r (qGroup n (GQ u) j.val) a) :=
  (h j).2.2 a

/-! ## 3. The group word values -/

/-- `T = 49 L^2 (u+2)`, the numerator of `tau_Q^2`. -/
def qT (L u : ℕ) : ℕ := 49 * L ^ 2 * (u + 2)

/-- `A = 300 * sum_a card * sqs_a`: the scaled group variance numerator. -/
def qA (card : ℕ) (sq : DNA → ℕ) : ℕ := 300 * (∑ a : DNA, card * sq a)

/-- `B = 29 L card^2 + 300 * sum_a sum_a^2`. -/
def qB (L card : ℕ) (sm : DNA → ℕ) : ℕ := 29 * L * card ^ 2 + 300 * (∑ a : DNA, sm a ^ 2)

/-- The saturated difference `D = A - B`. -/
def qD (card L : ℕ) (sm sq : DNA → ℕ) : ℕ := qA card sq - qB L card sm

/-- The word left-hand side `lhs = D^2 n`. -/
def qLHS (n card L : ℕ) (sm sq : DNA → ℕ) : ℕ := qD card L sm sq ^ 2 * n

/-- The word right-hand side `rhs = ((card^2)^2 * 90000) * T` (the program form
`den * T` with `den = (300 card^2)^2`). -/
def qRHS (L u card : ℕ) : ℕ := (((card * card) * (card * card)) * 90000) * qT L u

/-- Word-size bounds on the nine table words of one group: the cardinality,
the four letter sums and the four squared letter sums, together with the
product bound the `card * sqs` sum needs. -/
structure QGroupWords (n L : ℕ) (card : ℕ) (sm sq : DNA → ℕ) : Prop where
  hcard : card ≤ Pw n L
  hsm : ∀ a, sm a ≤ Pw n L
  hsq : ∀ a, sq a ≤ Pw n L ^ 2
  hA : card * (∑ a : DNA, sq a) ≤ Pw n L ^ 3

/-- A four-term sum over `DNA = Fin 4` in the left-associated form used by the
program. -/
theorem sum4_eq (f : DNA → ℕ) : (∑ a : DNA, f a) = ((f 0 + f 1) + f 2) + f 3 := by
  have h : (Finset.univ : Finset DNA) = {0, 1, 2, 3} := by decide
  rw [h]
  show f 0 + (f 1 + (f 2 + (f 3 + 0))) = ((f 0 + f 1) + f 2) + f 3
  ring

/-! ## 4. One group as a single `Runs` -/

set_option maxHeartbeats 800000 in
/-- One group of the `(Q)` loop as a single `Runs` of the flat
52-instruction block `qBody`, with exact cost `105 = 2*52+1`.  The nine table
words at `p .. p+8` are `card`, `sm a`, `sq a`; the body leaves `rPtr = p+9`,
the passing count increased by the word `(Q)` bit
`1 - (if rhs < lhs then 1 else 0)` and `rRem` decremented. -/
theorem qBody_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (p card count rem : ℕ) (sm sq : DNA → ℕ)
    (hPtr : regVal s rPtr = p) (hOne : regVal s rOne = 1)
    (hLr : regVal s rL = L) (hN : regVal s rN = n)
    (hT : regVal s rT = qT L u) (hT4 : qT L u ≤ Pw n L ^ 4)
    (hCount : regVal s rCount = count) (hRem : regVal s rRem = rem)
    (hcountB : count ≤ Pw n L ^ 2) (hremB : rem ≤ Pw n L ^ 2)
    (hM0 : s.mem (encode (width n L) p) = encode (width n L) card)
    (hM1 : ∀ a : DNA, s.mem (encode (width n L) (p + 1 + a.val)) = encode (width n L) (sm a))
    (hM5 : ∀ a : DNA, s.mem (encode (width n L) (p + 5 + a.val)) = encode (width n L) (sq a))
    (hpw : p + 9 < 2 ^ (width n L))
    (gw : QGroupWords n L card sm sq) :
    ∃ t, Runs (block qBody) s t 105 ∧
      regVal t rPtr = p + 9 ∧
      regVal t rCount = count + (1 - (if qRHS L u card < qLHS n card L sm sq then 1 else 0)) ∧
      regVal t rRem = rem - 1 ∧
      regVal t rOne = 1 ∧ regVal t rL = L ∧ regVal t rN = n ∧ regVal t rT = qT L u := by
  have hPw2w : Pw n L < 2 ^ (width n L) := by
    have h := hf.hlt 1 (by norm_num); simpa using h
  have hPw22w : Pw n L ^ 2 < 2 ^ (width n L) := hf.hlt 2 (by norm_num)
  have h300 : 300 ≤ Pw n L := hf.const_le 300 (by norm_num)
  have hcard2w : card < 2 ^ (width n L) := lt_of_le_of_lt gw.hcard hPw2w
  have hsm2w : ∀ a, sm a < 2 ^ (width n L) := fun a => lt_of_le_of_lt (gw.hsm a) hPw2w
  have hsq2w : ∀ a, sq a < 2 ^ (width n L) := fun a => lt_of_le_of_lt (gw.hsq a) hPw22w
  -- segment 1: the five loads of the group cardinality and letter sums
  obtain ⟨s1, hR1, h1c, h1s0, h1s1, h1s2, h1s3, h1ptr, ha1⟩ :=
    qSeg1a_runs s p card (sm 0) (sm 1) (sm 2) (sm 3) hPtr hOne
      (by simpa using hM0)
      (by simpa using hM1 0) (by simpa using hM1 1)
      (by simpa using hM1 2) (by simpa using hM1 3)
      (by omega) hcard2w (hsm2w 0) (hsm2w 1) (hsm2w 2) (hsm2w 3)
  have e1 : s1 = execBlock qSeg1a s := Runs.det hR1 (block_runs qSeg1a s)
  have hm1 : s1.mem = s.mem := by
    rw [e1]; exact mem_execBlock_of_all qSeg1a s (by decide)
  have h1one : regVal s1 rOne = 1 := (ha1 rOne (by decide)).trans hOne
  -- segment 2: the four squared letter sums
  obtain ⟨s2, hR2, h2q0, h2q1, h2q2, h2q3, h2ptr, ha2⟩ :=
    qSeg1b_runs s1 (p + 5) (sq 0) (sq 1) (sq 2) (sq 3) h1ptr h1one
      (by rw [hm1]; simpa using hM5 0) (by rw [hm1]; simpa using hM5 1)
      (by rw [hm1]; simpa using hM5 2) (by rw [hm1]; simpa using hM5 3)
      (by omega) (hsq2w 0) (hsq2w 1) (hsq2w 2) (hsq2w 3)
  have e2 : s2 = execBlock qSeg1b s1 := Runs.det hR2 (block_runs qSeg1b s1)
  have hm2 : s2.mem = s.mem := by
    rw [e2]; exact (mem_execBlock_of_all qSeg1b s1 (by decide)).trans hm1
  -- segment 3: X = sum_a sum_a^2
  have h2s0 : regVal s2 rS0 = sm 0 := (ha2 rS0 (by decide)).trans h1s0
  have h2s1 : regVal s2 rS1 = sm 1 := (ha2 rS1 (by decide)).trans h1s1
  have h2s2 : regVal s2 rS2 = sm 2 := (ha2 rS2 (by decide)).trans h1s2
  have h2s3 : regVal s2 rS3 = sm 3 := (ha2 rS3 (by decide)).trans h1s3
  obtain ⟨s3, hR3, h3X, ha3⟩ :=
    qSeg2a_runs s2 hf (sm 0) (sm 1) (sm 2) (sm 3) h2s0 h2s1 h2s2 h2s3
      (gw.hsm 0) (gw.hsm 1) (gw.hsm 2) (gw.hsm 3)
  have e3 : s3 = execBlock qSeg2a s2 := Runs.det hR3 (block_runs qSeg2a s2)
  have hm3 : s3.mem = s.mem := by
    rw [e3]; exact (mem_execBlock_of_all qSeg2a s2 (by decide)).trans hm2
  -- segment 4: X = 300 * X
  obtain ⟨s4, hR4, h4X, h4T2⟩ :=
    qSeg2b_runs s3 hf _ h3X (hf.sum4Le3 (gw.hsm 0) (gw.hsm 1) (gw.hsm 2) (gw.hsm 3))
  have e4 : s4 = execBlock qSeg2b s3 := Runs.det hR4 (block_runs qSeg2b s3)
  have hm4 : s4.mem = s.mem := by
    rw [e4]; exact (mem_execBlock_of_all qSeg2b s3 (by decide)).trans hm3
  have ha4 : AgreeExcept s3 s4 [rX, rT2] := fun rr hr =>
    AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hR4 (qSeg2b_preserves hr)
  -- segment 5: A = sum_a card * sqs_a
  have h4card : regVal s4 rCard = card :=
    ((agree_trans ha2 (agree_trans ha3 ha4)) rCard (by decide)).trans h1c
  have h4q0 : regVal s4 rQ0 = sq 0 := ((agree_trans ha3 ha4) rQ0 (by decide)).trans h2q0
  have h4q1 : regVal s4 rQ1 = sq 1 := ((agree_trans ha3 ha4) rQ1 (by decide)).trans h2q1
  have h4q2 : regVal s4 rQ2 = sq 2 := ((agree_trans ha3 ha4) rQ2 (by decide)).trans h2q2
  have h4q3 : regVal s4 rQ3 = sq 3 := ((agree_trans ha3 ha4) rQ3 (by decide)).trans h2q3
  obtain ⟨s5, hR5, h5A, ha5⟩ :=
    qSeg3a_runs s4 hf card (sq 0) (sq 1) (sq 2) (sq 3) h4card h4q0 h4q1 h4q2 h4q3
      gw.hcard (gw.hsq 0) (gw.hsq 1) (gw.hsq 2) (gw.hsq 3)
  have e5 : s5 = execBlock qSeg3a s4 := Runs.det hR5 (block_runs qSeg3a s4)
  have hm5 : s5.mem = s.mem := by
    rw [e5]; exact (mem_execBlock_of_all qSeg3a s4 (by decide)).trans hm4
  -- segment 6: A = 300 * A
  have hAv : (((card * sq 0 + card * sq 1) + card * sq 2) + card * sq 3) =
      card * (∑ a : DNA, sq a) := by
    rw [sum4_eq]
    ring
  have bA5 : (((card * sq 0 + card * sq 1) + card * sq 2) + card * sq 3) ≤ Pw n L ^ 4 := by
    rw [hAv]
    calc card * (∑ a : DNA, sq a) ≤ Pw n L ^ 3 := gw.hA
      _ ≤ Pw n L ^ 4 := Nat.pow_le_pow_right hf.hPpos (by norm_num)
  obtain ⟨s6, hR6, h6A, h6T2⟩ := qSeg3b_runs s5 hf _ h5A bA5
  have e6 : s6 = execBlock qSeg3b s5 := Runs.det hR6 (block_runs qSeg3b s5)
  have hm6 : s6.mem = s.mem := by
    rw [e6]; exact (mem_execBlock_of_all qSeg3b s5 (by decide)).trans hm5
  have ha6 : AgreeExcept s5 s6 [rA, rT2] := fun rr hr =>
    AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hR6 (qSeg3b_preserves hr)
  -- segment 7: the denominator, the saturated difference and `lhs`
  have h6card : regVal s6 rCard = card :=
    ((agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 ha6))))
      rCard (by decide)).trans h1c
  have h6L : regVal s6 rL = L :=
    ((agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 ha6)))))
      rL (by decide)).trans hLr
  have h6N : regVal s6 rN = n :=
    ((agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 ha6)))))
      rN (by decide)).trans hN
  have h6X : regVal s6 rX = 300 * (((sm 0 * sm 0 + sm 1 * sm 1) + sm 2 * sm 2) + sm 3 * sm 3) :=
    ((agree_trans ha5 ha6) rX (by decide)).trans h4X
  have bX4 : 300 * (((sm 0 * sm 0 + sm 1 * sm 1) + sm 2 * sm 2) + sm 3 * sm 3) ≤ Pw n L ^ 4 := by
    calc 300 * (((sm 0 * sm 0 + sm 1 * sm 1) + sm 2 * sm 2) + sm 3 * sm 3)
        ≤ 300 * Pw n L ^ 3 :=
          Nat.mul_le_mul_left 300 (hf.sum4Le3 (gw.hsm 0) (gw.hsm 1) (gw.hsm 2) (gw.hsm 3))
      _ ≤ Pw n L * Pw n L ^ 3 := Nat.mul_le_mul_right _ h300
      _ = Pw n L ^ 4 := by ring
  have hAq : 300 * (((card * sq 0 + card * sq 1) + card * sq 2) + card * sq 3) =
      qA card sq := by
    rw [hAv, Finset.mul_sum]
    rfl
  have bAq : qA card sq ≤ Pw n L ^ 4 := by
    rw [← hAq, hAv]
    calc 300 * (card * (∑ a : DNA, sq a)) ≤ Pw n L * Pw n L ^ 3 :=
          Nat.mul_le_mul h300 gw.hA
      _ = Pw n L ^ 4 := by ring
  have bA6 : 300 * (((card * sq 0 + card * sq 1) + card * sq 2) + card * sq 3) ≤ Pw n L ^ 4 := by
    rw [hAq]
    exact bAq
  obtain ⟨s7, hR7, h7c2, h7B, h7D, h7LHS, ha7⟩ :=
    qSeg4_runs s6 hf card L _ _ n h6card h6L h6X h6A h6N
      gw.hcard hf.hLP bX4 bA6 hf.hnP
  have e7 : s7 = execBlock qSeg4 s6 := Runs.det hR7 (block_runs qSeg4 s6)
  have hm7 : s7.mem = s.mem := by
    rw [e7]; exact (mem_execBlock_of_all qSeg4 s6 (by decide)).trans hm6
  -- segment 8: the exact comparison and the count
  have h7T : regVal s7 rT = qT L u :=
    ((agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 (agree_trans ha6 ha7)))))))
      rT (by decide) |>.trans hT
  have h7one : regVal s7 rOne = 1 :=
    ((agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 (agree_trans ha6 ha7)))))))
      rOne (by decide) |>.trans hOne
  have h7count : regVal s7 rCount = count :=
    ((agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 (agree_trans ha6 ha7)))))))
      rCount (by decide) |>.trans hCount
  have h7rem : regVal s7 rRem = rem :=
    ((agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4 (agree_trans ha5 (agree_trans ha6 ha7)))))))
      rRem (by decide) |>.trans hRem
  have h7lhs : regVal s7 rLHS = qLHS n card L sm sq := by
    have hXsum : (∑ a : DNA, sm a ^ 2) =
        ((sm 0 * sm 0 + sm 1 * sm 1) + sm 2 * sm 2) + sm 3 * sm 3 := by
      rw [sum4_eq]
      ring
    have h1 : 300 * (((card * sq 0 + card * sq 1) + card * sq 2) + card * sq 3) =
        qA card sq := by
      rw [hAv, Finset.mul_sum]
      rfl
    have h2 : (((card * card) * L) * 29 +
        300 * (((sm 0 * sm 0 + sm 1 * sm 1) + sm 2 * sm 2) + sm 3 * sm 3)) =
        qB L card sm := by
      rw [← hXsum]
      unfold qB
      ring
    rw [h7LHS, h1, h2]
    rw [qLHS, qD, pow_two]
  have hlhsB : qLHS n card L sm sq ≤ Pw n L ^ 9 := by
    unfold qLHS qD
    calc (qA card sq - qB L card sm) ^ 2 * n ≤ (Pw n L ^ 4) ^ 2 * Pw n L :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_left ((Nat.sub_le (qA card sq) (qB L card sm)).trans bAq) 2) hf.hnP
      _ = Pw n L ^ 9 := by ring
  obtain ⟨s8, hR8, h8c4, h8den, h8rhs, h8bit, h8count, h8rem⟩ :=
    qSeg5_runs s7 hf (card * card) (qT L u) (qLHS n card L sm sq) count rem
      h7c2 h7T h7lhs h7one h7count h7rem (hf.sqPw gw.hcard) hT4 hlhsB hcountB hremB
  have e8 : s8 = execBlock qSeg5 s7 := Runs.det hR8 (block_runs qSeg5 s7)
  have ha8 : AgreeExcept s7 s8 [rC4, rT2, rDen, rRHS, rCount, rRem] := fun rr hr =>
    AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hR8 (qSeg5_preserves hr)
  -- the flat block runs the same instructions
  have hEq : s8 = execBlock qBody s := by
    rw [e8, e7, e6, e5, e4, e3, e2, e1]
    rw [qBody_eq_segments]
    repeat rw [execBlock_append]
  have hflat : Runs (block qBody) s s8 105 := by
    have h := hEq.symm ▸ block_runs qBody s
    rwa [qBody_length, show 2 * 52 + 1 = 105 from rfl] at h
  -- the persistent registers
  have hA8 := agree_trans ha1 (agree_trans ha2 (agree_trans ha3 (agree_trans ha4
    (agree_trans ha5 (agree_trans ha6 (agree_trans ha7 ha8))))))
  refine ⟨s8, hflat, ?_, ?_, h8rem, ?_, ?_, ?_, ?_⟩
  · exact (((agree_trans ha3 (agree_trans ha4 (agree_trans ha5 (agree_trans ha6 (agree_trans ha7 ha8)))))
      rPtr (by decide)).trans h2ptr)
  · exact h8count
  · exact (hA8 rOne (by decide)).trans hOne
  · exact (hA8 rL (by decide)).trans hLr
  · exact (hA8 rN (by decide)).trans hN
  · exact (hA8 rT (by decide)).trans hT

/-! ## 5. The arithmetic bridge from the word comparison to `groupOK` -/

set_option maxHeartbeats 800000 in
/-- The word `(Q)` bit of one group equals the exact decision `groupOK`:
the saturated difference comparison decides the `Frac.leSqrt` test, and an
empty group (which has zero sums) always passes. -/
theorem groupBit_eq {L n u : ℕ} (hn : 0 < n) (r : Fin n → DNARead L) (j : Fin (GQ u)) :
    1 - (if qRHS L u (qGroup n (GQ u) j.val).card <
      qLHS n (qGroup n (GQ u) j.val).card L
        (fun a => groupLetterSum r (qGroup n (GQ u) j.val) a)
        (fun a => groupLetterSqSum r (qGroup n (GQ u) j.val) a) then 1 else 0) =
    (if groupOK hn u r j = true then 1 else 0) := by
  set g := qGroup n (GQ u) j.val with hg
  set card := g.card with hcard
  set sm : DNA → ℕ := fun a => groupLetterSum r g a with hsm
  set sq : DNA → ℕ := fun a => groupLetterSqSum r g a with hsq
  unfold groupOK
  by_cases hs : 0 < card
  · have hgc : 0 < g.card := by omega
    rw [dite_eq_left hgc]
    have hnum : (groupDiff r g hgc).num = (qA card sq : ℤ) - (qB L card sm : ℤ) := by
      unfold groupDiff qA qB
      rw [hcard, hsm, hsq]
      push_cast
      rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
      ring
    have hden : (groupDiff r g hgc).den = 300 * card ^ 2 := by
      unfold groupDiff
      rw [hcard]
    have htnum : (tauQSq L n u hn).num = (qT L u : ℤ) := by
      unfold tauQSq qT
      push_cast
      ring
    have htden : (tauQSq L n u hn).den = n := rfl
    have hleZero : (groupDiff r g hgc).leZero = true ↔ qA card sq ≤ qB L card sm := by
      unfold Frac.leZero
      rw [decide_eq_true_eq, hnum]
      constructor <;> intro h <;> omega
    have hsqLe : qB L card sm < qA card sq →
        ((groupDiff r g hgc).sqLe (tauQSq L n u hn) = true ↔
          qLHS n card L sm sq ≤ qRHS L u card) := by
      intro hBA
      unfold Frac.sqLe
      rw [decide_eq_true_eq, hnum, hden, htnum, htden]
      have hcoe : ∀ x : ℕ, (↑x : ℤ) = Int.ofNat x := fun x => rfl
      simp only [hcoe]
      have e1 : (Int.ofNat (qA card sq) - Int.ofNat (qB L card sm)) ^ 2 * Int.ofNat n =
          Int.ofNat ((qA card sq - qB L card sm) ^ 2 * n) := by
        rw [← hcoe (qA card sq), ← hcoe (qB L card sm), ← hcoe n,
          ← hcoe ((qA card sq - qB L card sm) ^ 2 * n), ← Nat.cast_sub (le_of_lt hBA)]
        push_cast
        ring
      have e2 : Int.ofNat (qT L u) * (Int.ofNat (300 * card ^ 2)) ^ 2 =
          Int.ofNat (qRHS L u card) := by
        have hr : qRHS L u card = card * card * (card * card) * 90000 * qT L u := rfl
        have h2' : qT L u * (300 * card ^ 2) ^ 2 =
            card * card * (card * card) * 90000 * qT L u := by ring
        rw [hr, ← h2', ← hcoe (qT L u), ← hcoe (300 * card ^ 2),
          ← hcoe (qT L u * (300 * card ^ 2) ^ 2), Nat.cast_mul, Nat.cast_pow]
        rfl
      rw [e1, e2]
      simp only [← hcoe]
      exact Int.ofNat_le
    have hleSqrt : (groupDiff r g hgc).leSqrt (tauQSq L n u hn) = true ↔
        qLHS n card L sm sq ≤ qRHS L u card := by
      rw [Frac.leSqrt, Bool.or_eq_true, hleZero]
      constructor
      · rintro (h | h)
        · rw [qLHS, qD, Nat.sub_eq_zero_of_le h]
          simp
        · by_cases hBA : qB L card sm < qA card sq
          · exact (hsqLe hBA).mp h
          · rw [qLHS, qD, Nat.sub_eq_zero_of_le (by omega)]
            simp
      · intro h
        by_cases hBA : qB L card sm < qA card sq
        · exact Or.inr ((hsqLe hBA).mpr h)
        · exact Or.inl (by omega)
    have hbit : (1 - (if qRHS L u card < qLHS n card L sm sq then 1 else 0)) =
        (if (groupDiff r g hgc).leSqrt (tauQSq L n u hn) = true then 1 else 0) := by
      by_cases h : qLHS n card L sm sq ≤ qRHS L u card
      · rw [ite_eq_right (by omega), ite_eq_left (hleSqrt.mpr h), Nat.sub_zero]
      · rw [ite_eq_left (by omega), ite_eq_right (fun hh => h (hleSqrt.mp hh)), Nat.sub_self]
    exact hbit
  · have hgc : ¬ 0 < g.card := by omega
    rw [dite_eq_right hgc]
    have hg0 : g = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsm0 : ∀ a, sm a = 0 := by
      intro a
      rw [hsm]
      simp [groupLetterSum, hg0]
    have hsq0 : ∀ a, sq a = 0 := by
      intro a
      rw [hsq]
      simp [groupLetterSqSum, hg0]
    have hA0 : qA card sq = 0 := by
      unfold qA
      simp [hcard, hsq0]
    have hB0 : qB L card sm = 0 := by
      unfold qB
      simp [hcard, hg0, hsm0]
    have hL0 : qLHS n card L sm sq = 0 := by
      unfold qLHS qD
      rw [hA0, hB0]
      simp
    rw [hL0, ite_eq_right (by omega), Nat.sub_zero, ite_eq_left rfl]

/-! ## 6. The group loop -/

/-- Splitting the passing count when one more group is decided: the filter over
`i < j+1` is the filter over `i < j` plus the group `j` itself. -/
theorem filter_count_succ {G : ℕ} (P : Fin G → Bool) (j : ℕ) (hj : j < G) :
    (Finset.univ.filter (fun i : Fin G => i.val < j + 1 ∧ P i = true)).card =
    (Finset.univ.filter (fun i : Fin G => i.val < j ∧ P i = true)).card +
      (if P ⟨j, hj⟩ = true then 1 else 0) := by
  have hset : Finset.univ.filter (fun i : Fin G => i.val < j + 1 ∧ P i = true) =
      if P ⟨j, hj⟩ = true then
        insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin G => i.val < j ∧ P i = true))
      else Finset.univ.filter (fun i : Fin G => i.val < j ∧ P i = true) := by
    by_cases h : P ⟨j, hj⟩ = true
    · rw [ite_eq_left h]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
        · exact Or.inr ⟨h', hp⟩
        · exact Or.inl (Fin.ext h')
      · rintro (h' | ⟨hlt, hp⟩)
        · subst h'
          exact ⟨by simp, h⟩
        · exact ⟨by omega, hp⟩
    · rw [ite_eq_right h]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | h'
        · exact ⟨h', hp⟩
        · exact absurd (Fin.ext (show i.val = (⟨j, hj⟩ : Fin G).val from h') ▸ hp) h
      · rintro ⟨hlt, hp⟩
        exact ⟨by omega, hp⟩
  rw [hset]
  by_cases h : P ⟨j, hj⟩ = true
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem]
    simp
  · rw [ite_eq_right h, ite_eq_right h, Nat.add_zero]

/-- The nine table words of group `j` satisfy the word bounds of
`QGroupWords`: the cardinality is at most `n`, the letter sums at most `nL`,
the squared letter sums at most `nL^2`, and the scaled variance sum fits one
`Pw^3`. -/
theorem qGroupWords {n L u : ℕ} (hf : QFits n L u) (r : Fin n → DNARead L) (j : Fin (GQ u)) :
    QGroupWords n L (qGroup n (GQ u) j.val).card
      (fun a => groupLetterSum r (qGroup n (GQ u) j.val) a)
      (fun a => groupLetterSqSum r (qGroup n (GQ u) j.val) a) := by
  have hcardn : (qGroup n (GQ u) j.val).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcard : (qGroup n (GQ u) j.val).card ≤ Pw n L := hcardn.trans hf.hnP
  have hcL : (qGroup n (GQ u) j.val).card * L ≤ Pw n L :=
    (Nat.mul_le_mul hcardn le_rfl).trans hf.hNLP
  refine ⟨hcard, ?_, ?_, ?_⟩
  · intro a
    exact (groupLetterSum_le r _ a).trans hcL
  · intro a
    calc groupLetterSqSum r (qGroup n (GQ u) j.val) a
        ≤ (qGroup n (GQ u) j.val).card * L * L := groupLetterSqSum_le r _ a
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul hcL hf.hLP
      _ = Pw n L ^ 2 := by ring
  · have hsum : (∑ a : DNA, groupLetterSqSum r (qGroup n (GQ u) j.val) a) ≤
        4 * ((qGroup n (GQ u) j.val).card * L * L) := by
      calc (∑ a : DNA, groupLetterSqSum r (qGroup n (GQ u) j.val) a)
          ≤ ∑ _a : DNA, (qGroup n (GQ u) j.val).card * L * L :=
            Finset.sum_le_sum (fun a _ => groupLetterSqSum_le r _ a)
        _ = 4 * ((qGroup n (GQ u) j.val).card * L * L) := by
            simp [Finset.sum_const, Finset.card_univ]
    have hsq2 : (qGroup n (GQ u) j.val).card * L * ((qGroup n (GQ u) j.val).card * L) ≤
        Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul hcL hcL
    calc (qGroup n (GQ u) j.val).card *
          (∑ a : DNA, groupLetterSqSum r (qGroup n (GQ u) j.val) a)
        ≤ (qGroup n (GQ u) j.val).card * (4 * ((qGroup n (GQ u) j.val).card * L * L)) :=
          Nat.mul_le_mul_left _ hsum
      _ = 4 * ((qGroup n (GQ u) j.val).card * L * ((qGroup n (GQ u) j.val).card * L)) := by ring
      _ ≤ 4 * Pw n L ^ 2 := Nat.mul_le_mul_left 4 hsq2
      _ ≤ Pw n L * Pw n L ^ 2 := Nat.mul_le_mul_right _ (hf.const_le 4 (by norm_num))
      _ = Pw n L ^ 3 := by ring

/-- `G_Q = 6u+25` fits in a squared word. -/
theorem GQ_le_pw2 {n L u : ℕ} (hf : QFits n L u) : GQ u ≤ Pw n L ^ 2 := by
  have h7 : 7 ≤ Pw n L := hf.const_le 7 (by norm_num)
  have hu : 6 * u ≤ 6 * Pw n L := Nat.mul_le_mul_left 6 hf.huP
  calc GQ u = 6 * u + 25 := rfl
    _ ≤ 6 * Pw n L + 25 := Nat.add_le_add_right hu 25
    _ ≤ 7 * Pw n L := by
        have : 25 ≤ Pw n L := hf.const_le 25 (by norm_num)
        nlinarith
    _ ≤ Pw n L * Pw n L := Nat.mul_le_mul h7 le_rfl
    _ = Pw n L ^ 2 := by ring

/-- The loop invariant: `j` groups are done, `rem = G_Q - j`, the table
pointer is `base + 9j`, and the passing count is the number of passing groups
among the first `j`. -/
structure QLoopInv {w : ℕ} (s : State w) (n L u base : ℕ) (r : Fin n → DNARead L)
    (hn : 0 < n) (j count : ℕ) : Prop where
  hN : regVal s rN = n
  hL : regVal s rL = L
  hOne : regVal s rOne = 1
  hT : regVal s rT = qT L u
  hHalf : regVal s rHalf = 3 * u + 13
  hPtr : regVal s rPtr = base + 9 * j
  hRem : regVal s rRem = GQ u - j
  hCount : regVal s rCount = count
  hcountB : count ≤ Pw n L ^ 2
  hcountEq : count =
    (Finset.univ.filter (fun i : Fin (GQ u) => i.val < j ∧ groupOK hn u r i = true)).card
  htab : QTabMem s base n L u r
  hj : j ≤ GQ u

set_option maxHeartbeats 800000 in
/-- The loop over the `G_Q` groups: from the invariant at `j` it runs
`G_Q - j` groups, costing `106` per group plus the final test, and leaves
the passing count over the whole group family. -/
theorem qLoop_runs {n L u base : ℕ} (s : State (width n L)) (r : Fin n → DNARead L)
    (hf : QFits n L u) (hn : 0 < n) (hbase : base + 9 * GQ u < 2 ^ width n L)
    (hT4 : qT L u ≤ Pw n L ^ 4)
    (j count : ℕ) (inv : QLoopInv s n L u base r hn j count) :
    ∃ t K, Runs qLoop s t K ∧ K = 106 * (GQ u - j) + 1 ∧
      regVal t rCount =
        (Finset.univ.filter (fun i : Fin (GQ u) => groupOK hn u r i = true)).card ∧
      regVal t rRem = 0 ∧ regVal t rPtr = base + 9 * GQ u ∧
      regVal t rOne = 1 ∧ regVal t rHalf = 3 * u + 13 ∧ regVal t rN = n ∧
      regVal t rL = L ∧ regVal t rT = qT L u := by
  have hG2 : GQ u ≤ Pw n L ^ 2 := GQ_le_pw2 hf
  have aux : ∀ k, ∀ (st : State (width n L)) (jj cc : ℕ), jj + k = GQ u →
      QLoopInv st n L u base r hn jj cc →
      ∃ t K, Runs qLoop st t K ∧ K = 106 * k + 1 ∧
        regVal t rCount =
          (Finset.univ.filter (fun i : Fin (GQ u) => groupOK hn u r i = true)).card ∧
        regVal t rRem = 0 ∧ regVal t rPtr = base + 9 * GQ u ∧
        regVal t rOne = 1 ∧ regVal t rHalf = 3 * u + 13 ∧ regVal t rN = n ∧
        regVal t rL = L ∧ regVal t rT = qT L u := by
    intro k
    induction k with
    | zero =>
        intro st jj cc hjk inv
        have hjG : jj = GQ u := by omega
        have hrem0 : regVal st rRem = 0 := by rw [inv.hRem, hjG]; omega
        refine ⟨st, 1, Runs.done hrem0, by omega, ?_, hrem0, ?_, inv.hOne, inv.hHalf,
          inv.hN, inv.hL, inv.hT⟩
        · rw [inv.hCount, inv.hcountEq, hjG]
          congr 1
          apply Finset.filter_congr
          intro i _
          simp [i.isLt]
        · rw [inv.hPtr, hjG]
    | succ k ih =>
        intro st jj cc hjk inv
        have hjlt : jj < GQ u := by omega
        obtain ⟨invN, invL, invOne, invT, invHalf, invPtr, invRem, invCount, invCountB,
          invCountEq, invTab, invj⟩ := inv
        have hremB : GQ u - jj ≤ Pw n L ^ 2 := (Nat.sub_le _ _).trans hG2
        have hpw : base + 9 * jj + 9 < 2 ^ width n L := by omega
        obtain ⟨t, hbody, hptr, hcount, hrem, hone, hLt, hNt, hTt⟩ :=
          qBody_runs (s := st) (hf := hf) (p := base + 9 * jj)
            (card := (qGroup n (GQ u) jj).card) (count := cc) (rem := GQ u - jj)
            (sm := fun a => groupLetterSum r (qGroup n (GQ u) jj) a)
            (sq := fun a => groupLetterSqSum r (qGroup n (GQ u) jj) a)
            invPtr invOne invL invN invT hT4 invCount invRem invCountB hremB
            (by simpa using invTab.card ⟨jj, hjlt⟩)
            (fun a => by simpa using invTab.sum ⟨jj, hjlt⟩ a)
            (fun a => by simpa using invTab.sq ⟨jj, hjlt⟩ a)
            hpw (qGroupWords hf r ⟨jj, hjlt⟩)
        have hmemt : t.mem = st.mem := Runs.mem_eq hbody (memSafeCode_block (by decide))
        have hbit : (1 - (if qRHS L u (qGroup n (GQ u) jj).card <
            qLHS n (qGroup n (GQ u) jj).card L
              (fun a => groupLetterSum r (qGroup n (GQ u) jj) a)
              (fun a => groupLetterSqSum r (qGroup n (GQ u) jj) a) then 1 else 0)) =
            (if groupOK hn u r ⟨jj, hjlt⟩ = true then 1 else 0) :=
          groupBit_eq hn r ⟨jj, hjlt⟩
        have hcount' : cc + (1 - (if qRHS L u (qGroup n (GQ u) jj).card <
            qLHS n (qGroup n (GQ u) jj).card L
              (fun a => groupLetterSum r (qGroup n (GQ u) jj) a)
              (fun a => groupLetterSqSum r (qGroup n (GQ u) jj) a) then 1 else 0)) =
            (Finset.univ.filter (fun i : Fin (GQ u) => i.val < jj + 1 ∧
              groupOK hn u r i = true)).card := by
          rw [hbit, filter_count_succ (fun i => groupOK hn u r i) jj hjlt, invCountEq]
        have htabt : QTabMem t base n L u r := fun i => by rw [hmemt]; exact invTab i
        have hhalf : regVal t rHalf = regVal st rHalf :=
          AssemblyP1.Noisy5BLGuardRAM.regVal_of_preserves hbody (preserves_of_dests (by decide))
        have hinv : QLoopInv t n L u base r hn (jj + 1)
            (cc + (1 - (if qRHS L u (qGroup n (GQ u) jj).card <
              qLHS n (qGroup n (GQ u) jj).card L
                (fun a => groupLetterSum r (qGroup n (GQ u) jj) a)
                (fun a => groupLetterSqSum r (qGroup n (GQ u) jj) a) then 1 else 0))) := by
          refine ⟨hNt, hLt, hone, hTt, ?_, ?_, ?_, hcount, ?_, hcount', htabt, by omega⟩
          · rw [hhalf]
            exact invHalf
          · rw [hptr]
            ring
          · rw [hrem]
            omega
          · rw [hcount']
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (GQ u)) |>.trans hG2
        have hne : regVal st rRem ≠ 0 := by rw [invRem]; omega
        obtain ⟨t', K', hrest, hK', hcountF, hremF, hptrF, honeF, hhalfF, hNF, hLF, hTF⟩ :=
          ih t (jj + 1) _ (by omega) hinv
        refine ⟨t', 1 + 105 + K', Runs.more hne hbody hrest, ?_, hcountF, hremF, hptrF,
          honeF, hhalfF, hNF, hLF, hTF⟩
        rw [hK']
        ring
  have hj : j ≤ GQ u := inv.hj
  exact aux (GQ u - j) s j count (by omega) inv

/-! ## 7. The final median comparison -/

/-- `G_Q/2 + 1 = 3u + 13`. -/
theorem half_eq (u : ℕ) : GQ u / 2 + 1 = 3 * u + 13 := by
  unfold GQ
  omega

/-- The final block: `OK = 1 - (count < half) = (half <= count)`. -/
theorem qFin_runs {n L u : ℕ} (s : State (width n L)) (hf : QFits n L u)
    (count : ℕ) (hCount : regVal s rCount = count) (hOne : regVal s rOne = 1)
    (hHalf : regVal s rHalf = 3 * u + 13) :
    ∃ t, Runs (block qFin) s t 5 ∧
      regVal t rOK = (if 3 * u + 13 ≤ count then 1 else 0) := by
  let a0 := (Instr.bin .lt rT2 rCount rHalf).exec s
  let a1 := (Instr.bin .sub rOK rOne rT2).exec a0
  have hbody : Runs (block qFin) s a1 5 := by
    have h := block_runs qFin s
    have he : execBlock qFin s = a1 := rfl
    rw [he] at h
    rwa [qFin_length] at h
  have p0 : regVal a0 rT2 = (if count < 3 * u + 13 then 1 else 0) :=
    bin_lt_val s rT2 rCount rHalf count (3 * u + 13) hCount hHalf hf.hw1
  have p0one : regVal a0 rOne = 1 := by simpa [a0, Instr.exec, at_put_other] using hOne
  have p1 : regVal a1 rOK = 1 - (if count < 3 * u + 13 then 1 else 0) :=
    bin_sub_val a0 rOK rOne rT2 1 _ p0one p0
  refine ⟨a1, hbody, ?_⟩
  rw [p1]
  by_cases h : count < 3 * u + 13
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega), Nat.sub_zero]

/-! ## 8. The assembled `(Q)` stage -/

/-- The assembled `(Q)` program: the prelude, the group loop and the median
comparison (the same instruction sequence as `qCode` of
`AssemblyP1/Noisy5BLGuardRAM5`, with the prelude kept as the nested
`qPreCode` whose `Runs` derivation is proved). -/
def qCode6 : Code := .seq qPreCode (.seq qLoop (block qFin))

set_option maxHeartbeats 800000 in
/-- The `(Q)` stage: the prelude, the `G_Q`-group loop and the median
comparison, with exact cost `636u + 2703` (at most `3339 * (n*L)` under the
gate) and output bit `qConjOK`. -/
theorem qCode_runs {n L u base : ℕ} (s : State (width n L)) (r : Fin n → DNARead L)
    (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hU : regVal s rU = u)
    (hBase : regVal s rBase = base) (hbase : base + 9 * GQ u < 2 ^ width n L)
    (htab : QTabMem s base n L u r) :
    ∃ t K, Runs qCode6 s t K ∧
      regVal t rOK = (if qConjOK hn u r then 1 else 0) ∧
      K = 636 * u + 2703 ∧ K ≤ 3339 * (n * L) := by
  have hf : QFits n L u := qFits_of_gate hgate hL hu
  obtain ⟨hW, _, hnP, hLP, hNLP, huP, h35⟩ := gate_facts hgate hL hu
  -- the threshold numerator fits
  have hT4 : qT L u ≤ Pw n L ^ 4 := by
    have hg : 10 ^ 7 * L * (u + ceilLog2 L + 3) ≤ n := (gate_eq_true_iff L u n).mp hgate
    have hLu : L * (u + 2) ≤ n := by
      calc L * (u + 2) ≤ L * (u + ceilLog2 L + 3) := Nat.mul_le_mul_left L (by omega)
        _ ≤ 10 ^ 7 * (L * (u + ceilLog2 L + 3)) :=
            Nat.le_mul_of_pos_left (L * (u + ceilLog2 L + 3)) (by norm_num : 0 < 10 ^ 7)
        _ = 10 ^ 7 * L * (u + ceilLog2 L + 3) := by ring
        _ ≤ n := hg
    have hLLu : L * (L * (u + 2)) ≤ Pw n L := by
      calc L * (L * (u + 2)) ≤ L * n := Nat.mul_le_mul_left L hLu
        _ = n * L := by ring
        _ ≤ Pw n L := hNLP
    unfold qT
    calc 49 * L ^ 2 * (u + 2) = 49 * (L * (L * (u + 2))) := by ring
      _ ≤ Pw n L * Pw n L := Nat.mul_le_mul (hf.const_le 49 (by norm_num)) hLLu
      _ = Pw n L ^ 2 := by ring
      _ ≤ Pw n L ^ 4 := Nat.pow_le_pow_right hf.hPpos (by norm_num)
  obtain ⟨t1, hpre, inv⟩ := qPre_runs s hf hN hLr hU hBase
  have hms : memSafeCode qPreCode := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact memSafeCode_block (by decide)
  have hmem1 : t1.mem = s.mem := Runs.mem_eq hpre hms
  have htab1 : QTabMem t1 base n L u r := fun i => by rw [hmem1]; exact htab i
  -- the loop invariant at zero groups
  have hinv : QLoopInv t1 n L u base r hn 0 0 := by
    refine ⟨inv.hN, inv.hLr, inv.hOne, inv.hT, inv.hHalf, ?_, ?_, inv.hCount, ?_, ?_,
      htab1, ?_⟩
    · rw [inv.hPtr]
      rfl
    · rw [inv.hRem]
      rfl
    · exact Nat.zero_le _
    · have hempty : (Finset.univ.filter (fun i : Fin (GQ u) =>
          i.val < 0 ∧ groupOK hn u r i = true)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ h
        omega
      rw [hempty]
      simp
    · exact Nat.zero_le _
  obtain ⟨t2, K2, hloop, hK2, hcount2, hrem2, hptr2, hone2, hhalf2, hN2, hL2, hT2⟩ :=
    qLoop_runs t1 r hf hn hbase hT4 0 0 hinv
  have hcountB2 : (Finset.univ.filter (fun i : Fin (GQ u) => groupOK hn u r i = true)).card ≤
      Pw n L ^ 2 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin (GQ u)) |>.trans (GQ_le_pw2 hf)
  obtain ⟨t3, hfin, hOK⟩ := qFin_runs t2 hf _ hcount2 hone2 hhalf2
  refine ⟨t3, 1 + 45 + (1 + K2 + 5), Runs.seq hpre (Runs.seq hloop hfin), ?_, ?_, ?_⟩
  · rw [hOK]
    have hhalf : 3 * u + 13 = GQ u / 2 + 1 := (half_eq u).symm
    rw [hhalf]
    unfold qConjOK
    by_cases h : (GQ u / 2 + 1 ≤
        (Finset.univ.filter (fun j : Fin (GQ u) => groupOK hn u r j = true)).card)
    · rw [decide_eq_true_eq.mpr h, ite_eq_left h]
      rfl
    · rw [decide_eq_false h, ite_eq_right h]
      rfl
  · rw [hK2]
    unfold GQ
    omega
  · rw [hK2]
    have hu_n : u ≤ n := by
      calc u ≤ u + ceilLog2 L + 3 := by omega
        _ ≤ (10 ^ 7 * L) * (u + ceilLog2 L + 3) :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (by omega))
        _ = 10 ^ 7 * L * (u + ceilLog2 L + 3) := rfl
        _ ≤ n := (gate_eq_true_iff L u n).mp hgate
    have hu_nL : u ≤ n * L := by
      calc u = u * 1 := by ring
        _ ≤ u * L := Nat.mul_le_mul_left u (by omega)
        _ ≤ n * L := Nat.mul_le_mul_right L hu_n
    have hnL1 : 1 ≤ n * L := Nat.succ_le_of_lt (Nat.mul_pos hn (by omega))
    calc 1 + 45 + (1 + (106 * (GQ u - 0) + 1) + 5)
        = 636 * u + 2703 := by unfold GQ; omega
      _ ≤ 636 * (n * L) + 2703 := Nat.add_le_add_right (Nat.mul_le_mul_left 636 hu_nL) _
      _ ≤ 636 * (n * L) + 2703 * (n * L) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2703 hnL1) _
      _ = 3339 * (n * L) := by ring

set_option maxHeartbeats 800000 in
/-- The `(Q)` output bit is the `(Q)` predicate `Qconj` that `psiOK` uses
(`qConjOK_iff`). -/
theorem qCode_conj {n L u base : ℕ} (s : State (width n L)) (r : Fin n → DNARead L)
    (hgate : gate L u n = true) (hL : 2 ≤ L) (hu : 3 ≤ u) (hn : 0 < n)
    (hN : regVal s rN = n) (hLr : regVal s rL = L) (hU : regVal s rU = u)
    (hBase : regVal s rBase = base) (hbase : base + 9 * GQ u < 2 ^ width n L)
    (htab : QTabMem s base n L u r) :
    ∃ t K, Runs qCode6 s t K ∧ (regVal t rOK = 1 ↔ Qconj u r) ∧
      K = 636 * u + 2703 ∧ K ≤ 3339 * (n * L) := by
  obtain ⟨t, K, hrun, hOK, hK, hKle⟩ := qCode_runs s r hgate hL hu hn hN hLr hU hBase hbase htab
  refine ⟨t, K, hrun, ?_, hK, hKle⟩
  rw [hOK]
  constructor
  · intro h1
    have hq : qConjOK hn u r = true := by
      cases hb : qConjOK hn u r with
      | false => rw [hb] at h1; simp at h1
      | true => rfl
    exact (qConjOK_iff hn u r).mp hq
  · intro hc
    rw [(qConjOK_iff hn u r).mpr hc]
    rfl

end AssemblyP1.Noisy5BLGuardRAM6
