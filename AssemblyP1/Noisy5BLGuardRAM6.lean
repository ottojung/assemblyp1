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
  memSafe mem_execBlock_of_all regVal_execBlock_of_preserves preserves_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (execBlock_succ regVal_carry mov_val bin_div_val)
open AssemblyP1.Noisy5BLGuardRAM5
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanScoreWidth
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open scoped BigOperators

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

end AssemblyP1.Noisy5BLGuardRAM6
