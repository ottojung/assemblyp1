import AssemblyP1.Noisy5BLGuardRAM16

/-!
# The `56^(L-1)` exponentiation loop (#506 milestone 3, exactly
`epsilon = 1/20`, E43)

The guard bundle `GuardIn20W` carries `B2 = 2 * 56 ^ (L - 1)` as a parameter
and `SupIn` reads it from the low cell `2`.  This module computes it
in-program:

* `b2Loop_runs`: from `rKB = k`, `rAccB = a`, `rC56 = 56` and `rOne = 1`,
  the countdown loop runs `6 k + 1` steps and leaves `rKB = 0`,
  `rAccB = a * 56 ^ k`, `rC56 = 56`, `rOne = 1`, every other register
  unchanged and the memory untouched, provided every intermediate product
  fits a word;
* `b2Code_runs`: from `rL = L` (`1 <= L`) the program
  `b2Code = b2Setup; b2Loop; b2Store` runs in `6 L + 11` steps and stores
  `2 * 56 ^ (L - 1)` in the low cell `2`, preserving registers `0`, `1` and
  all memory outside cell `2`;
* `b2Code_runs_small`: the same under `L <= 17`, where the value fits a word
  because `2 * 56 ^ 16 < 2 ^ 128 <= 2 ^ width n L`.

No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`,
`opaque` or `extern` is used.
-/

set_option autoImplicit false

namespace AssemblyP1.Noisy5BLGuardRAM41

open CleanRAMMachine CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal at_put_same at_put_other)
open AssemblyP1.Noisy5BLGuardRAM2 (bin_mul_val bin_sub_val imm_val
  regVal_execBlock_of_preserves mem_execBlock_of_all)
open AssemblyP1.Noisy5BLGuardRAM4 (mov_val)
open AssemblyP1.Noisy5BLGuardRAM14 (rL)
open AssemblyP1.CleanRAMRegisterFrame (preservesInstr)
open AssemblyP1.Noisy5BLGuardRAM15 (memVal memVal_def memVal_store_same memVal_store_other
  lt_pow_width)

/-! ## 1. The program -/

/-- The loop counter (`k = L - 1` remaining multiplications). -/
abbrev rKB : Reg := 8

/-- The running product. -/
abbrev rAccB : Reg := 9

/-- The base `56`. -/
abbrev rC56 : Reg := 10

/-- The constant `1`. -/
abbrev rOne : Reg := 2

/-- The address register for the final store. -/
abbrev rAdr : Reg := 18

/-- `rOne := 1`, `rKB := L - 1`, `rC56 := 56`, `rAccB := 2`. -/
def b2Setup : List Instr :=
  [.imm rOne 1, .bin .sub rKB rL rOne, .imm rC56 56, .imm rAccB 2]

/-- One iteration: `rAccB := rAccB * 56`, `rKB := rKB - 1`. -/
def b2Body : List Instr := [.bin .mul rAccB rAccB rC56, .bin .sub rKB rKB rOne]

/-- The exponentiation loop. -/
def b2Loop : Code := .loop rKB (block b2Body)

/-- Store the result in the low cell `2`. -/
def b2Store : List Instr := [.imm rAdr 2, .store rAdr rAccB]

/-- The whole `B2` preprocessing: setup, exponentiation, store. -/
def b2Code : Code := .seq (block b2Setup) (.seq b2Loop (block b2Store))

theorem b2Setup_length : b2Setup.length = 4 := rfl

theorem b2Body_length : b2Body.length = 2 := rfl

theorem b2Store_length : b2Store.length = 2 := rfl

/-! ## 2. One loop iteration -/

/-- One iteration of the loop: with `k + 1` multiplications remaining and
the running product `a`, the block runs `5` steps, multiplies by `56`,
decrements the counter and touches nothing else. -/
theorem b2Body_runs {w : ℕ} (s : State w) (a k : ℕ)
    (hK : regVal s rKB = k + 1) (hAcc : regVal s rAccB = a)
    (hC : regVal s rC56 = 56) (hOne : regVal s rOne = 1)
    (hFit : a * 56 < 2 ^ w) :
    ∃ t, Runs (block b2Body) s t 5 ∧ regVal t rKB = k ∧
      regVal t rAccB = a * 56 ∧ regVal t rC56 = 56 ∧ regVal t rOne = 1 ∧
      (∀ r : Reg, r ∉ [rKB, rAccB] → regVal t r = regVal s r) ∧ t.mem = s.mem := by
  let s1 := (Instr.bin .mul rAccB rAccB rC56).exec s
  let s2 := (Instr.bin .sub rKB rKB rOne).exec s1
  have hrun : Runs (block b2Body) s s2 5 := by
    have h := block_runs b2Body s
    have he : execBlock b2Body s = s2 := rfl
    rw [he, b2Body_length] at h
    exact h
  have hAcc1 : regVal s1 rAccB = a * 56 := bin_mul_val s rAccB rAccB rC56 a 56 hAcc hC hFit
  have hK1 : regVal s1 rKB = k + 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s rKB (by decide)).trans hK
  have hOne1 : regVal s1 rOne = 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s rOne (by decide)).trans hOne
  have hC1 : regVal s1 rC56 = 56 :=
    (regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s rC56 (by decide)).trans hC
  have hK2 : regVal s2 rKB = k := by
    have h := bin_sub_val s1 rKB rKB rOne (k + 1) 1 hK1 hOne1
    show regVal s2 rKB = k
    rw [h]
    omega
  have hAcc2 : regVal s2 rAccB = a * 56 :=
    (regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB rOne] s1 rAccB (by decide)).trans hAcc1
  have hOne2 : regVal s2 rOne = 1 :=
    (regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB rOne] s1 rOne (by decide)).trans hOne1
  have hC2 : regVal s2 rC56 = 56 :=
    (regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB rOne] s1 rC56 (by decide)).trans hC1
  have hFr : ∀ r : Reg, r ∉ [rKB, rAccB] → regVal s2 r = regVal s r := by
    intro r hr
    have hr' : r ≠ rKB ∧ r ≠ rAccB := by
      simpa only [List.mem_cons, List.mem_nil_iff, or_false, not_or] using hr
    have h2 : regVal s2 r = regVal s1 r :=
      regVal_execBlock_of_preserves [Instr.bin .sub rKB rKB rOne] s1 r (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        exact hr'.1)
    have h1 : regVal s1 r = regVal s r :=
      regVal_execBlock_of_preserves [Instr.bin .mul rAccB rAccB rC56] s r (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        exact hr'.2)
    exact h2.trans h1
  have hMem : s2.mem = s.mem := mem_execBlock_of_all b2Body s (by decide)
  exact ⟨s2, hrun, hK2, hAcc2, hC2, hOne2, hFr, hMem⟩

/-! ## 3. The exponentiation loop -/

/-- **The exponentiation loop.**  From `rKB = k`, `rAccB = a`, `rC56 = 56`
and `rOne = 1`, the countdown loop runs `6 k + 1` steps and leaves
`rAccB = a * 56 ^ k`, `rKB = 0`, `rC56 = 56`, `rOne = 1`, every other
register unchanged and the memory untouched, provided every intermediate
product `a * 56 ^ i`, `i <= k`, fits a word. -/
theorem b2Loop_runs {w : ℕ} (s : State w) (a k : ℕ)
    (hK : regVal s rKB = k) (hAcc : regVal s rAccB = a)
    (hC : regVal s rC56 = 56) (hOne : regVal s rOne = 1)
    (hFit : ∀ i ≤ k, a * 56 ^ i < 2 ^ w) :
    ∃ t, Runs b2Loop s t (6 * k + 1) ∧ regVal t rKB = 0 ∧
      regVal t rAccB = a * 56 ^ k ∧ regVal t rC56 = 56 ∧ regVal t rOne = 1 ∧
      (∀ r : Reg, r ∉ [rKB, rAccB] → regVal t r = regVal s r) ∧ t.mem = s.mem := by
  induction k generalizing a s with
  | zero =>
      have h0 : regVal s rKB = 0 := by rw [hK]
      refine ⟨s, Runs.done h0, h0, ?_, hC, hOne, ?_, rfl⟩
      · rw [hAcc, pow_zero, Nat.mul_one]
      · intro r _; rfl
  | succ k ih =>
      have hFit1 : a * 56 < 2 ^ w := by
        have := hFit 1 (by omega)
        simpa using this
      obtain ⟨t1, hbody, hK1, hAcc1, hC1, hOne1, hFr1, hMem1⟩ :=
        b2Body_runs s a k hK hAcc hC hOne hFit1
      have hFit' : ∀ i ≤ k, a * 56 * 56 ^ i < 2 ^ w := by
        intro i hi
        have he : a * 56 * 56 ^ i = a * 56 ^ (i + 1) := by ring
        rw [he]
        exact hFit (i + 1) (by omega)
      have hne : regVal s rKB ≠ 0 := by rw [hK]; omega
      obtain ⟨t2, hrest, hK2, hAcc2, hC2, hOne2, hFr2, hMem2⟩ :=
        ih t1 (a * 56) hK1 hAcc1 hC1 hOne1 hFit'
      refine ⟨t2, ?_, hK2, ?_, hC2, hOne2, ?_,
        hMem2.trans hMem1⟩
      · have hc : 1 + 5 + (6 * k + 1) = 6 * (k + 1) + 1 := by ring
        exact hc ▸ Runs.more hne hbody hrest
      · rw [hAcc2, pow_succ']
        ring
      · intro r hr
        exact (hFr2 r hr).trans (hFr1 r hr)

/-! ## 4. The whole `B2` program -/

/-- **The `B2` preprocessing.**  From `rL = L` with `1 <= L`, `56 < 2 ^ w` and
the word fit `2 * 56 ^ (L - 1) < 2 ^ w`, `b2Code` runs in `6 L + 11` steps,
leaves `rAccB = 2 * 56 ^ (L - 1)`, stores that value in the low cell `2`,
preserves registers `0` and `1`, and changes no memory outside cell `2`. -/
theorem b2Code_runs {w : ℕ} (s : State w) (L : ℕ) (hL1 : 1 ≤ L)
    (hw : 56 < 2 ^ w)
    (hL : regVal s rL = L)
    (hFit : 2 * 56 ^ (L - 1) < 2 ^ w) :
    ∃ t, Runs b2Code s t (6 * L + 11) ∧
      regVal t rAccB = 2 * 56 ^ (L - 1) ∧
      memVal t 2 = 2 * 56 ^ (L - 1) ∧
      regVal t 0 = regVal s 0 ∧ regVal t 1 = regVal s 1 ∧
      (∀ x, x < 2 ^ w → x ≠ 2 → memVal t x = memVal s x) := by
  have h1w : 1 < 2 ^ w := by omega
  -- (A) the setup block
  let s1 := execBlock b2Setup s
  have hSetup : Runs (block b2Setup) s s1 9 := by
    have h := block_runs b2Setup s
    have he : execBlock b2Setup s = s1 := rfl
    rw [he, b2Setup_length] at h
    exact h
  have hMemA : s1.mem = s.mem := mem_execBlock_of_all b2Setup s (by decide)
  have hOne1 : regVal s1 rOne = 1 := by
    have htail : regVal s1 rOne =
        regVal (execBlock [Instr.bin .sub rKB rL rOne, Instr.imm rC56 56,
          Instr.imm rAccB 2] ((Instr.imm rOne 1).exec s)) rOne := rfl
    rw [htail, regVal_execBlock_of_preserves _ _ rOne (by decide)]
    exact imm_val s rOne 1 h1w
  have hK1 : regVal s1 rKB = L - 1 := by
    have hmid : regVal s1 rKB =
        regVal (execBlock [Instr.imm rC56 56, Instr.imm rAccB 2]
          ((Instr.bin .sub rKB rL rOne).exec (execBlock [Instr.imm rOne 1] s))) rKB := rfl
    rw [hmid, regVal_execBlock_of_preserves _ _ rKB (by decide)]
    have hL' : regVal (execBlock [Instr.imm rOne 1] s) rL = L :=
      (regVal_execBlock_of_preserves _ _ rL (by decide)).trans hL
    have hOne' : regVal (execBlock [Instr.imm rOne 1] s) rOne = 1 :=
      imm_val s rOne 1 h1w
    exact bin_sub_val _ rKB rL rOne L 1 hL' hOne'
  have hC1 : regVal s1 rC56 = 56 := by
    have htail : regVal s1 rC56 =
        regVal (execBlock [Instr.imm rAccB 2]
          ((Instr.imm rC56 56).exec (execBlock [Instr.imm rOne 1,
            Instr.bin .sub rKB rL rOne] s))) rC56 := rfl
    rw [htail, regVal_execBlock_of_preserves _ _ rC56 (by decide)]
    exact imm_val _ rC56 56 hw
  have hAcc1 : regVal s1 rAccB = 2 := by
    exact imm_val _ rAccB 2 (by omega)
  -- (B) the loop with `k = L - 1` and `a = 2`
  have hFitLoop : ∀ i ≤ L - 1, 2 * 56 ^ i < 2 ^ w := by
    intro i hi
    have hle : 56 ^ i ≤ 56 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 2 * 56 ^ i ≤ 2 * 56 ^ (L - 1) := Nat.mul_le_mul_left 2 hle
    omega
  obtain ⟨s2, hLoop, _hK2, hAcc2, _hC2, _hOne2, hFr2, hMem2⟩ :=
    b2Loop_runs s1 2 (L - 1) hK1 hAcc1 hC1 hOne1 hFitLoop
  -- (C) the final store
  let t0 := (Instr.imm rAdr 2).exec s2
  let s3 := (Instr.store rAdr rAccB).exec t0
  have hStore : Runs (block b2Store) s2 s3 5 := by
    have h := block_runs b2Store s2
    have he : execBlock b2Store s2 = s3 := rfl
    rw [he, b2Store_length] at h
    exact h
  have hAdr0 : regVal t0 rAdr = 2 := imm_val s2 rAdr 2 (by omega)
  have hAcc0 : regVal t0 rAccB = 2 * 56 ^ (L - 1) :=
    (regVal_execBlock_of_preserves [Instr.imm rAdr 2] s2 rAccB (by decide)).trans hAcc2
  have hMem3 : memVal s3 2 = 2 * 56 ^ (L - 1) :=
    memVal_store_same t0 rAdr rAccB 2 (2 * 56 ^ (L - 1)) hAdr0 hAcc0
  have hMem3out : ∀ x, x < 2 ^ w → x ≠ 2 → memVal s3 x = memVal s2 x := by
    intro x hx hx2
    have h := memVal_store_other t0 rAdr rAccB 2 (2 * 56 ^ (L - 1)) x hAdr0 hAcc0 hx2 hx
    rwa [show memVal t0 x = memVal s2 x from rfl] at h
  -- (D) the frame
  have hR0 : regVal s3 0 = regVal s 0 := by
    have h3 : regVal s3 0 = regVal s2 0 :=
      regVal_execBlock_of_preserves b2Store s2 0 (by decide)
    have h2 : regVal s2 0 = regVal s1 0 := hFr2 0 (by decide)
    have h1 : regVal s1 0 = regVal s 0 :=
      regVal_execBlock_of_preserves b2Setup s 0 (by decide)
    rw [h3, h2, h1]
  have hR1 : regVal s3 1 = regVal s 1 := by
    have h3 : regVal s3 1 = regVal s2 1 :=
      regVal_execBlock_of_preserves b2Store s2 1 (by decide)
    have h2 : regVal s2 1 = regVal s1 1 := hFr2 1 (by decide)
    have h1 : regVal s1 1 = regVal s 1 :=
      regVal_execBlock_of_preserves b2Setup s 1 (by decide)
    rw [h3, h2, h1]
  have hFrame : ∀ x, x < 2 ^ w → x ≠ 2 → memVal s3 x = memVal s x := by
    intro x hx hx2
    rw [hMem3out x hx hx2]
    have h2 : memVal s2 x = memVal s1 x := by
      show (s2.mem (encode w x)).val = (s1.mem (encode w x)).val
      rw [hMem2]
    have h1 : memVal s1 x = memVal s x := by
      show (s1.mem (encode w x)).val = (s.mem (encode w x)).val
      rw [hMemA]
    rw [h2, h1]
  have hAcc3 : regVal s3 rAccB = 2 * 56 ^ (L - 1) :=
    (regVal_execBlock_of_preserves [Instr.store rAdr rAccB] t0 rAccB (by decide)).trans hAcc0
  refine ⟨s3, ?_, hAcc3, hMem3, hR0, hR1, hFrame⟩
  have h0 := Runs.seq hSetup (Runs.seq hLoop hStore)
  have hc : 1 + 9 + (1 + (6 * (L - 1) + 1) + 5) = 6 * L + 11 := by omega
  exact hc ▸ h0

/-- **The `B2` preprocessing at the small-`L` branch.**  Under `L <= 17` the
value `2 * 56 ^ (L - 1)` fits a word (`2 * 56 ^ 16 < 2 ^ 128 <= 2 ^ width`),
so `b2Code_runs` applies at the concrete width. -/
theorem b2Code_runs_small {n L : ℕ} (hL2 : 2 ≤ L) (hL17 : L ≤ 17)
    (s : State (width n L)) (hL : regVal s rL = L) :
    ∃ t, Runs b2Code s t (6 * L + 11) ∧
      regVal t rAccB = 2 * 56 ^ (L - 1) ∧
      memVal t 2 = 2 * 56 ^ (L - 1) ∧
      regVal t 0 = regVal s 0 ∧ regVal t 1 = regVal s 1 ∧
      (∀ x, x < 2 ^ width n L → x ≠ 2 → memVal t x = memVal s x) := by
  have hFit128 : 2 * 56 ^ (L - 1) < 2 ^ 128 := by
    have hle : 56 ^ (L - 1) ≤ 56 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 * 56 ^ (L - 1) ≤ 2 * 56 ^ 16 := Nat.mul_le_mul_left 2 hle
    have h16 : 2 * 56 ^ 16 < 2 ^ 128 := by norm_num
    omega
  have hw128 : 56 < 2 ^ 128 := by norm_num
  exact b2Code_runs s L (by omega)
    (lt_of_lt_of_le hw128 (Nat.pow_le_pow_right (by norm_num) (AssemblyP1.Noisy5BLGuardRAM15.width_ge_128 n L)))
    hL (lt_pow_width (n := n) (L := L) hFit128)

end AssemblyP1.Noisy5BLGuardRAM41
