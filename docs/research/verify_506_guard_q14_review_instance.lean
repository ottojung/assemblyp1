import AssemblyP1.Noisy5BLGuardRAM4

/-!
# Kernel-checked instance for the q14 review (#506, E43)

Companion to `docs/research/lean-506-guard-q14-review-506.md`. It builds the
concrete state `instState` whose register file holds exactly the three inputs
`rN = n`, `rL = L`, `rU = u` (and zero elsewhere), and inhabits the
hypotheses of `gateCode_runs`

* `hn : 1 ≤ n`, `hL2 : 2 ≤ L`,
* `hN : regVal s rN = n`, `hL : regVal s rL = L`, `hU : regVal s rU = u`,

at two points, one with `gate L u n = true` (`n = 140000000`, `L = 2`,
`u = 3`) and one with `gate L u n = false` (`n = 100`, `L = 4`, `u = 1`),
so the hypotheses are not vacuous and both branches of the decision bit are
exercised. Each application yields a real `Runs gateCode s t K` with
`K = 10 * Nat.clog 2 L + 49` and `K ≤ 10 * (n * L) + 49`.

This file is not imported by the library; check it with
`lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM4

namespace Q14Instance

/-! ## 1. The concrete state -/

/-- The register file: the three inputs, zero elsewhere. -/
def regs (n L u : ℕ) : Reg → ℕ :=
  fun q =>
    if q = rN then n
    else if q = rL then L
    else if q = rU then u
    else 0

/-- A state whose registers are `regs`, with empty memory and bit tape. -/
def instState (w n L u : ℕ) : State w :=
  { regs := fun q => encode w (regs n L u q),
    mem := fun _ => encode w 0,
    bits := [] }

/-! ## 2. The word width leaves room for the inputs -/

/-- The input `n` fits in a word of the stage's width. -/
theorem n_lt_width (n L : ℕ) (hL : 1 ≤ L) : n < 2 ^ width n L := by
  have h := AssemblyP1.CleanScoreWidth.nL_le_word n L
  have hW : AssemblyP1.CleanScoreWidth.W n L ≤ width n L := by
    unfold AssemblyP1.CleanRAMArithmetic.width
    omega
  have h2 : 2 ^ AssemblyP1.CleanScoreWidth.W n L ≤ 2 ^ width n L :=
    Nat.pow_le_pow_right (by norm_num) hW
  have hnle : n ≤ n * L + L + 2 := by
    have : n ≤ n * L := Nat.le_mul_of_pos_right n (by omega)
    omega
  omega

/-! ## 3. The three hypothesis registers -/

theorem regVal_N {w n L u : ℕ} (h : n < 2 ^ w) :
    regVal (instState w n L u) rN = n := by
  show (encode w (regs n L u rN)).val = n
  rw [show regs n L u rN = n from by simp [regs]]
  exact encode_exact w n h

theorem regVal_L {w n L u : ℕ} (h : L < 2 ^ w) :
    regVal (instState w n L u) rL = L := by
  show (encode w (regs n L u rL)).val = L
  rw [show regs n L u rL = L from by
    simp only [regs, rN, rL]
    norm_num]
  exact encode_exact w L h

theorem regVal_U {w n L u : ℕ} (h : u < 2 ^ w) :
    regVal (instState w n L u) rU = u := by
  show (encode w (regs n L u rU)).val = u
  rw [show regs n L u rU = u from by
    simp only [regs, rN, rL, rU]
    norm_num]
  exact encode_exact w u h

/-! ## 4. The two instances -/

/-- `gate 2 3 140000000 = true`: the accepting branch. -/
theorem gate_instance_true :
    ∃ s : State (width 140000000 2), ∃ t K,
      Runs gateCode s t K ∧ regVal t rOK = 1 ∧
      K = 10 * Nat.clog 2 2 + 49 ∧ K ≤ 10 * (140000000 * 2) + 49 := by
  have hn : 1 ≤ 140000000 := by norm_num
  have hL2 : 2 ≤ 2 := by norm_num
  have hw : 140000000 < 2 ^ width 140000000 2 := n_lt_width 140000000 2 (by norm_num)
  have hN : regVal (instState (width 140000000 2) 140000000 2 3) rN = 140000000 :=
    regVal_N hw
  have hL : regVal (instState (width 140000000 2) 140000000 2 3) rL = 2 :=
    regVal_L (by omega)
  have hU : regVal (instState (width 140000000 2) 140000000 2 3) rU = 3 :=
    regVal_U (by omega)
  obtain ⟨t, K, hrun, hok, hK, hKle⟩ :=
    gateCode_runs (instState (width 140000000 2) 140000000 2 3) hn hL2 hN hL hU
  refine ⟨_, t, K, hrun, ?_, hK, hKle⟩
  rw [hok]
  have hgate : AssemblyP1.Noisy5BLGuardPsi.gate 2 3 140000000 = true := by decide
  rw [hgate]
  rfl

/-- `gate 4 1 100 = false`: the rejecting branch. -/
theorem gate_instance_false :
    ∃ s : State (width 100 4), ∃ t K,
      Runs gateCode s t K ∧ regVal t rOK = 0 ∧
      K = 10 * Nat.clog 2 4 + 49 ∧ K ≤ 10 * (100 * 4) + 49 := by
  have hn : 1 ≤ 100 := by norm_num
  have hL2 : 2 ≤ 4 := by norm_num
  have hw : 100 < 2 ^ width 100 4 := n_lt_width 100 4 (by norm_num)
  have hN : regVal (instState (width 100 4) 100 4 1) rN = 100 :=
    regVal_N hw
  have hL : regVal (instState (width 100 4) 100 4 1) rL = 4 :=
    regVal_L (by omega)
  have hU : regVal (instState (width 100 4) 100 4 1) rU = 1 :=
    regVal_U (by omega)
  obtain ⟨t, K, hrun, hok, hK, hKle⟩ :=
    gateCode_runs (instState (width 100 4) 100 4 1) hn hL2 hN hL hU
  refine ⟨_, t, K, hrun, ?_, hK, hKle⟩
  rw [hok]
  have hgate : AssemblyP1.Noisy5BLGuardPsi.gate 4 1 100 = false := by decide
  rw [hgate]
  rfl

end Q14Instance

open Q14Instance in
#print axioms Q14Instance.gate_instance_true

open Q14Instance in
#print axioms Q14Instance.gate_instance_false
