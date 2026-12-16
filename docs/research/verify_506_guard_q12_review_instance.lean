import AssemblyP1.Noisy5BLGuardRAM2

/-!
# Kernel-checked instance for the q12 review (#506, E43)

Companion to `docs/research/lean-506-guard-q12-review-506.md`. It builds a
concrete state at a gate-satisfying word size (`gate 2 3 140000000 = true`)
that satisfies the q10 input layout assumed by the prelude (including
`rV = u+2 = 5`), and applies

* `vumPre_runs`, obtaining a real `Runs (block vumPre) s t 53` with
  `VumInv 2 140000000 3 t g r 0` at loop entry, and
* `vumCode_runs`, obtaining a real `Runs vumCode s t 525` with the two
  `vConjOK`/`umConjOK` output bits and the cost bound
  `525 <= 256 * (n * L) + 64`, and
* `vumEpi_runs` on the same state, since its two accumulators are 1.

This file is not imported by the library; check it with
`lake env lean <this file>`.
-/

set_option autoImplicit false

open AssemblyP1
open AssemblyP1.Noisy5BLGuardRAM2
open AssemblyP1.Noisy5BLGuardRAM
open AssemblyP1.ResearchQuestions
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMMachine
open AssemblyP1.Noisy5BLGuardCore
open AssemblyP1.Noisy5BLGuardExact
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.Noisy5BLGuardPsi
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanRAMSparseAccum (regVal)

namespace Q12Instance

/-- The q10 input layout of the prelude: `rN = n`, `rL = L`, `rV = u+2`,
`rOne = 1`, the accumulator bases and the candidate-count base. -/
def regsIn (n L u cb : ℕ) : Reg → ℕ :=
  fun q =>
    if q = rN then n
    else if q = rL then L
    else if q = rV then u + 2
    else if q = rOne then 1
    else if q = rSumBase then n * L + 4
    else if q = rSqBase then n * L + 8
    else if q = rCntG then cb
    else if q = rOKV then 1
    else if q = rOKU then 1
    else 0

def cellVal (n L : ℕ) (r : Fin n → DNARead L) (g : DNARead L) (cb : ℕ) : ℕ → ℕ :=
  fun k =>
    if k = cb + 0 then readCount g 0
    else if k = cb + 1 then readCount g 1
    else if k = cb + 2 then readCount g 2
    else if k = cb + 3 then readCount g 3
    else if k = n * L + 4 + 0 then letterSum r 0
    else if k = n * L + 4 + 1 then letterSum r 1
    else if k = n * L + 4 + 2 then letterSum r 2
    else if k = n * L + 4 + 3 then letterSum r 3
    else if k = n * L + 8 + 0 then letterSqSum r 0
    else if k = n * L + 8 + 1 then letterSqSum r 1
    else if k = n * L + 8 + 2 then letterSqSum r 2
    else if k = n * L + 8 + 3 then letterSqSum r 3
    else 0

def instState (n L u cb : ℕ) (r : Fin n → DNARead L) (g : DNARead L) :
    State (width n L) :=
  { regs := fun q => encode (width n L) (regsIn n L u cb q),
    mem := fun a => encode (width n L) (cellVal n L r g cb a.val),
    bits := [] }

theorem cnt_cell {n L : ℕ} (r : Fin n → DNARead L) (g : DNARead L) (cb : ℕ) (b : DNA) :
    cellVal n L r g cb (cb + b.val) = readCount g b := by
  fin_cases b <;> simp (config := { maxSteps := 1000000 }) [cellVal]

theorem sum_cell {n L : ℕ} (r : Fin n → DNARead L) (g : DNARead L) (cb : ℕ) (b : DNA)
    (hcb : cb + 4 ≤ n * L + 4) :
    cellVal n L r g cb (n * L + 4 + b.val) = letterSum r b := by
  fin_cases b <;> simp (config := { maxSteps := 1000000 }) [cellVal] <;> split_ifs <;> omega

theorem sq_cell {n L : ℕ} (r : Fin n → DNARead L) (g : DNARead L) (cb : ℕ) (b : DNA)
    (hcb : cb + 4 ≤ n * L + 4) :
    cellVal n L r g cb (n * L + 8 + b.val) = letterSqSum r b := by
  fin_cases b <;> simp (config := { maxSteps := 1000000 }) [cellVal] <;> split_ifs <;> omega

set_option maxHeartbeats 1000000 in
theorem layout {n L u : ℕ} {r : Fin n → DNARead L} {g : DNARead L}
    (hfits : VumFits n L u r g) (hnP : n ≤ Pw n L) (hLP : L ≤ Pw n L)
    (huP : u ≤ Pw n L) {cb : ℕ} (hcb4 : cb + 4 ≤ 2 ^ (width n L))
    (hcbL : cb + 4 ≤ n * L + 4) :
    regVal (instState n L u cb r g) rN = n ∧
      regVal (instState n L u cb r g) rL = L ∧
      regVal (instState n L u cb r g) rV = u + 2 ∧
      regVal (instState n L u cb r g) rOne = 1 ∧
      regVal (instState n L u cb r g) rSumBase = n * L + 4 ∧
      regVal (instState n L u cb r g) rSqBase = n * L + 8 ∧
      regVal (instState n L u cb r g) rCntG = cb ∧
      regVal (instState n L u cb r g) rOKV = 1 ∧
      regVal (instState n L u cb r g) rOKU = 1 ∧
      CntMem (instState n L u cb r g) cb (fun a => readCount g a) ∧
      AccMem (instState n L u cb r g) (n * L + 4) (n * L + 8) (letterSum r) (letterSqSum r) := by
  have hPwlt : Pw n L < 2 ^ (width n L) := by
    simpa using hfits.hlt 1 (by norm_num)
  have hPw2 : 2 ≤ Pw n L := lePw_of_pow hfits.hW
  have hnlt : n < 2 ^ (width n L) := lt_of_le_of_lt hnP hPwlt
  have hLlt : L < 2 ^ (width n L) := lt_of_le_of_lt hLP hPwlt
  have hVlt : u + 2 < 2 ^ (width n L) := by
    have h2 : u + 2 ≤ Pw n L + Pw n L := by omega
    have h3 : Pw n L + Pw n L = 2 * Pw n L := by ring
    have h4 : 2 * Pw n L ≤ Pw n L * Pw n L := Nat.mul_le_mul_right _ hPw2
    have h5 : Pw n L * Pw n L < 2 ^ (width n L) := by
      simpa [pow_two] using hfits.hlt 2 (by norm_num)
    omega
  have hSblt : n * L + 4 < 2 ^ (width n L) := by have h := hfits.hsb4; omega
  have hSqlt : n * L + 8 < 2 ^ (width n L) := by have h := hfits.hqb4; omega
  have hcblt : cb < 2 ^ (width n L) := by omega
  have hrN : regVal (instState n L u cb r g) rN = n := by
    show (encode (width n L) (regsIn n L u cb rN)).val = n
    rw [show regsIn n L u cb rN = n from rfl, encode_exact _ _ hnlt]
  have hrL : regVal (instState n L u cb r g) rL = L := by
    show (encode (width n L) (regsIn n L u cb rL)).val = L
    rw [show regsIn n L u cb rL = L from rfl, encode_exact _ _ hLlt]
  have hrV : regVal (instState n L u cb r g) rV = u + 2 := by
    show (encode (width n L) (regsIn n L u cb rV)).val = u + 2
    rw [show regsIn n L u cb rV = u + 2 from rfl, encode_exact _ _ hVlt]
  have hrOne : regVal (instState n L u cb r g) rOne = 1 := by
    show (encode (width n L) (regsIn n L u cb rOne)).val = 1
    rw [show regsIn n L u cb rOne = 1 from rfl, encode_exact _ _ hfits.hw1]
  have hrSum : regVal (instState n L u cb r g) rSumBase = n * L + 4 := by
    show (encode (width n L) (regsIn n L u cb rSumBase)).val = n * L + 4
    rw [show regsIn n L u cb rSumBase = n * L + 4 from rfl, encode_exact _ _ hSblt]
  have hrSq : regVal (instState n L u cb r g) rSqBase = n * L + 8 := by
    show (encode (width n L) (regsIn n L u cb rSqBase)).val = n * L + 8
    rw [show regsIn n L u cb rSqBase = n * L + 8 from rfl, encode_exact _ _ hSqlt]
  have hrCnt : regVal (instState n L u cb r g) rCntG = cb := by
    show (encode (width n L) (regsIn n L u cb rCntG)).val = cb
    rw [show regsIn n L u cb rCntG = cb from rfl, encode_exact _ _ hcblt]
  have hrOKV : regVal (instState n L u cb r g) rOKV = 1 := by
    show (encode (width n L) (regsIn n L u cb rOKV)).val = 1
    rw [show regsIn n L u cb rOKV = 1 from rfl, encode_exact _ _ hfits.hw1]
  have hrOKU : regVal (instState n L u cb r g) rOKU = 1 := by
    show (encode (width n L) (regsIn n L u cb rOKU)).val = 1
    rw [show regsIn n L u cb rOKU = 1 from rfl, encode_exact _ _ hfits.hw1]
  have hCnt : CntMem (instState n L u cb r g) cb (fun a => readCount g a) := by
    intro b
    show encode (width n L)
        (cellVal n L r g cb (encode (width n L) (cb + b.val)).val) =
      encode (width n L) (readCount g b)
    rw [encode_exact _ _ (by have hb := b.isLt; omega), cnt_cell]
  have hAcc : AccMem (instState n L u cb r g) (n * L + 4) (n * L + 8)
      (letterSum r) (letterSqSum r) := by
    refine ⟨fun b => ?_, fun b => ?_⟩
    · show encode (width n L)
          (cellVal n L r g cb (encode (width n L) (n * L + 4 + b.val)).val) =
        encode (width n L) (letterSum r b)
      rw [encode_exact _ _
        (by have hb := b.isLt; have h := hfits.hsb4; omega), sum_cell r g cb b hcbL]
    · show encode (width n L)
          (cellVal n L r g cb (encode (width n L) (n * L + 8 + b.val)).val) =
        encode (width n L) (letterSqSum r b)
      rw [encode_exact _ _
        (by have hb := b.isLt; have h := hfits.hqb4; omega), sq_cell r g cb b hcbL]
  exact ⟨hrN, hrL, hrV, hrOne, hrSum, hrSq, hrCnt, hrOKV, hrOKU, hCnt, hAcc⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vumPre_instance :
    ∃ s : State (width 140000000 2), ∃ t,
      Runs (block vumPre) s t 53 ∧ regVal t rA2 = 4 ∧
      regVal t rOKV = 1 ∧ regVal t rOKU = 1 ∧
      VumInv 2 140000000 3 t (fun _ : Fin 2 => (0 : DNA))
        (fun _ : Fin 140000000 => fun _ : Fin 2 => (0 : DNA)) 0 := by
  let r : Fin 140000000 → DNARead 2 := fun _ => fun _ => 0
  let g : DNARead 2 := fun _ => 0
  have hgate : gate 2 3 140000000 = true := by decide
  have hL : 2 ≤ 2 := by norm_num
  have hu : 3 ≤ 3 := by norm_num
  have hn : 0 < 140000000 := by norm_num
  have hfits : VumFits 140000000 2 3 r g := vumFits_of_gate hgate hL hu r g
  obtain ⟨_, _, hnP, hLP, _, huP, _⟩ := gate_facts hgate hL hu
  have hcb4 : 0 + 4 ≤ 2 ^ (width 140000000 2) := by
    have h := hfits.hlt 2 (by norm_num)
    have h2 : 2 ≤ Pw 140000000 2 := lePw_of_pow hfits.hW
    have h4 : 4 ≤ Pw 140000000 2 ^ 2 := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ Pw 140000000 2 * Pw 140000000 2 := Nat.mul_le_mul h2 h2
        _ = Pw 140000000 2 ^ 2 := (pow_two _).symm
    omega
  have hcbL : 0 + 4 ≤ 140000000 * 2 + 4 := by norm_num
  obtain ⟨hN, hLr, hV, hOne, hSumB, hSqB, hCntG, _, _, hCnt, hAcc⟩ :=
    layout hfits hnP hLP huP hcb4 hcbL
  obtain ⟨t, hRuns, hA2, hOKV, hOKU, hinv⟩ :=
    vumPre_runs (instState 140000000 2 3 0 r g) g r 0 hn hL hu hfits
      hN hLr hV hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  exact ⟨_, t, hRuns, hA2, hOKV, hOKU, hinv⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vumCode_instance :
    ∃ s : State (width 140000000 2), ∃ t,
      Runs vumCode s t 525 ∧
      regVal t rOKV =
        (if vConjOK (by omega : 0 < 140000000) (3 + 2) (fun _ : Fin 2 => (0 : DNA))
          (fun _ : Fin 140000000 => fun _ : Fin 2 => (0 : DNA)) then 1 else 0) ∧
      regVal t rOKU =
        (if umConjOK (by omega : 0 < 140000000) (by omega : 0 < 2) 3
          (fun _ : Fin 2 => (0 : DNA))
          (fun _ : Fin 140000000 => fun _ : Fin 2 => (0 : DNA)) then 1 else 0) ∧
      525 ≤ 256 * (140000000 * 2) + 64 := by
  let r : Fin 140000000 → DNARead 2 := fun _ => fun _ => 0
  let g : DNARead 2 := fun _ => 0
  have hgate : gate 2 3 140000000 = true := by decide
  have hL : 2 ≤ 2 := by norm_num
  have hu : 3 ≤ 3 := by norm_num
  have hn : 0 < 140000000 := by norm_num
  have hfits : VumFits 140000000 2 3 r g := vumFits_of_gate hgate hL hu r g
  obtain ⟨_, _, hnP, hLP, _, huP, _⟩ := gate_facts hgate hL hu
  have hcb4 : 0 + 4 ≤ 2 ^ (width 140000000 2) := by
    have h := hfits.hlt 2 (by norm_num)
    have h2 : 2 ≤ Pw 140000000 2 := lePw_of_pow hfits.hW
    have h4 : 4 ≤ Pw 140000000 2 ^ 2 := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ Pw 140000000 2 * Pw 140000000 2 := Nat.mul_le_mul h2 h2
        _ = Pw 140000000 2 ^ 2 := (pow_two _).symm
    omega
  have hcbL : 0 + 4 ≤ 140000000 * 2 + 4 := by norm_num
  obtain ⟨hN, hLr, hV, hOne, hSumB, hSqB, hCntG, _, _, hCnt, hAcc⟩ :=
    layout hfits hnP hLP huP hcb4 hcbL
  obtain ⟨t, hRuns, hOKV, hOKU, hcost⟩ :=
    vumCode_runs (instState 140000000 2 3 0 r g) g r 0 hn hL hu hgate
      hN hLr hV hOne hSumB hSqB hCntG hcb4 hCnt hAcc
  exact ⟨_, t, hRuns, hOKV, hOKU, hcost⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vumEpi_instance :
    ∃ s : State (width 140000000 2), ∃ t,
      Runs (block vumEpi) s t 5 ∧ regVal t rOKV = 1 ∧ regVal t rOKU = 1 := by
  let r : Fin 140000000 → DNARead 2 := fun _ => fun _ => 0
  let g : DNARead 2 := fun _ => 0
  have hgate : gate 2 3 140000000 = true := by decide
  have hL : 2 ≤ 2 := by norm_num
  have hu : 3 ≤ 3 := by norm_num
  have hfits : VumFits 140000000 2 3 r g := vumFits_of_gate hgate hL hu r g
  obtain ⟨_, _, hnP, hLP, _, huP, _⟩ := gate_facts hgate hL hu
  have hcb4 : 0 + 4 ≤ 2 ^ (width 140000000 2) := by
    have h := hfits.hlt 2 (by norm_num)
    have h2 : 2 ≤ Pw 140000000 2 := lePw_of_pow hfits.hW
    have h4 : 4 ≤ Pw 140000000 2 ^ 2 := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ Pw 140000000 2 * Pw 140000000 2 := Nat.mul_le_mul h2 h2
        _ = Pw 140000000 2 ^ 2 := (pow_two _).symm
    omega
  have hcbL : 0 + 4 ≤ 140000000 * 2 + 4 := by norm_num
  obtain ⟨_, _, _, hOne, _, _, _, hOKV, hOKU, _, _⟩ :=
    layout hfits hnP hLP huP hcb4 hcbL
  obtain ⟨t, hRuns, hV', hU', _, _⟩ :=
    vumEpi_runs (instState 140000000 2 3 0 r g) hfits.hw1
      (by rw [hOKV]) (by rw [hOKU]) hOne
  exact ⟨_, t, hRuns, hV'.trans hOKV, hU'.trans hOKU⟩

end Q12Instance

open Q12Instance in
#print axioms Q12Instance.vumPre_instance

open Q12Instance in
#print axioms Q12Instance.vumCode_instance

open Q12Instance in
#print axioms Q12Instance.vumEpi_instance
