import AssemblyP1.Noisy5BLGuardRAM2

/-!
# Kernel-checked non-vacuity instance for the q11 review (#506, E43)

Companion to `docs/research/lean-506-guard-q11-review-506.md`. It builds a
concrete state at a gate-satisfying word size (`gate 2 3 140000000 = true`),
proves `VumInv` (the q10 input layout, the precomputed thresholds and two
0/1 accumulators) with `rA2 = 4`, `rOKV = rOKU = 1`, and applies
`vumLoop_runs`, obtaining an actual `t` with `Runs vumLoop s t 465`, the
`vConjOK`/`umConjOK` indicators and `rA2 = 0`.  This file is not imported
by the library; check it with `lake env lean <this file>`.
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

namespace Q11Instance

def regsOf (n L u cb : ℕ) : Reg → ℕ :=
  fun q =>
    if q = rN then n
    else if q = rL then L
    else if q = r5N then 5 * n
    else if q = r59L then 59 * L
    else if q = rNL then n * L
    else if q = rRHSv then 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2
    else if q = rRHSu then 256 * (u + 3) * (900 * (n * L)) ^ 2
    else if q = rSumBase then n * L + 4
    else if q = rSqBase then n * L + 8
    else if q = rCntG then cb
    else if q = rOne then 1
    else if q = rOKV then 1
    else if q = rOKU then 1
    else if q = rA2 then 4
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
  { regs := fun q => encode (width n L) (regsOf n L u cb q),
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
theorem instState_inv {n L u : ℕ} {r : Fin n → DNARead L} {g : DNARead L}
    (hn : 0 < n) (hL : 2 ≤ L) (hu : 3 ≤ u)
    (hfits : VumFits n L u r g) (hnP : n ≤ Pw n L) (hLP : L ≤ Pw n L)
    {cb : ℕ} (hcb4 : cb + 4 ≤ 2 ^ (width n L)) (hcbL : cb + 4 ≤ n * L + 4) :
    VumInv L n u (instState n L u cb r g) g r cb ∧
      regVal (instState n L u cb r g) rA2 = 4 ∧
      regVal (instState n L u cb r g) rOKV = 1 ∧
      regVal (instState n L u cb r g) rOKU = 1 := by
  have hW : 35 ≤ W n L := hfits.hW
  have h5 : 5 ≤ Pw n L := by
    have h := const_le_pw (n := n) (L := L) (c := 5) (by norm_num) hW
    rwa [pow_one] at h
  have h59 : 59 ≤ Pw n L := by
    have h := const_le_pw (n := n) (L := L) (c := 59) (by norm_num) hW
    rwa [pow_one] at h
  have h4 : 4 ≤ Pw n L := by
    have h := const_le_pw (n := n) (L := L) (c := 4) (by norm_num) hW
    rwa [pow_one] at h
  have hPwlt : Pw n L < 2 ^ (width n L) := by
    simpa using hfits.hlt 1 (by norm_num)
  have hnlt : n < 2 ^ (width n L) := lt_of_le_of_lt hnP hPwlt
  have hLlt : L < 2 ^ (width n L) := lt_of_le_of_lt hLP hPwlt
  have h5nlt : 5 * n < 2 ^ (width n L) := by
    have hle : 5 * n ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul h5 hnP
    exact lt_of_le_of_lt hle (hfits.hlt 2 (by norm_num))
  have h59lt : 59 * L < 2 ^ (width n L) := by
    have hle : 59 * L ≤ Pw n L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul h59 hLP
    exact lt_of_le_of_lt hle (hfits.hlt 2 (by norm_num))
  have hnltt : n * L < 2 ^ (width n L) := hfits.hNL
  have hSblt : n * L + 4 < 2 ^ (width n L) := by have h := hfits.hsb4; omega
  have hSqlt : n * L + 8 < 2 ^ (width n L) := by have h := hfits.hqb4; omega
  have hcblt : cb < 2 ^ (width n L) := by omega
  have h4lt : 4 < 2 ^ (width n L) := lt_of_le_of_lt h4 hPwlt
  have hrN : regVal (instState n L u cb r g) rN = n := by
    show (encode (width n L) (regsOf n L u cb rN)).val = n
    rw [show regsOf n L u cb rN = n from rfl, encode_exact _ _ hnlt]
  have hrL : regVal (instState n L u cb r g) rL = L := by
    show (encode (width n L) (regsOf n L u cb rL)).val = L
    rw [show regsOf n L u cb rL = L from rfl, encode_exact _ _ hLlt]
  have hr5N : regVal (instState n L u cb r g) r5N = 5 * n := by
    show (encode (width n L) (regsOf n L u cb r5N)).val = 5 * n
    rw [show regsOf n L u cb r5N = 5 * n from rfl, encode_exact _ _ h5nlt]
  have hr59L : regVal (instState n L u cb r g) r59L = 59 * L := by
    show (encode (width n L) (regsOf n L u cb r59L)).val = 59 * L
    rw [show regsOf n L u cb r59L = 59 * L from rfl, encode_exact _ _ h59lt]
  have hrNL : regVal (instState n L u cb r g) rNL = n * L := by
    show (encode (width n L) (regsOf n L u cb rNL)).val = n * L
    rw [show regsOf n L u cb rNL = n * L from rfl, encode_exact _ _ hnltt]
  have hrRHSv : regVal (instState n L u cb r g) rRHSv = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 := by
    have hlt : regsOf n L u cb rRHSv < 2 ^ (width n L) := by
      show 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 < 2 ^ (width n L)
      have he : 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2 =
          9 * L * L * L * (u + 2) * ((3600 * n * n) * (3600 * n * n)) := by ring
      rw [he]
      exact hfits.hRHSv
    show (encode (width n L) (regsOf n L u cb rRHSv)).val = 9 * L ^ 3 * (u + 2) * (3600 * n ^ 2) ^ 2
    exact encode_exact _ _ hlt
  have hrRHSu : regVal (instState n L u cb r g) rRHSu = 256 * (u + 3) * (900 * (n * L)) ^ 2 := by
    have hlt : regsOf n L u cb rRHSu < 2 ^ (width n L) := by
      show 256 * (u + 3) * (900 * (n * L)) ^ 2 < 2 ^ (width n L)
      have he : 256 * (u + 3) * (900 * (n * L)) ^ 2 =
          256 * (u + 3) * ((900 * (n * L)) * (900 * (n * L))) := by ring
      rw [he]
      exact hfits.hRHSu
    show (encode (width n L) (regsOf n L u cb rRHSu)).val = 256 * (u + 3) * (900 * (n * L)) ^ 2
    exact encode_exact _ _ hlt
  have hrSum : regVal (instState n L u cb r g) rSumBase = n * L + 4 := by
    show (encode (width n L) (regsOf n L u cb rSumBase)).val = n * L + 4
    rw [show regsOf n L u cb rSumBase = n * L + 4 from rfl, encode_exact _ _ hSblt]
  have hrSq : regVal (instState n L u cb r g) rSqBase = n * L + 8 := by
    show (encode (width n L) (regsOf n L u cb rSqBase)).val = n * L + 8
    rw [show regsOf n L u cb rSqBase = n * L + 8 from rfl, encode_exact _ _ hSqlt]
  have hrCnt : regVal (instState n L u cb r g) rCntG = cb := by
    show (encode (width n L) (regsOf n L u cb rCntG)).val = cb
    rw [show regsOf n L u cb rCntG = cb from rfl, encode_exact _ _ hcblt]
  have hrOne : regVal (instState n L u cb r g) rOne = 1 := by
    show (encode (width n L) (regsOf n L u cb rOne)).val = 1
    rw [show regsOf n L u cb rOne = 1 from rfl, encode_exact _ _ hfits.hw1]
  have hrOKV : regVal (instState n L u cb r g) rOKV = 1 := by
    show (encode (width n L) (regsOf n L u cb rOKV)).val = 1
    rw [show regsOf n L u cb rOKV = 1 from rfl, encode_exact _ _ hfits.hw1]
  have hrOKU : regVal (instState n L u cb r g) rOKU = 1 := by
    show (encode (width n L) (regsOf n L u cb rOKU)).val = 1
    rw [show regsOf n L u cb rOKU = 1 from rfl, encode_exact _ _ hfits.hw1]
  have hrA2 : regVal (instState n L u cb r g) rA2 = 4 := by
    show (encode (width n L) (regsOf n L u cb rA2)).val = 4
    rw [show regsOf n L u cb rA2 = 4 from rfl, encode_exact _ _ h4lt]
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
  exact ⟨⟨hrN, hrL, hr5N, hr59L, hrNL, hrRHSv, hrRHSu, hrSum, hrSq, hrCnt,
    hcb4, hrOne, hCnt, hAcc, by rw [hrOKV], by rw [hrOKU]⟩, hrA2, hrOKV, hrOKU⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem vumLoop_instance :
    ∃ s : State (width 140000000 2), ∃ t,
      Runs vumLoop s t 465 ∧
      regVal t rOKV =
        (if vConjOK (by omega : 0 < 140000000) (3 + 2) (fun _ : Fin 2 => (0 : DNA))
          (fun _ : Fin 140000000 => fun _ : Fin 2 => (0 : DNA)) then 1 else 0) ∧
      regVal t rOKU =
        (if umConjOK (by omega : 0 < 140000000) (by omega : 0 < 2) 3
          (fun _ : Fin 2 => (0 : DNA)) (fun _ : Fin 140000000 => fun _ : Fin 2 => (0 : DNA)) then 1 else 0) ∧
      regVal t rA2 = 0 := by
  let r : Fin 140000000 → DNARead 2 := fun _ => fun _ => 0
  let g : DNARead 2 := fun _ => 0
  have hgate : gate 2 3 140000000 = true := by decide
  have hL : 2 ≤ 2 := by norm_num
  have hu : 3 ≤ 3 := by norm_num
  have hn : 0 < 140000000 := by norm_num
  have hfits : VumFits 140000000 2 3 r g := vumFits_of_gate hgate hL hu r g
  obtain ⟨_, _, hnP, hLP, _, _, _⟩ := gate_facts hgate hL hu
  have hcb4 : 0 + 4 ≤ 2 ^ (width 140000000 2) := by
    have h := hfits.hlt 2 (by norm_num)
    have h2 : 2 ≤ Pw 140000000 2 := lePw_of_pow hfits.hW
    have h4 : 4 ≤ Pw 140000000 2 ^ 2 := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ Pw 140000000 2 * Pw 140000000 2 := Nat.mul_le_mul h2 h2
        _ = Pw 140000000 2 ^ 2 := (pow_two _).symm
    omega
  have hcbL : 0 + 4 ≤ 140000000 * 2 + 4 := by norm_num
  obtain ⟨hinv, hA2, hOKV, hOKU⟩ :=
    instState_inv hn hL hu hfits hnP hLP hcb4 hcbL
  obtain ⟨t, ht⟩ := vumLoop_runs (instState 140000000 2 3 0 r g) g r 0 hn hL hu hfits
    hA2 hOKV hOKU hinv
  exact ⟨_, t, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩

end Q11Instance

open Q11Instance in
#print axioms Q11Instance.vumLoop_instance
