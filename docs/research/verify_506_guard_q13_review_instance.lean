import AssemblyP1.Noisy5BLGuardRAM3

/-!
# Kernel-checked instance for the q13 review (#506, E43)

Companion to `docs/research/lean-506-guard-q13-review-506.md`. It builds one
memory at `n = 140000000`, `L = 2`, `u = 3` (a gate-satisfying point,
`gate 2 3 140000000 = true`) that carries

* the q10 input layout used by the `(V)`/`(UM)` stage (counters at `cb = 0`,
  letter sums at `n*L+4`, square sums at `n*L+8`), and
* the candidate `g` (all letter `0`) at `gBase = n*L+12`, i.e. immediately
  above every cell that stage uses, with the failure array at
  `gBase + L = n*L+14` inside the still-free region `[n*L+12, n*L+16)`.

Two states share this memory (the stages reuse registers, `rG = rV = 2`):
`primState` with `rL = L`, `rG = gBase`, and `instState` with the q10
registers.  The file then applies

* `primCode_runs`, obtaining a real `Runs primCode s t K` with
  `regVal t rOK = (if primOK g then 1 else 0)` and `K <= 64*(n*L)+64`, and
* `vumCode_runs` on the same memory, obtaining a real `Runs vumCode` with the
  two `vConjOK`/`umConjOK` bits and `525 <= 256*(n*L)+64`,

so the primitivity layout and the earlier stage's layout are jointly
inhabited in memory.  This file is not imported by the library; check it with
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
open AssemblyP1.CleanTableCost
open AssemblyP1.CleanRAMSparseAccum (regVal)

namespace Q13Instance

/-! ## 1. The shared memory -/

/-- The candidate is placed just above every cell the `(V)`/`(UM)` stage
touches: reads `[0, nL)`, counters `[cb, cb+4)`, sums `[nL+4, nL+8)`, square
sums `[nL+8, nL+12)`. -/
def gBase (n L : ℕ) : ℕ := n * L + 12

/-- The cells of the shared memory: the q12 layout, zero elsewhere. -/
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

def memFn (n L : ℕ) (r : Fin n → DNARead L) (g : DNARead L) (cb : ℕ) :
    Word (width n L) → Word (width n L) :=
  fun a => encode (width n L) (cellVal n L r g cb a.val)

theorem encode_zero (w : ℕ) : encode w 0 = 0 := by
  apply Fin.ext
  simp [encode]

/-- The q10 register layout of the `(V)`/`(UM)` prelude. -/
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

/-- The primitivity registers: `rL = L`, `rG = gBase`. -/
def regsPrim (n L : ℕ) : Reg → ℕ :=
  fun q =>
    if q = rL then L
    else if q = Noisy5BLGuardRAM3.rG then gBase n L
    else 0

def instState (n L u cb : ℕ) (r : Fin n → DNARead L) (g : DNARead L) :
    State (width n L) :=
  { regs := fun q => encode (width n L) (regsIn n L u cb q),
    mem := memFn n L r g cb,
    bits := [] }

def primState (n L : ℕ) (r : Fin n → DNARead L) (g : DNARead L) (cb : ℕ) :
    State (width n L) :=
  { regs := fun q => encode (width n L) (regsPrim n L q),
    mem := memFn n L r g cb,
    bits := [] }

/-! ## 2. The word width leaves room for `gBase + 2L` -/

/-- `128 * (nL + L + 2) < 2 ^ W n L`: the eight slack bits of `wordBits`. -/
theorem pow_W_gt (n L : ℕ) : 128 * (n * L + L + 2) < 2 ^ W n L := by
  have hb : 1 < 2 := by norm_num
  have hlt := Nat.lt_pow_succ_log_self hb (n * L + L + 2)
  have hlt' : n * L + L + 2 < 2 * 2 ^ Nat.log 2 (n * L + L + 2) := by
    have h := hlt
    rw [Nat.pow_succ] at h
    omega
  have he : 2 ^ W n L = 128 * (2 * 2 ^ Nat.log 2 (n * L + L + 2)) := by
    rw [W, wordBits, Nat.pow_add]
    norm_num
    ring
  rw [he]
  exact Nat.mul_lt_mul_of_pos_left hlt' (by norm_num)

theorem gBase_add_two_mul_lt {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L) :
    gBase n L + 2 * L < 2 ^ width n L := by
  have hn0 : 0 < n := by omega
  have h1 : gBase n L + 2 * L ≤ 128 * (n * L + L + 2) := by
    rw [gBase]; omega
  have h2 : W n L ≤ width n L := by
    rw [width]; omega
  have h3 : 2 ^ W n L ≤ 2 ^ width n L := Nat.pow_le_pow_right (by norm_num) h2
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (pow_W_gt n L) h3)

/-! ## 3. The candidate region is zero, hence holds an all-zero candidate -/

theorem cellVal_eq_zero {n L : ℕ} (r : Fin n → DNARead L) (g : DNARead L) {cb k : ℕ}
    (hcb : cb + 4 ≤ n * L) (hk : n * L + 12 ≤ k) : cellVal n L r g cb k = 0 := by
  have h0 : ¬ k = cb + 0 := by omega
  have h1 : ¬ k = cb + 1 := by omega
  have h2 : ¬ k = cb + 2 := by omega
  have h3 : ¬ k = cb + 3 := by omega
  have h4 : ¬ k = n * L + 4 + 0 := by omega
  have h5 : ¬ k = n * L + 4 + 1 := by omega
  have h6 : ¬ k = n * L + 4 + 2 := by omega
  have h7 : ¬ k = n * L + 4 + 3 := by omega
  have h8 : ¬ k = n * L + 8 + 0 := by omega
  have h9 : ¬ k = n * L + 8 + 1 := by omega
  have h10 : ¬ k = n * L + 8 + 2 := by omega
  have h11 : ¬ k = n * L + 8 + 3 := by omega
  simp only [cellVal, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8,
    ite_eq_right h9, ite_eq_right h10, ite_eq_right h11]

theorem gmem_prim {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L) (r : Fin n → DNARead L)
    {cb : ℕ} (hcb : cb + 4 ≤ n * L) :
    Noisy5BLGuardRAM3.GMem (L := L) (primState n L r (fun _ => 0) cb) (gBase n L) (fun _ => 0) := by
  intro j
  have hw := gBase_add_two_mul_lt hn hL
  have hle : gBase n L + L < 2 ^ width n L :=
    lt_of_le_of_lt (Nat.add_le_add_left (by omega : L ≤ 2 * L) _) hw
  have haddr : gBase n L + j.val < 2 ^ width n L := by
    have h : gBase n L + j.val ≤ gBase n L + L := Nat.add_le_add_left (le_of_lt j.isLt) _
    exact lt_of_le_of_lt h hle
  have hk : n * L + 12 ≤ gBase n L + j.val := by
    show n * L + 12 ≤ n * L + 12 + j.val
    exact Nat.le_add_right _ _
  show memFn n L r (fun _ => 0) cb (encode (width n L) (gBase n L + j.val))
      = encode (width n L) ((fun _ => (0 : DNA)) j).val
  rw [memFn, encode_exact _ _ haddr, cellVal_eq_zero r _ hcb hk, encode_zero]
  rfl

theorem prim_layout {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L) (r : Fin n → DNARead L)
    {cb : ℕ} (hcb : cb + 4 ≤ n * L) :
    regVal (primState n L r (fun _ => 0) cb) rL = L ∧
      regVal (primState n L r (fun _ => 0) cb) Noisy5BLGuardRAM3.rG = gBase n L ∧
      gBase n L + 2 * L < 2 ^ width n L ∧
      Noisy5BLGuardRAM3.GMem (L := L) (primState n L r (fun _ => 0) cb) (gBase n L) (fun _ => 0) := by
  have hw := gBase_add_two_mul_lt hn hL
  refine ⟨?_, ?_, hw, gmem_prim hn hL r hcb⟩
  · show (encode (width n L) (regsPrim n L rL)).val = L
    rw [show regsPrim n L rL = L from rfl, encode_exact _ _ (by
      have h1 : L < 2 ^ W n L := by
        have h2 : L ≤ n * L + L + 2 := by
          have : n * L + L + 2 = L + (n * L + 2) := by ring
          rw [this]; exact Nat.le_add_right L _
        exact lt_of_le_of_lt h2 (nL_le_word n L)
      have h2 : W n L ≤ width n L := by rw [width]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2))]
  · show (encode (width n L) (regsPrim n L Noisy5BLGuardRAM3.rG)).val = gBase n L
    rw [show regsPrim n L Noisy5BLGuardRAM3.rG = gBase n L from by
      simp [regsPrim, Noisy5BLGuardRAM3.rG, rL],
      encode_exact _ _ (lt_of_le_of_lt (Nat.le_add_right _ _) hw)]

/-! ## 4. The primitivity stage runs on the shared memory -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem prim_instance :
    ∃ s : State (width 140000000 2), ∃ t K,
      Runs Noisy5BLGuardRAM3.primCode s t K ∧
      regVal t Noisy5BLGuardRAM3.rOK =
        (if primOK (fun _ : Fin 2 => (0 : DNA)) then 1 else 0) ∧
      K ≤ 64 * (140000000 * 2) + 64 := by
  let r : Fin 140000000 → DNARead 2 := fun _ => fun _ => 0
  let g : DNARead 2 := fun _ => 0
  have hn : 1 ≤ 140000000 := by norm_num
  have hL : 2 ≤ 2 := by norm_num
  have hcb : 0 + 4 ≤ 140000000 * 2 := by norm_num
  obtain ⟨hLr, hGr, hGw, hGmem⟩ := prim_layout hn hL r hcb
  obtain ⟨t, K, hRuns, hOK, hcost⟩ :=
    Noisy5BLGuardRAM3.primCode_runs (primState 140000000 2 r g 0) g (gBase 140000000 2)
      hn hL hLr hGr hGw hGmem
  exact ⟨_, t, K, hRuns, hOK, hcost⟩

/-! ## 5. The `(V)`/`(UM)` stage runs on the same memory -/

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
theorem vum_instance :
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

end Q13Instance

open Q13Instance in
#print axioms Q13Instance.prim_instance

open Q13Instance in
#print axioms Q13Instance.vum_instance
