import AssemblyP1.Noisy5BLGuardRAM18

/-!
# Kernel-checked instance for the q28/q29 review (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Companion to `docs/research/lean-506-guard-q29-review-506.md`.  It builds
one concrete state and inhabits every hypothesis of `sConj_runs`, the `(S)`
short-circuit assembly endpoint, so those hypotheses are not vacuous:

* `(n, L, u) = (220000000, 2, 6)`; the gate holds because
  `10^7 * 2 * (6 + 1 + 3) = 200000000 <= 220000000`, which also gives
  `VumFits` through `vumFits_of_gate`;
* the reads and the candidate genome are the constant all-zero words, so the
  letter sums are `n * 2` and `n * 4` at letter `0` and `0` elsewhere, and the
  read counts are `2` at letter `0` and `0` elsewhere (generic `Finset`
  lemmas, never a kernel evaluation of a `Finset` over `Fin n`);
* the memory is a table of seventeen words: the scratch cells
  `0..4` (`n, u, B2, rb, gb`), the count table at `cb`, the letter sums at
  `nL + 4` and the squared sums at `nL + 8`; every other address is `0`.
  The flat read region starts at `rb = 440000100` and the genome region at
  `gb = 440000060`, both above the whole table;
* the register file holds `n` at `0`, `L` at `1`, `u` at `2` and `cb` at
  `17` (`uCntG`).

No large `Finset` card and no `List.ofFn` is evaluated: the tables hold
numerals and the read functions stay symbolic.  This file is not imported
by the library; check it with `lake env lean <this file>`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1000

open AssemblyP1.CleanRAMMachine
open AssemblyP1.CleanRAMArithmetic
open AssemblyP1.CleanRAMSparseAccum (regVal)
open AssemblyP1.Noisy5BLGuardRAM15
open AssemblyP1.Noisy5BLGuardRAM17
open AssemblyP1.Noisy5BLGuardRAM18
open AssemblyP1.Noisy5BLGuardRAM11
open AssemblyP1.Noisy5BLGuardRAM (ReadsFlat CntMem AccMem)
open AssemblyP1.Noisy5BLGuardRAM9 (GenomeFlat)
open AssemblyP1.Noisy5BLGuardCore (readCount)
open AssemblyP1.Noisy5BLGuardRAM2 (VumFits vumFits_of_gate)
open AssemblyP1.Noisy5BLGuardPsi (gate ceilLog2)
open AssemblyP1.Noisy5BLGuardCost
open AssemblyP1.CleanScoreWidth
open AssemblyP1.CleanTableCost
open AssemblyP1.ResearchQuestions
open AssemblyP1.Noisy5BLGuardExact (letterSum letterSqSum)
open AssemblyP1.Noisy5BLGuardQ7 (SconjSmall)

namespace Q28Instance

/-- The concrete number of reads. -/
def N : ℕ := 220000000

/-- The concrete read length. -/
def LL : ℕ := 2

/-- The threshold exponent. -/
def U : ℕ := 6

/-- The candidate genome (all zero). -/
def G : DNARead LL := fun _ => 0

/-- The reads (all zero). -/
def R : Fin N → DNARead LL := fun _ _ => 0

/-- The prepared constant `B2 = 2 * 56^(L-1)` at `L = 2`. -/
def B2 : ℕ := 112

/-- The read-region base, above the whole table. -/
def RB : ℕ := 440000100

/-- The genome-region base. -/
def GB : ℕ := 440000060

/-- The count-table base. -/
def CB : ℕ := 440000050

theorem hL0 : 0 < LL := by unfold LL; norm_num

theorem hL2 : 2 ≤ LL := by unfold LL; norm_num

theorem hN : 0 < N := by unfold N; norm_num

theorem hU6 : 6 ≤ U := by unfold U; norm_num

theorem h17 : LL ≤ 17 := by unfold LL; norm_num

theorem hB2def : B2 = 2 * 56 ^ (LL - 1) := by unfold B2 LL; norm_num

/-- The gate holds at `(L, u, n) = (2, 6, 220000000)`. -/
theorem hgate : gate LL U N = true := by
  unfold gate ceilLog2 N LL U
  decide

theorem gateFacts :
    35 ≤ W N LL ∧ 0 < N ∧ N ≤ Pw N LL ∧ LL ≤ Pw N LL ∧ N * LL ≤ Pw N LL ∧
      U ≤ Pw N LL ∧ (2 : ℕ) ^ 35 ≤ Pw N LL :=
  gate_facts hgate hL2 (by unfold U; norm_num)

/-- The word bound at exponent one. -/
theorem pw_lt_width : Pw N LL < 2 ^ width N LL := by
  simpa using pw_pow_lt_width (n := N) (L := LL) (a := 1) (by norm_num)
    (by have h := gateFacts.1; omega : 1 ≤ W N LL)

/-- Any `x < 2^35` fits in a word (the gate gives `2^35 <= Pw`). -/
theorem lt_width_of_lt_35 {x : ℕ} (hx : x < 2 ^ 35) : x < 2 ^ width N LL :=
  lt_of_lt_of_le hx (le_of_lt (lt_of_le_of_lt gateFacts.2.2.2.2.2.2 pw_lt_width))

/-! ## The read counts and letter sums of the concrete data -/

/-- The read count of the all-zero read: `2` at letter `0`, else `0`. -/
theorem readCount_G (a : DNA) : readCount G a = if a = 0 then 2 else 0 := by
  fin_cases a <;> decide

/-- The letter sum over the all-zero reads. -/
theorem letterSum_R (a : DNA) : letterSum R a = N * readCount G a := by
  show (∑ i : Fin N, readCount (R i) a) = N * readCount G a
  have h : ∀ i : Fin N, readCount (R i) a = readCount G a := fun i => rfl
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The squared letter sum over the all-zero reads. -/
theorem letterSqSum_R (a : DNA) : letterSqSum R a = N * (readCount G a) ^ 2 := by
  show (∑ i : Fin N, (readCount (R i) a) ^ 2) = N * (readCount G a) ^ 2
  have h : ∀ i : Fin N, (readCount (R i) a) ^ 2 = (readCount G a) ^ 2 := fun i => rfl
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

theorem letterSum_R' (a : DNA) : letterSum R a = if a = 0 then N * 2 else 0 := by
  rw [letterSum_R, readCount_G]
  split <;> simp

theorem letterSqSum_R' (a : DNA) : letterSqSum R a = if a = 0 then N * 4 else 0 := by
  rw [letterSqSum_R, readCount_G]
  split <;> simp

/-! ## The memory table -/

/-- The stored addresses. -/
def keys : List ℕ :=
  [0, 1, 2, 3, 4] ++
  [CB + 0, CB + 1, CB + 2, CB + 3] ++
  [N * LL + 4 + 0, N * LL + 4 + 1, N * LL + 4 + 2, N * LL + 4 + 3] ++
  [N * LL + 8 + 0, N * LL + 8 + 1, N * LL + 8 + 2, N * LL + 8 + 3]

/-- The stored values, in the order of `keys`. -/
def vals : List ℕ :=
  [N, U, B2, RB, GB] ++
  [2, 0, 0, 0] ++
  [N * 2, 0, 0, 0] ++
  [N * 4, 0, 0, 0]

/-- The memory contents: the value stored at `k`, or `0`. -/
def scratch (k : ℕ) : ℕ :=
  if GB ≤ k then 0
  else
    match keys.findIdx? (fun x => x = k) with
    | some i => vals.getD i 0
    | none => 0

theorem keys_length : keys.length = 17 := rfl

theorem vals_length : vals.length = 17 := rfl

/-- Every stored address is below `GB`. -/
theorem keys_addr_lt_GB : ∀ x ∈ keys, x < GB := by
  intro x hx
  simp only [keys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [N, LL, GB]
  · rcases hx with rfl | rfl | rfl | rfl <;> norm_num [CB, GB]
  · rcases hx with rfl | rfl | rfl | rfl <;> norm_num [N, LL, GB]
  · rcases hx with rfl | rfl | rfl | rfl <;> norm_num [N, LL, GB]

/-- Every stored value is below `2^35`. -/
theorem vals_lt_35 : ∀ v ∈ vals, v < 2 ^ 35 := by
  intro v hv
  simp only [vals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((h | h | h | h | h) | h | h | h | h) | h | h | h | h
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num [N, U, B2, RB, GB]
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; unfold N; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; unfold N; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

/-- A defaulted list lookup is either the default or a member. -/
theorem getD_mem {l : List ℕ} (i : ℕ) : l.getD i 0 ∈ l ∨ l.getD i 0 = 0 := by
  induction l generalizing i with
  | nil => exact Or.inr rfl
  | cons v vs ih =>
    cases i with
    | zero => exact Or.inl (List.mem_cons_self ..)
    | succ i =>
      have h := ih i
      show List.getD vs i 0 ∈ v :: vs ∨ List.getD vs i 0 = 0
      rcases h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

/-- Every stored value fits a word. -/
theorem scratch_lt_width (k : ℕ) : scratch k < 2 ^ width N LL := by
  unfold scratch
  by_cases hk : GB ≤ k
  · rw [if_pos hk]
    exact lt_width_of_lt_35 (by norm_num)
  · rw [if_neg hk]
    cases h : keys.findIdx? (fun x => x = k) with
    | none => exact lt_width_of_lt_35 (by norm_num)
    | some i =>
      show vals.getD i 0 < 2 ^ width N LL
      rcases getD_mem (l := vals) i with hmem | h0
      · exact lt_width_of_lt_35 (vals_lt_35 _ hmem)
      · rw [h0]
        exact lt_width_of_lt_35 (by norm_num)

/-- Above `GB` the memory is zero. -/
theorem scratch_eq_zero_of_GB_le (k : ℕ) (hk : GB ≤ k) : scratch k = 0 := by
  unfold scratch
  rw [if_pos hk]

/-- The count table holds `readCount G a`. -/
theorem scratch_cnt (a : DNA) : scratch (CB + a.val) = readCount G a := by
  have h : scratch (CB + a.val) = if a = 0 then 2 else 0 := by
    fin_cases a <;> rfl
  rw [h, readCount_G]

/-- The sum table holds `letterSum R a`. -/
theorem scratch_sum (a : DNA) : scratch (N * LL + 4 + a.val) = letterSum R a := by
  have h : scratch (N * LL + 4 + a.val) = if a = 0 then N * 2 else 0 := by
    fin_cases a <;> rfl
  rw [h, letterSum_R']

/-- The square table holds `letterSqSum R a`. -/
theorem scratch_sq (a : DNA) : scratch (N * LL + 8 + a.val) = letterSqSum R a := by
  have h : scratch (N * LL + 8 + a.val) = if a = 0 then N * 4 else 0 := by
    fin_cases a <;> rfl
  rw [h, letterSqSum_R']

/-! ## The concrete state -/

/-- The register file: `n` at `0`, `L` at `1`, `u` at `2`, `cb` at `17`;
all other registers are zero. -/
def regWord (k : ℕ) : ℕ :=
  if k = 0 then N
  else if k = 1 then LL
  else if k = 2 then U
  else if k = 17 then CB
  else 0

theorem regWord_lt_width (k : ℕ) : regWord k < 2 ^ width N LL := by
  unfold regWord
  split_ifs
  all_goals
    first
    | exact lt_of_le_of_lt gateFacts.2.2.1 pw_lt_width
    | exact lt_width_of_lt_35 (by norm_num [LL, U, CB])

/-- The concrete state: the register file above and the scratch memory
(the flat read and genome regions are all zero). -/
def st : State (width N LL) :=
  { regs := fun q => encode (width N LL) (regWord q.val)
    mem := fun x => encode (width N LL) (scratch x.val)
    bits := [] }

theorem regVal_st (r : Reg) : regVal st r = regWord r.val := by
  show (encode (width N LL) (regWord r.val)).val = regWord r.val
  exact encode_exact _ _ (regWord_lt_width _)

theorem memVal_st {a : ℕ} (ha : a < 2 ^ width N LL) : memVal st a = scratch a := by
  unfold memVal
  show (encode (width N LL) (scratch (encode (width N LL) a).val)).val = scratch a
  rw [show (encode (width N LL) a).val = a from encode_exact _ _ ha]
  exact encode_exact _ _ (scratch_lt_width a)

theorem hNr : regVal st uN = N := by
  rw [regVal_st]
  show regWord 0 = N
  rfl

theorem hUr : regVal st uV = U := by
  rw [regVal_st]
  show regWord 2 = U
  rfl

theorem hCntGr : regVal st uCntG = CB := by
  rw [regVal_st]
  show regWord 17 = CB
  rfl

theorem hN0 : memVal st 0 = N := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (0 : ℕ) < 2 ^ 35))]
  rfl

theorem hU1 : memVal st 1 = U := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (1 : ℕ) < 2 ^ 35))]
  rfl

theorem hB22 : memVal st 2 = B2 := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (2 : ℕ) < 2 ^ 35))]
  rfl

theorem hRb3 : memVal st 3 = RB := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (3 : ℕ) < 2 ^ 35))]
  rfl

theorem hGb4 : memVal st 4 = GB := by
  rw [memVal_st (lt_width_of_lt_35 (by norm_num : (4 : ℕ) < 2 ^ 35))]
  rfl

/-- The genome region fits: `gb + L <= 2^width`. -/
theorem hGenW : GB + LL ≤ 2 ^ width N LL := by
  have h : GB + LL < 2 ^ width N LL :=
    lt_width_of_lt_35 (by norm_num [GB, LL])
  omega

/-- The read region fits: `rb + n L + L < 2^width`. -/
theorem hReadW : RB + N * LL + LL < 2 ^ width N LL :=
  lt_width_of_lt_35 (by norm_num [RB, N, LL])

/-- The count table fits: `cb + 4 <= 2^width`. -/
theorem hcb4 : CB + 4 ≤ 2 ^ width N LL := by
  have h : CB + 4 < 2 ^ width N LL :=
    lt_width_of_lt_35 (by norm_num [CB])
  omega

theorem hReads : ReadsFlat st RB R := by
  intro i j
  have haddr : RB + i.val * LL + j.val < 2 ^ width N LL := by
    have h := hReadW
    have hi : i.val < N := i.isLt
    have hj : j.val < LL := j.isLt
    have h1 : i.val * LL ≤ N * LL := Nat.mul_le_mul_right LL (Nat.le_of_lt hi)
    omega
  show encode (width N LL) (scratch (encode (width N LL)
      (RB + i.val * LL + j.val)).val) = encode (width N LL) (R i j).val
  rw [show (encode (width N LL) (RB + i.val * LL + j.val)).val =
      RB + i.val * LL + j.val from encode_exact _ _ haddr]
  have hs : scratch (RB + i.val * LL + j.val) = 0 := by
    apply scratch_eq_zero_of_GB_le
    have hRB : RB = 440000100 := rfl
    have hGB : GB = 440000060 := rfl
    omega
  rw [hs]
  rfl

theorem hGenome : GenomeFlat st GB G := by
  intro j
  have haddr : GB + j.val < 2 ^ width N LL := by
    have h := hGenW
    have hj : j.val < LL := j.isLt
    omega
  show encode (width N LL) (scratch (encode (width N LL)
      (GB + j.val)).val) = encode (width N LL) (G j).val
  rw [show (encode (width N LL) (GB + j.val)).val = GB + j.val
      from encode_exact _ _ haddr]
  have hs : scratch (GB + j.val) = 0 := by
    apply scratch_eq_zero_of_GB_le
    exact Nat.le_add_right _ _
  rw [hs]
  rfl

/-- The static input facts. -/
theorem hIn : SupIn st LL N U B2 RB GB G R :=
  { hL := by
      rw [regVal_st]
      simp [regWord]
    h8r := by norm_num [RB]
    h8g := by norm_num [GB]
    hReads := hReads
    hGenome := hGenome
    hN := hN0
    hU := hU1
    hB2 := hB22
    hRb := hRb3
    hGb := hGb4 }

theorem hCnt : CntMem st CB (fun a => readCount G a) := by
  intro a
  have haddr : CB + a.val < 2 ^ width N LL := by
    have h := hcb4
    have ha : a.val < 4 := a.isLt
    omega
  show encode (width N LL) (scratch (encode (width N LL) (CB + a.val)).val) =
    encode (width N LL) (readCount G a)
  rw [show (encode (width N LL) (CB + a.val)).val = CB + a.val
      from encode_exact _ _ haddr, scratch_cnt a]

theorem hAcc : AccMem st (N * LL + 4) (N * LL + 8)
    (letterSum R) (letterSqSum R) := by
  constructor
  · intro a
    have h12 : N * LL + 12 < 2 ^ 35 := by norm_num [N, LL]
    have haddr : N * LL + 4 + a.val < 2 ^ width N LL :=
      lt_width_of_lt_35 (by have ha : a.val < 4 := a.isLt; omega)
    show encode (width N LL)
        (scratch (encode (width N LL) (N * LL + 4 + a.val)).val) =
      encode (width N LL) (letterSum R a)
    rw [show (encode (width N LL) (N * LL + 4 + a.val)).val = N * LL + 4 + a.val
        from encode_exact _ _ haddr, scratch_sum a]
  · intro a
    have h12 : N * LL + 12 < 2 ^ 35 := by norm_num [N, LL]
    have haddr : N * LL + 8 + a.val < 2 ^ width N LL :=
      lt_width_of_lt_35 (by have ha : a.val < 4 := a.isLt; omega)
    show encode (width N LL)
        (scratch (encode (width N LL) (N * LL + 8 + a.val)).val) =
      encode (width N LL) (letterSqSum R a)
    rw [show (encode (width N LL) (N * LL + 8 + a.val)).val = N * LL + 8 + a.val
        from encode_exact _ _ haddr, scratch_sq a]

theorem hFits : VumFits N LL U R G :=
  vumFits_of_gate hgate hL2 (by unfold U; norm_num) R G

/-- Every hypothesis of `sConj_runs` at the concrete state. -/
theorem allHypotheses :
    0 < N ∧ 0 < LL ∧ 2 ≤ LL ∧ gate LL U N = true ∧ 6 ≤ U ∧ LL ≤ 17 ∧
      B2 = 2 * 56 ^ (LL - 1) ∧ GB + LL ≤ 2 ^ width N LL ∧
      RB + N * LL + LL < 2 ^ width N LL ∧
      SupIn st LL N U B2 RB GB G R ∧ regVal st uN = N ∧
      regVal st uV = U ∧ regVal st uCntG = CB ∧
      CB + 4 ≤ 2 ^ width N LL ∧
      CntMem st CB (fun a => readCount G a) ∧
      AccMem st (N * LL + 4) (N * LL + 8) (letterSum R) (letterSqSum R) ∧
      VumFits N LL U R G :=
  ⟨hN, hL0, hL2, hgate, hU6, h17, hB2def, hGenW, hReadW, hIn, hNr, hUr,
    hCntGr, hcb4, hCnt, hAcc, hFits⟩

/-- The `(S)` assembly endpoint applied at the concrete state: one run of
`sConjCode` costs at most `L (974 n + 7222) + 669` steps and leaves the
conjunction bit `SconjSmall` in `outOK`. -/
theorem sConj_conclusion :
    ∃ t K, Runs sConjCode st t K ∧ K ≤ LL * (974 * N + 7222) + 669 ∧
      regVal t outOK = (if SconjSmall hL0 hL2 U N G R then 1 else 0) :=
  sConj_runs hN hL0 hL2 st G R CB hgate hU6 h17 B2 RB GB hB2def hGenW hReadW
    hIn hNr hUr hCntGr hcb4 hCnt hAcc hFits

end Q28Instance

open Q28Instance in
#print axioms Q28Instance.allHypotheses

open Q28Instance in
#print axioms Q28Instance.sConj_conclusion
