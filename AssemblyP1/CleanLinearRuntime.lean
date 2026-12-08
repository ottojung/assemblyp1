import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Clean input-linear runtime accounting (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` (round 5, 2026-12-08).
Scope: clean model (`ε = 0`) only. No other noise rates. Statistical
correctness of the filter / selection is out of scope (companion worktrees);
this module formalises the deterministic input-linear algorithm shape and its
worst-case fixed-word operation accounting.

What is formalised here:
* executable input model with no `G`/`B` arguments;
* a numeric MSB-first capped confidence decoder (`decodeCapped`) with a
  proved value (`min s (n+1)`) and proved cost bounds, including the
  no-leading-zero logarithmic bound;
* guard-dependent decode cost (zero on the shortcut branch) with an
  unconditional bound over every branch (shortcut, fallback, main);
* data-dependent work guards (`rmax`, `q`, block splits, large-generator
  caps), all derived from the input;
* parameterised per-character string-primitive costs (`StringPrimitiveBudget`)
  feeding the near-generator placement budget, the shared preprocessing and
  the large-generator enumeration;
* near-generator work bound `O(t L^2 rmax) ≤ O(nL)`;
* large-generator work bound conditional on its explicit work guard, with a
  guard-dependent cost that is `O(1)` when the guard fails;
* candidate-length cap `hmax ≤ n` *derived* from a positive minimum
  representative count (`cmin ≥ 1`), not assumed;
* explicit output length `O(n+L)` on every input, including fallbacks;
* standard string-primitive obligations stated as explicit cost hypotheses
  (suffix tree / Aho–Corasick), not hidden oracles.

Remaining gaps are listed at the end of the file.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLinearRuntime

/-! ## Inputs -/

/-- Clean-model input. No genome length `G` and no ceiling `B` appear.
`readsLen` is the number of reads `n`; `sBits` is the confidence exponent in
MSB-first binary (no leading zeros in the standard representation). -/
structure CleanInput where
  readsLen : ℕ
  readLen : ℕ
  sBits : List Bool
  deriving DecidableEq, Repr

/-! ## Numeric MSB-first capped confidence decoder -/

/-- Numeric value of an MSB-first bit string:
`bitsVal [b₀,b₁…bₖ] = b₀·2^k + b₁·2^(k-1) + … + bₖ`. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + bitsVal bs

theorem bitsVal_lt (bs : List Bool) : bitsVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    have hpos : 0 < 2 ^ bs.length := Nat.pow_pos (by omega : 0 < 2)
    have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
    simp only [bitsVal, List.length_cons, pow_succ]
    nlinarith

/-- MSB-first numeric decoder with saturation at `cap = n+1`: it reads the
bits left to right maintaining `acc`, stops as soon as `acc` reaches the cap,
and returns `(value, bitsRead)`. -/
def decodeGo (n acc : ℕ) : List Bool → ℕ × ℕ
  | [] => (acc, 0)
  | b :: bs =>
    if n < acc then (acc, 0)
    else
      let acc' := min (2 * acc + (if b then 1 else 0)) (n + 1)
      let rest := decodeGo n acc' bs
      (rest.1, rest.2 + 1)

/-- The capped decoder of §1: reads `sBits` MSB-first, never more bits than
needed to decide `s > n`, and reports the number of bits consumed. -/
def decodeCapped (n : ℕ) (bs : List Bool) : ℕ × ℕ := decodeGo n 0 bs

/-- Arithmetic core of the value invariant: capping the running value at
`n+1` does not change the capped value of the whole prefix. -/
theorem min_mul_pow_add (x N v len : ℕ) :
    min (min x N * 2 ^ len + v) N = min (x * 2 ^ len + v) N := by
  by_cases hx : x ≤ N
  · rw [min_eq_left hx]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hx))]
    have hN : N ≤ N * 2 ^ len + v := by
      have hp : 0 < 2 ^ len := by positivity
      have := Nat.le_mul_of_pos_right N hp
      omega
    have hx' : N + 1 ≤ x := by omega
    have hxN : N ≤ x * 2 ^ len + v := by
      have hp : 0 < 2 ^ len := by positivity
      have h1 : (N + 1) * 2 ^ len ≤ x * 2 ^ len := Nat.mul_le_mul_right _ hx'
      have h2 : N + 1 ≤ (N + 1) * 2 ^ len := Nat.le_mul_of_pos_right _ hp
      omega
    rw [min_eq_right hN, min_eq_right hxN]

/-- Value invariant: the capped decoder returns `min (prefix value) (n+1)`. -/
theorem decodeGo_value (n acc : ℕ) (hacc : acc ≤ n + 1) (bs : List Bool) :
    (decodeGo n acc bs).1 = min (acc * 2 ^ bs.length + bitsVal bs) (n + 1) := by
  induction bs generalizing acc with
  | nil => simp [decodeGo, bitsVal]; omega
  | cons b bs ih =>
    unfold decodeGo
    by_cases h : n < acc
    · rw [ite_eq_left h]
      have hacc' : acc = n + 1 := by omega
      have hge : n + 1 ≤ acc * 2 ^ (b :: bs).length + bitsVal (b :: bs) := by
        have hp : 0 < 2 ^ (b :: bs).length := by positivity
        have h1 : acc ≤ acc * 2 ^ (b :: bs).length := Nat.le_mul_of_pos_right acc hp
        omega
      rw [min_eq_right hge, hacc']
    · rw [ite_eq_right h]
      dsimp only
      have hmin : min (2 * acc + (if b then 1 else 0)) (n + 1) ≤ n + 1 :=
        min_le_right _ _
      rw [ih _ hmin, min_mul_pow_add]
      have hcongr : (2 * acc + (if b then 1 else 0)) * 2 ^ bs.length + bitsVal bs
          = acc * 2 ^ (bs.length + 1) +
              ((if b then 1 else 0) * 2 ^ bs.length + bitsVal bs) := by
        rw [pow_succ]; ring
      simp only [bitsVal, List.length_cons]
      rw [hcongr]

/-- The decoder's value is the exact exponent capped at `n+1`. -/
theorem decodeCapped_value (n : ℕ) (bs : List Bool) :
    (decodeCapped n bs).1 = min (bitsVal bs) (n + 1) := by
  unfold decodeCapped
  rw [decodeGo_value n 0 (by omega) bs]
  simp

/-- When the exponent fits (`s ≤ n`) the decoder returns it exactly. -/
theorem decodeCapped_value_of_le {n : ℕ} {bs : List Bool} (h : bitsVal bs ≤ n) :
    (decodeCapped n bs).1 = bitsVal bs := by
  rw [decodeCapped_value, min_eq_left]
  omega

/-- When the exponent exceeds `n` the decoder reports the cap `n+1`
(detecting `s > n` without reading the rest). -/
theorem decodeCapped_value_of_gt {n : ℕ} {bs : List Bool} (h : n < bitsVal bs) :
    (decodeCapped n bs).1 = n + 1 := by
  rw [decodeCapped_value, min_eq_right]
  omega

/-- Unconditional cost bound: never more bits than the encoding has. -/
theorem decodeGo_cost_le_length (n acc : ℕ) (bs : List Bool) :
    (decodeGo n acc bs).2 ≤ bs.length := by
  induction bs generalizing acc with
  | nil => simp [decodeGo]
  | cons b bs ih =>
    unfold decodeGo
    split
    · simp
    · simp only
      exact Nat.succ_le_succ (ih _)

theorem decodeCapped_cost_le_length (n : ℕ) (bs : List Bool) :
    (decodeCapped n bs).2 ≤ bs.length :=
  decodeGo_cost_le_length n 0 bs

/-- Logarithmic cost once the running value is at least `2^j`: the decoder
stops within `k` further bits when `2^(j+k) > n`. -/
theorem decodeGo_cost_le_pow (n : ℕ) :
    ∀ (k j acc : ℕ) (bs : List Bool), 2 ^ j ≤ acc → n < 2 ^ (j + k) →
      (decodeGo n acc bs).2 ≤ k := by
  intro k
  induction k with
  | zero =>
    intro j acc bs hacc hn
    have hlt : n < acc := lt_of_lt_of_le hn hacc
    cases bs with
    | nil => simp [decodeGo]
    | cons b bs => simp [decodeGo, hlt]
  | succ k ih =>
    intro j acc bs hacc hn
    cases bs with
    | nil => simp [decodeGo]
    | cons b bs =>
      unfold decodeGo
      by_cases h : n < acc
      · rw [ite_eq_left h]
        simp
      · rw [ite_eq_right h]
        dsimp only
        by_cases hsmall : n + 1 < 2 ^ (j + 1)
        · -- the cap is reached at once: the rest costs nothing
          have hmin : min (2 * acc + (if b then 1 else 0)) (n + 1) = n + 1 := by
            apply min_eq_right
            have h2 : 2 ^ (j + 1) ≤ 2 * acc := by
              have h3 := Nat.mul_le_mul_left 2 hacc
              rw [pow_succ, Nat.mul_comm (2 ^ j) 2]
              exact h3
            omega
          have hstop : (decodeGo n (n + 1) bs).2 = 0 := by
            cases bs with
            | nil => simp [decodeGo]
            | cons b bs => simp [decodeGo]
          rw [hmin, hstop]
          omega
        · have hge : 2 ^ (j + 1) ≤ n + 1 := by omega
          have hacc' : 2 ^ (j + 1) ≤ min (2 * acc + (if b then 1 else 0)) (n + 1) := by
            apply Nat.le_min.mpr
            refine ⟨?_, hge⟩
            have h3 := Nat.mul_le_mul_left 2 hacc
            rw [pow_succ, Nat.mul_comm (2 ^ j) 2]
            omega
          have hk : j + (k + 1) = (j + 1) + k := by omega
          rw [hk] at hn
          exact Nat.succ_le_succ (ih (j + 1) _ bs hacc' hn)

/-- No-leading-zero cost: a bit string whose first bit is `1` is decoded in
at most `log₂ n + 2` word operations. -/
theorem decodeCapped_cost_le_log (n : ℕ) (bs : List Bool) (hn : 0 < n) :
    (decodeCapped n (true :: bs)).2 ≤ Nat.log 2 n + 2 := by
  unfold decodeCapped
  unfold decodeGo
  rw [ite_eq_right (Nat.not_lt_zero n)]
  dsimp only
  have hmin : min (2 * 0 + (if true then 1 else 0)) (n + 1) = 1 := by
    have h1 : (if true then (1:ℕ) else 0) = 1 := rfl
    rw [h1, min_eq_left (by omega : (1:ℕ) ≤ n + 1)]
  rw [hmin]
  have hk : n < 2 ^ (0 + (Nat.log 2 n + 1)) := by
    simpa using Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hcost := decodeGo_cost_le_pow n (Nat.log 2 n + 1) 0 1 bs (by omega) hk
  omega

/-- Confidence encoded with a bounded exponent (`length ≤ log₂(n+2)+1`):
the decoder costs `O(log n) ≤ n + 5` word operations. This is the explicit
bounded-encoding convention; without it the encoding length is charged
additively (see `costAlong_le`). -/
theorem decodeCapped_cost_le_of_bounded (n : ℕ) (bs : List Bool)
    (h : bs.length ≤ Nat.log 2 (n + 2) + 1) :
    (decodeCapped n bs).2 ≤ n + 5 := by
  have h1 := decodeCapped_cost_le_length n bs
  have h2 : Nat.log 2 (n + 2) + 1 ≤ n + 5 := by
    have := Nat.log2_le_self (n + 2)
    rw [Nat.log2_eq_log_two] at this
    omega
  omega

/-! ## Branch structure and guard-dependent decode cost -/

/-- Branch actually taken by the cheap guards. -/
inductive Branch where
  | shortcut
  | fallback
  | main
  deriving DecidableEq, Repr

/-- Guard-dependent decode cost: the shortcut test uses no confidence bits,
so its decode cost is zero; the fallback and main branches pay the actual
capped-decoder cost. -/
def decodeStageCost (n : ℕ) (sBits : List Bool) : Branch → ℕ
  | .shortcut => 0
  | .fallback => (decodeCapped n sBits).2
  | .main => (decodeCapped n sBits).2

/-- Unconditional guard-dependent bound: at most the encoding length on
every branch. -/
theorem decodeStageCost_le_length (n : ℕ) (sBits : List Bool) (b : Branch) :
    decodeStageCost n sBits b ≤ sBits.length := by
  cases b with
  | shortcut => exact Nat.zero_le _
  | fallback => exact decodeCapped_cost_le_length n sBits
  | main => exact decodeCapped_cost_le_length n sBits

/-- For a standard (no-leading-zero) encoding, every branch's decode cost is
`≤ log₂ n + 2`. -/
theorem decodeStageCost_le_log (n : ℕ) (bs : List Bool) (hn : 0 < n)
    (b : Branch) :
    decodeStageCost n (true :: bs) b ≤ Nat.log 2 n + 2 := by
  cases b with
  | shortcut => exact Nat.zero_le _
  | fallback => exact decodeCapped_cost_le_log n bs hn
  | main => exact decodeCapped_cost_le_log n bs hn

/-! ## Blocks -/

/-- Three disjoint blocks `n1 = n2 = ⌊n/3⌋`, `n3 = n - 2⌊n/3⌋`. -/
def splitBlocks (n : ℕ) : ℕ × ℕ × ℕ :=
  (n / 3, n / 3, n - 2 * (n / 3))

theorem splitBlocks_sum (n : ℕ) :
    (splitBlocks n).1 + (splitBlocks n).2.1 + (splitBlocks n).2.2 = n := by
  unfold splitBlocks
  simp only
  omega

theorem splitBlocks_le (n : ℕ) :
    (splitBlocks n).1 ≤ n ∧ (splitBlocks n).2.1 ≤ n ∧ (splitBlocks n).2.2 ≤ n := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold splitBlocks <;> simp only
  · exact Nat.div_le_self n 3
  · exact Nat.div_le_self n 3
  · omega

/-! ## Near-generator guards -/

/-- Number of disjoint index pairs drawn from the first block: `q = 32 t`. -/
def nearQ (t : ℕ) : ℕ := 32 * t

/-- Near cap `rmax = min (⌊L/2⌋) (⌊n / (L t)⌋)`. Entirely input-derived.
`Nat` division by zero is `0`, so no partiality. -/
def nearRmax (L n t : ℕ) : ℕ := min (L / 2) (n / (L * t))

theorem nearRmax_le_half (L n t : ℕ) : nearRmax L n t ≤ L / 2 :=
  Nat.min_le_left _ _

theorem nearRmax_le_div (L n t : ℕ) : nearRmax L n t ≤ n / (L * t) :=
  Nat.min_le_right _ _

/-- Key work-cap inequality: `rmax * (L * t) ≤ n`. This is what converts
`O(t L^2 rmax)` into `O(nL)`. -/
theorem nearRmax_mul_le (L n t : ℕ) : nearRmax L n t * (L * t) ≤ n := by
  unfold nearRmax
  by_cases h : L * t = 0
  · simp [h]
  · calc min (L / 2) (n / (L * t)) * (L * t)
        ≤ (n / (L * t)) * (L * t) :=
          Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      _ ≤ n := Nat.div_mul_le_self n (L * t)

/-- Candidate heights stay within `3L` (`h ≤ L + rmax ≤ 3L/2` in fact). -/
theorem nearHeight_le (L n t : ℕ) : L + nearRmax L n t ≤ 3 * L := by
  have h := nearRmax_le_half L n t
  have := Nat.div_le_self L 2
  omega

/-- Number of displacements `d ∈ [h-L, L]` at fixed `h ≥ L+1`:
`2L - h + 1` (truncated subtraction is exact in this range). -/
def displacementsPerH (L h : ℕ) : ℕ := 2 * L - h + 1

theorem displacementsPerH_le (L h : ℕ) (hL : L + 1 ≤ h) (hh : h ≤ L + L / 2) :
    displacementsPerH L h ≤ L := by
  unfold displacementsPerH
  omega

/-! ## Parameterised string-primitive costs -/

/-- Explicit per-character cost parameters for the string primitives used by
the algorithm. These are the **implementation obligations** of §6 of the
note, not hidden oracles:

* `cTrie`: deterministic fixed-alphabet trie / Aho–Corasick build and
  failure links, per input base (Aho–Corasick, CACM 1975);
* `cScan`: scanning one text character through the shared dictionary, per
  character (at most one length-`L` output per end position because
  terminals are distinct and equal-length);
* `cST`: building/scanning a suffix tree of a candidate's doubled word, per
  character (Ukkonen, Algorithmica 1995, fixed alphabet);
* `cCover`: comparing/covering one position during near placement and
  candidate validation, per position.

No Mathlib `v4.34.0` implementation of these primitives is imported; the
linear bounds are hypotheses (`StringPrimitiveBudget`) and the theorems below
are conditional on them. -/
structure StringPrimitiveBudget where
  cTrie : ℕ
  cScan : ℕ
  cST : ℕ
  cCover : ℕ

/-- Per-position factor for one near placement: cover check `h`, dictionary
scan of the doubled word `2h`, suffix tree of the doubled word `2h`. -/
def primFactor (P : StringPrimitiveBudget) : ℕ :=
  P.cCover + 2 * P.cScan + 2 * P.cST

/-- Per-placement word-op budget: `K * h ≤ K * 3L` by `nearHeight_le`. -/
def perPlacementBound (P : StringPrimitiveBudget) (L : ℕ) : ℕ :=
  primFactor P * (3 * L)

/-- Number of `(pair, h, displacement)` placements: `q * rmax * L`
(each `h` has at most `L` displacements by `displacementsPerH_le`). -/
def nearPlacementBound (L n t : ℕ) : ℕ := nearQ t * nearRmax L n t * L

/-- Total near-generator cost bound: placements times per-placement budget. -/
def nearCost (P : StringPrimitiveBudget) (L n t : ℕ) : ℕ :=
  nearPlacementBound L n t * perPlacementBound P L

/-- Core input-linear inequality for the near generator:
`nearCost ≤ 96 * K * n * L`, where `K = primFactor P`.
Proof: `nearCost = (32t·rmax·L)·(K·3L) = 96K·L·(rmax·(L·t)) ≤ 96K·L·n`. -/
theorem nearCost_le (P : StringPrimitiveBudget) (L n t : ℕ) :
    nearCost P L n t ≤ 96 * primFactor P * n * L := by
  unfold nearCost nearPlacementBound perPlacementBound nearQ
  have hcap := nearRmax_mul_le L n t
  have heq : 32 * t * nearRmax L n t * L * (primFactor P * (3 * L))
      = 96 * primFactor P * L * (nearRmax L n t * (L * t)) := by ring
  rw [heq]
  calc 96 * primFactor P * L * (nearRmax L n t * (L * t))
      ≤ 96 * primFactor P * L * n := Nat.mul_le_mul_left _ hcap
    _ = 96 * primFactor P * n * L := by ring

/-- If the near cap is zero (too few reads), the near generator costs
nothing. -/
theorem nearCost_zero_of_rmax_zero (P : StringPrimitiveBudget) (L n t : ℕ)
    (h : nearRmax L n t = 0) : nearCost P L n t = 0 := by
  unfold nearCost nearPlacementBound
  rw [h]
  simp

/-! ## Shared preprocessing -/

/-- Shared preprocessing: trie build plus one full dictionary scan over the
`n·L` input bases, and `O(1)` guard arithmetic. -/
def preprocCost (P : StringPrimitiveBudget) (n L : ℕ) : ℕ :=
  (P.cTrie + P.cScan) * (n * L) + 4

/-! ## Large generator: guards and guard-dependent cost -/

/-- Statistical enable guard: `min(n1,n2) ≥ K L^2 t` (here `n1 = n2 = n/3`).
`K` is an absolute constant chosen for concentration. -/
def largeStatGuard (n L t K : ℕ) : Prop := K * L ^ 2 * t ≤ n / 3

/-- Work guard of §4: `hmax * (|E| + ⌈log₂(n+L+2)⌉) ≤ K' n L`.
Computed in `O(1)` word ops after histogram preprocessing; it is a
worst-case work cap, not a statistical stopping criterion. -/
def largeWorkGuard (hmax Ecard logN n L K' : ℕ) : Prop :=
  hmax * (Ecard + logN) ≤ K' * n * L

/-- The work guard is a decidable inequality, exposed so that `if` on the
guard elaborates (instance search does not unfold the definition). -/
instance largeWorkGuard_decidable (hmax Ecard logN n L K' : ℕ) :
    Decidable (largeWorkGuard hmax Ecard logN n L K') :=
  inferInstanceAs (Decidable (hmax * (Ecard + logN) ≤ K' * n * L))

/-- Large-generator enumeration cost model: `8·hmax·|E|` (rounding and chain
propagation per height) `+ 8·hmax·logN` (bounded-word scoring arithmetic).
The single final Euler spelling (`O(hmax + |E|·L)`) is absorbed in the same
budget. Constants are explicit accounting choices. -/
def largeCost (hmax Ecard logN : ℕ) : ℕ :=
  8 * hmax * Ecard + 8 * hmax * logN

theorem largeCost_le_of_guard {hmax Ecard logN n L K' : ℕ}
    (h : largeWorkGuard hmax Ecard logN n L K') :
    largeCost hmax Ecard logN ≤ 8 * K' * n * L := by
  unfold largeCost largeWorkGuard at *
  have heq : 8 * hmax * Ecard + 8 * hmax * logN = 8 * (hmax * (Ecard + logN)) := by
    ring
  rw [heq]
  calc 8 * (hmax * (Ecard + logN))
      ≤ 8 * (K' * n * L) := Nat.mul_le_mul_left 8 h
    _ = 8 * K' * n * L := by ring

/-- Fixed-point log table for the large generator: at most `hmax` entries,
`O(log(n+L+2))` word ops each. Paid only when the work guard passes. -/
def largeLogTableCost (hmax n L C₁ : ℕ) : ℕ :=
  hmax * (C₁ * (Nat.log 2 (n + L + 2) + 1))

/-- Combined large cost (enumeration + log table) under the work guard:
`≤ (8 + C₁) · (K' n L)`. -/
theorem largeTotal_le_of_guard {hmax Ecard n L K' C₁ : ℕ}
    (h : largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K') :
    largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1) +
      largeLogTableCost hmax n L C₁ ≤ (8 + C₁) * (K' * n * L) := by
  unfold largeCost largeLogTableCost largeWorkGuard at *
  set lg := Nat.log 2 (n + L + 2) + 1 with hlg
  have heq : 8 * hmax * Ecard + 8 * hmax * lg + hmax * (C₁ * lg) + C₁ * hmax * Ecard
      = (8 + C₁) * (hmax * (Ecard + lg)) := by ring
  have hle : 8 * hmax * Ecard + 8 * hmax * lg + hmax * (C₁ * lg)
      ≤ 8 * hmax * Ecard + 8 * hmax * lg + hmax * (C₁ * lg) + C₁ * hmax * Ecard :=
    Nat.le_add_right _ _
  rw [heq] at hle
  exact le_trans hle (Nat.mul_le_mul_left _ h)

/-- Guard-dependent actual large cost: if the work guard passes, the full
enumeration plus log table; otherwise only the guard evaluation. -/
def largeBranchCost (hmax Ecard n L K' C₁ : ℕ) : ℕ :=
  if largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K'
  then largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1) +
    largeLogTableCost hmax n L C₁
  else 1

/-- Unconditional bound for the guard-dependent large cost:
`≤ (8 + C₁)·K'·n·L + 1` on every input. -/
theorem largeBranchCost_le (hmax Ecard n L K' C₁ : ℕ) :
    largeBranchCost hmax Ecard n L K' C₁ ≤ (8 + C₁) * (K' * n * L) + 1 := by
  unfold largeBranchCost
  by_cases h : largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K'
  · rw [ite_eq_left h]
    exact le_trans (largeTotal_le_of_guard h) (Nat.le_add_right _ _)
  · rw [ite_eq_right h]
    omega

/-! ## Near log table -/

/-- Near log table: at most `⌊3L/2⌋` entries (heights `≤ 3L/2`), each
`O(log(n+L+2))` word ops. -/
def nearLogTableCost (L n C₁ : ℕ) : ℕ :=
  (3 * L / 2) * (C₁ * (Nat.log 2 (n + L + 2) + 1))

/-- On the main branch `n ≥ 64L`, so `log(n+L+2)+1 ≤ 3n` and the near log
table costs `≤ 9·C₁·n·L`. -/
theorem nearLogTableCost_le (L n C₁ : ℕ) (hL : 2 ≤ L) (hLn : L ≤ n) :
    nearLogTableCost L n C₁ ≤ 9 * C₁ * n * L := by
  unfold nearLogTableCost
  -- `2n+2 < 2^(n+1)` for `n ≥ 2`, hence `log₂(n+L+2) < n+1`.
  have h2n : 2 * n + 2 < 2 ^ (n + 1) := by
    have hmain : ∀ k, 2 * k + 6 < 2 ^ (k + 2) * 2 := by
      intro k
      induction k with
      | zero => norm_num
      | succ m ih =>
        have hpow : (2:ℕ) ^ (m + 1 + 2) * 2 = 2 ^ (m + 2) * 2 * 2 := by ring
        have hA : 0 < 2 ^ (m + 2) * 2 := by positivity
        rw [hpow]
        nlinarith
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [hk]
    have h := hmain k
    have hpow : (2:ℕ) ^ (k + 2 + 1) = 2 ^ (k + 2) * 2 := pow_succ _ _
    rw [hpow]
    omega
  have hlog : Nat.log 2 (n + L + 2) + 1 ≤ 3 * n := by
    have hlt : Nat.log 2 (n + L + 2) < n + 1 := by
      apply Nat.log_lt_of_lt_pow (by omega : n + L + 2 ≠ 0)
      calc n + L + 2 ≤ 2 * n + 2 := by omega
        _ < 2 ^ (n + 1) := h2n
    omega
  calc (3 * L / 2) * (C₁ * (Nat.log 2 (n + L + 2) + 1))
      ≤ (3 * L) * (C₁ * (3 * n)) := by
        apply Nat.mul_le_mul
        · omega
        · exact Nat.mul_le_mul_left C₁ hlog
    _ = 9 * C₁ * n * L := by ring

/-! ## Candidate-length cap derived from a positive minimum count -/

/-- Integer upper end of the candidate-length interval from the minimum
representative count `cmin` over `n2` second-block reads: with empirical
minimum `m = cmin/n2`, `⌊1.1/m⌋ = ⌊11·n2/(10·cmin)⌋`. -/
def largeHmax (n2 cmin : ℕ) : ℕ := 11 * n2 / (10 * cmin)

/-- A positive minimum count (`cmin ≥ 1`, guaranteed since counts are
integers and `m > 0`) caps candidate lengths by `n` when `3·n2 ≤ n`.
This *derives* the `hmax ≤ n` cap used by the output-length bound. -/
theorem largeHmax_le (n2 cmin n : ℕ) (hc : 1 ≤ cmin) (hn2 : 3 * n2 ≤ n) :
    largeHmax n2 cmin ≤ n := by
  unfold largeHmax
  have h1 : 11 * n2 / (10 * cmin) ≤ 11 * n2 / 10 :=
    Nat.div_le_div_left (by omega : 10 ≤ 10 * cmin) (by omega : 0 < 10)
  have h2 : 11 * n2 / 10 ≤ n := by omega
  exact le_trans h1 h2

/-- Specialisation to the actual block split: `n2 = n/3`. -/
theorem largeHmax_split_le (n cmin : ℕ) (hc : 1 ≤ cmin) :
    largeHmax (n / 3) cmin ≤ n :=
  largeHmax_le _ _ _ hc (by omega)

/-! ## Total guard-dependent cost over all branches -/

/-- Uniform constant of the total bound (sums the primitive constants, the
near factor, the log-table constant and the large-guard constant). -/
def totalConst (P : StringPrimitiveBudget) (K' C₁ : ℕ) : ℕ :=
  P.cScan + P.cTrie + 96 * primFactor P + 9 * C₁ + (8 + C₁) * K' + 6

/-- Actual word-operation cost along a branch, with the real capped decoder
and the guard-dependent large cost. -/
def costAlong (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard K' C₁ : ℕ) : Branch → ℕ
  | .shortcut => P.cScan * (n * L) + L
  | .fallback => (decodeCapped n sBits).2 + L
  | .main =>
    (decodeCapped n sBits).2 + preprocCost P n L + nearCost P L n t +
      nearLogTableCost L n C₁ + largeBranchCost hmax Ecard n L K' C₁ + (n + L)

/-- **Unconditional input-linear bound on every branch**, including the
shortcut and fallback paths, with the confidence encoding charged additively
(`sBits.length`): on the main branch (`n ≥ 64L`) every component is linear. -/
theorem costAlong_le (P : StringPrimitiveBudget) (sBits : List Bool)
    (n L t hmax Ecard K' C₁ : ℕ) (hL : 2 ≤ L) (hn : 64 * L ≤ n)
    (b : Branch) :
    costAlong P sBits n L t hmax Ecard K' C₁ b ≤
      totalConst P K' C₁ * (n * L) + sBits.length + L := by
  have hnL : 1 ≤ n * L := by nlinarith
  cases b with
  | shortcut =>
    simp only [costAlong]
    have hcs : P.cScan ≤ totalConst P K' C₁ := by unfold totalConst; omega
    have := Nat.mul_le_mul_right (n * L) hcs
    omega
  | fallback =>
    simp only [costAlong]
    have hd := decodeCapped_cost_le_length n sBits
    omega
  | main =>
    simp only [costAlong]
    have hd := decodeCapped_cost_le_length n sBits
    have hpre : preprocCost P n L ≤ (P.cTrie + P.cScan) * (n * L) + 4 := by
      unfold preprocCost
      have := Nat.mul_le_mul_right (n * L) (show P.cTrie ≤ P.cTrie + P.cScan by omega)
      omega
    have hnear := nearCost_le P L n t
    have hlog := nearLogTableCost_le L n C₁ hL (by omega)
    have hlarge := largeBranchCost_le hmax Ecard n L K' C₁
    have hmain : (decodeCapped n sBits).2 + preprocCost P n L + nearCost P L n t +
        nearLogTableCost L n C₁ + largeBranchCost hmax Ecard n L K' C₁ + (n + L)
        ≤ sBits.length + ((P.cTrie + P.cScan) * (n * L) + 4) +
          96 * primFactor P * n * L + 9 * C₁ * n * L +
          ((8 + C₁) * (K' * n * L) + 1) + (n + L) := by omega
    have hfinal : sBits.length + ((P.cTrie + P.cScan) * (n * L) + 4) +
          96 * primFactor P * n * L + 9 * C₁ * n * L +
          ((8 + C₁) * (K' * n * L) + 1) + (n + L)
        ≤ totalConst P K' C₁ * (n * L) + sBits.length + L := by
      unfold totalConst
      have h1 : n ≤ n * L := by nlinarith
      have h2 : 5 ≤ 5 * (n * L) := by nlinarith
      nlinarith
    exact le_trans hmain hfinal

/-! ## Explicit output -/

/-- Output shapes: every branch materialises an explicit word, never a bare
count vector or length. -/
inductive CleanOutput : Type where
  | fallback
  | shortcut
  | near
  | large
  deriving DecidableEq, Repr

/-- Output length on each path: fallback/shortcut `L`, near `L + rmax`
(`≤ 3L/2`), large `hmax`. -/
def outputLen (out : CleanOutput) (L n hmax : ℕ) : ℕ :=
  match out with
  | .fallback => L
  | .shortcut => L
  | .near => L + nearRmax L n 1
  | .large => hmax

/-- Every output has length `≤ n + L` (`hmax ≤ n` is derived in
`largeHmax_split_le`). -/
theorem outputLen_le {out : CleanOutput} {n L hmax : ℕ} (hmaxLe : hmax ≤ n) :
    outputLen out L n hmax ≤ n + L := by
  cases out with
  | fallback => simp only [outputLen]; omega
  | shortcut => simp only [outputLen]; omega
  | near =>
    simp only [outputLen]
    have hrmax : nearRmax L n 1 ≤ n := by
      calc nearRmax L n 1 ≤ n / (L * 1) := nearRmax_le_div L n 1
        _ ≤ n := Nat.div_le_self n _
    omega
  | large => simp only [outputLen]; omega

/-- Output bound with the candidate cap derived from `cmin ≥ 1`. -/
theorem outputLen_le_of_minCount {out : CleanOutput} {n L cmin : ℕ}
    (hc : 1 ≤ cmin) :
    outputLen out L n (largeHmax (n / 3) cmin) ≤ n + L :=
  outputLen_le (largeHmax_split_le n cmin hc)

/-! ## Word size -/

/-- Word-size sufficiency: with `W = log₂(nL+L+2) + 8`, every counter
(`n`, `L`, `nL`, `hmax ≤ n`, table indices `≤ n+L+2`) fits in a constant
number of `W`-bit words. All arithmetic in §§1–4 is on values `< 2^(2W)`,
i.e. at most two words. -/
theorem wordSize_sufficient (n L : ℕ) :
    n * L + L + 2 < 2 ^ (Nat.log 2 (n * L + L + 2) + 8) := by
  have hb : 1 < 2 := by omega
  have h1 : n * L + L + 2 < 2 ^ ((Nat.log 2 (n * L + L + 2)).succ) :=
    Nat.lt_pow_succ_log_self hb _
  have hle : (Nat.log 2 (n * L + L + 2)).succ ≤ Nat.log 2 (n * L + L + 2) + 8 := by
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hle)

/-- Counters fit in the input-size word bound for `n ≥ 1`, `L ≥ 2`. -/
theorem counters_fit (n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) :
    n ≤ n * L + L + 2 ∧ L ≤ n * L + L + 2 := by
  have h1 : n * 2 ≤ n * L := Nat.mul_le_mul_left n hL
  constructor <;> omega

/-! ## Remaining gaps (not closed here)

* (G1) Statistical correctness: shortcut risk, coverage `(2/3)^q`,
  concentration (`m ∈ [0.99,1.01]/G`), Hellinger separation and the
  `7δ/16` union bound are paper proofs in §§1–5 of the note and are not
  formalised here.
* (G2) Fixed-point log precision: the `≤ 1/8` total score-error claim for
  the `b = 40⌈log₂(nL+L+2)⌉` fractional-bit series is an analytic bound,
  not kernel-checked here; only its work budget is bounded.
* (G3) String-primitive implementations: the linear bounds are hypotheses in
  `StringPrimitiveBudget` (Ukkonen 1995; Aho–Corasick 1975). No Mathlib
  implementation is claimed or imported. The per-placement factor uses
  `cCover + 2·cScan + 2·cST` for one height-`h` placement (cover `h`,
  doubled-word scan `2h`, doubled-word suffix tree `2h`).
* (G4) Lower bound (`N*` order `B^2(B-L)/L·log(1/δ)`) and minimax
  competitiveness (`NA ≤ C·N*`) are statistical statements for the
  companion `selection`/`lower` worktrees, not this runtime module.
* (G5) The bounded-confidence-encoding convention
  (`sBits.length ≤ log₂(n+2)+1`) is an explicit hypothesis
  (`decodeCapped_cost_le_of_bounded`); without it the encoding length is
  charged additively in `costAlong_le`.
-/

#print axioms decodeCapped_value
#print axioms decodeCapped_value_of_le
#print axioms decodeCapped_value_of_gt
#print axioms decodeCapped_cost_le_length
#print axioms decodeCapped_cost_le_log
#print axioms decodeCapped_cost_le_of_bounded
#print axioms decodeStageCost_le_length
#print axioms decodeStageCost_le_log
#print axioms splitBlocks_sum
#print axioms nearRmax_mul_le
#print axioms nearCost_le
#print axioms nearLogTableCost_le
#print axioms largeCost_le_of_guard
#print axioms largeTotal_le_of_guard
#print axioms largeBranchCost_le
#print axioms largeHmax_split_le
#print axioms costAlong_le
#print axioms outputLen_le_of_minCount
#print axioms wordSize_sufficient

/-! ## Guard audit

Each guard of the cost model is checked against the condition it is supposed
to encode. Guards are decided before the work they gate, so a failing guard
turns the gated work into `O(1)`. -/

/-- Audit: the statistical large guard is exactly the block-size condition
`min n1 n2 ≥ K L² t` (both first blocks hold `n/3` reads). -/
theorem largeStatGuard_iff_blocks (n L t K : ℕ) :
    largeStatGuard n L t K ↔
      K * L ^ 2 * t ≤ min (splitBlocks n).1 (splitBlocks n).2.1 := by
  unfold largeStatGuard splitBlocks
  rw [min_self]

/-- Audit: the near pair budget `2q` is taken from the first block, so its
guard is `64 t ≤ n/3`. -/
theorem nearPairGuard_iff (n t : ℕ) :
    2 * nearQ t ≤ (splitBlocks n).1 ↔ 64 * t ≤ n / 3 := by
  unfold nearQ splitBlocks
  constructor <;> intro h <;> omega

/-- Audit: the work guard is decided before enumeration; when it fails the
large branch costs exactly one guard evaluation. -/
theorem largeBranchCost_eq_one_of_not_guard {hmax Ecard n L K' C₁ : ℕ}
    (h : ¬ largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K') :
    largeBranchCost hmax Ecard n L K' C₁ = 1 := by
  unfold largeBranchCost
  rw [ite_eq_right h]

/-- Audit: when the work guard passes, the large branch costs exactly the
enumeration plus the log table. -/
theorem largeBranchCost_eq_of_guard {hmax Ecard n L K' C₁ : ℕ}
    (h : largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K') :
    largeBranchCost hmax Ecard n L K' C₁ =
      largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1) +
        largeLogTableCost hmax n L C₁ := by
  unfold largeBranchCost
  rw [ite_eq_left h]

/-- Audit: the confidence decoder is not run on the shortcut branch. -/
theorem decodeStageCost_shortcut (n : ℕ) (sBits : List Bool) :
    decodeStageCost n sBits .shortcut = 0 := rfl

/-- Audit: the confidence decoder is charged on the fallback and main
branches. -/
theorem decodeStageCost_fallback (n : ℕ) (sBits : List Bool) :
    decodeStageCost n sBits .fallback = (decodeCapped n sBits).2 := rfl

#print axioms largeStatGuard_iff_blocks
#print axioms nearPairGuard_iff
#print axioms largeBranchCost_eq_one_of_not_guard
#print axioms largeBranchCost_eq_of_guard

end AssemblyP1.CleanLinearRuntime
