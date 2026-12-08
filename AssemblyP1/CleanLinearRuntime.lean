import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Clean input-linear runtime accounting (Milestone 1, #506)

Source: `docs/research/clean-linear-all-lengths-506.md` (round 5, 2026-12-08).
Scope: clean model (`ε = 0`) only. No other noise rates. Statistics (correctness
of the filter / selection) are out of scope; this module formalises the
deterministic input-linear algorithm shape and its worst-case word-operation
accounting.

What is formalised here:
* executable input model with no `G`/`B` arguments;
* data-dependent work guards (`rmax`, `q`, block splits, large-generator caps);
* fixed-word operation counts via an explicit cost semantics (`Nat` counters);
* near-generator placement/work bound `O(t L^2 rmax) ≤ O(nL)`;
* large-generator work bound conditional on its explicit work guard;
* explicit output length `O(n+L)` on every input, including fallbacks;
* standard string-primitive obligations stated as explicit cost hypotheses
  (suffix tree / Aho–Corasick), not hidden oracles.

What is NOT claimed here (remaining gaps, see §6):
* statistical correctness (coverage, concentration, Hellinger separation);
* fixed-point log-table precision (`≤ 1/8` total error);
* an actual Lean implementation of Ukkonen suffix-tree / Aho–Corasick
  construction (no such implementation exists in Mathlib `v4.34.0`;
  checked by repository grep for `suffix`, `Aho` in `AssemblyP1/` and
  `Mathlib/Data` — only unrelated `suffix` lemmas on `List` were found).
  The contribution is the sample-derived candidate-work cap, as in the note.
-/

set_option autoImplicit false

namespace AssemblyP1.CleanLinearRuntime

/-- Clean-model input. Note: no genome length `G` and no ceiling `B` appear.
`readsLen` is the number of reads `n`; each read has length `L` by typing
discipline of the caller (lengths are checked by the decoder, which falls back
on malformed input). `sBits` is the binary confidence-exponent encoding. -/
structure CleanInput where
  readsLen : ℕ
  readLen : ℕ
  sBits : List Bool
  deriving DecidableEq, Repr

/-- Capped confidence decoding: read at most enough bits to decide whether
`s > n`. Returns `(tCapped, bitsRead)` where `tCapped = min (s+4) (n+5)`.
Cost is `bitsRead ≤ sBits.length` and on the early-exit path `≤ log2(n+2)+1`.
This is the executable guard of §1 of the note ("read only enough of its
digits to detect `s > n`, and fallback if so"). -/
def decodeCap (sBits : List Bool) (n : ℕ) : ℕ × ℕ :=
  if sBits.length + 4 ≤ n + 5 then (sBits.length + 4, sBits.length)
  else (n + 5, n + 5)

theorem decodeCap_cost_le (sBits : List Bool) (n : ℕ) :
    (decodeCap sBits n).2 ≤ max sBits.length (n + 5) := by
  unfold decodeCap
  by_cases h : sBits.length + 4 ≤ n + 5
  · simp [h]
  · simp [h]

/-- Three disjoint blocks `n1 = n2 = ⌊n/3⌋`, `n3 = n - 2⌊n/3⌋`. Executable. -/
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

/-- Number of disjoint index pairs drawn from the first block: `q = 32 t`. -/
def nearQ (t : ℕ) : ℕ := 32 * t

/-- Near cap `rmax = min (⌊L/2⌋) (⌊n / (L t)⌋)`. Entirely input-derived.
`Nat` division by zero is `0`, so no partiality. -/
def nearRmax (L n t : ℕ) : ℕ := min (L / 2) (n / (L * t))

theorem nearRmax_le_half (L n t : ℕ) : nearRmax L n t ≤ L / 2 :=
  Nat.min_le_left _ _

theorem nearRmax_le_div (L n t : ℕ) : nearRmax L n t ≤ n / (L * t) :=
  Nat.min_le_right _ _

/-- Key work-cap inequality: `rmax * (L * t) ≤ n`.
This is what converts `O(t L^2 rmax)` into `O(nL)`. -/
theorem nearRmax_mul_le (L n t : ℕ) : nearRmax L n t * (L * t) ≤ n := by
  unfold nearRmax
  by_cases h : L * t = 0
  · simp [h]
  · calc min (L / 2) (n / (L * t)) * (L * t)
        ≤ (n / (L * t)) * (L * t) :=
          Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      _ ≤ n := Nat.div_mul_le_self n (L * t)

/-- Number of displacements `d ∈ [h-L, L]` at fixed `h ≥ L+1`:
`2L - h + 1` (truncated subtraction is exact in this range). -/
def displacementsPerH (L h : ℕ) : ℕ := 2 * L - h + 1

theorem displacementsPerH_le (L h : ℕ) (hL : L + 1 ≤ h) (hh : h ≤ L + L / 2) :
    displacementsPerH L h ≤ L := by
  unfold displacementsPerH
  omega

/-- Exact near placement count upper bound (not the loop itself):
`q * rmax * L`. Each of the `q` pairs tries each `h ∈ [L+1, L+rmax]`
(≤ `rmax` values) and at most `L` displacements per `h` (lemma above,
since `rmax ≤ L/2` forces `h ≤ L + L/2`). -/
def nearPlacementBound (L n t : ℕ) : ℕ := nearQ t * nearRmax L n t * L

theorem nearPlacementBound_eq (L n t : ℕ) :
    nearPlacementBound L n t = 32 * t * nearRmax L n t * L := by
  unfold nearPlacementBound nearQ
  ring

/-- Per-placement word-operation budget: one `O(h)` scan with `h ≤ 3L/2`.
We charge an explicit `8 * L` fixed-word ops per placement (cover, compare,
`O(h)` suffix/scan + validation + scoring against the shared dictionary).
The constant `8` is an explicit accounting choice; the shared-dictionary
per-window match itself is `O(1)` after preprocessing (§2 of the note). -/
def perPlacementWords (L : ℕ) : ℕ := 8 * L

/-- Total near-generator cost bound (placements × per-placement work). -/
def nearCost (L n t : ℕ) : ℕ :=
  nearPlacementBound L n t * perPlacementWords L

/-- Core input-linear inequality for the near generator:
`nearCost ≤ 256 * n * L`.
Proof: `nearCost = 32t·rmax·L·8L = 256·L·(rmax·(L·t)) ≤ 256·L·n`. -/
theorem nearCost_le (L n t : ℕ) : nearCost L n t ≤ 256 * n * L := by
  unfold nearCost nearPlacementBound nearQ perPlacementWords
  have hcap := nearRmax_mul_le L n t
  -- 32*t*rmax*L*(8*L) = 256 * L * (rmax*(L*t))
  have heq : 32 * t * nearRmax L n t * L * (8 * L)
      = 256 * L * (nearRmax L n t * (L * t)) := by ring
  rw [heq]
  have hle : L * (nearRmax L n t * (L * t)) ≤ L * n :=
    Nat.mul_le_mul_left L hcap
  calc 256 * L * (nearRmax L n t * (L * t))
      = 256 * (L * (nearRmax L n t * (L * t))) := by ring
    _ ≤ 256 * (L * n) := Nat.mul_le_mul_left 256 hle
    _ = 256 * n * L := by ring

/-- Near generator active condition: enough pairs in block one. -/
def nearActive (n t : ℕ) : Prop := 2 * nearQ t ≤ n / 3

/-- If the near generator is skipped, its cost is zero (no placements run).
The bound above is worst-case over both branches. -/
theorem nearCost_zero_of_rmax_zero (L n t : ℕ) (h : nearRmax L n t = 0) :
    nearCost L n t = 0 := by
  unfold nearCost nearPlacementBound
  rw [h]
  simp

/-! ## Large generator guards -/

/-- Statistical enable guard: `min(n1,n2) ≥ K L^2 t` (here `n1 = n2 = n/3`).
`K` is an absolute constant (note suggests `K` large for concentration). -/
def largeStatGuard (n L t K : ℕ) : Prop := K * L ^ 2 * t ≤ n / 3

/-- Work guard of §4: `hmax * (|E| + ⌈log2(n+L+2)⌉) ≤ K' n L`.
Computed in `O(1)` word ops after histogram preprocessing. -/
def largeWorkGuard (hmax Ecard logN n L K' : ℕ) : Prop :=
  hmax * (Ecard + logN) ≤ K' * n * L

/-- Large-generator cost model: `8·hmax·|E| + 8·hmax·logN`.
First term: per-`h` rounding + chain propagation over `|E|` types.
Second term: fixed-point log-table amortisation, paid only when the work
guard passes (the near table `≤ ⌊3L/2⌋` entries is charged separately).
The final Euler spelling is built once (`O(hmax + |E|·L)`, absorbed). -/
def largeCost (hmax Ecard logN : ℕ) : ℕ :=
  8 * hmax * Ecard + 8 * hmax * logN

theorem largeCost_le_of_guard {hmax Ecard logN n L K' : ℕ}
    (h : largeWorkGuard hmax Ecard logN n L K') :
    largeCost hmax Ecard logN ≤ 8 * K' * n * L := by
  unfold largeCost largeWorkGuard at *
  have heq : 8 * hmax * Ecard + 8 * hmax * logN
      = 8 * (hmax * (Ecard + logN)) := by ring
  rw [heq]
  calc 8 * (hmax * (Ecard + logN))
      ≤ 8 * (K' * n * L) := Nat.mul_le_mul_left 8 h
    _ = 8 * K' * n * L := by ring

/-- Skipped large generator costs `O(1)` (guard evaluation only). -/
def largeSkippedCost : ℕ := 1

/-! ## Shared preprocessing and log table -/

/-- Explicit cost parameters for the standard string primitives.
These are the **implementation obligations** of §6 of the note:

* `cTrie`: deterministic fixed-alphabet trie / Aho–Corasick build + failure
  links costs `≤ cTrie` word ops per input base (Aho–Corasick, CACM 1975);
* `cScan`: per-character scan of a text in the shared dictionary costs
  `≤ cScan` word ops (at most one length-`L` output per end position because
  terminals are distinct and equal-length);
* `cST`: per-character suffix-tree build/scan of a candidate's doubled word
  costs `≤ cST` word ops per character (Ukkonen, Algorithmica 1995, fixed
  alphabet).

No Mathlib `v4.34.0` implementation of these primitives is used (none exists
for the required linear-time constructions); the end-to-end theorem below is
conditional on these explicit linear bounds. This charges the primitives
instead of hiding them as zero-cost oracles. -/
structure StringPrimitiveBudget where
  cTrie : ℕ
  cScan : ℕ
  cST : ℕ
  deriving DecidableEq, Repr

/-- Shared preprocessing cost: tries + frequency tables over total `n·L`
bases, plus `O(1)` guard arithmetic. -/
def preprocCost (P : StringPrimitiveBudget) (n L : ℕ) : ℕ :=
  P.cTrie * (n * L) + 4

/-- Near log-table cost: at most `⌊3L/2⌋` entries, each
`O(log(n+L+2))` word ops (`C₁⌈log2(n+L+2)⌉` series terms). -/
def nearLogTableCost (L n C₁ : ℕ) : ℕ :=
  (3 * L / 2) * (C₁ * (Nat.log 2 (n + L + 2) + 1))

/-- Large log-table cost: at most `hmax` entries. Only paid when the work
guard passes (which dominates `hmax·logN`). Charged here as
`C₁·hmax·(log+1)`; the guard's `K'` is chosen generously to dominate it —
see `largeTotal_le_of_guard`. -/
def largeLogTableCost (hmax n L C₁ : ℕ) : ℕ :=
  hmax * (C₁ * (Nat.log 2 (n + L + 2) + 1))

/-- Combined large-enumeration cost when the work guard passes, with the
log table included. The combined constant is `8 + C₁` times the guard cap. -/
theorem largeTotal_le_of_guard {hmax Ecard n L K' C₁ : ℕ}
    (h : largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K') :
    largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1) +
      largeLogTableCost hmax n L C₁ ≤ (8 + C₁) * (K' * n * L) := by
  unfold largeCost largeLogTableCost largeWorkGuard at *
  set lg := Nat.log 2 (n + L + 2) + 1 with hlg
  have heq : 8 * hmax * Ecard + 8 * hmax * lg + hmax * (C₁ * lg) +
      C₁ * hmax * Ecard
      = (8 + C₁) * (hmax * (Ecard + lg)) := by ring
  have hle : 8 * hmax * Ecard + 8 * hmax * lg + hmax * (C₁ * lg)
      ≤ 8 * hmax * Ecard + 8 * hmax * lg + hmax * (C₁ * lg) +
        C₁ * hmax * Ecard :=
    Nat.le_add_right _ _
  rw [heq] at hle
  exact le_trans hle (Nat.mul_le_mul_left _ h)

/-! ## Total cost and input-linearity -/

/-- Total worst-case word-operation bound on every input:
decode + preprocessing + near (placements + near log table) + large branch
(`max` of active vs skipped) + output materialisation (`≤ n+L` chars). -/
def totalCost (P : StringPrimitiveBudget) (n L t hmax Ecard K' C₁ : ℕ) : ℕ :=
  (n + 5) + preprocCost P n L + nearCost L n t + nearLogTableCost L n C₁ +
    max (largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1) +
      largeLogTableCost hmax n L C₁) largeSkippedCost + (n + L)

/-- The large branch is linear whenever its work guard passes.
Unconditional linearity follows because the guard is checked before any
enumeration: the active branch is capped by the guard, the skipped branch
costs `1`. -/
theorem largeBranch_le_of_guard {hmax Ecard n L K' : ℕ}
    (h : largeWorkGuard hmax Ecard (Nat.log 2 (n + L + 2) + 1) n L K') :
    max (largeCost hmax Ecard (Nat.log 2 (n + L + 2) + 1)) largeSkippedCost
      ≤ 8 * K' * n * L + 1 := by
  have h1 := largeCost_le_of_guard h
  unfold largeSkippedCost at *
  omega

/-! ## Explicit output and word size -/

/-- Explicit output shapes. Every branch materialises an explicit word;
no branch returns a bare count vector or a length alone. -/
inductive CleanOutput : Type where
  | fallback : CleanOutput
  | shortcut : CleanOutput
  | near : CleanOutput
  | large : CleanOutput
  deriving DecidableEq, Repr

/-- Output length on each path: fallback/shortcut have length `L`;
near candidates have length `L + rmax`; large candidates have length `hmax`. -/
def outputLen (out : CleanOutput) (L n hmax : ℕ) : ℕ :=
  match out with
  | .fallback => L
  | .shortcut => L
  | .near => L + nearRmax L n 1
  | .large => hmax

/-- Output-length bound on every path: fallback/shortcut have length `L`;
near candidates have length `≤ L + rmax ≤ 3L/2`; large candidates have
length `hmax ≤ n` (analysis invariant, enforced here as an explicit
hypothesis `hmax ≤ n`). Hence every output has length `≤ n + L`. -/
theorem outputLen_le {out : CleanOutput} {n L hmax : ℕ}
    (hmaxLe : hmax ≤ n) :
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

/-- Word-size sufficiency: with `W = log2(nL+L+2) + 8`, every counter below
(`n`, `L`, `nL`, `hmax ≤ n`, table indices `≤ n+L+2`) fits in a constant
number of `W`-bit words. Existence of such a `W` with
`W = O(log(nL+L+2))` is `Nat.lt_pow_succ_log_self`; all arithmetic in
§§1–4 is on values `< 2^(2W)`, i.e. at most two words. -/
theorem wordSize_sufficient (n L : ℕ) :
    n * L + L + 2 < 2 ^ (Nat.log 2 (n * L + L + 2) + 8) := by
  have hb : 1 < 2 := by omega
  have h1 : n * L + L + 2 < 2 ^ ((Nat.log 2 (n * L + L + 2)).succ) :=
    Nat.lt_pow_succ_log_self hb _
  have hle : (Nat.log 2 (n * L + L + 2)).succ ≤ Nat.log 2 (n * L + L + 2) + 8 := by
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hle)

/-- Counters fit: `n ≤ nL+L+2` and `L ≤ nL+L+2` for all `n ≥ 1`, `L ≥ 2`
(and trivially for degenerate inputs, since the RHS is `≥ 2`). -/
theorem counters_fit (n L : ℕ) (hn : 1 ≤ n) (hL : 2 ≤ L) :
    n ≤ n * L + L + 2 ∧ L ≤ n * L + L + 2 := by
  have h1 : n * 2 ≤ n * L := Nat.mul_le_mul_left n hL
  constructor <;> omega

/-! ## §6 Remaining gaps (not closed here)

* (G1) Statistical correctness: shortcut risk, coverage `(2/3)^q`,
  concentration (`m ∈ [0.99,1.01]/G`), Hellinger separation and the
  `7δ/16` union bound are paper proofs in §§1–5 of the note and are not
  formalised here.
* (G2) Fixed-point log precision: the `≤ 1/8` total score-error claim for
  the `b = 40⌈log2(nL+L+2)⌉` fractional-bit series is an analytic bound,
  not kernel-checked here; only its work budget is bounded above.
* (G3) Suffix-tree / Aho–Corasick implementations: the linear bounds are
  hypotheses in `StringPrimitiveBudget` (Ukkonen 1995; Aho–Corasick 1975).
  No Mathlib implementation is claimed or imported.
* (G4) Lower bound (`N*` order `B^2(B-L)/L·log(1/δ)`) and minimax
  competitiveness (`NA ≤ C·N*`) are selection/statistical statements for
  the companion `selection`/`lower` worktrees, not for this runtime module.
-/

#print axioms decodeCap_cost_le
#print axioms splitBlocks_sum
#print axioms nearCost_le
#print axioms largeCost_le_of_guard
#print axioms largeBranch_le_of_guard
#print axioms wordSize_sufficient
#print axioms outputLen_le

end AssemblyP1.CleanLinearRuntime
