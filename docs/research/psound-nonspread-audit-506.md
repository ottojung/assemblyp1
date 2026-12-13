# Independent audit of the psound3 non-spread packet (#506, milestone 2, leaf O7): PASS with repairs R-Z1..R-Z3, R-N1..R-N2, R-S1..R-S2

Status: **independent audit, research note, no Lean, no milestone
completion.** Session 50, 2026-12-13, branch
`research/506-s50-psound3audit-20261213`, based on
`origin/research/506-s50-psound3-20261213` at `d3217c9a` with
`origin/optimal-noisy` merged in. Audited object:
[psound-nonspread-506.md](psound-nonspread-506.md) with
`verify_506_psound_nonspread.py`, at exactly `epsilon = 1/20` under the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion verifier (written independently, no shared code):
[`verify_506_psound_nonspread_audit.py`](verify_506_psound_nonspread_audit.py)
(standard library only; integers and `Fraction` only; 43 exact checks).
The auditor wrote none of the audited note.

**Overall verdict: PASS with repairs.** Theorem N (the `L = 9`
identical-read-law pair) is correct and is the load-bearing result;
Theorem Z(a) and Corollary Z2 are correct after the repairs below (both
were stated more broadly than proved); Theorem Z(b) is correct modulo a
statement-level repair. No claim already merged into `optimal-noisy` is
broken by the pair (itemised in §3). Repairs R-Z1..R-Z3, R-N1..R-N2,
R-S1..R-S2 are applied to the audited note on this branch.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem Z(a) completeness (`Psi_Z`, every truth, no spread) | **FAIL as stated; PASS after repair R-Z1** (counterexample in §1.1, verifier [E]) |
| 2 | Lemma Z1 + Theorem Z(b) soundness under noncentrality | **PASS with repair R-Z2** (mean bound belongs in the simultaneous event; case-1 arithmetic) |
| 3 | Corollary Z2 (spread ⇒ condition at `C N*`) | **FAIL as stated; PASS after repair R-Z3** (display direction, sum vs. per-term, missing hypotheses; §1.3) |
| 4 | Theorem N premise: `D(g) = 2D(S)`, `S in C_506(L)`, `L = 9..12` | **PASS** (recomputed independently, verifier [C][D]) |
| 5 | Theorem N consequence: `q_S = q_g`, no read-based separation | **PASS with repairs R-N1, R-N2** (`m <= U` proviso; binary-test scope) |
| 6 | Scope-lock meaning: `g` legal? `N*`? merged statements broken? | **PASS**: no merged statement broken (§3); `g` excluded from `C_506(9)`, `N*` finite |
| 7 | §4 statistics table scopes | **PASS with repair R-S2** (chi-square row scoped to width-9 counts); §3.3 qualified by R-S1 |
| 8 | Runtime `O(nL)` for `Psi_Z` | **PASS** at the repository's word-RAM conventions (as imported) |
| 9 | Auditor's own exhaustive search | No counterexample to any audited claim (§4) |

## 1. Theorem Z, Lemma Z1, Corollary Z2

Read model (recomputed from the scope lock, composition3 §1.1/§1.2 as
cited in the audited note §1.1): circular word, uniform start, oriented
single-strand reads (no reverse complement anywhere in the merged
model), per-coordinate substitution `K(a,a) = 19/20`, `K(a,b) = 1/60`.
`C_506(L)` = primitive words whose own-length `L`-spectrum fibre is a
singleton rotation class; `N*(B,L,delta)` ranges over `C_506(B)`,
comparator knows `B` not `h`. All checks below use this model.

### 1.1 Item 1: Z(a) as stated is false; repair R-Z1

The shipped Theorem Z hypothesises only `U >= L` and claims completeness
"for every `n >= 1`". Its proof uses `B <= U` by import (U-disp), but
(U-disp) (Theorem D preliminaries in the cross-length note) gives
`B <= U` only at `n >= C_0 N*` (with the `B = L` case supplied by the
`U >= L` hypothesis). Counterexample (verifier [E]): `L = 9`, `u = 3`,
`n_1 = G'·9^4·3/9` gives `U = 9 >= L` but `U = 9 < h = 12` for the pair's
`S`; `Psi_Z` rejects every rotation of `S` by the `m <= U` header, so
the acceptance probability is `0`, not `>= 7/8`. The "every `n >= 1`"
headline (verdict row 1, §0 summary, ledger) is broader than proved on
the same grounds: `U >= L` alone does not imply `h <= U`.

**Repair R-Z1 (applied).** Theorem Z(a) hypothesises `h <= U` (the proof
needs only that). At the target scale this is supplied:
`n >= C_0 N*` with `U >= L` gives `B <= U` by (U-disp), hence `h <= B <= U`.
Completeness therefore holds spread-free at `C N*` exactly as needed for
O7; what is dropped is only the unconditional "every `n`" breadth.

### 1.2 Item 2: Z1/Z(b) — PASS with repair R-Z2

Lemma Z1's proof is correct (both Bernstein bounds, the termwise
exponent domination, the `n < 16z` lower-bound case, and the union bound
`4·2^18·e^{-z} = eps`), but the *statement* omits the mean bound that
Theorem Z's proof uses on "the event of Lemma Z1". Repair: the mean
bound is now part of the simultaneous event in Lemma Z1's statement.
Two arithmetic slips in Z(a)'s proof are also repaired: case 1
`24(s^2+2b^2z/n) >= 6σ²` drops the `-48b²z/n` term (correct chain:
`>= 3σ² >= 2σ²` under `σ² >= 16b²z/n`), and case 2's `7bz/n <= tau_w`
needs `s_w² >= 0` (then `tau_w >= (√48+3)bz/n`). The soundness constants
are correct: `2√48 <= 14` (`192 <= 196`), `2√96+6 <= 26` (`384 <= 400`);
acceptance implies `|P_S-P_g| <= 2 tau_w` on the joint event. Verifier
[B] checks the repaired chains exactly.

### 1.3 Item 3: Corollary Z2 — FAIL as stated; repair R-Z3

Three defects, all repairs rather than fatal flaws:

1. The displayed inequality points the wrong way:
   `1/U² <= 14√(7z/(Ln)) + 26bz/n`. The proof shows
   `1/U² >= √(G'u/(nL))`, which is *larger* than the right-hand side;
   the condition needed is `gap >= 1/U² > RHS`, i.e. `1/U² >= RHS`.
2. The proof shows `√(G'u/(nL))` dominates each term *separately*
   (`G'u >= 1372z` and the `n`-scale inequality). Dominating each term
   does not imply dominating their sum.
3. Hypotheses missing: `U >= L` (needed for `B <= U` at `B = L`, hence
   for `h <= U` and the gap `1/(hm) >= 1/U²`) and `m <= U` (Theorem Z(b)'s
   hypothesis; for `m > U` soundness is trivial by the header, but the
   corollary's wording "satisfies the condition" is then false).

**Repair R-Z3 (applied).** Display flipped to `>=`; each term shown to
be at most *half* of `√(G'u/(nL))` (`G'u >= 5488z`; and
`n >= 2704b²z²L/(G'u)` from `n >= C_0·10^{-8}Lu` and
`C_0·10^{-8}G'u² >= 2704b²z²`); `U >= L` and `m <= U` added. Constants
have enormous slack (`G' = 2^23`, `C_0 = 2^60`); verifier [B] checks both
half-inequalities exactly for `u = 3..600`, and uniformity in `u >= 3`
follows from monotonicity of `u/(20+u)` (`z = (20+u)ln2`). The `N*`
lower-bound input `n >= C_0·10^{-8}Lu` for all `B >= L` is correct:
at `B > L`, `B⁴/(52500L) >= 10^{-8}L` since `B > L >= 2`; at `B = L` it
is (X5-3).

## 2. Theorem N: recomputation first and hardest

### 2.1 The read laws (verifier [C])

`S = CCAACCCCCCCC` (`h = 12`), `g = CCAACCCCCCCCAACCCCCCCCCC` (`m = 24`),
`L = 9`. Independent recomputation with integer weights: writing
`K(a,a) = 57/60`, `K(a,b) = 1/60`, the read law is
`q_W(y) = W(y)/(|W|·60^9)` with
`W(y) = Σ_x mult_W(x)·57^{#{i: x_i = y_i}}`. The verifier evaluates
`W_S(y)` and `W_g(y)` for **all** `4^9 = 262144` read words `y` in exact
integer arithmetic:

* `W_g(y) = 2·W_S(y)` for every `y`, i.e. `q_g = q_S` exactly, and both
  normalise (`Σ_y W_S = 12·60^9`, `Σ_y W_g = 24·60^9`).
* `D(g) = 2D(S)` at width 9 (11 distinct windows, counts 2 and 4 for
  `C^9`); normalised `k`-spectra agree for every `k <= 9`.
* Lag-`t` pair spectra agree for `t = 1..8`, differ at `t = 9`.
* Length-9 window letter-count mean/variance agree for every letter
  (`A`: mean `3/2`, variance `7/12`).
* `S` is R1 at width 9 with multiplicity; `g` is not.
* `D(S²) = D(g)` with `[S²] ≠ [g]`.

Since `q = K^{⊗9} p` is linear, `p_S = p_g` alone implies `q_S = q_g`;
the all-`y` computation is the direct check the packet requested and it
passes. The model has no strand handling (oriented reads), so no
reverse-complement symmetrisation arises; under a hypothetical
double-strand model the conclusion would need re-examination, but that
model is not the scope lock's.

### 2.2 Fibres (verifier [D], independent method)

The audited verifier enumerates Euler circuits of the spectrum graph.
Independently, the audit enumerates **all Parikh words** (same letter
counts) by brute force — 66 words for `S` (only `A,C` occur: choose the
2 `A`-positions), 10626 for `g` — and compares cyclic spectra:

* `S`'s fibre is exactly `[S]` at `L = 9, 10, 11, 12`: `S ∈ C_506(L)`
  for those `L`. (**CONFIRMED**)
* `g`'s width-9 fibre contains at least the two classes `[g]` and
  `[S²]`: **`g ∉ C_506(9)`** (its own-length 9-spectrum fibre at length
  24 is not a singleton). At `L = 24`, `g ∈ C_506(24)` trivially
  (length-24 windows are the rotations), but that is a different read
  length and not the pair's regime.

### 2.3 Item 5: Theorem N's consequences — repairs R-N1, R-N2

Core statement (`p_S = p_g ⇒ q_S = q_g`, every read statistic has the
same law under both truths): **correct**.

* **R-N1.** Item 2 ("`Pr_S[Psi_cross accepts g] = Pr_S[Psi_cross accepts S]`")
  and verdict row 5 are false without `m <= U`: at `n_2 = G'·12⁴·3/9`
  (verifier [E]), `U = 12`, so `S` passes the header and is accepted
  with probability `>= 7/8` (repaired Z(a)/Theorem D completeness at that
  scale is not needed — the header alone makes the `g` probability `0`
  while the `S` probability is at least the completeness bound whenever
  the check is complete), whereas `g` (`m = 24 > U`) is rejected
  deterministically. Repaired statement: the *spectrum-comparison events*
  are identical; acceptance probabilities are equal when `m <= U` (e.g.
  `B >= m` at `n >= C_0 N*` with `U >= L`). The same proviso applies to
  the `L = 10, 11, 12` width-9 blindness remark and ledger.
* **R-N2.** Item 1's "error probabilities whose sum is below 1" is
  scoped to (possibly randomized) binary tests deciding between the
  pair, for which the sum is exactly `1`. As written it also covers
  abstaining tests, for which the phrasing is meaningless.

**R-S1 (§3.3).** "Passes every read-based guard" is qualified to guards
whose candidate dependence is through the normalised spectrum, length
headers aside; the `B <= U` invocation now carries its
`n >= C_0 N*`, `U >= L` hypotheses. The trade-off paragraph (R1 /
fibre gates reject `g` but reject named truths: the block word
`A⁹CA⁹GA⁹T`, primitive non-R1 at `h = L = 30`, reverified in [C]) is
correct.

**R-S2 (§4).** The chi-square/likelihood row claimed blindness "for
every `L >= 9` because the 9-marginals agree". That is proved only for
statistics of the width-9 `k`-mer counts; at `L > 9` full `L`-mer
statistics see the differing `L`-window laws. Row scoped accordingly.
All other §4 rows are correctly scoped (Theorem D spread-only imported;
KEY-L `ΔVar_a = 0` reverified; lag spectra `t < L` reverified).

## 3. What the pair means for the scope lock; merged statements checked

* **`g` as a genome.** `g` is a primitive circular DNA word of length
  `24 >= L = 9`, so it is a legal *candidate* the length-blind estimator
  might output, and a legal *truth shape* — but it is **not in the truth
  class** `C_506(9)` (§2.2). The estimator not knowing `h` is precisely
  why a self-check must reject `g` as a certificate for `S`; Theorem N
  shows no read-based statistic can do it at `L = 9`.
* **`S` in the class.** Confirmed (§2.2): `S ∈ C_506(9)` (also 10, 11, 12),
  `h = 12 <= B` for any `B >= 12`. The optimality bound `N*(B,9,delta)`
  ranges over class truths including `S`.
* **`N*` finite, infinite, or excluded.** `N*` is a function of
  `(B, L, delta)`, not of a single truth. For fixed `B`, `C_506(B)` is
  finite and its members have pairwise distinct read laws (same-length:
  nstar6 Theorem, audited; cross-length: nstar8 Proposition 4.1,
  audited), all `q_W(y) > 0`; hence some finite `n` separates them and
  `N*(B,9,delta)` is finite (this finiteness is elementary; no uniform
  upper bound is claimed — that is open X5(5)/O8). For the pair itself:
  `S` is in the class over which the supremum runs; `g` is **excluded**
  at `L = 9`. If the class were enlarged to all primitive words, the
  pair would force supremum error `>= 1/2` (identical laws), i.e.
  `N* = ∞` for `delta < 1/2` — outside the scope lock, and not claimed
  anywhere merged.

Merged statements searched for a break; **none is broken**:

| Merged statement | Why the pair does not break it |
|---|---|
| nstar8 Prop. 4.1, Thm. 2/3; `(US)` question | Hypothesised over *class pairs* (both singleton fibre); `g` excluded at `L = 9`. Prop. 4.1's proof even shows `p_S = p_g` forces the longer word to `S^b`, imprimitive — exactly our `S²` witness, with `g ≠ S²` instead. |
| nstar6 Theorem (same length) | Cross-length pair; also `g` non-class. |
| nstar7 Thm. 1 (proportional class pairs) | Class-pair hypotheses; `g` excluded. |
| X5(1)–(4) incl. `N*(L,L,·)` bounds | Minimax over `C_506(B)` only; pair's `g` outside. Lower-bound proofs (adjacent class pairs) untouched. |
| Theorem D (`Psi_cross`, merged `0e075ef4`) | Sound only against *spectrum-separated* candidates; pair has identical spectrum — explicitly the excluded case. |
| `Psi^sharp` = header `|g| = L` + `V` + `Psi_long` | Candidate header `|g| = L`; pair candidates have lengths 12, 24 at `L = 9`. `(GUARD)`/`Psi_long` soundness quantifies over length-`L` candidates only. |
| Cross-length Prop. B3 (`L = 2`) | Same phenomenon already merged; Thm. N extends existence to `L = 9` as B3 left open. No contradiction. |
| Gap leaves O5, O8 | O5 is the `|g| = L` guard leaf (header scope); O8/X5(5) ranges over class pairs. Only O7's content changes. |

## 4. Auditor's exhaustive search (verifier [F])

Independent exact search for primitive necklaces of different lengths
with identical *normalised* `L`-spectra (equivalently `q`-equal, by
linearity of `K^{⊗L}` and injectivity of `K^{⊗L}`):

* Binary alphabet, `L = 2`, all primitive necklaces `h <= 24`
  (1,465,018 words; FKM generator validated against the necklace count
  formula): 301,947 cross-length first-collision events, including the
  known `AACC ~ AAACCCAC` regression pair. The collisions are
  overwhelmingly doubling-type constructions (`h' = 2h`, `3h`, …).
* Binary, `L = 3..6`, `h <= 16` (35,170 primitive necklaces): further
  doubling-type pairs, e.g. `AAAC ~ AAAACAAC` at `L = 3`.
* Four-letter, `h <= 8`, `L <= 4`: 108 collisions, same pattern.

No collision contradicts any audited claim: every pair found is of the
same doubling type as Theorem N (smaller word's spectrum scaled), and
none has both members in the singleton-fibre class — consistent with
nstar8 Prop. 4.1, which forbids exactly that. The search cannot reach
`h = 24` at `L >= 3` over four letters in the time available
(necklace counts grow as `4^h/h`); bounds are stated exactly as run.

## 5. Repairs applied to the audited note

* **R-Z1.** Theorem Z(a): hypothesis `h <= U` (supplied at
  `n >= C_0 N*`, `U >= L` via (U-disp)); "every `n`" breadth removed
  from verdict row 1, §0 summary, ledger.
* **R-Z2.** Lemma Z1 statement now includes the mean bound on the
  simultaneous event; Z(a) case-1 chain corrected
  (`6σ²−48b²z/n >= 3σ²`); case-2 `tau_w` lower bound justified via
  `s_w² >= 0`.
* **R-Z3.** Corollary Z2: display flipped to `>=`; proof shows each
  term `<=` half of `√(G'u/(nL))` (constants `5488z` and `2704b²z²`),
  hence the sum; hypotheses `U >= L`, `m <= U` added.
* **R-N1.** Theorem N item 2, verdict row 5, `L = 10..12` remark,
  ledger: acceptance equality conditioned on `m <= U`.
* **R-N2.** Theorem N item 1 scoped to binary tests (error sum `= 1`).
* **R-S1.** §3.3: "every read-based guard" qualified (headers aside);
  (U-disp) hypotheses stated.
* **R-S2.** §4 chi-square row scoped to width-9 `k`-mer counts.

After these repairs every statement is no broader than proved:
Theorem Z(a) is completeness at `C N*` (via `h <= U`) for every truth
with no spread hypothesis; Z(b) is soundness under the stated
noncentrality condition; Z2 recovers Theorem D's separation on the
spread slice with `Psi_Z`; Theorem N is exact blindness of read-based
statistics at `L = 9` (and `m <= U` acceptance blindness of
`Psi_cross`/`Psi_Z`). O7 remains **OPEN** for exactly the reasons in
the audited note §5.

## 6. Ledger

**Question.** Is the psound3 packet (Theorem Z, Corollary Z2, Theorem N
at `L = 9`) correct as stated, does the identical-read-law pair break
anything merged, and what exactly is proved after repair?

**Result.** PASS with repairs R-Z1..R-Z3, R-N1..R-N2, R-S1..R-S2
(applied to the note on this branch). `q_S = q_g` recomputed exactly
over all 262,144 read words; `S ∈ C_506(L)`, `L = 9..12`, confirmed by
brute-force Parikh enumeration; `g ∉ C_506(9)` (fibre contains `[S²]`);
`N*` finite and unaffected; no merged statement broken (eight checked,
§3). Theorem Z(a) needed the `h <= U` hypothesis (counterexample at
`U = 9 < h = 12`); Corollary Z2 needed the flipped display, a
half-and-half sum argument, and `U >= L`, `m <= U`; Theorem N item 2
needed the `m <= U` proviso. O7 stays OPEN.

**Epistemic class.** Independent audit (proof re-check + exact finite
recomputation + bounded exhaustive search). No new theorem beyond the
finite-class finiteness observation in §3 (elementary, labelled as
such). Not Lean.

**Assumptions.** Scope lock (`epsilon = 1/20`, oriented single-strand
uniform-start reads, `C_506` class, `N*` with `B`-knowing comparator);
merged notes at their audited scopes as cited.

**Evidence.** `verify_506_psound_nonspread_audit.py` (43 exact checks,
all passing); the audited note's own verifier (40 checks, still
passing after repairs); merged-statement search §3.

**Failed approaches.** Breaking Theorem N by direct `q` recomputation
— failed, equality is exact. Breaking the pair via `S ∉ C_506` —
failed, brute-force fibres are singletons. Breaking via nstar8
Prop. 4.1 — failed, `g` is outside its class hypotheses (the `S²`
witness is precisely Prop. 4.1's imprimitive case). The successful
breaks were statement-level: Z(a)'s dropped `B <= U` hypothesis, Z2's
direction/sum, Thm. N item 2's missing header proviso.

**Recommended next packet.** (i) O7 separation must now be candidate-side:
a gate complete on every truth (incl. non-R1 at `h = L`) yet rejecting
identical-9-spectrum candidates — or an obstruction theorem for such
gates. (ii) `L >= 10` analogues of Theorem N with `S ∈ C_506(L)` and
full `q` equality. (iii) `Psi_Z` noncentrality beyond the spread slice
excluding identical-spectrum pairs.

**Branch and commit.** `research/506-s50-psound3audit-20261213`
(`eb9f9627` base + repairs + this audit; signed, see branch history).
