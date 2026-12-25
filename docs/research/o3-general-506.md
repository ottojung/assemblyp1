# General `r`-block spread-near-copy boundary: exact placement counts and the affordability obstruction (#506, exactly `epsilon = 1/20`)

Status: research note; not independently audited; not Lean-checked. 2026-12-25, written against `origin/optimal-noisy` at `a987bc40` (read-only context; this packet's branch is based on the same base). It generalizes the counting/obstruction clause of [three-block-o3-506.md](three-block-o3-506.md) (Lemma 1, Corollary 1, §4) from the O3 case `r = 2` to general `r >= 2` spread near-copies. It uses [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma C2, Proposition MB, Proposition COST / the row-inheritance accounting and `Full(H)` test) and [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md) (conventions). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim carries one of the labels [proved], [numerical] or [judgement]. [proved] means proved here or composed here from cited results at their stated scope. Links are relative to `docs/research/`.

## Plain-words summary

An `(r, beta)`-spread near-copy window has `r + 1` near-copies, each differing from the true window at one column, with those columns at least `beta` apart. A contiguous certificate made of `m` blocks, each of length at most `beta`, can cover at most one variant column per block, so `m <= r` blocks cannot exclude every near-copy. This is the block lower bound: at least `r + 1` contiguous blocks are necessary for this witness family.

The other direction is only a counting obstruction. The number of ways to place `r` contiguous blocks of fixed total length `k` in a length-`lambda` window is exactly `C(N + r, r)`, where `N = lambda - k`; the number of new placements whose last block ends at the window's last column (the ones a row-inheritance pass must test) is exactly `C(N + r - 1, r - 1)`. For `r = 2` this is linear in `L`, which is why the two-block full family is on the `XREP-2` `Full(H)` boundary. For every fixed `r >= 3` it is of order `L^{r-1}` per inherited row/vertex before the per-read cost, so the same full-family inherited-row accounting is not affordable. This rules out the direct `XREP-2`-style full `r`-block family as an `O(nL)` route; it does not rule out other routes, other placements, band-specific families, data-chosen spans, or any non-block certificate mechanism.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 and [three-block-o3-506.md](three-block-o3-506.md) §0 [imported, audited]. `L >= 400` unless said otherwise, `lambda = L - 1`. `S` is a primitive circular word of length `h > L` over `{A, C, G, T}`. For a string `F` of length `lambda`, `c(Q)` is the number of cyclic anchors `y in Z_h` at which sub-pattern `Q` of `F` occurs. A sub-pattern `P` of `F` is a *certificate* of `F` when `c(P) = c(F)`. Lemma C2 of the two-block note [imported, audited] gives `c(P) >= c(F)` and the certificate property.

## 1. Spread-near-copy windows

**Definition (spread near-copies).** [proved definition; imported from three-block-o3-506.md] Fix `r >= 1` and `beta >= 1`. A `lambda`-window `F` of `S` is an `(r, beta)`-spread near-copy window if `c(F) = 1` and `S` contains `r + 1` other `lambda`-windows `F^(1), ..., F^(r+1)` such that for every `i`, `F^(i)` differs from `F` at exactly one column `a_i`, the variant columns are ordered `a_1 < ... < a_{r+1}`, and `a_{i+1} - a_i >= beta` for `1 <= i <= r`. The case `r = 2` (three near-copies, three variant columns) is the O3-type case.

The definition does not assume that `F^(1),...,F^(r+1)` are the only windows close to `F`, and it does not assume `S in C_506(L)` except where stated. It also does not construct such a truth for `r > 2`; Lemma 1 is an obstruction statement conditional on existence.

## 2. Block lower bound

**Lemma 1 (general block lower bound).** [proved; generalizes Proposition MB / Lemma 1 of the three-block note] Let `F` be an `(r, beta)`-spread near-copy window with variant columns `a_1 < ... < a_{r+1}`. Let `P` be any sub-pattern of `F` made of at most `m` contiguous blocks, each of at most `beta` letters, with `m <= r`. Then `c(P) >= 2`, so `P` is not a certificate of `F`.

*Proof.* A contiguous block of at most `beta` letters occupies an interval of width at most `beta - 1`, so it contains at most one of the columns `a_i`, because `a_{i+1} - a_i >= beta`. Therefore `m` such blocks cover at most `m <= r` of the `r + 1` variant columns, and some `a_i` is not covered. The near-copy `F^(i)` differs from `F` only at `a_i`, hence agrees with `F` at every point of `P`. Since `P` occurs at the anchor of `F^(i)` and at the anchor of `F`, `c(P) >= 2`. A certificate would require `c(P) = c(F) = 1` by Lemma C2, which is impossible. ∎

**Corollary 1 (necessary block count).** [proved obstruction] For fixed `r >= 1`, no family consisting only of contiguous sub-patterns with at most `r` blocks of length at most `beta` can contain a certificate of any `(r, beta)`-spread near-copy window. Equivalently, every contiguous-block certificate family for this witness shape needs at least `r + 1` blocks (or a block longer than `beta`, which would change the family shape). For `r = 2` this is the O3 obstruction of the three-block note [imported, numerical witness `O3` there]. For `r > 2` the obstruction is conditional on existence of such a window and gives no construction [judgement].

## 3. Exact placement count

The next lemma is the counting input for the affordability obstruction. It counts contiguous `r`-block placements with fixed block lengths; it is independent of the word content except through the window length.

**Lemma 2 (contiguous `r`-block placement-count identity).** [proved] Fix integers `r >= 1`, `lambda >= 1`, and block lengths `b_1, ..., b_r >= 1` with `k := sum_{i=1}^r b_i <= lambda`. Put `N := lambda - k >= 0`. A contiguous `r`-block placement of these block lengths in a length-`lambda` window is a choice of a start offset `s >= 0` and inter-block gaps `g_1, ..., g_{r-1} >= 0` such that
` s + b_1 + g_1 + b_2 + ... + g_{r-1} + b_r <= lambda .`
Write `t := lambda - (s + k + sum_{i=1}^{r-1} g_i) >= 0` for the trailing slack.

1. (Total placements.) The number of placements is
   `P_r(lambda, k) = C(N + r, r) .`
2. (End-aligned / incremental placements.) The number of placements whose last block ends at column `lambda` (equivalently `t = 0`) is
   `I_r(lambda, k) = C(N + r - 1, r - 1) .`
3. (Asymptotic size for fixed `r`.) For fixed `r >= 1` and `N -> infinity`,
   `P_r(lambda, k) = N^r / r! + O_r(N^{r-1})` and `I_r(lambda, k) = N^{r-1} / (r - 1)! + O_r(N^{r-2})`.
   In particular, with `N = lambda - k = Theta(L)` for fixed/slowly growing `k`, one has `P_r = Theta(L^r)` and `I_r = Theta(L^{r-1})` as `L -> infinity`.

*Proof.* (1) The map `(s, g_1, ..., g_{r-1}, t) -> (s, g_1, ..., g_{r-1})` is a bijection from nonnegative integer solutions of
`s + g_1 + ... + g_{r-1} + t = N`
to placements. By stars-and-bars this equation has `C(N + r, r)` solutions.

(2) End alignment is exactly `t = 0`, so the relevant equation is `s + g_1 + ... + g_{r-1} = N`, with `C(N + r - 1, r - 1)` solutions.

(3) `C(N + r, r) = (N + r)...(N + 1)/r! = N^r/r! + O_r(N^{r-1})`, and similarly for `C(N + r - 1, r - 1)`. ∎

**Sanity check (small `r`).** [proved, by specialization] `r = 1`: `P_1 = N + 1`, `I_1 = 1` (one contiguous block, one end-aligned position per start window). `r = 2`: `P_2 = C(N + 2, 2)`, `I_2 = N + 1` (the two-block family: one new end-aligned pattern per admissible span, total linear in `L`). `r = 3`: `P_3 = C(N + 3, 3)`, `I_3 = C(N + 2, 2)`, matching the three-block note.

## 4. Affordability obstruction for the direct inherited-row route

This section records what Lemma 2 implies for the `XREP-2`-style full-family accounting. It is an obstruction about that accounting, not a universal lower bound on all algorithms.

**Proposition 3 (full-family inherited-row obstruction).** [proved counting + imported cost model; judgement on affordability conclusion] Assume the direct `r`-block analogue of the two-block row-inheritance scheme of [two-block-certificates-506.md](two-block-certificates-506.md) (Lemma INH / Proposition COST): for a fixed total length `k` and the full contiguous span family in a length-`lambda` window, a window transition inherits every placement whose last block does not end at the new last column, and must test exactly the end-aligned placements. Then, for fixed `r >= 2` and `N = lambda - k = Theta(L)`:

1. The total number of `r`-block placements per window is `C(N + r, r) = Theta(L^r)`.
2. The number of new placements per inherited row/vertex is `C(N + r - 1, r - 1) = Theta(L^{r-1})`.
3. For `r = 2` this is `Theta(L)` new placements per vertex, which is the two-block full-family case treated by Proposition COST of the two-block note [imported, audited].
4. For every fixed `r >= 3` this is `Theta(L^{r-1})` new placements per vertex, a factor `Theta(L^{r-2})` larger than the two-block full-family row count. Therefore the direct full contiguous `r`-block family is not affordable by the same `O(nL)` full-regime accounting that makes the two-block family sit on the `Full(H)` boundary.

*Proof.* (1)-(2) are Lemma 2. (3) is the `r = 2` specialization. (4) compares `C(N + r - 1, r - 1) = Theta(L^{r-1})` with the `r = 2` value `N + 1 = Theta(L)`. The two-block note's full-regime work count is proportional to the number of new patterns per vertex times the per-read/prefix cost, and the resulting threshold is the `Full(H)` boundary (Proposition COST, imported). Replacing `Theta(L)` by `Theta(L^{r-1})` multiplies that term by `Theta(L^{r-2})`, which for fixed `r >= 3` breaks the same full-regime accounting. This is an accounting obstruction only: it does not analyze every possible pruning, data structure, or non-inherited family. ∎

**What this does not give.** [judgement] Proposition 3 does not construct an `(r, beta)`-spread near-copy truth for `r > 2`; does not prove that some other `r+1`-block family (end-anchored, band-specific, data-chosen, or otherwise pruned) is unaffordable; does not rule out certificates with non-contiguous shape or with a different route than row inheritance; and does not close O3-type or general spread-near-copy truths for milestone 2.

## 5. Verifier

[verify_506_o3_general.py](verify_506_o3_general.py) (standard library, `python3 -I`) prints `OK: ...` and exits 0. `--mutate` replaces one claim in each block by a false variant and exits 1 after reporting caught mutations. Blocks:

* **[A]** Lemma 1 combinatorial core and word-level check: for random `(r, beta)`-spread parameters with `r in {1,2,3,4}`, no contiguous `r`-block pattern of block length at most `beta` covers all `r+1` variant columns; in constructed words the missed near-copy anchor matches the pattern and its count is at least 2.
* **[B]** Lemma 2 exact counts: for sampled `(r, lambda, k)` with `r in {1,2,3,4,5}`, brute-force contiguous placement totals equal `C(N+r,r)` and end-aligned totals equal `C(N+r-1,r-1)`.
* **[C]** Proposition 3 specialization/sanity: the `r=2,3` cases match the two-block/three-block notes; for `r>=3` the incremental-to-two-block ratio `C(N+r-1,r-1)/(N+1)` grows as `Theta(L^{r-2})` on sample values.
* **[L]** Relative links in this note resolve from `docs/research/`.

Not checked: existence of `(r, beta)`-spread near-copy truths for `r > 2`; any `C_506`/BEST check; any runtime claim beyond exact placement counts; and any affordability claim outside the imported XREP-2 full-regime accounting.

## 6. Evidence / ledger

**Question.** Give one precise counting/obstruction lemma for general `r > 2` spread-near-copy three-block (or `r`-block) certificates: what the block lower bound gives and why no affordable `r`-block family is implied.

**Result.** Lemma 1 gives the general lower bound: an `(r, beta)`-spread near-copy window admits no contiguous certificate made of at most `r` blocks of length at most `beta` (so `r+1` blocks are necessary for this witness shape). Lemma 2 gives the exact placement-count identity for contiguous `r`-block families: `P_r(lambda,k)=C(N+r,r)` total and `I_r(lambda,k)=C(N+r-1,r-1)` end-aligned/incremental placements, `N=lambda-k`. Proposition 3 combines this with the imported two-block row-inheritance accounting: the direct full inherited-row family has `Theta(L^{r-1})` new placements per vertex, hence for `r>=3` is a factor `Theta(L^{r-2})` beyond the two-block full-family boundary. No closure claim.

**Epistemic class.** [proved]: Definition, Lemma 1, Corollary 1, Lemma 2, Proposition 3(1)-(3), and the counting part of Proposition 3(4). [imported, audited]: Lemma C2 / Proposition MB / row-inheritance and `Full(H)` accounting from the two-block note; conventions from the three-block note. [numerical]: finite verifier checks below. [judgement]: existence of `r>2` witnesses; the affordability interpretation in Proposition 3(4) as an obstruction for that accounting rather than a universal lower bound; "no closure".

**Assumptions.** Scope lock #506 M2 (`epsilon=1/20`, primitive circular singleton own-length spectrum fibre, unknown `h>=L>=2`, common `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N^*(B,L,delta)`, `0<delta<=1/8`, worst-case `O(nL)`). The counting lemma itself is combinatorial and does not use the noise model.

**Evidence.** `docs/research/o3-general-506.md`; `python3 -I docs/research/verify_506_o3_general.py` (OK); `python3 -I docs/research/verify_506_o3_general.py --mutate` (all blocks caught); `python3 scripts/check-research-docs.py` passes.

**Failed approaches / not attempted.** No `r>2` witness construction; no affordable pruned `r`-block family; no band-specific or data-chosen placement scheme; no claim that the obstruction closes O3-type truths.

**Recommended next packet.** Either (a) an explicit `r=3` (or general `r`) end-anchored/data-chosen placement family with a precise `O(nL)` accounting or a precise obstruction under a stated pruning model, or (b) a constructive `r>2` spread-near-copy witness in `C_506(L)` (or a proof that the side conditions block it) so the lower bound is not only conditional.

**Branch/commit.** `research/506-s51-o3general-20261225` / (this commit).
