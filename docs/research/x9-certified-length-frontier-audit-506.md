# Independent audit of the two X9' certified-length frontier notes (#506 milestone 2, `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-x9faudit-20261212`, based on `origin/optimal-noisy` at
`f5e762c6` (newest tip pulled at start). The audited objects are
`x9-certified-length-frontier-506.md` (179 lines) with
`verify_506_x9_certified_length_frontier.py` (206 lines), fetched from
`origin/research/506-s49-x9fin-20261212` at
`95ed4052559d5d4340da3edad6ca6d280183ca48` (based on `origin/optimal-noisy`
at `55a9e051`), and `x9-certified-length-frontier2-506.md` (137 lines) with
`verify_506_x9_certified_length_frontier2.py` (239 lines), fetched from
`origin/research/506-s49-x9fin2-20261212` at
`8851858535fb958b0c8530d9e2f7019d9c2e70b9` (one commit on top of `x9fin`).
I did not write the audited notes and I did not edit the audited branches.
(The notes and verifiers live on those branches, not on `optimal-noisy`, so
they are named in code font rather than linked.) Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. No Lean; no manuscript change;
no milestone completion is claimed here (nor by the audited notes).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at `f5e762c6`:
[x9-word-soundness-506.md](x9-word-soundness-506.md) with
[x9-word-soundness-audit-506.md](x9-word-soundness-audit-506.md),
[x9-branch-repair-506.md](x9-branch-repair-506.md) with
[x9-branch-repair-audit-506.md](x9-branch-repair-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (Definitions V and
P, `X5`), [shared-verify-composition-506.md](shared-verify-composition-506.md)
(`VERIFY_u`, the tag-transfer facts),
[separated-length-certificate-506.md](separated-length-certificate-506.md),
[separated-alignment-506.md](separated-alignment-506.md),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md), and
[long-read-soundness-506.md](long-read-soundness-506.md) (the `h = 2L`,
`c = 2` aliasing and the `L = 12` count-2 instance).

Companion finite check:
[verify_506_x9_certified_length_frontier_audit.py](verify_506_x9_certified_length_frontier_audit.py)
(standard library only; exact integers and `Fraction`s; no floating point in
any assertion; no randomness; it imports nothing from the audited verifiers
or any shipped verifier). It prints
`OK: 76017 exact checks passed (separated arms enumerated: 2393461, count-2 patterns: 1458)`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1a | `x9fin`: the `theta_c = 390910/49` correction and the exponents `242.8` / `126.4` at `c = 4` | **PASS**: `theta_c = 390910/49`, success exponent `242.827`, distance exponent `126.394` (the note displays `126.4`, an upward rounding; the bound `h^2 e^{-126.4} < 1/32` is still true) |
| 1b | `x9fin`: the `h = 2L` refutation is blocked for `out_sep^{abst,L}` | **PASS with repair**: the claim is true, but Lemma 2.1 as displayed is false; repair by `h >= m(hhat-1)+1` (F1) |
| 1c | `x9fin`: the "exact remaining event" for full (P-sound) | **PASS with repair**: it writes `hhat = round(h/m)`, which is only known on the rounding good event; include that event (F2) |
| 1d | `x9fin`: the gap-branch reduction to the per-offset criterion `2kL > cH` | **PASS with repair**: Lemma 3.1 and Corollary 3.2 are correct; the `c >= 3` sufficient condition omits the `cH/8` margin (F3) |
| 2 | `x9fin2` Theorem 2.2 (separated branch refuted) | **PASS with repair**: all load-bearing steps check; the displayed total-failure union bound needs the sharper non-counterpart bound (F4). The truth is supplied by a random construction, and that is enough: positive probability gives a fixed word, which is what (P-sound) needs |
| 3 | `x9fin2` Theorem 3.3 (gap branch refuted) | **PASS with repair**: the word, its fibre, the count-2 classification and the `903/1024` probability check (the classification is reproduced by complete enumeration at `L = 400`); the displayed C-offset table is incomplete for `u >= 300` (F5) |
| 4 | Scope: each refutation defeats exactly full (P-sound); composition unchanged; nothing open called proved | **PASS** |
| 5 | Both shipped verifiers run; independent verifier; merge safety | **PASS**: shipped `OK: 522398` and `OK: 143`; mine `OK: 76017`; `git merge-tree` exits 0 at `f5e762c6` and there is no merge commit in the range |

No fatal error and no FAIL was found. F1 and F3 are proof-level defects in
the first note (both repairable, neither changes a conclusion); F2, F4 and
F5 are presentation or bound sharpness issues. The two refutations of the
second note stand, and the composition is untouched.

## 1. Method

I read the two notes and their verifiers, the imports named in the packet,
and the source notes the audited claims depend on (Sec. 0 above). I re-derived
every load-bearing inequality by hand, then wrote an independent exact
verifier from the definitions. It does not import the audited scripts, and
it deliberately checks some statements the audited scripts check only on a
grid or not at all: the corrected rounding lemma, the exact McDiarmid and
Hoeffding exponents, the complete enumeration of all `r <= 3` patterns with a
`C` letter at `L = 400` (2,393,461 arms, 1458 of them count-2), and the
exhaustive own-length fibre analogue at `L = 8`. The analytical steps
(concentration, conditioning, the reconstruction proof) are re-derived in
this note; the verifier checks the finite arithmetic and the finite
classifications, as the audited notes themselves state.

Notation: `epsilon = 1/20`, `lambda = 14/15`,
`p0 = epsilon(1+lambda) = 29/300`, `b = ceil(log2 L)`,
`a = ceil(sqrt(16 L b))`, `theta_c = (2+lambda)a/lambda^2 + L/10`.

## 2. Item 1: the certified-length frontier note

### 2.1 The `theta` correction (PASS)

The audited note's correction of the branch-repair Lemma 3.2 is right. At
`L = 16000`, `a = 1894`:

* `theta = L/20 + 30a/14 = 34010/7` is exactly the anchor-to-clean-window
  threshold: `epsilon L + lambda theta = p0 L + 2a` (exactly checked).
* At `d = theta + L/10` the worst-case good-anchor margin for the actual
  test `Hamming(R,Y) <= p0 L + 2a` is
  `lambda^2 d - lambda a - 2a = 352/5 = 70.4`, so the Hoeffding exponent is
  `0.62`, not `480`. Confirmed.
* The corrected far threshold is
  `theta_c = (2+lambda)a/lambda^2 + L/10 = 390910/49 = 7977.76...`, with
  margin `lambda^2 theta_c - lambda a - 2a = lambda^2 L/10 = 12544/9` and
  exponent `2 margin^2/L = 242.827`.
* The distance deviation is `t = 3L/4 - theta_c = 197090/49`; McDiarmid at
  the safe constant `c = 4` (Lipschitz constant over the `L` letters of
  `X`; each letter moves two positions, each in at most two aligned pairs)
  gives `t^2/(8L) = 126.394`. The note writes `126.4`; since
  `126.394 < 126.4`, `e^{-126.394} > e^{-126.4}`, so the displayed
  `h^2 e^{-126.4} < 1/32` remains a true (weaker) bound, and
  `h^2 2^{-126} < 1/32` is checked exactly. No repair needed beyond the
  rounding of the displayed exponent.

The close shift `s = L` has `d_L = 1 <= theta_c`, and the conclusion of
Lemma 3.2 (only the nonzero close shift `s = L`) plus the conclusion of
Theorem 3.3 of the branch-repair note stand.

### 2.2 The `h = 2L` refutation is blocked (PASS with repair, F1)

The strategy is right: with `h = 2L` and `m_a = 2` close starts, the length
stage certifies `hhat = L`, and the repair abstains on any group value `L`
(genuine or fallback). But the displayed Lemma 2.1 is false as stated.

* It assumes `z > 0`, `hhat = round(1/z)` and `|1/z - h/m| < 1/2`, and
  concludes `h >= m(hhat - 1/2)` for `m >= 2`. Counterexample:
  `h = 41`, `m = 10`, `1/z = 91/20` (so `z = 20/91 > 0` and
  `hhat = round(4.55) = 5`). Then `|1/z - h/m| = |4.55 - 4.1| = 0.45 < 1/2`,
  but `m(hhat - 1/2) = 45 > 41 = h`.
* The proof's error is that `|1/z - h/m| < 1/2` and
  `|hhat - 1/z| <= 1/2` give only `h/m > hhat - 1`, not
  `h/m >= hhat - 1/2`.
* Corrected statement (same hypotheses): `h >= m(hhat-1)+1`. Every
  consequence the note uses follows: with `m >= 2` and `hhat >= L+1`,
  `h >= 2(L+1-1)+1 = 2L+1`; with `h = 2L` and `m = 2`,
  `2L >= 2(hhat-1)+1` gives `hhat <= L`, hence `hhat = L` in the band; and
  for `h < 2L`, `m >= 2` gives `hhat <= L`.

My verifier checks the counterexample, the corrected inequality, and the
three consequences on grids. The repair is to restate Lemma 2.1 with the
corrected bound; the conclusion "the `h = 2L` refutation is blocked" is
unaffected.

### 2.3 The exact remaining event (PASS with repair, F2)

The note writes the remaining event as `hhat = round(h/m)`, but the rounding
lemma only gives `|1/z - h/m| < 1/2`, and the equality `hhat = round(h/m)`
holds only on the Chebyshev good event for `z`. On a rounding failure at
`h = 2L` the group could certify an in-band value above `L` and the repair
would not abstain; that path is not in the listed event. The blocking claim
of Sec. 2.2 is unaffected, and the note's verdict is OPEN anyway, but the
word "exact" needs the rounding event included (or a probability bound for
it: at the source group size the Chebyshev failure is at most `1/64` per
group, `1/4096` with the note's larger deviation `p/(4h)`).

### 2.4 The gap-marker reduction (PASS with repair, F3)

* `h >= 4L/3`: with `H = h/c >= L` and `c >= 2`, `h < 4L/3` would give
  `H < 2L/3 < L`. Correct.
* Discovery at `h = 2L`: `c = 1` has mean `1/(2L) < 11/(16L)`, `c = 2` has
  mean `1/L` inside, `c >= 3` has mean `>= 3/(2L) > 5/(4L)`. Correct.
* Lemma 3.1: `k/h - 1/(2L) = (2kL-cH)/(2LcH)`, so the sign is that of
  `2kL - cH`; the Hoeffding tolerance `1/(16L)` separates exactly when
  `|2kL-cH| >= cH/8`. Correct.
* Corollary 3.2: two letters cannot both exceed the threshold, because
  `k_1+k_2 > cH/L >= c` would contradict `k_1+k_2 <= c`. Correct.
* Corollary 3.3: disjoint identical occurrences force a period `H` and
  contradict primitivity; overlapping ones do not (`AABA` at `H = 2`); a
  differing offset has `k = 1` and `2L <= 2H`. Correct.
* The sentence "for `c >= 3`, Corollary 3.2 is certainly met if at every
  offset some letter carries more than `2c/3` of the occurrences" proves
  only `2kL > cH`, not the margin `2kL - cH >= cH/8`. Counterexample to the
  claimed sufficiency: `L = 300`, `c = 100`, `k = 67`, `H = 399` gives
  `k > 2c/3`, `H < 4L/3`, `2kL - cH = 300`, but `cH/8 = 4987.5`. Repair:
  add the margin condition (which the note does state in Corollary 3.2 and
  in the final displayed gap).

## 3. Item 2: Theorem 2.2 of the second note (PASS with repair, F4)

The setting is `L = 100000`, `hhat = 110000`, `h = 220000`,
`b = ceil(log2 L) = 17`, `a = ceil(sqrt(16Lb)) = 5216`, `S = X Y` with
`Y_x = X_x` at rate `749/750` and an independent redraw at rate `1/750`, so
the per-coordinate defect probability is `(1/750)(3/4) = 1/1000`.

### 3.1 `C_506` membership and its probability

* Claim (3) (all other shifts far): `E d_s = 3L/4` exactly, because each
  aligned pair is two distinct coordinates mod `hhat` and hence two
  independent uniform letters. Bounded differences over the `3 hhat`
  independent variables are `c <= 4` for `X_x` (two positions, each in at
  most two pairs), `c <= 2` for `E_x` and `Z_x`, so
  `sum c_i^2 <= (16+4+4) hhat = 24 hhat`. With
  `t = 3L/4 - theta_c - L/10 = 37435.92`, McDiarmid gives
  `exp(-2t^2/(24 hhat)) = exp(-1061.7)`, far below `exp(-200)`; the union
  over `< h^2 < 2^36` pairs is `< 2^-1495`.
* Claim (2) (counterpart): `d_hhat(a0)` is `Bin(L, 1/1000)` (the window meets
  each coordinate at most once since `L < hhat`), mean `100`; multiplicative
  Chernoff at `300 = 3 mu` gives `exp(-100)` per anchor, union
  `h exp(-100) < 1/4`.
* Claim (1) (distinct `(L-1)`-mers): for a counterpart pair, equality needs
  `Y_c = X_c` at `L-1` distinct coordinates, probability
  `(999/1000)^(L-1) <= 2^-99` (since `(1000/999)^1000 >= 2`), union over
  `hhat < 2^19` pairs `< 2^-80`. For a non-counterpart pair, each aligned
  coordinate pair is two distinct coordinates; greedily selecting disjoint
  pairs gives at least `(L-1)/4` independent `1/4`-probability equalities,
  so the per-pair probability is `<= 4^{-(L-1)/4}` and the union over
  `h(h-1) < h^2` pairs is `< 1`.
* Totality: `1/4 + 2^-80 + 1 + 2^-160` is **not** `< 1/2` as displayed; the
  non-counterpart bound must be stated sharply. It is
  `h^2 4^{-(L-1)/4} < 2^-49963` (my verifier checks
  `h^2 2^49963 < 4^{(L-1+3)//4}`), so the true total failure is `< 1/2` and
  the good event has probability `>= 1/2`. Repair: replace the displayed
  `< 1` by the sharper bound. (F4)
* Singleton fibre: distinct `(L-1)`-mers make the spectrum graph a simple
  directed cycle (one in- and one out-edge per vertex), whose unique Euler
  circuit up to rotation spells `S`; primitivity follows since a period would
  repeat an `(L-1)`-mer. Correct.

### 3.2 Close and far shifts

On the Lemma 2.1 event, for every anchor `a0` the close starts are exactly
`a0` and `a0+hhat`: self margin `(2-lambda)a` (exponent 619), counterpart
margin `(2-lambda)a - lambda^2 300` (exponent 562), far margin
`lambda^2(theta_c+L/10) - lambda a - 2a = lambda^2 L/5` (exponent 6070).
All `> 500`. The anchor good event has failure
`2h exp(-2a^2/L) <= 1/64` since `2a^2/L >= 544` and `128h < 2^544`. The
one-read success probability therefore satisfies
`|p - 2/h| <= e^{-500} < 2^-500`.

### 3.3 The length stage certifies `hhat = 110000`

Chebyshev at deviation `p/(4h)` with `p = 2/h` gives failure
`16h^3/m = 0.00065 < 1/1000` for `m = 2^18 L^3`. With `p` in
`[2/h - 3 2^-500, 2/h + 3 2^-500]`, the exact endpoint check gives
`|1/z - hhat| < 1/2`, hence `round(1/z) = 110000`, which lies in
`[L+1, 6L/5) = [100001, 120000)`. All five groups succeed with probability
`>= 1 - 5(1/64 + 1/1000) > 9/10`, and Boyer-Moore sees a strict majority.
The `L`-abstention rule does not fire. Correct.

### 3.4 The generator completes deterministically

The near-full generator of `separated-alignment-506.md` Sec. 2 at
`hhat = 110000` and confidence `5` has `b_hhat = 17`,
`m_gen = 96*17 = 1632`, `g_h = ceil(5/17) = 1`; the overlap of two length-`L`
arcs on the `hhat`-circle is `2L - hhat = 90000 > 0`, so every placement
comparison is defined; a minimizer exists, the consensus (with `A` at
uncovered positions, a main-path definition) is defined at every position,
canonicalization is defined, and one Boyer-Moore group ends with counter `1`.
No S1-S6 fallback path is taken. The `n_min` of `4 max(...)` makes both
half-block guards pass. Correct.

### 3.5 The probability and the fixed-word question

`1 - 5(1/64+1/1000) = 0.916875 > 9/10`, and the generator adds no failure,
so the wrong-verified probability is `> 9/10 > 1/8 = 2^-3` at `u = 3`, for
every finite `C_0` once `n >= max(C_0 N*, n_min)`.

The truth is supplied by a **random** construction, not written down. That is
sufficient: Lemma 2.1 shows the good-event set has probability `>= 1/2 > 0`,
hence at least one fixed word `S` satisfies all the properties; (P-sound) is a
universal statement over truths `S in C_506`, so one fixed counterexample
suffices. Theorem 2.2 then conditions on that fixed `S` and the probability
is over the reads only. The only repair is wording: say "there exists a word
`S` supplied by Lemma 2.1" (and keep the construction's randomness confined
to the existence proof), rather than "Let S be a word supplied by Lemma
2.1", which can read as if `S` were random at the time the read probability
is evaluated.

## 4. Item 3: Theorem 3.3 of the second note (PASS with repair, F5)

### 4.1 The word and its fibre

`L = 400`, `h = 800`, `S` has `C` at `0, 300, 600` (gaps `300,300,200`).
Direct computation: 400 windows with one `C`, 400 with two `C`; the 2-`C`
windows have distance `300` (200 windows) or `200` (200 windows).

The reconstruction argument is correct: summing window `C`-counts gives
`#C(T) = 3`; each gap `delta < 400` with multiplicity `m_delta` contributes
`m_delta(400-delta)` two-`C` windows (no window has three `C`s, since
`200+300 > 400`), so `m_300 = 2`, `m_200 = 1`, all other gaps zero, and the
gaps already sum to `800`, so the circular gap sequence is `(300,300,200)`.
Primitivity: a period would preserve the `C`-set, forcing shift `0`, `300` or
`600`, and the last two move a `C` to `100`. My verifier adds an exhaustive
`L = 8` analogue (`h = 16`, `C` at positions `0, 6, 12`, gaps `6,6,4`): among all
`2^16` binary words of length 16, exactly the 16 rotations of `S` have its
`L`-window multiset.

### 4.2 The count-2 classification

The lemma is true. My verifier enumerates **all** `r <= 3` patterns with a `C`
letter at `L = 400` (2,393,461 arms; a pattern without `C` has at least
`800 - 3r >= 791` occurrences) and checks the two occurrence windows of every
count-2 pattern: 1458 count-2 patterns, all with identical windows. It also
checks the equal-pair table: for every `C` offset `u in [0,360]` the three
candidate windows contain an equal pair (the first two for `u < 200`, the
last two for `u >= 200`).

One presentation error (F5): the note's displayed C-offset sets omit a
`u-300` term when `u >= 300`. For `u = 350` the window at `c_i = a` has
`C`-offsets `{50, 350}`, while the note's formula gives only `{350}`. The
equal-pair conclusion used by the proof is nevertheless correct.

### 4.3 The `903/1024` probability

* Discovery: the test interval separates count-2 from every other count with
  margin `> 1/(16L)`; the halving-lemma failure is
  `3 sum_j 2^{-(3+j+7)} = 3/512 <= 1/128` at exponent 3 (the good set is
  nonempty: the pattern `C` at offsets `0, 300` has count 2).
* Certification: `q = L - d >= 40`; the conditional mean lies in
  `{0,1/q,2/q}`, its variance is `<= 2/(qL)`, the covariance term is
  `<= 9R^2/q`, so `Var <= 577/q <= 5860/L`. With
  `m = 2^14 * 5860 * L^3` the Chebyshev failure at `1/(16L^2)` is exactly
  `1/64`; the reciprocal is within `L/(16L-1) < 1/2` of `L`, so the seven
  groups return the genuine in-band value `L` (no fallback mark) except with
  probability `<= 7/64`.
* Recovery: at `H = L` every translation is admissible; the means are `1/L`
  for the common letter and `0` otherwise, separated from `1/(2L)` by
  `1/(2L) >> 1/(16L)`. With `m_rec = 482344960000` reads, each of the
  `<= 1600` queries fails with probability far below `2^-22`; the union is
  `< 1/1024`. Exactly one estimate exceeds the threshold at every offset, so
  recovery completes and emits a length-400 word, which is not a rotation of
  the length-800 `S`.
* Assembly: `1 - (1/128 + 7/64 + 1/1024) = 903/1024 > 1/8`. The reserved
  total is `< 10^17`. Correct.

## 5. Item 4: scope and composition (PASS)

* Theorem 2.2 defeats exactly (P-sound) of `out_sep^{abst,L}`: the truth is
  in `C_506`, `h = 2.2L` is off the home class, and the branch emits a
  verified wrong word with probability `> 1/8` at `u = 3`. It does not defeat
  (P-complete) on `H_sep`, linear time, or any other branch.
* Theorem 3.3 defeats exactly (P-sound) of `out_gap^abst`: `h = 2L` is off
  `H_gap` (`3h < 4L` fails), and the emission is verified and wrong with
  probability `>= 903/1024`. It does not defeat (P-complete) on `H_gap`,
  linear time, or any other branch.
* The first note claims no refutation; its (P-sound) verdicts are OPEN and it
  says so.
* Composition: neither branch is scheduled, so
  `U_aud''' = {L < 400} union R4 union W_R1 union H_gamma3 union W_band
  union H7^2` and `C = 2^4149` are unchanged from
  [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1. Nothing
  open is called proved in either note; both say milestone 2 is not claimed.

## 6. Item 5: verifiers, independent reproduction, merge safety (PASS)

* Shipped verifiers: `python3 docs/research/verify_506_x9_certified_length_frontier.py`
  prints `OK: 522398 exact checks passed` (about 13 s);
  `python3 docs/research/verify_506_x9_certified_length_frontier2.py`
  prints `OK: 143 exact checks passed` (about 1 s). Both use exact
  integers/Fractions in their assertions. The second uses a float only to seed
  an integer square root, which is then corrected by exact loops.
* My independent verifier prints
  `OK: 76017 exact checks passed (separated arms enumerated: 2393461, count-2 patterns: 1458)`.
  It imports nothing from the audited scripts.
* Merge safety at `f5e762c6`:
  `git merge-tree --write-tree origin/optimal-noisy 88518585` exits `0`
  (tree `e8c0241a1656e7e0bc6af15742a1182e414204ea`), and
  `git rev-list --merges origin/optimal-noisy..88518585` is empty. The range
  is two linear commits: `95ed4052` (parent `55a9e051`) adds exactly the two
  `x9fin` files and `88518585` (parent `95ed4052`) adds exactly the two
  `x9fin2` files; both are signed by the repository identity.

## 7. Findings

* **F1** (`x9fin` Lemma 2.1; substantive, repairable): the displayed
  `h >= m(hhat-1/2)` does not follow from `|1/z - h/m| < 1/2` and
  `hhat = round(1/z)`; counterexample `h = 41`, `m = 10`, `1/z = 91/20`.
  Corrected: `h >= m(hhat-1)+1`, which still gives `hhat = L` at `h = 2L`,
  `h >= 2L+1` for wrong in-band `hhat >= L+1`, and `hhat <= L` for
  `h < 2L`.
* **F2** (`x9fin` Sec. 2.1; presentation): the "exact remaining event" needs
  the rounding good event; `hhat = round(h/m)` is not known unconditionally.
* **F3** (`x9fin` Sec. 3.3; repairable): the `c >= 3` sufficient condition
  `k > 2c/3` does not imply the `cH/8` margin (counterexample
  `L = 300, c = 100, k = 67, H = 399`).
* **F4** (`x9fin2` Lemma 2.1; bound sharpness): the displayed union bound
  totals `1.25` if the non-counterpart term is `< 1`; the actual bound is
  `2^-49963`, so the total is `< 1/2`.
* **F5** (`x9fin2` Lemma 3.2 proof; presentation): the C-offset sets omit
  `u-300` for `u >= 300`; the equal-pair conclusion and the lemma are
  correct.
* **F6** (minor displays): the `x9fin` exponent `126.4` is `126.394`
  rounded up; the `x9fin` text says the spectrum probe covers `L = 4..12`
  while its verifier loops `L = 4..10`; the `x9fin2` "for every anchor"
  Chernoff union and the `h^2` McDiarmid union are correct but slightly
  loosely displayed.

## Ledger

* **Question.** Adversarially audit `x9-certified-length-frontier-506.md`
  at `95ed4052` (theta correction and exponents, `h = 2L` blocking,
  gap-marker multiplicity reduction) and
  `x9-certified-length-frontier2-506.md` at `88518585` (Theorem 2.2
  separated refutation with its probabilistic `XX'` word, Theorem 3.3 gap
  refutation at `L = 400`), check that each refutation defeats exactly full
  (P-sound) and that the composition is unchanged, run both shipped
  verifiers, write an independent exact verifier, and test merge safety.
* **Result.** No fatal error, no FAIL. Item 1: the theta correction and
  both exponents are right (`242.827`, `126.394`); the `h = 2L` blocking is
  right but Lemma 2.1's displayed inequality is false (F1, repairable); the
  gap criterion `2kL > cH` is right and the `c >= 3` sentence needs the
  margin (F3). Item 2: Theorem 2.2 stands - `S in C_506` with the stated
  probability (the total-failure display needs F4's sharpening), exactly one
  counterpart close start per anchor, all other shifts far, the length stage
  certifies `hhat = 110000 in [L+1,6L/5)`, the generator completes
  deterministically, and the wrong-verified probability is `> 9/10` at
  `u = 3` for every finite `C_0`; the construction is random but existence
  suffices for (P-sound). Item 3: Theorem 3.3 stands - the `L = 400` word is
  primitive with a singleton fibre, every count-2 pattern has identical
  occurrence windows (reproduced by complete enumeration), and the emission
  probability is `903/1024`. Item 4: both refutations target exactly full
  (P-sound); the composition `U_aud'''`, `C = 2^4149` is unchanged and
  nothing open is called proved. Item 5: shipped verifiers pass
  (`522398`, `143`), my verifier passes (`76017`), and `x9fin2` merges
  cleanly into the newest `origin/optimal-noisy` with no merge commits.
* **Epistemic class.** Independent audit of someone else's research notes;
  my own exact finite computations, complete enumerations at `L = 400` and
  `L = 8`, and re-derivations. Not a Lean result, not a peer-reviewed
  publication, not a new theorem.
* **Assumptions.** The #506 scope lock; exactly `epsilon = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; `u >= 3`; Definition P with Definition V;
  the audited source statements at their corrected scopes.
* **Evidence.** The audited notes and verifiers at `95ed4052` and
  `88518585`; the context notes of Sec. 0; the shipped verifiers' outputs;
  [verify_506_x9_certified_length_frontier_audit.py](verify_506_x9_certified_length_frontier_audit.py);
  `git merge-tree` and `git rev-list` at `f5e762c6`.
* **Failed approaches.** I tried to break the `L = 100000` separated
  construction at its load-bearing points (the McDiarmid differences, the
  two-close-start frequency, the rounding to `h/2`, the generator at
  `hhat`): the only defects found were the displayed union bound (F4) and
  wording, never a false conclusion. I tried to find a count-2 pattern at
  `L = 400` with different occurrence windows: complete enumeration found
  none (1458 count-2 patterns). I tried to rescue the first note's Lemma 2.1
  as displayed: it is false (F1), though its consequences survive.
* **Recommended next packet.** (i) Repair `x9fin` Lemma 2.1 and its
  "exact remaining event" (F1-F2), and add the margin to the `c >= 3`
  sentence (F3). (ii) Since both abstaining X9' branches are now refuted,
  record in the X9' line of the composition the two mechanisms
  (`m_a = 2` in-band aliasing at `h > 2L`; overlapping identical-window
  count-2 aliasing at `h = 2L`) as the required targets of any further
  repair, without scheduling anything. (iii) If the owner wants a
  sound X9' branch, require the length certificate to distinguish
  `hhat = L` from a genuine `L` and to reject any `m_a >= 2` certificate,
  and re-analyse both halves.
* **Branch and commit.** `research/506-s49-x9faudit-20261212`, based on
  `origin/optimal-noisy` at `f5e762c6`; this audit note and its verifier are
  committed on the branch (signed).
