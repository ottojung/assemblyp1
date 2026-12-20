# Independent audit of the O5 far-singleton frontier packet: the atom, the factorisation, the floors and the three-word exact search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`, `L >= 400`)

Status: **independent audit note; the audited packet is
[x10-o5-front-506.md](x10-o5-front-506.md) on
`origin/research/506-s50-o5front-20261220` (base `8f1b839b`, merged with
`origin/optimal-noisy` `fa4b63ac` on this audit branch). Verdicts are per item
below; five repairs are applied on this audit branch (R-O5FR-1--R-O5FR-2 to
the packet note, R-O5FR-3--R-O5FR-4 to its verifier, R-O5FR-5 to the O5
gap-map entry), and an `AUDIT-STATUS` paragraph is added to the O5 entry. The
universal O5 statement stays OPEN; O5 stays OPEN; no milestone is
completed.**

Session 50, 2026-12-20, branch `research/506-s50-o5frontaudit-20261220`,
based on `origin/research/506-s50-o5front-20261220` (`8f1b839b`) with
`origin/optimal-noisy` (`fa4b63ac`) merged first. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20`, `B = L` slice, `L >= 400`, `h` and `B`
unknown to the estimator, `N_A <= C N*` uniform in `B >= L` and
`0 < delta <= 1/8`, worst-case `O(nL)`). No other noise rate is considered and
no goal is changed.

The record this audit builds on, read first on `origin/optimal-noisy` and used
only in its repaired form: [x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8),
[x10-o5-res14-506.md](x10-o5-res14-506.md) with
[x10-o5-res14-506-review.md](x10-o5-res14-506-review.md) (R-O5R14-1),
[x10-o5-res13-506.md](x10-o5-res13-506.md) with
[x10-o5-res13-506-review.md](x10-o5-res13-506-review.md)
(R-O5R13-1--R-O5R13-4), [x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md)
(R-O5R12-1--R-O5R12-2), [x10-o5-res11-506.md](x10-o5-res11-506.md) with
[x10-o5-res11-506-review.md](x10-o5-res11-506-review.md)
(R-O5R11-1--R-O5R11-2), [x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
[x10-o5-trace-506.md](x10-o5-trace-506.md), and the earlier O5 notes and
reviews they cite. The repaired forms in force are respected: `s = sqrt(ln
2/(2L)) = 0.0294352505...` (R-O5R9-1), the res9 Corollary 3.2 condition as the
first display only (R-O5R9-2), `Q` (not `S1`) as the located step (R-O5R7-2,
R-O5R8-2), `X6080 in RES''` (R-O5R9-5), no `Tau = T_run` (R-O5R9-4), no `Psi =
s` crossing claim (R-O5R11-2), and no "equivalently" for the two sufficient
routes (R-O5R10-2).

My verifier is
[verify_506_x10_o5_front_audit.py](verify_506_x10_o5_front_audit.py), written
for this audit and sharing no code with the packet's: my own Aho-Corasick
construction, my own modular products (sparse prefix and suffix steps, the
origin product assembled from a 16-step special segment cached by its
16-letter window, wrapped origins by contiguous range products), my own prime
set (112 primes descending from `2399999`, product 2374 bits, all in
`[2300000, 2400000]`, disjoint from every O5 prime set on record), my own CRT,
my own `F_J` automaton DP, my own exhaustive enumeration of the literal read
law, my own full-cycle hit DP, my own maximum spanning trees, and my own
parsing of the note and of the gap-map paragraph.

## 0. Summary

Independent audit `o5frontaudit-20261220` (2026-12-20) of
[x10-o5-front-506.md](x10-o5-front-506.md). My verifier prints
`2994 checks, 0 failed` and `OK` on all three family words: items 1-7 **PASS**;
item 8 **PASS with repairs** R-O5FR-3--R-O5FR-4; item 9 **PASS with repair**
R-O5FR-5. The atom containment, the far-window factorisation (which reproduces
`p_loc - Sigma0` exactly and adds nothing), the bad-origin bound, all three
floor rows and all three exact-search rows are independently reproduced with
a disjoint prime set. The universal O5 statement stays **OPEN**.

## 1. My verifier and its counts

`python3 docs/research/verify_506_x10_o5_front_audit.py` prints, in the
delivered run, `2994 checks, 0 failed` and `OK`. The block counts are
`[0] 9`, `[S] 87`, `[F] 5`, `[A] 82`, `[P] 188`, `[V] 9`, `[C] 2436`,
`[D] 60 + 19`, `[B] 18`, `[E] 72 + 9`. `[C]` is the cost: 112 primes x 3 words,
exact CRT with a modulus above `60^400`, every origin in its a priori range
with every residue re-checked, then the margin algebra in exact `Fraction`
arithmetic.

The default run covers the first two words (`--full` adds the third). Cold,
the residue work runs at about `3.6` s per prime-word on this host, so the
default is about `14` minutes and `--full` about `20`; with a full residue
cache (`--cache DIR`, re-validated by fresh spot residues) the delivered
`--full` run takes `43` s. Peak memory is `365 MB` maximum resident (the
prefix and suffix product lists, 401 matrices of `178 x 178` float64, about
`102 MB` each), well under the `1.5 GB` limit. On this shared host long cold
runs are killed from outside; the delivered run was obtained in short chunks
with the documented resumable cache (`--chunk K`, `--cache-only`), which
changes no decision. No randomness; at most one process.

## 2. Item verdicts

### Item 1 - the atom containment at a far singleton: PASS

* The structural half is immediate from the definitions and is checked
  exactly: for every anchor `j` and every family word, `W_j[j] = Z[0] = c*`
  (`16` equalities per word, `[S]`). A hit at origin `r` is a window match
  with `t + j = r`, and `r` lies in the window, so the read letter there is
  `W_j[r-t] = W_j[j] = c*`: `H_r <= {read letter at r = c*}`.
* The numeric half is checked exactly at `L = 400` with a two-window joint
  DP: `f(r) <= 1/60` at the far singleton `G`, and
  `J(r,b) = P(H_r cap H_b) <= f(b)/60` at `b = r + 40` and `r + 80` (both
  windows disjoint from the singleton's, so `J(r,b)` is a real joint
  computation, not a product; it is `0.77... f(b)` at `b = r + 40`).
* The toy enumeration (`w = 2`, five words, one at `w = 3`) counts every
  read with a far-singleton hit and verifies `atom_bad = 0` (nonvacuous:
  hits were counted).

### Item 2 - the far-window factorisation: PASS

* `P(O_0 cap U_far) = p_loc P(U_far)` is checked exactly on all three words
  by a full-cycle hit DP with the circle cut between positions 15 and 16: in
  that frame `H_0`'s 31-window is the last 31 positions and `U_far`'s region
  the first block, so one linear pass sees every circular window exactly
  once (no wrap assumption). The same DP reproduces `P(H_0) = p_loc`, a
  nontrivial consistency check of both sides.
* The floor is reproduced exactly and nothing is added: `P(U_far) <= S_far`,
  `P(O_0 cap U_near) <= J_near`, and
  `p_loc - Sigma0 = p_loc - J_near - p_loc S_far` identically, so the
  identity gives back exactly the audited floor `p_loc - Sigma0` and no
  improvement. The trace note's Section 4 indeed records the disjoint-`U`
  improvement as failed.
* The toy enumeration checks the factorisation exhaustively at `w = 2`.

### Item 3 - the bad-origin bound `B_{r'} >= P_{r'-r}`: PASS

* The statement is correct: `d = r' - r != 0`, `Z[r'-d] = Z[r]` is a
  singleton letter and `r' != r` has no other occurrence, so
  `Z[r'-d] != Z[r']`, i.e. `d` is bad at `r'`, and `B_{r'}` is a sum over bad
  shifts that includes `P_d`.
* Remark 2.4a is correct: combined with `M_{r'} >= Psi_0` it gives
  `B_{r'} <= Q` and hence `P_d <= Q`, which is already `Q = sum_{d != 0}
  P_d`; it adds no bound. The toy verifier checks the instance exactly.
* On the family words `M_{r'} >= Psi = Psi_0` holds, so the chain is real
  and empty, as the note says.

### Item 4 - the exact floor comparison on the three frontier words: PASS

All seven cells of both tables are reproduced at their printed precision
with my own code and prime set (exact rationals, correct rounding at the
printed precision, never substring):

| word | `P` | `P_0` | `Psi_0` | `S_sum` | `Phi` | `Sigma0` | `S1` | `p_loc - Sigma0` | best floor | threshold |
|---|---|---|---|---|---|---|---|---|---|---|
| `ACA_b132` | 0.348767889540306 | 0.253963649132171 | +0.059159 | 1.010694700 | -0.340473030 | 0.756018701 | 0.254675999 | +0.014202969 | 0.183593 | 0.239102 |
| `ACA_b136` | 0.338274864727245 | 0.244300131803819 | +0.050325 | 1.044687452 | -0.374465782 | 0.782200656 | 0.262486797 | -0.011978986 | 0.170642 | 0.233855 |
| `ACA_b140` | 0.328075407694533 | 0.235004318938186 | +0.041933 | 1.078680204 | -0.408458534 | 0.808382610 | 0.270297594 | -0.038160940 | 0.158078 | 0.228755 |

The two coincident floors are equal exactly
(`P - (1 - p_loc - P[N=0]) = P + P[N=0] - (1 - p_loc)`), every floor is below
the exact `P_0`, and the exact gaps to the thresholds are
`0.055509 / 0.063213 / 0.070677` (the note's `0.0555` at `b = 132` is the
first; R-O5FR-2). `(P + 1/10 + Phi)/2` is `+0.054147 / +0.031905 / +0.009808`
and the `(P + 1/10 + s)/2 <= 0.239102 / 0.233855 / 0.228755` brackets hold
with `s` at its upper bracket.

### Item 5 - the exact search on `A^2 C A^b G T^t`: PASS

* Prime set: the packet's `112` primes reproduced by my own sieve-free primality
  test descending from `2499999` are exactly `[2498359, 2499997]`, product
  `2381` bits against the `2363` needed for `60^400`. It is disjoint from the
  22 recorded O5 ranges (whose minimum is `2796223`), from the fs audit's
  set below `2.6 x 10^6`, and from mine (`112` primes in
  `[2398391, 2399993]`, product `2374` bits).
* All three words are `SING` with `c* = C` at `p = 2`, primitive, outside
  `H^(16)`, with exact cyclic runs `A^2 C A^b G T^t`, `R = 2.728712 /
  2.821912 / 2.915112 > 3/8`, failing `ARC` with `M(2,15) = 265` and
  `M(0,15) = 292` (both recomputed by my own `F_J` DP, with `M(15,15) = 169`),
  and empty `SPLITF`/`SPLITCLEAN` premises.
* All three are far-singleton (`G` at `Z`-position `133`), with `T_exact = 0`,
  `Psi = Psi_0 = +0.059159 / +0.050325 / +0.041933 > s`; `P = 0.348768 /
  0.338275 / 0.328075`, so the first two are above the gate `P > 1/3` and the
  third below: the gate crossing is bracketed in `(136, 140]`.
* No word is a `RES'''` member (`P > 1/3` and `Psi <= s` fails everywhere)
  and no above-gate word has `Psi_0 <= s`; the box criterion
  `Q > (P - 1/10 - s)/2` is above `0.1019` at `b = 136` and the exact `Q` is
  at most `0.094804`.
* Independent recomputation: all three words were recomputed (Item 4), not
  just one.
* Note on wording: the family has no `b = 138` word, so "exactly between
  `b = 136` and `b = 140`" is the interval `(136, 140]`, which the exact
  values do establish; it does not pin an integer `b`.

### Item 6 - the failed approaches are recorded, not used: PASS

* The far-structure `P_0` bound: the atom caps single far contributions at
  `1/60`, the factorisation reproduces the floor exactly, and the far tree is
  dominated: `p_loc Tree_far = 0.004896 / 0.005118 / 0.005341` is smaller
  than the res13 tree `0.006375 / 0.006598 / 0.006820` (my own MSTs from the
  exactly known 31-spaced weights). The res13 tree floor adds only `0.006`.
* The structural cap: `Q = 0.094804 / 0.093975 / 0.093071 <=` the exact
  `sum_{d != 0} min(r_d, 1/60) = 1.965597 / 2.032254 / 2.098911`, far above
  the needed `0.102` - valid but useless, as recorded.
* The recorded box: the res14 tuple
  `(P, P_0, S_sum, Sigma0, S1, P[N=0]) = (7/20, 1/5, 73/100, 29/50, 3/20,
  7/100)` has `Psi_0 = -1/20 < s`, `T_exact = 0`, `Q = 3/20 > 1/10`, and it
  satisfies the recorded box lines I can state exactly (`1/3 < P <= c - 2z_0
  + s`, `Q > (7/30 - s)/2`, `P_0 < P - 0.1019`, `P_0 <= (P + 1/10 + s)/2`,
  `z_0 <= P[N=0] < z_need`, `P_0 >= p_loc - Sigma0`, `P_0 >= P - S1`,
  `P_0 <= min(P, p_loc)`, `Sigma0 <= S_sum`, `S1 = S_sum - Sigma0`,
  `Q <= 1 - p_loc - P[N=0]`, `Phi <= Psi_0`).
* None of them is used in a proof line: the note's decisions are exact values
  plus the proved lemmas.

### Item 7 - scope: PASS

O5 stays **OPEN** and no leaf is upgraded; milestone 2 is not claimed
complete; no merged theorem is contradicted (the note only uses the audited
imports at their scopes); exactly `eps = 1/20`; no Lean file is touched, so no
new `axiom`, `sorry` or `admit`; and no claim removed by an earlier audit is
reintroduced (no `Psi = s` crossing, no `S1` located step, no `Tau =
T_run`, the res9 condition only as the first display). `RES'''` emptiness is
neither proved nor refuted and `(DICH)` stays open.

### Item 8 - the verifier: PASS with repairs R-O5FR-3--R-O5FR-4

* Rerun on this host: `1820 checks, 0 failed, OK` for the default and `2676
  checks, 0 failed, OK` with `--full`; peak memory `251.5 MB` (the note's
  `252 MB`); warm `34.6 s` default and `73.1 s` with `--full` (the note says
  `40 s` and `47 s`; timing is host-dependent and no decision depends on
  it); the cold cost measured here is about `2.15` s per prime-word (the note
  quotes a conservative `3.6`).
* Exact parsing: table cells are parsed structurally and compared as exact
  rationals at their printed precision (`dec_ok`), the gap-map paragraph is
  tokenised and its five decimals are compared the same way, never by
  substring. Every block failure is fatal: `FAILS` gives exit 1, an
  incomplete residue pass exit 2, an exception aborts.
* Defects repaired: (R-O5FR-3) the check counts were printed but not
  asserted - they are now pinned (`1822` default, `2678` with `--full` after
  the repair); (R-O5FR-4) the `OPEN` label mutation `M3` was only a
  harness-side check (it verified that the string was replaced, not that any
  pin caught it) - the note's `OPEN` label is now pinned (at least twice, no
  `CLOSED` label) so the mutation is genuinely caught.
* Not vacuous, and not complete: the [A] toys are exhaustive, the [V] fast
  factorisation is checked against a direct dense product at `L = 33` for
  four origins and at `L = 400` for two, and the [E] mutations of a numeric
  cell, a row label and a gap-map decimal are all caught. Statement-level
  prose mutations still survive the packet's pins: replacing `112 primes`
  by `999 primes` in the note leaves the verifier green (recorded, not a
  decision).

### Item 9 - the gap-map update: PASS with repair R-O5FR-5

* The O5 entry text is accurate: its five pinned decimals
  (`0.183593`, `0.239102`, `+0.059159`, `+0.050325`, `0.348768`) are exactly
  reproduced; it describes the atom containment, the factorisation as
  reproducing the audited floor and adding nothing, the bad-origin bound,
  the exact search with `T_exact = 0` and the gate bracket, all as in the
  note; and it upgrades no label (`O5 stays **OPEN**`).
* R-O5FR-5: the paragraph heading was the only recent O5 entry without the
  `; unaudited` marker of the convention used by the fs entry; the marker is
  added, and the `AUDIT-STATUS` paragraph below it now records this audit.

## 3. Repairs applied on this audit branch

* **R-O5FR-1** (note, Section 4 repair notes): the claim "at least `1.71`
  times `s`" is false at `b = 136` (the exact ratio is `1.70969...`); the
  three occurrences now say `1.70`. No decision changes.
* **R-O5FR-2** (note, ledger): the single gap `0.0555` was attached to all
  three threshold rows; the ledger now displays `0.0555 / 0.0632 / 0.0707`.
* **R-O5FR-3** (packet verifier): the check counts are pinned and
  asserted.
* **R-O5FR-4** (packet verifier): the note's `OPEN` label is pinned.
* **R-O5FR-5** (gap map): the O5 entry heading is marked `unaudited`.

## 4. What the exact values decide

All three words are far-singleton `RES'` words with `Psi_0 > s` and
`T_exact = 0`, so they are `RED_exact` and none is in `RES'''`; the first two
are above the gate and the third below it, so the exact values bracket
`P = 1/3` in `(136, 140]` and the `Psi_0 = s` crossing is below the gate on
this family (consistent with, but not proving, the fs screen). The best
recorded floor is still `0.0555` (at `b = 132`) below its threshold, and the
joint-law floor is the weakest on the two above-gate words and negative there.
No recorded inequality closes the band, as the res14 box shows.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5FR-1--R-O5FR-5 (applied on this audit branch); every packet item passes after the repairs, the three family rows and the exact search are independently reproduced with a disjoint prime set, and the universal O5 statement stays OPEN**
