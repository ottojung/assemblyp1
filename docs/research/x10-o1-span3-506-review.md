# Independent audit of `x10-o1-span3-506.md`: the full-span conjecture at `r0 = 3` (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1SP-1-R-O1SP-3, applied on
this audit branch to the note and the packet verifier.** Session 50,
2026-12-21, audit branch `research/506-s50-o1span3fixaudit-20261221`, based
on the target branch `research/506-s50-o1span3fix-20261221` at `96a6578e`
merged with `origin/optimal-noisy` at `671d7f2d`. Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate. `O1` stays **OPEN** on
`Res400`, ENTRY E10 stays `LABEL: OPEN`, no leaf is upgraded and milestone 2
is **not** claimed.

Target note: [x10-o1-span3-506.md](x10-o1-span3-506.md) and its verifier
[verify_506_x10_o1_span3.py](verify_506_x10_o1_span3.py).

Audit verifier (written from scratch, no packet code reused):
[verify_506_x10_o1_span3_audit.py](verify_506_x10_o1_span3_audit.py),
`570` exact checks with a pinned total, about `25`-`60` s (machine load) and
`32` MB peak RSS, standard library only, exact integers and `Fraction`s, no
floating point in any decision, every block failure fatal.

Inputs consulted on `origin/optimal-noisy` (tip `671d7f2d`), with every
imported statement checked against its source:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the O1 and E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with
every `AUDIT-STATUS`; [x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
[x10-o1-d0-506.md](x10-o1-d0-506.md), [x10-o1-jp-506.md](x10-o1-jp-506.md),
[x10-o1-tbdec-506.md](x10-o1-tbdec-506.md),
[x10-o1-rig-506.md](x10-o1-rig-506.md),
[x10-o1-lens-506.md](x10-o1-lens-506.md) with their reviews;
[x7-q3-506.md](x7-q3-506.md) with [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); [x7-o1-r0-506.md](x7-o1-r0-506.md) with
[x7-o1-r0-review-506.md](x7-o1-r0-review-506.md) (R-r0-1..6);
[x7-o1-tb-506.md](x7-o1-tb-506.md) with its review (R-TB1..7); and
[x7-balance-506.md](x7-balance-506.md) with
[x7-balance-audit-506.md](x7-balance-audit-506.md). Only repaired forms are
used below.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The full-span conjecture at `r0 = 3`: exact statement, proof or exact counterexample, not overclaimed | **PASS with repairs** R-O1SP-1, R-O1SP-3: the counterexample is exact and complete (independently recomputed) |
| 2 | The general `r0` statement if reached | **PASS**: correctly not reached; the note proves neither alternative and says so, and the instance does satisfy `r0 (L - span A) = 6 = O(L)` |
| 3 | The exact optimal full-window joint weight | **PASS**: the quoted repaired form is exact; the optimum and the matrix identity are re-derived exactly at a small instance |
| 4 | Every exact computation | **PASS with repair** R-O1SP-2: the packet verifier reruns (`530`, `540` with `--census`) and every value is reproduced by the independent verifier; the `A3*` variance used the degree instead of the witness span |
| 5 | Imports at their audited scope, repaired forms, no removed claim reintroduced | **PASS**: each import checked against its source; `r0 <= L-1` appears only as `OPEN` |
| 6 | Failed approaches recorded, not used | **PASS**: rotation heuristic recorded; zero-marginals-alone and the centered enlargement are not used; the witness is uncentered |
| 7 | Scope: O1 OPEN, no leaf upgraded, milestone 2 not complete, `epsilon = 1/20`, no new axiom/sorry/admit | **PASS**: E10 stays `OPEN`, only `epsilon = 1/20`, no `axiom`/`sorry`/`admit` |
| 8 | The verifier: counts pinned, fatal blocks, exact parsing, non-vacuous, >= 10 further mutations | **PASS with repairs** R-O1SP-1, R-O1SP-2: pinned total and fatal blocks confirmed; 18 further mutations run, 14 caught and 4 surviving (coverage weaknesses, below); the `N_7` pin is a prefix, and the note overstated the lag count |
| 9 | The gap-map update accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O1SP-2: accurate except the same `A3*` variance; labelled "not independently audited"; no label upgraded |
| 10 | Branch history: the force-push added only the attribution trailer; final tip signed; content equals the ledger | **PASS**: verified exactly from the reflog (identical trees for all four commit pairs, only the `Co-authored-by` trailer added); all commits signed |

## 1. The full-span conjecture at `r0 = 3` (item 1) -- PASS with repairs

**Exact statement refuted.** Conjecture 4.2 of
[x10-o1-band-506.md](x10-o1-band-506.md) §4.2: every `S in PB1` with
`r0 >= 3` has a separating offset set `A` at degree `r0` with
`span A = L-1`. The note exhibits one `S in PB1` with `r0 = 3` and no
separating triple of span `L-1`.

**The counterexample, recomputed independently.**

* `p = 401` prime, `L = 400`, `X = C A A C A A A C A^393` (one-set
  `{0,3,7}`), `Y = C A A C A^393 C A A A` (one-set `{0,3,397}`). Both are
  primitive, have `401` distinct `L`-windows and `401` distinct
  `(L-1)`-mers (simple cycles), share no `L`-window (edge-disjoint), and
  share exactly one `(L-1)`-mer, the pinned
  `A^2 C A^393 C A A`. `X` is not a rotation of `Y`.
* Pair balance: the directed difference multisets of `{0,3,7}` and
  `{0,3,397}` are both `{3,4,7,394,397,398}`, so `M_t(X) = M_t(Y)` for
  every lag. I checked all `401` lags (the packet verifier checks the
  `400` lags `0 <= t <= L-1`, the range the definition needs) and eight
  further offset pairs by the translation identity.
* `S = X^M Y`, `M = 4^99 - 1`, `h = 401 * 4^99 =
  161095538936963775123081699757201550902850850126724981738962944`; from
  the audited two-petal theorem (`m2 = 1`), `S` is primitive with singleton
  fibre (`S in C_506`). The bouquet window multiset is `M c_X + c_Y` at the
  shared vertex (checked at `m = 2, 3`; the alignment matters and is
  verified).
* `S in PB1`: `K = 16356417` (exact ceiling of `L sqrt(V^L)`),
  `K4 = 457021018860390896653427120938196211334293993428018143940742737`,
  `K <= h < K4`; `h^4 >= 400 * 4^400` `(D)` (and `(D)` fails at `h = K`);
  `n = N_7(4^L, 400, 3) = ceil(22548731222 * 4^1600 * 3/400)` is the exact
  ceiling, has `972` digits, leading digits `334325496342061`, and
  `N_7 >= 4D`; the eligible chain is `H = 401(a+1)` for
  `14*4^97-1 <= a <= 18*4^97-1`, `4^98+1` values, and the chain range
  `[L,U]` is non-binding (`L <= 7h/8`, `9h/8 <= 4^L <= U`); consecutive
  eligible spectra differ by one lap of `X`, so `J = 1` with varying cycle
  `X` (length `401 >= L`), `W = Y` pair-balanced against `X`.
* `r0 = 3`: degree 1 agrees (letter counts), degree 2 agrees (pair
  balance), and `(0,3,7)` separates: `(0,0,0)` occurs `394` times in `X`
  and `395` in `Y`, `(1,1,1)` once in `X` and never in `Y`.
* **Theorem 3.1**: exhaustive over all `C(399,2) = 79401` offset triples
  `(0,s,t)`, `1 <= s < t <= 399`, exactly six separate,
  `(3,7),(3,397),(4,7),(4,398),(394,397),(394,398)`, with spans
  `7,7,397,397,398,398`; none has span `399`, so every separating triple has
  span at most `L-2`. Translation invariance covers every `3`-set of span
  `L-1` inside `[0,L-1]`. I recomputed the scan independently (conditional
  tables for binary words with equal pair marginals, cross-checked against
  direct tables) and reproduced the six triples, the spans and the maximum
  `L-2`.

**Not overclaimed.** The note states explicitly that the literal band
statement is not refuted (the instance has a separating triple at span
`L-2`, so `r0 (L - span A) = 6 = O(L)`), that `r0 >= 4` and `TB` are
untouched, and that `O1` stays OPEN. I agree with each.

**Repairs.** R-O1SP-1 (the note said the verifier checks `401` lags; it
checks `400`). R-O1SP-3 (the monotone chain's `[L,U]` range was omitted;
it is non-binding here, as checked).

## 2. The general `r0` statement (item 2) -- PASS

The note does not reach the decision. Section 5 states that deciding the
literal band needs either a proof that some separating `A` has
`r0 (L - span A) = O(L)`, or an instance where every separating `A` has
`r0 (L - span A) = omega(L)`, and that neither is proved. For the instance,
`maxspan = L-2` gives `r0 (L - maxspan) = 6`, so the `O(L)` alternative
holds there -- correctly described as not refuting the band. No general
lower bound is claimed.

## 3. The exact optimal full-window joint weight (item 3) -- PASS

The note quotes the repaired R-O1B-4 form only in its recommended packet
(b): at the full window the exact optimal ratio is
`p^2 h^2 sum_y (mu(y) - mu_C(y))^2 / mu(y)` with `mu = K^{tensor L} P_S`,
`mu_C = K^{tensor L} P_C`, the second-moment matrix in weight coordinates is
`M^{tensor L} diag(P_H) (M^{tensor L})^T` with `P_H = mu`, its inverse
`K^{tensor L} diag(mu)^{-1} K^{tensor L}`, and the covariance is that matrix
minus `P_S P_S^T` (`M` is the inverse of `K`). This is the repaired form,
not the pre-repair ratio.

My verifier checks it exactly at a small instance (`L = 2`, binary
alphabet, a symmetric rational kernel `K`, `h = 5`, `p = 3`,
`S = CAACA`, `C = CAA`): `M = K^{-1}` exactly and `M^{tensor 2}` is the
inverse of `K^{tensor 2}`; for `d = p h (mu - mu_C)` the maximum of
`(d.v)^2 / Var_mu(v)` equals `p^2 h^2 sum (mu - mu_C)^2/mu`, certified by
`c_opt Sigma - d d^T` being PSD (all principal minors nonnegative, exact
rationals) with `v* = d/mu` attaining it; the pre-repair ratio differs on
the same instance. Note the repaired wording: `M^{tensor L} diag(P_H)
(M^{tensor L})^T` is the second-moment matrix (not the covariance), so its
inverse is the stated one and the covariance is that matrix minus
`P_S P_S^T`.

## 4. Every exact computation (item 4) -- PASS with repair

`python3 docs/research/verify_506_x10_o1_span3.py` prints
`OK: 530 checks passed` (about `2` s) and
`OK: 540 checks passed (including the p = 401 census)` with `--census`
(about `2` min on this machine). Every computed claim is reproduced by my
independent verifier: the pair data, the exhaustive triple scan, the
witness tables, the bouquet multiset, `K`, `K4`, `h in R3`, `(D)` and its
failure at `K`, the exact `N_7` (digits, leading digits, ceiling), `D <= n/4`,
the chain endpoints and length, the rounding identities, the small-scale
fibre counts, and the whole census (`13400` groups, `1782` shared-one,
`0` triple-balanced, `27` full-span, `1755` without, `45` with a small
witness, `1710` without, `9` at span `L-2`).

**Repair R-O1SP-2.** The `A3*` witness `(0,3,7)` has span `7`, but the note
displayed `Var_3 = 9 alpha^6/(L-3) + 1/4`; Definition 4.1 of
[x7-o1-tag0-506.md](x7-o1-tag0-506.md) sets `Var_P = 9 alpha^6/(L-t) + 1/4`
with `t` the span, so the exact value is `9 alpha^6/(L-7) + 1/4`:
`560 Var_P L = 142072959763375/2254558208 = 63015.875... < C' =
1252698796`. The conclusion `S in A3*` is unchanged (the threshold is about
`5*10^-5` of `C'`, far below `N_P^2 = 401^2`). The displayed `Var_3` was
smaller than the exact `Var_P`, so the packet verifier's check did not by
itself imply the `A3*` inequality; the verifier now uses `L-7` (same check
count) and the note is corrected in Remark 3.4 and verdict row 7.

## 5. Imports (item 5) -- PASS

Each imported statement was checked against its source in repaired form:

* Two-petal theorem: [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5 as
  repaired by R-r0-1 (factor `m2` in (4)), R-r0-2 (singleton only for
  `m = 1` or `m2 = 1`), R-r0-3 (conditional on one shared vertex). The note
  uses (1), (3), (4) with `m2 = 1` and one shared vertex, all in the
  repaired form; the `N_P` in Remark 3.4 carries `m2`.
* `r0` range: `r0 <= L` from [x7-o1-tb-506.md](x7-o1-tb-506.md)
  Corollary 4.3 as repaired (R-TB1); `r0 in [4,L]` for triple-balanced
  truths from [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2
  (R-O1P-1). The removed `r0 <= L-1` argument is not used or
  reintroduced: the note mentions `r0 <= L-1` only as `OPEN`.
* Monotone chain: [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
  §3 (`7/8 <= H z_min <= 9/8`, `sum_w c_H(w) = H`, vertex balance,
  `c_H(w) = floor(H z_w + 1/2)`, laps on disjoint heavy cycles) -- matches.
* Branch constants: `C_Q(3) = 22548731222`, `C' = 1252698796`,
  `N_7(B,L,u) = ceil(C_Q(Q) B^4 u/L)` from [x7-q3-506.md](x7-q3-506.md)
  §§4.1-5 (R1-R5).

No import is used outside its audited scope.

## 6. Failed approaches (item 6) -- PASS

Recorded and not used: (i) proving Conjecture 4.2 from pair balance and
circular structure -- refuted by the instance; (ii) the rotation heuristic
-- `Y` is not a rotation of `X`, so the equal pair marginals come from the
equal distance multiset, not from a rotation symmetry (the packet's
"rotation inside the window is not a symmetry when `h` does not divide `L`"
is respected: no rotation argument appears); (iii) the "almost full span"
strengthening -- false (`9` of `1755` reach span `L-2`); (iv) the `r0 = 4`
analogue with three markers -- no shared-one pair is triple-balanced;
(v) the abandoned draft verifier -- see item 10. The zero-marginals-alone
route refuted by the localization function and the centered-coordinate
enlargement are **not** used: the witness `(0,3,7)` is an uncentered triple
and no centered weight appears.

## 7. Scope (item 7) -- PASS

`O1` stays **OPEN** on `Res400`; ENTRY E10 stays `LABEL: OPEN`; no leaf is
upgraded; milestone 2 is not claimed; exactly `epsilon = 1/20` appears (no
other rate); there is no new `axiom`, `sorry` or `admit` (exact word scan of
the note and both verifiers); no general lower bound is claimed.

## 8. The packet verifier (item 8) -- PASS with repairs

The count is pinned (`CHECKS_PINNED = 530`, `+10` for `--census`, asserted at
the end), every block failure raises (fatal, never a warning), and all
decisions are exact `Counter`/tuple/integer comparisons -- no substring
tests -- except that `N_7` is pinned by its digit count and a `15`-digit
prefix (a middle digit is not pinned; my verifier recomputes the whole
value exactly). The verifier is non-vacuous: my independent verifier
reproduces every value it asserts.

The `12` built-in mutations all pass (block `[F]`). I ran `18` further
mutations on copies, statement-level ones included; `14` are caught and
`4` survive:

| Mutation | Result |
|---|---|
| pinned total `530 -> 531` | caught |
| separating-triple list truncated | caught |
| `K` pin changed | caught |
| `K4` pin last digit changed | caught |
| `C_Q(3)` changed | caught |
| `N_7` digit count changed | caught |
| `N_7` leading digits changed | caught |
| shared vertex changed | caught |
| witness table value changed | caught |
| `(D)` inequality direction reversed | caught |
| lag loop narrowed to `range(L-1)` | caught (by the pinned total only) |
| `A3*` threshold reversed | caught |
| witness "separates" changed to "agrees" | caught |
| maximal-span pin changed | caught |
| **full-span scan narrowed** (`range(1,L-2)`) | **survives** |
| **`D <= n/4` weakened** (`N_7 >= 2D`) | **survives** |
| **shared vertex set weakened to its size** | **survives** |
| **`h < K4` weakened to `h <= K4`** | **survives** |

The four survivors are coverage weaknesses, not false statements: the
"`398` full-span triples were tested" assertion is a tautology
(`len(range(1,L-1))`) not tied to the scan; `N_7 >= 4D` is not re-pinned
elsewhere; the shared vertex set and the strict `h < K4` are only checked
once. The built-in mutation `14*4^97 - 1 != 14*4^97` is arithmetic trivia
rather than a semantic mutation of the verifier's data. The small-scale
fibre check concatenates the petals without the shared-vertex alignment;
at that scale both alignments give the same fibre sizes (`1` and `2`), so
the check does not discriminate the bouquet hypothesis (my verifier uses
the aligned bouquet). Runtime: about `2` s default and `2.5` min for
the census here, versus "about `2` s" and "about `90` s" claimed -- within
"about" for the default run, but the census is slower than stated on this
loaded machine.

## 9. The gap-map update (item 9) -- PASS with repair

The O1 paragraph "Progress, not a closure (2026-12-21, O1 full-span at
`r0 = 3` packet)" is accurate in every number I recomputed: `530`/`540`
checks, pinned total, fatal blocks, twelve mutations, the pair structure,
`S in PB1`, the chain `H = 401(a+1)` with `4^98+1` values, the exhaustive
`79401` triples with the six separating spans, the refutation of
Conjecture 4.2, the non-refutation of the band, the census counts, and
`O1` staying **OPEN**. It is labelled "not independently audited" (true
before this audit) and upgrades no label. The one inaccuracy is the same
`Var_3` formula (`560 Var_3 L < C' < N_P^2`), corrected by R-O1SP-2; the
paragraph is amended in place and this audit's `AUDIT-STATUS` records it.

## 10. Branch history and the salvage (item 10) -- PASS

**The force-push.** The target branch's four commits are all signed with
the configured Otto Jung key (GPG `%G? = U`: good signature, untrusted key
locally). The backup ref is no longer on `origin`, but the pre-force-push
commits are preserved in the `o1span3fix` repository's reflog, which I read
read-only: old tip `38566e19`, final tip `96a6578e`. Every old/new commit
pair has an **identical tree**
(`1920a5b3/83ebfd57`, `974d68f3/cdb1a7c8`, `17f77fb0/c2513c69`,
`38566e19/96a6578e`), and the only message change is the added
`Co-authored-by: SubQ Savant 1.4 Free <noreply@subq.ai>` trailer on each.
So the force-push added only the attribution trailer and silently altered
no content -- verified exactly, not just to the extent visible from the
remote. The final tip's parent chain is `96a6578e -> c2513c69 -> cdb1a7c8
-> 83ebfd57 -> aa8cfc02`, the merge-base with `optimal-noisy`, and
`git diff aa8cfc02..96a6578e` is exactly the note, the verifier and the O1
gap-map paragraph (the tip also removes an accidentally committed
`__pycache__` file).

**The salvage.** The abandoned draft is the `370`-line uncommitted verifier
in the `o1span3` worktree, which I read read-only. The final verifier shares
its skeleton: the helpers (`word`, `windows`, `marginal`, `primitive`,
`isqrt`, `is_prime`), blocks for the pair structure, pair marginals, the
witness triple, the bouquet multiset, branch parameters, the census and
mutations. The final version is `486` lines with `506` changed lines in the
diff. It fixed the draft's defective check (the draft has
`check(h ** 4 < L * D, "(D): h^4 < L 4^L")`, the wrong direction), replaced
`CHECKS_PINNED = 0` by the pinned total, pinned `K4` and `N_7` instead of
computing them, and added the exhaustive triple scan (the draft only checked
full-span triples), the `A3*` checks, the rounding-identity samples, the
small-scale fibre mechanism and more mutations -- all of which are correct
as far as my independent verifier can check. The note's ledger entry (v)
describes the draft honestly.

## Repairs applied (2026-12-21)

* **R-O1SP-1 (note: Lemma 2.1, verdict row 1, Sec. 6 `[A]`).** The verifier
  checks the `400` lags `0 <= t <= L-1`, not `401`; that is exactly the
  range the pair-balance definition needs, and the difference-multiset
  argument covers every `t`. The "all `401` lags" claims are narrowed.
* **R-O1SP-2 (note: Remark 3.4 and verdict row 7; packet verifier block
  `[B]`; gap-map O1 paragraph).** `Var_3 = 9 alpha^6/(L-3) + 1/4` used the
  degree, not the witness span. Definition 4.1 of
  [x7-o1-tag0-506.md](x7-o1-tag0-506.md) uses `q = L - span`, here
  `q = L-7`, so `Var_P = 9 alpha^6/(L-7) + 1/4`. The conclusion `S in A3*`
  is unchanged, and the verifier now checks the exact quantity (same check
  count).
* **R-O1SP-3 (note: Theorem 2.2 proof).** The eligible chain is over
  `H in [L,U]`, not all `H`; the interval is non-binding here since
  `L <= 7h/8` and `9h/8 <= 4^L <= U` at `n = N_7`. The justification is
  added.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1SP-1-R-O1SP-3 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.
