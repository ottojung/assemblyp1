# Independent audit of the O2 `Q_s` note (`x10-o2-qs-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-21, branch
`research/506-s50-o2qsaudit-20261221`, based on
`origin/research/506-s50-o2qs-20261221` at `392b83f4` with
`origin/optimal-noisy` (`3d569515`) merged in (already an ancestor). The
auditor wrote neither the audited note nor its verifier. The audited objects
are `docs/research/x10-o2-qs-506.md` and
`docs/research/verify_506_x10_o2_qs.py`; the audited verifier is unchanged.
The repairs below are applied to the note and to the `O2` entry of the gap
map on this audit branch only. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of `R2_open`,
`(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2` and
milestone 2 remain open; no leaf is upgraded.**

Consulted first in the accepted/repaired state on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock); the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with their `AUDIT-STATUS` paragraphs;
[x10-o2-mid-506.md](x10-o2-mid-506.md) with
[x10-o2-mid-506-review.md](x10-o2-mid-506-review.md) (`R-O2M-1..7`);
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8`);
[x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`);
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`);
[r2-pos-506.md](r2-pos-506.md) with
[r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9`);
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`);
[r2-full-506.md](r2-full-506.md) with
[r2-full-audit-506.md](r2-full-audit-506.md) (frontier `190/333/485`);
[r2-mass-506.md](r2-mass-506.md); [r2-budget-506.md](r2-budget-506.md);
[r2-route2-506.md](r2-route2-506.md);
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md);
[r2-sup3-506.md](r2-sup3-506.md) and [r2-sup5-506.md](r2-sup5-506.md) for
`R2_small`, `(DET)` and `(MAR)`.

Companion checker written for this audit:
[verify_506_x10_o2_qs_audit.py](verify_506_x10_o2_qs_audit.py) (standard
library only; exact `int`/`Fraction`; no floating point in any decision; no
randomness; every block fatal; no code shared with the audited verifier;
`58` independent exact checks in about `0.8` s at `17.5` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2Q-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The main claim: `Q_s = O(1)` on `R2_small` at `s = ceil(log_4(2h))` is refuted by construction, with a lower bound covering it | **FAIL as written; the `Q_s` half passes.** The construction and `Q_s = omega(1)` are correct (`R-O2Q-2..4`). The claimed fixed-truth covering lower bound is withdrawn: the averaging identity in Theorem 4.1 is false, and the planted witness is not balanced (`R-O2Q-6`, `R-O2Q-8`). The audited uniform-truth subset-query bound remains. | R-O2Q-2, R-O2Q-3, R-O2Q-4, R-O2Q-6, R-O2Q-8 |
| 2 | The exact threshold in `h` between Theorem 5.3 and the `Q_s = O(1)` positive regime, if stated | **PASS.** No exact threshold is stated; the note calls it **OPEN** in §4.4 and §6. The repaired maximum bound still gives `L^{1-0.037a}` at `h = L^a`, so the threshold remains undecided for `a < 27`. | -- |
| 3 | Every theorem and lemma, statement and proof, nothing overclaimed | **FAIL as written.** Lemmas 2.1 and 3.1 have proof slips (`R-O2Q-1`, `R-O2Q-2`), the primitivity exponent is false as displayed (`R-O2Q-3`), the `(L-1)`-profile implication in Theorem 4.1 is false (`R-O2Q-5`), the averaging identity in Theorem 4.1 is false (`R-O2Q-6`), and Lemma 4.2's bound is too strong (`R-O2Q-7`). All are repaired by correction or narrowing. | R-O2Q-1..7 |
| 4 | Every exact computation: rerun the verifier, recompute a meaningful part independently | **PASS with repairs.** `verify_506_x10_o2_qs.py` reruns `OK: 50 exact checks passed` in about `33` s. The independent checker reproduces `L = 400, h = 1200`: `|Z| = 1200`, `Q_6 = 20`, minimum pairwise distance `260`, `tau = 127`; and the extreme `K(400) = 16356417`, `s = 13`, `c_ub = 52`, `N = 348`, `a = 126`. The finite grid of Lemma 4.2 is reproduced for its listed `k`; it is finite only (`R-O2Q-7`). | R-O2Q-7 |
| 5 | Imports at their audited scope, in repaired form; no removed claim reintroduced | **PASS with repairs.** The `(L-1)`-profile import is not sufficient for `|Z| = h` (`R-O2Q-5`); `R2_small`, `Q_s`, the pair values, `SQ` and the Eulerian structure are used at `R-O2M-1..7`, `R-O2A-1..8`, `R-O2S-1..4`. No withdrawn claim is reused: not the fixed-point contraction, the constant-cap mass interface, the two non-search interfaces, the sub-read branches, the score self-check, the marginal-Eulerian interface, the Eulerian support step, the A-family exact-window search, the exact-lookup middle interface, the distance-query exact normalizer or the capped range-DFS trie. | R-O2Q-5 |
| 6 | Failed approaches recorded, not used | **PASS.** §1.4 and the ledger list the recorded approaches; the A-family search is called inconclusive, not refuted. The new failed approach is the fixed-truth averaging route, now recorded and not used. | -- |
| 7 | Scope: `O2` OPEN, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS.** `O2` and `E13` stay `OPEN`; no branch is constructed; exactly `19/20` and `1/60` appear as channel constants; the packet touches documentation only. | -- |
| 8 | The verifier: counts pinned, every block fatal, exact parsing, non-vacuous, at least ten further mutations | **PASS with observations.** The count `50` is exact; comparisons are on exact objects (no substring test); every block raises. Thirteen further mutations were tried: seven killed, six survived as weakened pins (below). There are no note-text pins, so statement-level mutations of the note survive by construction. | R-O2Q-9 |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded, `AUDIT-STATUS` added | **PASS with repair.** The delivered paragraph repeated the fixed-truth and same-witness claims; it is corrected in place and the `AUDIT-STATUS` quote is added. `O2` and `E13` remain `OPEN`. | R-O2Q-10 |

## 1. The main claim (`Q_s` is not `O(1)`)

**Theorem 3.2: the construction is sound after R-O2Q-1..4.** For
`L >= 400`, `h in R2`, `s = ceil(log_4(2h))`, `g = 16s` and
`t = floor((h-s-20)/g)+1`, the word `S` has planted `A^s` runs at
`20+jg` and an iid uniform background. My independent Block B builds the
`h = 1200` instance, checks all `1200` `L`-windows and `(L-1)`-mers distinct,
all `(L-2)`-middles distinct, primitivity, the de Bruijn successor being one
cycle, `h < K(400)` and `h >= 480`. The threshold graph has `1200`
singleton components and minimum pairwise distance exactly `260 >= 127`.
The exact middle profile has `|Z| = 1200`, all multiplicities one, and
`Q_6 = 20`, equal to the number of circular `A^6` occurrences. This is an
independent reproduction of the note's §5 instance.

The membership argument is correct: on `E1 cap E2 cap E3` the de Bruijn
graph is `1`-in `1`-out with the word's own window cycle through every
`(L-1)`-mer, so the own-length `L`-spectrum fibre is a singleton; `E2` makes
every `G_tau` component a singleton, hence `R2_small`. The `Q_s >= t` step is
correct once `E2`, not `E1`, is used for distinct middles (`R-O2Q-2`).

The lower-bound half is where the note fails as written. The planted truth
has, at every middle coordinate `j`, `n_j(A)` equal to the number of `A`
letters of `S`, hence at least the `ts` planted letters. At `h = 2^1000`
(`L = 100000`, `c = 1/100`, `h >= L^12`) the independent checker proves
exactly `ts > h^{2/3}`. So this witness is not balanced, and the delivered
claim that it satisfies the balance hypothesis of Theorem 4.1 is false
(`R-O2Q-8`). At `h = 1200` the deviation is only `57 <= h^{2/3}`, which is a
finite accident and does not persist.

## 2. The exact threshold in `h`

No exact threshold is asserted. The note says the threshold is **OPEN**
(§4.4, §6 item 2) and compares only the exponential-`h` lower bound with the
`Q_s = O(1)` positive regime of [x10-o2-mid-506.md](x10-o2-mid-506.md)
Corollary 4.5. This is correctly labelled. After `R-O2Q-7` the bound at
`h = L^a` is still `L^{1-0.037a}` (the repaired Lemma gives `h^{-alpha}`
instead of the false `h^{-alpha}/log h`), so no threshold is decided and the
open label is unchanged.

## 3. Theorems and lemmas

**Lemma 2.1 (chain comparison).** The stochastic domination is correct after
`R-O2Q-1`. The delivered `c(x,p)` counted `q` with both endpoints in `R`,
but the proof removes every edge touching `R`. The two counts differ; the
proof now uses `c_touch`. The bound `2s(floor(L/g)+1)` is valid because each
length-`L` interval meets at most `floor(L/g)+1` runs.

**Lemma 3.1 (membership and `Q_s >= t`).** Correct with `R-O2Q-2`: distinct
windows with the same middle differ only at the two endpoints, hence have
distance at most `2 < tau`, contradicting `E2`. `E1` alone does not imply
distinct middles; the independent checker exhibits a de Bruijn word at
`L = 4`, `h = 64` with every `(L-1)`-mer once and every `(L-2)`-mer four
times.

**Theorem 3.2 (existence).** Correct after `R-O2Q-1..4`. The `E2` binomial
tail and the `E1` agreement bound are as displayed. The primitivity line
`2ts <= h/8` is false (`h = 1200`: `156 > 150`; `h = K(400)-1`:
`2044562 > 2044552`), but `2ts <= h/8+2s` holds, so the union bound is
`h 4^{-(7h/8-2s)} < 1`; the verifier's `h^2 <= 4^{7h//8}` is a stronger
sufficient pin (`R-O2Q-3`). The verifier checks the three bounds at
`L = 400` only; the passage to every `L >= 400` is supplied by the crude
exponent estimates recorded in `R-O2Q-4`.

**Theorem 4.1 (fixed-truth subset-query bound): withdrawn.** Two independent
defects:

* The hypothesis `simple (L-1)-profile` does not imply `|Z| = h` or
  `c_z = 1` (`R-O2Q-5`). A de Bruijn word of order `L-1` has
  `h = 4^{L-1}`, every `(L-1)`-mer once, and every `(L-2)`-mer four times;
  it is primitive and in `C_506`, and `h >= L^12` for large `L`.
* The identity `P(z in A_i) = prod_j kappa_j(z_j)` is false for a general
  fixed truth: averaging the product over the source does not factor over
  coordinates. At `L = 4`, `h = 8`, `S = AACAGATT` (simple middle profile,
  balanced marginals), the independent Block F finds actual values unequal
  to the product for several `z` (exact enumeration in the audit verifier). The
  `+1/h` term is also only the recorded one-line guess term of
  [x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3.

The fixed-truth statement is **OPEN**. The audited uniform-truth Theorem 5.3
of [x10-o2-mid-506.md](x10-o2-mid-506.md) remains valid in the query-only
model `R-O2M-4`.

**Lemma 4.2 (maximum bound).** The delivered
`O(h^{-alpha}/log_4 h)` is too strong (`R-O2Q-7`). The proof gives
`2 h^{-alpha}` in the first case and at most `4^{alpha} h^{-alpha}` in the
second; hence `2 h^{-alpha}`. The finite grid `max <= 2 f(s_0)` is true for
the listed `k <= 200` only: at `h = 4^k`, `p = k-r` with `4^r` comparable to
`k`, the ratio to `h^{-alpha}/k` is
`(20/19)^r k/(k-r+4^r)`, which grows like `k^{alpha}`.

**Corollary 4.3 (exponential form).** Correct after `R-O2Q-7..8`, but for
the uniform-truth ensemble, not the `Q_s` witness. The displayed constant
`(2c'/c)` is replaced by the honest `2 c' L`: from `C = c'L` and
`h^{-alpha}` the prefactor is linear in `L`; the conclusion is still
`e^{-Omega(L)}`.

## 4. Exact computations

* `python3 docs/research/verify_506_x10_o2_qs.py` reruns
  `OK: 50 exact checks passed` in about `33` s (standard library, exact
  `int`/`Fraction`, no randomness, fatal blocks).
* The independent checker [verify_506_x10_o2_qs_audit.py](verify_506_x10_o2_qs_audit.py)
  prints `OK: 58 exact checks passed` in about `0.8` s at `17.5` MB. It
  recomputes the `h = 1200` instance with a separate 2-bit window encoding
  and a separate union-find component count, the extreme arithmetic, the
  de Bruijn counterexample, the balance failure at `h = 2^1000`, and the
  exact `kappa` identity counterexample.
* The pair's `Q_6 = 9` is imported from [x10-o2-mid-506.md](x10-o2-mid-506.md)
  at `R-O2M-5`; the target verifier checks only `20 > 9`, not `9` itself.

## 5. Imports

Used at their repaired scopes: the benchmark, `C_506`, `R2`, `K`, `N*` and
Definitions V/P (composition3 §1, §3.2); `R2_small = R2_tri^m` with arbitrary
window multiplicities and `G_tau` (r2-sup3 §1.1, r2-sup5 §1.2); the middle
profile and `Q_s`, the pair's `Q_2 = 91`, `Q_6 = 9`, the `SQ` model and
Theorem 5.3 (x10-o2-mid, `R-O2M-1..7`); the Eulerian block structure
(x10-o2-sup §3, `R-O2S-1..4`); the one-read law (r2-pos §5.3); and the
frontier attribution `190/333/485` / `253/444/646` (r2-full, x10-o2-sup,
`R-O2S-3`). The delivered `(L-1)`-profile implication is not an audited
statement and is replaced by the explicit `(L-2)` hypothesis (`R-O2Q-5`).

No removed claim is reintroduced. The note names the eleven recorded failed
approaches and does not construct them; the capped trie is cited only as an
obstruction, and the A-family exact-window search is called inconclusive.

## 6. Failed approaches

Recorded and not used: the fixed-point contraction, the constant-cap mass
interface, the two non-search interfaces, the sub-read branches, the score
self-check, the marginal-Eulerian interface, the Eulerian support step, the
A-family exact-window search (inconclusive, not refuted), the exact-lookup
middle interface, the distance-query exact normalizer and the capped
range-DFS trie. New in the target: `Q_s = O(1)` on `R2_small` is refuted by
Theorem 3.2. The fixed-truth averaging route is also now recorded as failed
(`R-O2Q-6`) and is not used.

## 7. Scope

`O2` and `E13` stay **OPEN**; no leaf is upgraded; no branch is constructed;
milestone 2 is not claimed complete. Exactly `epsilon = 1/20` appears
(`19/20`, `1/60`). The packet changes no Lean file, adds no `axiom`, `sorry`
or `admit`, and does not change the goal or consider another noise rate.

## 8. The verifier

`verify_506_x10_o2_qs.py` is exact and fatal. It compares strings,
`Counter`s, integers and `Fraction`s; there is no substring test and it does
not parse the note. Its `50` count is reproducible. Its coverage limits are:

* it checks one instance (`L = 400`, `h = 1200`) and one extreme;
* Block F checks marginals only at the instance;
* Block G is a finite grid, not the general maximum bound;
* Block C's `h^2 <= 4^{7h//8}` is a stronger sufficient pin, not the repaired
  primitivity exponent;
* it does not pin the exact `N`, `a`, `c_ub` values separately (mutations of
  those still pass).

Thirteen further black-box mutations were run (my driver, no shared code):

| Mutation | Outcome |
|---|---|
| `GAP_FACTOR 16 -> 15` | killed (`A 13 planted runs`) |
| `L 400 -> 401` | killed (`C K(400) = 16356417`) |
| `s` loop `< 2h -> < h` | killed (`C s = ceil(log_4(2h))`) |
| `tau -1 -> +1` | killed (`D tau = 127`) |
| marginal pin `57 -> 58` | killed (`F max marginal deviation = 57`) |
| `Q_6` pin `20 -> 21` | killed (`B Q_6 = 20`) |
| `|T_0(A^s)| = occ -> != occ` | killed (`B |T_0(A^s)| = N_{A^s}(S)`) |
| `mind >= tau -> mind > tau` | survived (weaker pin) |
| `seen == len(wins) -> seen >= len(wins)` | survived (weaker pin) |
| `h < K` strict -> non-strict | survived (weaker pin) |
| `a = tau-1 -> tau` | survived (the tail is still `< 1`) |
| `N = L-c_ub -> N+1` | survived (the tail is still `< 1`) |
| `tail < 1 -> tail < 2` | survived (weakened assertion) |

The survivors are coverage weakenings, not false claims; they show the
verifier pins exact values only where the note pins them.

## 9. The gap-map update

The delivered `O2` paragraph is labelled `UNAUDITED`, says it upgrades no
label, and correctly keeps `O2`/`E13` `OPEN`. Its text repeated two claims
now withdrawn: the fixed-truth `(L-1)`-profile lower bound and the
same-witness balance. Both are corrected in place, the verifier count is
kept at `50`, and the `AUDIT-STATUS` quote is added. The `E13` entry and its
label are unchanged.

## 10. Repairs (R-O2Q-1..10)

| Repair | Where | Change |
|---|---|---|
| R-O2Q-1 | [x10-o2-qs-506.md](x10-o2-qs-506.md) Lemma 2.1 | `c(x,p)` (both endpoints in `R`) is replaced by `c_touch` (edges touching `R`); the bound and the domination are unchanged. |
| R-O2Q-2 | Lemma 3.1 proof | Distinct middles follow from `E2`, not `E1`; a de Bruijn counterexample records that `E1` alone is insufficient. |
| R-O2Q-3 | Theorem 3.2, `E3` | `2ts <= h/8` is false; the proof uses `2ts <= h/8+2s` and the union `h 4^{-(7h/8-2s)} < 1`. |
| R-O2Q-4 | Theorem 3.2 proof | The verifier checks only `L = 400`; the all-`L` passage is supplied by `V < 4^{1/25}`, `s <= L/50 + log_4(2L) + 1` and the resulting negative exponents. |
| R-O2Q-5 | Theorem 4.1 hypothesis | A simple `(L-1)`-profile does not imply `|Z| = h`, `c_z = 1`; the hypothesis is narrowed to a simple `(L-2)`-profile. |
| R-O2Q-6 | Theorem 4.1 | The averaging identity is false for a general fixed truth; the theorem is withdrawn and the fixed-truth version is OPEN. The audited uniform-truth Theorem 5.3 remains. |
| R-O2Q-7 | Lemma 4.2 | `O(h^{-alpha}/log h)` is replaced by the proved `2h^{-alpha}`; the finite grid is finite only. |
| R-O2Q-8 | Corollary 4.3 | The planted witness is unbalanced (`ts > h^{2/3}` at `h = 2^1000`); the corollary is stated for the uniform ensemble and the `(2c'/c)` form becomes `2c'L`. |
| R-O2Q-9 | §8 verifier description | Records the finite-grid, instance-only and weakened-pin limits, and the audit verifier's `58` exact checks. |
| R-O2Q-10 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | Corrects the fixed-truth and same-witness sentences and adds the `AUDIT-STATUS` quote; no label changes. |

## Ledger

**Question.** At exactly `epsilon = 1/20`, under the #506 scope lock, in the
`O2`/`E13` setting: is `Q_s` on `R2_small` at `s = ceil(log_4(2h))` bounded by
a constant, or is there a truth with `Q_s = omega(1)` together with a lower
bound covering it?

**Result.** `Q_s` is **not** `O(1)` on `R2_small`: Theorem 3.2 is correct and
constructs, for every `L >= 400` and `h in R2`, a truth in `C_506 cap
R2_small` with `Q_s >= floor((h-20-s)/(16s))+1`, so `sup Q_s = infinity`. The
exact instance `h = 1200` has `Q_6 = 20`, minimum pairwise distance `260`,
and all `G_tau` components singleton. A lower bound **covering that same
witness** is not established. The delivered fixed-truth Theorem 4.1 is
withdrawn: its `(L-1)`-profile hypothesis is insufficient and its averaging
identity is false. The audited uniform-truth subset-query bound of
[x10-o2-mid-506.md](x10-o2-mid-506.md) Theorem 5.3 remains, and at
`h = 2^{cL}`, `C = O(L)` it is `e^{-Omega(L)}`. The exact threshold, the
comparison-augmented model, support recovery and the branch remain **OPEN**.

**Epistemic class.** Independent audit of a research note: re-derivations plus
an independent exact finite verifier. Agreement is not a proof promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400` for
`R2_small`; the subset-query model with query-only access; `Q_s` as defined.
The delivered balance hypothesis is not used in any surviving claim.

**Evidence.** [verify_506_x10_o2_qs_audit.py](verify_506_x10_o2_qs_audit.py)
(`58` exact checks, `17.5` MB peak, no shared code); the target verifier
`OK: 50 exact checks passed`; the re-derived arguments of §1-§9 and the
mutation matrix of §8.

**Failed approaches.** The delivered fixed-truth averaging route (balanced
marginals do not determine the joint source law) is recorded and not used.
All eleven earlier recorded approaches remain unused.

**Recommended next packet.** A genuinely fixed-truth subset-query lower
bound (or an adaptive/comparison-augmented one), the exact threshold in `h`,
and the support-recovery half that supplies `VOTE`'s block data. A
`Q_s`-aware algorithm is the other direction: `Q_s` is unbounded, so the
middle-index step needs a structure that does not enumerate the bucket.

**Branch and commit.** `research/506-s50-o2qsaudit-20261221`, based on
`origin/research/506-s50-o2qs-20261221` (`392b83f4`) with
`origin/optimal-noisy` (`3d569515`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2Q-1..10 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
