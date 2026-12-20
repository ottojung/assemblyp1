# Independent audit of the O2 middle-index note (`x10-o2-mid-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-20, branch
`research/506-s50-o2midaudit-20261220`, based on
`origin/research/506-s50-o2mid-20261220` at `41938387` with
`origin/optimal-noisy` (`b80718d2`) merged in. The auditor wrote neither the
audited note nor its verifier. The audited objects are
`docs/research/x10-o2-mid-506.md` and
`docs/research/verify_506_x10_o2_mid.py`; the audited verifier is unchanged.
The documented repairs below are applied to the note and to the `O2` entry of
the gap map on this audit branch only. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of `R2_open`,
`(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`, `O2` and
milestone 2 remain open; no leaf is upgraded.**

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` and `E13` entries of [m2-gap-map-506.md](m2-gap-map-506.md),
[x10-o2-agg-506.md](x10-o2-agg-506.md) with
[x10-o2-agg-506-review.md](x10-o2-agg-506-review.md) (`R-O2A-1..8` in
force), [x10-o2-sup-506.md](x10-o2-sup-506.md) with
[x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4`),
[r2-pos-506.md](r2-pos-506.md) with
[r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9`),
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`),
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`),
[r2-full-506.md](r2-full-506.md) with
[r2-full-audit-506.md](r2-full-audit-506.md) (corrected frontier
`190/333/485`), [r2-mass-506.md](r2-mass-506.md),
[r2-budget-506.md](r2-budget-506.md),
[r2-route2-506.md](r2-route2-506.md),
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md),
[r2-sup3-506.md](r2-sup3-506.md) and [r2-sup5-506.md](r2-sup5-506.md) for
`R2_small` and `(DET)`/`(MAR)`. Where a note and its audit disagree, the
audited (repaired) statement is used.

Companion checker written for this audit:
[verify_506_x10_o2_mid_audit.py](verify_506_x10_o2_mid_audit.py) (standard
library only; exact `int`/`Fraction` arithmetic; no floating point in any
decision; no randomness; no code shared with the audited verifier; `451752`
independent exact checks by default in about `51` s and about `38` MB peak
memory; `--slow` gives `453254` checks in about `2` min, adding a `h = 4^k`
grid up to `k = 200` for Theorem 5.3's maximum, two more source middles for
the spread parameter and six more verifier mutations).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2M-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | Every claim of the note's Result section, against its proof and the audited imports, with labels | **PASS with repairs** | R-O2M-1, R-O2M-2, R-O2M-3 |
| 2 | The `O(L)` middle-index primitive at the `(L-2)` level on `R2_small`: exactly what is proved and what is not; no `O(L)` claim if not achieved | **PASS with repairs** (the note's own verdict is PARTIAL and the primitive is stated OPEN; the `O(L)` summaries are narrowed) | R-O2M-2, R-O2M-3, R-O2M-5 |
| 3 | Theorem 4.4 with the exact per-block parameters and the spread parameter `gamma`; the honesty of the recorded vote-separation correction | **PASS** (statement and proof re-derived; the correction is honest: a far middle can and does have whole blocks inside its match region) | -- |
| 4 | `Q_s` on `R2_small`: decided or open, and the labels | **PASS with repair** (`Q_s` is OPEN and labelled open; the claimed floor `h/4^s` is not proved) | R-O2M-1 |
| 5 | The failed-approach record: none of the eleven listed approaches retried | **PASS** | -- |
| 6 | The recovery note: empty working directory, no durable side effects, repository set up once, no external action repeated | **PASS** (checked against the working directory and `git ls-remote`) | -- |
| 7 | Scope: `O2` OPEN, no leaf upgraded, milestone 2 not complete, no merged statement contradicted, exactly `epsilon = 1/20`, no new axiom/sorry/admit, no withdrawn claim reintroduced | **PASS** | -- |
| 8 | The verifier: rerun, non-vacuity, exact parsing, further mutations including statement-level ones | **PASS with observations** (mutation survivors recorded in §8) | -- |
| 9 | The gap-map update: accurate, labelled unaudited, upgrading no label; `AUDIT-STATUS` added | **PASS with repair** (the paragraph had stale numbers and a non-frame failure bound) | R-O2M-7 |

No item FAILs. The repairs are listed in §10 and are applied in
[x10-o2-mid-506.md](x10-o2-mid-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes.

## 1. The claims of the note (packet item 1)

I re-derived every theorem from the definitions and recomputed the finite
instances with my own code (`verify_506_x10_o2_mid_audit.py`, no shared
code). The note's label system (**proved** / **imported audited** /
**computed exact** / **open**) is used consistently except where a repair
below records a gap in a `[proved]` item.

**Theorem 3.1 (transfer). [proved] -- correct.** `d(z,z') <= d(w,w')` because
the middle coordinates are a subset of the window coordinates, and
`d(w,w') <= d(z,z') + 2` because only the two endpoints are outside the
middle. My Block A checks both inequalities for every pair of windows of
every circular word over two and three letters with `L = 2,3,4` and
`h = L..L+3` (`451614` exact checks in under a second).

**Corollary 3.2 (cluster transfer, nearby blocks, agreement fraction).
[proved] -- correct.** (1) `d(z,z') < tau-2` with Theorem 3.1(ii) gives
`d(w,w') < tau`, so the windows lie in one `G_tau` component, which has at
most three distinct windows in `R2_small`; the middles of a component number
at most its windows. (2) The triangle inequality with `d(m,z) <= rho` and
`d(m,z_{x*}) <= rho` gives `d(z,z_{x*}) <= 2 rho < tau-2`, so `z` is in the
source component, and the diameter bound then gives `d(z,z_{x*}) <= 2`, i.e.
`z in C*` -- I checked that last step separately (it is the only use of the
diameter bound). (3) `d(m,z) >= d(z,z_{x*}) - rho >= tau-2-rho` and then
`5(tau-2-rho) >= d`: my Block A verifies this exactly for **every**
`L in 400..20000` (not only `L = 400`), together with `2 rho < tau-2`.

**Definition 4.1 and Proposition 4.2 (`Q_s`; the multiplicity floor).
[proved] -- statement narrowed (R-O2M-1).** `Q_s = max_{i,u} |{z in Z :
z[i..i+s) = u}|` is exactly the cost of one `s`-block lookup. The claimed
floor `Q_s >= h/4^s` is *not* what the pigeonhole gives: the `4^s` sets
`T_i(u)` at a fixed `i` partition the **distinct** middles `Z`, so
`sum_u |T_i(u)| = |Z|`, and the floor is `Q_s >= |Z|/4^s`. At the pair
`|Z| = 1198 < h = 1200` for every `i` (my Block B). The consequence
`Q_s = O(1) => h = O(4^s)` therefore does not follow; what follows is
`|Z| = O(4^s)` together with the recorded `c_z <= 3 m_max` (`R-O2A-8`) and
`m_max` not bounded by `R2_small` alone ([x10-o2-agg-506.md](x10-o2-agg-506.md)
Remark 2.2').

**Algorithm 4.3 and Theorem 4.4 (cost and failure frame of `MIDX-V`).
[proved] -- correct.** Re-derived: `t = floor(d/s)` disjoint blocks,
`p_s = (19/20)^s`, `k = ceil(M/2)`; a source block is clean with probability
`p_s` independently, so the source's votes are `Bin(t,p_s)`; a middle `z`
has independent block indicators with parameters `q_i(z)`, so its votes are
`Y_z`; the union bound over the three failure events is exact; the `tt`-Markov
step `P(Y_z >= k) <= tt^{-k} prod_i (1-q_i+q_i tt)` is correct for `tt >= 1`.
The cost `O((d/s) Q_s + |Cand| L)` is correct as displayed; it is
`O((d/s) Q_s + L)` only when `|Cand| = O(1)` (see the repair to Corollary
4.5). I also checked the corner `k = ceil(M/2)` against `P(Bin < M/2)`: the
two are the same event because `Bin` is integer-valued.

**Corollary 4.5 (positive under a spread parameter). [proved] -- repaired
(R-O2M-2).** The Chernoff steps are right (`exp(-M/8)` for the source,
`exp(-d/60)` for the read tail, `h exp(-beta M)` for the false candidates with
`tt = 1/(2 gamma_0)`), and `beta(gamma_0) > 0` for `gamma_0 < 1/2` (my Block C
certifies `beta(1/8) > 31/100` by an exact series bound). Two things are
missing. (i) The conclusion `3 * 2^-u` needs the third term `exp(-d/60)` to
be at most `2^-u`, i.e. `u <= d/(60 ln 2)` (`u <= 9` at `d = 398`). The
corollary is false without it: the failure probability is at least the read
tail (if `d(m,z_{x*}) > rho` the final filter cannot return `z_{x*}`), and at
the pair with `u = 17` all the other hypotheses hold (`gamma = 0.1228... <=
1/8`, `M = 71839/400 >= 8 u ln 2`, `M >= (ln h + u ln 2)/beta`) while the
exact read tail `2.8 x 10^-5` alone exceeds `3 * 2^-17` (my Block F, exact).
(ii) `|Cand| <= 3` holds only once no block outside `C*` reaches `k`, so the
cost bound is conditional, not worst-case. `gamma` is the spread at the
actual source middle `z_{x*}`; the corollary is per source.

**Proposition 4.6 (the pair; computed exact) -- repaired (R-O2M-5).**
Recomputed independently from the audited `v` of
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2 (my Block B): `1200` distinct
windows, `400` components of size `3` with diameter exactly `2`, `1198`
distinct middles (`1197` once and `v` three times), every other middle at
distance at least `tau - 2 = 125` from `v` (so `C* = {v}`), `Q_2 = 91`,
`Q_6 = 9`, `t = 199`, `M = 71839/400`, `k = 90`, and for the worst
non-source middle `gamma = 26461/215517 <= 1/8`; the exact source tail is
`1.101... x 10^-57`, the exact `tt`-mgf sum `3.279... x 10^-31` and the read
tail `2.796... x 10^-5`. Two narrowings: `O(199*91)` is `18109 <= 46 L` at
this instance only (`Q_2 = 91` is not asymptotically `O(1)`), and `gamma` is
computed for the one source `v`, while a read's source window is uniform over
the `h` windows -- I sampled five other source middles and each also has
`gamma <= 1/8` (about `0.1218`-`0.1228`), but this is not what the note
proves.

**Theorem 5.3 (subset-query lower bound). [proved] -- proved in the
repaired model (R-O2M-4); two observations.** Re-derived: for a query at
`P`, `P(x* in A_i) <= (19/20)^{|P|}`; for `x != x*` the exact identity
`P(z_x|_P = m|_P) = 4^{-|P|}` is what the proof uses, and I checked it
exactly on several small instances including overlapping windows
(`h = 5, L = 5, P = {0,1,2}`, all `x != x*`: `1/64`; my Block F). The
ratio step `sum_i (19/20)^{s_i} <= C max_s ...` is valid in expectation
because `E[cost_i] = s_i + (h-1)4^{-s_i} + (19/20)^{s_i}`. Observations:
(a) Definition 5.1 as delivered says "preprocessing sees `Z` ... anything
else is unlimited", which does not stop the query phase from using `Z`
directly; with the `O(hL)` preprocessing free to store `Z` and an unlimited
query phase, the maximum-likelihood index is computable at zero query cost
and the theorem is false. The theorem is correct for query-only access, which
is the audited interface of [x10-o2-agg-506.md](x10-o2-agg-506.md) §5.1; the
definition is repaired. (b) The `+ 1/h` term is justified in one line ("a
guess outside every answer"); I did not find a full argument, though the term
is plausible and negligible in the intended regime. The "Moreover" clamp
`max <= 2 f(s_0)` is a calculus sketch plus the verifier's finite grid; my
Block D checks it for `h = 4^k`, `k = 1..200`, and for `h = 2^j`, `j = 1..40`,
at `d = 100, 398, 1000`, without a general proof.

**Corollary 5.4 (exponential truths). [proved, with §5.5] -- correct given
Theorem 5.3 and Proposition 5.5.** `h = floor(2^{cL})`, `s_0 = floor(cL/2)`,
`(h-1)4^{-s_0} <= 4`, `(19/20)^{s_0} <= 4^{-0.037 s_0}` (Block C), so the
maximum is `O(2^{-0.037 c L}/s_0)` and `C = c'L` gives
`O(L 2^{-0.037 c L}) = e^{-Omega(L)}`. The conditioning step is not written:
Theorem 5.3 is for a uniformly random `g`, while §5.5 conditions on
`g in C_506 cap R2_small`; the failure probability of that event is `psi`, so
the bound gains a factor `1/(1-psi) = 1+o(1)`. `c < 38/1000 < log_2 K/L`
(about `0.0383`) and `h = 2^{cL} >= 6L/5` for large `L`.

**Proposition 5.5 (the ensemble). [proved] -- correct.** The union bounds are
right (`h 2^{-L}`, `h^2 4^{-(L-1)}`, `h^2 2^{-0.58L}`); the per-pair mismatch
probability `4^{-L} tau C(L,tau) 3^{tau}` is at most `2^{-0.58L}`; the
entropy form the note displays is not the exponent I get
(`2 - H_4(8/25) >= 0.58` would be stronger, and `H_4(8/25) = 0.7059...`), but
the inequality is true with room to spare. The Eulerian argument (distinct
`(L-1)`-mers give in- and out-degree one, one cycle, unique circuit up to
rotation) is the audited structure of
[r2-open-wspec-506.md](r2-open-wspec-506.md) §1.1.

**Remark 5.6 -- honest.** The ensemble is all-singleton, hence in `H_gamma3`
and not in `R2_open` ([r2-sup5-506.md](r2-sup5-506.md) §1.2); the extension
with a pair is an explicit sketch and is kept **open**.

**Section 6 -- accurate, with the corrected `Q_s` statement.** Items 1-6
state exactly what remains; item 1 now reads with R-O2M-1 (`Q_s` control is
open). Item 4's distance-query counting bound
(`log h/log(L+1)` queries for exact identification) is an information bound
for exact identification, not for success with probability, and is labelled
as "no `O(L)` algorithm known", not as a lower bound; that is honest.

**Every ledger row.** Question: matches the packet. Result: covered above
(with R-O2M-2, R-O2M-3). Epistemic class: correct -- proved / imported
audited / computed exact / open are kept distinct, and no general `O(nL)`
lower bound is claimed. Assumptions: correct (exactly `epsilon = 1/20`, the
scope lock, `L >= 400`, the `SQ` model, `Q_s`). Evidence: the companion
verifier, at its coverage. Failed approaches: correct (§5 below).
Recommended next packet: (a) decide `Q_s`, (b) an adaptive or distance-query
lower bound, (c) the support-recovery half -- all exactly the open items.
Branch and commit: `research/506-s50-o2mid-20261220`; the note's base
`6c494131` is the parent of the note commit `0f695ccc` (the branch later
merged `b80718d2`; the ledger sentence is not updated for that merge, a
minor documentation point, no repair).

## 2. The `O(L)` middle-index primitive (packet item 2)

Exactly what is proved:

* **structure**: the `(L-2)`-level transfer (Theorem 3.1) and the cluster
  consequence (Corollary 3.2) on `R2_small`: with `rho < (tau-2)/2` the blocks
  within `rho` of the read middle are at most three and all lie in the source
  cluster. This is a mathematical proof (my Block A rechecks the arithmetic).
* **an exact algorithm frame**: `MIDX-V(s)` has cost
  `O((d/s) Q_s + |Cand| L)` and failure at most
  `P(Bin(t,p_s) < k) + sum_{z notin C*} P(Y_z >= k) + P(Bin(d,1/20) > rho)`
  (Theorem 4.4). This is a proof.
* **a positive `O(L)` statement only under extra hypotheses**: `Q_s = O(1)`,
  `gamma <= gamma_0 < 1/2`, `M >= max{8u ln 2, (ln h + u ln 2)/beta}` and (for
  the `3 * 2^-u` form) `u <= d/(60 ln 2)`; and only on `R2_small` for a source
  with `gamma` at its bound. Since `M = (d/s)(19/20)^s`, the `M` condition
  restricts `h`; with `s = ceil(log_4(2h))` it gives `h <= L^a`, `a < 1000/37`
  at large `L` (`M` is decreasing in `h`). It gives nothing at
  `h = 2^{cL}`, where `M` is exponentially small.
* **a finite instance**: at the pair with source `v`, failure at most
  `2.8 x 10^-5` (dominated by the read tail) in cost `18109`.

What is not proved: that `Q_s = O(1)` on `R2_small` (this is exactly the open
item); an `O(L)` primitive for profiles with large `Q_s`; any lower bound for
adaptive subset queries, distance queries or the normalizer variant; any
average-over-sources version of Proposition 4.6; and any `O(L)`-cost claim
for `MIDX-PROF` (the exact normalizer). The note's own verdict table says
PARTIAL and the primitive on `R2_small` OPEN; the summaries that said
"solved on the whole `R2` band" (verdict 1 and the ledger) overstated the
result and are repaired (R-O2M-3). No `O(L)` algorithm on `R2_small` is
claimed in the repaired text.

## 3. Theorem 4.4 and the spread parameter `gamma` (packet item 3)

* **Per-block parameters exact.** `t = floor(d/s)`, blocks `[is,(i+1)s)`,
  `p_s = (19/20)^s`, `M = t p_s`, `k = ceil(M/2)`, and for `z` a block's
  contribution `q_i(z) = prod_{p in block} (19/20 if z_p = z_{x*}[p] else
  1/60)` -- this is exactly `K(z_p,m_p)` averaged over the channel with the
  source `z_{x*}`. The source's votes are `Bin(t,p_s)`; `Y_z` is a sum of
  independent `Bern(q_i(z))` over the disjoint blocks. The cost and failure
  displays are re-derived and correct (see §1). No per-block separation of a
  far middle is assumed.
* **`gamma` is the spread parameter**: `gamma = max_{z notin C*} (sum_i
  q_i(z))/M`, and the mgf step gives `h exp(-beta M)` with `beta =
  (1/2)ln(1/(2 gamma_0)) - 1/2 + gamma_0`. Correct as a conditional bound.
* **The correction is honest.** The first version apparently claimed that a
  far block cannot have a whole block inside its match region. That is false
  and the delivered note does not claim it: at the pair, the worst
  non-source middle (distance `272` from `v`) has `23` blocks at `s = 2` in
  which both positions match (`q_i = (19/20)^2`); my Block B pins this.
  The exact frame is what makes the statement true.

## 4. `Q_s` on `R2_small` (packet item 4)

`Q_s` is **OPEN**, and the note says so (Proposition 4.2, §6 item 1, verdicts,
ledger). At the pair I compute exactly `Q_1..Q_8 = 325, 91, 39, 19, 12, 9,
6, 6`; the note's `Q_2 = 91` and `Q_6 = 9` are correct. The only defect is
the claimed floor (R-O2M-1): the pigeonhole counts `|Z|`, not `h`. The
`[proved]` label on the delivered Proposition 4.2 does not survive; after
R-O2M-1 the proposition is a correct `[proved]` statement about `|Z|`.

## 5. Failed approaches (packet item 5)

Checked one by one against the note's text: the fixed-point contraction, the
constant-cap mass interface, the two non-search interfaces, the sub-read
branches, the score self-check, the marginal-Eulerian interface, the
Eulerian support step, the A-family exact-window search (recorded as
inconclusive, not refuted, `R-O2A-5`), the exact-lookup middle interface,
the distance-query exact normalizer and the capped range-DFS trie. None is
retried: the note cites their recorded statuses in §1.3 and §6; it does not
construct any of them. The subset-query model generalizes the exact-lookup
obstruction as a lower bound (it does not re-propose it as a positive route),
and the trie is quoted at `R-O2A-4`'s repaired scope ("one constructed read
per truth").

## 6. The recovery note (packet item 6)

Checked against the durable record: the packet working directory
`/workspace/assemblyp1-session50-20261212/o2midaudit` was empty with no git
state when I resumed, and `git ls-remote` for
`refs/heads/research/506-s50-o2midaudit-20261220` returned nothing, so the
interrupted turn left no local or remote side effect; the repository was
cloned once and no external action was repeated. Accurate.

## 7. Scope (packet item 7)

* **`O2` stays OPEN** in the note, the gap map (`E13` `OPEN`, tree line
  unchanged) and this audit; no leaf is upgraded; milestone 2 is not claimed
  complete.
* **Exactly `epsilon = 1/20`**: the only channel constants are `19/20` and
  `1/60`; no other noise rate appears.
* **No new axiom, sorry or admit**: the audited commits touch only three
  documentation files (`x10-o2-mid-506.md`, `verify_506_x10_o2_mid.py`,
  `m2-gap-map-506.md`); no Lean file is changed.
* **No merged statement contradicted**: `R2_small = R2_tri^m` with arbitrary
  multiplicities (sup5 §1.2), `tau = 8L/25 - 1`, the pair in `C_506 cap R2`
  and in `R2_open`, frontier `190/333/485` at the pair and `253/444/646` at
  `V_4` (`R-O2S-3`), `c_z <= 3` only under the simple profile (`R-O2A-8`),
  the trie at Theorem 3.4 (`R-O2A-4`).
* **No withdrawn claim reintroduced**: not `TV <= 1-A^n`, not the per-query
  sub-read definition, not `636/954/1272`, not `r0 <= L-1`, not the
  `Psi^sharp` direction (it is not mentioned), not the unreserved `c_z <= 3`.

## 8. The verifier (packet item 8)

`python3 docs/research/verify_506_x10_o2_mid.py` reruns clean:
`OK: 16335 exact checks passed`, about `16` s and `38` MB peak, standard
library only, exact `int`/`Fraction`, no floating point in any decision, no
randomness, every block fatal, and a built-in mutation block that requires
real checks to fail on changed inputs.

**Exact parsing.** The checks compare exact objects (strings, `Counter`s,
`Fraction`s, exact integer powers), with no tolerance anywhere. The note text
is not read at all: there are no note pins, so every statement-level change
of the note survives by construction (a coverage limit, not a false claim:
the note says the verifier checks finite instances, and §8 of the note now
describes the weaker entropy pin accurately, R-O2M-6).

**Non-vacuity: further mutations.** I ran mutated copies as a black box (my
driver, no shared code). Caught: `+2 -> +1` in the transfer, the `9/10`
agreement, `rho = d/8` in Block A, `M = 71840/400`, `Q_6 = 8`, `c_v = 2`,
the read tail at the mean, `source < 2e-58`, `gamma <= 1/9`, `4^38`, `t =
198`, `k-1`, a shrunk `tt` grid, `t = d//s + 1`, `source` at `k+1`, and the
read tail at `rho` instead of `rho+1` (12 of 12 in `--slow`, 6 of 6 by
default). Surviving (recorded, all weakenings of one-sided inequalities, as
expected): Block D's factor `2 -> 1`, `M beta >= 10 -> 9`, `9600 -> 960`,
`source < 2e-56`, `read < 4e-5`, `false < 5e-31`, `gamma <= 1/7`,
`q_max >= 9`, `components >= 400`, `diameter >= 2`, `binom_ge(d+1,...)`.
None of these hides a false claim; they show the verifier pins exact values
only where the note pins them.

**Coverage limits recorded.** No note pins at all; the exact binomial tails
are at `h = 1200` only; Block D checks a finite `h` grid; Block C's entropy
pin is a true arithmetic consequence of the entropy pin, not the pin itself
(the exact integer form is `(25^25 3^8)^4 <= 4^71 (17^17 8^8)^4`, checked in
my audit verifier).

## 9. The gap-map update (packet item 9)

The delivered `O2` paragraph was labelled **UNAUDITED** in its heading, said
"this is a progress note, not an audit, and it upgrades no label", and did
not change the `O2`/`E13` labels (both `OPEN`) -- so the labelling part is
correct. Its content was not fully accurate (R-O2M-7):

* it gave the pair figures `s = 6`, `k = 39`, `Q_6 = 9` and the three terms
  `3.65 x 10^-3`, `2.21 x 10^-5`, `6.06 x 10^-5`; the delivered note has
  `s = 2`, `k = 90`, `Q_2 = 91` and `1.1 x 10^-57`, `3.3 x 10^-31`,
  `2.8 x 10^-5` (my Block B reproduces the latter exactly);
* the displayed failure bound `h P(Bin(t,(4/5)^s) >= k)` is not the note's
  frame (the per-block parameters are `q_i(z)`, and `(4/5)^s` is not a
  per-block upper bound);
* "solved for `h <= L^a`" omitted the `M`, `gamma` and `u` hypotheses;
* the verifier count was `16334`; it is `16335`.

All four are corrected in place, and the `AUDIT-STATUS` quote of §0 is added
to the `O2` entry. The entry still upgrades no label: `O2` stays **OPEN**.

## 10. Repairs (R-O2M-1..7)

| Repair | Where | Change |
|---|---|---|
| R-O2M-1 | [x10-o2-mid-506.md](x10-o2-mid-506.md) Definition 4.1, Proposition 4.2 | The floor is `Q_s >= |Z|/4^s` (the pigeonhole partitions the distinct middles), not `h/4^s`; the consequence is `|Z| = O(4^s)` (with `h <= 3 m_max |Z|`), not `h = O(4^s)`. |
| R-O2M-2 | Corollary 4.5 and its proof | Add `u <= d/(60 ln 2)` (the read tail must fit `2^-u`); the cost bound holds on the event `|Cand| <= 3`. Exact counterexample to the unqualified form at the pair, `u = 17`. |
| R-O2M-3 | §0 verdict 1, ledger Result | `2^-u` -> `3 * 2^-u`; "the whole `R2` band" -> `R2_small`; the `M`, `gamma` and `u` hypotheses are stated. |
| R-O2M-4 | Definition 5.1 | The query phase accesses `Z` only through the queries; otherwise the maximum-likelihood index is free and Theorem 5.3 is false. |
| R-O2M-5 | Proposition 4.6 | `O(199*91)` is `O(L)` at the instance only (`18109 <= 46 L`, `Q_2` not asymptotically bounded); "solved" -> failure at most the three terms; `gamma` is for the one source `v`. |
| R-O2M-6 | §8 Block C description | The verifier checks `25^25 <= 4^71 17^17 8^8`, a consequence of `2(1-H_4(8/25)) >= 58/100`, not the pin; the exact integer form is in the audit verifier. |
| R-O2M-7 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | Corrected pair figures, failure frame, hypotheses and verifier count; `AUDIT-STATUS` added. |

## 11. What this audit does not do

It does not re-audit the imported machinery (`C_506`, `R2`, `R2_small`,
`R2_open`, the pair and its membership, `TV`, the `190/333/485` frontier,
the trie obstruction, the one-read law, `(SUP')` on `R2_pair`); it takes them
at their recorded repaired status. It constructs no branch, proves no lower
bound for general `O(nL)` algorithms, and does not touch `(PSOUND)`, `X8'`,
`O2` or milestone 2.

## Ledger

**Question.** Is the O2 middle-index note `x10-o2-mid-506.md` (session 50,
`research/506-s50-o2mid-20261220`) correct at exactly `epsilon = 1/20`, does
it respect the scope lock, and does it claim only what it achieves?

**Result.** PASS with repairs R-O2M-1..7, applied. The core results hold:
the middle-level transfer and the at-most-three cluster structure on
`R2_small`; the exact cost and failure frame of `MIDX-V`; the positive
corollary under `Q_s = O(1)`, `gamma <= 1/8`, the `M` condition and
`u <= d/(60 ln 2)`; and the subset-query lower bound in the query-only model.
The repairs correct the `Q_s` floor (it counts `|Z|`, not `h`), qualify the
corollary (read-tail budget, conditional cost), narrow the `O(L)` summaries
(instance only; `R2_small`, not the whole `R2` band), state the access
restriction the lower bound needs, correct the gap-map paragraph, and record
the verifier's weaker entropy pin. `Q_s` on `R2_small`, the exact `SQ`
threshold, adaptive and distance queries, the normalizer variant and the
branch remain **OPEN**; `O2` stays **OPEN**; no leaf is upgraded.

**Epistemic class.** Independent audit of a research note: re-derivations
plus an independent exact finite verifier. Agreement is not a proof
promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; `L >= 400` for
the `R2_small` statements; the subset-query model with query-only access;
`Q_s` as defined.

**Evidence.** [verify_506_x10_o2_mid_audit.py](verify_506_x10_o2_mid_audit.py)
(`451752` exact checks by default, about `51` s and `38` MB; `453254` with
`--slow`, about `2` min); the re-derived arguments of §1-§9; the mutation
matrix of §8.

**Failed approaches.** None of my own against the note's claims. Two of my
intermediate suspicions did not survive checking and are recorded for
completeness: I first thought `E|A_i| = 4^{-|P|}` failed for overlapping
windows (my first brute force had a comparison bug; the exact recomputation
confirms the identity on every tested instance, and a chain argument
supports it), and I first wrote the entropy pin with a wrong equivalence
(the correct exact form is the fourth-power one above).

**Recommended next packet.** (a) Decide `Q_s` on `R2_small` at
`s = ceil(log_4(2h))`: prove `Q_s = O(1)`, or construct a truth with
`Q_s = omega(1)` and a lower bound covering it. (b) An adaptive or
distance-query lower bound for the middle-index step. (c) The
support-recovery half `(DET)`/`(MAR)`/guard/`(I)` that supplies `VOTE`'s block
data.

**Branch and commit.** `research/506-s50-o2midaudit-20261220`, based on
`origin/research/506-s50-o2mid-20261220` (`41938387`) with
`origin/optimal-noisy` (`b80718d2`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2M-1..7 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
