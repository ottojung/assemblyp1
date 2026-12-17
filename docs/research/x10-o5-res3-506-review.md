# Independent audit of the O5 res3 packet: the margin decomposition, `RED_pos`, the `RES'''` reduction and the exact anchor `Y7095` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit, PASS with repairs R-R3-1--R-R3-4** (repairs applied
on this audit branch). The universal O5 statement stays **OPEN**; no leaf is
upgraded; no general lower bound is claimed; no milestone completion is claimed.

Session 50, 2026-12-17, branch `research/506-s50-o5res3audit-20261217`, based on
`origin/research/506-s50-o5res3-20261217` at `ae3edae1`, with
`origin/optimal-noisy` merged first (it was already an ancestor).

Audited: [x10-o5-res3-506.md](x10-o5-res3-506.md), its verifier
[verify_506_x10_o5_res3.py](verify_506_x10_o5_res3.py), and the O5 progress
entry of [m2-gap-map-506.md](m2-gap-map-506.md). I did not write the packet.

Audit verifier: [verify_506_x10_o5_res3_audit.py](verify_506_x10_o5_res3_audit.py)
(my own, **3266 exact checks, 0 failed**, `OK`; 290.9 s wall and 517 MB peak RSS
on this host, far below the 2 GB cap). It shares no code with the packet
verifier. It uses a **different CRT prime set**: the largest primes below
`7,000,000` (104 primes, product above `60^400`), disjoint from the packet's 105
primes below `6,000,000`.

Method (independent of the packet's). I built my own Aho-Corasick automaton
(trie plus BFS failure links) over the 16 anchor windows, my own dense step
matrices as float64 integers guarded by the exactness bound `n * p^2 < 2^53`,
my own prefix/suffix/half products for the cyclic trace `T_o`, and my own int64
final reduction. The trace is validated against exhaustive enumeration on toys
(all observed words, exact `Fraction`s) before it is used at `L = 400`. The
`S_sum`/`Phi` values come from my own 31-window DP (no trace, no packet code),
the `F_J` thresholds from my own automaton, `R(S)` from the literal
`K`-product, and logarithms from my own atanh brackets.

## Verdicts

| item | verdict |
|---|---|
| 1. Lemma 2.1, the margin decomposition | **PASS** |
| 2. Lemma 2.2, the aggregate identity | **PASS** |
| 3. Theorem 3.1, `RED_pos`, (I-VOTE) scope and constant, `RED_pos cap RES' subseteq RED_exact` | **PASS with repair** R-R3-1 |
| 4. Corollary 3.2, the `RES'''` reduction and the consequences | **PASS with repair** R-R3-3 |
| 5. the four witnesses and `Y7095` (exact values, `RES''`, `RED_pos`, `RED_exact`) | **PASS** |
| 6. the float scan (evidence only) | **PASS** (spot-checked; two minor range remarks) |
| 7. scope: O5 OPEN, no upgrade, failed approaches, no removed claim reintroduced, no merged theorem contradicted | **PASS with repair** R-R3-2 |
| 8. the packet verifier (1445 checks) | **PASS with repair** R-R3-4 and a coverage caveat |

## Repairs (2026-12-17)

* **R-R3-1 (`RED_pos cap RES' subseteq RED_exact`).** `RED_pos` gives
  `Psi >= Psi_0 = 2P_0 - P - 1/10 > 0`, but it gives no lower bound on
  `2L Psi^2`. By (I-NEXT-U) a member with `0 < 2L Psi^2 <= ln 2` is not in
  `RED_exact`, so the inclusion is unproved as stated. It is narrowed to
  `RED_pos cap RES' cap {2L Psi_0^2 > ln 2} subseteq RED_exact` (the exact
  sufficient condition is `2L Psi^2 > ln 2`), in Theorem 3.1, in Section 0(c)
  and 0(d), in Remark 3.2b, in Remark 3.2a's "exactly", and in the ledger.
  No proved statement is lost: every witness and `Y7095` satisfy the side
  condition with a large margin (`2L Psi^2 > 20`).
* **R-R3-2 ((DICH)'s equivalence).** `forall S in RES'', 2L Psi(S)^2 > ln 2`
  is **not** equivalent to `RES''' = empty`: squaring loses the sign, and a
  counter with `Psi < 0` and `2L Psi^2 > ln 2` is not in `RED_exact`. (DICH)
  now reads `Psi > 0 and 2L Psi^2 > ln 2`; the separate `Psi > 0` statement is
  the sign half, not "stronger". Section 0(h) and Section 6 are narrowed.
* **R-R3-3 (`P_0 <= 0.55`).** The corollary proves this only on the set
  `2P_0 <= P + 1/10`. On the other set, `2P_0 <= P + 1/10 + Psi` gives only
  `P_0 <= (1 + 1/10 + sqrt(ln 2/(2L)))/2 <= 0.564705`. The statement is
  narrowed (Section 0(d), Corollary 3.2 and its proof).
* **R-R3-4 (the packet verifier's `R` profile).** `Rprofile` computed
  `r_d = sum_j 171^{k(d,j)}/60^16`; the kernel is
  `K(W_j^(d), W_j) = 57^{k}/60^16` (Definition 3.1 of
  [x10-anchor-su-506.md](x10-anchor-su-506.md)). I fixed `171` to `57` and the
  docstring; `R(Y7095) = 1.065431945072...` (the note's display) then holds,
  `R > 3/8` was and is true, so no decision changes. The `[C2]` block was
  also missing from the note's Section 8 list; it is added.

## 1. Lemma 2.1 (PASS)

Re-derived from the literal definitions. In `Z`-coordinates the truth at `t`
is `Z[t]`, a hit is `(j,t)` with `Z_obs[t..t+15] = W_j`, origin `t+j`,
`P_d = P[all hits have origin d and there is a hit]`, and
`bad(r) = {d != 0 : Z[r-d] != Z[r]}`. Then
`B_r = sum_{d in bad(r)} P_d = (P - P_0) - G'_r` because
`{d != 0} = {d != 0 : Z[r-d] = Z[r]} disjoint union bad(r)` and
`G'_r = sum_{d != 0 : Z[r-d] = Z[r]} P_d = G_r - P_0` (the term `q = r`
is `d = 0`). Substituting,
`M_r = P - 2B_r - 1/10 = -P + 2P_0 + 2G'_r - 1/10 = 2G_r - P - 1/10`. The
step `G'_r >= 0` and hence `M_r >= 2P_0 - P - 1/10` (Remark 2.1a) is
immediate. My verifier checks all three displayed forms and `G'_r >= 0` at
every `r` on exhaustive toys (`L = 6, 7`, `w = 2`, all `4^L` observed words,
exact rationals), and on `Y7095` at every counter `|r| >= 16`.

## 2. Lemma 2.2 (PASS)

`sum_r G_r = sum_s sum_{q : Z[q] = Z[s]} P_{s-q}` with `s = p + r`
(a bijection), and for fixed `q`, `d = s - q` gives
`sum_{d : Z[q+d] = Z[q]} P_d`; summing over `q` counts each `d` exactly
`agree(d) = #{q : Z[q] = Z[q+d]}` times. The cycle mean
`P_0 + sum_{d != 0} (agree(d)/L) P_d` follows from `agree(0) = L`. Checked
exhaustively on the same toys.

## 3. Theorem 3.1 (PASS with R-R3-1)

* The margin bound `M_r >= Psi_0` on `2P_0 > P + 1/10` is correct (Lemma 2.1,
  `G'_r >= 0`).
* The `u(0)` formula: `2L(u+2)Psi_0^2 >= ln L + (u+3)ln 2` is
  `u(A - ln 2) >= ln L + 3 ln 2 - 2A`, `A = 2L Psi_0^2`, so for `A > ln 2`
  the exact threshold is `ceil((ln L + 3 ln 2 - 2A)/(A - ln 2))`, with the
  `u >= 3` scope. I check it with exact log brackets at five instances
  (`L = 400`, `Psi = 1/10, 1/20, 3/100`; `L = 1000`, `Psi = 1/25`;
  `L = 8192`, `Psi = 1/40`): the condition holds at `u(0)` and fails at
  `u(0) - 1` whenever `u(0) > 3`.
* (I-VOTE) at its audited scope: it needs `Psi > 0` (true: `Psi >= Psi_0`) and
  the union condition at the true `Psi`, which follows from the condition at
  `Psi_0` by monotonicity. The union is over the `L - 31` counters `|r| >= 16`
  and the Hoeffding exponent is `n Psi^2/2 = 2L(u+2)Psi^2`; this matches the
  proof of Theorem 3.1 in [x10-o5-res-506.md](x10-o5-res-506.md), whose audit
  PASSED it, and Theorem 3.3 of [x10-o5-next-506.md](x10-o5-next-506.md).
* The constant `C_0 <= 6 x 10^8`: with (I-YARD),
  `4L(u+2) <= 6 x 10^8 * 10^-8 L (u + ln L)` is `4(u+2) <= 6(u + ln L)`,
  true for `u >= 3` and `L >= 400` (`20 <= 53.9` at the corner). Correct.
* R-R3-1: the final inclusion is the only unproved step (see above).

## 4. Corollary 3.2 (PASS with R-R3-3)

Step by step: `S in RES''` gives `P > 1/3` and `S notin RED`
(Definition 5.1 of [x10-o5-res2-506.md](x10-o5-res2-506.md)); `S notin
RED_exact` is `Psi <= 0`, or `Psi > 0` with no admissible `u`. In the second
case (I-NEXT-U) gives `A = 2L Psi^2 <= ln 2` (at `A = ln 2` the condition
fails for every `u`), so `0 < Psi <= sqrt(ln 2/(2L))`. If `Psi <= 0`, then
`min_r G_r <= (P+1/10)/2` and `G_r >= P_0` give `2P_0 <= P + 1/10`. The
displayed covering follows. The `P_0 <= 0.55` consequence is repaired by
R-R3-3 (it is a first-set statement). `P > 1/3` holds in both sets.

## 5. The exact values (PASS)

The four witnesses `X8050 = A^80 C G^50 T^269`,
`X10030 = A^100 C G^30 T^269`, `X6080 = A^60 C G^80 T^259`,
`XGEN = A^80 C G^80 T^239`: from the audited exact `N` and `D0` (I-WIT),
`2P_0 - P - 1/10 = +0.145793 / +0.145643 / +0.117662 / +0.070119` (my exact
rational arithmetic), all positive with `P > 1/3` and min margins
`+0.219197 / +0.185195 / +0.199429 / +0.162959 > sqrt(ln 2/(2L))`, so all four
are in `RED_pos cap RED_exact`, and they are not in `RED` (`Phi <= 0`).

`Y7095 = A^70 C G^95 T^234`, `L = 400`, recomputed here from scratch: `SING`
with `c* = C` at `p = 70`, primitive, outside `H^(16)`, runs
`A^70 C G^95 T^234`, `R = 1.065431945072742 > 3/8` (literal kernel), ARC fails
(runs `234 < 292 = M(15,0) = M(0,15)`, with `alpha_a = min(15, ...)`),
SPLITF' fails (`F(70)F(95) = 0.853815... > 1/3`), SPLITCLEAN' is vacuous;
hence `Y7095 in RES'`. My own CRT over 104 primes below `7,000,000` (disjoint
from the packet's) reconstructs the exact located numerators with every
residue re-checked and the a priori bound `60^400`:

```
N = 625392222034901505152982719872...068730599407548448604160000000  (711 digits)
P = 0.343283019986378    P_0 = 0.251557332901542
min_r M_r = +0.136998 (r = 330)      max_r M_r = +0.243283 (r = 225)
2P_0 - P - 1/10 = +0.059832         2L Psi^2 > 20 > ln 2
S_sum = 1.044080562 (my 31-window DP, ten primes, f(0) = p_loc exact)
Phi = p_loc - S_sum - 1/10 = -0.373858892 <= 0
```

so `Y7095 in RES'' cap RED_pos cap RED_exact` (`RES''` needs `RES'`,
`P > 1/3` and `notin RED`; `Phi <= 0` excludes `RED`). The exact `N` equals
the packet's pinned integer.

Coverage note: I did not rerun the four witnesses' 400-origin CRT traces (that
would roughly double the runtime); their exact `P` and `P_0` are (I-WIT)
imports, independently reproduced with a disjoint prime set in the wit audit
[x10-o5-wit-506-review.md](x10-o5-wit-506-review.md). I check their exact
arithmetic, their displays and the (I-VOTE) condition.

## 6. The float scan (PASS, evidence only)

The block is explicitly labelled evidence only and no proof line uses it. I
re-ran three rows with my own float engine: `(12,140)` gives
`P = 0.361130`, `P_0 = 0.265021`, margin `+0.069106`; `(12,180)` gives
`0.273012 / 0.185897 / -0.001083`; `(2,140)` gives
`0.360979 / 0.264870 / +0.068996`; all match the pinned table to 6 decimals.
The table's summary statements check out on the pinned rows: the smallest
margin among `P > 1/3` rows is `0.068996` at `(2,140)`, no row has
`P > 1/3` and margin `<= 0.0294`, and the only negative margins are
`(12,180)` and `(340,20)`. Two remarks, no repair: the `(340,20)` row is not
on the scan ranges listed in Section 5 (it is the `P <= 1/10` majority-wall
instance, `P - 1/10 = -0.018491 > -0.091874`), and the verifier's `[D]` block
pins a selected table, not the whole scan, so the summaries over the full
scan are supported only by the table rows, not re-derived.

## 7. Scope (PASS with R-R3-2)

O5 stays **OPEN** and no leaf is upgraded in the note or the gap map; no
milestone completion, no general lower bound, exactly `eps = 1/20`, slice
`B = L`, `L >= 400`. The failed approaches are stated correctly (no algebraic
dichotomy; `p_loc - Sigma0` too weak for `P_0`; the scans find no `RES'''`
member; no closed form for exact scanning).

No claim removed by an earlier audit is reintroduced: `RES''` nonemptiness
(R-A2) is used as resolved by the wit packet, and `Y7095 in RES''` is
re-proved by exact `P > 1/3`; the dichotomy is called neither established nor
refuted in true-margin form (R-A3), with only the certificate form refuted;
the `Bworst16` comparison (R-W1) and the `152*p^2` display (R-W2) do not
recur; `RES'` is the tightened Definition 6.1 of the res packet (R-O5G-1).
No merged theorem is contradicted. The one overclaimed statement outside the
packet items is (DICH)'s equivalence, repaired by R-R3-2.

## 8. The packet verifier (PASS with R-R3-4)

Rerun from the branch tip after R-R3-4:
**1445 checks, 0 failed, `OK`** (284.7 s, 451 MB peak), matching the packet's
"1445 checks". Non-vacuity, by mutations of a scratch copy with the warm
checkpoint cache (the cache records are re-validated by range checks and spot
residues):

* `Y_PIN` changed in its last digit: 1 failure (the `NY == Y_PIN` pin), exit 1;
* `DANGER = 0.0294` changed to `0.07`: 2 failures (`[D]`/`[E]`), exit 1;
* `PIN_N['X8050']` first digit changed (`8022...` to `9022...`): **not
  caught**, 0 failures. The `[B]` block derives every value from the pins
  instead of cross-checking them, so a pin mutation far below the 6-decimal
  displays is invisible there. This is a coverage caveat, not a false claim:
  the pins are (I-WIT) imports and the exact values were independently
  reconstructed in the wit audit.

With the cache active the check count drops from 1445 to 1340 because the
105 per-prime `[C-bound]` checks are skipped for cached primes; the delivered
uncached run is the 1445-check run.

## What is not checked

The all-`L` arguments are checked as proofs on paper, not machine-checked; the
imported statements ((I-VOTE), (I-NEXT-U), (I-RES-CERT), (I-RES2), (I-WIT),
(I-DEF), (I-E12), (I-YARD)) are taken at their audited scopes, not reproved;
the witnesses' exact `P` and `P_0` are (I-WIT) imports; the scan beyond the
spot-checked rows is float evidence only. No Lean is involved.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-R3-1--R-R3-4 (applied on this audit branch); the margin decomposition, the aggregate identity, the `RED_pos` certificate with its side condition, the `RES'''` reduction and the exact anchor pass, and the universal O5 statement stays **OPEN**.
