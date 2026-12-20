# O5 at `B = L`, slice `L >= 400`: the far-singleton frontier, fifteenth attempt - the atom at a far singleton, the far-window factorisation, the exhausted `P_0` floors, and a three-word exact search that brackets the gate (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-20, branch `research/506-s50-o5front-20261220`, based on
`origin/optimal-noisy` (`108b80c9`). This is the far-singleton frontier packet
after [x10-o5-fs-506.md](x10-o5-fs-506.md) (fifteenth attempt by the packet's
own count). It uses only the repaired forms of the merged record:
[x10-o5-fs-506.md](x10-o5-fs-506.md) with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8),
[x10-o5-res14-506.md](x10-o5-res14-506.md) with
[x10-o5-res14-506-review.md](x10-o5-res14-506-review.md) (R-O5R14-1),
[x10-o5-res13-506.md](x10-o5-res13-506.md) with
[x10-o5-res13-506-review.md](x10-o5-res13-506-review.md) (R-O5R13-1--R-O5R13-4),
[x10-o5-res12-506.md](x10-o5-res12-506.md) with
[x10-o5-res12-506-review.md](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2),
[x10-o5-res11-506.md](x10-o5-res11-506.md) with
[x10-o5-res11-506-review.md](x10-o5-res11-506-review.md) (R-O5R11-1--R-O5R11-2),
[x10-o5-res9-506.md](x10-o5-res9-506.md) with
[x10-o5-res9-506-review.md](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9),
[x10-o5-res8-506.md](x10-o5-res8-506.md) with
[x10-o5-res8-506-review.md](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7),
and the earlier O5 notes and reviews they cite (res7, res6, res5, res4, res3,
res2, res, wit, vote, mass, trace, next, anchor). Exactly `eps = 1/20`; no
other noise rate is considered. The repaired forms in force are respected:
`s = sqrt(ln 2/(2L)) = 0.0294352505...` (R-O5R9-1), the res9 Corollary 3.2
condition as the first display only (R-O5R9-2), `Q` (not `S1`) as the located
step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5) and no `Tau = T_run`
(R-O5R9-4).

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` with `c*` the least singleton
letter at `p`, `Z`-coordinates `Z[t] = S[p+t]`, `P_d = P[all hit origins = d]`,
`P = sum_d P_d = P[N = 1]`, `P_0 = P[N = 1, origin 0]`, `H_s = {origin s is
hit}`, `f(sigma) = P(H_sigma)`, `J(0,sigma) = P(H_0 cap H_sigma)`,
`p_loc = f(0) = 0.770221670140...`, `Q = P - P_0`, `Sigma0 = sum_{sigma != 0}
J(0,sigma)`, `M_r = P - 2 B_r - 1/10`, `Psi = min_{|r| >= 16} M_r`,
`Psi_0 = 2 P_0 - P - 1/10`, `T_exact = min_{|r| >= 16} G'_r`,
`s = sqrt(ln 2/(2L)) <= 0.029435251`, `c = 2 - 2 p_loc + 1/10`:

* **(a) Goal 1 is not closed by a `P_0` bound.** The exact floor comparison of
  Section 4 on the three frontier words gives: `p_loc - Sigma0` =
  `+0.014203 / -0.011979 / -0.038161`, the joint-law floor
  `(P + 1/10 + Phi)/2` = `+0.054147 / +0.031905 / +0.009808`, and the best
  recorded floor, `P + P[N=0] - (1 - p_loc)` (the res11 no-hit step in `Q`),
  = `+0.183593 / +0.170642 / +0.158078`. The far-singleton threshold is
  `(P + 1/10 + s)/2 <= 0.239102 / 0.233855 / 0.228755`, so the best floor misses
  it by `0.0555` (the gap to the displayed threshold; `s` is at its
  upper bracket there). Proved here: the atom containment at a far
  singleton (Lemma 2.2) and the far-window factorisation (Lemma 2.3); the
  latter reproduces the audited floor exactly and adds nothing, as the trace
  note's recorded failed approach already indicated - it is not retried as a
  closure route.

* **(b) The exact search (computed exact).** Three words at `L = 400`
  (Definition 3.1), exact CRT over 112 primes below `2.5 x 10^6` (a prime set
  disjoint from every other O5 prime set on record): **no `RES'''` member and
  no word with `P > 1/3` and `Psi_0 <= s`.** Every word has the far singleton
  `G`, so `T_exact = 0` and `Psi = Psi_0` (res8 Theorem 3.2). The exact values
  bracket the gate: `ACA_b132` and `ACA_b136` are above it with
  `Psi_0 = +0.059159` and `+0.050325` (at least `1.70` times `s`), and
  `ACA_b140` is below it (`P = 0.328075`) with `Psi_0 = +0.041933 > s`. So the
  gate crossing `P = 1/3` lies exactly between `b = 136` and `b = 140`, and
  even below the gate the family does not reach `Psi_0 = s`: the crossing of
  `Psi_0 = s` is further below the gate, consistent with the fs screen
  (evidence only, R-O5F-5).

* **(c) Status.** The far-singleton case of O5 is neither proved nor refuted;
  `RES''' = empty` is neither proved nor refuted; `(DICH)` is open; O5 stays
  **OPEN**; no milestone is completed.

**Not proved.** `Psi_0 > s` on the far-singleton subclass of
`RES' cap {1/3 < P <= c+s}`; `Psi > s` on `{1/3 < P <= c+s} cap RES'`;
a `P_0` lower bound above `(P + 1/10 + s)/2 - T_exact` on the band;
`RES'''` emptiness or nonemptiness; slice `(P-sound)` on the rest of `RES''`;
`(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. No general
lower bound is claimed.

The universal O5 statement stays **OPEN**; O5 stays **OPEN**.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 400` for the slice statements, `u >= 3`, and `C_506`, `H_10`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) (imported
audited). At the slice `C_506(L) = H_10(L)` is the set of primitive length-`L`
words and one read has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-DEF) | `ANCHOR`, `SING`, `H^(16)`, located reads, hit origins, `O(nL)` length-blind work, located-count gate | [x10-anchor-506.md](x10-anchor-506.md) + audit | imported audited |
| (I-SINGLE) | singleton-origin bound `P_d <= min(r_d, 1/60)` for `d != 0` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Lemmas 2.1, 4.2 + [audit](x10-o5-vote-review-506.md) | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) | imported audited |
| (I-GATE) | if `P <= 1/3` then `ANCHOR` abstains except with probability `3 x 2^{-(u+2)} <= 2^-u`; slice `(P-sound)` with `C_0 <= 6 x 10^8` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Thm. 4.1 as repaired (R-O5V-1) + [audit](x10-o5-vote-review-506.md) | imported audited |
| (I-VOTE) | `E[G_r] - E[V_r] >= n (P - 2 B_r - 1/10)`; the union condition | [x10-o5-next-506.md](x10-o5-next-506.md) Thm. 3.3 proof; res packet Thm. 3.1 + audits | imported audited |
| (I-NEXT-P0) | `P_0 >= p_loc - Sigma0` | [x10-o5-next-506.md](x10-o5-next-506.md) Section 3 + review (R-O5N-1--4) | imported audited |
| (I-RES6) | Proposition 2.1 (located bounds), Proposition 3.2 (exact good-set minimum) | [x10-o5-res6-506.md](x10-o5-res6-506.md) + [audit](x10-o5-res6-506-review.md) (R-O5R6-1) | imported audited |
| (I-RES7) | Proposition 2.2 (`Q = P - P_0 <= 1 - p_loc`) | [x10-o5-res7-506.md](x10-o5-res7-506.md) + [audit](x10-o5-res7-506-review.md) (R-O5R7-1--R-O5R7-2) | imported audited |
| (I-RES8) | Theorem 2.1 (`RED_exact <=> Psi > 0 and 2L Psi^2 > ln 2`), Corollary 2.2 (`RES''' = {P > 1/3, Psi <= s}`), Corollary 2.3 (`Psi_0 <= s` on `RES'''`), Lemma 3.1 and Theorem 3.2 (far singleton: `T_exact = 0`, `Psi = Psi_0`, `RES''' <=> {P > 1/3, Psi_0 <= s}`) | [x10-o5-res8-506.md](x10-o5-res8-506.md) + [audit](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7) | imported audited |
| (I-RES9) | Lemma 3.1 (two-sided run bound), Corollary 3.2 (first display) | [x10-o5-res9-506.md](x10-o5-res9-506.md) + [audit](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9) | imported audited |
| (I-RES10) | Theorem 2.1 (`Psi >= Psi_0 >= P - c`, `RES''' <= {1/3 < P <= c + s}`) | [x10-o5-res10-506.md](x10-o5-res10-506.md) + [review](x10-o5-res10-506-review.md) (R-O5R10-1--R-O5R10-3) | imported audited |
| (I-RES11) | Theorem 2.1 (no-hit step `Q <= 1 - p_loc - P[N=0]`) | [x10-o5-res11-506.md](x10-o5-res11-506.md) + [review](x10-o5-res11-506-review.md) (R-O5R11-1--R-O5R11-2) | imported audited |
| (I-RES12) | Theorem 2.1 (no-hit floor `P[N=0] >= z_0(L)`), Corollary 2.2, Theorem 2.3 (no-hit ceiling) | [x10-o5-res12-506.md](x10-o5-res12-506.md) + [review](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2) | imported audited |
| (I-RES13) | Theorem 2.2 (exact spaced pair weights), Theorem 2.3 (tree floor `P_0 >= p_loc - Sigma0 + Tree`) | [x10-o5-res13-506.md](x10-o5-res13-506.md) + [review](x10-o5-res13-506-review.md) (R-O5R13-1--R-O5R13-4) | imported audited |
| (I-FS) | `Psi_0 = P - 2Q - 1/10` and the saturation of the res9 condition at a far counter | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
16 q^16 - 15 q^17 = 0.770221670140...` (`q = 19/20`) is recomputed in the
verifier two ways.

## 2. The far-singleton structure

In `Z`-coordinates the read letters are independent: a letter with truth
`S[p+t]` is observed equal to it with probability `19/20` and each other
letter with probability `1/60` (I-Z). A hit at origin `s` is a pair `(j,t)`
with `Y[t..t+15] = W_j`, `W_j = S[p-j..p-j+15]`, and `t + j = s` (I-DEF); it is
a function of `Z[s-15..s+15]`.

**Lemma 2.1 (record forms; proved from the definitions).** *For every truth,*
```
    Psi_0 = P - 2 Q - 1/10 = P_0 - Q - 1/10 ,
    Psi_0 > s  <=>  Q < (P - 1/10 - s)/2  <=>  P_0 - Q > 1/10 + s .
```

*Proof.* `2P_0 - P = P_0 - Q` and `P = P_0 + Q`. `[]`

(The first two displays are the fs Lemma 2.1 and the res9 Corollary 3.2 proof;
the third is the same identity rearranged and is the form used in Section 4.)

**Lemma 2.2 (atom at a far singleton; proved from (I-DEF) and (I-Z)).** *Let
`r != 0` be a position with multiplicity `1` in `S`. Then every hit at origin
`r` has `Z[r] = c*`; hence `H_r <= {Z[r] = c*}`, `f(r) <= 1/60`, and for `b`
with `|b - r| >= 31`, `P(H_r cap H_b) <= f(b)/60`.*

*Proof.* A hit at origin `r` is a window `Y[t..t+15] = W_j` with `t + j = r`,
and `r` lies in `[t, t+15]`; its letter is `W_j[r-t] = W_j[j] = S[p] = c*`. Since
`c*` occurs in `S` only at `p` and `r != 0 (mod L)`, `P(Z[r] = c*) = 1/60`; and
`H_r` depends on `[r-15, r+15]`, disjoint from `[b-15, b+15]` when
`|b - r| >= 31`, so the joint is at most `(1/60) f(b)`. `[]`

The bound `P_d <= min(r_d, 1/60)` is the recorded (I-SINGLE); Lemma 2.2 is the
containment it rests on, recorded here in the form the exact checks use (the
letter at the far singleton is read `c*`).

**Lemma 2.3 (far-window factorisation; proved from (I-Z)).** *Let
`U_far = union_{31 <= |s| <= L-31} H_s`. Then*
```
    P(O_0 cap U_far) = p_loc P(U_far) .
```

*Proof.* `O_0 = H_0` is a function of `Z[-15..15]`, and every `H_s` with
`31 <= |s| <= L-31` is a function of the disjoint block `Z[s-15..s+15]`; by
(I-Z) the outside letters are independent of `Z[-15..15]` with the same law, so
`P(U_far | Z[-15..15]) = P(U_far)` and `P(H_0 cap U_far) = p_loc P(U_far)`.`[]`

*Remark 2.3a (no gain; not a retry).* With the union bound
`P(U_far) <= S_far = sum_{31 <= |s| <= L-31} f(s)` and
`P(H_0 cap U_near) <= J_near = sum_{0 < |s| <= 30} J(0,s)` the identity gives
back exactly `P_0 >= p_loc - Sigma0`. The trace note
([x10-o5-trace-506.md](x10-o5-trace-506.md) Section 4) records the attempted
disjoint-`U` improvement of this floor as failed; the identity above is the
reason, and no improvement is claimed here. A Hunter tree on the far events
would add only `p_loc Tree_far`, smaller than the res13 tree improvement
`0.006` because the res13 tree also uses the near-far edges
`J(0,a) f(b)`, which dominate (`J(0,a)` is much larger than `p_loc f(a)`).

**Lemma 2.4 (the far origin is bad at every other counter; proved from the
definitions).** *Let `r` be a position with multiplicity `1`, `r' != r` a
counter, and `d = r' - r (mod L)`. Then `d != 0`, `Z[r'-d] != Z[r']`, i.e.
`d` is bad at `r'`; hence `B_{r'} >= P_d` and `M_{r'} <= P - 2 P_d - 1/10`.*

*Proof.* `r' - d = r`, and `Z` has no other occurrence of `Z[r]`. `[]`

*Remark 2.4a.* Lemma 2.4 is a structural constraint on the bad mass at every
counter of a far-singleton truth; combined with `M_{r'} >= Psi = Psi_0` it
gives `P_d <= Q` for every `d != 0` (which is also immediate from
`Q = sum_{d != 0} P_d`), so it adds no bound. It is recorded so that a future
packet does not mistake `B_{r'} >= P_{r'-r}` for a new constraint.

## 3. The exact frontier family

**Definition 3.1 (this note).** Three words, `L = 400`, `p = index(C)`,
`c* = C`:
```
    ACA_b132 = A^2 C A^132 G T^264
    ACA_b136 = A^2 C A^136 G T^260
    ACA_b140 = A^2 C A^140 G T^256
```
The family is the fs screened far-singleton frontier `A^2 C A^b G T^t` around
the screened gate crossing (`b` between `130` and `140`; the screen is
evidence only). All three are `SING` with `c* = C`, primitive, outside
`H^(16)`, with exact cyclic runs `(A^2, C, A^b, G, T^t)`, exact
`R > 3/8`, failing `ARC` (`M(2,15) = 265`, `M(0,15) = 292`; the `A`-runs are
`2, b <= 140` and the `T`-runs are `t <= 264`), `SPLITF'` and `SPLITCLEAN'`
with their premises empty; hence all three are in `RES'` (exact checks in the
verifier `[B]`). Each has the far singleton `G`.

## 4. Exact results

**Computed exact** (112-prime CRT below `2.5 x 10^6`, `2381` bits against the
`2363` needed for `60^400`, a prime set disjoint from every other O5 prime set
on record, every residue re-checked and every origin value in its a priori
range `0 <= x < 60^L`, per-word exactness bound `n p^2 < 2^53` checked; `Psi`
is the minimum true majority margin over the `L-31` counters, `T_exact` the
exact good-set minimum, `Q = P - P_0`, `P[N=0] = W/60^L`; the values are
rounded at the shown precision):

| word | P | P_0 | Psi_0 | Psi | T_exact | Q | P[N=0] | P > 1/3 | Psi_0 > s | RES''' |
|---|---|---|---|---|---|---|---|---|---|---|
| `ACA_b132` | 0.348767889540306 | 0.253963649132171 | +0.059159 | +0.059159 | 0.000000 | 0.094804 | 0.064604 | yes | yes | no |
| `ACA_b136` | 0.338274864727245 | 0.244300131803819 | +0.050325 | +0.050325 | 0.000000 | 0.093975 | 0.062146 | yes | yes | no |
| `ACA_b140` | 0.328075407694533 | 0.235004318938186 | +0.041933 | +0.041933 | 0.000000 | 0.093071 | 0.059781 | no | yes | no |

**Exact margin inputs and floors** (`f(sigma)` for every origin by the
31-window DP, `f(0) = p_loc` checked; `J_near = sum_{0<|sigma|<=30} J(0,sigma)`
by the two-window joint DP; `Sigma0 = J_near + p_loc S_far` with
`S_far = sum_{31<=|s|<=L-31} f(s)`; the floors are `p_loc - Sigma0`,
`(P + 1/10 + Phi)/2`, and `P + P[N=0] - (1 - p_loc)` (the res11 no-hit step in
`Q`), of which the last is the largest):

| word | S_sum | Phi | Sigma0 | S1 | p_loc - Sigma0 | best floor | threshold |
|---|---|---|---|---|---|---|---|
| `ACA_b132` | 1.010694700 | -0.340473030 | 0.756018701 | 0.254675999 | +0.014202969 | 0.183593 | 0.239102 |
| `ACA_b136` | 1.044687452 | -0.374465782 | 0.782200656 | 0.262486797 | -0.011978986 | 0.170642 | 0.233855 |
| `ACA_b140` | 1.078680204 | -0.408458534 | 0.808382610 | 0.270297594 | -0.038160940 | 0.158078 | 0.228755 |

**What the exact values decide.**

* *No `RES'''` member and no above-gate word with `Psi_0 <= s`.* Every word
  has `T_exact = 0` and `Psi = Psi_0` (res8 Theorem 3.2 at its `RES'` scope),
  and `Psi_0 > s`, so every word is `RED_exact` (res8 Theorem 2.1) and none
  satisfies the box criterion `Q > (P - 1/10 - s)/2 > 0.1019` (its exact `Q`
  is at most `0.094804`). `ACA_b132` and `ACA_b136` are above the gate and
  `ACA_b140` is below it, so the exact words bracket `P = 1/3` between
  `b = 136` and `b = 140` (the screen put it near `136`; the exact values put
  it strictly after `136`).
* *The `Psi_0 = s` crossing is below the gate.* Even `ACA_b140`, the
  below-gate word, has `Psi_0 = +0.041933 > s = 0.029435...` (`1.42` times
  it): on this family the crossing of `Psi_0 = s` is at a smaller `P` than the
  gate crossing, consistent with - but not proving - the fs screen (R-O5F-5).
* *The floors.* The best recorded floor `P + P[N=0] - (1 - p_loc)` is
  `0.0555` to `0.0707` below the threshold `(P + 1/10 + s)/2`; the joint-law
  floor `p_loc - Sigma0` is the weakest on the two above-gate words and is
  negative there; the res13 tree adds only `0.006` to `p_loc - Sigma0`. No
  recorded floor comes near the threshold.

**Repair note (this note, 2026-12-20).** Two of the floors displayed above
coincide identically: `P - (1 - p_loc - P[N=0]) = P + P[N=0] - (1 - p_loc)`.
They are listed once as the best floor; the coincidence is checked exactly.

**Repair notes (this note, 2026-12-20, independent audit
R-O5FR-1--R-O5FR-2).** R-O5FR-1: the ratio claim "at least `1.71` times `s`"
is false at `b = 136`: the exact `Psi_0` there is `1.70969... s < 1.71 s`
(with `s` at its upper bracket), so the three occurrences now say `1.70`
(`1.7097 > 1.70`), and `b = 132` remains at `2.00 s`. R-O5FR-2: the ledger
attached the single gap `0.0555` to all three threshold rows; the exact gaps
are `0.0555 / 0.0632 / 0.0707` (rounded), so the ledger now displays each.
No decision changes: every word keeps `Psi_0 > s`, the best floor stays far
below its threshold, and O5 stays OPEN.

## 5. What is exactly left

By the fs Theorem 3.2 and its repair R-O5F-2, the far-singleton part of O5 is
exactly
```
    Psi_0 > s   on   {S in RES' : far singleton, 1/3 < P <= c - 2 z_0 + s} ,
```
equivalently `Q < (P - 1/10 - s)/2`, equivalently `P_0 - Q > 1/10 + s`. The
exact frontier values put `Psi_0` at `1.70 s` (and above) just above the gate
and still `1.42 s` at the below-gate word, so the remaining statement is not
at the edge on this family; it is nevertheless unproved. The recorded inputs
do not decide it: the res14 exact tuple satisfies the whole box with
`Psi_0 = -1/20 < s` (and `T_exact = 0`), and it has `Q = 3/20 > 1/10`, so no
chain of the recorded inequalities, including `Q <= 1/10`, is available.

## 6. Failed approaches

* *A `P_0` lower bound beyond `p_loc - Sigma0` from the far structure.* The
  atom (Lemma 2.2) caps single far contributions at `1/60`, far below the
  average needed; the far-window factorisation (Lemma 2.3) reproduces the
  audited floor exactly; the tree on the far events is dominated by the res13
  tree (Remark 2.3a); Lemma 2.4 adds no bound (Remark 2.4a). The trace note's
  Section 4 already records the disjoint-`U` form as failed; this packet does
  not retry it.
* *The structural cap `Q <= sum_{d != 0} min(r_d, 1/60)`.* Recorded failed in
  the fs packet (`1.77`-`2.27` against the needed `0.102`); not retried.
* *Closing from the recorded box.* The res14 tuple is satisfiable with
  `Psi_0 < s` and `T_exact = 0`; a far-singleton member would need a genuinely
  new input, and the exact search finds none.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_front.py` (standard library plus
`numpy`; exact `Fraction`/integer arithmetic in every exact decision; float64
only as an exact integer carrier in the modular matrix products, under the
per-word `n p^2 < 2^53` bound checked in `[C]`; rigorous atanh-series brackets
for every logarithm and `isqrt` brackets for every square root; no randomness;
one process, at most two workers; optional development cache
`O5_FRONT_CACHE=<dir>`, off by default and re-validated by fresh spot residues
when used; `O5_FRONT_CHUNK=<k>` stops the residue pass after `k` new primes per
word so an interrupted run resumes; `--compute-only` stops before the note
pins; `--full` adds the third word):

* `[0]` constants: `p_loc` two ways, `ln 2` brackets, the `s(400)` brackets,
  `c`;
* `[F]` the `F_J` DP: `M(15,15) = 169`, `M(15,0) = M(0,15) = 292`,
  `M(2,15) = 265`;
* `[A]` exact toys against exhaustive enumeration of the literal read law at
  five short words (`w = 2`, one at `w = 3`): the trace identity, the margin
  identity, `Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`, the far-singleton lemma,
  the target equivalence, the two-sided run bound, the atom at every far
  singleton (with a nonvacuity count), the far-window factorisation
  `P(O_0 cap U_far) = p_loc P(U_far)`, and the bad-origin bound
  `B_r >= P_{r-r0}`;
* `[V]` the fast modular factorisation against the direct dense product at
  `L = 33`;
* `[B]` the structural `RES'` facts of every family word (SING, `c*`,
  primitivity, outside `H^(16)`, exact cyclic runs, far singleton, exact
  `R > 3/8`, ARC with the `M` values of `[F]`, `SPLITF'`, `SPLITCLEAN'`), with
  run-length mutations caught by the run pin;
* `[C]` the exact located masses by CRT: 112 primes below `2.5 x 10^6`,
  primality, the modulus bound, the checked exactness bound per word, every
  residue re-checked, every origin in its a priori range,
  `P[N=0] + P[N=1] <= 1`, exact `P`, `P_0`, `Psi_0`, every margin, `T_exact`,
  `Psi = Psi_0 + 2 T_exact`, the far-singleton identity and the `RED_exact`
  decisions;
* `[D]` the exact margin inputs: `f` by the 31-window DP with `f(0) = p_loc`,
  the near joints by the two-window joint DP, one far joint checked to
  factorise, `S_sum`, `Sigma0`, `Phi`, `S1`, the atom at the far singleton,
  the joint-law inequality, `P_0 >= p_loc - Sigma0`, every floor below the
  exact `P_0`, the best floor against the threshold; the family decisions (no
  `RES'''` member, no `P > 1/3` with `Psi_0 <= s`, the gate bracketed, `P` and
  `Psi_0` decreasing);
* `[E]` the note tables and the O5 gap-map paragraph, pinned by exact parsing
  of the table cells (a cell is compared numerically with the exact value at
  its printed precision, never by substring), with real mutations of a pinned
  value, of a row label, of the `OPEN` label and of a gap-map decimal shown to
  be caught.

The default run covers the first two words (about `15` minutes cold on this
shared host at the measured `3.6 s` per prime-word, under the `20`-minute
bound; the measured warm run is `40 s`), and `--full` adds the third (about
`7` minutes more cold; the measured warm `--full` run is `47 s`). Peak memory is a
few hundred MB (measured `252 MB` maximum resident, well under the `1.5 GB`
limit). On this shared host long runs are killed from outside; the delivered
pass was obtained in chunks with the documented resumable cache, which
changes no decision.

**Repair note (this note, 2026-12-20, merge check).** R-O5FR-6: the verifier
now pins the exact check set, not only its total. The reported failure
`[Z] check count 1818 != pinned 1822` is not a check lost from the code: the
gap-map paragraph parser returned one decimal instead of five, and the
`zip(decs, expected)` loop silently skipped the other four decimal
comparisons (`1818 = 1822 - 4`). Truncating that paragraph at its first
decimal in a copy of the merged tree reproduces exactly `1818` with the
`[E] ... five pinned decimals` failure. The paragraph is now read only inside
the O5 entry and only for a unique markdown link to this note, and all five
positions are compared by index, so a short parse fails four checks instead
of dropping them. In addition the per-block counts and a SHA-256 of the sorted
check messages are pinned (`--print-pins` regenerates them), so a lost,
duplicated or renamed check is fatal even when the total matches. On the
merged tree the count stays `1822` default and `2678` with `--full`; no
decision changes and O5 stays **OPEN**.

## 8. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label is unchanged (OPEN).

## 9. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.1 (the record forms), Lemma 2.2 (the atom at a far singleton),
Lemma 2.3 (the far-window factorisation), Lemma 2.4 (the far origin is bad at
every other counter), and the two remarks that none of them adds a bound.

**Computed exact (finite instances):** on the three words of Definition 3.1
all 400 origin masses by CRT, `P`, `P_0`, `Psi_0`, `Psi`, `T_exact`, `Q`,
`P[N=0]`, `f`, `J_near`, `S_sum`, `Sigma0`, `S1`, `Phi`, the floors, the
threshold, `R`, the `RES'` facts and the `RED_exact`/`RES'''` decisions.

**Computed float (evidence only):** the family selection rests on the fs
screen of the four-run frontier (R-O5F-5); no proof line uses it.

**Imported audited:** the Section 1 table at its scopes.

**Open:** `Psi_0 > s` on the far-singleton subclass of `RES' cap
{1/3 < P <= c+s}`; `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''`
emptiness `(DICH)`; `(P-sound)` on `RES''` beyond the certified classes;
`(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. No general
lower bound is claimed and no milestone is completed. O5 stays **OPEN**.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 on the far-singleton subclass of `RES'''` (where
  `RES''' = RES' cap {P > 1/3, Psi_0 <= s}`): a `P_0` lower bound beyond
  `p_loc - Sigma0`, or an exact search at the screened frontier
  `A^2 C A^b G T^t` just above the gate with at most three words, respecting
  res9's Corollary 3.2; otherwise the strongest partial result with exact
  ranges and exactly what remains.
- **Result.** Goal 1 not closed. Proved: the atom containment at a far
  singleton (Lemma 2.2), the far-window factorisation (Lemma 2.3), the
  bad-origin lemma (Lemma 2.4), and the exact floor comparison: the best
  recorded floor is `P + P[N=0] - (1 - p_loc)` = `0.183593 / 0.170642 /
  0.158078`, `0.0555 / 0.0632 / 0.0707` below the thresholds
  `(P + 1/10 + s)/2 <= 0.239102 / 0.233855 / 0.228755`. The exact search
  (112-prime CRT below `2.5 x 10^6`, a prime set disjoint from every O5 set on
  record) finds no `RES'''` member and no above-gate word with `Psi_0 <= s`;
  all three words are far-singleton with `T_exact = 0`, `Psi = Psi_0` and
  `Psi_0 = +0.059159 / +0.050325 / +0.041933 > s`, the first two above the
  gate and the third below it, so the gate crossing is bracketed exactly.
- **Epistemic class.** Analytical research note with exact finite
  verification: four proved statements from audited imports and the
  definitions, exact values on explicit words, a labelled float screen;
  unaudited, not Lean-checked, no milestone completion, no general lower
  bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their scopes.
- **Evidence.** Sections 2-4; `verify_506_x10_o5_front.py` (blocks
  `[0]`-`[E]`, exact rational arithmetic in every exact decision, check count
  and `OK` printed; `--full` covers the third word).
- **Failed approaches.** Section 6: the far-structure `P_0` bound, the
  structural cap and the recorded box.
- **Recommended next packet.** The remaining statement is unchanged:
  `Psi_0 > s` on the far-singleton subclass of `RES' cap {1/3 < P <= c+s}`.
  The exact frontier now has the gate bracketed and `Psi_0 >= 1.70 s` above
  it, so a proof must be tight only in the sense that the recorded floors are
  far (at best `0.0555`) from the threshold; a new input for `P_0` or for `Q`
  is needed, and the box shows it cannot be a combination of the recorded
  ones. A different concrete target is a `Q` upper bound below `1/10` on the
  far-singleton class, which would close it (with `Psi_0 = P - 2Q - 1/10 >=
  P - 0.3 > s` at `P > 1/3`).
- **Branch and commit.** `research/506-s50-o5front-20261220`, based on
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to `origin`
  by the ssh URL.
