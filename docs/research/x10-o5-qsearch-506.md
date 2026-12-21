# O5 at `B = L`: the `Q`-at-the-gate counterexample search (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-21, branch `research/506-s50-o5qsearch-20261221`, based on
`origin/optimal-noisy` (`51f45589`). This packet takes up the counterexample
search recommended by [x10-o5-qbound-506.md](x10-o5-qbound-506.md) (with its
review [x10-o5-qbound-506-review.md](x10-o5-qbound-506-review.md), repairs
R-O5QB-1--R-O5QB-5 in force) and by
[x10-o5-far2-506.md](x10-o5-far2-506.md) (with
[x10-o5-far2-506-review.md](x10-o5-far2-506-review.md), repairs
R-O5F2-1--R-O5F2-3 in force) and [x10-o5-fs-506.md](x10-o5-fs-506.md) (with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md), repairs R-O5F-1--R-O5F-8 in
force): a targeted exact search for shapes where `Q` at the gate exceeds
`(7/30 - s)/2`, rather than where `P` is merely near `1/3`. It uses only the
repaired forms of the merged record: `s = sqrt(ln 2/(2L)) = 0.0294352505...` at
`L = 400` (R-O5R9-1), the res9 Corollary 3.2 condition as the first display
only (R-O5R9-2), `Q` (not `S1`) as the located step (R-O5R7-2, R-O5R8-2),
`X6080 in RES''` (R-O5R9-5) and no `Tau = T_run` (R-O5R9-4). Exactly
`eps = 1/20`; no other noise rate is considered, and the goal is unchanged.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` with `c*` the least singleton
letter at `p`, `Z`-coordinates `Z[t] = S[p+t]`, `P_d = P[all hit origins = d]`,
`P = sum_d P_d = P[N = 1]`, `P_0 = P[N = 1, origin 0]`,
`f(sigma) = P[hit at origin sigma]`, `p_loc = f(0) = 0.770221670140...`,
`Q = P - P_0`, `Psi_0 = 2 P_0 - P - 1/10`, and `s = sqrt(ln 2/(2L))`:

* **(a) The targeting reduction (proved here from the audited imports; the
  two named forms are imported).** On `{P > 1/3}`:
  * *Lemma 2.1 (`Q` form; imported audited as (I-FS) Lemma 2.1).*
    `Psi_0 = P - 2 Q - 1/10 = P_0 - Q - 1/10`, hence
    `Psi_0 > s <=> Q < (P - 1/10 - s)/2`.
  * *Lemma 2.2 (`Q` above the gate is necessary; the necessity is qbound
    Lemma 2.2, re-proved here).* Every `RES'''` member has `P > 1/3` and
    `Psi_0 <= s`, hence `Q >= (P - 1/10 - s)/2 > (7/30 - s)/2`. So a word with
    `Q <= (7/30 - s)/2` cannot be a `RES'''` member.
  * *Lemma 2.3 (the `P_0` line; proved here).* `Q > (7/30 - s)/2` at `P > 1/3`
    forces `P_0 < P - (7/30 - s)/2`; at `P = 1/3` this is
    `P_0 < 13/60 + s/2 < 0.2314`. This is the geometric content of the search:
    a `Q` counterexample must have a small origin-0 mass, not merely `P` near
    `1/3`.
  * *Proposition 2.4 (sufficiency of the gate bound; imported audited from
    qbound).* If `Q <= (7/30 - s)/2` at `P > 1/3` then `Psi_0 > s`; `Q <= 1/10`
    suffices because `(7/30 - s)/2 > 0.1019 > 1/10`.
  So `Q` above the gate constant is the sharpest necessary condition of the
  recorded box, and `Q` at or below it already proves the target: the search
  is aimed exactly at the failure of the sufficient bound, not at `P ~ 1/3`.

* **(b) The exact search (computed exact), and its range.** Three
  far-singleton `RES'` words at `L = 400` (Definition 3.1),
  `Y105 = A^2 C A^105 G T^291`, `Y110 = A^2 C A^110 G T^286`,
  `Y120 = A^2 C A^120 G T^276`, are evaluated exactly by CRT over 113 primes
  in `[2098351, 2099963]`:
  * no word is a `RES'''` member and no word has `Q > (7/30 - s)/2`;
  * the exact `Q` values are `0.097855853182032`, `0.097692041635000`,
    `0.096772828541589`; the maximum, at `Y105`, is below the gate constant
    `(7/30 - s)/2 in (0.101949, 0.101950)` by more than `0.004`;
  * every word has `P > 1/3` and `Psi_0 > s` (with `T_exact = 0`).
  `Y120` is the audited `W_hi` of the fs packet, and its exact `P`, `P_0`,
  `Psi_0` reproduce that audited display digit for digit. The exact range of
  this packet is the three-word family of Definition 3.1; it stops there
  because the exact evaluation is the per-word CRT pass (about 113 primes x
  3 words) and no general `Q` bound is available (Section 6).

* **(c) The screen (computed float, evidence only).** A float trace of the
  same read law over the surrounding families (Section 5: `A^a C A^b G T^t`,
  `A^a C G^g T^t`, the periodic-defect family, random run-structured words
  and a local hill-climb, all at `L = 400`) finds no word with `P > 1/3` and
  `Q > (7/30 - s)/2`: the screened maximum is `0.097856` at `Y105`, i.e. the
  exact value. This is evidence only; no proof line uses it.

* **(d) Status.** The `Q` bound `Q <= (7/30 - s)/2` on
  `{P > 1/3} cap RES'` is neither proved nor refuted: no counterexample is
  found, and the finite range is not a proof. `RES''' = empty` is neither
  proved nor refuted; `(DICH)` is open; O5 stays **OPEN**; no milestone is
  completed.

**Not proved.** `Q <= (7/30 - s)/2` (or any `Q` upper bound below
`(P - 1/10 - s)/2`) on `{P > 1/3} cap RES'`; `Psi_0 > s` on the far-singleton
subclass; `Psi > s` on the band; `RES'''` emptiness; slice `(P-sound)` on the
rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into
`X10'`. No general lower bound is claimed.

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
| (I-GATE) | if `P <= 1/3` then `ANCHOR` abstains except with probability `3 x 2^{-(u+2)} <= 2^-u`; slice `(P-sound)` with `C_0 <= 6 x 10^8` | [x10-o5-vote-506.md](x10-o5-vote-506.md) Thm. 4.1 as repaired (R-O5V-1) + [audit](x10-o5-vote-review-506.md) | imported audited |
| (I-Z) | `Z`-coordinate product law; independence on disjoint position sets | [x10-o5-mass-506.md](x10-o5-mass-506.md) Section 2 + [audit](x10-o5-mass-review-506.md) | imported audited |
| (I-TRA) | the trace identity `P_d = (T_d - W)/60^L`, `W` the no-hit trace | [x10-o5-trace-506.md](x10-o5-trace-506.md) + [review](x10-o5-trace-506-review.md) | imported audited |
| (I-RES') | `RES'` Definition 6.1 of the res note | [x10-o5-res-506.md](x10-o5-res-506.md) + review (R-O5R-1--4) | imported audited |
| (I-WIT) | `RED_exact` Definition 4.3, `RES'''` Definition 4.6 | [x10-o5-wit-506.md](x10-o5-wit-506.md) + [review](x10-o5-wit-506-review.md) (R-W1--R-W2) | imported audited |
| (I-RES6) | Proposition 3.2 (exact good-set minimum `Psi = Psi_0 + 2 T_exact`) | [x10-o5-res6-506.md](x10-o5-res6-506.md) + [audit](x10-o5-res6-506-review.md) (R-O5R6-1) | imported audited |
| (I-RES8) | Theorem 2.1 (`RED_exact <=> Psi > 0 and 2L Psi^2 > ln 2`), Corollary 2.2 (`RES''' = {S in RES' : P > 1/3, Psi <= s}`), Corollary 2.3 (`Psi_0 <= s` on `RES'''`), Lemma 3.1 and Theorem 3.2 (far singleton: `T_exact = 0`, `Psi = Psi_0`, `RES''' <=> {P > 1/3, Psi_0 <= s}` on `RES'`) | [x10-o5-res8-506.md](x10-o5-res8-506.md) + [audit](x10-o5-res8-506-review.md) (R-O5R8-1--R-O5R8-7) | imported audited |
| (I-RES9) | Lemma 3.1 (two-sided run bound), Corollary 3.2 (first display) | [x10-o5-res9-506.md](x10-o5-res9-506.md) + [audit](x10-o5-res9-506-review.md) (R-O5R9-1--R-O5R9-9) | imported audited |
| (I-RES11) | Theorem 2.1 (no-hit step `Q <= 1 - p_loc - P[N = 0]`) | [x10-o5-res11-506.md](x10-o5-res11-506.md) + [review](x10-o5-res11-506-review.md) (R-O5R11-1--R-O5R11-2) | imported audited |
| (I-RES12) | Theorem 2.3 (`P[N = 0] < z_need` on `RES'''`) | [x10-o5-res12-506.md](x10-o5-res12-506.md) + [review](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2) | imported audited |
| (I-RES14) | Theorem 2.1 (the `RES'''` box incl. `Q > (7/30 - s)/2`) and Theorem 2.2 (the box is satisfiable) | [x10-o5-res14-506.md](x10-o5-res14-506.md) + [review](x10-o5-res14-506-review.md) (R-O5R14-1) | imported audited |
| (I-FS) | Lemma 2.1 (`Q` form) and Lemma 2.2 (saturation of the res9 condition at a far counter) | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |
| (I-F2) | Theorem 2.6 (the exact obstruction) | [x10-o5-far2-506.md](x10-o5-far2-506.md) + [audit](x10-o5-far2-506-review.md) (R-O5F2-1--R-O5F2-3) | imported audited |
| (I-QB) | Lemma 2.2 (the box's `Q` line), Proposition 2.4 (a sufficient `Q` bound) | [x10-o5-qbound-506.md](x10-o5-qbound-506.md) + [audit](x10-o5-qbound-506-review.md) (R-O5QB-1--R-O5QB-5) | imported audited |

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
0.770221670140...` is recomputed in the verifier two ways.

## 2. The `Q`-at-gate criterion

**Lemma 2.1 (`Q` form; imported audited (I-FS) Lemma 2.1).** *For every
`S in SING`,*
```
    Psi_0 = P - 2 Q - 1/10 = P_0 - Q - 1/10 ,
    Psi_0 > s  <=>  Q < (P - 1/10 - s)/2  <=>  P_0 - Q > 1/10 + s .
```
*Proof.* `2P_0 - P = P_0 - Q` and `P = P_0 + Q`; the equivalences are the
rearrangements `2Q < P - 1/10 - s` and `P_0 - Q > 1/10 + s`. `[]`

**Lemma 2.2 (`Q` above the gate is necessary for a `RES'''` member; qbound
Lemma 2.2, re-proved here from (I-RES8) Corollary 2.3).** *On `RES'''`,*
```
    Q  >=  (P - 1/10 - s)/2       and, since P > 1/3,   Q > (7/30 - s)/2 .
```
*Proof.* `Psi_0 <= s` is (I-RES8) Corollary 2.3 on `RES'''`; Lemma 2.1 turns it
into `Q >= (P - 1/10 - s)/2`, and `P > 1/3` gives
`(P - 1/10 - s)/2 > (1/3 - 1/10 - s)/2 = (7/30 - s)/2`. `[]`

**Lemma 2.3 (the `P_0` line; proved here).** *Let `S in SING` with
`P > 1/3` and `Q > (7/30 - s)/2`. Then*
```
    P_0  <  P - (7/30 - s)/2 ,
```
*and at `P = 1/3` this reads `P_0 < 13/60 + s/2 < 0.2314` at `L = 400`. In
particular the search for `Q` above the gate is a search for words whose
origin-0 single-hit mass is small, not for words with `P` near `1/3`.*

*Proof.* `P_0 = P - Q` and `Q > (7/30 - s)/2`. At `P = 1/3`:
`1/3 - (7/30 - s)/2 = 13/60 + s/2`, and at `L = 400` `s < 0.029436` gives
`13/60 + s/2 < 0.216667 + 0.014718 = 0.231385`. `[]`

**Proposition 2.4 (a sufficient `Q` bound; imported audited (I-QB)
Proposition 2.4).** *Let `S in SING` with `P > 1/3`. If
`Q <= (7/30 - s)/2` then `Psi_0 > s`. In particular `Q <= 1/10` suffices,
since `1/10 < (7/30 - s)/2` at `L >= 400`.*

*Proof.* `Psi_0 = P - 2Q - 1/10 >= P - (7/30 - s) - 1/10 = P - 1/3 + s > s`.
`[]`

Lemma 2.2 and Proposition 2.4 together say exactly what the search tests:
`Q > (7/30 - s)/2` is necessary for a `RES'''` member and `Q` at or below it
proves the target, so the `Q` coordinate is the sharpest single test the
recorded box supplies. A `Q`-above-gate word that is not a `RES'''` member
(e.g. one with `Psi_0 > s`) does not refute the target; it refutes only the
sufficient bound, which is the strongest conclusion such a word can carry.

## 3. The exact search family

**Definition 3.1 (this note).** Three words, `L = 400`, `p = index(C) = 2`,
`c* = C`:
```
    Y105 = A^2 C A^105 G T^291
    Y110 = A^2 C A^110 G T^286
    Y120 = A^2 C A^120 G T^276
```
The family is the far-singleton frontier `A^2 C A^b G T^t` at the screened `Q`
maximum (Section 5; the screen is evidence only), with the `T`-run below
`M(0,15) = 292` so that ARC fails. `Y120` is exactly the audited `W_hi` of
[x10-o5-fs-506.md](x10-o5-fs-506.md), included as an exact control.

**3.1 Structural membership (computed exact).** Each word is `SING` with
`c* = C`, primitive, outside `H^(16)`, with exact cyclic runs
`(A,2), (C,1), (A,105), (G,1), (T,291)` resp. `(A,2), (C,1), (A,110), (G,1),
(T,286)` and `(A,2), (C,1), (A,120), (G,1), (T,276)`, exact `R > 3/8` (the
exact values are in the verifier `[B]`), failing `ARC` (the only active letter
is `A` with `alpha_A = 2`, `beta_A = 15`; `M(2,15) = 265` exceeds every `A`-run
(`2`, `105` resp. `110`, `120`); `T` and `G` are not adjacent to `p`) and
`SPLITF'` and `SPLITCLEAN'` with their premises empty (`W_15` is not `a^15 C`
and `alpha_A = 2 != 15`). Hence all three are in `RES'` (exact checks in the
verifier `[B]`), and each has the far singleton `G` at cyclic distance
`106` resp. `111`, `121` from `p`, so `T_exact = 0` and `Psi = Psi_0` by
(I-RES8) Lemma 3.1.

## 4. Exact results

**Computed exact** (113-prime CRT in `[2098351, 2099963]`, 2374 bits against
the 2363 needed for `60^400`; every residue re-checked, every origin value in
its a priori range `0 <= x < 60^L`, per-word exactness bound `n p^2 < 2^53`
checked with `n = 178` Aho-Corasick states; `Psi` is the minimum true majority
margin over the `L-31` counters; the values are rounded at the shown
precision by exact rational rounding):

| word | `P` | `P_0` | `Q` | `Psi_0` | `T_exact` | `P[N = 0]` | `P > 1/3` | `Q < (7/30 - s)/2` | `RES'''` |
|---|---|---|---|---|---|---|---|---|---|
| `Y105` | 0.427841155212832 | 0.329985302030800 | 0.097855853182032 | +0.132129448848768 | 0.000000 | 0.083942341517309 | yes | yes | no |
| `Y110` | 0.412057466438287 | 0.314365424803287 | 0.097692041635000 | +0.116673383168286 | 0.000000 | 0.079968924935254 | yes | yes | no |
| `Y120` | 0.382081604771662 | 0.285308776230073 | 0.096772828541589 | +0.088535947688484 | 0.000000 | 0.072577434758338 | yes | yes | no |

**What the exact values decide.**

* *No `RES'''` member and no `Q` above the gate.* Every word has the far
  singleton `G`, so `T_exact = 0` and `Psi = Psi_0` ((I-RES8) Lemma 3.1), and
  `Psi_0 > s` on all three; hence every word is `RED_exact` ((I-RES8)
  Theorem 2.1) and none is in `RES'''`. The exact `Q` values are all below the
  gate constant `(7/30 - s)/2 in (0.101949, 0.101950)`: the maximum, at
  `Y105`, is below it by more than `0.004` (the exact lower bracket gives
  `0.101949... - 0.097855... = 0.004093...`).
* *The exact frontier's closest approach.* `Y105` is the closest exact approach
  to the `Q` bound on record: its deficit `(7/30 - s)/2 - Q` is `0.004093...`,
  against `0.004290...` at the res14 word `Q_16_120` (`Q = 0.097659`, the
  largest imported exact `Q`), `0.005176...` at `W_hi` (`= Y120`,
  `Q = 0.096773`), `0.008283...` at `F1_140` (`Q = 0.093666`) and
  `0.010066...` at `B_139` (`L = 500`, `Q = 0.093437`).

  *Repair note (2026-12-21, independent audit R-O5QS-1).* The earlier text
  called `W_hi` "the previous best exact above-gate word" and gave
  `0.010665...` for `B_139`. The res14 word `Q_16_120` is above the gate with
  `Q = 0.097659 > 0.096773`, and at `L = 500`
  `(7/30 - s)/2 - Q = 0.103502... - 0.093437... = 0.010066...` (the displayed
  `0.010665` was a digit transposition). The conclusion (the new `Y105` is the
  closest exact approach) is unchanged.
* *The control.* `Y120` reproduces the audited `W_hi` display of
  [x10-o5-fs-506.md](x10-o5-fs-506.md) at every printed digit
  (`P`, `P_0`, `Psi_0`), with an independent prime set: the exact machinery is
  validated on an audited instance.
* *The imported exact words.* The merged record's exact words (`F1_139`,
  `F1_140`, `F1_141`, `W_hi`, `W_lo`, `X6080`, `B_139`, `B_151` and the res14
  words `F5_02_151_120_16`, `F_03_151`, `Q_16_120`) have displayed
  `Q = P - P_0` at most `Q_16_120`'s `0.097659`, below the `L = 400` gate
  constant (and below the `L = 500` one for the two `B` words) by far more
  than the 15-digit rounding. None is a `Q` counterexample.

  *Repair note (2026-12-21, independent audit R-O5QS-2).* The earlier list
  omitted the three res14 words; `Q_16_120` has `Q = 0.097659`, above
  `W_hi`'s `0.096773` (the earlier "at most `W_hi`'s" was true only of the
  listed subset). Every listed value stays below the gate constant and no
  conclusion changes.

## 5. Screen (computed float, evidence only)

A float64 evaluation of the same trace identity (no proof line uses it) over
the following families at `L = 400`:

* `A^a C A^b G T^t` and `A^a C G^g T^t` for `a` in a grid up to `150`, `g` up
  to `150`, `b` up to `200`;
* the periodic-defect family `S_k` (`L = 16k`, `k = 25..100` where sampled);
* random run-structured words with at least one singleton letter;
* a local hill-climb from the best shapes, moving mass between runs.

The screened maximum of `Q` over words with `P > 1/3` is `0.097856` at
`Y105` (the exact value); several distinct shapes share the plateau
`Q ~ 0.0976` (`A^60 C G^60 T^279`, `A^60 C G^70 T^269`,
`A^40 C G^80 T^278`), and no screened word reaches `0.1`, let alone the gate
constant `0.1019`. Words with `P < 1/3` can exceed the margin line
`Psi_0 = s` (e.g. `A^2 C A^150 G T^246`, the audited `W_lo`), which is why the
gate `P > 1/3` matters; the screen's `Psi_0 = s` crossing lies below the gate
(consistent with R-O5F-5 and R-O5R11-2; no crossing is proved).

The screen is evidence only: it is a float evaluation and it covers a finite,
non-exhaustive list of shapes. It is consistent with the exact range and it
is the guide that put the exact words at the screened maximum.

## 6. What is not proved

* `Q <= (7/30 - s)/2` (or any `Q` upper bound below `(P - 1/10 - s)/2`) on
  `{P > 1/3} cap RES'`; `Psi_0 > s` on the far-singleton subclass.
* `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness `(DICH)` and
  nonemptiness.
* Slice `(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`;
  `B > L`; composition into `X10'`.
* Any general lower bound, any general upper bound on `Q`, and any milestone
  completion.

## 7. Failed approaches

None is retried here; each is recorded so a later packet does not repeat it.

* *Searching by `P` near `1/3` alone.* The `Q`-at-gate criterion is the
  sharper one (Lemma 2.2): at `P = 1/3` a would-be member needs
  `P_0 < 13/60 + s/2 < 0.2314` (Lemma 2.3), while every exact above-gate word
  on record has `P_0 >= 0.23`, so the search must target `Q`, not `P`.
* *The structural cap* `Q <= sum_{d != 0} min(r_d, 1/60)`:
  `0.87`-`2.27` against the needed `0.102` (R-O5F-3), recorded failed.
* *Closing from the run structure:* at a far counter the res9 condition is
  exactly `Psi_0 <= s` ((I-FS) Lemma 2.2), so it adds nothing.
* *Closing from the no-hit route:* it proves the target only where
  `P[N = 0] >= z_need`, disjoint from `RES'''` ((I-RES12) Theorem 2.3).
* *Closing from the recorded box:* the res14 tuple satisfies every recorded
  inequality with `Psi_0 = -1/20 < s` ((I-F2) Theorem 2.6), and the box forces
  `Q` above the target's end, not below it ((I-QB) Lemma 2.2).
* *A larger exact range:* the exact evaluation is the per-word CRT pass; no
  shortcut (partial CRT, float, interval) decides the exact integer without
  the full modulus, so the range is finite and its cost is linear in the
  number of words.
* *The float search for `Q > 0.1`:* the plateau `0.0976` is stable across
  families and the hill-climb finds no higher above-gate shape; the screen at
  smaller lengths (outside the slice, covered by `SHORT`) is not used.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o5_qsearch.py` (standard library plus
`numpy`; the exact read-law, Aho-Corasick, modular-trace, `F_J` and CRT
machinery of the merged O5 verifier
[verify_506_x10_o5_fs.py](verify_506_x10_o5_fs.py) is imported, as the far2
and qbound verifiers do; exact `Fraction`/integer arithmetic in every exact
decision; float64 only as an exact integer carrier in the modular matrix
products under the per-word `n p^2 < 2^53` bound checked in `[C]`; rigorous
atanh-series brackets for every logarithm and `isqrt` brackets for every
square root; no randomness):

* `[0]` constants at `L = 400`: `p_loc` two ways, `ln 2` brackets, the
  `s(400)` brackets, `c`, `z_need`, the identity
  `1 - p_loc - z_need = (7/30 - s)/2` at both brackets of `s`, and the gate
  constant in `(0.101949, 0.101950)`;
* `[A]` exact toys against exhaustive enumeration of the literal read law at
  four short words (trace == brute force `P_d`, `Psi_0 = P - 2Q - 1/10`, the
  target equivalence, the far-singleton reduction), and the exact algebra of
  the `Q`-at-gate criterion on a rational grid (necessity, sufficiency, the
  `P_0` line, the collapse at `P = 1/3`);
* `[F]` the `F_J` thresholds `M(15,15) = 169`, `M(15,0) = M(0,15) = 292`,
  `M(1,15) = 278`, `M(2,15) = 265`;
* `[B]` the structural `RES'` facts of every family word (SING, `c*`,
  primitivity, outside `H^(16)`, exact cyclic runs, far singleton at the
  recorded distance, exact `R > 3/8`, ARC, `SPLITF'`, `SPLITCLEAN'`);
* `[C]` the exact located masses by CRT: 113 primes in `[2098351, 2099963]`
  (range, primality, distinctness, product above `60^400` and exactly 2374
  bits asserted), the checked exactness bound per word, every residue
  re-checked, every origin in its a priori range, `P[N=0] + P[N=1] <= 1`,
  exact `P`, `P_0`, `Psi_0`, every margin, `T_exact`, `Psi = Psi_0 + 2 T_exact`
  and the far-singleton identity;
* `[D]` the exact decisions: all three words in `RES'` (structural), no
  `RES'''` member, every word above the gate with `Psi_0 > s`, every `Q` below
  `(7/30 - s)/2` by more than `0.004`, the exact `Q` ordering
  `Y105 > Y110 > Y120`, the imported controls below their gate constants, and
  `Y120` against the audited `W_hi` display;
* `[E]` the note table and the O5 gap-map paragraph, pinned by exact parsing
  of the cells (a cell is compared with the exact value at its printed
  precision, never by substring), with real semantic mutations shown to be
  caught (a row label, both decision columns, a one-digit `Q`, the gap-map
  `OPEN` label and a gap-map decimal).

Every block failure is fatal: `check` appends to `FAILS` and `main` returns
`1` when it is nonempty; an incomplete chunked residue pass prints
`INCOMPLETE` and returns `2` (the R-O5F-8 form). The total check count is
asserted in both the full-cache and the cold configuration.

Peak memory is measured under the `1.5 GB` limit (the `L`-fold matrix products
per word; two residue workers at most, `O5_QS_JOBS <= 2`). The residue pass is
the cost: `113` primes x `3` words; on this host a prime-word takes about
`2`-`3` s, i.e. about `6`-`9` minutes with two workers and about `12`-`17`
minutes single-process, under the `20`-minute bound. On this shared host long
runs are killed from outside (the cgroup OOM counter does not move); the
delivered pass was obtained in chunks with the documented resumable cache
`O5_QS_CACHE` / `O5_QS_CHUNK`, which changes no decision.

## 9. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label and `ENTRY E23` are
unchanged (OPEN).

## 10. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.2 (re-proved necessity), Lemma 2.3 (the `P_0` line). Lemmas 2.1 and
Proposition 2.4 are imported audited.

**Computed exact (finite instances):** the three words of Definition 3.1: all
`400` origin masses by CRT, `P`, `P_0`, `Q`, `Psi_0`, `Psi`, `T_exact`,
`P[N = 0]`, `R`, the `RES'` structural facts and the `RED_exact`/`RES'''`
decisions; the `F_J` thresholds; the reproduction of the audited `W_hi`
display.

**Computed float (evidence only):** the screen of Section 5; no proof line
uses it.

**Imported audited:** the Section 1 table at its scopes, and the exact word
displays of the merged record quoted in Section 4.

**Open:** the `Q` bound, `Psi_0 > s` on the far-singleton subclass, `Psi > s`
on the band, `RES'''` emptiness, `(P-sound)` on the rest of `RES''`,
`(P-complete)` on `U \ E_16`, `B > L`, composition into `X10'`. No general
lower bound is claimed and no milestone is completed. O5 stays **OPEN**.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: is there a shape with `Q` above `(7/30 - s)/2` at
  `P > 1/3` (which would refute the sufficient `Q` bound), or is there an
  exact witness of a `RES'''` member; if none exists in a proved range, what
  exactly is the range and why.
- **Result.** Goal 1 not closed by a counterexample; the exact search finds
  none. Proved: the targeting reduction (Lemma 2.2 necessity, Lemma 2.3 the
  `P_0` line, with Lemma 2.1 and Proposition 2.4 imported audited). Computed
  exact: three far-singleton `RES'` words at `L = 400` with
  `Q = 0.097855853182032 / 0.097692041635000 / 0.096772828541589`, all
  `P > 1/3`, all `Psi_0 > s`, all `Q` below the gate constant by more than
  `0.004`, none in `RES'''`; `Y120` reproduces the audited `W_hi` display.
  The exact range is the three-word family; it stops at the per-word CRT cost
  with no general `Q` bound available. The float screen (evidence only) over
  the surrounding families finds no higher above-gate `Q`.
- **Epistemic class.** Analytical research note with exact finite
  verification: two proved targeting forms from audited imports, exact values
  on explicit words, a labelled float screen; unaudited, not Lean-checked, no
  milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice `B = L`;
  `L >= 400`; Definition P/V; the Section 1 imports at their scopes.
- **Evidence.** Sections 2-5; `verify_506_x10_o5_qsearch.py` (blocks
  `[0]`-`[E]`, exact rational arithmetic in every exact decision, asserted
  counts, fatal block failures, `OK` printed).
- **Failed approaches.** Section 7: the `P`-only search; the structural cap;
  the run structure (saturated); the no-hit route (disjoint from `RES'''`);
  the recorded box (satisfiable, and it forces `Q` above the target's end);
  a larger exact range (no shortcut past the full CRT modulus); the float
  search for `Q > 0.1` (plateau `0.0976`).
- **Recommended next packet.** The universal `Q` bound on
  `{P > 1/3} cap RES'` remains the single sharpest open coordinate. A proof
  needs a genuinely new joint-law input: a lower bound on
  `P[N = 0] + P[N >= 2, O_0^c]` (equivalently an upper bound on `Q`) beyond
  the no-hit floor, or a `P_0` lower bound above `(P + 1/10 + s)/2` not via
  the union bound. On the search side, the exact frontier's closest approach is
  `0.004093...` at `Y105`; a packet could extend the exact family along the
  screened plateau, or prove monotonicity in the run parameters so that one
  exact word covers a tail.
- **Branch and commit.** `research/506-s50-o5qsearch-20261221`, based on
  `origin/optimal-noisy` (`51f45589`); signed commits per `AGENTS.md`, pushed
  to `origin` by the ssh URL.
