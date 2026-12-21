# O5 at `B = L`: the `Q` bound at the gate - the exact frontier extended to `L = 500` and the obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; unaudited; it is not Lean-checked,
no general lower bound is claimed, no milestone completion is claimed, and the
universal O5 statement stays OPEN. O5 stays OPEN.**

Session 50, 2026-12-21, branch `research/506-s50-o5qbound-20261221`, based on
`origin/optimal-noisy` (`671d7f2d`). This packet takes up the `Q` bound at the
gate left by [x10-o5-far2-506.md](x10-o5-far2-506.md) (with its audit
[x10-o5-far2-506-review.md](x10-o5-far2-506-review.md), repairs R-O5F2-1--R-O5F2-3
in force) and by [x10-o5-fs-506.md](x10-o5-fs-506.md) (with
[x10-o5-fs-506-review.md](x10-o5-fs-506-review.md), repairs R-O5F-1--R-O5F-8 in
force). It uses only the repaired forms of the merged record: `s =
sqrt(ln 2/(2L)) = 0.0294352505...` at `L = 400` (R-O5R9-1), the res9 Corollary
3.2 condition as the first display only (R-O5R9-2), `Q` (not `S1`) as the
located step (R-O5R7-2, R-O5R8-2), `X6080 in RES''` (R-O5R9-5) and no
`Tau = T_run` (R-O5R9-4). Exactly `eps = 1/20`; no other noise rate is
considered, and the goal is unchanged.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` with `c*` the least singleton
letter at `p`, `Z`-coordinates `Z[t] = S[p+t]`, `P_d = P[all hit origins = d]`,
`P = sum_d P_d = P[N = 1]`, `P_0 = P[N = 1, origin 0]`, `f(sigma) = P[hit at
origin sigma]`, `p_loc = f(0) = 0.770221670140...`, `Q = P - P_0`,
`M_r = P - 2 B_r - 1/10`, `Psi = min_{|r| >= 16} M_r`,
`Psi_0 = 2 P_0 - P - 1/10`, `T_exact = min_{|r| >= 16} G'_r`, and
`s = sqrt(ln 2/(2L))`:

* **(a) Goal 1 is not closed; the gate reduction is stated exactly and one
  direction error in the merged `Q` window is corrected.** Proved here from
  the audited imports:
  * *Lemma 2.1 (`Q` form).* `Psi_0 = P - 2Q - 1/10 = P_0 - Q - 1/10`, hence
    `Psi_0 > s <=> Q < (P - 1/10 - s)/2`.
  * *Lemma 2.2 (the box forces `Q` above, not below, the target's end).* On
    `RES'''`, `Psi_0 <= s`, so `Q >= (P - 1/10 - s)/2`; together with
    `P > 1/3` this is `Q > (7/30 - s)/2`. In particular the `Q` window
    `((7/30 - s)/2, (P - 1/10 - s)/2)` of width `(P - 1/3)/2` is the interval
    between the box's lower end and the **target's** upper end: the far2
    Proposition 2.4 display writes its second inequality as
    `Q <= (P - 1/10 - s)/2`, and that direction is exactly the target
    `Psi_0 >= s`, not a consequence of the box (the box gives the opposite
    inequality). This is a dated correction of the display, not of the
    window's use as a location statement.
  * *Lemma 2.3 (the gate collapse).* At `P = 1/3` the box's lower end and the
    target's upper end coincide, `(7/30 - s)/2 = (1/3 - 1/10 - s)/2`; a
    `RES'''` member there would have `Q` strictly above the common value (the
    box line is strict), i.e. `Psi_0 < s` strictly, so the target
    `Q < (P - 1/10 - s)/2` is incompatible with membership at the gate. No
    member is excluded; the `Q` route has no room there. For `P > 1/3` a
    member has `Q >= (P - 1/10 - s)/2 > (7/30 - s)/2`.
  * *Proposition 2.4 (a sufficient `Q` bound).* If `Q <= (7/30 - s)/2` at a
    word with `P > 1/3`, then `Psi_0 >= P - 1/3 + s > s`. So a proof of
    `Q <= (7/30 - s)/2` on `{P > 1/3}` would empty `RES'''`; `Q <= 1/10`
    suffices since `1/10 < (7/30 - s)/2`.
  The recorded box is satisfiable with `Psi_0 < s` (imported (I-RES14)
  Theorem 2.2), so no conjunction of the recorded inequalities proves the
  bound; a genuinely new input is needed.

* **(b) Goal 2: the exact frontier is extended to `L = 500` (computed
  exact).** Two far-singleton `RES'` words at `L = 500` (Definition 3.1),
  exact CRT over 142 primes in `[1997939, 1999993]` (a prime set disjoint
  from every O5 prime set on record, all of which lie at most at `1000003` or
  at least at `2398391`; 2973 bits against the 2954 needed for `60^500`):
  * `B_139` is **above the gate** with `P = 0.333930...`, `P_0 =
    0.240494...`, `Q = 0.093437...`, `Psi_0 = Psi = +0.047057...`,
    `T_exact = 0` and `P[N = 0] = 0.061483...`. It has
    `Q < (7/30 - s)/2` exactly and `Psi_0 > s` exactly.
  * `B_151` is **below the gate** (`P = 0.306210...`) and **below the margin
    line** `Psi_0 = s` (`Psi_0 = Psi = +0.024757...`), with
    `P[N = 0] = 0.055089...`.
  * No word is a `RES'''` member.
  The L-trend of the margin at the above-gate frontier word is then:
  `Psi_0 - s = +0.018462` at `L = 400` (imported audited, `F1_140`),
  `+0.020729` at `L = 500` (exact, `B_139`), and `+0.024187` / `+0.027730` at
  `L = 600` / `800` (float screen, evidence only). `Q` at the gate stays
  between `0.093` and `0.094` in all four rows.

* **(c) Status.** The far-singleton case of O5 is neither proved nor refuted;
  `RES''' = empty` is neither proved nor refuted; `(DICH)` is open; O5 stays
  **OPEN**; no milestone is completed.

**Not proved.** `Q <= (7/30 - s)/2` (or any `Q` upper bound below
`(P - 1/10 - s)/2`) on `{P > 1/3} cap RES'`; `Psi_0 > s` on the far-singleton
subclass; `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness;
slice `(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`;
`B > L`; composition into `X10'`. No general lower bound is claimed.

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
| (I-RES10) | Theorem 2.1 (`Psi >= Psi_0 >= P - c`, `RES''' <= {1/3 < P <= c + s}`) | [x10-o5-res10-506.md](x10-o5-res10-506.md) + [review](x10-o5-res10-506-review.md) (R-O5R10-1--R-O5R10-3) | imported audited |
| (I-RES11) | Theorem 2.1 (the no-hit identity `Q = 1 - p_loc - P[N = 0] - P[N >= 2, O_0^c]`) | [x10-o5-res11-506.md](x10-o5-res11-506.md) + [review](x10-o5-res11-506-review.md) (R-O5R11-1--R-O5R11-2) | imported audited |
| (I-RES12) | Theorem 2.1 (no-hit floor `P[N = 0] >= z_0(L)`), Theorem 2.3 (`P[N = 0] < z_need` on `RES'''`) | [x10-o5-res12-506.md](x10-o5-res12-506.md) + [review](x10-o5-res12-506-review.md) (R-O5R12-1--R-O5R12-2) | imported audited |
| (I-RES14) | Theorem 2.1 (the `RES'''` box incl. `Q > (7/30 - s)/2`) and Theorem 2.2 (the box is satisfiable at the exact tuple) | [x10-o5-res14-506.md](x10-o5-res14-506.md) + [review](x10-o5-res14-506-review.md) (R-O5R14-1) | imported audited |
| (I-FS) | Lemma 2.1 (`Q` form) and Lemma 2.2 (saturation of the res9 condition at a far counter) | [x10-o5-fs-506.md](x10-o5-fs-506.md) + [audit](x10-o5-fs-506-review.md) (R-O5F-1--R-O5F-8) | imported audited |
| (I-F2) | Proposition 2.4 (the `Q` window), Theorem 2.6 (the exact obstruction) | [x10-o5-far2-506.md](x10-o5-far2-506.md) + [audit](x10-o5-far2-506-review.md) (R-O5F2-1--R-O5F2-3) | imported audited, the second inequality of the window corrected here |

*Repair notes (2026-12-21, independent audit R-O5QB-1, R-O5QB-2).* The
`(I-RES8)` row displayed Corollary 2.2 without the `RES'` intersection removed
by R-O5F-2, and omitted Lemma 3.1; both are restored. The `(I-GATE)` row was
missing although Section 4 invokes it; it is added in the R-O5V-1 form. No
statement and no value changes.

No unaudited statement is used as a premise. The exact constant
`p_loc = 2019089894973348173767/2621440000000000000000 = (19/20)^16 (7/4) =
0.770221670140...` (`q = 19/20`) is recomputed in the verifier two ways.

## 2. The gate reduction

**Lemma 2.1 (`Q` form; proved here, the same statement as (I-FS) Lemma 2.1).**
*For every `S in SING`,*
```
    Psi_0 = P - 2 Q - 1/10 = P_0 - Q - 1/10 ,
    Psi_0 > s  <=>  Q < (P - 1/10 - s)/2  <=>  P_0 - Q > 1/10 + s .
```
*Proof.* `2P_0 - P = P_0 - Q` and `P = P_0 + Q`; the equivalences are the
rearrangements `2Q < P - 1/10 - s` and `P_0 - Q > 1/10 + s`. `[]`

**Lemma 2.2 (the direction of the box's `Q` line; proved here from (I-RES8)
Corollary 2.3 and Lemma 2.1).** *On `RES'''`,*
```
    Q  >=  (P - 1/10 - s)/2       and, since P > 1/3,   Q > (7/30 - s)/2 .
```
*The interval between the two ends,*
```
    (7/30 - s)/2  <  (P - 1/10 - s)/2 ,     width  (P - 1/3)/2 ,
```
*is the interval between the box's lower bound and the target's upper end; it
is where a `RES'''` member would have to be contradicted.*

*Proof.* `Psi_0 <= s` is (I-RES8) Corollary 2.3 on `RES'''`; Lemma 2.1 turns it
into `Q >= (P - 1/10 - s)/2`. The second inequality is
`(P - 1/10 - s)/2 > (1/3 - 1/10 - s)/2 = (7/30 - s)/2` for `P > 1/3`
((I-RES8) Corollary 2.2). The width is
`(P - 1/10 - s)/2 - (7/30 - s)/2 = (P - 1/3)/2`. `[]`

*Correction note (2026-12-21, this packet).* (I-F2) Proposition 2.4 displays
the second inequality as `Q <= (P - 1/10 - s)/2` and its audit restates it as
"the upper end is Lemma 2.1 with `Psi_0 <= s`". With `Psi_0 <= s`, Lemma 2.1
gives `Q >= (P - 1/10 - s)/2`; the `<=` direction is equivalent to
`Psi_0 >= s`, which is the target. The window as an interval between the box's
lower end and the target's upper end is correct and is what the later packets
use; the direction of the second inequality is corrected here. No value
changes.

**Lemma 2.3 (the gate collapse; proved here from (I-RES14) Theorem 2.1 and
Lemma 2.1).** *At `P = 1/3` the box's line `(7/30 - s)/2 < Q` and the target's
upper end `Q < (P - 1/10 - s)/2` coincide: every `RES'''` member with
`P = 1/3` has `Q > (7/30 - s)/2`, i.e. `Psi_0 < s` strictly, and the `Q`
window is empty. No member is excluded; the `Q` route has no room at the
gate.*

*Proof.* `(1/3 - 1/10 - s)/2 = (7/30 - s)/2`; the box line is strict; Lemma
2.1 turns `Q > (P - 1/10 - s)/2` into `Psi_0 < s`. `[]`

**Proposition 2.4 (a sufficient `Q` bound; proved here).** *Let `S in SING`
with `P > 1/3`. If `Q <= (7/30 - s)/2` then `Psi_0 > s`. In particular
`Q <= 1/10` suffices, since `1/10 < (7/30 - s)/2` at `L >= 400`.*

*Proof.* `Psi_0 = P - 2Q - 1/10 >= P - (7/30 - s) - 1/10 = P - 1/3 + s > s`.
`[]`

*Remark 2.4a.* Proposition 2.4 is the exact form of "`Q <= (7/30 - s)/2` at
`P = 1/3` suffices": the constant bound does not need `P = 1/3`, it implies the
target at every `P > 1/3`. Conversely a `RES'''` member has
`Q >= (P - 1/10 - s)/2`, so a proof must produce a `Q` upper bound strictly
below the target's end - an input the recorded box does not contain (the
obstruction tuple of (I-F2) Theorem 2.6 has `Psi_0 = -1/20 < s`).

## 3. The exact family at `L = 500`

**Definition 3.1 (this note).** Two words, `L = 500`, `p = index(C) = 1`,
`c* = C`:
```
    B_139 = A C A^139 G T^358
    B_151 = A C A^151 G T^346
```
The family is the far-singleton frontier `A C A^b G T^t` at `L = 500`; the
exact words put both the gate `P = 1/3` and the margin line `Psi_0 = s`
between `b = 139` (`B_139`: `P > 1/3`, `Psi_0 > s`) and `b = 151` (`B_151`:
`P < 1/3`, `Psi_0 < s`). A finer bracketing is not recorded in this note.

*Repair note (2026-12-21, independent audit R-O5QB-3).* The earlier text
attributed a finer screen bracketing (`b = 139/140` for the gate, `150/151`
for the margin line) to Section 5; Section 5 contains no such screen. Narrowed
to the exact bracket of the two computed words.

**3.1 Structural membership (computed exact).** Each word is `SING` with
`c* = C`, primitive, outside `H^(16)`, with exact cyclic runs
`(A,1), (C,1), (A,139), (G,1), (T,358)` resp. `(A,1), (C,1), (A,151), (G,1),
(T,346)` and exact `R > 3/8` (the exact value is the last column of the
Section 4 table),
failing `ARC` (the only active letter is `A` with `alpha_A = 1`, `beta_A = 15`
capped; `M(1,15) = 278` exceeds every `A`-run (`1`, `139` resp. `1`, `151`);
`T` has `alpha_T = beta_T = 0` and is not active, repair R-O5F2-1), `SPLITF'` and
`SPLITCLEAN'` with their premises empty. Hence both are in `RES'` (exact
checks in the verifier `[B]`), each has the far singleton `G` at cyclic
distance `140` resp. `152` from `p`, and `T_exact = 0` at the far counter.

## 4. Exact results

**Computed exact** (142-prime CRT in `[1997939, 1999993]`, 2973 bits against
the 2954 needed for `60^500`; every residue re-checked, every origin value in
its a priori range `0 <= x < 60^L`, per-word exactness bound `n p^2 < 2^53`
checked with `n = 166` Aho-Corasick states; `Psi` is the minimum true majority
margin over the `L-31` counters; the values are rounded at the shown
precision):

| word | `P` | `P_0` | `Q` | `Psi_0` | `T_exact` | `P[N = 0]` | `P > 1/3` | `Psi_0 > s` | `RES'''` | `R` |
|---|---|---|---|---|---|---|---|---|---|---|
| `B_139` | 0.333930279088679 | 0.240493682408931 | 0.093436596679748 | +0.047057085729183 | 0.000000 | 0.061483142200318 | yes | yes | no | 1.980559144550 |
| `B_151` | 0.306209681913897 | 0.215483337656947 | 0.090726344256950 | +0.024756993399997 | 0.000000 | 0.055089150609911 | no | no | no | 2.165875636614 |

**What the exact values decide.**

* *No `RES'''` member.* Both words have the far singleton `G`, so
  `T_exact = 0` and `Psi = Psi_0` ((I-RES8) Lemma 3.1, with Theorem 3.2 at its
  `RES'` scope for the `RES'''` characterisation; repair R-O5QB-4).
  `B_139` has `Psi_0 > s`, hence `2L Psi_0^2 > ln 2` and it is in `RED_exact`
  ((I-RES8) Theorem 2.1); `B_151` has `P <= 1/3`, so (I-GATE) covers it.
* *The `Q` bound at the gate, exactly.* `B_139` is above the gate and has
  `Q = 0.093437... < (7/30 - S_HI)/2 < (7/30 - s)/2` and
  `Psi_0 > S_HI > s` (`S_HI` the upper bracket of `s(500)`), so Proposition
  2.4 is realised exactly at this word: a `Q` below the box's lower end while
  `Psi_0` is above the margin line, with `P > 1/3`.
* *The margin line below the gate.* `B_151` has `P < 1/3` and
  `Psi_0 < S_LO < s`: the ungated inequality `Psi_0 > s` is false there, so
  the gate is essential on the far-singleton class (the `L = 400` record has
  the same phenomenon at `W_lo`, (I-FS)).
* *The L-trend at the gate (the exact value and the imported audited one).*
  The above-gate frontier word has `Psi_0 - s = +0.018462` at `L = 400`
  (imported audited `F1_140`: `P = 0.335229`, `Psi_0 = +0.047897`,
  `s = 0.029435`) and `+0.020729` at `L = 500` (exact `B_139`). The `L = 500`
  point is the first O5 frontier exact value at a length other than `400`.
* *The no-hit masses.* `0.061483` and `0.055089`, both far above the floor
  `z_0(500) = (1/20)(59/60)^499` and both below `z_need(500) = 0.126275...`,
  consistent with (I-RES12) Theorem 2.3 on `RES'''`.

## 5. Screen at `L = 600`, `800` (computed float, evidence only)

The float trace of the same shape `A C A^b G T^t` (the exact trace identity of
(I-TRA) evaluated in float64 probabilities; no proof line uses it; the exact
rows shown - `F1_140` at `L = 400` and `B_139` at `L = 500` - are exact, the
`L = 600` and `800` rows are float only) gives at the gate bracket:

*Repair note (2026-12-21, independent audit R-O5QB-3).* The earlier
parenthetical named `W_hi` as the `L = 400` exact row and `B_151` as an
`L = 500` row; the exact rows of the table are `F1_140` and `B_139`.

| `L` | word | `P` | `Q` | `Psi_0` | `s` | `Psi_0 - s` | class |
|---|---|---|---|---|---|---|---|
| 400 | `F1_140` | 0.335229 | 0.093666 | +0.047897 | 0.029435 | +0.018462 | imported audited |
| 500 | `B_139` | 0.333930 | 0.093437 | +0.047057 | 0.026328 | +0.020729 | computed exact |
| 600 | `A C A^137 G T^461` | 0.335040 | 0.093410 | +0.048220 | 0.024034 | +0.024187 | computed float |
| 800 | `A C A^134 G T^665` | 0.334851 | 0.093154 | +0.048544 | 0.020814 | +0.027730 | computed float |

On this family `Q` at the gate stays near `0.0934` while `s` decreases, so the
margin grows with `L`; the screen is consistent with the far-singleton
statement and gives no counterexample, but it is not a proof (the `L = 600`
and `800` rows are not exact).

## 6. What is not proved

* `Q <= (7/30 - s)/2` or any `Q` upper bound below `(P - 1/10 - s)/2` on
  `{P > 1/3} cap RES'`; `Psi_0 > s` on the far-singleton subclass.
* `Psi > s` on `{1/3 < P <= c+s} cap RES'`; `RES'''` emptiness `(DICH)`.
* A joint-law lower bound on `P[N = 0] + P[N >= 2, O_0^c]` beyond the no-hit
  floor: by (I-RES11) Theorem 2.1 it is exactly `1 - p_loc - Q`, so it is the
  same statement.
* Slice `(P-sound)` on `RES''` beyond the certified classes; `(P-complete)`
  on `U \ E_16`; `B > L`; composition into `X10'`.
* Any general lower bound or milestone completion.

## 7. Failed approaches

None is retried here; each is recorded so a later packet does not repeat it.

* *The structural cap* `Q <= sum_{d != 0} min(r_d, 1/60)` (recorded in
  [x10-o5-fs-506.md](x10-o5-fs-506.md) Section 7, values `0.87`-`2.27`
  against the needed `0.102`, repair R-O5F-3). Far too weak.
* *Closing from the run structure:* at a far counter the res9 condition is
  exactly `Psi_0 <= s` ((I-FS) Lemma 2.2), so it adds nothing.
* *Closing from the no-hit route:* it proves the target only where
  `P[N = 0] >= z_need`, disjoint from `RES'''` ((I-F2) Lemma 2.3,
  (I-RES12) Theorem 2.3).
* *Closing from the recorded box:* the res14 tuple satisfies every recorded
  inequality with `Psi_0 = -1/20 < s` ((I-F2) Theorem 2.6), and this note adds
  that the box forces `Q` **above** the target's end, not below it.
* *The union-bound floors:* the tree improvement adds `0.006` at best
  (res13), while the best floor `p_loc - Sigma0 + Tree` on the res14 family is
  `+0.166534`, about `0.065` below the gate threshold
  `(1/3 + 1/10 + s)/2 >= 0.231`; the gap is an order of magnitude larger than
  the correction.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o5_qbound.py` (standard library plus
`numpy`; the exact read-law, Aho-Corasick, modular-trace, `F_J` and CRT
machinery of the merged O5 verifier
[verify_506_x10_o5_fs.py](verify_506_x10_o5_fs.py) is imported, as the far2
verifier does; exact `Fraction`/integer arithmetic in every exact decision;
float64 only as an exact integer carrier in the modular matrix products under
the per-word `n p^2 < 2^53` bound checked in `[C]`; rigorous atanh-series
brackets for every logarithm and `isqrt` brackets for every square root; no
randomness):

* `[0]` constants at `L = 500`: `p_loc` two ways, `ln 2` brackets, the `s(500)`
  brackets, `c`, `z_need` brackets, and the exact identity
  `1 - p_loc - z_need = (7/30 - s)/2` at both brackets of `s`;
* `[A]` exact toys against exhaustive enumeration of the literal read law at
  four short words (trace == brute force `P_d`, `Psi_0 = P - 2Q - 1/10`, the
  target equivalence, the far-singleton reduction, the implication of
  Proposition 2.4), and the exact algebra of the `Q` window on a rational
  grid (the `Psi_0 <= s` direction, the width, the collapse at `P = 1/3`);
* `[F]` the `F_J` thresholds `M(15,15) = 169`, `M(15,0) = M(0,15) = 292`;
* `[B]` the structural `RES'` facts of both family words (SING, `c*`,
  primitivity, outside `H^(16)`, exact cyclic runs, exact `R > 3/8`, `ARC`,
  `SPLITF'`, `SPLITCLEAN'`);
* `[C]` the exact located masses by CRT: 142 primes in `[1997939, 1999993]`
  (range, primality, distinctness, product above `60^500` and exactly 2973
  bits asserted), the checked exactness bound per word, every residue re-checked,
  every origin in its a priori range, `P[N=0] + P[N=1] <= 1`, exact `P`,
  `P_0`, `Psi_0`, every margin, `T_exact`, `Psi = Psi_0 + 2 T_exact` and the
  far-singleton identity;
* `[D]` the exact decisions: no `RES'''` member; `B_139` above the gate with
  `Q < (7/30 - s)/2` and `Psi_0 > s`; `B_151` below the gate and below the
  margin line;
* `[E]` the note table and the O5 gap-map paragraph, pinned by exact parsing of
  the cells (a cell is compared with the exact value at its printed
  precision, never by substring), with real semantic mutations shown to be
  caught (a row label, both decision columns, a one-digit `P`, the gap-map
  `OPEN` label and a gap-map decimal).

Peak memory is measured under the `1.5 GB` limit (the `L`-fold matrix products
per word; two residue workers at most, `O5_QB_JOBS <= 2`). The residue pass is
the cost: `142` primes x `2` words; on this host a prime-word takes about
`2`-`4` s, i.e. about `10`-`19` minutes single-process and about half that
with two workers. On this shared host long runs are killed from outside (the
cgroup OOM counter does not move); the delivered pass was obtained in chunks
with the documented resumable cache `O5_QB_CACHE` / `O5_QB_CHUNK`, which
changes no decision.

## 9. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O5 in
[m2-gap-map-506.md](m2-gap-map-506.md). The O5 label is unchanged (OPEN).

## 10. Honesty

**Proved here (from the definitions and the labelled audited imports):**
Lemma 2.1 (the `Q` form), Lemma 2.2 (the direction of the box's `Q` line and
the window), Lemma 2.3 (the gate collapse), Proposition 2.4 (a sufficient `Q`
bound).

**Computed exact (finite instances):** the two `L = 500` words of Definition
3.1: all `L` origin masses by CRT, `P`, `P_0`, `Q`, `Psi_0`, `Psi`, `T_exact`,
`P[N = 0]`, `R`, the `RES'` structural facts and the `RED_exact`/`RES'''`
decisions; the `F_J` thresholds.

**Computed float (evidence only):** the `L = 600` and `L = 800` screen rows of
Section 5; no proof line uses them.

**Imported audited:** the Section 1 table at its scopes, and the `L = 400`
row of the Section 5 trend table (`F1_140`).

**Open:** the `Q` bound, `Psi_0 > s` on the far-singleton subclass, `Psi > s`
on the band, `RES'''` emptiness, `(P-sound)` on the rest of `RES''`,
`(P-complete)` on `U \ E_16`, `B > L`, composition into `X10'`. No general
lower bound is claimed and no milestone is completed. O5 stays **OPEN**.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5 at the gate: prove `Q <= (7/30 - s)/2` at `P = 1/3` (e.g.
  `Q <= 1/10`) by a new joint-law lower bound on
  `P[N = 0] + P[N >= 2, O_0^c]`, or extend the exact frontier search to a
  larger exact range if that is the shorter route; otherwise state exactly
  what is proved and what remains.
- **Result.** Goal 1 not closed. Proved: the `Q` form, the direction of the
  box's `Q` line (`Psi_0 <= s` gives `Q >= (P - 1/10 - s)/2`, so the far2
  window's second inequality is the target, not a consequence - a dated
  correction), the gate collapse (no `RES'''` member at `P = 1/3`) and the
  sufficient bound (`Q <= (7/30 - s)/2` at `P > 1/3` implies `Psi_0 > s`;
  `Q <= 1/10` suffices). Goal 2: the exact frontier is extended from
  `L = 400` to `L = 500`; two far-singleton `RES'` words are computed exactly
  by CRT over a fresh 142-prime set in `[1997939, 1999993]`; `B_139` is
  above the gate with `P = 0.333930`, `P_0 = 0.240494`, `Q = 0.093437`,
  `Psi_0 = +0.047057 > s`, and `B_151` is below the gate with
  `Psi_0 = +0.024757 < s`; no `RES'''` member. The margin at the gate grows
  with `L` (`+0.018462` at `400` exact-audited, `+0.020729` at `500` exact,
  `+0.024187` / `+0.027730` at `600` / `800` float evidence).
- **Epistemic class.** Analytical research note with exact finite
  verification: four proved reductions from audited imports, exact values on
  explicit words at a new length, a labelled float screen; unaudited, not
  Lean-checked, no milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the Section 1 imports at their scopes.
- **Evidence.** Sections 2-5; `verify_506_x10_o5_qbound.py` (blocks
  `[0]`-`[E]`, exact rational arithmetic in every exact decision, check count
  and `OK` printed).
- **Failed approaches.** Section 7: the structural cap; the run structure
  (saturated); the no-hit route (disjoint from `RES'''`); the recorded box
  (satisfiable, and it forces `Q` above the target's end); the union-bound
  floors (short of the threshold).
- **Recommended next packet.** A genuinely new joint-law input for `Q` on
  the band, e.g. a lower bound on `P[N = 0] + P[N >= 2, O_0^c]` beyond the
  no-hit floor, or a `P_0` lower bound above `(P + 1/10 + s)/2` that does not
  go through the union bound; the far-singleton frontier now has an exact
  data point at `L = 500` and the screen says the gate margin grows with `L`,
  so a counterexample search should look for shapes where `Q` at the gate
  exceeds `(7/30 - s)/2`, not where `P` is near `1/3` alone.
- **Branch and commit.** `research/506-s50-o5qbound-20261221`, based on
  `origin/optimal-noisy` (`671d7f2d`); signed commits per `AGENTS.md`, pushed
  to `origin` by the ssh URL.
