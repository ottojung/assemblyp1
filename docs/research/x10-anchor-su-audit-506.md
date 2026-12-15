# Independent audit of the anchor-su packet: position-count concentration, the `S_U` threshold step, the shift-mass reduction and the route-4 values (#506 milestone 2, exactly `eps = 1/20`, slice `B = L`, `L >= 400`)

Status: **independent audit research note, PASS / PASS with repair per item;
four repairs applied on this branch (three in
[x10-anchor-su-506.md](x10-anchor-su-506.md), one in the O4 progress entry of
[m2-gap-map-506.md](m2-gap-map-506.md)); no closure is claimed and no general
lower bound is proved; not Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-anchorsuaudit-20261215`,
based on `origin/research/506-s50-anchorsu-20261215` (commit `993fd402`).
The object of the audit is the packet [x10-anchor-su-506.md](x10-anchor-su-506.md)
and its exact verifier [verify_506_x10_anchor_su.py](verify_506_x10_anchor_su.py)
(commit `993fd402`), together with the `S_U` use in the merged anchor-off note
[x10-anchor-off-506.md](x10-anchor-off-506.md) (audited and re-audited in
[x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md) and
[x10-anchor-off-reaudit-506.md](x10-anchor-off-reaudit-506.md)). Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
Lean, no manuscript or slide change. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2).

Companion exact checker:
[verify_506_x10_anchor_su_audit.py](verify_506_x10_anchor_su_audit.py)
(written for this audit; standard library and `fractions.Fraction` only;
rational series log bounds with an explicit remainder; all decisions exact;
no randomness; 67 recorded checks).

Labels: **proved** (my own argument below), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a statement of another note at its audited scope), **open**,
**repaired** (a repair applied on this branch).

## 0. Verdicts

| Item | Claim re-checked | Verdict |
|---|---|---|
| 1 | Theorem 2.1 (`X <= L/16`, `Var(X) <= E[X]`, Bernstein) and Corollaries 2.2--2.3, including the reads-counted-correctly and no-partial-period points, the two exponents, and the `S_U` closure against the anchor-off use | **PASS with repair** (R-1: the written variance proof asserts an independence that is false under the literal read law; the theorem is true and is re-proved here from the start-conditioned law) |
| 2 | `R = sum_{d != 0} r_d`; `P[located at d] <= r_d`; the vote identity inside a hit span | **PASS with repair** (R-2: Lemma 3.4 uses a hit origin `i` without defining it) |
| 3 | the exact route-4 values `2/89, 44/1775, 959/35348, 2963/100427` at `L = 17..20` | **PASS** (recomputed by an independent implementation, with the `P[C]` fractions) |
| 4 | `{S in SING \ H^(16) : R(S) > 1/4}` not closed, no new truth decoded, gap-map entry claims no more | **PASS with repair** (R-3: the note records `39` checks where its verifier prints `46`; R-4: the gap-map parenthetical repeated the false independence) |

The four repairs are listed in Section 6.

## 1. Setting, scope and what is not re-audited

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and a read has
law

```
q_S(y) = (1/L) sum_{r in Z_L} prod_{i in Z_L} K(S_{i+r}, y_i),
```

i.e. the start `x` is uniform over `Z_L` and, **given `x`**, every position is
substituted independently. This mixture form is the literal read law and it
is the object of Section 2: the letters of one read are **not** independent
across positions unconditionally (they are independent only given `x`).

`ANCHOR` is Definition 2.1 of [x10-anchor-506.md](x10-anchor-506.md): step 2
forms `Ahat = {w : w contains c, count(w) >= n/4}` with `count(w)` the number
of `(read, cyclic position)` pairs whose 16-window is `w`, and step 3 abstains
unless the offset map of `Ahat` is a bijection.

Re-audited: the four claims of the packet prompt. Not re-audited: the
imported `ANCHOR` theorems of [x10-anchor-506.md](x10-anchor-506.md) and their
audit, chain rigidity and the selector composition. The exact values `R`,
means and counts are recomputed where they are premises of a claim.

## 2. Item 1: Theorem 2.1, Corollaries 2.2--2.3, and the `S_U` closure

### 2.1 The read law: what the written proof gets wrong

The packet's variance proof reasons termwise: for two windows at cyclic
distance `h in [16, L-16]` it says that "the read letters are independent
across positions, so `I_q` and `I_q'` are independent and the term is
`p_q p_q'`". The sentence is false for the literal mixture law. With
`f_x(q) = P[I_q | start x]` and `p_q = (1/L) sum_x f_x(q)`,

```
P[I_q and I_q'] = (1/L) sum_x f_x(q) f_x(q')
              != (1/L^2) (sum_x f_x(q)) (sum_x f_x(q')) = p_q p_q'
```

in general. Exact counterexample (checker `[B]`): `S = ACGTACGT`, `w = AC`,
disjoint positions `q = 0`, `q' = 4`:

```
P[I_0 and I_4] = 879667/4320000 = 0.203626...,
p_0 p_4        = 73441/1440000 = 0.051000... .
```

The joint is about four times the product, so the termwise inequality
`E[X^2] <= E[X] + (sum_q p_q)^2` of the packet is not justified as written.
The packet's toy check `[C]` (a full literal read law at `L = 8`) verifies the
conclusion `Var <= E`, not the disputed step, so it cannot detect this.

### 2.2 My re-proof of Theorem 2.1

**Theorem 2.1 (re-proved).** *Let `L >= 32`, `S` a circular word of length
`L`, `w` a 16-mer with no partial period, and `Y` one read of `S`. Let
`X = #{q in Z_L : Y[q..q+15] = w}` (cyclic windows). Then `X <= floor(L/16)`
and `Var(X) <= E[X]`.*

*Proof.* Write `I_q = 1[Y[q..q+15] = w]`.

*Packing.* An occurrence at `q` and one at `q + h` with `h in [1,15]` force
`w[s] = w[s+h]` for `s in [0,15-h]`, a partial period. Hence the occurrence
positions are pairwise at cyclic distance at least `16`, and going around the
cycle of length `L` gives `X <= floor(L/16)`.

*Variance.* Condition on the start `x`. Given `x`, the read is
`Y[u] = subst(S[x+u])` with independent substitutions, so the letters are
independent and `f_x(q) = P[I_q | x] = prod_s K(S[x+q+s], w[s])
= phi(x+q)` with `phi(u) = prod_s K(S[u+s], w[s])`. For `q != q'` at cyclic
distance `h in [1,15]` the windows overlap and `P[I_q and I_q' | x] = 0`; for
`h in [16, L-16]` they are disjoint sets of read positions and
`P[I_q and I_q' | x] = f_x(q) f_x(q')`. Hence

```
E[X^2 | x] = sum_q f_x(q) + sum_{q != q', dist in [16, L-16]} f_x(q) f_x(q')
          <= E[X | x] + E[X | x]^2,
```

i.e. `Var(X | x) <= E[X | x]`. And `E[X | x] = sum_q phi(x+q) = sum_u phi(u)`
is **independent of `x`**, because `q` runs over all of `Z_L`. Therefore
`Var(E[X | x]) = 0` and

```
Var(X) = E[Var(X | x)] + Var(E[X | x]) = E[Var(X | x)] <= E[E[X | x]] = E[X].
```

*Bernstein.* Over `n` iid reads, `count(w) = sum_t X_t` with the `X_t`
independent, `Var(X_t) <= E[X] =: mu` and `X_t <= L/16 =: M`; Bernstein for
the independent centred bounded variables gives, for `0 < delta < mu`,

```
P[count(w) <= n(mu - delta)] <= exp(-n delta^2 / 2 / (mu + M delta/3)).
```

`[]`

The `n`-read sum is a sum of independent variables (the reads are iid), but
each `X_t` is a position count, not a Bernoulli variable; the Bernstein step
uses only the two moments and the range bound, which is what the packet's
phrase "through the read-level decomposition" records. The no-partial-period
hypothesis is used exactly in the overlapping case; both words below have it
(`w[0] = C` and no other letter is `C`).

Verified finite (checker `[B]`): the literal read law over all binary truths
at `L = 4` and all `w` with no partial period gives `Var <= E` and
`X <= floor(L/k)`; the start-conditioned decomposition, exhaustively over
binary truths at `L = 5, 6`; and `Var > E` for a word with a partial period
(`S = AAAA`, `w = CC`), so the hypothesis is not cosmetic.

### 2.3 The two exponents

With `mu = E[X]`, `delta = mu - 1/4`, `M = L/16` and `n = 4L(u+2)`, the
Bernstein exponent is `(u+2)` times

```
E_per = (4L delta^2/2) / (mu + M delta/3).
```

Exact values (checker `[A]`, my own window enumeration):

* `S_U`: `mu = 103408286333690108081/368640000000000000000 = 0.280512929...`,
  `E_per = 126523945444679653481086563109461502561 /
  52723527189882895391784960000000000000 = 2.399762538439...`, a correct
  truncation of which is the recorded `2.399762538`.
* `L = 600` witness `A^300 C G A^298`, `w = C A^15`:
  `mu = 1248931555845572395241/276480000000000000000 = 4.517258231...`,
  `E_per = 1391955307306750190703710295103601919448081 /
  3685611111302068378157606400000000000000 = 377.672864898...`, a correct
  truncation of which is the recorded `377.6728648`.

Both `E_per >= 7/10`, and `ln 2 < 7/10` by my own rational series bound
(`ln 2 = sum_k 1/(k 2^k)` with remainder `<= 2^-N/(N+1)`), hence
`exp(-(u+2) E_per) <= 2^{-(u+2)}`. The truth-window term is also exact:
`P[count(W_0) < n/4] <= exp(-n D(1/4||q16))` with
`D(1/4||q16) >= 7/100` (checker `[A]`, rational `ln` bounds), and
`n * 7/100 >= (u+2) ln 2` at `L = 2000`, `u >= 3` is immediate. Together with
the two words' membership this gives the packet's `2^{-(u+1)}`.

### 2.4 Does this close the `S_U` step as used in the merged anchor-off note?

The anchor-off note's `S_U` paragraph needs: `C A^15 = W_0` is in `Ahat`
except with probability `2^{-(u+2)}`, and `C G A^14` is in `Ahat` except with
probability `2^{-(u+2)}`, at `n = 4L(u+2)`, where `Ahat` is the `n/4`
threshold set; these two give the non-injective offset map and abstention
except with probability `2^{-(u+1)}`. The re-audit
[x10-anchor-off-reaudit-506.md](x10-anchor-off-reaudit-506.md) Section 5.2
records that the second membership was open, and
[x10-anchor-off-506.md](x10-anchor-off-506.md) Section 4 says "this note does
not prove that `C G A^14` is in `Ahat`". Corollary 2.2 (with the repaired
proof) proves exactly `P[count(C G A^14) < n/4] <= 2^{-(u+2)}` at the same
`n = 4L(u+2)`, with the same threshold `n/4` and the same budget
`2^{-(u+2)}` (checker `[E]` checks the text of both notes). The closure is
therefore real, not a change of parameters. Verdict for item 1: **PASS with
repair** (R-1).

## 3. Item 2: the shift profile, the located mass and the vote

### 3.1 `R = sum_{d != 0} r_d` (Lemma 3.2)

For fixed `j`, `d -> p-j-d` is a bijection of `Z_L`, so `W_j^(d)` runs over all
`L` cyclic windows of `S` exactly once and
`sum_d K(W_j^(d), W_j) = mean_S(W_j)`. The `d = 0` term is
`K(W_j,W_j) = q16`, so summing over `j` gives
`sum_{d != 0} r_d = sum_j (mean_S(W_j) - q16) = R(S)`. Correct. Verified
exactly for `S_U`, the `L = 600` witness, `A^399 C` and `A^16 C` (checker
`[C]`), against the packet's recorded `R` values.

### 3.2 `P[located at d] <= r_d` (Lemma 3.3)

A read located at `d` has a hit at some offset `j`; a hit at `(j,t)` requires
the read window at `t` to equal `W_j` while the truth window there is
`W_j^(d)` (because `t+j = i0 - d`), which has probability
`K(W_j^(d), W_j)`. The union bound over `j` gives `P[located at d] <= r_d`,
and Lemma 3.2 gives `E[M] <= n R`. Correct. Verified finite on the toy
`S = AAAAC`, `k = 3`, over the full literal read law (checker `[C]`).

### 3.3 Votes inside a hit span (Lemma 3.4)

With the hit origin `i = t+j = i0 - d` (this is `i`; see R-2), a hit at `j`
gives `Y[i+u] = S[p+u]` for `u in [-j, 15-j]`: `Y[i+u] = W_j[u+j] =
S[p-j+u+j]`. The hit set is an interval `[a,b]` because a hit at `j` and `j'`
forces the match on `[-max, 15-min]`, which contains `[-j'', 15-j'']` for every
intermediate `j''`. Hence the union of the spans is `[-b, 15-a]`, and on it
the vote `Y[i+r]` (the anchor-off convention) equals `S[p+r]`. Outside it,
`Y[i+r]` carries the truth letter `S[p-d+r]`, substituted with probability
`1/20`. Correct. Verified finite on the toy above, over every located read and
every span entry (checker `[C]`).

### 3.4 The vote-margin display

The display `E[G_r] - E[V_r] >= E[C] - 9n/80 - (19/20) sum_{d in bad(r)} E[M_d]`
is correct, with the intermediate steps now written in the note (R-2 leaves
the display unchanged): `E[G] >= E[C] - n/20`, `E[V] <= sum_bad E[M_d] + n/20`,
and `sum_bad E[M_d] <= E[M] <= n(1-p_loc) <= n/4` splits the bad mass into
`(19/20)` of itself plus at most `n/80`. The resulting margin
`2 p_loc - 1 - R - 1/10`, positive for `R < 0.440443...`, is exactly the
anchor-off margin. Verdict for item 2: **PASS with repair** (R-2).

## 4. Item 3: the route-4 values

My own implementation (checker `[D]`; ternary DFS over `(Q,B)` with bitmask
windows, `Fractions`, no code shared with the packet's verifier) computes for
`S = A^{L-1}C`, `p = L-1`, conditioning on `C = {located at p}`:

| `L` | `P[C]` | `max_r P[corrupt at r | C]` |
|---|---|---|
| 17 | `25671285807518283923609/39321600000000000000000` | `2/89` |
| 18 | `20479340363301102905351/31457280000000000000000` | `44/1775` |
| 19 | `2548956771697068258796997/3932160000000000000000000` | `959/35348` |
| 20 | `202771140882488437046898509/314572800000000000000000000` | `2963/100427` |

All four maxima equal the packet's values (including `L = 20`, which the
packet's verifier only computes with `--full`), all four `P[C]` fractions
equal the packet's table, and all maxima are below `1/20`
(`2/89 < 1/20` etc. are exact integer comparisons). The values increase with
`L`. The inequality remains open: no proof and no counterexample. Verdict for
item 3: **PASS**.

## 5. Item 4: closure and overclaim check

The packet's claims are "No new truth is decoded and (a) is not closed"
(Section 0), "The route does not close (a)" (Section 0), and the honesty
section lists the universal `(P-sound)` on `SING \ H^(16)` as open. The
gap-map O4 entry says "(a) is not closed" and the O5 entry says "(b) is
closed" while the full slice `(P-sound)` stays OPEN. No affirmative closure of
(a) is claimed, and no new truth is decoded in the note. This is consistent
with the packet's own statement and with the earlier re-audit (the set is
nonempty: `S_U`, the `L = 600` witness and `A^399 C` have exact `R > 1/4`).

Two residual text errors were found and repaired:

* the note's recorded check count `39` in three places, while its verifier
  prints `46` (the gap map already said `46`);
* the gap map's parenthetical "(overlapping occurrences impossible, disjoint
  ones independent)", which repeated the false independence repaired in R-1.

Verdict for item 4: **PASS with repair** (R-3, R-4).

## 6. Repairs applied on this branch

| Repair | Location | Change |
|---|---|---|
| R-1 | [x10-anchor-su-506.md](x10-anchor-su-506.md) Theorem 2.1 proof | replaced the false unconditional independence by the start-conditioned argument of Section 2.2, with the exact identity `E[X|x] = sum_u phi(u)`; the statement is unchanged |
| R-2 | [x10-anchor-su-506.md](x10-anchor-su-506.md) Lemma 3.4 | defined the hit origin `i = t+j = i0 - d`, made the vote convention `Y[i+r]` explicit, and wrote the intermediate steps of the vote-margin display |
| R-3 | [x10-anchor-su-506.md](x10-anchor-su-506.md), three places | check count `39` -> `46` |
| R-4 | [m2-gap-map-506.md](m2-gap-map-506.md) O4 progress entry | "disjoint ones independent" -> "disjoint windows are independent only given the read start" |

No other sentence was found that relies on an unproved or refuted form.

## 7. Finite checker

`python3 docs/research/verify_506_x10_anchor_su_audit.py` (exact
`Fraction`/integer arithmetic, rational series log bounds with an explicit
remainder, no floating point in any decision, no randomness; 67 recorded
checks, about 15 seconds):

* `[A]` `q16`; `ln 2 < 7/10` by the series `sum 1/(k 2^k)`; the exact means
  and Bernstein exponents of `S_U` and the `L = 600` witness, their recorded
  fractions, the decimal truncations, and `D(1/4||q16) >= 7/100`.
* `[B]` no-partial-period words; the exhaustive literal read law at `L = 4`;
  the start-conditioned decomposition at `L = 5, 6`; the exact dependence
  counterexample; the constancy of `E[X|x]`; `Var > E` without the
  hypothesis.
* `[C]` the exact `R` values and `R = sum_{d != 0} r_d`; the toy located mass
  `<= r_d`; the vote identity inside hit spans.
* `[D]` the route-4 `P[C]` and maxima at `L = 17..20`.
* `[E]` the `S_U` closure against the anchor-off use (`n`, threshold,
  budget).
* `[F]` text checks of the repaired note and gap-map entry.

## 8. Honesty

**Proved here (my own arguments).** Section 2.2 (the re-proof of Theorem
2.1), Section 2.4 (the closure is at the same parameters), Sections 3.1--3.3
(the three lemmas re-proved), Section 3.4 (the display derivation).

**Verified finite (exact, bounded; evidence only for the displayed
instances).** The exact means, exponents, `R` values, route-4 values and the
toy read laws of the checker `[A]`--`[D]`.

**Imported audited.** The packet's Section 1 imports at their scopes (the
`ANCHOR` definition and theorems, the anchor-off lemmas and `R` values,
Definition P/V).

**Open.** The conditional `19/20` inequality; the universal `(P-sound)` on
`SING \ H^(16)`; any bound on the bad-vote shift mass beyond
`R < 0.440443...`; `(P-complete)` on `U \ E_16`; `B > L`; the selector
composition. No general lower bound is claimed and no milestone is
completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`: is the
  anchor-su packet correct in (1) Theorem 2.1 and Corollaries 2.2--2.3,
  including the literal read law, the no-partial-period hypothesis, both
  exponents and the `S_U` closure at the anchor-off parameters; (2) the shift
  profile, the located mass and the vote identity; (3) the route-4 values;
  (4) its closure claims?
- **Result.** Item 1 PASS with repair: the theorem and both corollaries are
  correct, but the written variance proof asserts an independence that fails
  under the uniform-start mixture (exact counterexample); re-proved by
  conditioning on the start, using that `E[X|x]` does not depend on `x`.
  Both exponents are exact, and the `S_U` step is closed at the same `n`,
  threshold and budget as the anchor-off use. Item 2 PASS with repair: the
  three lemmas are correct; Lemma 3.4's hit origin is now defined and the
  vote-margin display's intermediate steps are written. Item 3 PASS: the
  four route-4 values and `P[C]` fractions are reproduced independently. Item
  4 PASS with repair: no closure of (a) is claimed, but the recorded check
  count was `39` for `46` and the gap map repeated the false independence.
- **Epistemic class.** Independent audit (exact mathematics + exact finite
  verification); no Lean, no milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`;
  `L >= 400` for slice statements; Definition P/V; the packet's imports at
  their audited scopes.
- **Evidence.** Sections 2--5; `verify_506_x10_anchor_su_audit.py` (67 exact
  checks).
- **Failed approaches.** Checking the packet's toy `[C]` as evidence for the
  independence step (it only checks the conclusion); checking disjoint-window
  independence at a single pair (the mixture correlation changes sign: it is
  below the product for `ACGTACGT`, lag 2, and above for lag 4, so the
  termwise inequality is not valid either way).
- **Recommended next packet.** The conditional `19/20` inequality at larger
  exact `L`, or the joint law of the hit interval and the shift; the
  `(P-complete)` decoder on `U \ E_16`.
- **Branch and commit.** `research/506-s50-anchorsuaudit-20261215`, based on
  `origin/research/506-s50-anchorsu-20261215` (`993fd402`); signed commits
  per `AGENTS.md`, pushed to `origin` by the ssh URL.
