# Off-home `ANCHOR` at `B = L`: position-count concentration on `S_U`, the exact shift-mass reduction of the vote, and exact small-`L` values for the conditional `19/20` inequality (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1, plus exact finite verification; no general lower bound is
claimed, no milestone completion is claimed, and it is not Lean-checked.**

Session 50, 2026-12-15, branch `research/506-s50-anchorsu-20261215`, based on
`origin/research/506-s50-anchoroffreaudit-20261215` with `origin/optimal-noisy`
merged in. This packet takes up the three open items named by the re-audit
[x10-anchor-off-reaudit-506.md](x10-anchor-off-reaudit-506.md) of the
anchor-off packet [x10-anchor-off-506.md](x10-anchor-off-506.md) (audited with
repairs R-AO1--R-AO5 in [x10-anchor-off-audit-506.md](x10-anchor-off-audit-506.md)):

* (a) the set `{S in SING \ H^(16) : R(S) > 1/4}` where `ANCHOR` has no
  `(P-sound)` bound;
* (b) the `S_U` second-word threshold step, where only the `L = 600` witness
  was proved;
* (c) the conditional `19/20` inequality of the vote lemma.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No merged note is edited except the gap-map progress entries of
Section 6. No Lean, no manuscript or slide change.

Companion exact verifier:
[verify_506_x10_anchor_su.py](verify_506_x10_anchor_su.py) (standard library
and `fractions.Fraction` only; rational `atanh` log bounds with an explicit
remainder; no randomness; no floating point in any decision; 46 exact checks
plus the note-text checks).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named note with an
independent audit PASS at that scope), **verified finite** (exact bounded
computation; evidence only for the displayed instances), **open**,
**conjecture** (labelled; none is used).

## 0. Result

* **Theorem 2.1 (position-count concentration; proved here).** For a
  16-mer `w` with no partial period (no `h in [1,15]` with `w[s] = w[s+h]`
  for every `s`), the number `X` of positions of one read whose 16-window
  equals `w` satisfies `X <= L/16` and `Var(X) <= E[X]`. Bernstein then gives,
  for `n` reads and `delta = E[X] - 1/4 > 0`,
  `P[count(w) <= n/4] <= exp(-n delta^2/2 / (E[X] + (L/16) delta/3))`.
  This is a concentration argument for the *position count* through the
  read-level decomposition, not a Bernoulli exponent for a position count.
* **Corollary 2.2 (`S_U`; proved here).** For `S_U` (`L = 2000`) and
  `w = C G A^14`: `E[X] = 103408286333690108081/368640000000000000000 =
  0.280512929...`, and at `n = 4L(u+2)` the Bernstein exponent is
  `(u+2) * 2.399762538... >= (u+2) ln 2`. Hence `count(C G A^14) >= n/4`
  except with probability `2^{-(u+2)}`, and together with the truth window
  `C A^15 = W_0` the chain check of `ANCHOR` fails and `ANCHOR` abstains
  except with probability `2^{-(u+1)}`. This closes item (b) on `S_U`.
* **Corollary 2.3 (`L = 600` witness; proved here).** The same theorem for
  `w = C A^15` on `A^300 C G A^298` gives the exponent
  `(u+2) * 377.6728648...`, reproducing the known chain clash with an
  elementary proof.
* **Section 3 (shift mass; partial).** Exact: `R(S) = sum_{d != 0} r_d` with
  `r_d = sum_j K(W_j^(d), W_j)`, and `P[located at d] <= r_d`. The per-counter
  vote identity inside a hit span is exact. The route does **not** close (a):
  the remaining object is the joint law of the hit interval and the shift,
  which is not bounded here.
* **Section 4 (route 4; open, exact small cases).** For `S = A^{L-1} C` the
  exact values of `max_r P[corrupt at r | C]` at `L = 17,18,19,20` are
  `2/89, 44/1775, 959/35348, 2963/100427`, all below `1/20`. No
  counterexample is found; the inequality stays **open** (the FKG
  monotonicity that would prove it is false, imported audit R-AO1).
* **Route 3** (a separate decoder for `U cap (H^(16))^c`) is the O4 decoder
  gap; this packet proves nothing towards it and makes no claim.

No new truth is decoded and (a) is not closed. What is new is that one of the
three named open items (b) is now proved, and the two remaining ones are
reduced to exact statements with exact data.

## 1. Setting and imports

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P and
Definition V are as in [composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). At the slice `B = L` every truth has
`h = L`, so `C_506(L) = H_10(L)` is the set of primitive length-`L` words
[I-SPEC], and a read has law
`q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)`: the start is uniform and every
position is substituted independently.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-ANCHOR-DEF) | `ANCHOR`, Definition 2.1 (steps 1--5) | [x10-anchor-506.md](x10-anchor-506.md) Section 2 | imported audited (definition) |
| (I-ANCHOR-M) | `|mhat_a - m_a| < 1/2` for all `a` w.p. `>= 1 - 2^{-(u+1)}`, `n >= 4L(u+2)` | [x10-anchor-506.md](x10-anchor-506.md) Lemma 3.4 | imported audited |
| (I-ANCHOR-C) | `ANCHOR` `(P-complete)` on `H_SING16`, `L >= 400` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A + [audit](x10-anchor-audit-506.md) | imported audited |
| (I-ANCHOR-S) | `ANCHOR` slice `(P-sound)` on `H^(16)`, absolute undisplayed `C_0` | [x10-anchor-506.md](x10-anchor-506.md) Theorem A' | imported audited (constant not displayed) |
| (I-DEF) | `SING`, `H^(16)`, `H_SING16` definitions | [x10-anchor-506.md](x10-anchor-506.md) Section 0 + audit | imported audited |
| (I-AO) | chain rigidity, hit spans, `(P-sound)` for `R <= 1/4`, the `R` values, the FKG failure, the `L = 600` clash | [x10-anchor-off-506.md](x10-anchor-off-506.md) + [audit](x10-anchor-off-audit-506.md) + [re-audit](x10-anchor-off-reaudit-506.md) | imported audited |

No unaudited statement is used as a premise. The re-audit's open items are
the subject, not imports.

**Notation.** For `S in SING`, `c*` is the least letter of multiplicity `1`,
at position `p`; `W_j = S[p-j .. p-j+15]` (`j = 0..15`, cyclic); for a shift
`d in Z_L`, `W_j^(d) = S[p-j-d .. p-j-d+15]`; `q16 = (19/20)^16`. A read `Y`
starts at `x` and `i0 = p - x` is its true alignment. A hit of `Y` is a pair
`(j,t)` with `Y[t..t+15] = W_j`; it is at shift `d = i0 - (t+j)`, and `Y` is
*located at `d`* if it has a hit and every hit has the same `t+j`, equal to
`i0 - d`.

## 2. Route (2): concentration of a 16-mer position count

**Definition 2.0 (partial period).** A word `w` of length 16 has a partial
period `h in [1,15]` if `w[s] = w[s+h]` for every `s in [0,15-h]`. If there
is no such `h`, two overlapping occurrences of `w` are impossible: an
occurrence at `q` and one at `q+h` with `h < 16` would force exactly such a
partial period.

**Theorem 2.1 (position-count concentration; proved here).** *Let `L >= 32`,
`S` a circular word of length `L`, `w` a 16-mer with no partial period, and
`Y` one read of `S`. Let `X = #{q in Z_L : Y[q .. q+15] = w}` (cyclic
windows). Then*

```
X <= floor(L/16),      Var(X) <= E[X].
```

*Consequently, for `n` iid reads, `count(w) = sum_t X_t`, and for every
`delta` with `0 < delta < E[X]`,*

```
P[count(w) <= n (E[X] - delta)]
   <= exp( - n delta^2 / 2 / ( E[X] + (L/16) delta / 3 ) ).
```

*Proof.* Write `I_q = 1[Y[q..q+15] = w]` and `p_q = P[I_q]`, so
`X = sum_q I_q`. Two occurrences at cyclic distance `h in [1,15]` are
impossible by the partial-period argument, so `X <= floor(L/16)`.

For the variance, condition on the start `x` of the read. Given `x`, the
read letters are independent across positions (each position is
substituted independently), and `P[I_q | x] = f_x(q)` with
`f_x(q) = prod_s K(S[x+q+s], w[s]) = phi(x+q)`, where
`phi(u) = prod_s K(S[u+s], w[s])`. For distinct `q, q'` at cyclic distance
`h in [1,15]` (in either direction) the windows overlap and
`P[I_q and I_q' | x] = 0` by the partial-period argument; for `h in
[16, L-16]` the two windows are disjoint sets of read positions, hence
independent given `x`, and the term is `f_x(q) f_x(q')`. Therefore

```
E[X^2 | x] = sum_q f_x(q) + sum_{q != q', dist >= 16} f_x(q) f_x(q')
          <= E[X | x] + E[X | x]^2,
```

i.e. `Var(X | x) <= E[X | x]`. Moreover `E[X | x] = sum_q phi(x+q) =
sum_u phi(u)` does not depend on `x`, because `q` runs over all of `Z_L`;
so `Var(E[X | x]) = 0` and

```
Var(X) = E[Var(X | x)] + Var(E[X | x]) = E[Var(X | x)] <= E[E[X | x]] = E[X].
```

The position indicators are **not** independent unconditionally: under
the uniform-start mixture the read letters are correlated across
positions, and for disjoint windows `P[I_q and I_q']` need not equal
`p_q p_q'` (an exact toy counterexample is in the audit checker). The
bound above uses only conditional independence given the start. (This
uses `L >= 32`, so `[16, L-16]` is nonempty and the remaining overlapping
distances are exactly `[1,15]` in one direction or the other.)

The reads are independent, so over `n` reads `Var(count) <= n E[X]` and
`X_t - E[X] <= L/16`. Bernstein's inequality for the sum of the independent
centred variables gives the display. `[]`

**Remark 2.1a.** No Bernoulli exponent is used for the position count: the
only probabilistic input is the per-read decomposition `X = sum_q I_q` and
the two moments above. The hypothesis is a property of `w` alone; both words
below have it (`[B]`: `w[0]` is a `C` and every other letter is `A` or `G`,
so `h` with `w[0] = w[h]` is impossible).

**Corollary 2.2 (`S_U`; proved here).** *Let `S_U` be `T, C, G` at
`0, 100, 300` and `A` elsewhere (`L = 2000`), `w = C G A^14`, `u >= 3` and
`n = 4L(u+2)`. Then*

```
P[count(w) < n/4] <= 2^{-(u+2)}.
```

*Together with the truth window `C A^15 = W_0`, whose count is at least
`Bin(n, q16)`, the anchor set contains two distinct words with `C` at offset
`0`, the chain check fails, and `ANCHOR` abstains except with probability
`2^{-(u+1)}`.*

*Proof.* Exact: `E[X] = mean_{S_U}(C G A^14) =
103408286333690108081/368640000000000000000 = 0.280512929...` (verifier
[A]/[D]), so `delta = E[X] - 1/4 > 0` and `(L/16) = 125`. The exponent is

```
n delta^2 / 2 / (E[X] + 125 delta/3)
  = (u+2) * 126523945444679653481086563109461502561
             / 52723527189882895391784960000000000000
  = (u+2) * 2.399762538...
  >= (u+2) ln 2,
```

because `2.399762... >= 7/10 > ln 2` (exact rational comparison and the
`atanh` bound `ln 2 < 7/10`, verifier [A]). For the truth window,
`P[count(W_0) < n/4] <= exp(-n D(1/4 || q16))` and
`n D(1/4||q16) >= (u+2) ln 2` as in the anchor-off packet's Lemma 2.2
(the read-level reduction of audit R-AO5; `[A]` of the anchor-off
verifier). The two words are distinct and both have `C` exactly once, at
offset `0`, so the offset map is not injective and step 3 abstains. `[]`

**Corollary 2.3 (`L = 600` witness; proved here).** *For
`S = A^300 C G A^298` (`L = 600`) and `w = C A^15`, `E[X] =
1248931555845572395241/276480000000000000000 = 4.517258...`, and at
`n = 4L(u+2)` the Bernstein exponent is `(u+2) * 377.6728648... >=
(u+2) ln 2`; with the truth window `C G A^14 = W_0` the chain check fails
and `ANCHOR` abstains except with probability `2^{-(u+1)}`.*

*Proof.* Same theorem; exact values in verifier [A]. This reproduces the
already-proved clash of the anchor-off packet (there via the `[0,L]`
Chernoff exponent `14.24...`) with a shorter, elementary exponent. `[]`

**Remark 2.4 (what Corollary 2.2 does and does not do).** It settles the
`S_U` second-word threshold step: `C G A^14` is in the anchor set at
`n = 4L(u+2)` except with probability `2^{-(u+2)}`, so the chain clash at
`S_U` is now proved exactly as for the `L = 600` witness. It does not cover
other truths: the exponent is per truth and needs `E[X] > 1/4` together
with the no-partial-period hypothesis.

## 3. Route (1): the shift mass and the vote

**Definition 3.1 (shift profile).** For `S in SING` and `d in Z_L`,
`r_d = sum_{j=0}^{15} K(W_j^(d), W_j)`. Note `r_0 = 16 q16`.

**Lemma 3.2 (the profile sums to `R`; proved here).** `R(S) = sum_{d != 0} r_d`.

*Proof.* For fixed `j`, the windows `W_j^(d)` (`d in Z_L`) are exactly the `L`
cyclic windows of `S`, each once (the map `d -> p-j-d` is a bijection of
`Z_L`). So `sum_d K(W_j^(d), W_j) = mean_S(W_j)`, and subtracting the `d = 0`
term `K(W_j,W_j) = q16` gives `sum_{d != 0} K(W_j^(d), W_j) = mean_S(W_j) -
q16`. Sum over `j` and use Definition 3.1 of `R`. `[]`

**Lemma 3.3 (located shift mass; proved here).** *For `d != 0`,
`P[read located at shift d] <= r_d`; hence `E[M] <= n min(R(S), 1-p_loc)`
where `M` is the number of located reads at nonzero shift.*

*Proof.* A read located at `d` has at least one hit at some offset `j`, and
the window there matches `W_j` while the truth window is `W_j^(d)`, which has
probability `K(W_j^(d), W_j)`. Union over `j` gives the first claim; summing
over `d != 0` and using Lemma 3.2 gives `E[M] <= n R`. The bound
`E[M] <= n(1-p_loc)` is the anchor-off packet's Lemma 3.3. `[]`

**Lemma 3.4 (votes inside a hit span; proved here).** *Assume the chain
check passed (`Ahat = {W_j}`). Let `Y` be located at `d` with hit set `J`,
which is an interval `[a,b]` of offsets (`a = min J`, `b = max J`), common
hit origin `i = t+j = i0 - d`, and span `[-b, 15-a]`. Then
`Y[i+u] = S[p+u]` for every `u` in the span. In particular, for `r` in the
span the vote at counter `r` (which is `Y[i+r]`, the anchor-off
convention) is exactly `S[p+r]`, hence correct; a wrong vote at `r`
requires `r` outside the span, and then the vote is the corrupted copy of
the true letter `S[p-d+r]`, so it is wrong with probability at most
`(19/20) 1[S[p-d+r] != S[p+r]] + 1/20`.*

*Proof.* The hit set is an interval because a hit at `j` and `j'` forces the
match on `[-max, 15-min]`, which contains `[-j,15-j]` for every intermediate
`j`. The span identity is Lemma 2.4 of the anchor-off packet. The vote at
counter `r` is `Y[i+r]`, equal to `S[p+r]` in the span. Outside the span the
read position `i+r` carries the true letter `S[p-d+r]`, substituted with
probability `1/20`. `[]`

**What this gives and what it does not.** Write `P_d = P[located at d]` and
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`. On the chain-passing event, with
`X_r` the number of aligned reads corrupted at `r` (`E[X_r] <= n/20`),
`E[G_r] >= E[C] - n/20` and `E[V_r] <= sum_{d in bad(r)} E[M_d] + n/20`
(a located read at `d` votes wrongly unless `d = 0` or `d in bad(r)`, up to
the corruption at the vote position); using `sum_{d in bad(r)} E[M_d] <=
E[M] <= n(1-p_loc) <= n/4` and hence `sum_{d in bad(r)} E[M_d] =
(19/20) sum_{d in bad(r)} E[M_d] + (1/20) sum_{d in bad(r)} E[M_d]
<= (19/20) sum_{d in bad(r)} E[M_d] + n/80`,

```
E[G_r] - E[V_r] >= E[C] - 9n/80 - (19/20) sum_{d in bad(r)} E[M_d],
```

and `E[M_d] = n P_d <= n r_d` (Lemma 3.3). The crude FKG-free margin of the
anchor-off packet is `2 p_loc - 1 - R - 1/10`, positive exactly for
`R < 2 p_loc - 11/10 = 577297894973348173767/1310720000000000000000 =
0.44044334...` (verifier [A]). Lemma 3.3 rewrites the mislocated term as the
shift profile and Lemma 3.4 shows that spans containing `r` cannot vote
wrongly, but neither gives a new numerical bound: for `R > 0.440443...` the
sum `sum_{d in bad(r)} r_d` is still the only available bound on the
bad-vote mass, and the joint law of `(J, d)` -- in particular that a located
read at `d` matches `S` around `p`, which costs one factor `1/57` per
mismatch of the `d`-shift inside the hit span -- is not exploited. This is the
exact remaining object of route (1).

## 4. Route (4): the conditional `19/20` inequality

The vote lemma would improve if `P[not corrupted at r | C] >= 19/20` held,
where `C = {located at i0}` (the FKG step of audit R-AO1). The monotonicity
hypothesis is false (exact toy counterexample, imported audit R-AO1). The
conclusion itself is a separate question. For `S = A^{L-1} C` (the least
singleton is the final `C`, so `p = L-1`) and `L = 17..20`, with the anchor
set fixed at the 16 true windows (the chain-passing event), the read law is
exact and the located event is characterised exactly: a read with `C`-set
`Q` and non-`A`, non-`C` set `B` is located at `q` iff `q` is the unique
element of `Q` for which `B u (Q \ {q})` is contained in a complement
interval of length `L-16` starting in `[q+1, q+16]`. Enumerating `(Q,B)`
exactly (the located condition forces `|Q| + |B| <= L-15`), the exact
maxima over `r` are

| `L` | `P[C]` | `max_r P[corrupt at r | C]` |
|---|---|---|
| 17 | `25671285807518283923609/39321600000000000000000` | `2/89 = 0.022471...` |
| 18 | `20479340363301102905351/31457280000000000000000` | `44/1775 = 0.024788...` |
| 19 | `2548956771697068258796997/3932160000000000000000000` | `959/35348 = 0.027130...` |
| 20 | `202771140882488437046898509/314572800000000000000000000` | `2963/100427 = 0.029504...` |

All are below `1/20`, so no counterexample is found in this family; the
values increase with `L` and the inequality remains **open** in general
(no proof, no refutation). The verifier recomputes `L = 17,18,19` exactly
(`L = 20` with `--full`).

## 5. Route (3)

A separate decoder for `U cap (H^(16))^c` with worst-case `O(nL)` time,
estimator blind to `h` and `B`, and constant uniform in `B >= L`,
`0 < delta <= 1/8`, is the `O4` decoder gap of the gap map. This packet
proves nothing towards it; the exact obstructions on record (order-16
blindness, the circuit-list obstruction, the triple-pattern obstruction, the
anchor-consensus A-rich obstruction) are the state of the art there. No
claim is made.

## 6. Gap-map update

*Gap-map update made by this packet:* a progress paragraph under O4 and one
under O5 in [m2-gap-map-506.md](m2-gap-map-506.md). The O4/O5 labels are
unchanged (OPEN).

## 7. Finite verifier

`python3 docs/research/verify_506_x10_anchor_su.py` (exact `Fraction` and
integer arithmetic; rational `atanh` bounds for `ln 2`; 46 recorded checks
plus the note-text checks):

* [A] `q16`; `ln 2 < 7/10`; the exact means and Bernstein exponents of
  `S_U` and the `L = 600` witness, both `>= 7/10`.
* [B] the no-partial-period hypothesis for `C G A^14`, `C A^15`, and the
  contrast `AAA`, `ACACA`.
* [C] exhaustive toy read laws (`L = 8`, `k = 3`, `w = ACG` and `AAA`):
  `Var(X) <= E[X]` under the hypothesis and `Var(X) > E[X]` without it.
* [D] the exact `R` values of `S_U`, the `L = 600` witness, `A^399 C` and
  `A^16 C`, and the identity `R = sum_{d != 0} r_d`.
* [E] the exact conditional corruption probabilities of Section 4 at
  `L = 17,18,19` (and `20` with `--full`).
* [F] the note-text checks.

## 8. Honesty

**Proved here (from the literal read law and the labelled audited
imports):** Theorem 2.1, Corollaries 2.2 and 2.3, Lemmas 3.2--3.4.

**Verified finite (exact, bounded):** the exact means, `R` values and shift
decompositions of [D]; the route-4 conditional probabilities of [E]; the toy
variance checks of [C].

**Imported audited:** the statements of the Section 1 table at their scopes,
including the FKG monotonicity failure and the `(P-sound)` bound for
`R <= 1/4`.

**Open:** the universal `(P-sound)` on `SING \ H^(16)`; any bound on the
bad-vote shift mass for `R > 0.440443...`; the conditional `19/20`
inequality; `(P-complete)` on `U \ E_16`; `B > L`; composition into the
`X10'` selector. No general lower bound is claimed and no milestone is
completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`: close or
  shrink the set `{S in SING \ H^(16) : R(S) > 1/4}` on which `ANCHOR` has no
  `(P-sound)` bound, the `S_U` second-word threshold step, and the
  conditional `19/20` inequality.
- **Result.** Partial, exact. Proved: the position-count concentration
  theorem (Var <= E under no partial period, X <= L/16, Bernstein) and its
  applications, which close the `S_U` threshold step (`S_U` now has the same
  proved chain clash as the `L = 600` witness) and reprove the `L = 600`
  clash with an elementary exponent. The shift profile is shown to sum to
  `R` and to dominate the located shift mass; the bad-vote mass is reduced to
  `sum_{d in bad(r)} r_d` with no new numerical bound beyond
  `R < 0.440443...`. The conditional `19/20` inequality is exactly evaluated
  for `A^{L-1}C` at `L = 17..20` (all below `1/20`, no counterexample) and
  stays open. `(a)` is not closed and no new truth is decoded.
- **Epistemic class.** Analytical research note with exact finite
  verification: partial positive theorems modulo audited imports; not
  Lean-checked, not independently audited, no milestone completion, no
  general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400` for the slice statements (`L >= 32` for Theorem 2.1
  and `L >= 17` for the imports); Definition P/V; imports of Section 1 at
  their scopes.
- **Evidence.** Sections 2--4; `verify_506_x10_anchor_su.py` (46 exact
  checks plus note-text checks).
- **Failed approaches.** Trying to close the vote with the position-count
  concentration alone (it bounds counts of one 16-mer, not the joint shift
  law); trying to derive `E[C] >= n(p_loc - R)` as a useful lower bound for
  large `R` (it is vacuous once `R > p_loc`, while the empirical `C` stays
  large); reading the `[0,L]` Chernoff exponent as a position-count exponent
  (audit R-AO2).
- **Recommended next packet.** A bound on the joint law of the hit interval
  and the shift (the `1/57`-per-mismatch structure inside the span), or a
  decoder for `U cap (H^(16))^c`; an independent audit of Theorem 2.1 and
  Corollaries 2.2--2.3; the conditional `19/20` inequality at larger exact
  `L`.
- **Branch and commit.** `research/506-s50-anchorsu-20261215`, based on
  `origin/research/506-s50-anchoroffreaudit-20261215` merged with
  `origin/optimal-noisy`; signed commits per `AGENTS.md`, pushed to `origin`
  by the ssh URL.
