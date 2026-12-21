# Beyond `H_adm(D)`: the connected-anchor decoder `ADM2` on `H_chain(D)`, and exact obstructions for the residual of E22 (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial and unaudited.** It extends the decoded
family of the audited anchor decoder `ADM` of
[x10-o4-dec-506.md](x10-o4-dec-506.md) (repairs
R-O4D-1--R-O4D-7 in force) by the connected-anchor class `H_chain(D)`,
which neither contains nor is contained in `H_adm(D)` (Proposition 9.1),
proves `(P-complete)`, slice
`(P-sound)` and full `(P-sound)` for the enlarged decoder `ADM2` at the same
exact constants, registers it at the free tag `25`, and records two exact
obstructions for the parts that remain outside: two singleton anchor
components farther apart than `D` are not aligned by the `D`-bounded pair
counts, and the no-singleton part is not decoded by the full pair pattern at
all lags. It does **not** close E22 or O4: the pieces of E22 outside
`H_chain(D)`, the general `H_10` clause, `L in [400, 2000)` and the `B > L`
slice half (O5/E23) stay open. O4 stays **OPEN**. Not Lean-checked. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered. No
general lower bound and no milestone completion is claimed.

Session 50, 2026-12-21, branch `research/506-s50-o4pcomp-20261221`, based on
`origin/optimal-noisy` (`68808b0c`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works in the slice `B = L` (`h = L`), `L >= 2000`, and
touches only the `B = L` decoder remainder E22 of leaf O4.

Companion exact verifier:
[verify_506_x10_o4_pcomp.py](verify_506_x10_o4_pcomp.py) (standard library
only; exact integers and `fractions.Fraction`; no randomness; no floating
point in any decision; `--mutations` runs the semantic mutations and the
statement-level mutations of this note, `--long` widens the census).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force),
**computed exact** (exact bounded computation; evidence only for the
displayed instances), **open**, **conjecture** (labelled; none is used as a
premise).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3` an integer, `b = ceil(log2 L)`, `t = log2(1/delta)`,
`ti = ceil(max(3,t))`, and `C_506`, `H_10`, `N*`, Definition P and Definition V
are as in [composition3-promise-506.md](composition3-promise-506.md)
Sections 1, 1.2, 3.2 (imported audited). At the slice `B = L` every truth has
`h = L`, so `C_506(L) = H_10(L)` is the set of primitive length-`L` words
(I-SPEC). `D(L) = 1000` for `2000 <= L < 4000` and `D(L) = 2000` for
`L >= 4000` (the merged convention, R-O4D-1 in force).

* **The class and the decoder (Section 2; proved here).** `H_chain(D)` is
  `H_adm(D)` with the single anchor replaced by a nonempty set `A(S)` of
  singleton letters that is *connected* at distance `D`: `S in H_10(L)`,
  there is a background `b` such that every non-`b` position is within
  cyclic distance `D` of some `x in A(S)`, and the graph on `A(S)` with an
  edge whenever two singletons are within distance `D` is connected.
  `H_adm(D) cap {G_D connected} subset H_chain(D)`, `H_chain(D) \
  H_adm(D)` is nonempty (Proposition 9.2), and the classes are
  incomparable (Proposition 9.1). `ADM2` recovers
  the multiplicities and the exact `D`-bounded pair counts, places the
  singletons in one frame using the pair counts *between* singletons, merges
  every anchor's placements, and fills the one remaining letter.
* **`(P-complete)` (Section 3; proved here).** For `L >= 2000`, `v >= 3`,
  `n >= 10^5 L (v+2)` and `S in H_chain(D(L))`, `ADM2` returns a
  `VERIFY^{ADM2}_v`-accepted rotation of `S` with probability at least
  `1 - 2^-v`; and `10^5 L (v+2) <= 10^13 N*(B,L,2^-v)` for every `B >= L`
  (Theorem 3.1). Work at most `48001 nL` (Proposition 3.2).
* **Slice `(P-sound)` (Section 4; proved here).** For every `S in C_506(L)`,
  every `L >= 2000`, `u >= 3`, `v = u+3` and `n >= 10^13 N*(L,L,2^-v)`, the
  probability that `ADM2` outputs a `VERIFY^{ADM2}_u`-accepted word that is
  not a rotation of `S` is at most `2^-v`; at `n >= 2^205 N*(L,L,2^-u)` it is
  at most `2^-u` (Theorem 4.1).
* **Full `(P-sound)` (Section 5; proved here modulo the audited guard).**
  Composed with the audited `Psi_long` guard at exponent `u+3`: for every
  `B >= L`, `S in C_506` with `|S| <= B` and `n >= 2^205 N*(B,L,2^-u)` the
  probability of an accepted non-rotation is at most `2^-u`
  (`2^210`/`delta` in the general form; Theorem 5.1).
* **Registration (Section 6; proved here).** Tag `25` (free: the merged
  registry lists `0`-`24` - `0`-`20` shared, `21`/`22` audited registrations,
  `23` and `24` unaudited registrations (R-O4NP-9, x10-o4-ho)),
  `check_ADM2` recomputes `ADM2` and runs the guard; the selector has `k = 8`
  at `L >= 2000` (`9` if the pe16 branch of
  [x10-o4-ho-506.md](x10-o4-ho-506.md) is counted; the budget holds for
  every `k <= 15`), `s = 4`, `C = 2^4149` unchanged (Theorem 6.2).
* **Exact obstruction I (Section 7; proved here, exact instances in the
  verifier).** For `L >= 2D+4`, `q != q'` in `[D+1, L-D-1]`, the words
  `W_q = T 0, C q, A` elsewhere and `W_{q'}` have the same multiplicity
  vector and the same exact pair counts at every lag `d <= D`, are in `H_10`,
  are in no `H_chain(D)` class, and are distinct rotation classes
  (Lemmas 7.1-7.2). Hence no exact-estimate branch on the multiplicities and
  the `D`-bounded pair counts is `(P-complete)` on a promise class
  containing both (Theorem 7.3). This is the exact boundary of the
  anchor method: the connectivity condition of `H_chain(D)` cannot be
  dropped in the exact-estimate-branch model on the same statistics.
* **Exact obstruction II (Section 8; proved here, exact instances in the
  verifier).** No exact-estimate branch on the full pair pattern at *all*
  lags decodes the no-singleton part: the `L = 8` pair `AAAACACC` /
  `AAAACCAC` and the
  classical homometric `L = 20` pair `{0,1,4,10,12,17}` / `{0,1,8,11,13,17}`
  (with `A` elsewhere) are distinct primitive classes with the same
  multiplicity vector and the same exact pair counts for every ordered pair
  at every lag, and no multiplicity equals `1` (all are `0` or at least `2`;
  Lemmas 8.1-8.2). Hence no exact-estimate branch on the full pair pattern
  is `(P-complete)` on `H_10` (Theorem 8.3).
* **What remains (Section 10).** E22 is unchanged as a leaf: the parts
  outside `H_chain(D)`, the non-`SING` parts, `L in [400, 2000)`, the
  general `H_10` clause and the `B > L` slice half (O5/E23) stay open. O4
  stays **OPEN**; `(Info-Upper)` stays a **conjecture**.

## 1. Setting, imports and notation

The read law, the slice and the notation are those of
[x10-o4-dec-506.md](x10-o4-dec-506.md) Sections 2-3 and
[x10-o4-adm-506.md](x10-o4-adm-506.md) Sections 1-3 (imported, with
R-O4D-1--R-O4D-7 and R-O4A-1--R-O4A-6 in force). A read is a linear word `Y`
of length `L`; for a truth `S` of length `h = L` the start is uniform in
`Z_L`. For a circular word `S` of length `L`: `m_a(S)` is the multiplicity,
`N_d(a,c;S) = #{p in Z_L : S_p = a, S_{p+d} = c}` the cyclic ordered-pair
count, `X_a` and `Z_d^{a,c}` the read averages of the letter and pair
statistics, and `dist(p,x)` the cyclic distance.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*`, monotonicity in `B` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive length-`L` words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)` | composition3 `X5(3)` | imported audited |
| (I-SHIFT) | `N*(B,L,2^{-(u+s')}) <= 5^{ceil(s'/2)} N*(B,L,2^-u)`; factor `25` at `s' = 3`, `125` at `s' <= 5` | composition3 `X2'(c)` + guard-long Section 2 | imported audited |
| (I-MEAN) | `E[X_a] = alpha + beta m_a/L`; `E[Z_d^{a,c}] = (1/L)[alpha^2 L + alpha beta (m_a+m_c) + beta^2 N_d(a,c)]` | x10-o4-nonloc Lemma 2.1 + audit | imported audited |
| (I-LET-VAR) | `Var(X_a) <= 1/(4L)`, `X_a in [0,1]` | x10-o4-nonloc Lemma 2.2 + audit | imported audited |
| (I-PAIR-VAR) | `Var(Z_d^{a,c}) <= 1002/L`, `Z_d^{a,c} in [0,1]`, every length-`L` truth, `L >= 2000`, `1 <= d <= D(L)` | x10-o4-next Lemma 4.1 + audit | imported audited |
| (I-BERN) | one-sided Bernstein in the form used by x10-shiftmass | x10-shiftmass Section 1 + audit | imported audited (form) |
| (I-LN2) | `2/3 < ln 2 < 7/10` | x10-shiftmass verifier `[A]`, re-audited | imported audited |
| (I-EV) | the good event `E_v` of Definition 3.1, exact counts on it (Lemma 3.2), its concentration `P[E_v^c] < 2^-v` at `n >= 10^5 L (v+2)` (Corollary 3.1), and the spacings `2 tau_L = beta/L`, `2 tau_P = beta^2/L` (Lemma 3.1) | x10-o4-dec Sections 3-4 | imported audited, R-O4D-2, R-O4D-3 |
| (I-ADM) | `ADM` on `H_adm(D)`: `(P-complete)` at `N_q = 10^5 L(u+5) <= 10^13 N*` with `v = u+3` (Theorem 5.1), slice `(P-sound)` (Theorem 6.1), full `(P-sound)` at `2^205`/`2^210` (Theorem 7.2), gate `N_q^G = 2^29 L(u+3+b) <= 10^18 N*` (Lemma 7.1), tag transfer and work (Lemma 8.1, Proposition 8.2, Theorem 8.1) | x10-o4-dec + x10-o4-adm | imported audited, R-O4D-1--R-O4D-7, R-O4A-1--R-O4A-6 |
| (I-GUARD) | `Psi_long` completeness at `h = L`: `n >= 2^29 L(v+ln L)`; strong existential soundness for all `h > L` at `n >= 2^200 N*(B,L,2^-v)`; deterministic, length-blind, `O(nL)` | full-read-bl-guard-long Theorem COMP, Corollary SG-ALL + audits | imported audited |
| (I-ENV) | shared verifier envelope, core and tag discipline | shared-verify-composition Section 2 + audit | imported audited |
| (I-SEL) | selector `X3'`: a family of promise-certified branches at `u = ti+s` with `2^s >= k+1` errs with probability at most `(k+1)2^-u <= 2^-t` | composition3 Sections 2.2, 3.3 + audit | imported audited |
| (I-CUR) | current composition: `k = 7` at `L >= 2000` after the `ADM` registration, `s = 4`, `C_0^comp = 2^4148`, `C = 2^4149` | x10-o4-adm Theorem 4.2/4.3 + audit; x10-o4-reg | imported audited |
| (I-REG) | tag registry: `0`-`20` shared, `21` `ADMG`, `22` `out22`, `23` `NPD`, `24` `HOM10`; no tag repeated | x10-o4-adm (I-REG) row, R-O4NP-9, x10-o4-np1, x10-o4-ho | imported audited for `0`-`22`; `23` and `24` registered by unaudited notes (R-O4NP-9) |

No unaudited statement is used as a premise: the `23`/`24` rows of (I-REG)
are not used (tag `25` is chosen and the registry scan only needs `25` not to
be in `0`-`24`).

## 2. The class `H_chain(D)` and the decoder `ADM2`

**Definition 2.1 (connected-anchor class).** For `L >= 2000` and `D = D(L)`:

```
A(S) = { x in {A,C,G,T} : m_x(S) = 1 }         (singletons, fixed order A<C<G<T)
G_D(S): the graph on A(S) with an edge x--x' iff 1 <= dist(pos x, pos x') <= D
H_chain(D) = { S in H_10(L) : A(S) != empty,
               exists b with every p, S_p != b, satisfying dist(p, A(S)) <= D,
               and G_D(S) connected }
```

where `dist(p, A(S)) = min_{x in A(S)} dist(p, pos x)`. `H_adm(D)` is the
class of Definition 4.1 of the decoder note: one anchor `x` with `m_x = 1`
and the same coverage from `x`, with the other singletons unconstrained. It
is not a subclass of `H_chain(D)`:
`H_adm(D) cap {S : G_D(S) connected} subset H_chain(D)`, and
`H_adm(D) \ H_chain(D)` is nonempty (Proposition 9.1).

**Definition 2.2 (the decoder `ADM2`).** `ADM2(n, L, Y_1..Y_n)` with the
integer `u` implicit in the tolerances:

1. If `L < 2000` or `n = 0`: abstain.
2. Compute `X_a` and recover `m_a` by the unique-integer rule of the decoder
   note Lemma 3.2(1) (imported audited). Abstain if the rule fails for some
   `a` or if `sum_a m_a != L`.
3. Let `A = {x : m_x = 1}` in the fixed order. If `A` is empty: abstain.
4. For each `x in A`, for every `y != x` and `1 <= d <= D`, recover
   `N_d(x,y)` and `N_d(y,x)` by Lemma 3.2(2) of the decoder note; if the rule
   fails or a recovered value is negative, mark `x` bad.
5. If some `x in A` is bad: abstain.
6. For each unordered pair `x, x' in A` and each `1 <= d <= D`: if
   `N_d(x,x') >= 1`, add the oriented edge `x -> x'` with offset `+d`; if
   `N_d(x',x) >= 1`, add the oriented edge `x' -> x` with offset `+d` (at
   `d = L/2` both give the same position).
7. If `G_D` is not connected: abstain. Else place `pos(x_0) = 0` for the first
   `x_0 in A` and, by breadth-first traversal along the oriented edges,
   `pos(x') = pos(x) + d` for the edge `x -> x'` with offset `d`; if `x'` is
   reached twice with different positions, or some `x' in A` is never
   reached, abstain.
8. For every `x in A`, every `y != x` and every recovered `d` with
   `1 <= d <= D`:
   - if `N_d(x,y) >= 1`, the positions `pos(x) + d` are candidates of `y`;
   - if `N_d(y,x) >= 1`, the positions `pos(x) - d` are candidates of `y`;
   - if `L` is even and `d = L/2`, add the single position once when
     `N_d(x,y) = N_d(y,x) = 1`; if the two values differ, abstain.
   Keep a map position -> letter: a position claimed for two different
   letters is a conflict (abstain); repeated claims for the same letter are
   merged. Add `pos(x)` for the letter `x` itself. Before building, require
   `sum_{d != L/2} (N_d(x,y) + N_d(y,x)) + max(N_{L/2}(x,y), N_{L/2}(y,x))
   <= m_y` for every pair (the antipodal position once; else abstain), so the
   stage is `O(D + L)` per anchor.
9. Let `U = {y : |P_y| < m_y}`. If `U` is empty: require `sum_y |P_y| = L`
   (else abstain) and assemble `g` from the placed positions. If `U = {b}`:
   assemble `g` from the placed positions and fill every remaining position
   with `b`. Otherwise abstain.
10. Output `[g]`.

> **Repair R-O4PC-1 (2026-12-21, audit).** The target's step 6 added the edge
> only from `N_d(x,x')`, and step 7 then wrote `pos(x') = pos(x) + d`: the
> orientation of the pair count was lost. Counterexample at the real scale:
> `L = 2000`, `D = 1000`, `S` with `C` at `0` and `T` at `1100` (`A`
> elsewhere) is in `H_chain(D)` (its singletons are `900` apart), but only
> `N_900(T,C) = 1` holds, so the target's rule finds no edge and leaves `T`
> unplaced. The rule is now stated with oriented edges, and reachability of
> every anchor is required.

> **Repair R-O4PC-2 (2026-12-21, audit).** The pre-check
> `sum_d (N_d(x,y) + N_d(y,x)) <= m_y` counted the antipodal lag `d = L/2`
> twice although step 8 adds that position once (R-O4D-2 in force).
> Counterexample at the real scale: `L = 2000`, `D = 1000`, `S = T
> A^{999} C A^{999}` is in `H_chain(D)`, but `N_1000(T,C) = N_1000(C,T) = 1`
> and the target's pre-check rejects both anchors. The pre-check now counts
> the antipodal term once.

> **Repair R-O4PC-3 (2026-12-21, audit).** Step 8 said "every `d`" although
> step 4 recovers only `1 <= d <= D`; the text is narrowed to the recovered
> lags.

**Definition 2.3 (`VERIFY^{ADM2}_u`).** Given `(g, Y_1..Y_n, L)`:
recompute `ADM2` deterministically on the reads; accept iff it outputs
exactly `[g]`.

`ADM2` and `VERIFY^{ADM2}_u` use only `n, L` and the reads; `u` enters only
through `tau_L, tau_P`, so they are length-blind and `h`-blind.

## 3. Completeness: `(P-complete)` on `H_chain(D)`

**Theorem 3.1 (`ADM2` is `(P-complete)` on `H_chain(D)`; proved here modulo
(I-EV), (I-MEAN), (I-PV), (I-LN2)).** *Let `L >= 2000`, `v >= 3`,
`n >= 10^5 L (v+2)` and `S in H_chain(D(L))`. Then `ADM2` returns a
`VERIFY^{ADM2}_v`-accepted rotation of `S` with probability at least
`1 - 2^-v`, and `10^5 L (v+2) <= 10^13 N*(B,L,2^-v)` for every `B >= L`.*

*Proof.* On `E_v` (probability `>= 1 - 2^-v`, (I-EV)) the counts are exact.
Let `x_0 in A` and `b` witness the class. `G_D` is connected by the class
condition; every edge offset is read from the exact `N_d(x,x') = 1`, so the
placement of step 7 is consistent (`pos(x') = pos(x) + d` is the true
relative position) and no anchor is reached twice with different positions.
Every non-`b` position `p` is within `D` of some `x in A`, which is placed in
the common frame; if `p = pos(x) + d` then `N_d(x, S_p) >= 1`, otherwise
`p = pos(x) - d` and `N_d(S_p, x) >= 1`, so `p` is placed in step 8 (the
antipodal position once, by the rule of R-O4D-2). Hence for `y != b` every
occurrence is placed and `|P_y| = m_y`; the map is well defined because
every placed position carries its true letter. `U` is empty or `{b}`, and in
the second case the unplaced positions number `L - sum_{y != b} m_y -
|P_b| = m_b - |P_b|` and are exactly the remaining `b`. So `g = S` rotated
with `x_0` at `0`, and the verifier recomputes it and accepts. The gate
inequality is the decoder note Theorem 5.1's, from (I-YARD) and `ln L >= 2`
at `L >= 2000` (`L >= 1024` already suffices by `ln 2 > 2/3`). `[]`

**Proposition 3.2 (work; proved here).** *The `ADM2` stage is worst-case at
most `48001 nL` for `n >= 1`, `L >= 2000`; `VERIFY^{ADM2}_u` is `O(nL)`.*

*Proof.* As in the decoder note Proposition 8.2: the pair recovery is
`6 D n L` per anchor and at most four anchors, so `24 D n L <= 48000 nL`;
letter counts `O(nL)`; placement `O(D + L)` per anchor by the pre-check of
step 8. The verifier call is the same recomputation. `[]`

## 4. Slice `(P-sound)`

**Theorem 4.1 (slice `(P-sound)`; proved here modulo (I-EV), (I-MEAN),
(I-PV), (I-SHIFT)).** *Let `L >= 2000`, `u >= 3`, `v = u+3`. For every
`S in C_506(L)`: if `ADM2` outputs `[g]` on `E_v`, then `[g] = [S]`. Hence for
`n >= 10^13 N*(L,L,2^-v)` the probability that `ADM2` outputs a
`VERIFY^{ADM2}_u`-accepted word that is not a rotation of `S` is at most
`2^-v`; at `n >= 2^205 N*(L,L,2^-u)` it is at most `2^-u`.*

*Proof.* On `E_v` the multiplicities and counts are exact and every placed
position `p` of letter `y` satisfies `S_p = y` (it is read from an exact
count from a true anchor position, or it is an anchor position itself). The
positions are distinct and the letter map is consistent by the conflict
check. If `U` is empty, `|P_y| = m_y` for every `y`, so `sum |P_y| = L`
positions are all placed and `g = S` rotated. If `U = {b}`, every `y != b`
has all occurrences placed, and the unplaced `m_b - |P_b|` positions are
filled with `b`: again `g = S` rotated. The probability is the good-event
bound. The `2^205` form: (I-SHIFT) at `s' = 3` (factor `25`) and
`25 * 10^13 <= 2^205`. `[]`

## 5. Guard composition and full `(P-sound)`

**Definition 5.1 (`ADM2G_u`).** Run `ADM2`; if it outputs `g`, run
`Psi_long(Y_1..Y_n, g, u+3)` and output `g` iff the guard accepts.
`VERIFY^{ADM2G}_u` recomputes both stages.

**Theorem 5.1 (full `(P-sound)`; proved here modulo (I-GUARD), (I-SHIFT),
(I-PV)).** *For every `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with
`|S| <= B` and `n >= 2^205 N*(B,L,2^-u)`, the probability that `ADM2G_u`
returns a `VERIFY^{ADM2G}_u`-accepted word that is not a rotation of `S` is
at most `2^-u`. General-`delta` form: at `u_delta = ceil(log2(1/delta)) + 2`
and `n >= 2^210 N*(B,L,delta)`, at most `delta`.*

*Proof.* `L < 2000`: abstention. `h = L`: Theorem 4.1 at `v = u+3` after
`n >= 2^205 N*(B,L,2^-u) >= 25 * 10^13 N*(L,L,2^-u)` (I-SHIFT). `h > L`: the
guard's strong existential soundness (I-GUARD) at `2^200` with
`25 * 2^200 <= 2^205`. The general-`delta` conversion is the audited one
(`25 * 2^205 <= 2^210`). `[]`

**Lemma 5.2 (gate; imported audited, decoder note Lemma 7.1).** *For
`L >= 2000`, `u >= 3`: `N_q^G(L,u) = 2^29 L(u+3+b) >= 10^5 L(u+5)` and
`N_q^G <= 10^18 N*(B,L,2^-u)` for every `B >= L`, `b = ceil(log2 L)`.*

## 6. Registration at tag `25`

**Definition 6.1 (tag fit).** `ADM2G_u` emits `C = (25, g, c)` with `c` the
sparse `L`-window multiset of `g`. `check_ADM2`: header caps first (reject
unless `L >= 2000`, `|g| = L`, `c` in the envelope); recompute `ADM2` on the
reads and reject unless it outputs exactly `[g]`; run `Psi_long(g, u+3)` and
accept iff it accepts. Tag `25` is free by (I-REG).

**Lemma 6.1 (transfer; proved here modulo (I-ENV)).** *Under the selector
guard `n >= L`, on every `ADM2G_u` output the shared `VERIFY_u` at tag `25`
accepts iff `VERIFY^{ADM2G}_u` accepts; `check_ADM2` is fixed, deterministic,
length-blind and `O(nL)`.*

*Proof.* As the decoder note Lemma 8.1: the output has `|g| = L` and a sparse
spectrum within caps, the core passes, and steps 2-3 are exactly
`VERIFY^{ADM2G}_u`. `[]`

**Theorem 6.2 (registration; proved here modulo (I-SEL), (I-CUR),
(I-SHIFT)).** *Append tag `25` to the `FULLREAD` family of the composition
of (I-CUR), scheduled iff `n >= G_= L (ti+b)` and `L >= 2000`, at
`u = ti + 4`. Then `k = 8` (`k = 9` if the pe16 branch of
[x10-o4-ho-506.md](x10-o4-ho-506.md) is also counted), `s = 4`
(`2^4 = 16 >= k+1` for every `k <= 15`), the union bound is
`(k+1) 2^-u <= 16 * 2^{-(ti+4)} = 2^-ti <= delta`, the affordability is
`125 * 2^205 <= 2^4148`, `125 * 10^18 <= 2^4148`, `125 * 2^210 <= 2^4148`,
and the selector at every `B >= L`, `0 < delta <= 1/8`,
`n >= 2^4148 N*(B,L,delta)` is correct with probability at least
`1 - delta` on `(U_aud''' u WIDE2 u H_adm(D) u H_chain(D)) cap {|S| = L}`,
worst-case `O(nL)`, with
`C = 2^4149` unchanged.*

*Proof.* As `x10-o4-adm` Theorem 4.2/4.3 with one more branch: the budget
`16 * 2^{-(ti+4)} = 2^-ti`, the affordability chain of (I-CUR) with
(I-SHIFT) at `u - t <= 5`, and the branch's `(P-complete)` (Theorem 3.1) and
`(P-sound)` (Theorems 4.1, 5.1) through Lemma 6.1. The `10^5` dispatch gate
holds at `n >= 2^4148 N*` (x10-o4-reg Lemma 3.1). `[]`

## 7. Exact obstruction I: disconnected anchor frames

Throughout this section `L >= 2D + 4` and `D >= 1`; for the slice `D = D(L)`.

**Definition 7.1.** For `q in [D+1, L-D-1]` let `W_q` be the DNA word with
`T` at `0`, `C` at `q` and `A` elsewhere.

**Lemma 7.1 (equal bounded-lag pattern; proved here).** *For `q, q'` in
`[D+1, L-D-1]`: `m(W_q) = m(W_{q'}) = (L-2,1,1,0)` and
`N_d(a,c; W_q) = N_d(a,c; W_{q'})` for every ordered pair `(a,c)` and every
`1 <= d <= D`.*

*Proof.* For `d` in `[1,D]`, away from `0, q, L-q`: `N_d(T,C) = N_d(C,T) =
0` (the only T-C difference is `q`, resp. `L-q`, both outside `[1,D]`),
`N_d(T,T) = N_d(C,C) = N_d(G,G) = N_d(T,G) = N_d(G,T) = N_d(C,G) =
N_d(G,C) = 0`, `N_d(T,A) = N_d(A,T) = N_d(C,A) = N_d(A,C) = 1` (the single
non-`A` position is at distance `d` in exactly one direction and `d != q`,
`d != L-q`), and `N_d(A,A) = L - 4` (there are `L - 2` A's, and the two
non-`A` positions contribute `2` pairs at `d = 0` and one pair at `d = q`,
`L-q`, all outside `[1,D]`). None of these depends on `q`. `[]`

**Lemma 7.2 (primitivity, distinctness and non-membership; proved here).**
*For every `q in [D+1, L-D-1]`, `W_q` is primitive, `W_q != W_{q'}` for
`q != q'` as rotation classes, and `W_q not in H_chain(D)`.*

*Proof.* A rotation mapping `W_q` to `W_{q'}` maps the unique `T` to the
unique `T`, so it fixes `0` and hence `q = q'`. Periodicity: a period `p`
fixes the unique `T`, so `p = 0`. `W_q not in H_chain(D)`: `A(W_q) = {T,C}`
at distance `min(q, L-q) > D`, so `G_D` is disconnected, and connectivity is
required whatever the background. `W_q not in H_adm(D)`: if `b = A`, anchor
`T` misses `C` and anchor `C` misses `T`; if `b != A` then every `A` position
is non-background and the `D`-neighbourhood of any one `x` has `2D+1`
positions while there are `L - 2 >= 2D + 2` `A` positions, so some `A` is
farther than `D` from `x`. `[]`

**Theorem 7.3 (no exact-estimate branch on the bounded-lag pair front end;
proved here).** *Let `F(S) = (m(S), {N_d(a,c;S)}_{d<=D})` and let a branch
compute `Fhat` from the reads and output `f(Fhat, coins)` with `f`
independent of the reads and the truth, `Pr[Fhat != F(S)] <= eta` on
`{W_q, W_{q'}}`. If `q != q'` and `eta < 1/2 - eps`, the branch is not
`(P-complete)` with error `eps` on any promise class containing both
`W_q` and `W_{q'}`.*

*Proof.* `F(W_q) = F(W_{q'}) =: F_0` by Lemma 7.1 and the equal
multiplicities. Let `p = Pr[f(F_0, coins) = [W_q]]`; then
`Pr[f(F_0, coins) = [W_{q'}]] <= 1 - p`, because the classes differ
(Lemma 7.2). Under `W_q` the correct probability is at most `eta + p`, under
`W_{q'}` at most `eta + 1 - p`; one of the two is at most `eta + 1/2`. So one
error is at least `1/2 - eta > eps`. `[]`

Theorem 7.3 is a method obstruction for the named front end, not a lower
bound; higher-order statistics are outside it (Section 8 shows that even the
full pair pattern is not enough for the no-singleton part).

## 8. Exact obstruction II: no-singleton pair homometry

**Definition 8.1 (exact-estimate branch).** A branch is *exact-estimate for
a statistic `F`* on a class `K` with failure `eta` if it computes `Fhat` from
the reads and outputs `f(Fhat, coins)` with `f` independent of the reads and
the truth, and `Pr[Fhat != F(S)] <= eta` for every `S in K`.

**Lemma 8.1 (`L = 8`).** *With `S_1 = AAAACACC` and `S_2 = AAAACCAC`: both
are primitive, have `m = (5,3,0,0)`, no singleton, the same exact pair counts
for every ordered pair at every lag, and are distinct rotation classes.*

*Proof.* Direct exact computation (verifier `[F]`): the difference multisets
of the `C`-position sets `{4,6,7}` and `{4,5,7}` agree, hence so does every
pair count; primitivity by the run lengths; distinctness since the `C`-sets
differ and `AAAACACC` has `4` consecutive `A`'s while `AAAACCAC` has at most
`3`. `[]`

**Lemma 8.2 (homometric family; source fact, exact instance in the
verifier).** *Let `L = 20` and `P = {0,1,4,10,12,17}`, `Q =
{0,1,8,11,13,17}`, with `T` at `P` resp. `Q` and `A` elsewhere. Then the two
words are primitive distinct rotation classes with `m_T = 6` and the same
exact pair counts for every ordered pair at every lag.*

*Proof.* `P` and `Q` have the same multiset of differences (the classical
homometric pair; verifier recomputes it exactly), hence `N_d(T,T)` agrees;
`N_d(T,A) = m_T - N_d(T,T)`, `N_d(A,T) = m_T - N_d(T,T)` and
`N_d(A,A) = (L - m_T) - (m_T - N_d(T,T))`; all other pairs vanish.
Distinctness: the canonical representatives differ. `[]`

**Theorem 8.3 (no exact-estimate branch on the full pair pattern; proved
here).** *Let `F` be the multiplicity vector together with all pair counts
at all lags `1 <= d < L`. There is no exact-estimate branch for `F` with
failure `eta < 1/2 - eps` that is `(P-complete)` with error `eps` on `H_10`
(or on any promise class containing both words of Lemma 8.1 or 8.2).*

*Proof.* Exactly the argument of Theorem 7.3 with the pair of Lemma 8.1
(or 8.2): the statistic agrees, the classes differ, and one of the two
truths has error at least `1/2 - eta`. `[]`

Consequence: a decoder of `H_10` needs information outside the full pair
pattern (for instance `k`-mer spectra or higher-order counts); the no-singleton
part of E22 is not reached by pair statistics at any lag. It does not
exclude a different `O(nL)` statistic.

## 9. Size and strictness of `H_chain(D)`

**Proposition 9.1 (the exact relation of `H_adm` and `H_chain`; proved here,
counterexample exact in the verifier).** *For every `L >= 2000`,
`H_adm(D(L)) cap {S : G_D(S) connected} subset H_chain(D(L))`, but
`H_adm(D(L)) subset H_chain(D(L))` is false: at `L = 2002`, `D = 1000`, the
word with `C` at `0`, `G` at `1001` and `A` elsewhere is in `H_adm(D)` and
not in `H_chain(D)`.*

*Proof.* If `S in H_adm(D)` with anchor `x` and background `b`, and `G_D(S)`
is connected, then coverage from `{x} subset A(S)` gives the `H_chain`
coverage. For the counterexample: with anchor `C` at `0` and background
`G`, every non-`G` position is within `1000` of `0` (the only position
farther than `1000` is `1001` itself), so the word is in `H_adm`; its
singletons are `C` at `0` and `G` at `1001`, at distance `1001 > 1000`, so
`G_D` is disconnected and it is not in `H_chain`. `[]`

**Proposition 9.2 (strictness; proved here, instance exact in the
verifier).** *At `L = 5000` (`D = 2000`) the word `S_c` with `T` at `0`,
`C` at `1000`, `G` at `2500, 3500` and `A` elsewhere is in
`H_chain(D) \ H_adm(D)`.*

*Proof.* `S_c` is primitive (unique `T`). `A(S_c) = {T,C}` (the `G` has
multiplicity `2`), `dist(T,C) = 1000 <= D`, so `G_D` is connected. With
`b = A`: the non-`A` positions are `0, 1000, 2500, 3500`; `2500` is `1500`
from `C` and `3500` is `1500` from `T` (cyclic), all within `D`. So
`S_c in H_chain`. It is not in `H_adm`: anchor `T` misses `G` at `2500`
(distance `2500 > 2000`), anchor `C` misses `G` at `3500` (distance
`2500 > 2000`), and any other anchor is not a singleton; a background
`b != A` fails coverage because the `D`-neighbourhood of any one `x` has
`2D+1 = 4001` positions while there are `4996` `A` positions. The verifier
checks all `4 x 4` `(anchor, background)` pairs exactly. `[]`

So the registered slice-correct set grows at the class level by
`H_chain(D) \ H_adm(D)`, which is nonempty (Proposition 9.2 at `L = 5000`).
No membership of the witness in a particular piece of E22 is asserted.

## 10. What remains of E22 and O4

E22 is the entry `X10' decoder remainder` of the gap map, `LABEL: OPEN`; the
three-piece display is quoted in [x10-o4-dec-506.md](x10-o4-dec-506.md)
Section 1 (imported audited) and is not restated here. After this note:

* **Decoded at the slice:** `(U_aud''' u WIDE2 u H_adm(D) u H_chain(D)) cap
  {|S| = L}` for the selector (Theorem 6.2), and the slice `(P-sound)`
  clause for every length-`L` truth (Theorem 4.1).
* **Open:** the parts of the three pieces outside `H_chain(D)`; the exact
  obstructions of Sections 7-8 show that the `D`-bounded pair front end
  cannot pass the connectivity boundary and that the full pair pattern
  cannot decode the no-singleton part, so those parts need a different
  `O(nL)` statistic (the order-`k` separation line and the tag-level
  certificates are the open ones on record, `RIG` refuted, R-O4NP in
  force). The non-`SING` parts of `SUPERLIN`, the composition of the
  `NP1-home` slice branch, and the general `H_10` clause stay open.
* **`L in [400, 2000)`:** not covered here. `ADM`/`ADM2` abstain below
  `L = 2000`, the `SHORT` tag `10` covers only `L < 400`, and the
  variance import (I-PAIR-VAR) is stated for `L >= 2000`.
* **`B > L`:** the full `(P-sound)` bookkeeping for the new slice branch is
  Theorem 5.1 through the guard; the slice half of `X10'` is O5 (E23,
  **OPEN**).
* **O4 stays OPEN.** This note registers one more branch and proves its
  three clauses; it does not decode `H_10`. `(Info-Upper)` stays a
  conjecture and milestone 2 is not complete.

## 11. Finite verifier

`python3 docs/research/verify_506_x10_o4_pcomp.py` (standard library only;
exact integers and `Fraction`s; no randomness; no floating point in any
decision; `--mutations` adds the semantic and statement-level mutations,
`--long` widens the census, `--quick` skips the text pins):

* `[A]` constants: the spacings, the Bernstein coefficients, the union
  budget `4 + 16*2000 < 2^16`, the gate arithmetic, `9 <= 16`, the
  affordability `125*2^205`, `125*10^18`, `125*2^210 <= 2^4148`,
  `25*10^13 <= 2^205`, `24*2000 + 1 = 48001`, `2^4148 + 1 <= 2^4149`;
* `[B]` exact-count rounding and the mean formula against a literal read
  enumeration at small `L`;
* `[C]` exhaustive scaled census: for small `L`, `D` and alphabet, every
  word is run through `ADM2` fed with its exact counts; soundness (every
  output is the truth's class) for every word and completeness on every
  `H_chain` member; the semantic mutants `antipodal_twice`, `fill_anchor`,
  `no_fill`, `first_anchor_only` and `d_minus_1` each differ from the
  decoder on at least one instance (`4270`, `4050`, `4050`, `686` and
  `6230` instances respectively in the default census);
* `[D]` literal instances: the `L = 5000` witness in `H_chain \ H_adm`, a
  `WIDE2` word in `H_adm cap H_chain`, the disconnected word
  `T 0, C D+1, G D+2` outside both classes, and the boundary `L = 2D` where
  the antipodal-once rule is load-bearing;
* `[E]` the component-shift obstruction: for `L = 5000`, `D = 2000`,
  `q = 2500`, `q' = 2700`, all `16 D` pair counts and the multiplicities
  agree, the classes differ, and both words are outside `H_chain`;
* `[F]` the no-singleton homometry: the `L = 8` pair and the `L = 20`
  classical pair, all pairs at all lags equal, distinct classes, no
  singleton;
* `[G]` statement pins with a semantic parser: the displayed constants
  (`D` cutoff, `10^5`, `10^13`, `48001`, tag `25`, `2^4149`, `2^205`,
  `2^210`, `N_q^G`, `10^18`), each pinned with its occurrence count, and the
  scope tokens (O4 OPEN, E22, unaudited, exactly `eps = 1/20`); `15`
  statement-level mutations of the note text are applied one at a time and
  all are rejected.

The finite checks are evidence for the displayed instances only; the
general statements are the proofs of Sections 2-9.

Counts at this commit: `27979` exact checks in the default run (about `9` s),
`28140` with `--mutations` (about `9` s), `83183` with `--long` (about `17` s),
well under `100` MB and far under the default `20`-minute budget.

## 12. Honesty

**Proved here** (from the literal read law and the labelled audited
imports): Theorems 3.1, 4.1, 5.1, 6.2; Propositions 3.2, 9.1, 9.2;
Lemmas 6.1, 7.1, 7.2, 8.1, 8.2; Theorems 7.3, 8.3.

**Computed exact** (evidence only): the verifier blocks `[A]`-`[F]`.

**Imported audited:** Section 1 at the stated scopes, with the repairs in
force.

**Open:** Section 10, E22 as a whole, and O4. **This note is not
independently audited and not Lean-checked. No leaf is upgraded; O4 stays
OPEN; `(Info-Upper)` stays a conjecture; no general lower bound and no
milestone completion is claimed.**

## 13. Repairs applied by the independent audit

> **Repair R-O4PC-4 (2026-12-21, audit).** The target wrote
> `H_adm(D) subset H_chain(D)`, described `H_adm(D)` as "the subclass in
> which `|A(S)| = 1`", and said the abstract "enlarges ... from `H_adm(D)`
> to `H_chain(D)`". All three are false: `H_adm(D)` does not require
> `|A(S)| = 1`, and at `L = 2002`, `D = 1000` the word `C` at `0`, `G` at
> `1001`, `A` elsewhere is in `H_adm(D)` (anchor `C`, background `G`) but not
> in `H_chain(D)` (its singletons are `1001` apart). Proposition 9.1,
> Definition 2.1, the Result bullet, the abstract, the verifier description
> and the Ledger Result row (`H_chain(D) supset H_adm(D)`) are narrowed;
> `H_chain(D) \ H_adm(D)` is still nonempty (Proposition 9.2).

> **Repair R-O4PC-5 (2026-12-21, audit).** The (I-REG) row and the
> registration bullet said tag `23` was an audited registration. R-O4NP-9
> (in force) records tags `21`, `22` as audited and tag `23` as the only
> unaudited registration of that line; tag `24` is registered by the
> unaudited higher-order note. The row and the bullet are corrected.

> **Repair R-O4PC-6 (2026-12-21, audit).** The Result bullet for obstruction
> II said "all their multiplicities are at least `2`". The exact vectors are
> `(5,3,0,0)` at `L = 8` and `(14,0,0,6)` at `L = 20`: the letters `G`, `T`
> resp. `C`, `G` have multiplicity `0`. Narrowed to "no multiplicity equals
> `1`".

> **Repair R-O4PC-7 (2026-12-21, audit).** Theorem 6.2 said the selector is
> correct "at every `B >= L`" on `U_aud''' u WIDE2 u H_chain(D)`. Those home
> classes are length-`L` classes, and the slice union of the two anchor
> branches also contains `H_adm(D)`; the statement is narrowed to
> `(U_aud''' u WIDE2 u H_adm(D) u H_chain(D)) cap {|S| = L}`. The `B > L`
> half is the separate `(P-sound)` clause (Theorem 5.1).

> **Repair R-O4PC-8 (2026-12-21, audit).** Section 12 listed "Theorem 6.3";
> the note has no Theorem 6.3 (the registration is Theorem 6.2).

> **Repair R-O4PC-9 (2026-12-21, audit).** The obstruction bullets are
> narrowed to the exact-estimate-branch model of Theorems 7.3 and 8.3: the
> full pair pattern "does not decode" and the connectivity condition "cannot
> be dropped" only in that model; a different statistic is not excluded.

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4 (E22): can the
  audited anchor decoder `ADM` on `H_adm(D)` be extended to a larger home
  class of the parts of E22 outside `H_adm(D)` with `(P-complete)` at a
  constant times `N*`, slice `(P-sound)` and full `(P-sound)`, or where
  exactly does the extension stop?
- **Result.** Yes to the connected-anchor class: `ADM2` is `(P-complete)`
  on `H_chain(D)` (which meets `H_adm(D)` without containing it) at `10^13 N*`, slice
  `(P-sound)` for every truth, full `(P-sound)` at `2^205`/`2^210`, work
  `48001 nL`, registered at tag `25` with `k = 8`, `s = 4`, `C = 2^4149`.
  The extension stops exactly at two exact obstructions: disconnected
  singleton components are indistinguishable by the `D`-bounded pair
  counts (Theorem 7.3), and the no-singleton part is indistinguishable by
  the full pair pattern at all lags (Theorem 8.3).
- **Epistemic class.** Analytical research note: new lemmas and theorems
  proved from audited imports, with exact finite verification; not
  Lean-checked; unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`, `L >= 2000`; `D(L) in {1000, 2000}`; `u >= 3`; Definition P/V;
  the imports of Section 1 at their audited scopes with their repairs in
  force. No claim removed by an earlier audit is reintroduced (the
  antipodal position is counted once, `D(L)` is the merged convention, the
  repeated-anchor statement is not used).
- **Evidence.** Sections 2-9; `verify_506_x10_o4_pcomp.py` (blocks
  `[A]`-`[G]`, the exhaustive census in `[C]`, the exact instances in
  `[D]`-`[F]`, and the statement-level mutations under `--mutations`).
- **Failed approaches.** The single anchor is the limit of the pair-count
  method in two independent directions, both recorded exactly: the
  component shift (Section 7) and the no-singleton homometry (Section 8).
  A repeated anchor of multiplicity `3` is already ambiguous at the full
  pair pattern (x10-o4-dec Proposition 9.4); here the multiplicity-`2`
  no-singleton case is added. Growing the lag bound with `L` stays outside
  the `O(nL)` budget (x10-o4-next Theorem OBS, x10-o4-grow Theorem
  GROW-IMP, imported audited).
- **Recommended next packet.** (i) An independent audit of this note
  (the connectivity placement, the merge rule, the tag-`25` transfer and
  the two obstructions). (ii) A decoder for the residual using a statistic
  beyond the pair pattern at the slice: order-`k` separation on
  `RES \ H_R1` (the slice and ho2 lines) or a certified `10`-mer
  classification on `NP1-home` (the ho line, `RIG` refuted in its audited
  interface form). (iii) The `L in [400, 2000)` range of the slice. (iv)
  The `B > L` slice half (O5/E23).
- **Branch and commit.** `research/506-s50-o4pcomp-20261221`, based on
  `origin/optimal-noisy` (`68808b0c`); signed commits per `AGENTS.md`,
  pushed by the ssh URL.
