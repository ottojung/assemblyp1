# The `L in [400, 2000)` range of the `X10'` slice: exactly which steps need `L >= 2000`, and the anchor decoder extended to `400 <= L < 2000` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **research note; partial and unaudited.** It works in the slice
`B = L` (`h = L`) of the `X10'` decoder remainder E22 of leaf O4, in the
range `400 <= L < 2000` that the merged O4 line repeatedly left
unattempted. It (1) states exactly what the merged record claims there and
which steps of the decoder proofs are gated at `L >= 2000`, with the exact
reason for each; (2) records the exact failure of the literal `D(L) = 1000`
extension at `L = 400`; (3) extends the anchor decoder `ADM` to
`400 <= L < 2000` with `D(L) = floor(L/2)`: the pair-variance and gate
lemmas are re-proved at `L >= 400`, the home class is proved to be exactly
the words with a letter of multiplicity `1`, and the decoder is
`(P-complete)` on it at `10^5 L(u+5) <= 10^13 N*(B,L,2^-v)`, slice `(P-sound)` at
`10^13 N*(L,L,2^-v)` and worst-case `O(nL)` under the envelope `n >= L`; (4) records that this does
**not** close the range: an explicit piece member at `L = 400` with no
singleton letter is blind to every fixed-width spectrum up to width `90`.
It is **not** a closure: O4 stays **OPEN**, E22 stays **OPEN**, and no
milestone is completed. Not Lean-checked. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No general lower bound is
claimed.

Session 50, 2026-12-22, branch `research/506-s50-o4range-20261222`, based on
`origin/optimal-noisy` (`fe45a2b0`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works in the slice `B = L` and touches only the `B = L`
decoder remainder E22 of leaf O4.

Companion exact verifier:
[verify_506_x10_o4_range.py](verify_506_x10_o4_range.py) (standard library
only; exact integers and `fractions.Fraction`; no randomness; no floating
point in any decision; `--long` widens the exhaustive censuses; the semantic
mutation block runs by default).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force), **computed
exact** (exact bounded computation; evidence only for the displayed
instances), **computed float** (evidence only), **open**, **conjecture**
(labelled; none is used as a premise).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`alpha = 1/60`, `beta = 14/15`, `L >= 400`, `u >= 3` an integer,
`b = ceil(log2 L)`, `t = log2(1/delta)`, `ti = ceil(max(3,t))`, and `C_506`,
`N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). At `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC).

* **What is claimed at `L in [400, 2000)`, exactly (Section 1).** The slice
  of E22 is `R0 = {h = L}`, `L >= 400` (for `L < 400` the `SHORT` tag `10`
  handles it). Every merged anchor/pair branch is gated at `L >= 2000`:
  `PAIRWG`/`PAIRWG2` (tag `15`), `ADM`/`ADMG` (tag `21`), `PAIR300`/`H_300`,
  `NP1-home` (defined only for `L >= 2000`), `WIDE2` and `H_adm(D)`.
  Consequently the current composition has `k = 5` at `400 <= L < 2000`
  (`k = 6` at `L >= 2000`, `k = 2` below `400`) and the `L in [400, 2000)`
  range has no branch beyond the general tags. The steps that genuinely need
  `L >= 2000` in the `ADM` proof are the lag cap `D(L) <= L/2` (with
  `D(L) = 1000` for `2000 <= L < 4000`) and the audited pair variance
  `Var(Z_d) <= 1002/L`; the proof of the gate lemma merely uses
  `L > 1024` as a sufficient condition for `ln L > 2`, which already holds
  at `L = 400` (`e^2 < 400`).
* **The literal extension fails, exactly (Proposition 1.3).** Keeping
  `D = 1000` at `L < 2000` violates `d <= L/2`. At `L = 400` the displayed
  variance bound of the merged proof is already above `1002/L` at `d = 304`
  (`2897/1152 = 2.5147... > 501/200 = 2.505`) and reaches `39801` at
  `d = 399`; it is above the target for exactly `L = 400..1640` (at some
  `d <= min(1000, L-1)`). This obstructs the displayed proof, not the
  variance inequality itself (at `d = 399` the statistic is an average of
  one-indicator terms, so `Var <= 1/4` trivially).
* **The anchor decoder extends (Theorems 2.4, 2.5; proved here).** With
  `D_ext(L) = min(1000, floor(L/2))` for `400 <= L < 2000` (the merged `D(L)`
  is kept at `L >= 2000`),
  `H_adm(D_ext) = {S of length L : some letter of S has multiplicity 1}`
  exactly (Lemma 2.3), and `ADM_ext` is `(P-complete)` on it at
  `N_q = 10^5 L(u+5) <= 10^13 N*(B,L,2^-v)`, slice `(P-sound)` for every
  truth at `10^13 N*(L,L,2^-v)`, and worst-case at most `23977 nL + O(L^2) =
  O(nL)` under the envelope `n >= L`. Composed at tag `27` (free), the
  selector at `400 <= L < 2000` has `k = 6`, `s = 4`, `u = ti+4`, the same
  constant `C = 2^4149`, slice `(P-sound)` and correctness on
  `U_aud''' u {singleton-letter words}` (Theorem 2.5).
* **Not a closure (Section 3).** At `L = 400` the block pair with gaps
  `(90,92,94,108)` is a primitive pair in `RES \ H_R1` with distinct classes,
  counts `(384,8,8,0)` (no singleton letter) and identical cyclic `j`-window
  multisets for every `j <= 90` (first separating width `94`). So `ADM_ext`
  does not decode the piece there and no branch whose word-side data are a
  function of the `j`-window multiset for a single `j <= 90` separates it.
  The no-singleton part of `[400, 2000)`, the other
  two E22 pieces, the general `H_10` clause and the `B > L` slice half
  (O5/E23) remain **open**.

O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not complete;
`(Info-Upper)` stays a **conjecture**.

## 1. What the merged record claims at `L in [400, 2000)`, exactly

This section states merged facts and proves only the two lemmas and the
proposition at its end.

**The slice.** E22 is the `B = L` decoder remainder of `X10'`; the slice is
`R0 = {h = L}`, `L >= 400`, and `L < 400` is covered by the `SHORT` tag `10`
([m2-gap-map-506.md](m2-gap-map-506.md) O4 entry; [x10-decoder-506.md](x10-decoder-506.md) Section 7).

**The `L >= 2000` gates, with the exact reason.** Each row is a merged
statement; the reason column is what the source says.

| Object | Gate | Why `L >= 2000` |
|---|---|---|
| `D(L)` of the pair scan | `D = 1000` at `2000 <= L < 4000`, `2000` at `L >= 4000`, and `D(L) <= L/2` | the merged lag bound is defined by these cutoffs ([x10-o4-next-506.md](x10-o4-next-506.md) Definition 3.1); the variance proof needs `d <= L/2` (Lemma 4.1 there) |
| pair variance `(I-PAIR-VAR)` | `Var(Z_d^{a,c}) <= 1002/L`, `L >= 2000`, `d <= D(L)` | audited statement at that scope ([x10-o4-next-506.md](x10-o4-next-506.md) Lemma 4.1 + review) |
| gate lemma | `10^5 L(v+2) <= 10^13 N*` for `L >= 2000` | its proof derives `ln L > 2` from `L > 1024` ([x10-o4-next-506.md](x10-o4-next-506.md) Lemma 4.3); the conclusion already holds at `L >= 400` |
| `ADM`, `H_adm(D)`, `check_ADM` | `L >= 2000` | definitions and branch gate ([x10-o4-dec-506.md](x10-o4-dec-506.md) Definitions 4.1, 4.2, 8.1; Theorem 8.1) |
| `PAIRWG2`, `ADMG` scheduling | `L >= 2000` | the branch gates; hence `k = 5` at `400 <= L < 2000` ([x10-o4-adm-506.md](x10-o4-adm-506.md) Section 4.1; [x10-o4-reg-506.md](x10-o4-reg-506.md) `(I-CUR)`; repair R-O4A-4) |
| `NP1-home` | `L >= 2000` | it is defined for `L >= 2000` only ([x10-o4-np1-506.md](x10-o4-np1-506.md) Section 2; [x10-o4-resid-506.md](x10-o4-resid-506.md) Section 5) |
| `WIDE2`, `H_300` | `L >= 2000` | the classes of [x10-o4-next-506.md](x10-o4-next-506.md) Section 2.1, [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) Definition 3.1 and [x10-o4-hguard-506.md](x10-o4-hguard-506.md) |

At `L >= 2000` the composition is `k = 6` (five branches of `(I-CUR)` plus
`PAIRWG2`) before tag `21`, and `k = 7` with tag `21`; at `400 <= L < 2000`
it is the five branches of `(I-CUR)`. The tags not gated at `2000` by the
table include the shared `0`-`9`, tag `13` (`H_T`) and tag `22` (`out22`,
`L >= 400`, slice `(P-sound)` on the repaired `E(T_S) <= 1` scope,
`(P-complete)` on `E <= 1`). Nothing in the merged
record is a decoder of the whole slice at `400 <= L < 2000`.

**Lemma 1.1 (reversal; proved here).** *For every circular word `S` of length
`L` and `1 <= d < L`: `N_d(a,c;S) = N_{L-d}(c,a;S)` for every ordered pair
`(a,c)`.*

*Proof.* The map `p -> p + d` is a bijection from
`{p : S_p = a, S_{p+d} = c}` to `{q : S_q = c, S_{q + (L-d)} = a}`. `[]`

**Corollary 1.2 (redundancy; proved here).** *The whole cyclic pair-count
table of `S` is determined by its entries at `1 <= d <= floor(L/2)`.*

*Proof.* For `d > L/2` apply Lemma 1.1 with `L - d < L/2`; at `d = L/2`
(L even) the lag is kept. `[]`

**Proposition 1.3 (the literal `D = 1000` extension does not follow;
proved here, computed exact).** *Let `L < 2000` and keep `D = 1000` (with
`d` restricted to `1 <= d < L`). Then `D > L/2`. At `L = 400` the displayed
bound of the merged variance proof,
`3/(4(L-d)) + (1/4)(d/(L-d))^2`, first exceeds `1002/L` at `d = 304`:
`2897/1152 = 2.5147... > 501/200 = 2.505`; at `d = 399` it equals `39801`.
The bound exceeds `1002/L` for exactly `L = 400..1640` (for some
`d <= min(1000, L-1)`), with the boundary values
`L = 1640`: `3131/5120 > 501/820`, and `L = 1641`: `1001923/1643524 <
334/547`.*

*Proof.* `D = 1000 > L/2` for `L < 2000`. The evaluations are exact
rational arithmetic (verifier [A]); the scan over `L` is exhaustive. The
bound is a *displayed upper bound* in the proof, so exceeding the target
refutes that proof step only; the variance inequality itself is not
refuted (for `d = L-1` the statistic is `(1/1)` times a one-indicator mean,
whose variance is at most `1/4 <= 1002/L` at `L <= 4008`). `[]`

The exact reason `D <= L/2` is needed: the conditional mean of `Z_d` is an
average over a cyclic arc of length `L-d`, so its range is `d/(L-d)`; the
Popoviciu term is `(1/4)(d/(L-d))^2`, and only `d <= L/2` bounds it by
`1/4` and the conditional variance term by `3/(2L)`.

## 2. Extending `ADM` to `400 <= L < 2000`

Keep the notation of [x10-o4-dec-506.md](x10-o4-dec-506.md) Section 2:
`Z_d^{a,c}(Y) = (1/(L-d)) #{i in [0, L-d-1] : Y_i = a, Y_{i+d} = c}`,
`X_a(Y) = (1/L) #{i : Y_i = a}`, averaged over the `n` reads. For a
circular word `S`, `N_d(a,c;S)` is the whole cyclic count of Lemma 1.1.

**Definition 2.1 (the extended lag).** For `L >= 400`,

```
D_ext(L) = min(1000, floor(L/2))          for 400 <= L < 2000,
D_ext(L) = D(L) = 1000 (2000 <= L < 4000), 2000 (L >= 4000).
```

So `D_ext(L) <= L/2` for every `L >= 400` and `D_ext(L) <= 2000`.

**Definition 2.2 (the extended class and decoder).** `H_adm^ext(D_ext)` is
Definition 4.1 of [x10-o4-dec-506.md](x10-o4-dec-506.md) read with
`D = D_ext` and `L >= 400`; `ADM_ext` is Definition 4.2 read with `D_ext`
and the abstention cap `L < 400` (instead of `L < 2000`); `VERIFY^{ADM_ext}`
recomputes it.

**Definition 2.3 (tag `27`, `ADME`).** The payload is `(27, g, c, x)` with
`c` the sparse `L`-window multiset of `g` and `x` a letter. After the shared
envelope and core (saturated header caps first), `check_27` rejects unless
`L >= 400`, `|g| = L`, `x` is a letter and the caps of the shared core hold;
it recomputes `ADM_ext` on the reads and rejects unless that outputs exactly
`[g]` with certificate `x`; then it runs `Psi_long(Y_1..Y_n, g, u+3)` and
accepts iff the guard accepts. `ADME_u` is `ADM_ext` followed by that guard,
and `VERIFY_u` at tag `27` is `check_27`. Tag `27` is free: the merged prose
registry uses `0`-`26` (`0`-`9` shared, `10`-`20` the decoder line, `21`
`ADMG`, `22` `out22`, `23` `out_23`, `24` `HOM10`, `25` `ADM2`, `26`
`WPS`).

**Lemma 2.1 (pair variance at `L >= 400`; proved here from the read law).**
*Let `400 <= L < 2000`, `1 <= d <= D_ext(L)`, and let `Z = Z_d^{a,c}`. Then
`Z in [0,1]` and `Var(Z) <= 1002/L`.*

*Proof.* Given the start `x`, indicators at distance `d` are the only
covariant ones, so `Var(Z|x) <= 3/(4(L-d))` (wide-note Lemma 2.2, as
re-derived in [x10-o4-next-506.md](x10-o4-next-506.md) Lemma 4.1). The
conditional mean is an average of `v_p in [0,1]` over a cyclic arc of length
`L-d`, hence lies in an interval of length `d/(L-d) <= 1` (as `d <= L/2`);
Popoviciu gives `Var_x(E[Z|x]) <= 1/4`. Also
`3/(4(L-d)) <= 3/(2L)`. Therefore
`Var(Z) <= 3/(2L) + 1/4 <= 1002/L`, since the last inequality is
`1/4 <= 1000.5/L`, i.e. `L <= 4002`, and `L < 2000`. `[]`

*Exact values.* The slack `1002/L - (3/(2L)+1/4)` is positive on the whole
range and minimal at `L = 1999`, where it is `2003/7996 = 0.2505...`
(verifier [A]).

**Lemma 2.2 (gate at `L >= 400`; proved here from (I-PV), (I-LN2)).** *For
`400 <= L < 2000`, `v >= 3` and every `B >= L`:
`10^5 L(v+2) <= 10^13 N*(B,L,2^-v)`.*

*Proof.* `N*(B,L,2^-v) >= N*(L,L,2^-v) >= 10^-8 L(v + ln L)` by (I-YARD)
and monotonicity. `e < 2.72` gives `e^2 < 7.4 < 400`, so `ln L > 2` for
`L >= 400`; hence `10^-8 L(v+ln L) >= 10^-8 L(v+2)` and
`10^13 * 10^-8 = 10^5`. `[]`

The merged gate proof's `L > 1024` is thus only a sufficient condition,
not a real restriction.

**Lemma 2.3 (the home class at `D_ext`; proved here).** *For
`400 <= L < 2000`,*

```
H_adm^ext(D_ext(L)) = { S : |S| = L and some letter of S has multiplicity 1 }.
```

*Proof.* Since `D_ext = floor(L/2)` is the largest cyclic distance in `Z_L`,
every position is within `D_ext` of every anchor; the class condition is
therefore automatic once a singleton anchor exists, for any background `b`
(including a letter of multiplicity `0`). Conversely the class is contained
in `H_10`, whose words have a singleton anchor by the first clause of
Definition 4.1. A word with a singleton letter is primitive (a nontrivial
period would multiply every multiplicity by the period count), so the two
sides agree. `[]`

**Lemma 2.4 (exact counts; proved here from (I-MEAN)).** *On the good
event `E_v` of Definition 3.1 of [x10-o4-dec-506.md](x10-o4-dec-506.md) read
with `D_ext`, the multiplicity vector and every `N_d(a,c)`, `1 <= d <=
D_ext`, are recovered exactly by the nearest-integer rules; by Corollary 1.2
this is the whole pair-count table.*

*Proof.* `2 tau_L = beta/L` and `2 tau_P = beta^2/L` are exact (Lemma 3.1 of
[x10-o4-adm-506.md](x10-o4-adm-506.md)); the mean formulas are (I-MEAN),
which holds for every `1 <= d < L`, and two distinct integers differ by at
least one spacing. `[]`

**Lemma 2.5 (concentration at `L >= 400`; proved here from (I-BERN),
(I-LN2), (I-LET-VAR), Lemma 2.1).** *For `v >= 3` and `n >= 10^5 L(v+2)`,
`P[E_v^c] < 2^-v`.*

*Proof.* The union bound is over `4 + 16 D_ext <= 4 + 16*999 = 15988 <
2^16` statistics. Bernstein with `s = 1002` (Lemma 2.1) and `c = 98/225`
gives the coefficient `2401/25366800`; the exponent comparison is
`10^5 (2401/25366800)(v+2) > (7/10)(v+17)` at `v >= 3` (at `v = 3`:
`1200500000/25366800 = 47.3... >= 14`, slope `> 7/10`). `[]`

**Theorem 2.4 (`ADM_ext` at `400 <= L < 2000`; proved here from the read
law and the imports `(I-PV)`, `(I-SPEC)`, `(I-YARD)`, `(I-MEAN)`,
`(I-LET-VAR)`, `(I-BERN)`, `(I-LN2)`).** *Let `400 <= L < 2000`, `u >= 3`,
`v = u+3`.*

1. *(P-complete) For every `S` with a singleton letter, every `B >= L` and
   every `n >= N_q := 10^5 L(u+5)`, `ADM_ext` returns a
   `VERIFY^{ADM_ext}`-accepted rotation of `S` with probability at least
   `1 - 2^-u`, and `N_q <= 10^13 N*(B,L,2^-v)`.*
2. *(P-sound) For every `S in C_506(L)` and every
   `n >= 10^13 N*(L,L,2^-v)`, the probability that `ADM_ext` outputs a
   `VERIFY^{ADM_ext}`-accepted word that is not a rotation of `S` is at most
   `2^-v`.*
3. *(Work) `ADM_ext` is deterministic, length-blind and uses at most
   `24 D_ext nL + O(nL + L^2) <= 23977 nL + O(L^2) = O(nL)` word-RAM work
   under the envelope `n >= L`.*

*Proof.* (1) On `E_v` (probability `>= 1 - 2^-v` by Lemma 2.5) the counts are
exact (Lemma 2.4). Let `x` be a singleton anchor of `S`. Every occurrence `p`
of `y` is within `D_ext`, so it is placed once: `p = x+d` contributes to
`N_d(x,y)`, `p = x-d` contributes to `N_d(y,x)` as position `L-d`, and at
`d = L/2` the two directions name the same position, counted once (the
ordered counts agree there by the antipodal symmetry of the cyclic counts).
Hence `P_y` is exactly the occurrence
set of `y`, `|P_y| = m_y`, `U` is empty, and the Fill rule
`1 + sum_y m_y = L` holds; the output is `S` rotated to put `x` at `0`.
Lemma 2.2 gives the gate.
(2) On `E_v` suppose the anchor `x` is not bad and produces `g`. Every placed
position is a true position of its letter (the counts `N_d` are the true
ones), positions are distinct, and in the case `U = {b}` the unplaced
positions are exactly the remaining `b` occurrences; so `g = S` rotated.
Hence a wrong accepted output can occur only on `E_v^c`, probability
`2^-v`.
(3) One anchor scans `3` letters times `2` directions times `D_ext` lags at
`<= L` positions per read: `6 D_ext nL`; at most four anchors give
`24 D_ext nL <= 23976 nL`, plus `nL` letter counts and `O(D_ext + L)`
placement. `[]`

**Theorem 2.5 (selector composition at `400 <= L < 2000`; proved here from
`(I-CUR)`, `(I-SEL)`, `(I-SHARED)`, `(I-SHIFT)`, `(I-GUARD-C)`, `(I-YARD)`
and Theorem 2.4).** *Register `ADME` (Definition 2.3) at tag `27`,
scheduled iff `400 <= L < 2000` and the `FULLREAD` gate
`n >= G_= L(ti+b)` holds. At `400 <= L < 2000` the family is the five
branches of `(I-CUR)` plus `ADME`, so `k = 6`, `s = 4`, `u = ti+4`, and the
composed constant stays `C_0^comp = 2^4148`, `C = 2^4149`. Then for
`0 < delta <= 1/8` and `n >= 2^4148 N*(L,L,delta)`:*

1. *the selector's slice `(P-sound)` holds: the probability that it emits a
   `VERIFY_u`-accepted non-rotation is at most `k 2^-u <= 2^-ti <= delta`;*
2. *it is correct on `(U_aud''' u {S : |S| = L, some letter of S has
   multiplicity 1})`: the probability that its output is not a rotation of
   the truth is at most `delta`.*

*Proof.* The bookkeeping of [x10-o4-adm-506.md](x10-o4-adm-506.md) Lemma
4.1 with `k = 6`: `(k+1) 2^-u = 7 * 2^{-(ti+4)} = (7/16) 2^-ti <= 2^-ti`;
`125*2^205 <= 2^4148` and `125*10^18 <= 2^4148`; `(I-SHIFT)` turns
`N*(delta)` into `N*(2^-u)` up to the factor `125` (`u - t <= 5`). The
dispatch gate follows from `n >= 2^4148 N* >= 2^4120 L(t + ln L)` and
`ti+b <= t+2+(3/2)ln L <= 2(t+ln L)` (as `t >= 3`), so
`10^5(ti+b) <= 2*10^5(t+ln L) <= 2^4120(t+ln L)`; the guard needs
`v + ln L = ti+7+ln L <= 4(t+ln L)` and `4*2^29 <= 2^31 <= 2^4120`. Each
branch's `(P-sound)` transfers by `(I-SHARED)`; `ADME`'s is Theorem 2.4(2)
and its `(P-complete)` is Theorem 2.4(1). `[]`

> **Repair R-O4RG-2 (2026-12-22, independent audit).** The target displayed
> `n >= 2^4148 N* >= 2^4140 L(t + ln L)` (twice, for the dispatch gate and
> the guard). The second inequality is false: `(I-YARD)` gives
> `N* >= 10^-8 L(t+ln L)` and `2^4148 10^-8 = 2^4121.4... < 2^4140`
> (`2^4148/2^4140 = 2^8 = 256 < 10^8`). The true bound is
> `n >= 2^4120 L(t+ln L)` (`2^28 > 10^8`), and the conclusions are
> unchanged: `2*10^5 <= 2^18 <= 2^4120` and `2^31 <= 2^4120`. The verifier
> of this audit checks both the false display and the repaired one exactly.

> **Repair R-O4RG-1 (2026-12-22, independent audit).** The Status line and
> the ledger's Result row abbreviated the work claim to `O(nL)`. Theorem
> 2.4(3) proves `O(nL)` only under the envelope `n >= L` (the placement term
> is `O(L^2)`, which the envelope absorbs), which is the guard the selector
> has; both places now state the envelope. Nothing else changes.

## 3. What remains in the range, and an exact piece witness at `L = 400`

**Proposition 3.1 (a no-singleton piece member at `L = 400`, blind to every
fixed-width spectrum up to `90`; proved here + computed exact).** *Let
`L = 400`, `(g_0,g_1,g_2,g_3) = (90,92,94,108)`,

```
S  = A^{g_0} C^4 A^{g_1} C^4 A^{g_2} G^4 A^{g_3} G^4,
S' = A^{g_0} C^4 A^{g_1} G^4 A^{g_2} C^4 A^{g_3} G^4.
```

*Then `S, S'` are primitive, in distinct rotation classes and in
`RES \ H_R1`; `counts(S) = counts(S') = (384,8,8,0)` (no singleton letter),
so neither is in `H_adm^ext(D_ext)`; and their cyclic `j`-window multisets
agree for every `1 <= j <= 90`, while `j = 94` separates them.*

*Proof.* The `j`-window equality for `j <= min_i g_i = 90` is Theorem 2.1
of [x10-o4-resid-506.md](x10-o4-resid-506.md) (audited, R-O4RS in force):
a window of length `j <= min g_i` meets at most one block and the two words
have the same two `C^4` and two `G^4` blocks. Primitivity and distinct classes
are the block-letter argument of the same theorem (`CCGG` versus `CGCG`).
The `RES \ H_R1` membership uses the arguments of its Theorem 2.2 at the new
length: no multiplicity is `1`, `2` or `3`; `A^8` is a `9`-mer (gaps exceed
`8`) with two `A^8 C` and two `A^8 G` non-loop out-edges, so `R1mult` fails
and `H_V` (contained in `R1` for `L >= 100`) fails; `H_ACAG^bal` needs blocks
of length `>= ceil(L/8) = 50` but all blocks have length `4`; `NP1-home` is
defined only for `L >= 2000`, so it is vacuous here; every `9`-mer has
multiplicity at least `2` (the verifier finds `25` distinct `9`-mers with
minimum multiplicity `2`), so no `9`-mer is unique and `A_dag`'s admission
fails; and the `C`-`G` and `G`-`C` pair counts differ at lag `91`, so the
`REFL` reading `[rev S]` in the pair class of `S` (an interpretation,
R-O4RS-6 in force) excludes it. The finite items (counts, primitivity,
`D_q` at the divisors, the `A^8` successors, the minimum `9`-mer
multiplicity, the pair-count difference, the window equality up to `90` and
the first separating width `94`) are checked exactly in verifier [D]. `[]`

So at `L = 400` the extended anchor branch covers exactly the singleton-letter
words and stops; the fixed-width spectrum route stops at width `90` on an
explicit piece member; and the no-singleton part of `[400, 2000)` is open.
The other two pieces of E22, the general `H_10` clause, and the `B > L` slice
half (O5/E23; guard half `Psi_long` is E20 PROVED-AUDITED) are unchanged.

## 4. What is proved and what remains for O4

**Proved or computed exact in this note.** Lemma 1.1, Corollary 1.2,
Proposition 1.3 (exact values), Lemmas 2.1-2.5, Theorems 2.4-2.5, and the
`L = 400` instance of Proposition 3.1.

**Imported audited.** The definitions of the piece and classes, `(I-PV)`
(including monotonicity of `N*` in `B`), `(I-SPEC)`, `(I-YARD)`,
`(I-MEAN)`, `(I-LET-VAR)`, `(I-BERN)`, `(I-LN2)`,
`(I-CUR)`, `(I-SHIFT)`, the guard, the shared verifier and selector, and the
`ADM` theorems at their `L >= 2000` scope (with R-O4D-1--R-O4D-7,
R-O4A-1--R-O4A-6, R-O4RS-1--R-O4RS-9, R-O4K-1--R-O4K-11,
R-O4WH-1--R-O4WH-8, R-O4E1-1--R-O4E1-8, R-O4S2-1--R-O4S2-6,
R-O4SL-1--R-O4SL-7, R-O4NP-1--R-O4NP-9, R-O4H-1--R-O4H-9,
R-O4H2-1--R-O4H2-6, R-O4PC-1--R-O4PC-10, R1-R4 of x10-o4-next and R1 of
x10-o4-wide in force).
The repaired notes are unaudited.

> **Repair R-O4RG-3/4/5 (2026-12-22, independent audit).** The import
> sentence is completed with the repair families actually in force for the
> merged notes it cites (R-O4SL, R-O4NP, R-O4H, R-O4H2, R-O4PC, R1-R4 of
> x10-o4-next, R1 of x10-o4-wide) and with `N*` monotonicity in `B`, which
> Lemma 2.2 uses. The Section 1 table now cites `D(L)` to Definition 3.1 of
> x10-o4-next (not Lemma 4.1) and `H_300` to Definition 3.1 of
> x10-o4-nonloc (the hguard note only guards `PAIR300`). The tag-`22`
> sentence now distinguishes the slice `(P-sound)` on `E(T_S) <= 1`
> (R-O4SL-3) from the `(P-complete)` on `E <= 1` (R-O4E1-2), so it cannot be
> read as a `(P-complete)` at `E(T_S) <= 1`, which the e1 audit refuted.
> Nothing is upgraded.

**Open.** The no-singleton part of `[400, 2000)`; the rest of
`RES \ H_R1`; the `SUPERLIN` piece and `NP1-home \ VC`; the general `H_10`
clause; the full `(P-sound)` for `B > L` (O5/E23). O4 stays **OPEN**: the full
statement (an `O(nL)` slice decoder with a `VERIFY_u` certificate on all
three E22 pieces plus full `(P-sound)` uniformly in `B >= L`) is not proved
and not audited. E22 stays **OPEN**; milestone 2 is not complete;
`(Info-Upper)` stays a **conjecture**.

## 5. Finite verifier

`python3 docs/research/verify_506_x10_o4_range.py` (standard library only;
exact integers and `Fraction`s; no randomness; no floating point in any
decision; `--long` widens the exhaustive censuses; the mutation block runs by
default; every total is asserted and every block failure is fatal):

* [A] the range arithmetic: for every `L = 400..1999`, `D_ext(L)`,
  `D_ext <= L/2`, `24 D_ext + 1 <= 48001`, `4 + 16 D_ext < 2^16`, and the
  exact variance slack `1002/L - (3/(2L)+1/4) >= 0` (minimal at `L = 1999`,
  `2003/7996`); the exact literal-`D` failure scan (first `d = 304` at
  `L = 400`, `2897/1152 > 501/200`; worst `39801`; exact boundary
  `L = 1640`/`1641`).
* [B] the exact mean at `d = L/2` for every word of a small alphabet and
  every ordered pair, by summing the channel over all starts, against
  `(1/L)[alpha^2 L + alpha beta(m_a+m_c) + beta^2 N_d]`; and Lemma 1.1 on
  every word and lag.
* [C] the class identity of Lemma 2.3 exhaustively on binary words
  `L = 4..12` and DNA words `L = 4..7` (primitive words only; the counts of
  singleton-letter words are pinned).
* [D] the reconstruction census: for every primitive binary word `L = 2..12`
  and DNA word `L = 2..7`, `ADM_ext` on the exact counts is sound (any
  output is the truth's class) and complete on singleton-letter words; the
  semantic mutants `antipodal_twice`, `d_minus_1`, `fill_majority` and
  `fill_anchor` each fail on at least one instance; the `L = 400` block pair
  data of Proposition 3.1 (counts, primitivity, `D_q`, `A^8` successors,
  minimum `9`-mer multiplicity, pair difference, `j`-window equality up to
  `90`, first separating width `94`).
* [E] the real-scale instances: `L = 400` with `A^399 C` (decode through
  `D_ext = 200`, the antipodal lag `200` counted once) and `A^200 C^200`
  (primitive, no singleton, outside the class); `L = 401` with `A^400 C`;
  and `L = 1999` with `A^1998 C` (decode at `D_ext = 999`).
* [F] the selector arithmetic of Theorem 2.5 (`(k+1) 2^-u <= delta`,
  the two `125` affordabilities, the dispatch and guard ratios).
* [G] exact statement pins of this note with occurrence counts and
  statement-level mutations (`O4` OPEN to CLOSED, `E22` OPEN, `eps`,
  the range, `D_ext`, the variance constant, the class identity), each
  mutation caught; and source-level mutations of the verifier's own checks.

## 6. Honesty

**Proved here** (from the literal read law and the labelled audited imports):
Lemma 1.1, Corollary 1.2, Proposition 1.3, Lemmas 2.1-2.5, Theorems 2.4-2.5
and the membership/window arguments of Proposition 3.1.

**Computed exact** (evidence only): the scans, censuses, real-scale instances
and pinned word data of the verifier.

**Imported audited:** the definitions and the list of Section 4 at their
scopes, with their repairs in force.

**Open:** the no-singleton part of `[400, 2000)`, the rest of E22, the full
`(P-sound)` for `B > L`, and O4 itself. **This note is not independently
audited and not Lean-checked. No leaf is upgraded; O4 stays OPEN; E22 stays
OPEN; `(Info-Upper)` stays a conjecture; milestone 2 is not complete.**

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice
  `B = L`: in the range `400 <= L < 2000`, state exactly what is claimed and
  which decoder steps need `L >= 2000`, and either extend them to `L >= 400`
  or give the exact obstruction with exact values.
- **Result.** The merged anchor/pair branches are all gated at `L >= 2000`;
  the `ADM` proof needs `D(L) <= L/2` and the audited pair variance, while
  its gate proof only uses `L > 1024` as a sufficient route to `ln L > 2`.
  Keeping `D = 1000` fails the displayed variance bound at `L = 400`
  (`d = 304`: `2897/1152 > 501/200`; worst `39801` at `d = 399`), for exactly
  `L = 400..1640`. With `D_ext = min(1000, floor(L/2))` the variance
  (`<= 1002/L`), the gate (`10^5 L(v+2) <= 10^13 N*(B,L,2^-v)`) and the whole `ADM`
  analysis extend to `400 <= L < 2000`; the home class is exactly the
  singleton-letter words; the decoder is `(P-complete)` there at `10^13 N*(B,L,2^-v)`,
  slice `(P-sound)`, and `O(nL)` under the envelope `n >= L`, and the selector at tag `27` has `k = 6`
  with `C = 2^4149` unchanged. The range is not closed: at `L = 400` the
  block pair `(90,92,94,108)` is a piece member with no singleton and equal
  `j`-window multisets for all `j <= 90` (first separating width `94`).
- **Epistemic class.** Analytical research note: new lemmas and theorems
  proved from the literal read law and audited imports, with exact bounded
  computation as evidence for displayed instances; not Lean-checked;
  unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; `400 <= L < 2000` (and `L >= 2000` only for the imported
  statements); `u >= 3`; Definition P/V; the imports at their audited
  scopes with their repairs in force. No claim removed by an earlier audit
  is reintroduced.
- **Evidence.** Sections 1-3; `verify_506_x10_o4_range.py` blocks [A]-[G].
- **Failed approaches.** The literal `D = 1000` scan at `L < 2000` (the
  variance proof needs `d <= L/2`); the no-singleton part of the piece by
  fixed-width spectra at `L = 400` (blind up to width `90`); the earlier
  routes of the O4 line (pair-only, `10`-mer plus fixed lags, order `<= 3`,
  the whole-read `10`-mer threshold, linear inversion) are not retried.
- **Recommended next packet.** A decoder for the no-singleton part of
  `[400, 2000)` (the `L = 400` block pair is the first witness), or an
  independent audit of the `D_ext` extension and the tag-`27` composition,
  or the `B > L` slice half (O5).
- **Branch and commit.** `research/506-s50-o4range-20261222`, based on
  `origin/optimal-noisy` (`fe45a2b0`); signed commits per `AGENTS.md`,
  pushed by the ssh URL `git@github.com:ottojung/assemblyp1.git`.
