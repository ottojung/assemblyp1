# The Fisher-information baseline for (Info-Upper) at the `B = L` slice: an exact mean lemma, the chi-square and chain obstructions, and an independent reproduction of the `e = 1` curve (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **research note; partial; independently audited 2026-12-17 with
repairs F-A1-F-A5 applied (Section 8); the repaired note is not
re-audited. (Info-Upper) is neither proved nor refuted here**, and it
stays a **conjecture** in this note; no leaf is upgraded and O4 stays
**OPEN**. What is proved is a new exact
closed-form mean lemma (Lemma F3, Section 2) and the elementary
chi-square bound `KL <= log(1+chi2)` (Lemma F1, Section 3). What is
verified finite (exact, `L <= 32`) is the mean lemma against the exact
laws, the exact diagonal KL intervals, the exact chi-square, and the
chi-square bound itself. What is computed float (`e = 1`,
`L <= 8192`) is the diagonal curve (reproducing the accepted information
note at `L = 256, 512, 1024` and extending it), the chi-square, the
per-step KL along `d`, and the per-count decomposition of the KL. The
conclusion is a precise description of what a proof of (Info-Upper)
needs and of why the three Fisher-type routes measured here do not
supply it. Not Lean-checked. Session 50, 2026-12-17, branch
`research/506-s50-o4fisher-20261212-20261217`, based on
`origin/optimal-noisy`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output). No other noise rate is considered.

Companion exact verifier:
[verify_506_x10_o4_fisher.py](verify_506_x10_o4_fisher.py) (standard
library and `fractions.Fraction` only; exact integer/rational arithmetic
with rigorous `Fraction`-interval logarithms; no randomness; `232`
checks including the text blocks).

Labels: **proved here**, **imported audited**, **verified finite**
(exact bounded computation; evidence only for the displayed instances),
**computed float** (floating-point computation; evidence only, not
exact), **heuristic** (labelled; never a premise), **conjecture**
(labelled; never a premise), **open**.

## 0. Result

The repaired SEQ-TC framework needs the information bound
(Info-Upper) `KL_e(H_{D'}, H_e) <= U/L` at the `B = L` slice
(Section 1). The two preceding notes tested it exactly at small `L`
([x10-o4-info-506.md](x10-o4-info-506.md), audited R-AUD1-R-AUD3) and
recorded two blocked routes
([x10-o4-upper-506.md](x10-o4-upper-506.md), audited U1-A1, U2-A1,
U-A2). This note records one more pass along the Fisher-information
direction, with no closure:

1. **Exact mean (proved here, Lemma F3, Section 2).** Pooled over the
   read start and orientation, for `1 <= e <= L/4` and `1 <= d <= L/2`,
   ```
   E[C_e | H_d] = (L-e) ( alpha^2 + alpha beta/2 + beta^2 ([d = e] + 1)/(2L) ),
   ```
   with `alpha = 1/60`, `beta = 14/15`. The `+1` is the reverse
   orientation: the reverse complement of `H_d` has `L-3` letters `T`,
   and its single `G` is followed at distance `e` by an `A` for every
   `e` (not only `e = 1`). Consequences: the diagonal gap against any
   `d != e` is exactly `98(L-e)/(225L) = tau_P (L-e)` (the SEQ-TC gap,
   re-derived), every off-diagonal truth has the *same* mean, and the
   mean is `~L/124.1`, not `L/3600`: the reverse orientation dominates
   it. The mean-shift Fisher baseline is therefore
   `L * Delta^2/(2 mu) ~ (98/225)^2 * 124.1/2 = 11.8`, two orders of
   magnitude below the measured `L*KL` (Section 5): the mean shift alone
   cannot explain the observed KL. (This corrects the mechanism
   heuristic of the preceding notes, which used `mu ~ L/3600`; the
   correction is only to a labelled heuristic, no theorem changes.)
2. **Chi-square (Section 3).** `KL(P||Q) <= log(1+chi2(P||Q))` is proved
   (Lemma F1, Jensen), and `chi2(Poisson(m1)||Poisson(m2)) =
   exp((m1-m2)^2/m2) - 1` (Lemma F2). The exact chi-square of the two
   diagonal laws is `0.51` to `2.02` at `L <= 32` (verified finite), and
   float `3.78, 3.63, 3.15, 2.35, 1.34, 0.51` at
   `L = 256, ..., 8192` (`e = 1`, computed float). So `L*chi2` peaks near
   `5.5*10^3` on the computed range and at those `L` the route gives a KL
   bound with a constant of that order (`10^3-10^4`, the same order as the
   plausible `U`). It does not follow that the route is unblocked in
   order: the chi-square is still `0.51` at `L = 8192` (not `o(1)`), so
   the "`Theta(1)`" reading of the preceding note is not refuted, and the
   route remains blocked in order unless `chi2 = O(1/L)`, which is not
   established. It is also blocked in practice: bounding the chi-square
   uniformly requires the same full-law control as the KL itself, and no
   such bound is available.
3. **Chain along `d` (Section 4).** For `e = 1` the per-step KLs are
   `0.32`-`0.81` for the step `(1,2)` (`0.54`-`0.81` only for
   `L = 64..512`; it falls to `0.5001` and `0.3151` at `L = 1024, 2048`,
   repair F-A3), `~10^-7` for `(2,3)` and `~10^-13`
   for `(3,4)` (`L = 64..2048`, computed float): the law depends on `d`
   only through the jump at `d = e`. A telescoping (martingale/Fisher)
   bound along `d` is therefore dominated by the single step that
   crosses the jump and gives no contraction at all (`L*KL` of that step
   is `0.91, 0.85, 0.74, 0.66` times the target at
   `L = 256, 512, 1024, 2048`).
4. **Independent reproduction (Section 5).** A separate `numpy`
   implementation of the `e = 1` cycle DP plus Lemma I1 reproduces the
   accepted note's `L*KL` values `225.4, 418.7, 689.3` at
   `L = 256, 512, 1024` to the printed digits and extends the curve to
   `L = 8192` (`974.9, 1109.8, 996.0`).
5. **Where the KL lives (Section 5, computed float).** At
   `L = 256, 1024, 4096` the `k = 0` term of `sum_k p_k log(p_k/q_k)`
   carries more than the whole KL (the `k >= 1` terms are negative), and
   the probabilities involved are *not* small: `P(C_e = 0)` is `0.365`
   under `H_{D'}` and `0.037` under `H_1` at `L = 1024`. The count law is
   far from Poisson at these `L` (large zero atom), so the sparse-Poisson
   picture is not yet the right local model.

No counterexample to (Info-Upper) was found. It stays a conjecture,
Corollary 6.2 stays conditional, and O4 stays **OPEN**.

## 1. Setting and the quoted step

Exactly `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`alpha = 1/60`, `beta = 14/15`. At the `B = L` slice the truth has
length `h = L`; a read is a uniform rotation of `S` or of its reverse
complement (start and orientation uniform and independent of everything
else), then iid symmetric substitution. For `1 <= d <= L/2`, `H_d(L)` is
the circular word with `T` at `0`, `C` at `d`, `G` at `d+1` and `A`
elsewhere (imported audited: SEQ-TC note Section 1). `C_e` is the pair
count `#{i < L-e : Y_i = T, Y_{i+e} = C}` and `KL_e(P,Q)` is the per-read
KL of `C_e` between truths `P`, `Q` (`Z_e^{T,C}` is a bijection with
`C_e/(L-e)`). `D' = L//4 + 1`.

The audited note needs exactly (SEQ-TC note Section 6, quote verbatim
including the S-A5 repair):

**Conjecture (Info-Upper).** There is an absolute `U` such that for all
`L >= 20000`, all `D <= L/4`, `D' = L//4+1` and all scanned
`e in {1,...,D}`,

```
KL_e(H_{D'}, H_e) <= U / L.
```

It quantifies over all `L >= 20000` with an existentially quantified
constant, so a finite computation can only bound the constant from
below on its range; it can neither prove nor refute it. `KL_e` is not
symmetric, and the direction `H_{D'} -> H_e` is the one used by
Theorem KLB.

## 2. Lemma F3: the exact mean of the count (proved here)

**Lemma F3 (proved here).** In the setting of Section 1, for
`L >= 5`, `1 <= e <= L/4` and `1 <= d <= L/2`, pooled over the uniform
start and the uniform orientation,
```
E[C_e | H_d] = (L-e) ( alpha^2 + alpha beta/2
                        + beta^2 ([d = e] + 1)/(2L) ).
```

*Proof.* Fix a start and an orientation, and let `b in {A,C,G,T}^L` be the
read window letters. The noisy letters are independent with
`P(Y_i = a) = alpha + beta [b_i = a]`, so
`P(Y_i = a, Y_{i+e} = c) = (alpha + beta [b_i = a])(alpha + beta [b_{i+e} = c])`.
Summing over `i < L-e` and averaging over the uniform start: position
`s` of the circle appears as `i` in exactly `L-e` of the `L` starts, so
the start average of the sum is `(L-e)` times the circle average,
```
E[C_e] = (L-e) ( alpha^2 + alpha beta (m_a + m_c)/L + beta^2 N_e(a,c)/L )
```
for the pair `(a,c) = (T,C)` of the window letters, with `m_a`, `m_c` the
multiplicities and `N_e(a,c)` the number of circular pairs at distance
`e`. This is the (I-MEAN) formula of the SEQ-TC note, averaged over the
start. For `H_d` in the forward orientation `m_T = m_C = 1` and
`N_e(T,C) = [d = e]` (a `T` at `p` and a `C` at `p+e` force the `C`
position `p+e = d` and the `T` position `p = 0`). In the reverse
orientation the pair `(a,c) = (T,C)` on the reverse-complement window is
the pair `(G,A)` on `H_d`: `m_G = 1`, `m_A = L-3`, and `N_e(G,A) = 1` for
every `e` because the unique `G` at `d+1` is followed at distance `e` by
a letter that is `A` (for `L >= 5`, `e <= L/4` and `d <= L/2` the
position `d+1+e <= 3L/4+1` is not `0`, `d` or `d+1` modulo `L`;
at `L = 4` the lemma is false, repair F-A4). Averaging the two orientations gives
`(m_a+m_c)/2 = L/(2L) = 1/2` and `(N_e + 1)/2 = ([d=e]+1)/2`, hence the
claim. `[]`

Consequences (all exact):

* **Diagonal gap.** `E[C_e | H_e] - E[C_e | H_d] = (L-e) beta^2/(2L) =
  98(L-e)/(225L)` for `d != e`, i.e. the exact `Zbar` gap
  `tau_P = 98/(225L)` of the SEQ-TC note.
* **Mean-only comparison fails.** For `d != e` and `d' != e` the means are
  *equal*; the laws are not (SEQ-TC note, `L = 8`, `e = 2`).
* **Size.** The mean is `(L-e)(1/3600 + 7/900 + O(1/L)) ~ L/124.1`; the
  reverse orientation (`L-3` letters `T` against one `C`) dominates it.
  The Gaussian mean-shift baseline `Delta^2/(2 mu)` with
  `Delta = 98/225`, `mu ~ L/124.1` gives `L*Delta^2/(2 mu) ~ 11.8`:
  two orders below the measured `L*KL` (`~1110` at its peak).

The verifier checks Lemma F3 as a `Fraction` identity for every computed
`(L,d,e)` (block [B]) and the gap consequence against `H_{D'}` vs `H_e`.

## 3. Chi-square bounds and the exact chi-square (proved, verified finite)

**Lemma F1 (proved here; Jensen).** For probability laws `P, Q` on a
common finite support with `Q > 0` on the support of `P`,
```
KL(P||Q) <= log(1 + chi2(P||Q)),
chi2(P||Q) = sum_k (p_k - q_k)^2 / q_k.
```

*Proof.* `KL = E_P log(P/Q) <= log E_P[P/Q]` by Jensen, and
`E_P[P/Q] = sum_k p_k^2/q_k = 1 + chi2`. `[]`

**Lemma F2 (proved here).** For `m1, m2 > 0`,
`chi2(Poisson(m1)||Poisson(m2)) = exp((m1-m2)^2/m2) - 1`; consequently
`KL(Poisson(m1)||Poisson(m2)) <= (m1-m2)^2/m2`.

*Proof.* `sum_k p1_k^2/p2_k = e^{-2m1+m2} sum_k (m1^2/m2)^k/k! =
e^{(m1-m2)^2/m2}`, and subtract `sum_k p2_k = 1`; then apply Lemma F1.
`[]`

**Verified finite (exact).** At `(L,e)` in `{8,12,16,24,32} x {1,2}` the
exact chi-square (as a `Fraction`) is

```
L        e=1        e=2
8        0.915403   0.514132
12       1.211167   0.748675
16       1.436221   0.958533
24       1.771731   1.298606
32       2.024512   1.571524
```

and the rigorous interval check `KL_hi <= log(1+chi2)_lo` passes in every
row (verifier block [D]).

**Computed float (`e = 1`, the same cycle DP as Section 5).**

```
L       chi2        L*log(1+chi2)   L*KL
256     3.779        400.5          225.4
512     3.635        785.2          418.7
1024    3.151       1457.5          689.3
2048    2.347       2474.0          974.9
4096    1.338       3478.0         1109.8
8192    0.508       3366.6          996.0
```

Reading: `L*chi2` rises to `~5.5*10^3` near `L = 4096` and `L*chi2 = 4162`
at `L = 8192`; the chi-square is `0.51 < 1` at `L = 8192`. So `chi2` is
bounded above by `3.78` on the computed range but no decay rate is
established: it is not shown to be `O(1/L)`, so the `Theta(1)`
obstruction reading of the earlier note is neither refuted nor proved;
what is sharpened is only that, *if* `L*chi2` stayed bounded, the bound
would have constant `10^3-10^4`. The constant is about 3 times the
target's (`3478` against `1110` at `L = 4096`) and no uniform bound on
`chi2` is available.

## 4. The chain along `d`: why a Fisher/martingale telescoping cannot contract (computed float)

For `e = 1`, `L` as shown, the per-step KLs between the pooled cycle
laws of `H_d` and `H_{d+1}` (computed float, `numpy` cycle DP plus
Lemma I1):

```
L       KL(H_1||H_2)   KL(H_2||H_3)   KL(H_3||H_4)   L*KL(H_1||H_2)   L*KL(H_{D'}||H_e)
64      0.5414        1.672e-07      6.071e-14       34.7             45.3
128     0.6923        2.945e-07      6.891e-14       88.6            106.1
256     0.8053        5.349e-07      1.672e-13      206.2            225.4
512     0.6939        6.673e-07      4.454e-13      355.3            418.7
1024    0.5001        2.885e-07      1.744e-13      512.1            689.3
2048    0.3151        8.214e-08      3.196e-14      645.3            974.9
```

The law is essentially constant in `d` away from `d = e` (steps `~10^-13`
two positions away), because all off-diagonal truths have the same exact
mean (Lemma F3) and the same local pair structure. A telescoping bound
along `d` (Fisher information per step, martingale decomposition,
triangle inequality for `KL`) is therefore dominated by the single step
that crosses `d = e`, and that step already has `L*KL` of the same order
as the target: the ratio `L*KL(H_1||H_2) / L*KL(H_{D'}||H_1)` is
`0.77, 0.83, 0.91, 0.85, 0.74, 0.66` at the displayed `L`. There is no
contraction: the telescoped bound has the target's own order and its
`L*KL` grows with `L` (`34.7, 88.6, 206, 355, 512, 645`), so it cannot
establish a `U/L` bound. This is the precise reason the
"martingale/Fisher-information bound along the chains" recommended by the
preceding notes does not work in the naive form.

## 5. The `e = 1` curve, independently reproduced and extended (computed float)

A separate implementation (vectorized `numpy` DP for the `e = 1` cycle
count, then the Lemma I1 mixture; validated against the exact laws at
`L = 8, 16, 32` for `d in {1, D'}`, max deviation `2.2e-16`) gives the
diagonal `KL_1(H_{D'}, H_1)`:

```
L       KL          L*KL      mean      variance    P(C=0) H_{D'}   P(C=0) H_1
256     0.880489    225.4    2.488     7.669        -             -
512     0.817741    418.7    4.551    23.108        -             -
1024    0.673171    689.3    8.676    77.774       0.365         0.0368
2048    0.476019    974.9   16.925   282.253        -             -
4096    0.270958   1109.8   33.423  1071.806        -             -
8192    0.121579    996.0   66.419  4173.288        -             -
```

The values at `L = 256, 512, 1024` are exactly the accepted information
note's `225.4, 418.7, 689.3` (its Section 4), and the mean column matches
Lemma F3 (`L/124.1 + O(1)`). The curve peaks at `~1110` near `L = 4096` and
declines, consistent with `KL ~ C/L`, `C ~ 700`: **computed float**
evidence only, no proof.

**Per-count decomposition (computed float).** `sum_k p_k log(p_k/q_k)`
with `p = law under H_{D'}`, `q = law under H_e`:

```
L       KL       k=0 term   P(C=0) H_{D'}   P(C=0) H_e   sum of |terms| at k>=10
256     0.880    1.018      0.452          0.0476        3.3e-6
1024    0.673    0.836      0.365          0.0368        6.9e-6
4096    0.271    0.357      0.155          0.0156        2.3e-6
```

The `k = 0` term exceeds the total KL at every row (the `k = 1, 2, ...`
terms are negative). And the zero probabilities are not small: the law is
far from Poisson at these `L`. The zero atom is dominated by the
*forward* orientation (repair F-A5: at `L = 1024`, `P(C = 0)` is `0.729`
forward against `5.5*10^-9` reverse, pooled `0.365`), where the single
sparse pair usually produces nothing; the *reverse* orientation, with its
`L-3` `T`'s against one `C`, carries the large mean but has an essentially
vanishing zero atom. The sparse-Poisson mechanism
favoured by the preceding notes is therefore not yet the right local
model at computable `L`; whether it becomes correct at `L >= 20000` is
exactly the kind of uniformity question (Info-Upper) needs answered.
This paragraph is **computed float** mechanism evidence with a
**heuristic** reading; it is not used as a premise anywhere.

## 6. What a proof of (Info-Upper) needs

The target is `KL_e(H_{D'}, H_e) <= U/L` uniformly in `e <= L/4` and
`L >= 20000`. Lemma INFO of the SEQ-TC note proves the matching lower
bound `KL_e(H_{D'}, H_e) >= 739/(1200L)`, so the order is sharp and only
the constant is at stake. On the evidence above the needed input is a
local expansion of the two count laws with

* an explicit relative error, uniform in `e <= L/4`, of order `1/L^2`
  (the KL itself is `Theta(1/L)`, so the error must be one order below),
  and
* a control of the `k = 0` atom (the dominant term), i.e. of
  `P(C_e = 0)` under both truths,

or a different exact identity like Lemma I1 but for general `e` (Lemma I1
is specific to `e = 1`). None of the three Fisher-type routes measured
here supplies it: the mean shift gives `U ~ 12` but is not the mechanism
(Section 2), the chi-square route needs the full laws (Section 3), and the
chain along `d` has no contraction (Section 4). No such expansion is
proved in this note, so (Info-Upper) remains **conjecture**.

## 7. Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, `B = L` slice:
  can (Info-Upper) `KL_e(H_{D'}, H_e) <= U/L` be reached by a
  Fisher-information argument, and what exactly blocks it?
- **Result.** Not reached. Proved here: the exact mean Lemma F3
  (including the reverse-orientation constant that makes the mean
  `~L/124.1`, repair F-A1) and the chi-square bound Lemma F1
  (+ Lemma F2). Verified
  finite: Lemma F3 on the exact laws, exact diagonal KL intervals,
  exact chi-square and the `KL <= log(1+chi2)` inequality at
  `L <= 32`. Computed float: the `e = 1` curve (reproduced and extended
  to `L = 8192`), the chi-square, the per-step chain KLs and the
  per-count decomposition. (Info-Upper) stays a **conjecture**.
- **Epistemic class.** Analytical research note with two small proved
  lemmas, exact finite verification and float evidence; not Lean-checked;
  independently audited 2026-12-17 with repairs F-A1-F-A5 (Section 8),
  not re-audited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice; `1 <= e <= D <= L/4`, `D' = L//4+1`; the `H_d` family; the
  audited SEQ-TC framework at its audited scope.
- **Evidence.** Sections 2-5;
  [verify_506_x10_o4_fisher.py](verify_506_x10_o4_fisher.py) (232 exact
  checks: law sanity, Lemma F3 identities, diagonal KL intervals,
  chi-square and the `KL <= log(1+chi2)` inequality, mutation checks,
  text checks); the accepted notes
  [x10-o4-seq-506.md](x10-o4-seq-506.md),
  [x10-o4-info-506.md](x10-o4-info-506.md) and
  [x10-o4-upper-506.md](x10-o4-upper-506.md) with their audits.
- **Failed approaches.** A mean-shift/Fisher bound (gives `U ~ 12`, the
  mean shift is not the mechanism); a chi-square bound (valid in order,
  needs the full laws); a telescoping chain along `d` (no contraction:
  the single step across `d = e` already costs the target's order); a
  naive Poisson local model (the `k = 0` atom dominates and is far from
  Poisson at computable `L`).
- **Recommended next packet.** Prove a local expansion of `P(C_e = k)`
  with uniform `O(1/L^2)` relative error, or an exact identity for
  general `e` like Lemma I1, or an independent audit of this note.
- **Branch and commit.** `research/506-s50-o4fisher-20261212-20261217`,
  based on `origin/optimal-noisy` (`13448bab`) with a signed commit per
  `AGENTS.md`; pushed to `origin` by the ssh URL.

## 8. Repairs from the independent audit (2026-12-17)

Independent audit: [x10-o4-fisher-506-review.md](x10-o4-fisher-506-review.md)
(own verifier
[verify_506_x10_o4_fisher_audit.py](verify_506_x10_o4_fisher_audit.py), no
shared code). Five statements are narrowed; no theorem count, no
conclusion and no label changes.

* **F-A1** (Ledger, Result). The mean scale is `~L/124.1`
  (`3600/29 = 124.14`), not `3600/28 = 128.57` (which drops the
  `alpha^2` term). Section 2 already gave the correct value; the Ledger
  is corrected.
* **F-A2** (Section 0 item 2, Section 3 Reading). The claim that the
  route was unblocked in order is too strong. The measured chi-square is
  `3.78` down to `0.51`, i.e. bounded above by `3.78` and still of order
  one at `L = 8192`; `L*chi2` reaches `5.5*10^3` and no bound on it is
  shown. The route remains blocked in order unless `chi2 = O(1/L)`,
  which is not established; what is sharpened is only the size of the
  constant (`10^3-10^4`) if `L*chi2` stayed bounded.
* **F-A3** (Section 0 item 3). The per-step `KL(H_1||H_2)` is
  `0.32`-`0.81` over `L = 64..2048`, not `0.54`-`0.81`: the table's own
  values are `0.5001` at `L = 1024` and `0.3151` at `L = 2048`.
* **F-A4** (Lemma F3). The lemma needs `L >= 5`: at `L = 4`, `d = 2`,
  `e = 1` the position `d+1+e = 4` wraps onto the `T` at `0`, so the
  reverse-orientation `(G,A)` pair count is `0`, not `1`, and the mean
  formula fails (`mean 29/1200` against `formula 421/1200`, exact). The
  statement and the proof's parenthetical now carry the hypothesis; the
  exact verifier's grid starts at `L = 8`, so no verified value changes.
* **F-A5** (Section 5, per-count paragraph). The zero atom was attributed
  partly to the reverse orientation. It is not: at `L = 1024`, the
  forward-only law has `P(C = 0) = 0.729` and the reverse-only law
  `5.5*10^-9` (pooled `0.365`, computed float, reproduced by the audit
  verifier). The reverse orientation (`L-3` `T`'s against one `C`) carries
  the large mean, not the zero atom. The paragraph is narrowed; it stays a
  labelled heuristic and is used nowhere as a premise.
