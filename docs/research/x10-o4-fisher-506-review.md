# Independent audit of `x10-o4-fisher-506.md`: the exact mean lemma, the chi-square and chain obstructions, and the reproduced `e = 1` curve (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs F-A1-F-A5 (applied on
this review branch; the repaired note is not re-audited); no general
lower bound; no milestone completion; O4 stays OPEN.** Session 50,
2026-12-17, branch `research/506-s50-o4fisheraudit-20261217`, based on
`origin/research/506-s50-o4fisher-20261212-20261217` (`a58546d2`) with
`origin/optimal-noisy` (`046baf39`) merged first. I did not write the
audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-fisher-506.md](x10-o4-fisher-506.md), author
verifier [`verify_506_x10_o4_fisher.py`](verify_506_x10_o4_fisher.py)
(`232` recorded checks, all passing on rerun; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_fisher_audit.py`](verify_506_x10_o4_fisher_audit.py)
(written from the definitions, sharing no code with the author's
verifier: an own exact residue-chain DP with a 4-state chain marginal
instead of the author's 2-state DP, an own direct-linearity mean
computation instead of comparing means of computed laws, 80-digit
`Decimal` logarithms instead of `Fraction`-interval `atanh` bounds, and
an own `numpy` cycle DP for the `e = 1` float curve; `201` checks, all
passing on this branch in about 16 seconds).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **computed float** (floating-point computation;
evidence only, not exact), **heuristic** (labelled; never a premise),
**conjecture** (labelled; never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma F3: the exact pooled mean `E[C_e \| H_d] = (L-e)(alpha^2 + alpha*beta/2 + beta^2([d=e]+1)/(2L))`, including the reverse-orientation `+1` term; re-derive it; check the mean `~L/124.1` (not `L/3600`), the mean-shift baseline `U ~ 11.8`, and the diagonal gap `98(L-e)/(225L)` | **PASS with repairs F-A4 and F-A1** (the mean formula is correct and is re-derived below: fixed window by independence, start average by counting each circular pair `L-e` times, forward `m_T = m_C = 1`, `N_e(T,C) = [d=e]`, reverse `(T,C) -> (G,A)` with `m_G = 1`, `m_A = L-3`, `N_e(G,A) = 1`; it is exact by direct linearity for every `d, e` at `L = 5, 8, 12, 16, 24, 32` and against the exact laws at six points; `3600/29 = 124.14`, so `~L/124.1` and the baseline is `(98/225)^2 * 124.14/2 = 11.775`; the gap is exactly `98(L-e)/(225L)`. Two narrowings: the lemma is false at `L = 4, d = 2, e = 1` (`29/1200` against `421/1200`) because `d+1+e = 4` wraps onto the `T`, so it needs `L >= 5` (F-A4); the Ledger said `~L/128.6`, which drops `alpha^2` (F-A1)) |
| 2 | Lemmas F1/F2: `KL <= log(1+chi^2)` and the Poisson chi-square identity; check hypotheses and that they are used only where they hold | **PASS** (F1 is Jensen with the stated hypothesis `Q > 0` on `supp P`; support equality and positivity are checked exactly at all ten table points and it is used only for the diagonal pair `H_{D'} -> H_e`; F2 is the exact identity `chi2(Poisson(m1)\|\|Poisson(m2)) = exp((m1-m2)^2/m2) - 1`, m1, m2 > 0, rechecked at 80 digits, and its consequence `KL <= (m1-m2)^2/m2` follows from F1; F2 is stated, not used as a premise) |
| 3 | Exact finite results: diagonal KL to `L = 32` (`L*KL` 2.82 to 18.83), exact chi-square (0.51 to 2.02), the `KL <= log(1+chi^2)` check, reproduced with own exact code | **PASS** (all ten KL values reproduce to 10 digits and all ten chi-square values to 6: chi-square `0.514132` (`L = 8, e = 2`) to `2.024512` (`L = 32, e = 1`), `L*KL = 2.8162` to `18.8292` at `e = 1`, strictly increasing; `KL <= log(1+chi2)` holds at every row with a large margin) |
| 4 | Computed float results (`e = 1`, `L <= 8192`): `L*KL = 225.4, 418.7, 689.3` at `L = 256, 512, 1024`, peak `~1110` near `4096`, `chi^2 = 0.51` at `8192`; reproduce independently and check the "chi^2 route is not blocked in order" claim against the numbers | **PASS with repair F-A2** (all six rows reproduce independently, including `L = 8192`: `L*KL = 225.4, 418.7, 689.3, 974.9, 1109.8, 996.0`, means `2.488, 4.551, 8.676, 16.925, 33.423, 66.419`, variances `7.669, 23.108, 77.774, 282.253, 1071.806, 4173.288`, chi-square `3.779, 3.635, 3.151, 2.347, 1.338, 0.508`, `P(C=0) = 0.3647/0.0368` at `L = 1024`; the peak is at `4096`. The claim "not blocked in order, contrary to the Theta(1) reading" is too strong: `chi2` is bounded above by `3.78` on the range and is still `0.51` at `L = 8192`, so `L*chi2` reaches `5.5*10^3` and no uniform bound is shown. The route is blocked in order unless `chi2 = O(1/L)`, which the numbers do not establish; only the size of the constant (`10^3-10^4`) if `L*chi2` stayed bounded is sharpened) |
| 5 | Per-step KL along `d` (`0.5`-`0.8` only for the step crossing `d = e`, `~1e-13` elsewhere) and the conclusion "no contraction for a telescoping/Fisher chain": is the conclusion correctly scoped? | **PASS with repair F-A3** (the table reproduces: `KL(H_1\|\|H_2) = 0.5414, 0.6923, 0.8053, 0.6939, 0.5001, 0.3151` at `L = 64..2048`, `KL(H_2\|\|H_3)` of order `10^-7` and `KL(H_3\|\|H_4)` of order `10^-13`; the note's summary `0.54`-`0.81` is wrong at `L = 1024, 2048` - the true range is `0.32`-`0.81` (F-A3). The conclusion is correctly scoped to the *naive* telescoping: a triangle-inequality chain from `H_{D'}` down to `H_1` needs `KL(H_2\|\|H_1)`, not the displayed `KL(H_1\|\|H_2)`; I checked the former and it is within `0.1%` of the target at every displayed `L`, so the no-contraction conclusion is robust in the needed direction. It is a method obstruction for summing per-step KLs, not a general lower bound) |
| 6 | The `k = 0` atom (`P(C=0) = 0.365` vs `0.037` carrying the KL) and the conclusion that the sparse-Poisson model is not yet right at computable `L` | **PASS with repair F-A5** (the decomposition reproduces at `L = 256, 1024, 4096`: the `k = 0` term is `1.018, 0.836, 0.357`, larger than the whole KL `0.880, 0.673, 0.271`; `P(C=0)` is `0.452/0.048`, `0.365/0.037`, `0.155/0.016`; the `k >= 1` terms sum to a negative number. The zero atom is dominated by the *forward* orientation (`0.729` against `5.5*10^-9` reverse at `L = 1024`), not by the reverse orientation as the note's heuristic sentence said (F-A5). Against `Poisson(mean 8.676)` the observed `P(C=0) = 0.365` against `1.7*10^-4` is far from Poisson; the conclusion "not yet right at computable `L`" is correctly hedged as a heuristic) |
| 7 | Scope: (Info-Upper) neither proved nor refuted; O4 stays OPEN; no leaf upgraded; no earlier merged theorem contradicted; imports used only at their audited scopes; failed approaches correctly stated | **PASS** (the note states and keeps (Info-Upper) as a conjecture; no leaf is upgraded and O4 stays OPEN; no decoder is constructed and no general lower bound is claimed. No earlier merged theorem is contradicted: the chi-square objection was to the *reading* of the upper note's computed-float obstruction, not to a theorem, and F-A2 restores consistency. Imports are at their audited scopes: Lemma I1 only at `e = 1`, the SEQ-TC framework (Lemma INFO, Theorem KLB, repaired Corollary 6.2) only for `A*` truths with `L >= 20000`, `1 <= e <= D <= L/4`, `D' = L//4+1`, and the corollary only conditionally. The failed approaches are each recorded with their exact obstruction) |
| 8 | The verifier: rerun; its `232` checks test the stated claims and are not vacuous (mutation tests) | **PASS with recorded limits** (`python3 verify_506_x10_o4_fisher.py` prints `OK: 232 exact checks passed` on the repaired note in 3 s. Blocks [A]-[D] are genuine exact computations over a full `(L,d,e)` grid (103, 71, 28 and 20 checks), [E] is three mutation self-tests, [F] is 7 text-presence checks. I ran 8 targeted mutations on a copy and all are caught: dropping the reverse `+1` term, replacing `[d=e]` by `[e=1]`, shifting the `G` marker, loosening one diagonal bound, swapping the KL direction, halving the chi-square, breaking the O4-open text, and using `L-1` instead of `L-e`. Recorded limits: [F] is text-only; the [B] docstring still says `[e=1]` while the code uses the correct `+1`; the [D] docstring still calls the chi-square route "the obstruction", the reading the note now narrows) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** F-A1-F-A5 (applied on this review branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the audited note in full, its author verifier, the scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), the
[O4 information note](x10-o4-info-506.md) (Lemma I1 and its limits) and
the [O4 upper note](x10-o4-upper-506.md) with its
[audit](x10-o4-upper-506-review.md) (repairs U1-A1, U2-A1, U-A2).

I then re-derived the claims from the definitions and recomputed them
with my own code
([`verify_506_x10_o4_fisher_audit.py`](verify_506_x10_o4_fisher_audit.py)):

* the one-read count laws exactly by an own residue-chain DP (a 4-state
  chain marginal, convolved over residues), validated against brute-force
  enumeration of all noisy read words at `L = 4, 6`;
* the pooled mean both from those laws and by direct linearity over the
  `2L` windows, as exact `Fraction`s;
* KL as 80-digit `Decimal` logarithms, chi-square exactly as
  `Fraction`s;
* the `e = 1` float curve by an own `numpy` cycle DP followed by the
  audited Lemma I1 mixture of the information note, validated against the
  exact laws at `L = 8, 16, 32` (maximum deviation `8.9*10^-16`).

The exact computations reach `L = 32`, the float computations `L = 8192`.
Memory stayed far below the `3 GB` budget with at most one process.

## 2. Item 1: Lemma F3, the exact pooled mean (PASS with F-A4, F-A1)

**Re-derivation.** Fix a window `b` (a rotation of `H_d` or of its reverse
complement). The noisy letters are independent with
`P(Y_i = a) = alpha + beta [b_i = a]`, `alpha = 1/60`, `beta = 14/15`, so
`E[C_e] = sum_{i < L-e} (alpha + beta[b_i = T])(alpha + beta[b_{i+e} = C])`
for that window. Averaging over the `L` starts, each circular pair at
distance `e` appears as some `(i, i+e)` in exactly `L-e` starts, so

```
E[C_e] = (L-e) ( alpha^2 + alpha beta (m_T + m_C)/L + beta^2 N_e(T,C)/L ).
```

Forward, `H_d` has one `T` and one `C`, and a `(T,C)` pair at distance `e`
exists exactly when the `C` sits at `e` from the `T`, i.e. `[d = e]`.
Reverse, the pair `(T,C)` of the reverse-complement window is the pair
`(G,A)` of `H_d`: one `G` at `d+1`, `L-3` `A`s, and the `G` is followed at
distance `e` by an `A` for every `e` (the target position `d+1+e` is at
most `3L/4+1`, hence not `0`, `d` or `d+1` modulo `L`, for `L >= 5`,
`e <= L/4`, `d <= L/2`). Averaging the two orientations,
`(m_T + m_C)/2L = (2 + L - 2)/2L = 1/2` and `(N_e + 1)/2 = ([d=e]+1)/2`,
which is the lemma.

**Checks.** Exact direct linearity equals the formula for every
`d in [1, L/2]` and `e in [1, L/4]` at `L = 5, 8, 12, 16, 24, 32`; the
mean of the exact pooled law equals it at six points; the gap
`E[C_e|H_e] - E[C_e|H_{D'}]` is exactly `98(L-e)/(225L)` at every
`e <= L/4` for `L = 8, 16, 32`; and `H_1`, `H_3` have equal exact means but
different exact laws at `L = 8, e = 2`.

**Scales.** `1/3600 + 7/900 = 29/3600`, so the reciprocal is
`3600/29 = 124.14` (`~L/124.1`), and the Gaussian mean-shift baseline is
`(98/225)^2 * 124.14/2 = 11.775` (`~11.8`), two orders below the measured
`L*KL` `~1110`. The Ledger's `~L/128.6` is `3600/28`, i.e. it omits
`alpha^2`; Section 2 of the note already had the correct value (F-A1).

**The `L = 4` exception (F-A4).** At `L = 4, d = 2, e = 1` the position
`d+1+e = 4` wraps onto the `T` at `0`, so the reverse `(G,A)` pair count is
`0`, not `1`: the exact mean is `29/1200` against the formula's `421/1200`.
The lemma therefore needs `L >= 5`; the note's exact verifier starts at
`L = 8`, so no verified value changes.

## 3. Item 2: Lemmas F1 and F2 (PASS)

**F1.** `KL(P||Q) = E_P log(P/Q) <= log E_P[P/Q] = log(1+chi2)` by
Jensen, for `Q > 0` on `supp P`. In the only application `P` is the law
under `H_{D'}` and `Q` the law under `H_e`; the exact laws have identical
support and all weights positive (checked exactly at all ten table
points), so the hypothesis holds. The direction matters: `KL` is not
symmetric and the note uses `KL_e(H_{D'}, H_e)`, the direction of
Theorem KLB.

**F2.** `sum_k p1_k^2/p2_k = e^{-2m1+m2} sum_k (m1^2/m2)^k/k!
= e^{(m1-m2)^2/m2}`, minus `sum_k p2_k = 1`; then F1 gives
`KL <= (m1-m2)^2/m2`. Both `m1, m2 > 0` (the exact means of the two laws).
I rechecked the identity at 80 digits for the exact means at `L = 8`,
`e = 1`, and the consequence numerically. F2 is stated as a lemma and is
not used as a premise for any later claim.

## 4. Item 3: the exact finite results at `L <= 32` (PASS)

Own exact computation (integer weights summing to `2L*60^L`, 80-digit
logarithms):

| `L,e` | `KL` | `L*KL` | `chi2` |
|---|---|---|---|
| 8,1 | 0.3520306820 | 2.8162 | 0.915403 |
| 8,2 | 0.2340008571 | 1.8720 | 0.514132 |
| 12,1 | 0.4248088190 | 5.0977 | 1.211167 |
| 12,2 | 0.3066832798 | 3.6802 | 0.748675 |
| 16,1 | 0.4742302632 | 7.5877 | 1.436221 |
| 16,2 | 0.3653006726 | 5.8448 | 0.958533 |
| 24,1 | 0.5413598654 | 12.9926 | 1.771731 |
| 24,2 | 0.4484139285 | 10.7619 | 1.298606 |
| 32,1 | 0.5884135917 | 18.8292 | 2.024512 |
| 32,2 | 0.5077887696 | 16.2492 | 1.571524 |

These are the note's displayed values (`L*KL` from `2.82` to `18.83`,
chi-square from `0.51` to `2.02`), `L*KL` strictly increasing at fixed
`e`, and `KL <= log(1+chi2)` holds at every row (e.g. `0.352031 <=
0.649928` at `L = 8, e = 1`).

## 5. Item 4: the `e = 1` float curve at `L <= 8192` (PASS with F-A2)

An own `numpy` cycle DP for `e = 1` (2 states, polynomial in the cycle count)
followed by the audited Lemma I1 mixture reproduces the exact laws at
`L = 8, 16, 32` to `8.9*10^-16` and gives:

| `L` | `L*KL` | mean | variance | `chi2` | `P(C=0)` `H_{D'}`/`H_1` |
|---|---|---|---|---|---|
| 256 | 225.4 | 2.488 | 7.669 | 3.779 | 0.452/0.048 |
| 512 | 418.7 | 4.551 | 23.108 | 3.635 | 0.420/0.043 |
| 1024 | 689.3 | 8.676 | 77.774 | 3.151 | 0.365/0.037 |
| 2048 | 974.9 | 16.925 | 282.253 | 2.347 | 0.274/0.028 |
| 4096 | 1109.8 | 33.423 | 1071.806 | 1.338 | 0.155/0.016 |
| 8192 | 996.0 | 66.419 | 4173.288 | 0.508 | 0.050/0.005 |

This matches the note's table and the accepted information note's
`225.4, 418.7, 689.3`; the peak is at `L = 4096` and the curve declines at
`L = 8192`. The means match Lemma F3 (`L/124.1 + O(1)`).

**Repair F-A2.** `chi2` is bounded above by `3.78` and is `0.508` at
`L = 8192`: it is still of order one on the whole computed range, so the
`Theta(1)` reading is not refuted by being "below one". `L*chi2` is
`967, 1861, 3227, 4808, 5480, 4162` at the six `L`: it grows by a factor
`> 4` from `L = 256` to `8192` and no uniform bound is shown. Hence the
chi-square route is blocked in order unless `chi2 = O(1/L)`, which is not
established; what the data sharpen is only that, if `L*chi2` stayed
bounded, the constant would be `10^3-10^4` (about 3 times the target's
`3478` against `1110` at `L = 4096`).

## 6. Item 5: the per-step KL along `d` (PASS with F-A3)

Own float laws (same cycle DP + Lemma I1) reproduce the note's table:
`KL(H_1||H_2) = 0.5414, 0.6923, 0.8053, 0.6939, 0.5001, 0.3151` at
`L = 64, 128, 256, 512, 1024, 2048`, `KL(H_2||H_3)` between `8*10^-8` and
`7*10^-7`, and `KL(H_3||H_4)` between `3*10^-14` and `2*10^-13`. The
note's summary range `0.54`-`0.81` is therefore wrong at `L = 1024` and
`L = 2048`; the true range is `0.32`-`0.81` (F-A3).

**Scope of the conclusion.** The step that crosses `d = e` costs
`L*KL = 34.7, 88.6, 206.2, 355.3, 512.1, 645.3`, i.e. `0.66`-`0.91` of the
target `L*KL(H_{D'}||H_1)`, and the other steps are `10^-7` or smaller.
A telescoping bound `KL(H_{D'}||H_1) <= sum_{d=1}^{D'-1} KL(H_{d+1}||H_d)`
is therefore dominated by the crossing step. The note's table displays
`KL(H_1||H_2)`, the reverse of the last step of that chain; I checked
`KL(H_2||H_1)` as well and it is `0.9985`-`0.9998` of the target at every
displayed `L` (with an underflow floor at `L = 512`), so the conclusion
holds in the direction a telescoping argument actually needs. The note
scopes the conclusion to "the naive form" in Section 4, which is the
correct scope: this rules out the sum-of-per-step-KLs martingale/Fisher
telescoping, not every conceivable chain argument, and it is not a
general lower bound.

## 7. Item 6: the `k = 0` atom (PASS with F-A5)

Own float decomposition of `sum_k p_k log(p_k/q_k)`, `p = law(H_{D'})`,
`q = law(H_e)`, `e = 1`:

| `L` | `KL` | `k=0` term | `P(C=0)` `H_{D'}`/`H_e` | `sum abs terms k>=10` |
|---|---|---|---|---|
| 256 | 0.880 | 1.018 | 0.452/0.0476 | 3.3e-6 |
| 1024 | 0.673 | 0.836 | 0.365/0.0368 | 6.9e-6 |
| 4096 | 0.271 | 0.357 | 0.155/0.0156 | 2.3e-6 |

The `k = 0` term exceeds the total KL at every row, so the `k >= 1`
terms sum to a negative number. At `L = 1024` the forward-only law has
`P(C=0) = 0.729` and the reverse-only law `5.5*10^-9` (pooled `0.365`):
the zero atom is the *forward* orientation's near-zero count, while the
reverse orientation (the `L-3` `T`'s against one `C`) carries the large
mean. The note's heuristic sentence said the reverse orientation
contributed to the zero atom; that is narrowed (F-A5), the paragraph
staying a labelled heuristic used nowhere as a premise.

Against `Poisson` with the exact mean, `P(C=0) = 0.365` against
`1.7*10^-4` at `L = 1024` (and `0.155` against `3.1*10^-15` at
`L = 4096`): the count law is far from Poisson. The conclusion that the
sparse-Poisson picture is "not yet right at computable `L`" is correctly
hedged: whether it becomes right at `L >= 20000` is exactly the open
uniformity question, and no claim is made about it.

## 8. Item 7: scope (PASS)

* **(Info-Upper)** is stated, quoted at the audited scope (`L >= 20000`,
  `D <= L/4`, `D' = L//4+1`, `e <= D`), and kept as a **conjecture**
  throughout; it is neither proved nor refuted. Corollary 6.2 is used only
  conditionally, as an explicit implication.
* **O4 stays OPEN, no leaf upgraded.** The note says so in the status, the
  result section and the ledger, and the gap-map entry E22 keeps
  `LABEL: OPEN`. No decoder and no general lower bound is claimed.
* **No earlier merged theorem is contradicted.** The only tension is with
  the *reading* of the upper note's obstruction ("chi-square is
  `Theta(1)`, so the route cannot prove `U/L`"): that obstruction is a
  computed-float measurement with a heuristic explanation, not a theorem,
  and after F-A2 the two notes agree that the route is blocked in order
  unless `chi2 = O(1/L)`. The note's mean correction (`L/124.1` instead
  of the earlier heuristic `L/3600`) is explicitly a correction of a
  labelled heuristic, and the diagonal gap `98(L-e)/(225L) = tau_P(L-e)`
  agrees with the audited upper note.
* **Imports at audited scopes.** Lemma I1 is used only at `e = 1` (its
  proved scope); the SEQ-TC framework, Lemma INFO's lower bound
  `739/(1200L)` and the repaired Corollary 6.2 are quoted at `L >= 20000`
  for the `A*` truths `H_{D'}`, `H_d`, `1 <= d <= L/4`; no unproved step is
  used as a premise.
* **Failed approaches** are recorded with their exact obstruction: the
  mean-shift baseline (order `12`, not the mechanism), the chi-square route
  (blocked in order unless `chi2 = O(1/L)`; constant `10^3-10^4`), the chain
  telescoping (no contraction), and the naive Poisson local model (the
  `k = 0` atom dominates).

## 9. Item 8: the author's verifier (PASS with recorded limits)

`python3 docs/research/verify_506_x10_o4_fisher.py` prints
`OK: 232 exact checks passed` on the repaired note (3 seconds). Check
counts per block: [A] 103, [B] 71, [C] 28, [D] 20, [E] 3, [F] 7.
[A]-[D] compute exact laws over a full `(L,d,e)` grid and compare them
with tight closed-form values; [E] contains three mutation self-tests.

I ran eight targeted mutations on a copy (the note copied beside it):
all are caught.

| Mutation | Result |
|---|---|
| reverse `+1` term dropped from the mean formula | FAIL (mean formula `L = 12, d = 4, e = 3`) |
| `[d=e]` replaced by `[e=1]` in the mean formula | FAIL (mean formula `L = 24, d = 6, e = 1`) |
| `G` marker shifted by one | FAIL (diag KL bounds `L = 32, e = 1`) |
| diagonal bound `(8,1)` loosened to `(0.1, 0.2)` | FAIL |
| KL direction swapped in the diagonal check | FAIL (diag KL bounds `L = 24, e = 2`) |
| chi-square halved | FAIL (`KL <= log(1+chi2)`, `L = 8, e = 2`) |
| the O4-open text check inverted | FAIL |
| `L-1` used instead of `L-e` in the mean formula | FAIL (mean formula `L = 16, d = 2, e = 3`) |

Recorded limits (the verifier is left unchanged): [F] is text presence
only (7 checks); the [B] docstring still writes `[e=1]` while the code
correctly uses `+1`; the [D] docstring still calls the chi-square route
"the obstruction", the reading the note now narrows; and no check tests
the prose summaries (the mean scale, the per-step range, the
"not blocked in order" reading), which is how the three narrowed
statements survived the author's verifier.

## 10. Repairs applied to the note

The repairs are recorded in Section 8 of the note. No theorem count, no
conclusion and no label changes.

* **F-A1** (Ledger, Result): mean scale `~L/128.6` corrected to
  `~L/124.1` (`3600/29`; the old value was `3600/28` and dropped
  `alpha^2`).
* **F-A2** (Section 0 item 2, Section 3 Reading): the "not blocked in
  order, contrary to the `Theta(1)` reading" claim narrowed - `chi2` is
  still `0.51` at `L = 8192`, the route is blocked in order unless
  `chi2 = O(1/L)`, and only the constant `10^3-10^4` is sharpened.
* **F-A3** (Section 0 item 3): per-step `KL(H_1||H_2)` range `0.54`-`0.81`
  corrected to `0.32`-`0.81` (the table's own `0.5001`, `0.3151` at
  `L = 1024, 2048`).
* **F-A4** (Lemma F3 and its proof): the hypothesis `L >= 5` is added; the
  lemma fails at `L = 4, d = 2, e = 1` (`29/1200` against `421/1200`).
* **F-A5** (Section 5, per-count paragraph): the zero-atom attribution is
  narrowed - it is the forward orientation (`0.729` against `5.5*10^-9` at
  `L = 1024`), while the reverse orientation carries the mean.

## Ledger

- **Question.** Is the note `x10-o4-fisher-506.md` (Lemma F3's exact
  pooled mean, Lemmas F1/F2, the exact finite values to `L = 32`, the
  float `e = 1` curve to `L = 8192`, the per-step chain along `d` and the
  `k = 0` atom) correct, correctly labelled and correctly scoped, and is
  (Info-Upper) still open?
- **Result.** Yes, with five narrowed statements and no change of
  conclusion. The mean formula (with the reverse `+1` term) is exact for
  `L >= 5` and gives `~L/124.1`, baseline `~11.8`, gap
  `98(L-e)/(225L)`; F1/F2 hold with their hypotheses; every exact and
  float value reproduces independently; the chi-square route is not
  unblocked in order; the telescoping chain does not contract (in either
  KL direction); the zero atom is forward and the count is far from
  Poisson. (Info-Upper) stays a conjecture and O4 stays OPEN.
- **Epistemic class.** Independent audit with its own exact and float
  verifier (`201` checks); finite computations are evidence for the
  displayed instances, not proofs of the conjectures.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice (`h = L`); `H_d` family; `D' = L//4+1`; the audited SEQ-TC
  framework and Lemma I1 at their audited scopes.
- **Evidence.** Sections 2-9;
  [`verify_506_x10_o4_fisher_audit.py`](verify_506_x10_o4_fisher_audit.py);
  the author verifier and its mutation tests; the audited notes cited
  above.
- **Failed approaches.** The chi-square route (blocked in order unless
  `chi2 = O(1/L)`), the chain telescoping (no contraction), the
  mean-shift baseline (order `12`), the naive Poisson local model (the
  `k = 0` atom dominates). No counterexample to (Info-Upper) was found.
- **Recommended next packet.** A sharp local expansion of `P(C_e = k)`
  with uniform `O(1/L^2)` relative error (including the `k = 0` atom), or
  an exact identity for general `e`, or a proof that `chi2 = O(1/L)` (which
  would revive the chi-square route).
- **Branch and commit.** `research/506-s50-o4fisheraudit-20261217`, based
  on `origin/research/506-s50-o4fisher-20261212-20261217` (`a58546d2`)
  with `origin/optimal-noisy` (`046baf39`) merged first; signed commits
  per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs F-A1-F-A5**
