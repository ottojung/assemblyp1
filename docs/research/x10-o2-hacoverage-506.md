# O2: uniform-in-`h'` control of the A-line likelihood process, and the exact boundary of its coverage (#506, X8'/E13, exactly `epsilon = 1/20`)

Status: **research note, one positive theorem on the A-line family plus a
coverage boundary.** Session 51, 2026-12-23, branch
`research/506-s50-o2hacoverage-20261223`, based on `origin/optimal-noisy` at
`8d7c8be5`. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no milestone
completion. **No `(P-complete)`/`(P-sound)` branch is constructed; `(SUP')`,
`X8'`, `O2` and milestone 2 remain open.** This note contains **no NOTE line
and no gap-map entry**: the `O2`/`E13` leaf is not upgraded, and
`m2-gap-map-506.md` is not modified.

This note answers option (b) of the recommendation recorded in the Ledger of
[x10-o2-qeval-506.md](x10-o2-qeval-506.md) (audited in
[x10-o2-qeval-506-review.md](x10-o2-qeval-506-review.md), repairs
R-O2QE-1..7): a **uniform-in-`h'` analysis of the A-line likelihood process**
turning the pairwise bounds of Theorem 5.3 into a uniform statement on
`H_A`, plus a coverage argument for `(P-sound)`, or the sharpest honest
boundary on exactly where uniformity or coverage fails. It delivers the
uniform statement as a theorem with an explicit constant (`C_A = 2^27`,
Theorem 3.1: the A-line profile maximizer over a computable cap is
`h`-correct on `H_A` at `C_A N*`), and the coverage half as a boundary
(Section 4: the exact reduction, the exact ambiguity of the A-line
sufficient statistic, the full-read injectivity, and the exact statement
that is missing).

It builds only on repaired/audited forms of
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md)
(R1-R4), [r2-mass-506.md](r2-mass-506.md) /
[r2-mass-audit-506.md](r2-mass-audit-506.md),
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md),
[composition3-promise-506.md](composition3-promise-506.md) /
[composition3-audit-506.md](composition3-audit-506.md),
[x10-o2-qeval-506.md](x10-o2-qeval-506.md) /
[x10-o2-qeval-506-review.md](x10-o2-qeval-506-review.md) (R-O2QE-1..7) and
[x10-o2-coverage-506.md](x10-o2-coverage-506.md) /
[x10-o2-coverage-506-review.md](x10-o2-coverage-506-review.md) (R-O2CV-1..4).
Agreement among notes does not promote a claim to a stronger epistemic class.

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite check:
[verify_506_x10_o2_hacoverage.py](verify_506_x10_o2_hacoverage.py) (standard
library only; exact integer/`Fraction` arithmetic; no floating point in any
assertion; rational logarithm intervals with a proved remainder; no
randomness beyond fixed literal histograms; `4048` checks, about `9` s and
`13` MB peak; the total check count is pinned inside the script).

## 0. Verdict

| Deliverable | Status |
|---|---|
| Uniform-in-`h'` analysis of the A-line likelihood process | **YES** (Theorem 3.1): at `n >= C_A N*(B,L,2^-u)`, `C_A = 2^27`, the maximizer of `f_n(h) = sum_j log(1+delta_j/h)` over the computable cap `[L, Hcap]`, `Hcap = max(L, floor((nL/u)^{1/4}))`, equals the truth `h0` with probability at least `1-2^-u`, for every `h0 >= 6L/5`, `u >= 3`, `B >= h0`. In particular on `H_A = {A^{h-1}C : 6L/5 <= h < K}`. |
| `(P-complete)` on `H_A` | **NO (verified-certificate form OPEN).** Theorem 3.1 is `h`-correctness on `H_A` with `c_q <= C_A`; no certificate accepted by a fixed `VERIFY_u` is constructed, and no `(P-sound)` is proved. |
| `(P-sound)` coverage argument | **BOUNDARY.** The exact reduction (Proposition 4.2), the exact A-line sufficient statistic and its `1`-mer ambiguity (Propositions 4.3-4.4), full-read injectivity (Proposition 4.5), and the exact open statement (Boundary 4.6). No `(P-sound)` branch. |
| `O2` closed | **NO.** No `(P-complete)`, no `(P-sound)`, no certificate, no `O(nL)` package. |

Epistemic reading: Theorem 3.1 is a genuine uniform probability bound for the
A-line likelihood process with an explicit constant; it is not a branch, not a
coverage proof and not a lower bound. Section 4 proves only boundary facts
about the coverage route.

## 1. Setting and imports (audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`Sigma = {A,C,G,T}`. `C_506 = C_506(L)` is the class of primitive circular DNA
words `S` of length `h = |S| >= L` whose own-length `L`-spectrum fibre is a
singleton; a circular word is a rotation class `[S]`. For one read

```
q_S(y) = (1/h) sum_{x in Z_h} prod_{i=0}^{L-1} K(S_{x+i}, y_i),   y in Sigma^L,
P_w(y) = prod_{i=0}^{L-1} K(w_i, y_i),   P = P_{A^L}.
```

`N*`, Definition V (the fixed deterministic `O(nL)` verifier `VERIFY_u`) and
Definition P (`(P-complete)` on a home class `H_q`, `(P-sound)` against every
`S in C_506` with `|S| <= B`) are as in
[composition3-promise-506.md](composition3-promise-506.md) §1, §1.2, §3.2
(audited). `R2`, `R2_open` are as in [r2-open-506.md](r2-open-506.md) §1.2
(audited).

Imported audited facts, used only in their repaired forms:

- **(H_A membership).** For every `L >= 400` and every `h` with
  `6L/5 <= h < K`, the word `A^{h-1}C` lies in `C_506 cap R2_open`
  ([r2-open-506.md](r2-open-506.md) Theorem 2.2, audited). Write
  `H_A(L) = {A^{h-1}C : 6L/5 <= h < K}`.
- **(A-line read law).** For `g = A^{h-1}C` and `h > L`,
  `q_h(Y) = P(Y)(h+delta(Y))/h` with `delta(Y) = 56 n_C(Y) - (56/57) n_A(Y)`
  ([x10-o2-qeval-506.md](x10-o2-qeval-506.md) Theorem 3.2 and Theorem 5.2,
  audited after R-O2QE-3/R-O2QE-4).
- **(X5(2)).** `N*(B,L,delta) >= c_B B^4 t/L`, `c_B = 1/52500`,
  `t = log2(1/delta)`, `B > L` ([composition3-promise-506.md](composition3-promise-506.md)
  §4, audited).
- **(Minimax separation).** For `S, S' in C_506` with `|S|,|S'| <= B`, not
  rotations of each other, and `n >= N*(B,L,2^-t)`,
  `||q_S^{tensor n} - q_{S'}^{tensor n}||_TV >= 1 - 2^{1-t}`
  ([middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
  §5 Lemma 5.3, audited).

## 2. The A-line likelihood process (exact)

Throughout, `delta_j = delta(Y_j)`, `f_n(h) = sum_{j=1}^n log(1+delta_j/h)` for
`h >= L`, and `h0` is the truth.

**Lemma 2.1 (closed form and the delta identity; restated from audited sources).**
For `h > L` and every `Y in Sigma^L`:

```
q_h(Y) = (1/h)(19/20)^{n_A}(1/60)^{L-n_A}[(h-L)+n_A/57+57n_C+n_G+n_T]
       = P(Y) (h + delta(Y))/h.
```

*Proof.* The first equality is qeval Theorem 3.2 (audited). The second: the
bracket equals `h - n_A - n_C + n_A/57 + 57 n_C = h - (56/57)n_A + 56 n_C = h + delta`,
using `n_G+n_T = L-n_A-n_C`. `[]`

**Lemma 2.2 (exact moments of `delta`; proved here).** With
`v = E_P[delta^2] = 863968/16245 = 53.18363...`:
1. `E_P[delta] = 0` and `E_P[delta^2] = vL`.
2. For every `h > L`: `E_h[delta] = vL/h`.
3. For every `h > L`: `E_h[delta^2] = vL + E_P[delta^3]/h`, hence
   `Var_h(delta) = vL - (vL/h)^2 + E_P[delta^3]/h`.

*Proof.* (1) `delta` is a sum of `L` iid copies of `X = 56 1[Y=C] - (56/57) 1[Y=A]`
under `P`; `E_P X = (1/60)56 - (19/20)(56/57) = 14/15 - 14/15 = 0` and
`E_P X^2 = (1/60)56^2 + (19/20)(56/57)^2 = 863968/16245`. (2) By Lemma 2.1,
`E_h[f] = E_P[(1+delta/h)f]`; take `f = delta`. (3) Take `f = delta^2`. `[]`

The verifier checks (1)-(3) by exhaustive enumeration at `L = 1,2,3,4` and
`h = L+1, 2L, 3L+1`.

**Lemma 2.3 (shape of the profile; proved here).** Put
`g_n(h) = sum_j delta_j/(1+delta_j/h)`. Then
`g_n'(h) = sum_j delta_j^2/(h+delta_j)^2 >= 0`, so `g_n` is nondecreasing, and
`f_n'(h) = -g_n(h)/h^2`. Hence `f_n` is increasing where `g_n < 0`, decreasing
where `g_n > 0`, has at most one local maximum, and `lim_{h -> infinity}
f_n(h) = 0`. The integer maximizer over `[L, Hcap]` is located by binary search
on the sign of `g_n`.

*Proof.* `h + delta_j >= L - 56L/57 > 0` because `h >= L` and
`delta >= -56L/57`. The derivative of `delta/(1+delta/h) = delta h/(h+delta)`
is `delta^2/(h+delta)^2`. The rest is the sign pattern of a nondecreasing
function. `[]`

The verifier certifies, for fixed exact histograms, that `g_n` is nondecreasing
and that `f_n` increases then decreases, using rational logarithm intervals
with a proved remainder (so no floating point enters).

## 3. Uniform-in-`h'` identification on `H_A`

**Theorem 3.1 (uniform A-line identification; proved here).** Let `L >= 400`,
`h0 >= 6L/5`, `u >= 3`, `B >= h0` and `n >= C_A N*(B,L,2^-u)` with
`C_A = 2^27`. Put `Hcap = max(L, floor((nL/u)^{1/4}))`. For `Y_1,...,Y_n` iid
from `q_{h0}`, with any tie-break among maximizers,

```
Pr[ argmax_{h in [L,Hcap] cap Z} f_n(h) != h0 ] <= 2^-u.
```

In particular this holds for every `h0 in H_A(L)` (only `h0 >= 6L/5` is used,
not `h0 < K`).

*Proof.* Write `H(h,h0) = sum_Y sqrt(q_h(Y) q_{h0}(Y)) in (0,1]` (Bhattacharyya).
For `h != h0`, by concavity of `x -> sqrt(x)`,
`Pr_{h0}[f_n(h) >= f_n(h0)] = Pr[prod_j q_h(Y_j)/q_{h0}(Y_j) >= 1]
<= H(h,h0)^n`. Let `a = max(h,h0)`, `b = min(h,h0)`, `d = |h-h0|`. In the
direction "truth `a`, candidate `b`" (the bound is symmetric, so either
direction may be used), with `Z = q_b/q_a - 1` under `q_a`:
`1 - H = E[(sqrt(1+Z)-1)^2/2]` and
`(sqrt(1+Z)+1)^2 <= 2(2+Z) <= 2(2+M)` with `M = max |Z|`, so
`H <= exp(-chi^2(q_a||q_b)/(4(2+M)))`. The A-line chi-square of
[x10-o2-qeval-506.md](x10-o2-qeval-506.md) Theorem 5.2(3) gives (it is stated
there for `h, h' > L` and holds at `b = L` by the same algebra)

```
chi^2(q_a||q_b) = (b-a)^2/(a b^2) E_P[delta^2/(a+delta)]
                >= d^2 v L/(a b^2 (a+56L)),
M <= d 56L/(b(a-L)),
```

using `E_P[delta^2/(a+delta)] >= E_P[delta^2]/(a+56L)` and
`0 < a + delta <= a + 56L`, `a + delta >= a - 56L/57 >= a - L`.

*Region 1: `a <= 2b`.* Then `d/b <= 1`, so `M <= 56L/(a-L) <= 56L/(h0-L) <= 280`
(`h0 >= 6L/5`). Also `a <= 2h0`, `b^2 <= h0^2` and
`a+56L <= 2h0+56L <= (146/3)h0`, so `a b^2 (a+56L) <= (292/3) h0^4` and

```
exponent >= n v L d^2 / (109792 h0^4),   109792 = 292*4*282/3.
```

Since `n >= C_A c_B h0^4 u/L`, the exponent is at least `a_I d^2` with
`a_I >= c_A u`, `c_A = 2^27 v/(52500*109792) = 1.23839...`; at `u = 3`,
`a_I = 3.71517...`. The verifier certifies
`2 sum_{d>=1} exp(-c_A u d^2) <= 2^-u` for every `u >= 3` (at `u = 3` the
two-sided sum is below `0.05`); the factor `2` is the two candidates
`h = h0 +- d` at each distance `d`.

*Region 2: `a > 2b`.* If `h > 2h0` then `chi^2 >= (h^2/4) vL/(h h0^2 (h+56L))
>= 3vL/(292 h0^2)`; if `h < h0/2` then `chi^2 >= (h0^2/4) vL/(h0 h^2 (h0+56L))
>= vL/(229 h0^2)`. In both cases `2+M <= 338`. Hence the exponent is at least
`n v L/(309608 h0^2)`, `309608 = 229*4*338`. The number of such `h` is at most
`Hcap`. At the least promise `n`, `Hcap < 4096` and, since `h0 <= B <= Hcap`,
the exponent is at least `v u Hcap^2/309608 = 6002.87...` at `L = 400`,
`u = 3` (the value `758.857...` recorded for `h0 = 6L/5` is the exponent there
divided by `L`, a valid but weaker lower bound). In terms of
`z = Hcap = (nL/u)^{1/4}` the exponent is at least `v u z^2/309608`, and
`z exp(-v u z^2/309608)` is decreasing for `z^2 > 309608/(2uv)`, which the
promise range satisfies; at fixed `z` the exponent is linear in `u` with slope
`v z^2/309608 > ln 2`. So this region contributes at most `2^-u` as well (in
fact far less; exact checks in the verifier).

Both regions together give `Pr[exists h != h0 : f_n(h) >= f_n(h0)] <= 2^-u`
(each region is below `2^-u` at `u = 3` with margin, and the ratio to `2^-u`
decreases in `u`), and `argmax != h0` is contained in that event. `[]`

**Lemma 3.2 (the profile maximizer is `O(nL)`-computable up to exact
comparison; proved here).** The histogram of `delta` over `n` reads is formed
in `O(nL)` word operations with `O(L^2)` space (`delta` depends only on
`(n_A,n_C)`, so there are at most `(L+1)(L+2)/2` distinct values). Evaluating
`f_n(h)` costs `O(D)` for `D` distinct values, `D <= min(n,(L+1)(L+2)/2)`, and
the sign of `g_n(h)` is the sign of the integer/rational polynomial
`sum_delta c_delta delta prod_{delta' != delta}(h+delta')`. By Lemma 2.3 the
maximizer is found by binary search in `O(log Hcap)` sign evaluations, i.e. at
most `O(min(n,L^2) log(nL)) = O(nL)` word operations for the search itself.

*Caveat (stated, as in [x10-o2-qeval-506.md](x10-o2-qeval-506.md) §0 for the
exact rational).* Exact comparison of the two integers adjacent to the sign
change is a big-integer comparison of numbers with `Theta(D log L)` bits, not a
bounded-word operation; the `O(nL)` count covers the scan, the histogram and
the number of sign evaluations, not the bit cost of exact comparison. The
decision procedure at fixed precision, or the exact rational comparison, is
what the statement above provides.

**Remark 3.3 (what Theorem 3.1 is and is not).** It is the uniform-in-`h'`
statement: one bound that holds simultaneously for every candidate `h'` in the
cap, with no union over an infinite set because the cap is a function of
`(n,L,u)` only and `B <= Hcap` at the promise scale. It is `h`-correctness on
`H_A` (the language used for `W_band` in composition3 §6.4), with
`c_q <= C_A`. It is **not** `(P-complete)`: no certificate accepted by a fixed
`VERIFY_u` is constructed, and it says nothing about `(P-sound)`. It uses
neither `h` nor `B` of the input: the cap is `(n,L,u)`-only.

## 4. Coverage: reduction and the exact boundary

**Definition 4.1.** For a branch `q = (H_q,N_q,out_q)` let `E_q` be the event
that `out_q` returns a pair `(g,C)`, and `G_q` the returned word. `q` is
promise-certified if `(P-complete)` holds on `H_q` and `(P-sound)` holds for
every `S in C_506`.

**Proposition 4.2 (the exact test behind a branch; proved here).** Let `q` be
promise-certified with `H_A subseteq H_q`. Fix `h in H_A`, `B >= h`, `u >= 3`
and `n >= max(N_q(B,L,u), C_0 N*(B,L,2^-u))`. Then

```
P_h[E_q and G_q in [A^{h-1}C]] >= 1 - 2^-u,
P_S[E_q and G_q not in [S]] <= 2^-u   for every S in C_506 with |S| <= B,
TV(q_h^{tensor n}, q_S^{tensor n}) >= 1 - 2^{1-u}   for every such S != [h].
```

*Proof.* The first two displays are the two clauses of Definition P; the third
is the standard two-point argument (a rule satisfying both displays for the
pair induces a test with maximum error `<= 2^-u`, hence
`TV >= 1 - 2^{1-u}`), consistent with the imported minimax separation. `[]`

**Proposition 4.3 (the A-line sufficient statistic; proved here).** `q_h(Y)`
depends on `Y` only through `(n_A(Y), n_C(Y))`. Consequently
`q_h(pi Y) = q_h(Y)` for every permutation `pi` of `Sigma` fixing `A` and `C`,
and the entire A-line likelihood process has the same law under two truths
`S, S'` with `law(n_A,n_C | q_S) = law(n_A,n_C | q_{S'})`.

*Proof.* Lemma 2.1: both `P(Y)` and `delta(Y)` are functions of `(n_A,n_C)`.
`[]`

**Proposition 4.4 (the `1`-mer ambiguity of the A-line; proved here).** Let
`S in C_506`, `h > L`, and suppose
`law(n_A,n_C | q_S) = law(n_A,n_C | q_h)`. Then `S` is a word over `{A,C}`
with `|S| = m h` and exactly `m` occurrences of `C`, for some integer `m >= 1`.
For `m = 1`, `S = A^{h-1}C` up to rotation.

*Proof.* The cell law determines `E[n_A]`, `E[n_C]` and `E[n_G]+E[n_T]`, and
`K(a,G) = K(a,T)` for every `a` recovers the two separately from the sum;
`E[n_c] = sum_i Pr[Y_i = c] = L (1/h) sum_x sum_i K(S_{x+i},c)
= L (K f_S)_c` with `f_S = N_1(S)/|S|` (one line, no import); equality with
`q_h` gives `K f_S = K f_h`, and `K` is invertible (qeval Theorem 2.2(1)),
so `f_S = f_h`, i.e.
`f_A = (h-1)/h`, `f_C = 1/h`, `f_G = f_T = 0`. Thus `S` has no `G`/`T`, and with
`m = #C(S)` one has `m/|S| = 1/h`, i.e. `|S| = m h`. `[]`

For `m >= 2` such words exist (`A^{mh-m}C^m`), and the `1`-mer mean is the same
for every `m`; the verifier checks that at `(L,h) = (2,3)` the `m = 2` instance
`A^4C^2` has the same mean of `n_C` but a different second moment. The full read
does separate them:

**Proposition 4.5 (full-read injectivity; imported repaired).** For
`g, S in C_506`, `q_g = q_S` if and only if `[g] = [S]`
([x10-o2-qeval-506.md](x10-o2-qeval-506.md) Theorem 2.2(4) after repair
R-O2QE-1, audited; note the proportional-spectrum counterexample `ACA` /
`ACAACA` at `L = 2` shows that equal spectra up to scaling can occur across
lengths outside `C_506`). Hence the full read law separates the A-line from
every other truth, while the sufficient statistic of Proposition 4.4 does not.

**Proposition 4.6 (pairwise coverage is free at `N*`; proved here from
imports).** By the imported minimax separation, at `n >= N*(B,L,2^-t)` every
pair `S, S'` of distinct `C_506` truths of length `<= B` is `2^-t`-separated,
so the optimal two-point test already has maximum error at most `2^-t` at
`C = 1`. The explicit A-line chain of Theorem 5.3 of the qeval note gives the
same at `C <= 1.23 x 10^8` (uniform) and `4538.85...` at the pinned instance;
for two A-line truths the Bhattacharyya route with the exact `M <= 280` gives
`C_pair <= 2085` at `u = 3` (`= 4(2+280) u ln2/(2(1-2^{1-u})^2)`, exact in the
verifier). The difficulty of coverage is therefore not the pairwise scale but
simultaneity: one decision rule must work against every alternative at once.

**Boundary 4.6 (exactly what is missing).** A branch with `H_A subseteq H_q`
that is promise-certified must exhibit one event `E` (its output event) with

```
sup_{h in H_A} P_h[E^c] <= 2^-u     and     sup_{S in C_506 \ H_A} P_S[E] <= 2^-u,
```

at the same `n >= C N*(B,L,2^-u)`. Theorem 3.1 supplies the first half for the
profile event `E = {argmax f_n = h}` with an explicit `C_A`; the second half is
the composite goodness-of-fit problem. Propositions 4.3-4.5 locate its exact
obstruction: the A-line sufficient statistic `(n_A,n_C)` is not separating on
`C_506` (`m >= 2` in Proposition 4.4, and letter permutations fixing `A,C`),
while the full read is separating (Proposition 4.5). Consequently any
`(P-sound)` proof must test full-read structure beyond the A-line likelihood,
and no `O(nL)`-evaluable statistic with a proved uniform level `2^-u` over
`C_506` and power `2^-u` over the whole A-line is constructed here or in the
accepted notes. This is the sharpest honest boundary of the packet: uniformity
is solved (Theorem 3.1), coverage is not, and the missing object is a single
composite test, not a pairwise bound.

## 5. What is proved, imported, computed, open

**Proved here.** Lemma 2.2 (moments of `delta`); Lemma 2.3 (profile shape and
unimodality); Theorem 3.1 (uniform-in-`h'` identification with `C_A = 2^27`);
Lemma 3.2 (computability up to exact comparison); Proposition 4.2 (the test
behind a branch); Proposition 4.3 (A-line sufficiency); Proposition 4.4 (the
`1`-mer ambiguity); the reductions of Boundary 4.6.

**Imported audited.** `C_506`, `q_S`, `N*`, Definitions V/P
(composition3-promise); `H_A subset C_506 cap R2_open` (r2-open Theorem 2.2);
the A-line read law and its `TV`/chi-square formulas
(qeval Theorems 3.2, 5.2, 5.3 after R-O2QE-1..7); `X5(2)`; the minimax
separation (middle-band-certified-branch Lemma 5.3).

**Computed exact (finite).** The companion verifier, `4048` checks: the closed
form and the delta identity exhaustively at small `(L,h)`; the moments; the
unimodality with rational logarithm intervals; the constant arithmetic
(`c_A = 1.23839...`, `a_I = 3.71517...` at `u = 3`, the two-sided union tail
`0.0494 < 1/8`, the far-region exponent `6002.87...` at the worst truth); the
cap inequality; the cell
statistics and the `m = 2` ambiguity; the pairwise/TV constants; semantic
mutations.

**Open.** `(P-sound)` for a branch on any home class covering `R2_open`; a
verified certificate for the A-line identification; the composite test of
Boundary 4.6; `(SUP')`; `X8'`; `O2`; milestone 2. Also open: whether the
`O(nL)` exact-comparison cost can be made bounded-word (Lemma 3.2 caveat).

**Not claimed.** No `O2` closure; no `(P-complete)`/`(P-sound)` branch; no
general lower bound for `O(nL)` algorithms; no upgrade of any gap-map leaf; no
claim that `(P-sound)` is statistically impossible (`N*` is defined so that the
minimax estimator separates every pair, so the obstruction recorded here is
algorithmic: an `O(nL)` certificate and one composite test).

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o2_hacoverage.py` runs `4048` exact
checks (standard library only; exact integers and `Fraction`s; no floating
point in any assertion; the total is pinned in the script):

- **Block A.** The A-line closed form against the definition, exhaustively
  over all reads at `(L,h) = (2,3), (2,4), (2,7), (3,4), (3,5), (3,6),
  (3,10), (4,5), (4,6), (4,8), (4,13)`, and the delta identity
  `q_h = P(1+delta/h)` at each.
- **Block B.** `E_P[delta] = 0`, `E_P[delta^2] = vL`,
  `E_h[delta] = vL/h`, `E_h[delta^2] = vL + E_P[delta^3]/h` by exhaustive
  enumeration at `L = 1..4` and `h = L+1, 2L, 3L+1`.
- **Block C.** For three fixed exact `delta`-histograms: `g_n` nondecreasing,
  and the profile increases then decreases, certified with rational logarithm
  intervals (proved atanh remainder); the sign change agrees with the root of
  `g_n`.
- **Block D.** The constant arithmetic of Theorem 3.1: the chi-square and
  `M` denominators, `a_I` bracketed in `(3.71,3.72)` at `u = 3`, the two-sided
  union tail in `[0.048,0.050]` and `<= 2^-u` for `u = 3,4,5,10,100`, the
  minimal promise `n`, the cap `3413 < 4096`, the far-region exponent
  `6002.87...` at the worst truth and its monotonicity.
- **Block E.** `C_A c_B >= 1` (the cap inequality), pinned in `(2555,2557)`.
- **Block F.** A-line sufficiency on `(n_A,n_C)`; the `1`-mer forcing lemma at
  `m = 1` and the `m = 2` conclusion (`{A,C}`-words with two `C`s); the `m = 2`
  second-moment mismatch.
- **Block G.** The pairwise coverage constant `C_pair` at `u = 3,4,5,10,100`
  and the TV formula with the exact `E_P|57n_C-n_A|`.
- **Block H.** Semantic mutations: a wrong closed-form coefficient, a wrong
  `v`, a wrong `M` (the tail bound fails at `M = 560`), a wrong TV length
  factor.

## 7. Gap map

No NOTE line and no gap-map entry is added or upgraded: the `O2`/`E13` leaf
stays `OPEN` in [m2-gap-map-506.md](m2-gap-map-506.md). This note is
unaudited and proposes no label change.

## Ledger

- **Question.** After the merged `o2-qeval` audit, deliver option (b) for `O2`
  (`X8'` on `R2_open`, exactly `epsilon = 1/20`): a uniform-in-`h'` analysis of
  the A-line likelihood process turning the pairwise bounds of Theorem 5.3
  into `(P-complete) on H_A`, plus a coverage argument for `(P-sound)`, or the
  sharpest honest boundary on exactly where uniformity or coverage fails,
  with explicit constants.

- **Result.** Uniformity is delivered as a theorem: at
  `n >= C_A N*(B,L,2^-u)`, `C_A = 2^27`, the A-line profile maximizer over
  `[L, Hcap]`, `Hcap = max(L, floor((nL/u)^{1/4}))`, equals the truth with
  probability `>= 1-2^-u`, uniformly over `h0 >= 6L/5`, `B >= h0`, `u >= 3`
  (Theorem 3.1; in particular on `H_A`). The proof splits the union over `h'`
  into `|h'-h0| <= h0/2`, where the exact A-line chi-square gives the exponent
  `a_I d^2` with `a_I >= 1.23839... u`, and the far region, whose count is
  covered by an exponent of `6002.87...` at the least promise `n`. Coverage is
  a boundary: a promise-certified branch is exactly one event `E` that is
  `2^-u`-likely on all of `H_A` and `2^-u`-unlikely on all of `C_506 \ H_A`
  (Proposition 4.2); the A-line sufficient statistic `(n_A,n_C)` is exactly
  non-separating on `C_506` (`m >= 2` in Proposition 4.4, letter permutations),
  while the full read is separating (Proposition 4.5); pairwise coverage is
  free at `N*` (Proposition 4.6); the missing object is a single `O(nL)`
  composite test (Boundary 4.6). No branch, certificate or `(P-sound)` is
  constructed.

- **Epistemic class.** One proved uniform probability theorem (Theorem 3.1)
  with an explicit constant, proved exact lemmas, and a boundary/reduction
  section. Imported audited: the A-line law, `H_A` membership, `N*` bounds,
  Definitions V/P. Exact finite: the companion verifier (`4048` checks). No
  `O2` closure, no branch, no lower bound.

- **Assumptions.** Scope lock
  ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)); exactly
  `epsilon = 1/20`; `L >= 400` (the inequality chain itself only uses
  `h0 >= 6L/5`); `u >= 3`; `B >= h0`; Definitions V/P; the word-RAM model of
  the scope lock for every cost statement.

- **Evidence.** `docs/research/x10-o2-hacoverage-506.md`;
  `docs/research/verify_506_x10_o2_hacoverage.py` (`4048` exact checks, about
  `9` s, `13` MB peak); the imported audited notes cited in Section 1.

- **Failed approaches / ruled out (this note).** Using the full MLE over an
  uncapped `h'` range: `f_n(h) -> 0` and the derivative sign is governed by
  `sum_j delta_j`, so the cap `Hcap` is needed and is forced by the promise
  (`B <= Hcap`). Proving coverage from the A-line sufficient statistic alone:
  it is blind at `m >= 2` and to letter permutations fixing `A,C`
  (Propositions 4.3-4.4). Pairwise union bounds as a coverage proof: the
  A-line union at the promise scale is `O(1)`-effective, so pairwise bounds do
  not see the `m`-fold ambiguity; the obstruction is the composite level, not
  the scale.

- **Recommended next packet.** A `(P-sound)` GOF for the A-line at `C N*`:
  a computable full-read statistic whose level over `{q_h}` is `2^-u` and whose
  power against every `S in C_506 \ H_A` is `2^-u`, using the `m`-fold family
  `A^{mh-m}C^m` (Proposition 4.4) and the audited pair `S, T` as the first
  adversarial instances; or a proof that no such statistic exists in a stated
  `O(nL)` interface class. Do not upgrade `O2` without the full
  `(P-complete)` + `(P-sound)` + certificate + `O(nL)` package.

- **Branch/commit.** `research/506-s50-o2hacoverage-20261223`, based on
  `origin/optimal-noisy` at `8d7c8be5` and merged with `origin/optimal-noisy`
  at `6e29c8ce` before publication; the packet commits contain this note and
  its verifier only.
