# Multi-cycle separation for `X7'` on `R3`, and why pair-balance forces a shared factor (#506, milestone 2, leaf O1)

Status: **research note; new proofs here modulo the audited imports named
below; no Lean; no manuscript change; not independently audited.**
Session 50, 2026-12-13, branch `research/506-s50-x7multi-20261213`, based on
`origin/optimal-noisy` at `98f790a2` (merge 153, with
[x7-tail-506.md](x7-tail-506.md) and its audit
[x7-tail-audit-506.md](x7-tail-audit-506.md)). Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate. Milestone 2 is
**not** claimed and no general lower bound is proved. It addresses leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md) after merge 153: inside
`{L >= 400} cap R3`, the remaining parts

- (i)/(ii) multi-cycle truths (`J >= 2`) with `lcm(varying) >= L`, or with
  `lcm(varying) <= L-1` and eligible gap `Delta <= 127L/128`;
- (iii) `J = 1`, `p >= L` truths whose degree-`<=2` numerators are all below
  threshold (pair-balanced; no home-slice instance exhibited);
- (iv) `not (D)` with `D > n/4`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; unknown-length primitive singleton-fibre truths, branching allowed,
common read length `L`, estimator knows neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)` for `n >= 1` including
undersampled inputs).

Companion finite check:
[`verify_506_x7_multi.py`](verify_506_x7_multi.py) (standard library only;
exact integers and `Fraction`s; no floating point in any decision). It checks
the constants, the ring hypotheses of the two instances, the pair-balance
identity and divisibility step, and a small-`L` census; it does not check any
analytical proof.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **obstructed** (for the named method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Multi-cycle arm, `J >= 2`: `(P-sound)` for every truth at the unchanged `52500 C_eff` scale | **PROVED here** (Theorem 2.2) |
| 2 | Multi-cycle arm: `(P-complete)` on its length-proportional home slice, exact constants independent of `L` | **PROVED here** (Theorem 3.2) |
| 3 | Three explicit home-slice instances at `L = 400` with two heavy cycles, decoded in every `J` case (multi-cycle arm when `J = 2`; two with `lcm >= L`, one in part (ii) with `lcm = 399`) | **PROVED here** + verified finite (Sec. 4; `J` caveat) |
| 4 | Part (iii): complete pair balance forces `gcd(p, h - m p) > 1` | **PROVED here** (Theorem 5.1) |
| 5 | Part (iii) at `400 <= L <= 87381`: a pair-balanced `J = 1` truth with `gcd = 1` does not exist | **PROVED here** (Corollary 5.2) |
| 6 | Part (iii) with `gcd > 1`; existence of pair-balanced truths at `L >= 400`; at `L > 87381` the sub-threshold truths with a nonzero numerator | **OPEN** (census at small `L`, Sec. 5.3) |
| 7 | Part (iv): sparse coarse stage for `D > n/4` | **NOT DONE** (no result; Sec. 6) |
| 8 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x7-residual-506.md](x7-residual-506.md) Sec. 1.1 (source
facts): `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA truths
of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n` iid
uniform-start oriented length-`L` reads; the estimator sees `n, L, delta` and
the reads, never `h` or `B`. Regimes `R0`-`R4`, `K = ceil(L sqrt(V^L))`,
`K4 = max(64K, ceil((D K L)^{1/4}))`, `V = 3307/3136`, `D = 4^L`,
`R3 = {K <= h < K4}`, `c_B = 1/52500`, `X5(2)`:
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`. On `R3` the second dense clause is
automatic (`h >= K`), so `not (D) <=> h^4 < L 4^L` (residual Sec. 4.2,
audited).

The spectrum graph has vertices the `(L-1)`-mers and edges the length-`L`
windows with multiplicity; a **heavy** edge has multiplicity at least two;
`P(S)` is the set of lengths of simple directed cycles of heavy edges.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Dense coarse stage | on `(D)` replaced by the runtime guard `D <= n/4` on `R3` and `n >= C_Q h^4 u/L`: support `A` exactly the true one and `\|z_w - c(w)/h\| < u = 1/(64U)` on an event `E` of failure `<= 2^{-u-7}`; training guard from `h >= K` | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Secs. 2-3 (audited), [x7-residual-506.md](x7-residual-506.md) Sec. 4 (audited) |
| Monotone chain | eligible lengths `H` (with `7/8 <= H z_min <= 9/8`, total `H`, balanced) form a chain containing `h` on `E`; any two eligible spectra differ by nonnegative integer laps with constant positive flow on disjoint heavy cycles (the **varying cycles**); the support of `c_{H+} - c_{H-}` contains every varying edge | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 3 (audited) |
| Fixed-`Q` branch assembly | `out_7^{(Q)}` with ceiling constant `C_Q(Q)`, group guard `m >= 2^14 K_Q U^4/L`, majority over `g = u+4` groups (per-group failure `<= 1/64` gives majority failure `<= 2^{-2g} <= 2^{-u-4}`), worst-case `O_Q(nL)` including undersampled inputs | [x7-q3-506.md](x7-q3-506.md) Secs. 2-5 (audited) |
| Absorption | at `n >= N_7(B,L,u) = ceil(C_eff B^4 u/L)`, `U >= B >= h` and `m+1 >= 3 C_eff U^4/(14L)`, hence `m >= 3 C_eff U^4/(28L)` | [x7-residual-506.md](x7-residual-506.md) Sec. 4.1 (audited) |
| General pattern statistic | for a degree-`r` pattern `P` with span `b` and `q = L-b >= 1`: `E[Z_P] = d_h(P)/h` and `Var(Z_P) <= Var_P := r^2 alpha^{2r}/q + 1`; for `r <= 2`, `Var_P <= 6` | [x7-tail-506.md](x7-tail-506.md) Lemma 3.1 (audited in the tail audit, block [G]) |
| Tail arms | strip arm and general single-cycle arm at `J = 1`, constants `C_eff`, `C_{0,7}^{eff} = 52500 C_eff`, `c_eff = 105000 C_eff` | [x7-tail-506.md](x7-tail-506.md) Theorems 2.3-2.4, 3.3-3.4 (audited, PASS with RA1-RA6) |
| Selector | `X3'` with `k` branches, design `s = 4`, `u = ti + 4`, `G = 10^9`, final `C = 2^4149`; a branch with `125 c_q <= 2^4148` schedules unchanged (`Q <= 1021`); tag 0 is the existing `X7'` slot | [x7-q3-506.md](x7-q3-506.md) Sec. 5.1 (audited) |
| Ring lemma | heavy disjoint cycles `C_1..C_J` joined by internally vertex-disjoint light paths (one light in/out per cycle) implies singleton fibre | [x7-q3-506.md](x7-q3-506.md) Sec. 7.3 (audited) |

No import is used outside its audited scope. In particular the narrowed gap
statement of residual Sec. 3.2 is respected: every gap assertion below is
either a runtime-computed `Delta`, or the exact spacing of the candidate
means of a length-proportional pattern, or a multiple-of-`p_0` statement.

### 1.3 The extended branch

The branch is `out_7^{(Q)}` of the residual note Sec. 2.3 with the two tail
fine methods appended (strip, general single-cycle) and now a third,
**multi-cycle** method, in this order: singleton, large-gap, `(B)`/`(C_Q)`
pattern, span-`p`, strip, general single-cycle, **multi-cycle** (Sec. 2),
abstain. Every guard of the new method is computed from the training block
only (support, eligible list, difference graph); the certification groups are
fresh reads, exactly as in the audited assembly. Conditional on the training
block and on `E`, the first firing method is deterministic, so the soundness
budget is `Pr[E^c] + 2^{-u-4} <= 2^{-u-7} + 2^{-u-4} < 2^-u`; no union bound
over methods is taken. Constants `C_eff`, `C_{0,7}^{eff} = 52500 C_eff`,
`c_eff = 105000 C_eff` are unchanged, so Theorem 2.5 of the residual note
(scheduling at `Q <= 1021`, final `C = 2^4149`) applies verbatim: the new arm
adds no selector call, so `k` and the factor `125` are unchanged.

Work accounting for the new method (inside the fine stage, after the imported
training guards pass, so `s <= U <= n` on the passing path): the pattern
search costs `O(sL)` counter increments, the per-pattern candidate means and
the exact guard cost `O(U)` per pattern, the statistic costs `O(L)` per
certification read, selection `O(gU)`. Total `O(sL + 16UL + gU + gL)`; with
`s, U <= n` and `gU = O(n)` from the fine assembly guard this is `O(nL)`
(Sec. 2.4). Exact rationals have
denominators dividing fixed powers of `56` times powers of group sizes, as in
the imported accounting.

## 2. The multi-cycle arm

### 2.1 Definition

Work on the training block. Let `H_- = H_1 < H_2 < ... < H_r = H_+` be the
eligible list, `C_1,...,C_J` the varying cycles of `c_{H+} - c_{H-}` (on `E`
the true ones), `p_j = |C_j|`. On `E` the imported monotonicity gives, for
every eligible `H`,

```
c_H = c_{H-} + sum_j k_j(H) 1_{C_j},   k_j(H) >= 0 integers,
H - H_- = sum_j p_j k_j(H).
```

The searched family is the tail family: the `4` letters and the `16(L-1)`
letter pairs at offsets `(0,t)`, `1 <= t <= L-1`, so the span is `<= L-1` and
`q = L - b >= 1`. For such a pattern `P` let

```
d_H(P) = sum_w c_H(w) 1[w matches P at the normalized offsets],
e_j(P) = #{distinct windows w on C_j : w matches P},
```

so that `d_H(P) = d_{H-}(P) + sum_j k_j(H) e_j(P)` and the candidate means
are `mu_H = d_H(P)/H`. The statistic `Z_P` is the audited placement average
(Sec. 1.2), with mean `d_h(P)/h` and variance `<= Var_P`.

The **multi-cycle arm** fires only if:

```
(M1) J >= 2: the difference graph c_{H+} - c_{H-} has at least two cycles;
(M2) for the selected pattern P (first in the fixed order passing):
     (a) mu_H = d_H(P)/H is strictly monotone in H along the eligible list
         (all adjacent differences have one sign, checked exactly);
     (b) for every adjacent pair H < H':
         m (d_H H' - d_{H'} H)^2 >= 256 Var_P (H H')^2
         (exact integer inequality).
```

Per group the output is the eligible `H` minimizing `|d_H(P)/H - zbar|`
(exact rational comparisons, `O(U)` per group); the majority over the
`g = u+4` groups is taken, else the arm abstains. If `J = 1` the arm may still
run, but (M1) is the multi-cycle guard and the single-cycle method is tried
first.

Note (M2)(b) for adjacent pairs together with (M2)(a) implies the same
inequality for **every** pair `H < H'`: dividing (M2)(b) by
`(H_i H_{i+1})^2` says each adjacent mean gap is at least
`16 sqrt(Var_P/m)` (with no denominator), and monotonicity gives
`|mu_H - mu_H'|` as the sum of the adjacent gaps between them, of which
there is at least one, so `|mu_H - mu_H'| >= 16 sqrt(Var_P/m)`.
[Audit XA1: an earlier display here carried spurious factors
`1/(H_i H_{i+1})` and `1/(H H')`; the bound above is the exact one and
the conclusion is unchanged.]

### 2.2 Soundness

**Theorem 2.2 ((P-sound) of the extended branch with the multi-cycle arm;
proved here).** For every fixed `Q`, every `L >= 2`, `B >= L`, `S in C_506`
with `|S| <= B`, every integer `u >= 3` and every
`n >= C_{0,7}^{eff} N*(B,L,2^-u)`, the extended branch of Sec. 1.3 returns a
tag-0-verified pair `(g,C)` with `g` not a rotation of `S` with probability at
most `2^-u`.

*Proof.* The previously present methods are sound at this scale by the
audited assembly and the tail theorems. Off `E` (failure `<= 2^{-u-7}`)
anything may happen and is charged there. On `E`, if the multi-cycle arm's
guards fail it abstains. Suppose (M1), (M2) pass for `P` and it fires. Set
`tol = 8 sqrt(Var_P/m)`. If `|zbar - mu_h| < tol`, then for every other
eligible `H`, `|zbar - mu_H| >= |mu_h - mu_H| - |zbar - mu_h| > 2 tol - tol =
tol > |zbar - mu_h|`, so `h` is the unique nearest candidate (the two-tolerance
separation is exactly what (M2)(b) and monotonicity give, as noted). By
Chebyshev and the variance import,

```
Pr[|zbar - mu_h| >= tol] <= Var_P/(m tol^2) = 1/64.
```

The majority over `g = u+4` groups fails with probability `<= 2^{-2g} <=
2^{-u-4}`. Total `<= 2^{-u-7} + 2^{-u-4} < 2^-u`. No property of the truth is
used beyond `h` being eligible on `E`: (M1) and (M2) are training-data guards.
`[]`

### 2.3 Length-proportional patterns

**Definition 2.3.** A pattern `P` is **length-proportional** if
`e_1(P)/p_1 = ... = e_J(P)/p_J`. Write the common value as `e_0/p_0` in
lowest terms (`p_0 >= 1`, `e_0 >= 0`; for `e_j = 0` all `j`, `p_0 = 1`,
`e_0 = 0`). Define the **exact numerator**

```
N_P(S) := |p_0 d_h(P) - e_0 h|     (a nonnegative integer).
```

It is computable from the training block as `|p_0 d_{H-}(P) - e_0 H_-|`.

**Lemma 2.4 (proved here).** If `P` is length-proportional then `p_0 | p_j`
for every `j`, and for every eligible `H`, on `E`,

```
d_H(P) = d_{H-}(P) + (e_0/p_0)(H - H_-),      mu_H = e_0/p_0 + A/H,
A := d_{H-}(P) - (e_0/p_0) H_-,               N_P(S) = p_0 |A|.
```

For `H != H'`, `|d_H H' - d_{H'} H| = |A| |H'-H| = N_P(S)|H'-H|/p_0 >= N_P(S)`.
If `N_P(S) > 0` then `mu_H` is strictly monotone, and the guard (M2) passes
whenever `m N_P(S)^2 >= 256 Var_P U^4`.

*Proof.* `e_j p_0 = e_0 p_j` and `gcd(e_0,p_0)=1` give `p_0 | p_j`; hence
`p_0 | sum p_j k_j(H) = H - H_-` and the displayed identity follows from
`d_H = d_{H-} + sum k_j e_j = d_{H-} + (e_0/p_0) sum p_j k_j`. Then
`d_H H' - d_{H'} H = (A + (e_0/p_0)H)H' - (A + (e_0/p_0)H')H = A(H'-H)`.
`A/H` is strictly monotone for `A != 0`; `|H'-H| >= p_0` for adjacent pairs
(they are distinct multiples of `p_0`; in fact adjacent eligible lengths
differ by at least `p_0`), and `H H' <= U^2`, so
`m (A(H'-H))^2 >= m A^2 >= 256 Var_P U^4` gives (M2)(b) for every adjacent
pair. `[]`

### 2.4 Work

`O(sL)` for the search over the support (`s` windows, `O(L)` pair counters per
window), `O(UL)` for the exact guards over the `16(L-1)+4` patterns (each
`O(U)` mean computations and comparisons with `O(log)`-bit integers and exact
rationals of bounded denominator), `O(gU)` for the group selections and
`O(gL)` for the statistics. With `U, s <= n` and `gU = O(n)` from the fine
assembly guard (`u U <= n/(49152 U V^L)`) all terms are `O(nL)`. Off the
passing path the imported saturated guards abstain within the imported
`O(nL)` accounting. The estimator is deterministic given the reads and uses
only training-derived guards: it is blind to `h` and `B`.

## 3. Completeness on the length-proportional home slice

**Definition 3.1.** Let `H7M^Q` be the set of truths `S in C_506` with
`L >= 400`, `S in R3`, and, at the given `n >= N_7(B,L,u)` with `D <= n/4`,
`B >= |S|`, one of: an old arm `(A),(B),(C_Q),(E)` applies; or
`lcm P(S) <= 127L/128`; or the strip guard of the tail note passes; or
`J = 1` and the general single-cycle arm's threshold passes; or `J >= 2`
on `E` and some searched length-proportional pattern `P` has
`N_P(S)^2 >= 14336 L/C'`.

**Theorem 3.2 ((P-complete) on `H7M^Q`; proved here).** For every
`S in H7M^Q`, `u >= 3`, `B >= |S|` and `n >= N_7(B,L,u)` with `D <= n/4`,
the extended branch returns a tag-0-verified rotation of `S` with probability
at least `1 - 2^-u`.

*Proof.* Old arms, span-`p`, strip and single-cycle are the audited tail
completeness. In the multi-cycle case, on `E` (failure `<= 2^{-u-7}`) the
chain contains `h`, `U >= B >= h`, and absorption gives
`m >= 3 C_eff U^4/(28L)`. By Lemma 2.4, `N_P(S) > 0` gives monotonicity and

```
m N_P^2 >= (3 C_eff U^4/(28L)) (14336 L/C') = 1536 (C_eff/C') U^4 >= 1536 U^4
         = 256 * 6 * U^4 >= 256 Var_P U^4,
```

so (M2) passes. If the arm fires, Theorem 2.2 gives `h` except with
probability `<= 2^{-u-4}`; the output is the Euler spelling of `c_h`, a
rotation of `S` by singleton fibre. If an earlier method fires, its audited
completeness applies. `[]`

Remarks. (i) `N_P^2 >= 14336 L/C'` is `< 1` for `L <= 87381` (exact,
verifier [A]), so at such `L` any `N_P >= 1` suffices. (ii) The theorem is
stated with `J >= 2`, and the arm fires only then ((M1)); the proofs of
Theorem 2.2 and Lemma 2.4 never use `J >= 2`, and for `J = 1` the tail's
general single-cycle arm has the same threshold, so nothing is lost by
trying that arm first.
(iii) The hypothesis `D <= n/4` is part (iv)'s runtime guard, unchanged.

## 4. Explicit home-slice multi-cycle instances

The three instances have the form `S = C_1^{m_1} C_2^{m_2} W` (circular), with
the cycles generated by the deterministic LCG shuffle of the verifier
(`make_word`), `L = 400`, and `W = T^399`. Ring hypotheses (heavy cycles
`C_1, C_2` joined by two internally vertex-disjoint light paths, count-one
windows, counts summing to `h`, heavy counts `>= 2`), `R3` and `(D)` are
checked exactly (verifier [C], [D], [D2]); by the ring lemma `S` has singleton
fibre, and it is primitive since a count-one window exists (a nontrivial
period `r` would make every window multiplicity divisible by
`h/gcd(r,h) >= 2`, as in the tail audit RA6). Hence `S in C_506` with
`P(S) = {p_1, p_2}`.

**Caveat on `J` (audit XA2).** `J` in Sec. 2.1 is the number of *varying*
cycles, while the ring hypotheses checked here are about the *heavy*
cycles, of which there are two; the varying cycles are a data-dependent
subset, so only `J in {0,1,2}` is structural. The decoding conclusions
below hold in every case: `J = 0` is a singleton eligible chain (the
singleton method outputs `h`); `J = 1` is covered by the general
single-cycle arm, whose letter numerator is `39900` for `A` at `p = 400`
in (a) and `399 p` for `T` in (b)/(c), all above the `L = 400` threshold
`14336*400/C'`; `J = 2` is the multi-cycle case of Sec. 2. The phrase
"`J = 2`" below records the case in which the multi-cycle arm is the
deciding one, not a proved fact about the chain.

**(a) Equal-length cycles, `p_1 = p_2 = 400`.** `C_1, C_2` are primitive of
length 400 with 100 of each letter, `m_1 = m_2 = M` least with
`h = 800M + 399 >= H_1 = ceil((L 4^L)^{1/4})`. Then `lcm = 400 >= L`,
so the span-`p` arm is saturated (`L0 = L`) and the strip guard fails
(`L0 <= L-1` fails); when `J = 2` the general single-cycle arm is
inapplicable ((G1) fails), and when `J = 1` it applies with `N_A = 39900`
(caveat above). Letter `A` has `e_j/p_j = 1/4` in both cycles (length-
proportional, `p_0 = 4`, `e_0 = 1`), and `d_h(A) = 200M`, so
`N_A = |4 d_h(A) - h| = 399 = |W|`; the threshold holds. Theorem 3.2 decodes
this truth.

**(b) Coprime cycle lengths, `p_1 = 399`, `p_2 = 400`.** `C_1, C_2` are
primitive words over `{A,C,G}` (no `T`) of lengths 399, 400 with
`m_1 = m_2` least with `h = 399 m_1 + 400 m_2 + 399 >= H_1`. Then
`lcm(399,400) = 159600 >= L` when `J = 2`, and the same three arms fail;
when `J = 1` the general arm applies with `N_T = 399 p >= 2793` (caveat
above). Letter `T` is
absent from both cycles (`lambda = 0`, `p_0 = 1`, `e_0 = 0`) and
`d_h(T) = 399`, so `N_T = 399`; the threshold holds and Theorem 3.2 decodes
this truth.

**(c) The multi-cycle strip territory, `p_1 = 57`, `p_2 = 7` (part (ii)).**
`C_1, C_2` are primitive words over `{A,C,G}` of lengths 57 and 7 with
`m_1 = m_2` least with `h = 64 m + 399 >= H_1`. Then
`lcm(57,7) = 399` when `J = 2`, so `L0 = 399` lies in
`(127L/128, L-1]` at `L = 400`
(`127L/128 = 396.875`): the span-`p` arm needs `L0 <= 127L/128` and fails,
while the strip arm needs the eligible gap `Delta > 127L/128`. Since
`gcd(57,7) = 1`, eligible differences `57 k_1 + 7 k_2` generate every
integer, so `Delta` can be as small as 1: on that territory the strip arm
abstains. The multi-cycle arm never uses `Delta`. Letter `T` is absent from
both cycles and `d_h(T) = 399`, so `N_T = 399` and Theorem 3.2 decodes this
truth whether or not the realized gap is large. (Whether the realized
eligible chain actually has a small gap is data-dependent and not asserted;
the point is that the arm's hypothesis does not depend on it.)

The exact values `K, K4, H_1, h` are recomputed in the verifier; no numerical
claim is made here beyond what the verifier checks.

## 5. Part (iii): pair balance forces a common factor

### 5.1 The obstruction

Throughout, `C` is a primitive cyclic word of length `p >= L >= 2`, `W` a
nonempty word, `m >= 1`, and `S = C^m W` is the circular concatenation, of
length `h = mp + w`, `w = |W|`. Write `M_t(X)(a,b) = #{x : X_x = a,
X_{x+t} = b}` for a circular word `X`.

**Theorem 5.1 (proved here).** If every degree-`<=2` numerator of `S`
vanishes, i.e. `M_t(S)/h = M_t(C)/p` for every `0 <= t <= L-1` and every
letter pair `(a,b)`, then `gcd(p,w) > 1`.

*Proof.* Take `t = 1` (`L >= 2`). Decompose the circular word `S` into the
contiguous block `C^m` and `W`. Counting the adjacent pairs `(x, x+1)`:
the block contributes `m M_1(C)` except that the single wrap pair
`R = (C_{p-1}, C_0)` is counted `m-1` times instead of `m`, and the `w+1`
pairs at and inside the junction (`(C_{p-1}, W_0)`, the `w-1` internal pairs of
`W`, `(W_{w-1}, C_0)`) contribute `G`. Hence, as integer matrices,

```
M_1(S) = m M_1(C) - R + G,   sum of entries of G = w+1.
```

The balance at `t=1` says `M_1(S) = (m + w/p) M_1(C)`, so
`G - R = (w/p) M_1(C)`. If `gcd(p,w) = 1`, the right side being an integer
matrix forces `p | M_1(C)(a,b)` for every pair. But the entries of `M_1(C)`
are nonnegative integers summing to `p`, so exactly one entry equals `p` and
all others are zero: every adjacent pair of `C` is `(a,a)` for one letter,
i.e. `C = a^p`. Then `C` is not primitive for `p >= 2`, contradiction with
`p >= L >= 2`. `[]`

The identity `M_1(S) = m M_1(C) - R + G` and the equivalence of balance with
`G - R = (w/p) M_1(C)` are checked by brute force on small instances, and
the divisibility step exhaustively for small primitive `C` (verifier [E]).

### 5.2 Consequence at the home slice

**Corollary 5.2 (proved here).** Let `400 <= L <= 87381`. Let `S in C_506`
be a truth with `J = 1`, whose unique varying cycle is `C` of length
`p >= L`, written `S = C^m W` with `W` nonempty (it is nonempty unless
`S = C^m`; then `m = 1` by primitivity and `w = 0`, so `gcd(p,0) = p > 1`
and the conclusion already holds). If all degree-`<=2` numerators are below the
general-arm threshold `14336 L/C'`, then `gcd(p, h - mp) > 1`.

*Proof.* At `L <= 87381` the threshold is `< 1` (verifier [A]), and the
numerators are integers, so "below threshold" means "zero". Apply
Theorem 5.1 with `w = h - mp`. `[]`

So at `L <= 87381` every pair-balanced `J = 1` truth must have a shared
factor between the varying cycle length and the total light length. The
`gcd > 1` case remains open. At `L > 87381` the threshold is at least `1`,
so "below threshold" no longer means pair-balanced: there the
sub-threshold truths with some nonzero numerator are also not covered.
The pair-balanced ones still have the shared factor at every `L`, since
Theorem 5.1 has no `L` restriction; only the "below threshold implies
zero" step needs `L <= 87381`. [Audit XA4.]

### 5.3 Exact census at small L (finite evidence only)

An exhaustive search over binary ring words `S = C^m W` with `3 <= L <= 6`,
`L <= p <= 10`, `1 <= |W| <= 4`, `1 <= m <= 3`, `S` primitive, checking
`M_t(S)/h = M_t(C)/p` for all `t < L` (verifier [F]) covered 697690 words
and found exactly 216 pair-balanced ones; every one has `gcd(p,|W|) > 1`
(in fact `gcd = 4` for all of them; a minimal example is `L = 3`,
`C = AAAB`, `W = AABA`, `m = 1`, `S = AAABAABA`, `p = 4`, `w = 4`). This is
consistent with Theorem 5.1 and shows the `gcd > 1` case is non-vacuous as a
word phenomenon. These are not verified truths (no singleton-fibre check)
and they are far from `L >= 400`; whether a pair-balanced truth with
`gcd > 1` exists at `L >= 400` is **open**. This census is evidence, not a
proof.

## 6. Part (iv): `not (D)` with `D > n/4`

No result is proved here. The characterization and instance of
[x7-tail-506.md](x7-tail-506.md) Sec. 5 stand: `not (D)` at scale `n` forces
`n < 4D`, so the dense `D`-table costs `LD > nL` by the factor `D/n`; a
sparse coarse stage replacing it inside `O(nL)` is **not** constructed here.
This is the only part of the packet left untouched.

## 7. Verifier

`python3 docs/research/verify_506_x7_multi.py` checks: `[A]` the guard
algebra `m Delta^2 >= 256 Var (H H')^2`, `Var_P <= 6`, the threshold
`14336 = 7168*6/3`, the `L <= 87381` cutoff, `125 c_eff < 2^4148` and the
exact `Qmax = 1021`; `[B]` the ring engine against brute force on scaled
instances; `[C]`/`[D]`/`[D2]` the three `L = 400` instances (ring hypotheses, `R3`,
`(D)`, two heavy cycles, `lcm = 400`, `159600`, `399`, the length-proportional pattern
and its exact numerator `399`); `[E]` the adjacent-pair identity, its
balance form, and the divisibility step; `[F]` the census of Sec. 5.3.

## Ledger

**Question.** At exactly `epsilon = 1/20` (scope lock; estimator knows
neither `h` nor `B`; `N_A <= C N*` uniformly; worst-case `O(nL)`) advance
leaf O1 after merge 153: (1) multi-cycle separation for `J >= 2` (parts (i)
and (ii)) with an `O(nL)` arm, `(P-sound)` for every truth, `(P-complete)` on
its home slice, exact constants independent of `L`, scheduled with every
call counted; (2) part (iii): an explicit home-slice pair-balanced instance
at `L >= 400` or a proof none exists; (3) if time permits, a sparse coarse
stage for part (iv).

**Result.** (1) A multi-cycle arm with the exact-separation guard is
`(P-sound)` for every truth at the unchanged `52500 C_eff` scale
(Theorem 2.2) and `(P-complete)` on the length-proportional home slice
`H7M^Q` at the same `14336 L/C'` threshold (Theorem 3.2), with three
explicit `L = 400` instances (two heavy cycles; decoded in every `J`
case): equal-length cycles
`400/400` via letter `A`, coprime lengths `399/400` via the absent letter
`T`, and the part-(ii) shape `57/7` with `lcm = 399` in
`(127L/128, L-1]` where the strip arm's `Delta` guard may fail. No new
selector call: tag 0, `Q <= 1021`, `C = 2^4149`. (2) Pair balance of a `J = 1` truth `S = C^m W`
forces `gcd(p, |W|) > 1` (Theorem 5.1); at `L <= 87381` "below threshold" is
"zero", so every pair-balanced `J = 1` truth has the shared factor
(Corollary 5.2). The census at small `L` found pair-balanced words only with
`gcd > 1`. The `gcd > 1` case at `L >= 400` and the existence question stay
**OPEN**, as do the `L > 87381` sub-threshold truths with a nonzero
numerator. (3) Part (iv) was not attempted beyond what merge 153 records.

**Epistemic class.** New analytical proofs (Theorems 2.2, 3.2, Lemma 2.4,
Theorem 5.1, Corollary 5.2) modulo the audited imports; exact finite
computations (verifier blocks [A]-[F]); finite census as evidence only;
explicitly labelled open cases. Not an audit, not a Lean result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; Definition P/V as in the imports; design `s = 4`,
`G = 10^9` unchanged; fixed `Q` with scheduling at `Q <= 1021` as audited.

**Evidence.** Proofs in Secs. 2-5; `verify_506_x7_multi.py` (exact integers
and `Fraction`s), all checks passing at the time of writing.

**Failed approaches.** None of the ruled-out routes is repeated: the arm is
not a span-`p` mismatch pair (which needs `L0 <= L-1`), not integer
rounding, not count-one pinning, not the deterministic-`z` interface, and
not the degree-`<=2` annihilating search (the tail's obstruction at
`L=400, p=2000`). The census shows that the pair-balance obstruction cannot
be pushed past `gcd > 1` by the `t = 1` divisibility argument alone: the
found instances have `gcd = 4`.

**Recommended next packet.** Either (a) extend Theorem 5.1 to `gcd > 1`
(for example by a descent on the residues modulo `gcd(p,w)`, or by using
`t = g` and the subsequence structure) or find a home-slice pair-balanced
truth with `gcd > 1`; (b) multi-cycle completeness beyond the
length-proportional condition, e.g. a weighted pattern family solving
`sum_t w_t e_j(t) = lambda p_j` with bounded-word arithmetic; (c) a sparse
coarse stage for `D > n/4`.

**Branch and commit.**
`research/506-s50-x7multi-20261213`, based on `origin/optimal-noisy` at
`98f790a2` (merge 153).
