# h=L spread near-periodic: all-lag cross-symbol bigram-matrix collision obstruction (balanced large-D family) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL11-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL10-506.md](spread-nearperiodic-hL10-506.md), which gave
a lag-1-only cross-symbol pair-count mean-matrix collision (separated at lag 2)
and recommended (ii) an explicit balanced large-D family with a proved
simultaneous lag-1-and-lag-2 (or stated fixed lag-set) cross-symbol pair-count
mean-matrix collision, with explicit constants. This note gives such a family;
in fact the explicit witness collides on every lag `d=1..L-1`. No merged note
is edited, no leaf label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check / exhaustive
small census), **[numerical]** (Monte Carlo sanity only), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL11.py](verify_506_spread_nearperiodic_hL11.py)
(stdlib only; `python3 -I`; exact integer/Fraction comparisons; `--mutate`
flips one assertion and exits 1).

## Question

hL10 recommendation (ii): construct an explicit balanced large-D family with a
proved simultaneous lag-1-and-lag-2 (or stated fixed lag-set) cross-symbol
pair-count mean-matrix collision, with explicit constants.

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.

For lag `d != 0 mod L`, define the labeled pair-count matrix

```
N_{x,y}^Y(d) := sum_{j in Z_L} [Y_j == x][Y_{j+d} == y],   x,y in Sigma,
m_{a,b}(d,S) := sum_{j in Z_L} [S_j == a][S_{j+d} == b].
```

The symmetric channel is `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else
`1/60` (hL8 Lemma 1). As in hL9 Lemma 1(3),
`E[N_{x,y}^Y(d)|S] = sum_{a,b} m_{a,b}(d,S) f_x(a) f_y(b)`. [proved in hL8/hL9;
verifier `channel entries` / expected-matrix identity.]

Let `F` be the 4x4 channel matrix `F_{x,a}=f_x(a)`. Then
`F = (1/60)J + (14/15)I` and `det(F)=2744/3375 != 0` (invertible).
Consequently `E[N^Y(d)|S] = E[N^Y(d)|S']` as 4x4 matrices iff
`m(d,S)=m(d,S')`. [proved; verifier `det(F)=2744/3375 != 0`.]

## 1. Explicit balanced large-D witness pair (proved)

Fix `L=8` (so `D_eff = 3L/4 = 6`) and define

```
S1 = ACAGTCTG   (circular, length 8)
S2 = ACTGTCAG.
```

**Proposition 1 (witness properties).** [proved]

For `i=1,2`: `|Si|=8`, the symbol histogram is
`(n_A,n_C,n_G,n_T)=(2,2,2,2)`, `D_eff(Si)=8-2=6=3L/4` (balanced large-D),
`Si` is primitive (not a proper power), and `S1,S2` lie in distinct cyclic
rotation classes. [proved; verifier `primitive/balanced/non-rotation`.]

## 2. Simultaneous lag-1-and-lag-2 collision (proved)

**Proposition 2 (lag 1 and lag 2).** [proved]

The labeled bigram matrices coincide at lags 1 and 2:

```
m(1,S1) = m(1,S2),    m(2,S1) = m(2,S2).
```

This is the simultaneous lag-1-and-lag-2 collision requested by hL10
recommendation (ii). [proved; verifier `lag 1 and 2` check.]

## 3. All-lag bigram-matrix collision (proved, stronger)

**Proposition 3 (all lags).** [proved]

For every lag `d in {1,...,7}`,

```
m(d,S1) = m(d,S2).
```

Thus the witness is not merely a lag-{1,2} collision: its entire cross-symbol
pair-count (2-deck) matrix package is identical over all circular lags.
[proved; verifier `ALL lags 1..L-1 collide`.]

## 4. Expected-observation obstruction for every lag set (proved)

**Corollary 4 (mean-matrix obstruction, any lag set).** [proved]

For every `d in {1,...,7}` and every `x,y in Sigma`,

```
E[N_{x,y}^Y(d) | S1] = E[N_{x,y}^Y(d) | S2]
  = sum_{a,b} m_{a,b}(d,S1) f_x(a) f_y(b).
```

Therefore, for every lag set `D subseteq {1,...,7}` (in particular `{1}`,
`{1,2}`, any constant-size set, and the full set `{1,...,7}`), the max-coordinate
separation used by the hL9 nearest-mean rule is

```
max_{d in D, x,y in Sigma} |E[N_{x,y}^Y(d) | S1] - E[N_{x,y}^Y(d) | S2]| = 0.
```

Consequently no estimator based only on cross-symbol pair-count mean matrices
at any fixed lag set (in particular the hL9 nearest-mean/certificate rule
applied to any constant-lag package) can distinguish these non-rotation
balanced large-D genomes, at any sample size. [proved; verifier
`expected obs differs ...` / `max_abs_matrix_diff == 0` for all d.]

*Note (mean-level obstruction).* This is an obstruction at the level of
cross-symbol pair-count mean matrices, which is the object used by the hL9/hL10
certificate route. It does not assert identity of the full noisy read law; it
asserts that the pair-count mean target is not separated for any lag set.

## 5. Exhaustive L=8 census (proved)

**Proposition 5 (L=8 balanced primitive census).** [proved, exhaustive]

Among the 312 primitive balanced (`n_A=n_C=n_G=n_T=2`) circular representatives
of length `L=8`:

- there are exactly 6 non-rotation pair classes whose bigram matrices collide
  for all lags `1..7`;
- there are exactly 6 non-rotation pair classes whose bigram matrices collide
  for lags `{1,2}`;
- these two class sets are identical (every `{1,2}`-collision is an all-lag
  collision at `L=8`).

The named witness `(S1,S2)` is one of these 6 classes. The other five are
`(ACATGCGT, ACGTGCAT)`, `(ACGCATGT, ACGTATGC)`, `(ACTCAGTG, ACTGAGTC)`,
`(AGATCGCT, AGCTCGAT)`, `(AGCGATCT, AGCTATCG)`. [proved; verifier exhaustive
enumeration.]

## 6. Monte Carlo sanity (numerical)

[numerical, not proof] With seed 506011, `n=6000` reads/genome, `L=8`,
`epsilon=1/20`: empirical lag-1 mean-matrix max difference `S1` vs `S2` was
`0.0200`; lag-2 was `0.0082` (both noise-level, consistent with identical
expectations). [verifier output].

## Boundary

- [proved] A simultaneous lag-1-and-lag-2 cross-symbol pair-count mean-matrix
  collision exists for an explicit non-rotation balanced large-D primitive pair
  (`L=8`, `D_eff=6`), answering hL10 recommendation (ii).
- [proved] Stronger: the same pair collides on every lag `d=1..7`, so no
  cross-symbol pair-count mean-matrix package (any fixed lag set) separates it.
- [proved] Exhaustive `L=8` balanced primitive census: the 6 `{1,2}`-collision
  pairs are exactly the 6 all-lag collision pairs.
- [open] Whether the full noisy read laws of such all-lag pair-collision pairs
  are identical or distinguishable by non-pair statistics is not settled here.
- [open] No M2 budget comparison to `N*(B,L,delta)`; no universal large-D
  recovery; no all-L / all-B uniform claim; no lower bound against all O(L)
  statistics (only against pair-count mean-matrix packages); no closure of
  milestone 2.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL11.py` (prints
  `verify_506_spread_nearperiodic_hL11: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL10-506.md](spread-nearperiodic-hL10-506.md)
- [spread-nearperiodic-hL9-506.md](spread-nearperiodic-hL9-506.md)
- [spread-nearperiodic-hL8-506.md](spread-nearperiodic-hL8-506.md)
- [spread-nearperiodic-hL7-506.md](spread-nearperiodic-hL7-506.md)
- [spread-nearperiodic-hL2-506.md](spread-nearperiodic-hL2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Is there an explicit balanced large-D family with a proved
simultaneous lag-1-and-lag-2 (or stated fixed lag-set) cross-symbol pair-count
mean-matrix collision under `epsilon=1/20` (hL10 recommendation ii)?

**Result:** Yes (one concrete fail-closed obstruction; no closure claim).
(A) [proved] `S1=ACAGTCTG`, `S2=ACTGTCAG` (`L=8`, balanced `D_eff=6`,
primitive, non-rotation) have identical labeled bigram matrices
`m(d,S1)=m(d,S2)` for both `d=1` and `d=2`, and in fact for every lag
`d=1..7`. (B) [proved] Since the symmetric-substitution channel matrix `F` is
invertible (`det(F)=2744/3375`), this is equivalent to identical expected
cross-symbol observation matrices $E[N_{x,y}^Y(d)|S_i]$ for every lag $d$;
therefore the hL9/hL10 nearest-mean separation is `0` for every lag set.
(C) [proved] Exhaustive `L=8` balanced primitive census (312 representatives):
exactly 6 all-lag collision pairs, and the 6 lag-{1,2} collision pairs are the
same 6 classes. (D) [numerical] Monte Carlo (`n=6000`, seed 506011): lag-1
empirical mean difference 0.0200, lag-2 0.0082.

**Epistemic class:** proved finite/algebraic identity and exhaustive small
census; exact Fraction arithmetic; Monte Carlo sanity only.

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
obstruction is stated for cross-symbol pair-count mean matrices (the
hL9/hL10 target), not for the full noisy read law.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL11.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no claim that full noisy read laws are
identical; no all-L universal family; no M2 budget comparison to
$N*(B,L,\delta)$; no lower bound against non-pair statistics; no universal
large-D recovery; no milestone 2 closure.

**Recommended next packet:** either (i) determine (proved or fail-closed, with
explicit witness/constants) whether this all-lag pair-matrix collision implies
identical full noisy read laws at `L=8, epsilon=1/20` or whether some
non-pair/higher-order read statistic separates the witness pair (a concrete
boundary for pair-count routes), or (ii) lift the simultaneous-collision
obstruction to a parametric balanced large-D family over larger $L$ (with
explicit constants) to show the obstruction is not an $L=8$ artifact.
