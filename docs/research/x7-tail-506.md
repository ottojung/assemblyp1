# The tail of `X7'` on `R3`: strip lap selection, a general single-cycle pair arm, and the `not (D)`, `D > n/4` range (#506, milestone 2, leaf O1)

Status: **research note, new proofs here modulo the audited imports named
below; no Lean; no manuscript change; not independently audited.**
Session 50, 2026-12-13, branch `research/506-s50-x7tail-20261213`, based on
`origin/optimal-noisy` at `a8be0a8b` (merge 148, with
[x7-residual-506.md](x7-residual-506.md) and its audit
[x7-residual-audit-506.md](x7-residual-audit-506.md)). Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate. Milestone 2
is **not** claimed and no general lower bound is proved. It addresses leaf
O1 of [m2-gap-map-506.md](m2-gap-map-506.md) after merge 148: inside
`{L >= 400} cap R3`, the residual `(a) lcm(varying) > 127L/128` with no arm
(including `p >= L` and the strip `127L/128 < p < L`), and `(b) not (D)`
with `D > n/4`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; unknown-length primitive singleton-fibre truths, branching allowed,
common read length `L`, estimator knows neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)` for `n >= 1`
including undersampled inputs).

Companion finite check:
[`verify_506_x7_tail.py`](verify_506_x7_tail.py) (standard library only;
exact integers and `Fraction`s; no floating point in any decision). It
checks the finite arithmetic and the abstract window counts of the
instances in Secs. 2.4, 3.6 and 5.2; it does not check any analytical proof.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **refuted** (for the named method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Strip `127L/128 < lcm(varying) <= L-1` with large eligible gap | **PROVED here** (Theorems 2.3-2.4): a `Delta`-guarded lap-selection variant of the span-`p` arm, (P-sound) at the unchanged `52500 C_eff` scale and (P-complete) whenever the runtime gap guard `Delta > 127L/128` passes on `E`, in particular for every single-period truth with `P(S)={p}`, `127L/128 < p < L` (instance `L=400, p=398`, Sec. 2.4). No new constant, no new selector call. |
| 2 | `p >= L`, single heavy cycle | **PROVED here conditionally** (Theorems 3.3-3.4): a general degree-`<=2` pattern arm (letters and pairs, not necessarily annihilating) with exact numerator `N_P = \|p\,d_h - e_P h\|`, (P-sound) for every truth at the unchanged scale and (P-complete) on single-heavy-cycle truths possessing a letter/pair pattern above the explicit threshold `N_P^2 >= 14336 L/C'`. Decodes the explicit `p=799` family at `L=400` (letter `T`, `N_T=(L-1)p`) and the random `L=400, p=2000` instance (best letter `N=46400`), Sec. 3.6. |
| 3 | Degree-`<=2` annihilating patterns for `p >= L` | **Refuted for that search** (Sec. 4.1, verified finite): at `L=400, p=2000` the `B` windows contain every letter pair at every distance `t=1..399`, so every degree-1/2 pattern occurring in `S` matches some `B` window. The general arm of item 2 still decodes this instance. |
| 4 | Part (b): `not (D)` with `D > n/4` | **Characterized and instantiated** (Sec. 5): necessarily `h^4 < 4DL/(C_eff u)`; the range above `K` is nonempty for every `L>=400` at `u=3, C_eff=C'` (proved); an explicit `L=400, p=201` instance at `h` just above `K` has `not (D)` and `D > n0` at `n0=N_7(h,3)`, so the dense stage abstains there. No decoder for this range is proved here. |
| 5 | What of `R3` remains | **OPEN** (Sec. 6): multi-cycle varying with `lcm >= L`, multi-cycle strip truths with `Delta <= 127L/128`, single-cycle `p>=L` truths with all degree-`<=2` numerators below threshold, and `not (D)` with `D > n/4` at the given `n`. |
| 6 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

Reading note: items 1-2 are additions inside the existing tag-0 branch.
They change no selector call count, no dispatch constant `G`, and no
branch constant (`C_eff` of [x7-residual-506.md](x7-residual-506.md)
Sec. 2.3), so scheduling at `Q <= 1021` with final `C = 2^4149` is
unchanged (Sec. 1.3).

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x7-residual-506.md](x7-residual-506.md) Sec. 1.1 (source
facts): `epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA
truths of length `h >= L >= 2` with singleton own-length `L`-spectrum
fibre; `n` iid uniform-start oriented length-`L` reads; the estimator
sees `n, L, delta` and the reads, never `h` or `B`. Regimes `R0`-`R4`,
`K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
`V = 3307/3136`, `D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`,
`X5(2)`: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`. Arms `(A)-(E)` are as
in [x7-q3-506.md](x7-q3-506.md) Sec. 2.

The spectrum graph has vertices the `(L-1)`-mers and edges the length-`L`
windows with multiplicity; a **heavy** edge has multiplicity at least two;
`P(S)` is the set of lengths of simple directed cycles of heavy edges.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Dense coarse stage | on `(D)` replaced by the runtime guard `D <= n/4` on `R3` (Sec. 1.2 of the residual note) and `n >= C_Q h^4 u/L`: support `A` exactly the true one and `\|z_w - c(w)/h\| < u = 1/(64U)` on an event `E` of failure `<= 2^{-u-7}`; training guard from `h >= K` | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Secs. 2-3 (audited), [x7-residual-506.md](x7-residual-506.md) Sec. 4 (audited, Theorem 4.1) |
| Monotone chain | eligible lengths `H` (with `7/8 <= H z_min <= 9/8`, total `H`, balanced) form a chain containing `h` on `E`; any two eligible spectra differ by nonnegative integer laps with constant positive flow on disjoint heavy cycles (the **varying cycles**); the support of `c_{H+} - c_{H-}` contains every varying edge | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 3 (audited) |
| Fixed-`Q` branch assembly | `out_7^{(Q)}` with ceiling constant `C_Q(Q)`, group guard `m >= 2^14 K_Q U^4/L`, majority over `g=u+4` groups (per-group failure `<=1/64` gives majority failure `<=2^{-2g}<=2^{-u-4}`), singleton and large-gap fine methods, worst-case `O_Q(nL)` on every input including undersampled ones (saturated guards abstain) | [x7-q3-506.md](x7-q3-506.md) Secs. 2-5 (audited) |
| Span-`p` arm | mismatch pair at distance `L0 = lcm` of varying cycle lengths (saturated at `L`): if `L0 <= min(127L/128, L-1)` a mismatch exists in the Euler spelling `T` of `c_{H+}`, `d_H` is constant `d>=1` over eligible `H`, no varying edge matches; statistic `Z` with `E[Z]=d/h`, `Var(Z) <= 16/q + d^2/q^2`, `q=L-L0`; (P-sound) at `52500 C_eff` for every truth and (P-complete) on `H7''^Q` (`L>=400`, `R3`, `4^L <= 92160\|S\|^4/L`, arm or `lcm P(S) <= 127L/128`), `K'=2^14`, `C'=1252698796`, `C_eff=max(C_Q(Q),C')` | [x7-residual-506.md](x7-residual-506.md) Sec. 2 (audited PASS with R1-R10) |
| Selector | `X3'` with `k` branches, design `s=4`, `u = ti+4`, `G = 10^9`, final `C = 2^4149`; a branch with `125 c_q <= 2^4148` schedules unchanged (`Q <= 1021`); tag 0 is the existing `X7'` slot, so arms added inside the branch change no call count | [x7-q3-506.md](x7-q3-506.md) Sec. 5.1 (audited) |
| Ring lemma | labelled Lemma 7.1 there: heavy disjoint cycles `C_1..C_J` joined by internally vertex-disjoint light paths (one light in/out per cycle) implies singleton fibre | [x7-q3-506.md](x7-q3-506.md) Sec. 7.3 (audited) |

No import is used outside its audited scope. In particular the narrowed
statement of residual Sec. 3.2 is respected: no claim `Delta = p` is used
for a general eligible chain; every gap assertion below is either the
runtime-computed gap `Delta`, a multiple-of-`p` statement for a *single*
varying cycle length (differences are then integer combinations of one
length, hence multiples of it), or the gcd statement of Sec. 2.4.

### 1.3 The extended branch (definition used below)

The branch is `out_7^{(Q)}` of the residual note Sec. 2.3 (ceiling
constant `C_eff`, group guard `m >= 2^14 max(K_Q,K') U^4/L`, tag 0), with
two further fine methods appended after the span-`p` arm and before the
final fallback `ABSTAIN`, in this order: singleton, large-gap,
`(B)`/`(C_Q)` pattern, span-`p`, **strip** (Sec. 2), **general
single-cycle degree-`<=2`** (Sec. 3), abstain. Every guard of the new
methods is computed from the training block only (support, eligible list,
difference graph); the certification groups are fresh reads, exactly as
in the audited assembly. Conditional on the training block and on `E`,
the first firing method is deterministic, so the soundness budget is
`Pr[E^c] + 2^{-u-4} <= 2^{-u-7} + 2^{-u-4} < 2^-u` as audited; no union
bound over methods is taken. Constants `C_eff`, `C_{0,7}^{eff} =
52500 C_eff`, `c_eff = 105000 C_eff` are unchanged, hence Theorem 2.5 of
the residual note (scheduling at `Q <= 1021`, final `C = 2^4149`) applies
verbatim: the new arms add no selector call, so `k` and the factor `125`
are unchanged.

Work accounting for the new methods (inside the fine stage, after the
imported training guards pass, so `s <= U <= n` on the passing path as
audited): strip costs Euler spelling `O(UL)` (imported), mismatch scan
`O(U)`, statistic `O(q) <= O(L)` per certification read, selection
`O(gU)`; general search costs `O(sL)` counter increments (Sec. 3.3),
statistic `O(L)` per read (degree `<=2`: `q` placements, `<=2` factors
each), selection `O(gU)`. All are `O(nL)` under the passing guards; off
the passing path the imported saturated guards abstain within the
imported `O(nL)` accounting. Exact rationals in the new stages have
denominators dividing fixed powers of `56` (degree `<=2`) times powers of
group sizes, as in the imported accounting.

## 2. The strip arm: lap selection instead of integer rounding

### 2.1 Definition

Work on the training block. Let `H_-, H_+` be the extreme eligible
lengths, `C_1,...,C_J` the varying cycles of `c_{H+} - c_{H-}` (on `E`
the true ones), `L0 = lcm(len C_1,...,len C_J)` saturated at `L`
(`L0 = 1` if `J = 0`), and

```
Delta = min gap between consecutive eligible lengths   (Delta = +inf if singleton)
```

both computed from the training data in `O(U)` from the eligible list.
The **strip arm** fires only if all of the following runtime guards pass:

```
(i)   the eligible list is not a singleton (else the singleton method fires first);
(ii)  L0 <= L-1            (the distance-L0 pattern fits a read, q = L-L0 >= 1);
(iii) Delta > 127L/128    (checked exactly: 128*Delta > 127*L);
(iv)  the branch group guard m >= 2^14 max(K_Q,K') U^4/L already passed.
```

No condition `L0 > 127L/128` is needed for correctness; the arm is
disjoint from the span-`p` arm on the territory where that arm's guard
`L0 <= 127L/128` passes (span-`p` is tried first), and it extends
coverage to `127L/128 < L0 <= L-1` precisely when (iii) holds. The
pattern and statistic are those of the span-`p` arm at distance
`p := L0`: `P = {(0,T_i),(p,T_{i+p})}` for a mismatch position `i` in the
Euler spelling `T` of `c_{H+}`, `Z(Y) = (1/q) sum_{j=0}^{q-1}
M(T_i,Y_j) M(T_{i+p},Y_{j+p})`, `q = L-p`. The **selection rule differs**
from integer rounding: each group outputs the eligible `H` whose mean
`d/H` is nearest (exact rational comparison over the eligible list) to
the group mean of `Z`, where `d` is the constant pattern count of
Lemma 2.1 below; the majority of group outputs is taken, else abstain.

**Lemma 2.1 (imported).** On `E`, if `L0 <= L-1` then a mismatch
`T_i != T_{i+p}` exists, `d_H = d >= 1` is constant over eligible `H`,
and no edge of any varying cycle matches the pattern. For every truth
and read distribution, `E[Z] = d/h` and `Var(Z) <= 16/q + d^2/q^2`.
([x7-residual-506.md](x7-residual-506.md) Lemmas 2.1-2.2, audited; the
variance bound is the repaired R1 form, valid for every `q>=1`; the
printed hypothesis of Lemma 2.1 there is `L0 <= min(127L/128, L-1)`,
and its proof uses only `p <= L-1`, which is the condition used
here.)

### 2.2 Soundness

**Theorem 2.3 ((P-sound) of the extended branch; proved here).** For
every fixed `Q`, every `L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`,
every integer `u >= 3` and every `n >= C_{0,7}^{eff} N*(B,L,2^-u)`, the
extended branch of Sec. 1.3 returns a tag-0-verified pair `(g,C)` with
`g` not a rotation of `S` with probability at most `2^-u`.

*Proof.* The previously present methods are sound at this scale by the
audited assembly (residual Theorem 2.3, with `C_eff`). It remains to
bound the strip arm. Off the training event `E` (failure
`<= 2^{-u-7}`) anything may happen and is charged there. On `E` the
training support, chain, varying cycles, `L0` and `Delta` are the true
ones. If any guard (i)-(iv) fails, the arm abstains. Suppose they pass.
By Lemma 2.1 the pattern has constant `d>=1` and mean `d/h`. Consecutive
eligible means differ by

```
d/H_1 - d/H_2 = d (H_2-H_1)/(H_1 H_2) >= d*Delta/U^2,
```

since `H_2-H_1 >= Delta` and `H_1 H_2 <= U^2` (both eligible lengths are
`<= U`). Hence the true mean is at distance at least `d*Delta/(2U^2)`
from every other candidate mean, and a group output is wrong only if
`|zbar - d/h| >= d*Delta/(2U^2)`. Chebyshev with Lemma 2.1 and `d>=1`,
`q>=1`, `Delta > 127L/128` gives, per group,

```
Pr[wrong] <= (16/q + d^2/q^2) * 4U^4/(m d^2 Delta^2)
           <= (16/q + 1/q^2) * 4U^4/(m Delta^2)
           <= 17 * 4 * (128/127)^2 * U^4/(m L^2)
            = (1114112/16129) * U^4/(m L^2)  <  70 U^4/(m L^2).
```

(Exact fraction; verifier [A].) The branch guard (iv) gives
`m >= 2^28 U^4/L` (since `max(K_Q,K') >= K' = 2^14`), so the bound is
`< 70/(2^28 L) < 1/64`. Majority over `g=u+4` groups fails with
probability `<= 2^{-2g} <= 2^{-u-4}` (audited majority bound). Total
`< 2^-u`. No use of `(D)` or `(A)-(E)`. `[]`

The point is the tolerance: integer rounding needs error `< d/(16U^2)`
(half the spacing of consecutive *integers*), which at `q=1` forces an
`L`-dependent constant (residual Sec. 3.1). Lap selection needs only
error `< d*Delta/(2U^2)`, larger by the factor `Delta` (here `>127L/128`),
which absorbs the `1/q` variance factor at an absolute guard.

### 2.3 Completeness

**Theorem 2.4 ((P-complete) strip part; proved here).** Let
`N_7(B,L,u) = ceil(C_eff B^4 u/L)`. For every `S in R3` with `L >= 400`,
every `B >= |S|`, every `u >= 3` and every `n >= N_7(B,L,u)` with
`D <= n/4`, if an old arm fires on `E`, or `L0 <= 127L/128` on `E`
(span-`p` territory), **or** `L0 <= L-1` on `E` with
`Delta > 127L/128` on `E` (strip territory), then the extended branch
returns a tag-0-verified rotation of `S` with probability at least
`1 - 2^-u`.

*Proof.* As in residual Theorem 2.4: `U >= B >= h` at this scale, the
dense guard is assumed, the training guard follows from `h >= K`
(residual Sec. 4.1), and on `E` the chain contains `h`. Old arms and
span-`p` are covered by the audited completeness proof. In strip
territory with a nontrivial chain, guards (i)-(iv) hold on `E` by
assumption and by the absorption at `max(K_Q,K')` (audited source
Sec. 4.1 at `C_eff`), Lemma 2.1 gives the pattern, and Theorem 2.3's
per-group and majority bounds return `H=h` except with probability
`<= 2^{-u-4}`; the output is the Euler spelling of `c_h`, a rotation of
`S` by singleton fibre. If the chain is a singleton on `E`, the
singleton method fires first and outputs `h`. `[]`

**Corollary 2.5 (single-period strip; proved here).** Theorem 2.4
covers every `S in R3`, `L>=400`, `D <= n/4` at `n>=N_7`, with
`P(S) = {p}` and `127L/128 < p < L`. In particular it covers the
pure class obtained from `H7''^Q` by replacing `lcm P(S) <= 127L/128`
with `P(S)={p}`, `127L/128<p<L`: with the density clause
`4^L <= 92160|S|^4/L` this is a promise class independent of `n`, exactly
as in residual Corollary 2.6.

*Proof.* If the chain is nontrivial on `E`, every varying cycle has
length in `P(S)={p}`, so `L0=p<=L-1` and every eligible difference is an
integer combination of copies of `p`, hence a multiple of `p`; thus
`Delta >= p > 127L/128`. Apply Theorem 2.4. (Multiple distinct cycles
of the same length `p` are allowed.) `[]`

### 2.4 Instance (`L=400, p=398`, verified finite)

`B = A^397 C` (`p=398`), `W = G^399`, `S = B^m W` circular with `m` least
meeting `(D)`'s first clause. Verifier [C] checks the abstract window
partition (398 distinct `B` windows and vertices, 798 junction windows
distinct and disjoint from `B` windows, single light path with distinct
internal vertices, counts summing to `h`, heavy counts `>=2`), hence by
the ring lemma (Sec. 1.2) `S` has singleton fibre, `P(S)={398}`, `(D)`
holds, `S in R3`, arms `(B),(C_Q),(E)` fail, and `396 = 127*400//128 <
398 < 400` (the guard is the real bound `127L/128 = 396.875`). The mismatch pattern `(G,A)` at distance `398` occurs
`d=397` times in `S` and matches no `B` window (every `B` window has
equal letters at distance `398`). So the span-`p` arm abstains
(`398 > 396`) and the strip arm decodes it. This instance is inside the
home slice; it is the strip analogue of the `p=201` instance decoded by
span-`p` in the residual note.

## 3. A general single-cycle arm for `p >= L` (degree `<=2` patterns)

The strip arm needs a distance-`L0` pattern inside one read, hence
`L0 <= L-1`. For a single varying cycle of length `p >= L` no such
pattern exists. This section drops the annihilation requirement: a
letter or pair pattern whose candidate means `d_H/H` *separate* the
eligible lengths suffices, whether or not it matches cycle windows.

### 3.1 The numerator

Assume the training difference graph is a **single cycle** `C` of length
`p` (runtime guard (G1) below; on `E` this says exactly one cycle
varies). Eligible lengths then lie in one residue class mod `p`:
`H = H_- + k p`, `k>=0` integer, and `c_H = c_{H-} + k * 1_C`
(constant flow `1` per lap on `C`, imported monotonicity). For a pattern
`P` (degree `r`, normalized offsets, span `b`, `q=L-b` placements) put

```
d_H(P) = sum_w c_H(w) 1[w matches P at the normalized offsets],
e_P    = #{distinct windows w on C : w matches P},
```

so `d_H(P) = d_{H-}(P) + k e_P`. The candidate means are
`mu_H = d_H(P)/H`. Adjacent candidates (`H' = H+p`) differ by

```
mu_H - mu_{H+p} = N_P / (H (H+p)),     N_P := |p d_{H-} - e_P H_-|,
```

exactly (the numerator is independent of `k`). On `E` this equals the
pure quantity `|p d_h(P) - e_P h|` for the true length `h`: indeed
`d_{H-} = d_h + ((H_--h)/p) e_P`, and substituting gives equality. Note
`N_P` is a nonnegative **integer**, computable from the training block
(`d_{H-}`, `e_P`, `H_-`, `p` are all training quantities). For an
annihilating pattern (`e_P=0`) it reduces to `N_P = p d`, the strip /
span-`p` case. If `N_P = 0` the pattern carries no lap information at
all (all candidate means coincide) and the arm must not use it.

### 3.2 Statistic and variance

For a fresh read `Y` let `Z_P(Y) = (1/q) sum_{j=0}^{q-1} prod_{(i,a) in P}
M(a, Y[j+i])` as in the audited pattern statistic (placement average over
the `q` placements of `P` in a length-`L` read).

**Lemma 3.1 (proved here).** For every truth, pattern of degree `r` and
span `b` with `q=L-b>=1`, and `alpha=59/56`,

```
E[Z_P] = d_h(P)/h,        Var(Z_P) <= r^2 alpha^{2r}/q + 1.
```

*Proof.* The mean identity is the audited `q`-fold coverage count
(monotone-lap Sec. 5). Condition on the clean window. Each placement
summand is a product of `r` factors bounded by `alpha`, hence bounded by
`alpha^r`; two summands sharing a coordinate are indexed by
`j' = j + off_i - off_{i'}` for some pair `(i,i')`, at most `r^2` values
of `j'` per `j` including `j'=j`, and non-sharing summands are
conditionally independent. Hence the conditional variance of the average
is at most `r^2 alpha^{2r}/q`. The conditional mean lies in `[0,1]`
(an average of indicators), so its variance is at most `1`. Total
variance adds the two terms. `[]`

For the searched family `r<=2` this gives the uniform bound
`Var <= 4 alpha^4/q + 1 <= 6` for all `q>=1` (exact: `alpha^4 =
12117361/9834496`, verifier [A]), already enough for the threshold below;
the guard uses the sharper per-pattern value
`Var_P := r^2 alpha^{2r}/q + 1` as an exact `Fraction`.

### 3.3 Search, guards, selection

The arm searches exactly the degree-`<=2` family: the 4 letters
(`r=1`, `q=L`) and the `16(L-1)` pairs (`r=2`, offsets `(0,t)`,
`1<=t<=L-1`, `q=L-t`), letters in `{A,C,G,T}`. From the training spectra
it computes, for each pattern in the family, `d_{H-}(P)` and `e_P` by one
pass over the support: for each support window `w` with count
`c_{H-}(w)`, for each `t` increment the pair counter of `(t,w_0,w_t)` by
`c_{H-}(w)` (and by `1` in `e_P` if `w` lies on the varying cycle), and
similarly for letters at `t=0`. Cost `O(sL)` increments of integers of
size `O(log U)` bits, `O(L)` counters. It then evaluates the exact
rational guard for each pattern and selects any pattern passing it
(fixed order). The arm fires only if:

```
(G1) the difference graph c_{H+} - c_{H-} is a single cycle C of length p
     (J=1), and every eligible H satisfies H ≡ H_- (mod p);
(G2) N_P > 0 for the selected pattern P;
(G3) m * N_P^2 >= 256 * U^4 * Var_P     (exact rational inequality),
     with m the branch group size and Var_P from Lemma 3.1.
```

Per group, the output is the eligible `H` minimizing `|d_H(P)/H - zbar|`
(exact comparisons, `O(U)` per group); majority over groups, else
abstain. Runtime is `O(sL)` search plus the imported fine-stage costs
(Sec. 1.3).

### 3.4 Soundness

**Theorem 3.3 ((P-sound); proved here).** The general arm, inside the
extended branch of Sec. 1.3, is sound at the unchanged scale
`C_{0,7}^{eff} N*`: for every truth `|S|<=B`, `n >= C_{0,7}^{eff}
N*(B,L,2^-u)` (`u>=3`), the probability that the extended branch returns
a wrong tag-0 pair is at most `2^-u`. (This is Theorem 2.3 with the
general arm included; only its new argument is given.)

*Proof.* Off `E`, charge `2^{-u-7}`. On `E`, if (G1)-(G3) fail the arm
abstains. Suppose they pass for pattern `P`. By Sec. 3.1 every eligible
mean differs from the true mean `d_h/h` by at least
`N_P/(U(U))`-spacing: adjacent gaps are `N_P/(H(H+p)) >= N_P/U^2`, so a
group output is wrong only if `|zbar - d_h/h| >= N_P/(2U^2)`. Chebyshev
with Lemma 3.1 and (G3) gives per-group failure
`<= Var_P * 4U^4/(m N_P^2) <= 1/64`. Majority over `g=u+4` groups fails
with probability `<= 2^{-u-4}`. Total `<2^-u`. No `(D)`, arm, or
single-cycle property of the *truth* is used for soundness: (G1) is a
training-data guard, correct on `E` for every truth. `[]`

### 3.5 Completeness

**Theorem 3.4 ((P-complete); proved here).** Let `S in R3`, `L>=400`,
`D <= n/4` at `n >= N_7(B,L,u)`, `B>=|S|`, `u>=3`. Suppose `S` has a
**unique heavy cycle** (its heavy edges form one simple directed cycle,
of length `p`), and suppose some letter or pair pattern `P` (Sec. 3.3)
satisfies the pure threshold

```
N_P(S)^2 >= 14336 L / C' ,        N_P(S) = |p d_h(P) - e_P h|.
```

Then the extended branch returns a rotation of `S` with probability at
least `1-2^-u`. The same conclusion holds under the weaker runtime
condition that (G3) holds at the given `n` for some searched pattern
(the pure threshold is the `n>=N_7` sufficient form of (G3)).

*Proof.* On `E` (failure `<=2^{-u-7}`) the chain contains `h`. If it is
a singleton, done. Otherwise the difference graph is supported on heavy
cycles varying between eligible lengths; by uniqueness the only varying
cycle is the unique heavy cycle, so (G1) passes, `p` lengths are the
true ones, and the training numerator equals `N_P(S)` (Sec. 3.1). At
`n>=N_7`, `U>=B>=h` and the imported absorption gives
`m+1 >= 3 C_eff U^4/(14L)` (audited source Sec. 4.1 at `C_eff`); since
`C_eff U^4/(28L) >= 1` (as `U^4/L >= L^3 >= 400^3` and `C_eff>=C'`), this
implies `m >= 3 C_eff U^4/(28L)`. Per-group failure is therefore at most

```
Var_P * 4U^4/(m N_P^2) <= Var_P * 112 L/(3 C_eff N_P^2)
                       <= 6 * 112 L/(3 C' N_P^2) = 224 L/(C' N_P^2) <= 1/64
```

using `Var_P<=6`, `C_eff>=C'`, and the pure threshold (the last step is
`224L/(C'N_P^2) <= 224L/(14336 L) = 1/64`; verifier [A] checks the
constant algebra `6*7168/3 = 14336`). Majority gives `H=h` except with
probability `<=2^{-u-4}`; Euler spelling of `c_h` is a rotation of `S`.
`[]`

Remarks. (i) No lower bound on `N_P` beyond the displayed threshold is
needed: for `L <= 87381` the threshold is `<1` (exact: `14336*87381 <
C' < 14336*87382`), so `N_P>=1` (any
frequency mismatch for a letter/pair pattern) already suffices; for
larger `L` the threshold grows like `sqrt(L)`, while `N_P` for a pattern
whose light-segment frequency differs from the cycle frequency by a
fixed proportion grows like `p*ell` (Sec. 3.6). (ii) The arm also applies
when `p < L`; there it overlaps the span-`p`/strip territory (for an
annihilating mismatch pair, `e_P=0`, `N_P=pd`) but with the cruder
variance bound of Lemma 3.1, so the sharper strip arm is tried first.
(iii) Degree `>=3` patterns are not searched: the statistic would cost
`O(r q)` per read and the variance bound grows like `alpha^{2r}`; whether
a bounded-degree (`r>=3` fixed) extension with an absolute constant
exists is **open** (Sec. 4.1 shows degree `<=2` *annihilating* search
already fails on an explicit home-slice instance, while the general
degree-`<=2` search above succeeds on it).

### 3.6 Instances (verified finite)

All instances below are `S = B^m W` circular with `B` the cycle word
(length `p`), `W` the inserted separator word, `m` least meeting
`(D)`'s first clause unless stated. Verifier [B] abstraction checks, for
each instance: `B` windows and `(L-1)`-mers distinct, consecutive-window
consistency, junction windows distinct and disjoint from `B` windows,
single light path with distinct internal vertices disjoint from cycle
vertices, exit/entry on the cycle, abstract counts (`B` window `s` has
count `m - occ[s]`, junction windows count `1`) summing to `h`, heavy
counts `>=2`. By the ring lemma `S` has singleton fibre and unique
heavy cycle `B`; it is primitive because a nontrivial period `r` would
give `S = T^{h/gcd(r,h)}` with `h/gcd(r,h) >= 2`, so every window
multiplicity would be divisible by `h/gcd(r,h) >= 2`, contradicting the
count-one junction window. Hence `P(S)={p}`.

**(a) The `T`-family, `p=799>=L` (verifier [D]).**
`B = A^{398} C A^{399} G` (`p=799` at `L=400`), `W = T^399`. `(D)` and
`R3` hold; arms `(B),(C_Q),(E)` fail (`p>200`, `4p+2>400`,
`p^2 < 400 V^400`). The letter `T` never occurs in a `B` window
(`e_T=0`) and occurs `d_T=399=L-1` times in `S`, so
`N_T = (L-1)p = 318801`, satisfying the threshold by a large margin
(verifier [D] checks the exact `Var_T` form). Theorem 3.4 decodes this
instance at `N_7`. Note `T` is in fact annihilating (`e_T=0`); the
general arm includes such patterns as its `e_P=0` subcase. The same
formulas define the family for every `L>=400` (`B=A^{L-2}CA^{L-1}G`,
`W=T^{L-1}`, `p=2L-1`): the window lists are parametrized by marker
positions as in [x7-q3-506.md](x7-q3-506.md) Sec. 7.6, `N_T=(L-1)(2L-1)
>= L`, hence `N_T^2 >= L^2 >= 14336L/C'` for all `L>=400` (since
`C'>14336`), so Theorem 3.4 decodes the whole family; the verifier
checks the `L=400` member exactly.

**(b) Random `LCG` instance, `L=400, p=2000` (verifier [E]).**
`B` and `W` are generated by the explicit linear congruential generator
in the verifier (`B` length `2000` from seed `1234567`, `W` length `800`
from seed `7654321`), `m` least meeting `(D)`. Ring hypotheses, `(D)`,
`R3`, and failure of `(B),(C_Q),(E)` are all checked exactly. Two
further facts are checked: (i) **pair completeness** — for every
`t=1..399` every pair `(a,b)` in `{A,C,G,T}^2` occurs among the `B`
windows at offsets `(0,t)`; consequently **no degree-1 or degree-2
annihilating pattern exists** for this instance (Sec. 4.1); (ii) the
best letter numerator is `N=46400` (letter `A`), satisfying the
Theorem 3.4 threshold with the exact letter variance. So the general
arm decodes this instance through a non-annihilating letter pattern,
even though every annihilating degree-`<=2` search fails on it. The
verifier also checks the analogous pair completeness at `L=30, p=2000,
m=3` (mechanism instance outside the home slice; no `(D)` claim there).

## 4. Exact obstructions for the methods tried

All obstructions are for the named method only; no general lower bound
is claimed.

### 4.1 Annihilating degree-`<=2` patterns cannot cover `p>=L` in general

**Proposition 4.1 (proved here from the verified finite check).** On the
`L=400, p=2000` instance of Sec. 3.6(b), there is no annihilating
pattern of degree `1` or `2`: every letter/pair pattern occurring in
`S` matches some `B` (cycle) window at its normalized offsets. Hence
any fine method whose certificate is an annihilating pattern of degree
`<=2` (in particular any extension of the span-`p` mismatch-pair search
to arbitrary distances `t<L`, or a single-letter annihilator search)
abstains on this home-slice instance, although it lies in
`{L>=400} cap R3` with `(D)` and with `(B),(C_Q),(E)` failing.

*Proof.* A degree-1 pattern occurring in `S` is a letter occurring at
some start of `S`; verifier [E] checks all four letters occur in `B`
windows, so the pattern matches the `B` window starting with that
letter. A degree-2 pattern occurring in `S` is a pair `(S_x,S_{x+t})`
for some start `x` and `1<=t<=399`; verifier [E] checks every such pair
occurs among `B` windows at offsets `(0,t)`, so it matches a `B` window.
An annihilating pattern must match *no* cycle window (Lemma 2.1
formulation), contradiction. `[]`

This does not obstruct degree-`>=3` annihilating patterns (not checked
at `L=400`; at the `L=30` mechanism instance pair completeness is
checked only for degree `<=2`), nor the general arm of Sec. 3, which
decodes the same instance. It does show the natural bounded-degree
annihilating search cannot be completed to all of part (a) by allowing
arbitrary distances `t<L` at degree `2`.

### 4.2 Routes not repeated, and read pairs

The following audited obstructions are **not** re-derived and no route
below is relied on: full-window patterns for `p>=L` (variance `4^L`,
residual Sec. 3.4 as repaired R6); the `(C_Q)` mismatch-pair
construction at `p>L/2` (vacuous periods, residual Sec. 3.1);
count-one pinning of `h` from `z_min` (residual Sec. 3.3, repaired R9:
needs `U<=33` at the dense tolerance, or an `L`-dependent constant at
the sharper tolerance); distinguishing laps from the deterministic `z`
error alone (residual Sec. 3.5). The large-gap `(E)` argument is used
only in its narrowed audited form (residual Sec. 3.2, R5): for the
instances of Secs. 2.4/3.6 the pure arm conditions fail, and no claim
about realized eligible gaps beyond the multiple-of-`p` statements in
Secs. 2.4/3.6 is made.

Unconditioned read pairs carry no distance-`p` information: for two
independent reads with patterns `P,P'`, `E[Z_P(Y) Z_{P'}(Y')] =
(d_P/h)(d_{P'}/h)` by independence of the starts, a product of marginals
with no joint letter pair at distance `p` in a common clean word
(proved here by the factorisation; this is the whole obstruction for
that named statistic). Overlapping reads *selected* by their noisy
content could in principle span distance `p`, but selection biases the
statistic and no `O(nL)` selection with a proved exact guarantee is
developed here; that route is **open**, not refuted. The general arm of
Sec. 3 achieves the needed separation inside single reads (pair
frequencies at distances `t<L` through the candidate means `d_H/H`), so
no spanning pair is required for the instances it covers.

## 5. Part (b): `not (D)` with `D > n/4`

### 5.1 Characterization

On `R3` the second dense clause is automatic (`h>=K`), so
`not (D) <=> h^4 < L 4^L` (residual Sec. 4.2, audited).

**Theorem 5.1 (proved here).** Let `S in R3`, `n >= N_7(B,L,u) =
ceil(C_eff B^4 u/L)` with `B>=h`, and suppose the dense allocation guard
fails, `D > n/4`. Then

```
h^4 < 4 D L/(C_eff u).
```

Conversely the interval `K <= h < (4DL/(C_eff u))^{1/4}` (nonempty iff
`K^4 < 4DL/(C_eff u)`) is the range of `h` not excluded by
`h>=K`, `B>=h` and `n>=N_7` together with `n<4D`, up to the
integrality of `n`: the exact condition is
`ceil(C_eff h^4 u/L) < 4D`, i.e. `C_eff h^4 u/L <= 4D-1`, which the
displayed strict inequality implies and which implies
`h < (4DL/(C_eff u))^{1/4}`. For `u=3` and
`C_eff=C'` this interval is nonempty for every `L>=400`.

*Proof.* `n>=N_7` gives `C_eff B^4 u/L <= n < 4D`, and `B>=h` gives the
bound. For nonemptiness at `u=3, C_eff=C'`: `K = ceil(L V^{L/2}) <=
L V^{L/2}+1 <= 2L V^{L/2}` (since `L V^{L/2}>=400>1`), so
`K^4 <= 16 L^4 V^{2L}`, and `K^4 < 4DL/(3C')` follows from
`12 C' L^3 < (4/V^2)^L`. Now `4/V^2 > 359/100` (exact fraction,
verifier [F]), the ratio `[(359/100)^{L+1}/(L+1)^3] / [(359/100)^L/L^3]
= (359/100)(L/(L+1))^3 > 3` for `L>=400` (verifier [F] at `L=400`;
the factor `(L/(L+1))^3` increases in `L`), and
`(359/100)^{400} > 12 C' 400^3` (verifier [F], exact integers). Hence
`(359/100)^L/L^3 > 12C'` for all `L>=400` by induction, and
`(4/V^2)^L >= (359/100)^L > 12C'L^3`. `[]`

For larger `u` or larger `C_eff` the interval shrinks and may become
empty; the exact condition is the displayed inequality. In all cases
part (b) at scale `n` implies `n < 4D`, i.e. the affordable dense table
of the imported stage (`D <= n/4` guard) is unavailable: at the instance
below even `D > n`, so allocating the dense `D`-table costs `LD > nL`
by the factor `D/n` (Sec. 5.2). A sparse replacement for the dense
coarse stage in this range is **not** proved here.

### 5.2 Instance (`L=400, p=201`, verified finite)

Take the residual Sec. 4.3 family `B=A^200 C`, `W=G^399` at `L=400`, but
with `m = m_K = ceil((K-399)/201) = 81374`, so `h = 201 m_K + 399 =
16356573` is the least family length `>= K`. Verifier [F] checks the
ring hypotheses for this `m_K` (abstract counts with heavy counts
`>= m_K-2 >= 2`), `K <= h < K4`, `h^4 < 400*4^400` (so `not (D)`), and,
at `n0 = ceil(C' h^4 * 3/400)` (`B=h`, `u=3`, `C_eff=C'` at `Q<=2`),

```
D > n0/4   and in fact   D > n0,
```

so the extended `X7'` branch abstains at its dense allocation guard on
this truth at scale `n0`, although `p=201 <= 396 = 127*400//128` (the
span-`p` arm would decode it if the dense stage ran, e.g. at any
`n>=4D`). This instantiates part (b) inside the home slice. No decoder
for part (b) at scale `N_7` is claimed; the instance shows the range is
nonempty and that the obstruction is precisely the dense allocation,
not the fine stage.

## 6. What of `R3` remains uncovered

After adding the strip and general arms (Sec. 1.3), inside
`{L>=400} cap R3` at `n>=N_7` with `D<=n/4`, the truths not covered by
the extended branch are exactly those for which, on `E`, **all** of the
following hold (negation of the firing guards, Secs. 2.1/3.3):

1. no old arm `(A),(B),(C_Q),(E)` and `L0 > 127L/128` (else span-`p` or
   an old arm fires); and
2. strip fails: `L0 >= L`, or `L0 <= L-1` with `Delta <= 127L/128`; and
3. general arm fails: either the difference graph is not a single cycle
   (`J>=2` varying cycles), or it is a single cycle but guards
   (G2)/(G3) fail for every searched letter/pair pattern at the given
   `n` (the pure threshold of Theorem 3.4 is sufficient for (G3) at
   `n>=N_7`, not necessary; the exactly pair-balanced case `N_P=0` for
   all degree-`<=2` patterns is a subcase).

In pure terms the uncovered categories are: multi-cycle varying truths
(`J>=2`) with `lcm >= L` (general arm inapplicable, strip pattern does
not fit); multi-cycle strip truths (`J>=2`, `L0<=L-1`) whose eligible
gap is at most `127L/128`
(possible only with at least two varying lengths whose integer
combinations give a small gap; no pure instance is exhibited here);
truths with a single varying cycle (`J=1`, heavy cycles possibly several)
with `p>=L` (any `p<L` single-period truth is
now covered: `p<=127L/128` by span-`p`, `127L/128<p<L` by strip) whose
degree-`<=2` numerators are all below threshold. The last category is
described by the sufficient pure threshold; a truth in it can still be
decoded when the runtime guard `(G3)` passes at the given `n`.
**No instance at
`L>=400` with all degree-`<=2` numerators below threshold is exhibited
here** (the random instance of Sec. 3.6(b) has best letter numerator
`46400`); whether such single-cycle instances exist in `C_506` is open.

Union with part (b): truths with `D > n/4` at the given `n` are uncovered
by this branch regardless of the above, necessarily with
`h^4 < 4DL/(C_eff u)` (Theorem 5.1); instance in Sec. 5.2. The
`L<400` slice of `R3` is outside the home slice of these imports (the
composition's `SHORT` tag is a separate audited input, not claimed
here), as in the residual note.

## 7. Verifier

`python3 docs/research/verify_506_x7_tail.py` checks: `[A]` the strip
factor `4*17*(128/127)^2 = 1114112/16129 < 70`, the per-group bound at
the existing guard, the majority bound, `Var_P <= 6` for `r<=2`, the
threshold constant algebra, leastness of `C'` and unchanged scheduling;
`[B]` the abstract ring-instance hypotheses (Sec. 3.6 preamble) as
reused in [C]-[F]; `[C]` the strip instance (`L=400,p=398`: ring, `(D)`,
`R3`, arm failures, pattern `d=397`, annihilation); `[D]` the `T`-family
(`p=799`: ring, `(D)`, `R3`, arm failures, `e_T=0`, `d_T=399`,
`N_T=318801`, threshold); `[E]` the random `LCG` instance at `L=400`
(`p=2000`: ring, `(D)`, `R3`, arm failures, pair completeness at all
`t`, all letters present, best letter `N=46400`) and the `L=30`
mechanism instance (pair completeness); `[F]` part-(b) constants
(`4/V^2>359/100`, ratio step, base inequality) and the `p=201` instance
at `m_K` (ring, `R3`, `not (D)`, `D>n0/4` and `D>n0` at `n0`).

## Ledger

**Question.** At exactly `epsilon=1/20` (scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); estimator
knows neither `h` nor `B`; `N_A <= C N*` uniformly in `B>=L`,
`0<delta<=1/8`; worst-case `O(nL)` including undersampled inputs) decode
the audited residual of `X7'` on `R3` (leaf O1 after merge 148):
(a) `lcm(varying) > 127L/128` with no arm, including `p>=L` and the strip
`127L/128<p<L`, by an input-linear decoder scheduled into the existing
composition; (b) `not (D)` with `D>n/4`; (3) state exactly what of `R3`
remains. Routes not to repeat: the audited failed approaches of the
residual audit (in particular its narrowed Sec. 3.2).

**Result.** (1) Strip: replacing integer rounding by nearest-eligible-lap
selection with runtime guard `Delta>127L/128` decodes every strip truth
with `L0<=L-1` and large eligible gap, in particular every
single-period `P(S)={p}`, `127L/128<p<L` (instance `L=400,p=398`), at the
unchanged constants (`C_eff`, tag 0, `O(nL)`, `Q<=1021`, `C=2^4149`).
For `p>=L` with a unique heavy cycle, a general degree-`<=2` pattern arm
(letters/pairs, numerator `N_P=|p d_h-e_P h|`) is (P-sound) for every
truth and (P-complete) above the explicit threshold
`N_P^2>=14336L/C'`; it decodes the explicit `p=799` `T`-family and the
random `L=400,p=2000` instance. Degree-`<=2` *annihilating* search is
refuted on the latter instance (pair completeness at every distance).
(2) Part (b) is characterized by `h^4<4DL/(C_eff u)`, the range is proved
nonempty above `K` for all `L>=400` at `u=3`, and an `L=400,p=201`
instance at `h` just above `K` has `not (D)` and `D>n0` at its `N_7`
scale; no sparse decoder for that range is proved. (3) Remaining in
`{L>=400}cap R3`: multi-cycle `lcm>=L`, multi-cycle strip with
`Delta<=127L/128`, single-cycle `p>=L` with all degree-`<=2` numerators
below threshold (no home-slice instance exhibited), and `D>n/4` at the
given `n`. O1 stays OPEN; no milestone completion, no lower bound.

**Epistemic class.** New analytical proofs (Theorems 2.3, 2.4, 3.3, 3.4,
5.1, Proposition 4.1 modulo the verified finite check) modulo the audited
imports of Sec. 1.2; exact finite computations (`verify_506_x7_tail.py`,
blocks [A]-[F]); explicitly labelled obstructions for named methods and
open cases. Not an audit, not a Lean result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon=1/20`; Definition P/V as in the imports; design `s=4`, `G=10^9`
unchanged; fixed `Q` with scheduling at `Q<=1021` as audited.

**Evidence.** Proofs in Secs. 2-6; `verify_506_x7_tail.py` (exact
integers and `Fraction`s), all checks passing at the time of writing.

**Failed approaches.** Degree-`<=2` annihilating-pattern search for
`p>=L` (pair completeness on the explicit `L=400,p=2000` instance,
Sec. 4.1). Unconditioned read-pair statistics (factorisation, Sec. 4.2);
overlapping-read selection left open, not developed. Routes already
ruled out in the audited residual note are cited, not repeated
(full-window, `(C_Q)` at `p>L/2`, count-one pinning, deterministic-`z`
interface, narrowed large-gap claim).

**Recommended next packet.** Independent audit of this note. Then either
(a) construct a home-slice single-cycle instance with all degree-`<=2`
numerators below threshold (pair-balanced light segment) or prove such
instances do not exist in `C_506` at `L>=400`; (b) multi-cycle varying
with `lcm>=L` via a general-pattern separation theory for `J>=2`; (c) a
sparse coarse stage for `D>n/4` replacing the dense table within `O(nL)`.

**Branch and commit.** `research/506-s50-x7tail-20261213`, based on
`origin/optimal-noisy` at `a8be0a8b` (merge 148); this note and
`verify_506_x7_tail.py` are committed on it (signed).
