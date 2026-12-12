# R2 low-distance band, closure packet: repairs, equal-length separation, the `F_L` mismatch bound, and `(LOW-ML'-ALG)` blockers (#506 milestone 2, `L >= 400`)

Status: **partial result, independently audited**. The
[audit](r2-low-distance-closure-audit-506.md) re-derives the equal-length
bound and closes the `(C1)`-length union bound with `C = 2^18`.
[The shared tag-5 retune](r2-tier-b-shared-retune-506.md) schedules `H'`,
and the finite verifier uses exact rational arithmetic. Unequal-length
`(LOW-D)` and full `X8'` remain open. Session 49,
2026-12-12, branch `research/506-s49-r2low5-20261212`, based on
`origin/optimal-noisy` at `aae3480c`. Exactly `epsilon = 1/20` throughout; no
other noise rate is considered. No Lean formalization, no manuscript change,
no milestone completion. Milestone 2 and full `X8'` remain open. This note
builds on [r2-low-distance-next-506.md](r2-low-distance-next-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md),
[r2-low-distance-residual-506.md](r2-low-distance-residual-506.md) and their
audits, [composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
and [short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
at their audited scopes. The repairs of Sec. 2 supersede the withdrawn
sentences of the residual note.

Short answers, in packet order:

* **(1) Repairs.** The TV block is replaced by an exact enumeration of
  `C_506` at small `L` (Sec. 2.1, verifier block C): `640` rotation classes
  with minimum `TV·max(h_S,h_T) = 413/1125` at `L = 2`, and `284` classes with
  minimum `24367/36000` at `L = 3`. The old values `413/225` and `24241/13500`
  are minima over the strict subset of primitive words with a single-cycle
  `(L-1)`-mer graph. The derived claim `C·maxh^2 >= 3/2` from Proposition 7.1
  of the residual note **fails** at the exact minima; the reduction
  `C >= TV^2/2` itself stands. The sentence "the first differing pattern has
  size `>= 4`" for the `480/488` pair is **false**: the first difference is at
  pattern size `2` (lag-3 pair `(C,A)`, Sec. 2.2). The sentence "the ratio is
  unbounded already against the fixed `V`" is **withdrawn** (Sec. 2.3): only
  the single pair with `h_S/gcd = 60` is proved, and naive power scaling
  leaves `C_506` by imprimitivity.
* **(2) `F_L` letter mismatch.** Proved bound with explicit `h`-power
  (Sec. 4): if `T in C_506`, `h = |T|`, `g = gcd(2L,h)`, and `T`'s letter
  frequencies differ from `F_L`'s, then
  `C(q_{F_L},q_T) >= 49 g^2/(450 L^2 h^2) >= 49/(450 L^2 h^2)`.
  This is uniform `c/h^2` exactly when `g/L` is bounded below (e.g. `2L | h`,
  giving `98/(225 h^2)`). The exact obstruction to removing the `L^2` factor
  by the first-marginal method is exhibited: the `G`-frequency quantum
  `1/(2Lh)` is attained when `g = 1` (Sec. 4.3). Whether the full Chernoff
  separation is uniformly `>= c/h^2` in the mismatch case remains **open**;
  no `C_506` rival with `C h^2 -> 0` is proved or exhibited here.
  Whole-row symbol counts improve the mismatch bound by a factor of order
  `L`. This gives pairwise separation of order at least `L/B^4`
  against every rival to `F_L` of length at most `B` (Sec. 4.4).
* **(3) `(LOW-D-C1)` residual.** **PROVED** (Sec. 5). The support/TV argument
  of Sec. 3 gives, for every same-length pair in `C_506` (in particular every
  `(C1)` pair, all first-difference orders `m >= 1`),
  `C(q_S,q_T) >= 98/(225 h^2)`. The residual case of the final note
  (all pattern frequencies of size `<= 3` equal) is included, with a stronger
  bound there. The equal-length case of `(LOW-D)` is proved by the same
  argument; unequal lengths remain open (Sec. 3.3).
* **(4) `(LOW-ML'-ALG)`.** No `O(nL)` promise-certified branch is constructed
  (Sec. 6). For each candidate certificate — `STRUCT`+P3, the `Sep` tags,
  the uncapped `SHORT` tag, a sparse-payload tag for P3, an exact-ML tag, and
  a `LenCert`-based `(C1)` tag — the exact failing clause is named:
  `(P-sound)` over all truths, `(P-complete)` on `F_L`, worst-case work, or
  the missing word decoder. These are failed constructions, not impossibility
  proofs. The fastest proved general methods are restated with exact work:
  enumeration ML `O(4^{Bcap} n Bcap L)` on the capped class (competitive
  conditional on general `(LOW-D)`, uniform verifier packaging failing the
  `O(nL)` work clause), and enumeration ML at the `LenCert` length
  `O(4^h n h L)` for `(C1)` truths, whose statistical prerequisite
  `(LOW-D-C1)` is now discharged by Sec. 5.
* **(5) `X8'` status.** Restated exactly in Sec. 7: the `L < 400` slice and
  the tier classes `H'` at `L >= 400` are discharged at their audited scopes;
  `R2_open'` below the tiers is not. Full `X8'` and milestone 2 remain open.

Sources read on `origin/optimal-noisy` (newest tip `aae3480c`):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) with
[r2-low-distance-final-audit-506.md](r2-low-distance-final-audit-506.md),
[r2-low-distance-residual-506.md](r2-low-distance-residual-506.md) with
[r2-low-distance-residual-audit-506.md](r2-low-distance-residual-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md) (support lemma, audited),
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`(C1)`, `LenCert`),
and [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(P3, audited). Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[verify_506_r2_low_distance_closure.py](verify_506_r2_low_distance_closure.py)
(standard library only; exact integer/`Fraction` arithmetic for every proof
claim; no Monte Carlo).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | TV block enumerates `C_506` exactly at small `L`; corrected first-difference sentence; unbounded ratio proved or withdrawn | **REPAIRED here** (Sec. 2; verifier blocks C, D, E). Exact minima `413/1125` (`L=2`), `24367/36000` (`L=3`); first difference at size `2`; unbounded-ratio sentence **withdrawn** |
| 2 | `F_L` letter-mismatch case of `(LOW-D)` | **PROVED bound** `C >= 49g^2/(450L^2h^2)` (Thm 4.1); uniform `c/h^2` iff `g ≳ L`; `L^2`-removal by first marginal **obstructed exactly** (Sec. 4.3); uniform bound **OPEN** |
| 3 | `(LOW-D-C1)` residual | **PROVED** (Thm 3.3, `c_D = 98/225`, all same-length pairs) |
| 4 | `(LOW-ML'-ALG)`: `O(nL)` certified branch for `R2_open` | **NOT CONSTRUCTED**; exact blockers per candidate (Sec. 6.2); fastest proved methods with exact work (Sec. 6.3) |
| 5 | `X8'` status | **Restated exactly** (Sec. 7); full `X8'` OPEN |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` is the class of primitive circular DNA
words with `h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre
(the multiset of the `h` length-`L` windows determines `S` up to rotation
among all circular words of length `h`); `q_S` is the read law of one
uniform-start oriented length-`L` read; `n` reads are i.i.d.; the estimator
gets neither `h` nor `B`; the target is `N_A <= C N*(B,L,delta)` uniformly in
`B >= L`, `0 < delta <= 1/8`, in worst-case word-RAM `O(nL)`.

```
R2(L)      = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)), V = 3307/3136
F_L        = A^{L-1} C G T A^{L-3} C                          (length 2L)
C(P,Q)     = sup_{0<s<1} -log BC_s(P,Q),  BC_s(P,Q) = sum_y P(y)^{1-s} Q(y)^s
TV(P,Q)    = (1/2) sum_y |P(y)-Q(y)|
p_S        = length-L window law of S;  q_S = K^{tensor L} p_S
D          = p_S - p_T;  D_J = marginal of D on coordinates J subseteq [L]
m          = min{ |J| : D_J != 0 }       (first nonzero marginal order)
lcm        = lcm(h_S,h_T),  g = gcd(h_S,h_T)
H'         = tier home class of the final note Thm 3.4 (tier B from L=410)
R2_open'   = R2 \ H' at L>=400 (final note Sec. 3.2 corollary)
```

Imported at their audited scopes: the support lemma and marginal collapse of
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
(audited PASS, fully reproved for the collapse in Sec. 3.1 below); the
reduction `C >= TV^2/2` (residual note Prop. 7.1, audited correct, reproved
in Sec. 3.1); Lemma 5.4/Lemma 5.5 and `(LOW-D-FL)` block classification
(next/final notes, audited); Thm 4.5 of the residual note (`F_L` vs
letter-matching rivals, audited PASS); `LenCert` for `(C1)` truths
(`L >= 2^40`, `6L/5 <= h <= L^2`, `65536 B^4 t/L` reads, `O(nL)` work,
length only; audited); P3, the bounded-defect decoder at fixed `Q`
(`O_Q(nL+L)` work, error `2^-t` for truths with at most `Q` non-background
positions at `n >= C_Q h^4 t/L`; audited source fact);
`B_gamma3` with tier B from `L = 410` (final note Thm 3.4, audited);
the shared `VERIFY_u` (tags `0`-`9`, shared-verify note, audited) and the
`SHORT` tag `10` for `L < 400` (short-read-shared-verify note, audited);
Definition P/V of [composition3-promise-506.md](composition3-promise-506.md)
Sec. 3.2 (audited); `X5(2)` with `c_B = 1/52500`, `X5(3)`, `X2'(c)`.

Population fact used below (audited source): for non-rotation `S,T in C_506`,
`q_S != q_T`. Indeed `K` is invertible (`K = lambda I + (1-lambda)Pi` has
eigenvalues `1, lambda != 0`), so `q_S = q_T` would give `p_S = p_T`; and the
pointwise dense estimator recovers each fixed truth at exponential sample
scale, which two truths with identical read laws would contradict. For
equal lengths the same conclusion follows directly from the singleton fibre:
equal window laws at equal length are equal window multisets.

## 2. Task 1: repairs (superseding the residual note, history unedited)

### 2.1 The TV block enumerates `C_506` exactly

The residual verifier's block E kept only primitive words whose `(L-1)`-mer
graph is a single cycle (`unique_euler_circuit`). That condition is
sufficient for a singleton fibre, not necessary, so it enumerated a strict
subset of `C_506` (residual audit Sec. 6.2). The exact enumeration groups
**all** circular words of each length by their length-`L` window multiset
(the fibre), keeps a primitive word iff every word in its fibre is a
rotation of it, and lists one representative per rotation class. Read laws
are computed in exact integer numerators (`q_w(y) = N_y/(|w|·60^L)` with
`K(·,·) ∈ {57/60, 1/60}`), and `TV` is an exact `Fraction` (verifier block C).

| Reading | `L=2`, lengths `2..6` | `L=3`, lengths `3..5` |
|---|---|---|
| Old block E (primitive + single-cycle graph) | 20 classes, `413/225 = 1.8355...` | 188 classes, `24241/13500 = 1.7956...` |
| Exact `C_506` (here) | **640 classes, `413/1125 = 0.3671...`** | **284 classes, `24367/36000 = 0.6768...`** |

Attained at (`AAAAC`, `AAAAAC`) lengths `(5,6)` for `L=2` and (`AAAC`,
`AAAAC`) lengths `(4,5)` for `L=3`. The claimed consequence
`C·max(h_S,h_T)^2 >= 3/2` from Proposition 7.1 (`C >= TV^2/2`) **fails** at
the exact minima: `(413/1125)^2/2 = 170569/2531250 ≈ 0.0674` and
`(24367/36000)^2/2 = 593750689/2592000000 ≈ 0.2291`. Proposition 7.1 itself
is correct and is reproved in Sec. 3.1; only the finite evidence attached to
it in the residual note is superseded by this table. The exact small-`L`
minima are finite computations, not evidence for `L >= 400`.

### 2.2 Corrected sentence: first difference at pattern size `2`

For the `480/488` pair (`U2,V2`, residual Prop. 4.3), the sentence "The first
possibly differing pattern size is at least `4`" is false. The pair has
identical `k`-mer **frequencies** for consecutive `k = 1,2,3`, but in the
all-offset sense of Corollary 4.2 the lag-3 pair `(C,A)` already differs:
`101/480` in `U2` vs `51/244` in `V2`, with all letter frequencies equal
(verifier block D, exact). Hence the first differing pattern size is `k = 2`
and Corollary 4.2 applies at `k = 2`, giving
`C >= lambda^4/(8 lcm^2) = 4802/(50625·29280^2) ≈ 1.1·10^{-10}` against
`1/h_T^2 ≈ 4.2·10^{-6}` — the same lcm-loss conclusion, with the corrected
exponent. The qualitative conclusion (the method loses `(h_S/gcd)^2`) is
unchanged. (Minor display slack noted by the audit: for a gapped pattern
the start count is `N = L - d_{k-1} <= L-k+1`; the corollary's conclusion
`C >= lambda^{2k}/(8 lcm^2)` is unaffected, since the Chernoff bound gives
`lambda^{2k}/(4 lcm^2)` directly.)

### 2.3 The unbounded-ratio sentence is withdrawn

The short-answer sentence "the ratio is unbounded already against the fixed
`V`" is **withdrawn**: the residual note proves the single pair with
`h_S/gcd = 60` against the fixed `V` of length `488`, and no family with
`h_S/gcd -> infinity` in `C_506`. The naive scaling does not supply one:
repeating the `480`-word `t` times gives an imprimitive word (`U2^t`,
`t = 2,3,5` checked exactly; in general `U2^t = U2·...·U2` has period
`|U2|`), so it is outside `C_506` irrespective of its spectrum; at `t = 2`
its `(L-1)`-mer graph additionally has in-degree = out-degree `2` at every
vertex (verifier block E), so the single-cycle criterion fails as well.
Whether some other family in `C_506` has equal `<=3` frequencies with
`h_S/gcd` unbounded is **open**; no construction and no impossibility is
claimed here. The residual case of `(LOW-D)` for unequal lengths is
therefore restated exactly as in Sec. 3.3.

## 3. The support/TV separation theorem (equal lengths, `(LOW-D-C1)`)

This section combines the audited support lemma of nstar6 with the TV
reduction of the residual note. The combination is new here; the finite
notes applied the two ingredients separately (KL via Pinsker in nstar6;
pattern statistics of size `<= 3` via mgf bounds in the final/residual
notes) and did not record the resulting all-orders equal-length bound.

### 3.1 Ingredients

**Support lemma (imported, audited).** Let `f` be a non-zero real function on
`Sigma^m` (`Sigma` finite) all of whose marginals of order `< m` vanish
(the empty marginal is the total mass). Then `|supp f| >= 2^m`.
([nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
Lemma 1, audited PASS; verifier block B checks exhaustive instances for
`m = 1,2` over a 3-letter alphabet with values in `{-1,0,1}`, plus the
parity and tensor families at `m = 3`.)

**Marginal collapse (reproved here; nstar6 Lemma 2).** Let `D` be a signed
measure on `Sigma^L` with total mass `0`, let `m >= 1`, and let
`D_J != 0` for some `|J| = m` with every marginal of `D` of order `< m`
vanishing. Then `K^{⊗m} D_J = lambda^m D_J`.

*Proof.* Expand `K^{⊗m} = sum_{T subseteq J} lambda^{m-|T|}(1-lambda)^{|T|} Pi_T`,
where `Pi_T` averages (replaces by the uniform law) the coordinates in `T`.
`Pi_T D_J` is supported on the marginal of `D_J` over `J \ T`, a marginal of
`D` of order `m - |T|`. If `T != J` that order is `< m`, so the term
vanishes; for `T = J`, `Pi_J D_J` is the total mass of `D_J`, namely `0`,
times the uniform law. The `T = ∅` term is `lambda^m D_J`. `[]`

**TV reduction (reproved here; residual Prop. 7.1).** For probability laws
`P,Q` on a finite set, `C(P,Q) >= TV(P,Q)^2/2`.

*Proof.* `C >= -log BC_{1/2} = -log(1-H^2) >= H^2`, where
`H^2 = 1 - sum sqrt(pq)` (if `BC_{1/2} = 0` then `C = +∞`; here all read
laws are strictly positive since every channel entry is `>= 1/60`).
Cauchy-Schwarz:
`2 TV = sum |sqrt p - sqrt q|(sqrt p + sqrt q) <= sqrt(2H^2)·sqrt(2+2 sum sqrt(pq)) <= 2 sqrt(2H^2)`,
so `TV^2 <= 2H^2`, i.e. `H^2 >= TV^2/2`. `[]`

### 3.2 The cross-length bound

**Theorem 3.1 (proved here, conditional on the audited support lemma).**
Let `S,T` be circular words of lengths `h_S,h_T >= L` with different
length-`L` window laws (`p_S != p_T`), and let `m, D_J` be as in Sec. 1 for
some `J` with `|J| = m` minimal. Then, with `lcm = lcm(h_S,h_T)`,

```
TV(q_S,q_T) >= (2 lambda)^m / (2 lcm),
C(q_S,q_T)  >= (2 lambda)^{2m} / (8 lcm^2) >= 98/(225 lcm^2).
```

*Proof.* Data processing for the marginal on `J` gives
`TV(q_S,q_T) >= TV((q_S)_J,(q_T)_J)`. The channel acts coordinatewise, so
`(q_S)_J = K^{⊗m} (p_S)_J` and the difference is `K^{⊗m} D_J = lambda^m D_J`
by the collapse (all marginals of `D_J` of order `< m` are marginals of `D`
of order `< m`, hence zero). The entries of `D_J` are differences
`c_S/h_S - c_T/h_T = (c_S·(lcm/h_S) - c_T·(lcm/h_T))/lcm`, integer multiples
of `1/lcm`. By the support lemma `|supp D_J| >= 2^m`, so
`||D_J||_1 >= 2^m/lcm` and
`TV >= (1/2)||lambda^m D_J||_1 >= (2lambda)^m/(2 lcm)`. The TV reduction
gives `C >= TV^2/2 >= (2lambda)^{2m}/(8 lcm^2)
= (lambda^2/2)·(4lambda^2)^{m-1}/lcm^2 >= (lambda^2/2)/lcm^2`
since `4lambda^2 = 784/225 > 1` and `m >= 1`; `lambda^2/2 = 98/225`
(verifier block A). `[]`

**Corollary 3.2 (equal lengths; proved here).** For `S,T in C_506` of the
same length `h` with `T` not a rotation of `S`, for every `L >= 2`,

```
C(q_S,q_T) >= 98/(225 h^2),        TV(q_S,q_T) >= lambda/h,
```

and more precisely `C >= (2lambda)^{2m}/(8h^2)` at the first nonzero
marginal order `m`. In particular the equal-length case of `(LOW-D)` holds
with `c_D = 98/225` (and the bound strengthens with `m`, since `2lambda > 1`).

*Proof.* `lcm = h`; `p_S != p_T` by the singleton fibre (Sec. 1). Apply
Thm 3.1. Verifier block F checks the theorem's three finite ingredients
(support `>= 2^m`, entries in `Z/h`, and `TV >= (2lambda)^m/(2h)`) on every
equal-length pair of exact `C_506` classes at `L = 2` (lengths `<= 6`,
minimum `TV·h = 217/225`) and `L = 3` (lengths `<= 5`, minimum
`TV·h = 13433/13500`). `[]`

**Theorem 3.3 (`(LOW-D-C1)`; proved here).** `(LOW-D-C1)` holds with
`c_D = 98/225`: for every `(C1)` truth `S` of length `h`
(`L >= 2^40`, `6L/5 <= h <= L^2`) and every `T in C_506` of length `h` not a
rotation of `S`, `C(q_S,q_T) >= (98/225)/h^2`.

*Proof.* Corollary 3.2 applies to all same-length pairs in `C_506`; the
`(C1)` hypothesis is not needed beyond `S in C_506`, and the bound holds
for all `L >= 2`, all first-difference orders `m >= 1`. The residual case
of the final note (all letter, lag-pair and triple-offset frequencies
equal, i.e. `m >= 4`) is included with the stronger bound
`C >= (2lambda)^8/(8h^2)`. `[]`

### 3.3 What remains for general `(LOW-D)`

For unequal lengths Thm 3.1 gives `C >= (98/225)/lcm^2
= (98/225)/(h_T^2 (h_S/gcd)^2)`. The `(LOW-D)` target `c_D/h_T^2` follows
exactly when `h_S/gcd(h_S,h_T)` is bounded (equal lengths and
`h_S | h_T` included). When the ratio is unbounded the bound loses that
square factor, and the quantisation step `1/lcm` is attained (e.g.
`|1/480 - 1/488| = 1/29280 = 1/lcm(480,488)`), so no argument using only
first-marginal quantisation and support can remove it in general. Whether
`(LOW-D)` itself holds for unequal-length pairs with unbounded ratio is
**open**: no proof and no counterexample pair in `C_506` is given here.
This is a method obstruction, not an impossibility proof.

## 4. Task 2: the `F_L` letter-mismatch case

Let `S = F_L` (`h_S = 2L`, letter counts `(2L-4,2,1,1)` for `(A,C,G,T)`),
`T in C_506`, `h = |T|`, `T` not a rotation of `F_L`, `g = gcd(2L,h)`,
`lcm = lcm(2L,h) = 2Lh/g`.

### 4.1 The mismatch bound

**Theorem 4.1 (proved here, conditional on the audited support lemma).**
If `T`'s letter frequencies differ from `F_L`'s, then `m = 1` and

```
C(q_{F_L},q_T) >= 98/(225 lcm^2) = 49 g^2/(450 L^2 h^2) >= 49/(450 L^2 h^2).
```

*Proof.* Letter mismatch means some 1-marginal `D_{ {i} } != 0` (all
1-marginals equal the letter-frequency difference by circularity), so
`m = 1`. Thm 3.1 at `m = 1` gives `C >= (2lambda)^2/(8 lcm^2)
= lambda^2/(2 lcm^2) = (98/225)/lcm^2`; substituting
`lcm = 2Lh/g` gives `49g^2/(450L^2h^2)`, and `g >= 1` gives the last
inequality (verifier block G). `[]`

Consequences (all proved): the bound is a uniform `c/h^2` whenever
`g/L` is bounded below — e.g. `2L | h` gives `g = 2L`,
`C >= (98/225)/h^2`; `h = 2L` is the equal-length case of Cor. 3.2. For
comparison, Lemma 5.4 of the next note gives `1/(1000L^2h^2)` in this case;
Thm 4.1 improves the constant by a factor `≈ 109` (`49/450 ≈ 0.109` vs
`0.001`) but keeps the `L^{-2}` factor when `g << L`. The same argument at
`m = 2,3` improves Lemma 5.4's other cases identically
(`C >= 2lambda^4/lcm^2`, `8lambda^6/lcm^2`), though those cases are already
covered uniformly when letters match (Sec. 4.2).

### 4.2 Letter-matching rivals (recap, stronger constant)

If letter frequencies agree, then `m >= 2` and
`freq_G(T) = 1/(2L)` forces `2L | h`, so `lcm = h` and Thm 3.1 gives
`C >= (2lambda)^4/(8h^2) = 2lambda^4/h^2 = (76832/50625)/h^2 ≈ 1.518/h^2`.
This is an alternative proof of the residual note's Thm 4.5 (audited PASS,
`c_D = 3/16` via the block classification), with a stronger constant and
without the classification. No new claim rests on it beyond Thm 3.1.

### 4.3 Exact obstruction to removing the `L^2` factor

The `L^{-2}` in Thm 4.1 comes solely from `lcm = 2Lh/g`. It cannot be
removed by any argument that uses only the letter frequencies:

* The `G`-frequency difference is `|1/(2L) - c_T/h| = |h - 2L c_T|/(2Lh)`,
  a multiple of `1/lcm`, and the quantum is **attained**: for `h = 2L+1`
  (`g = 1`) and `c_T = 1`, the difference is `1/(2Lh) = 1/lcm` (verifier
  block G, exact for `L = 2,400,1000` and by the displayed algebra for all
  `L`).
* The algebraic letter vector of the run-insert word (counts
  `(2L-3,2,1,1)` at length `2L+1`, vs `F_L`'s `(2L-4,2,1,1)` at `2L`)
  differs by `(4,-2,-1,-1)/(2L(2L+1))`, with `L^1` norm `4/(Lh)`: the
  1-marginal TV signal is `Theta(1/(Lh))`, i.e. `Theta(1/L)` times the
  `1/h` scale a uniform `(LOW-D)` bound would need from this marginal
  (verifier block G). This vector is an algebraic frequency example only;
  no claim is made that the run-insert word is in `C_506`, and no
  `C_506` rival with `C·h^2 -> 0` is exhibited.

Hence a uniform `C >= c/h^2` for letter-mismatch rivals, if true, must use
higher-order window structure beyond the first marginal. That statement
remains **open**. Failed approaches recorded: the lag-`(A,A)` entry at lag
`L/2-2` has `F_L` count `2L-8` (cross-run pairs included), not `L`, so it
has no large-gcd quantisation gain; the pattern-statistic route gives
exactly Lemma 5.4's `1/(2Lh)` quantum and no more.

### 4.4 Whole-row letter counts give the pairwise sample scale

Let $S,T$ have lengths at least $L$, and let a fixed symbol have clean
frequencies $f\le 1/L$ and $g$ in the respective words. Suppose
$x=|f-g|>0$ and put $\ell=\operatorname{lcm}(|S|,|T|)$.
For the whole noisy row laws $P,Q$ at 5% substitution noise,

    C(P,Q) >= H^2(P,Q)
      >= lambda^2 L x^2 / (10 + 6 L x)
      >= lambda^2 L / (16 ell^2).

Write $W$ for the observed count of the symbol and $M$ for its count in
the latent window. Circular uniform sampling gives $\mathbb E M=Lf$
under $S$ and $Lg$ under $T$. Since $0\le M\le L$, the inequality
$M^2\le LM$ bounds the clean count variance by $L^2 f$ or $L^2 g$,
respectively. Conditional on the window, $W$ is a sum of independent
indicators, with variance at most $L/4$ and mean $L/60+\lambda M$.
The observed means differ by $\mu=\lambda Lx$ in absolute value and
the variance sum is at most $L/2+\lambda^2L^2(f+g)$.

Let $a$ be the midpoint of the observed means. Apply Cauchy–Schwarz
to the difference of the expectations of $W-a$, using
$P-Q=(\sqrt P-\sqrt Q)(\sqrt P+\sqrt Q)$,
$\sum(\sqrt P-\sqrt Q)^2=2H^2$ and
$(\sqrt P+\sqrt Q)^2\le 2(P+Q)$. This gives

    mu^2 <= 4 H^2 [Var_P W + Var_Q W + mu^2/2].

Now $f+g\le 2/L+x$, $\lambda\le1$ and $x^2\le x$, so the bracket is
at most $(5/2)L+(3/2)L^2x$. Substitute and divide by $L$.
The function $x^2/(10+6Lx)$ is increasing for $x\ge0$.
Since $x\ge 1/\ell$ and $L\le\ell$, the last bound follows.

For $S=F_L$, any frequency mismatch changes the frequency of one of
its three non-background symbols, each with frequency at most $1/L$.
If all frequencies match, Sec. 4.2 gives the stronger bound there.
Therefore every nonrotation rival in the benchmark class, with
$|T|\le B$ and $2L\le B$, satisfies

    C(q_(F_L),q_T) >= (lambda^2/16) L/B^4.

This yields the target sample order for each specified pair of hypotheses.
The uniform $c/h^2$ separation for unequal lengths, simultaneous testing
against the entire class at the benchmark sample count, and the
input-linear word decoder remain open.

## 5. Task 3 (packet item 3): `(LOW-D-C1)` residual — discharged

`(LOW-D-C1)` is the same-length statement of Sec. 5.4 of the next note.
By Thm 3.3 it is **proved** with `c_D = 98/225`, for all `L >= 2` and all
same-length pairs in `C_506`, with no residual case. The two honest remarks
of the residual note Sec. 5 are thereby superseded for the separation
statement: (i) the `L = 400` pair is irrelevant to `(C1)` (empty there) and
also unnecessary, since the bound now covers all `m`; (ii) no enumeration
at `L >= 2^40` is needed, the argument being the support/quantisation proof
of Sec. 3. What `(LOW-D-C1)` does **not** supply is an algorithm: `LenCert`
certifies length only, and word recovery at the certified length is
Sec. 6's problem.

## 6. Task 4: `(LOW-ML'-ALG)` on `R2_open'`

### 6.1 What "fitting the shared `VERIFY_u`" requires

Recall Definition P/V of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2 and the
shared verifier of [shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 2, as extended by the `SHORT` tag `10` of
[short-read-shared-verify-506.md](short-read-shared-verify-506.md):
`VERIFY_u` is one fixed deterministic `O(nL)` predicate `C = (tag,g,c,payload) -> accept/reject`,
with shared core `c = spectrum(g)` (tag `STRUCT`, no soundness) plus a
per-tag check. A branch is promise-certified only with `(P-complete)` on
its **full** home class at `N_q <= c_q N*` with absolute `c_q`, and
`(P-sound)` for **every** truth `|S| <= B` at `n >= C_0 N*` with absolute
`C_0`, in worst-case `O(nL)` work. The packet asks for such a branch on
`R2_open'` (final note Sec. 3.2: tiers below `H'`), starting from the P3
`F_L` decoder and the `(C1)` word, using an existing tag or one new fixed
tag. None is constructed here. The exact blocker for each candidate is
stated below; each is a statement about that construction, not an
impossibility proof for `(LOW-ML'-ALG)`.

### 6.2 Candidate certificates and their exact failure points

*(a) `STRUCT` (tag `0`) with P3's output.* Work and completeness on the
bounded-defect subclass are fine: P3 (`Q = 4`, audited) decodes `F_L` in
`O(nL)` at `C_4 h^4 t/L` reads, and `(STRUCT,g,spectrum(g))` is accepted by
the core in `O(|g|L)`. Failure: `(P-sound)`. `STRUCT` accepts every
spectrum-consistent `(g,c)`, including wrong `g`, so soundness is exactly
the statement "P3 never outputs a wrong word under any truth
`|S| <= B` at `n >= C_0 N*`". P3's theorem covers only truths with at most
`Q` non-background positions; outside that subclass no bound on
`P(output wrong)` is proved. The attempted certificate therefore fails at
`(P-sound)`, with no gap proved in the finite-time part. (No claim is made
here that P3 *does* output a wrong word on some class truth; that is
unproved either way.)

*(b) `Sep`/purity tags `1`-`5` (`R1`, `R2-A`..`R2-D`).* Failure:
`(P-complete)` on every target in `R2_open'` known here. `F_L` has
`dmin(F_L) = 2` (audited), below every tier threshold
(`8L/25-1`, `29L/100-1`, `13L/50-1` at `L >= 400`), and every tier's `Sep`
check rejects the correct word deterministically. The low-separation
`(C1)` family (`gamma <= 1/5`, audited Lemma 6.1 of middle-band4) is
rejected for the same reason. These tags certify exactly the tier classes
`H'` and no more.

*(c) `SHORT` tag `10` with its `L < 400` cap removed.* Failure: work.
The tag loops over all `D = 4^L` words `y`; at the legal input `n = L` this
is `Omega(4^L)`, not `O(nL)` with any absolute constant, for every
`L >= 2`. The cap `L < 400` is essential (short-read-shared-verify Sec. 2.7,
audited). The observed-window shortcut does not repair it: at `N_y = 0`
the coordinate inequality can fail (explicit counterexample, audited
Sec. 2.6), so a weaker observed-only predicate needs its own soundness
proof, which is not supplied. This blocks this tag, not all tags.

*(d) One new fixed tag carrying P3's internal sparse counts.* The payload
(normalised pattern support, denominator `H`, integer window counts) can
be checked for internal consistency with the core in `O(nL)`; work is not
the blocker. Failure: `(P-sound)` needs, for every truth `S` and every
wrong accepted `g`, `P(estimates pass | S) <= 2^-u` — a universal
separation statement between `q_S` and `q_g` over all pairs. For the
home candidate `g = F_L` the proved rival separation in the
letter-mismatch case is only Thm 4.1's `49g^2/(450L^2h^2)`; at
`B = h = 2L+1` (`g = 1`) and `n = Theta(B^4 u/L)` the per-pair exponent is
`Theta(u/L)`, far below the `2^-u` target, so the proved bound cannot
certify this tag at that scale. For general `g` the needed statement is
general `(LOW-D)`, open by Sec. 3.3. The attempt fails at `(P-sound)` for
want of a proved separation at the promise scale; the P3 statistic's own
behaviour on mismatch rivals at that scale is unproved here.

*(e) One new fixed tag certifying exact ML optimality.* Failure: work
with no proved shortcut. Verification is a universal check over
`C_506(Bcap_G)` (`<= (4/3)4^{Bcap}` words, verifier block H), each
likelihood costing `Theta(n h L)`; no finite sufficient statistic or
`O(nL)` optimiser for the mixture law `q_T` is known. Packaging enumeration
with the trivial accept-all verifier satisfies Definition P's probability
clauses iff `(LOW-ML'-STAT)` holds but violates the `O(nL)` work clause,
so it is a superlinear conditional method, not a branch (the residual
audit's table caveat).

*(f) `(C1)` word via `LenCert`.* `LenCert` certifies the length `h` in
`O(nL)` at `65536 B^4 t/L` reads (audited) but returns no word and no
certificate payload that determines one. A tag checking only
`|g| = h` and `c = spectrum(g)` is `STRUCT`-equivalent and inherits (a)'s
soundness failure; a tag checking more needs a competitive `(C1)` word
decoder, none known at any runtime beyond enumeration (Sec. 6.3). Failure:
the word decoder, not the work.

### 6.3 The fastest general methods proved

| Home / scope | Method | Sample scale | Exact worst-case work | Status |
|---|---|---|---|---|
| General `R2_open'`, `L >= 400` | Enumeration ML over `C_506(Bcap_G)`, trivial verifier | `C N*` | `O(4^{Bcap} n Bcap L)` | Competitive conditional on general `(LOW-D)` (open, Sec. 3.3); **not** a Definition-P branch (work clause) |
| `(C1)` at `LenCert` length `h`, `L >= 2^40` | Enumeration ML over length-`h` words | `C N*`, `C` absolute (depends on `c_D = 98/225`, `c_B`, `LenCert` constant) | `O(4^h n h L)`, `h <= L^2` | Statistical prerequisite **now discharged** (Thm 3.3 + the fixed-length union bound of next Sec. 5.4); superlinear work, no certificate |
| `F_L` | P3 bounded-defect decoder, `Q = 4` | `C_4 h^4 t/L` competitive (source) | `O_Q(nL+L)` | Decoder only; **no** certificate, `(P-sound)` unproved (Sec. 6.2a) |
| All truths | Dense-split P1 | exponential in `L` | `O(nL+L)` | Not competitive, no certificate (source) |

Enumeration cost: `#{T : |T| <= Bcap} <= (4/3)4^{Bcap}` words, each
`ell_n(T)` costing `O(n h L)` (`q_T(Y)` is an `h`-window sum of length-`L`
products), total `O(4^{Bcap} n Bcap L)`; at the promise scale
`Bcap = Theta(B)` this is exponential in `B`. For the `(C1)` row the
statistical step is the audited conditional argument of next Sec. 5.4
(union bound `4^h exp(-n c_D/h^2)` with `n >= C·c_B·h^4·u/L` and
`h >= 6L/5`, dominating `h ln 4 + (u+1) ln 2` for absolute `C` large once
`c_D` is fixed; `LenCert` run at exponent `u+1` and `X2'(c)` absorb its
scale and failure probability), with `(LOW-D-C1)` now supplied by Thm 3.3
in place of the former hypothesis. `(LOW-ML'-ALG)` itself remains **open**:
neither an `O(nL)` promise-certified branch nor an impossibility result is
proved here, and no general lower bound is claimed.

## 7. Task 5: `X8'` status, restated exactly

`X8'` (composition3 Sec. 4) asks for constants `c_8, C_{0,8}` (absolute)
and a length-blind `O(nL)` algorithm `out_8` with home class
`H_8 = {S in C_506 : 6L/5 <= |S| < K}` (`= R2`), `N_8 <= c_8 N*`,
`(P-complete)` on the **full** `H_8`, and `(P-sound)` for every truth
`|S| <= B`. Status after this note, at audited scopes:

* **`L < 400` slice: discharged** in the audited fixed-`L` sense. The
  `SHORT` branch (tag `10`) is promise-certified with home class the union
  over `L < 400` of `H(L) = {L < 400, |S| < K4(L)}` (covering
  `R0`–`R3` at `L < 400`, hence the `L < 400` part of `R2`), absolute
  constants `C_0 = 2^4096`, `c_q = 2^4140`, `O(nL)` work (short-read-shared-verify
  Thm 2.6, audited).
* **`L >= 400`, tier classes `H'`: discharged.** `B_gamma3` with tier B
  extended to `L >= 410` (final note Thm 3.4, audited) is promise-certified
  on `H' = {400<=L<410, dmin>=8L/25-1} ∪ {410<=L<4000, dmin>=29L/100-1}
  ∪ {L>=4000, dmin>=13L/50-1}` with `C_0 = 10^13`, `c_q = 1.4·10^13`.
  The [shared tag-5 retune](r2-tier-b-shared-retune-506.md#transfer-to-the-selector)
  gives this home class to the combined selector.
* **`R2_open'`: not discharged.** `R2_open' = {400<=L<410, dmin<8L/25-1}
  ⊔ {410<=L<4000, dmin<29L/100-1} ⊔ {L>=4000, dmin<13L/50-1}` still
  contains `F_L` for every `L >= 400` and the low-separation `(C1)` family.
  New here: equal-length separation `(LOW-D)` and `(LOW-D-C1)` are proved
  (Sec. 3), and `(C1)` truths have a statistical ML decoder at certified
  length with exponential work (Sec. 6.3). Still missing on `R2_open'`:
  general `(LOW-D)` for unequal lengths, the uniform `F_L` mismatch bound,
  and any `O(nL)` promise-certified branch `(LOW-ML'-ALG)`.
* **Full `X8'`: OPEN. Milestone 2: OPEN.** No milestone completion is
  claimed.

## 8. Finite verifier

`python3 docs/research/verify_506_r2_low_distance_closure.py` (standard
library only; exact `int`/`Fraction` arithmetic; no Monte Carlo) checks:

* **A** support/TV theorem constants (`2lambda > 1`, `4lambda^2 = 784/225`,
  `(4lambda^2)^m/8 >= 98/225`, `TV^2 <= 2H^2` instances);
* **B** support-lemma finite instances (exhaustive `m = 1,2`; parity/tensor
  families at `m = 3`);
* **C** exact `C_506` TV enumeration at `L = 2,3` (640 classes, `413/1125`;
  284 classes, `24367/36000`), the old subset values (`20`, `413/225`;
  `188`, `24241/13500`), and failure of the `3/2` consequence;
* **D** the `480/488` witness (equal `<=3` frequencies, lag-3 `(C,A)`
  difference `101/480` vs `51/244`, `lcm = 29280`, Corollary 4.2 constant);
* **E** naive scaling (`U2^t` imprimitive; doubled graph in/out-degree `2`);
* **F** the equal-length theorem's ingredients on every small pair
  (`L=2`: 87836 pairs, min `TV·h = 217/225`; `L=3`: 22666 pairs,
  min `TV·h = 13433/13500`);
* **G** `F_L` constants, both lcm/mismatch bounds, the `h = 2L`
  endpoint, `G`-quantum attainability, and the run-insert letter vector;
* **H** enumeration arithmetic (`sum 4^h <= (4/3)4^{Bcap}`, bounded-defect
  candidate count, `n h L >= n L^2`) and `F_L in R2_open'` at `L = 400`.

Finite checks are evidence for the finite instances and endpoint
inequalities; universal statements (`L >= 400`, all `S,T`) are the arguments
in the text.

## 9. What remains (honest list)

1. General `(LOW-D)` for unequal lengths with unbounded `h_S/gcd`
   (Sec. 3.3): no proof, no counterexample in `C_506`.
2. `F_L` letter mismatch, uniform `c/h^2` (Sec. 4): proved
   `49g^2/(450L^2h^2)`; the `L^2` loss when `g << L` is obstructed for
   first-marginal arguments and open for the full law.
3. `(LOW-ML'-ALG)`: an `O(nL)` `(P-sound)` certificate for P3's output or
   another decoder, or an impossibility result; any competitive
   `(C1)`-word decoder at sub-exponential work.
4. The finite windows of the tier branch and full `X8'`/milestone 2
   (Sec. 7).

Failed approaches recorded here, not evidence: the single-cycle-graph TV
enumeration (Sec. 2.1); the "first difference at size `>= 4`" sentence
(Sec. 2.2); power scaling of the `480/488` witness (Sec. 2.3); the
lag-`(A,A)` large-gcd shortcut for `F_L` (Sec. 4.3); `STRUCT` as a sound
certificate for P3, uncapped `SHORT`, and `Sep` tags on `F_L` (Sec. 6.2).

## Ledger

* **Question.** (1) Repair the residual audit's three failures (TV block
  not enumerating `C_506`; false "first differing pattern size `>= 4`"
  sentence; unproved unbounded ratio) with an exact verifier, without
  editing history. (2) The `F_L` letter-mismatch case of `(LOW-D)`: proved
  bound with explicit `h`-power or exact obstruction. (3) The
  `(LOW-D-C1)` residual: proof or exact obstruction. (4) `(LOW-ML'-ALG)`:
  an `O(nL)` branch for `R2_open'` fitting the shared `VERIFY_u` with
  `(P-complete)` and absolute constants, or precise blockers per candidate
  plus the fastest proved general method. (5) Restate `X8'` exactly.
* **Result.** (1) Done (Sec. 2): exact minima `413/1125` (`L=2`, 640
  classes) and `24367/36000` (`L=3`, 284 classes); `3/2` consequence fails;
  first difference at size `2`; unbounded-ratio sentence withdrawn. (2)
  Proved `C >= 49g^2/(450L^2h^2)` (Thm 4.1); uniform iff `g ≳ L`; exact
  first-marginal obstruction (Sec. 4.3); uniform bound open. (3)
  **`(LOW-D-C1)` proved** (Thm 3.3, `c_D = 98/225`), hence the equal-length
  case of `(LOW-D)` proved (Cor. 3.2); unequal lengths open. (4) No branch
  constructed; blockers (a)–(f) in Sec. 6.2; fastest methods in Sec. 6.3,
  with the `(C1)` statistical prerequisite now discharged. (5) Sec. 7.
* **Epistemic class.** Proved analytic results (Thm 3.1, Cor. 3.2,
  Thm 3.3, Thm 4.1) conditional on audited imports at their scopes (support
  lemma, `LenCert`, tier branches, Definition P/V); exact finite
  certificates/computations (Sec. 2 tables, verifier blocks A–H) that are
  evidence for the finite instances only; explicit open statements. No
  Lean, no general lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; `C_506` as
  defined in composition3 (singleton fibre over all circular words);
  Definition P/V and shared `VERIFY_u` (audited); `X5(2)`, `X5(3)`,
  `X2'(c)`; `LenCert` at `L >= 2^40`; P3 at fixed `Q` (source fact).
* **Evidence.** Secs. 2–7; `verify_506_r2_low_distance_closure.py`
  (442325 exact checks on this branch); the audited notes cited above.
* **Failed approaches.** As listed at the end of Sec. 9.
* **Recommended next packet.** (i) Independent audit of Secs. 3–4,
  especially the cross-length quantisation in Thm 3.1 and the population
  fact `p_S != p_T`. (ii) Unequal-length `(LOW-D)`: a statistic whose
  quantisation is `1/h_T` for unbounded `h_S/gcd`, or a `C_506`
  counterexample with `C h_T^2 -> 0`. (iii) `F_L` mismatch: higher-order
  structure separating at `1/h` when `g = 1`, or a rival family proving
  the `L^2` loss necessary. (iv) `(LOW-ML'-ALG)`: a `(P-sound)` certificate
  for P3, or a hardness result; a sub-exponential `(C1)` word decoder at
  certified length.
* **Branch and commit.** `research/506-s49-r2low5-20261212`, based on
  `origin/optimal-noisy` at `aae3480c`; this note and its verifier are
  committed on the branch (signed commits). Not merged.
