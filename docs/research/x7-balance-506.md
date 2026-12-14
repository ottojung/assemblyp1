# Pair balance at the shared factor: a template-class obstruction, a strengthened single-cycle threshold, and the sparse-stage cost barrier (#506, milestone 2, leaf O1 parts (iii)/(iv))

Status: **research note; new proofs here modulo the audited imports named
below; no Lean; no manuscript change; not independently audited.**
Session 50, 2026-12-13, branch `research/506-s50-x7bal-20261213`, based on
`origin/optimal-noisy` at `17617c73` (merge 156, with
[x7-multi-506.md](x7-multi-506.md) and its audit
[x7-multi-audit-506.md](x7-multi-audit-506.md), PASS with XA1-XA4).
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate.
Milestone 2 is **not** claimed and no general lower bound is proved.
It addresses the audited open list for leaf O1
([m2-gap-map-506.md](m2-gap-map-506.md) Sec. O1, audit Sec. 8, note row 6):

- (a) part (iii) `J = 1`, `p >= L`, pair-balanced truths with
  `gcd(p, h - mp) > 1` (existence at `L >= 400` open);
- (b) at `L > 87381`, `J = 1` sub-threshold truths with some nonzero
  degree-`<=2` numerator;
- (c) part (iv): `not-(D)` with `D > n/4`, a sparse coarse stage inside
  `O(nL)`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; unknown-length primitive singleton-fibre truths, branching allowed,
common read length `L`, estimator knows neither `h` or `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including undersampled inputs).

Companion finite check:
[`verify_506_x7_balance.py`](verify_506_x7_balance.py) (standard library
only; exact integers and `Fraction`s; no floating point in any decision).
It checks the constants of Sec. 4, the finite obstruction of Sec. 2.2, the
explicit `L = 400` template word of Sec. 2.4, the extended census of
Sec. 2.5, and the numerical ingredients of Sec. 5; it does not check any
analytical proof.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **obstructed** (for the named method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Case (a), general: divisibility strengthening `p' \| M_t(C)` for all `t < L` and support `<= g` | **PROVED here** (Theorem 2.1) |
| 2 | Case (a): the period-`p/q` descent from divisibility alone | **OBSTRUCTED for that method** (Proposition 2.2, verified finite: length-14 word, all lag counts even, not `+7`-invariant) |
| 3 | Case (a) in the template class (isolated markers in both `C` and `S`): no pair-balanced primitive singleton-fibre truth with `h > p` exists, at any `L >= 2` | **PROVED here** (Theorem 2.5) |
| 4 | Case (a): explicit pair-balanced word at `L = 400` | **PROVED here** + verified finite (Sec. 2.4); it has a second fibre element, so it is not in `C_506` |
| 5 | Case (a), general non-template singleton existence at `L >= 400` | **OPEN** (census Sec. 2.5: 216 words, 0 singleton, 156 template) |
| 6 | Case (b): strengthened single-cycle arm (variance `+1/4`, per-group `1/15`), pure threshold `560 Var_P L/C'`; any nonzero numerator suffices for letters up to `L <= 8947844` and for any searched pattern up to `L <= 431969` | **PROVED here** (Theorems 4.2-4.3, Corollary 4.4) |
| 7 | Case (b): further routes tried (majority shape beyond `q*=(2-sqrt3)/4`; joint patterns under the triangle variance bound) | **OBSTRUCTED for those methods** (Propositions 4.5-4.6); remaining sub-threshold case **OPEN** |
| 8 | Case (c): direct sparse per-candidate inversion | **OBSTRUCTED for that implementation** (Proposition 5.1, cost `>= (2L-1) n1 L` on the ring family with probability `>= 99/100`); sparse coarse stage **OPEN** (k-mer sketch not proved) |
| 9 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x7-multi-506.md](x7-multi-506.md) Sec. 1.1 (source facts):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `alpha = 59/56`; `C_506` the primitive circular DNA truths
of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre; `n` iid
uniform-start oriented length-`L` reads; the estimator sees `n, L, delta`
and the reads, never `h` or `B`. Regimes `R0`-`R4`, `K = ceil(L sqrt(V^L))`,
`K4 = max(64K, ceil((D K L)^{1/4}))`, `V = 3307/3136`, `D = 4^L`,
`R3 = {K <= h < K4}`, `c_B = 1/52500`, `X5(2)`:
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`. On `R3`, `not (D) <=> h^4 < L 4^L`.

For a circular word `X` write
`M_t(X)(a,b) = #{x : X_x = a, X_{x+t} = b}` (indices mod `|X|`), `t >= 0`.
**Pair balance** of `S = C^m W` (`C` primitive of length `p`, `W` nonempty
of length `w`, `h = mp + w`, `m >= 1`) means

```
M_t(S)/h = M_t(C)/p   for every 0 <= t <= L-1 and every letter pair (a,b).
```

Write `g = gcd(p,w)`, `p = g p'`, `w = g w'`, so `gcd(p',w') = 1` and
`h = g h'` with `h' = m p' + w'`, `gcd(h',p') = 1`.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Dense coarse stage + monotone chain | on the runtime guard `D <= n/4` on `R3` and `n` at scale, support `A` exactly the true one and eligible chain containing `h` on an event `E` of failure `<= 2^{-u-7}`; spectra differ by laps on disjoint heavy cycles | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (audited), [x7-residual-506.md](x7-residual-506.md) Sec. 4 (audited) |
| Fixed-`Q` branch + selector | `out_7^{(Q)}`, tag 0, `C_{0,7}^{eff} = 52500 C_eff`, `C' = 1252698796`, `C_eff = max(C_Q(Q),C')`; scheduling unchanged at `Q <= 1021`, final `C = 2^4149`; worst-case `O(nL)` including undersampled inputs | [x7-q3-506.md](x7-q3-506.md), [x7-multi-506.md](x7-multi-506.md) Sec. 1.2 (both audited) |
| Absorption | at `n >= N_7(B,L,u) = ceil(C_eff B^4 u/L)`, `U >= B >= h` and `m >= 3 C_eff U^4/(28L)` | [x7-residual-506.md](x7-residual-506.md) Sec. 4.1, as used in [x7-tail-506.md](x7-tail-506.md) Thm. 3.4 (audited) |
| Pattern statistic | `E[Z_P] = d_h(P)/h`, `Var(Z_P) <= r^2 alpha^{2r}/q + 1` for degree `r <= 2`, span `b`, `q = L-b >= 1` | [x7-tail-506.md](x7-tail-506.md) Lemma 3.1 (audited; the `+1` is improved in Sec. 4.1 here) |
| Tail arms | strip and general single-cycle arms, numerator `N_P = \|p d_h - e_P h\|`, guard (G1)-(G3) | [x7-tail-506.md](x7-tail-506.md) Thms. 2.3-2.4, 3.3-3.4 (audited PASS with RA1-RA6) |
| Multi-cycle arm | exact-separation guard, `(P-sound)` for every truth, `(P-complete)` on `H7M^Q`; branch order singleton, large-gap, `(B)`/`(C_Q)`, span-`p`, strip, general single-cycle, multi-cycle, abstain | [x7-multi-506.md](x7-multi-506.md) Secs. 1.3, 2-3 (audited PASS with XA1-XA4) |
| Ring lemma | labelled Lemma 7.1 of [x7-q3-506.md](x7-q3-506.md): heavy disjoint cycles joined by internally vertex-disjoint light paths (one light in/out per cycle) implies singleton fibre | [x7-q3-506.md](x7-q3-506.md) Sec. 7.3 (audited) |
| Pair-balance gcd theorem | pair balance forces `gcd(p,w) > 1` | [x7-multi-506.md](x7-multi-506.md) Thm. 5.1, Cor. 5.2 (audited) |

No import is used outside its audited scope.

## 2. Case (a): pair balance with `gcd(p,w) > 1`

### 2.1 The divisibility strengthening

**Theorem 2.1 (proved here).** Let `S = C^m W` be pair-balanced as in
Sec. 1.1. Then for every `0 <= t <= L-1` and every letter pair `(a,b)`:

1. `p' | M_t(C)(a,b)` (where `p' = p/g`);
2. `M_t(S)(a,b) = h' * (M_t(C)(a,b)/p')`;
3. the support of `M_t(C)` at lag `t` has at most `g` positive entries;
4. at `t = 0`, `count_C(a) = p' k_a` and `count_W(a) = w' k_a` for integers
   `k_a >= 0` with `sum_a k_a = g`.

*Proof.* Balance says `p * M_t(S)(a,b) = h * M_t(C)(a,b)`, i.e.
`g p' M_t(S) = g h' M_t(C)`, so `p' M_t(S)(a,b) = h' M_t(C)(a,b)`.
Since `gcd(p',h') = 1`, `p' | M_t(C)(a,b)`, giving (1), and then
`M_t(S)(a,b) = h' M_t(C)(a,b)/p'`, giving (2). Each positive entry of
`M_t(C)` is at least `p'` and the entries sum to `p = g p'`, giving (3).
At `t = 0`, `M_0(C)(a,a) = count_C(a)`; write `count_C(a) = p' k_a`.
Also `count_S(a) = m count_C(a) + count_W(a)` and (2) at `t = 0` gives
`count_S(a) = h' k_a`, so `count_W(a) = h' k_a - m p' k_a = w' k_a`.
Summing `count_C(a) = p` over `a` gives `sum k_a = g`. `[]`

This strengthens Theorem 5.1 of the multi-cycle note (which used only
`t = 1` and the case `g = 1`) to every lag and every `g`. In particular
if `p' = 1` (i.e. `p | w`) the divisibility is vacuous, and the content
is the exact proportionality (2).

### 2.2 The subgroup-invariance route is obstructed

A tempting descent (suggested in the multi-cycle audit's recommended next
packet) is: pick a prime `q | p'`; divisibility says every letter set
`A_a = {x in Z_p : C_x = a}` has all lag counts
`#{x in A_a : x+t in A_a} = M_t(C)(a,a)` divisible by `q` (for `t < L`);
conclude `A_a` is invariant under the shift by `p/q`, i.e. `C` has period
`p/q`, contradicting primitivity. The first step does **not** imply the
conclusion, even with all lags and all cross pairs:

**Proposition 2.2 (proved here from the verified finite check).** The
binary word of length 14 with `1`-set `{0,1,2,3,6,7}` (mask 207) is
primitive, every lag pair count `M_t(a,b)` is even for all `t` and all
`(a,b)`, yet the word is not invariant under the shift by `7 = 14/2`.
Exhaustively, 352 subsets of `Z_14` have all-even lag pair counts and
only 128 are invariant under `+7`.

*Proof.* Verifier [C] checks the word, its even pair counts at every lag,
non-invariance (`w_1 != w_8`), primitivity, and the exhaustive counts
352 vs 128. `[]`

So prime-divisor descent from divisibility alone cannot force a period.
Any nonexistence proof must use more than Theorem 2.1 — for instance the
singleton-fibre condition itself, as in Sec. 2.3 for the template class.

### 2.3 The template class: pair balance excludes singleton fibre

Fix a **base letter** `A` (one of the four DNA letters; the other three
are **markers**). A circular word `X` is an **A-template** if the circular
distances between consecutive markers are all `>= L` (equivalently every
`A`-run between markers has length `>= L-1`; if `X` has at most one marker
the single gap is `|X|`).

**Lemma 2.3 (proved here).** Let `S, C` both be A-templates, `C` primitive
of length `p >= L`, `S` of length `h`. Then `S` is pair-balanced against
`C` at all lags `t < L` **iff** marker type densities agree:
`count_S(v)/h = count_C(v)/p` for every marker letter `v != A`
(hence also for `A`, by complementation).

*Proof.* Let `t >= 1`. If `x+t` is a marker `v`, then `x` is not a marker
(the previous marker is at distance `>= L > t` behind `x+t`), so `x = A`;
thus `M_t(X)(A,v) = count_X(v)` for `X in {S,C}`, and similarly
`M_t(X)(v,A) = count_X(v)`, while `M_t(X)(u,v) = 0` for markers `u,v`
(two markers at distance `t < L` do not occur). The remaining entry is
`M_t(X)(A,A) = |X| - 2 * (total marker count)`. At `t = 0` the counts are
the letter counts. Hence all normalized entries at all `t < L` agree iff
the marker densities agree. `[]`

**Lemma 2.4 (flower graph; proved here).** Let `S` be an A-template with
`r >= 1` markers, of types `U_1, ..., U_r` (not necessarily distinct),
and `A`-run lengths `ell_1, ..., ell_r >= L-1` (run `j` precedes marker
`j`). Let `v = A^{L-1}` and `Lambda = sum_j (ell_j - (L-1)) >= 0`. In the
spectrum multigraph of `S` (vertices `(L-1)`-mers, edges length-`L`
windows with multiplicity):

1. the vertices are `v` and the one-marker mers
   `A^i U A^{L-2-i}` (`0 <= i <= L-2`, `U` a marker letter occurring);
2. the edges are `Lambda` loops `A^L` at `v` and, per marker `j`, one
   **excursion** labelled `U_j`:
   `v -> A^{L-2}U_j -> ... -> U_j A^{L-2} -> v` of `L` edges
   (excursions of the same type are parallel identical edge sequences);
3. Euler circuits correspond bijectively to cyclic arrangements of the
   loops among the `r` excursions: a circuit is determined by the cyclic
   sequence of pairs `(a_j, U_j)` where `a_j >= 0` loops precede excursion
   `j`, `sum a_j = Lambda`; the word's `j`-th `A`-run has length
   `L-1 + a_j`, and its marker types in cyclic order are the excursion
   labels in order.

*Proof.* Windows of `S` contain at most one marker (span `L-1 < L <=` gap),
so every window is `A^L` or has exactly one marker at some offset; this
gives (1)-(2). The all-`A` windows starting in run `j` number
`ell_j - L + 1 >= 0` (starts whose length-`L` window lies inside the
run; zero when `ell_j = L-1`), totalling `Lambda`; the excursion edges
for marker `j` are the `L` windows containing it. Intermediate excursion
vertices have a unique outgoing edge type (the next letter is `A`: the
following letter is at distance `<= L-1` from the marker in the vertex,
before the next marker), so an Euler circuit entering an excursion at
`v` must complete it and return to `v`; loops stay at `v`. Hence
circuits are exactly the stated arrangements, and the run-length
reading is the letter count between consecutive markers. `[]`

**Theorem 2.5 (template obstruction; proved here).** Let `L >= 2`,
`C` primitive of length `p >= L`, `S = C^m W` circular with `m >= 1`,
`W` nonempty (so `h > p`), `S` primitive, `S` pair-balanced against `C`,
and both `S` and `C` A-templates for the same base letter `A`. Then `S`
does **not** have singleton fibre.

*Proof.* Neither word is marker-free (`C = A^p` has period 1; `S = A^h`
is imprimitive). Let `k >= 1` be the marker count of `C` and `r` that of
`S`. By Lemma 2.3 marker densities agree, so `r/h = k/p`, i.e.
`h = r p/k` and `r > k` (since `h > p`).

Let `k_v, r_v` be the counts of marker type `v` in `C` and `S`.
Density equality (Lemma 2.3) gives `r_v = h k_v/p = (r/k) k_v` for every
`v`. In particular every type present in `S` is present in `C`, and if
`k_v >= 1` then `r_v = (r/k) k_v > k_v >= 1` (since `r/k = h/p > 1`), so
`r_v >= 2`.

By Lemma 2.4 the spectrum graph is a flower at `v = A^{L-1}`: loops
`Lambda` in total and excursions labelled by marker type, and Euler
circuits are cyclic arrangements of labelled excursions with loop
distributions. The `A`-run lengths of a
word in the fibre are `L-1+a_j` for its loop distribution `(a_j)`, and
its marker types in cyclic order are the excursion labels. Average run
length in `S` is `h/r - 1 = p/k - 1` (density), so

```
Lambda = sum_j (ell_j - (L-1)) = r (p/k - L).
```

The `C`-runs are `k` lengths `>= L-1` summing to `p-k`, so `p >= kL`
and `p - kL` is a nonnegative integer; `Lambda = (r/k)(p-kL)`.

*Case `Lambda >= 2`.* The arrangements with loop distributions
`(Lambda,0,...,0)` and `(Lambda-1,1,0,...,0)` (same excursion order)
give two words in the fibre whose largest `A`-run lengths are
`L-1+Lambda` and `L-2+Lambda` respectively. Run-length multisets are
rotation invariants, so the words are distinct rotation classes with
the same spectrum: fibre `>= 2`.

*Case `Lambda = 1`.* Then `p-kL = k/r in (0,1)` (since `r > k`), not an
integer: impossible.

*Case `Lambda = 0`.* Then `p = kL`, every run in `C` and `S` has length
exactly `L-1`, and there are no loops. Words in the fibre are exactly
the cyclic arrangements of the marker-type excursions. If only one
marker type occurs in `S`, then `S = (A^{L-1}U)^r` with `r >= 2`
(imprimitive, since `r > k >= 1`), contradicting primitivity. If at
least two types occur, each occurring type has `r_v >= 2` (shown above).
Arrange the types grouped (all `a`'s, then all `b`'s, ...): at a group
boundary the cyclic type sequence contains atoms `a a b b` (last two
`a`-excursions, first two `b`-excursions, using `r_a, r_b >= 2`).
Swapping the middle two excursions gives the cyclic sequence
`... a b a b ...`, whose number of cyclically adjacent `(a,a)` pairs is
exactly one fewer (segment adjacencies `aa,ab,bb` become `ab,ba,ab`;
all other adjacencies unchanged). Cyclic adjacency multisets are
rotation invariants, so this is a different word with the same
spectrum: fibre `>= 2`.

In all cases `S` has a second fibre element. `[]`

Remarks. (i) Simplicity of the cycle `C` is not used; the hypotheses are
exactly template + balance + primitivity + `h > p`. (ii) The conclusion
fails without `h > p`: with `r = k` the word `S = C` itself is its own
fibre element and `Lambda = 1` arrangements can be rotation-unique.
(iii) The theorem is scoped to the template class; Sec. 2.5 counts how
many census words it covers.

### 2.4 An explicit pair-balanced word at `L = 400` (not singleton)

Let `X = A^400 T` (length 401), `C = X rot_1(X)`, `W = rot_1(X)`,
`S = C W` (circular), `m = 1`. Then `p = 802`, `w = 401`, `h = 1203`,
`gcd(p,w) = 401`, `p' = 2`. Marker (`T`) gaps in `C` are 400 and 402,
in `S` are 402, 400, 401, so both are A-templates for `L = 400`; marker
density is `1/401` in both (`T` counts 2/802 and 3/1203), so by
Lemma 2.3 `S` is pair-balanced at every lag `t < 400`. Here
`Lambda = (401-399)+(399-399)+(400-399) = 3 >= 2`, so Theorem 2.5
applies: fibre `>= 2`. Explicitly, `(A^400 T)^3` has the same
length-400 spectrum (verifier [D]: all-A window count 3 and each
`T`-offset window count 3 in both words) and is 401-periodic while `S`
is not. **Pair-balanced words exist at `L = 400`, but this one is not
in `C_506`.** The same formulas give a family for every `L >= 2`
(`X = A^L T`, `C = X rot_1(X)`, `W = rot_1(X)`).

### 2.5 Extended census (finite evidence)

Verifier [E] reruns the census of [x7-multi-506.md](x7-multi-506.md)
Sec. 5.3 (binary ring words `S = C^m W`, `3 <= L <= 6`, `L <= p <= 10`,
`1 <= |W| <= 4`, `1 <= m <= 3`, `S` primitive; 697690 `(C,W,m)` tuples,
148058 distinct `S`) and
adds (i) the divisibility/support checks of Theorem 2.1 on every
pair-balanced word, (ii) the template classification, and (iii) a
singleton-fibre check. For (iii): fix `v0` = first `(L-1)`-mer of `S`;
linear Euler circuits starting at `v0` are counted with a cap of
`outdeg(v0)+1`. Since `S` is primitive, its own rotation class
contributes exactly `outdeg(v0)` distinct starting circuits, so the
capped count exceeds `outdeg(v0)` iff the fibre has a second element.

Results: 216 pair-balanced words, **all at `L = 3`** (none at
`L = 4,5,6` in this range), with `(p,w)` distribution
`(4,4): 36`, `(8,4): 180`, all with `gcd = 4`. **None has singleton
fibre.** Of the 216, **156 are template** (some letter is an isolated
marker in both `C` and `S` with gaps `>= L`): Theorem 2.5 explains
their non-singularity. The remaining **60 are not template**; their
non-singularity is finite evidence only (capped DFS), and whether a
non-template pair-balanced singleton truth exists at any `L` (in
particular at `L >= 400`) is **open**. No instance in `C_506` is
exhibited here, and no arm for case (a) is needed or claimed.

## 3. The extended branch with the strengthened arm (case (b) setup)

The branch is `out_7^{(Q)}` with the fine methods appended in the order
of [x7-multi-506.md](x7-multi-506.md) Sec. 1.3 (singleton, large-gap,
`(B)`/`(C_Q)`, span-`p`, strip, general single-cycle, multi-cycle), and
now one further method, **strengthened single-cycle**, appended last
before abstain. It reuses the general arm's pattern counters
(`d_{H-}(P)`, `e_P`, `N_P`, computed in `O(sL)`), the same training
guards, and the same certification groups. Constants `C_eff`,
`C_{0,7}^{eff} = 52500 C_eff`, `c_eff = 105000 C_eff` are unchanged:
the arm adds no selector call, so `k` and the factor `125` are
unchanged, and Theorem 2.5 of the residual note (scheduling at
`Q <= 1021`, final `C = 2^4149`) applies verbatim (verifier [A]
recomputes the boundary). Conditional on the training block and on
`E`, the first firing method is deterministic, so the soundness budget
is `Pr[E^c] + 2^{-u-4} <= 2^{-u-7} + 2^{-u-4} < 2^-u`; no union bound
over methods is taken.

Work: the new guard is `O(1)` exact-rational arithmetic per pattern
(the pattern counters are already computed), selection `O(gU)`,
statistic `O(L)` per certification read. Total `O(nL)` on the passing
path (`s, U <= n`, `gU = O(n)` by the imported fine-assembly guard);
off the passing path the imported saturated guards abstain within the
imported `O(nL)` accounting. Exact rationals have denominators dividing
fixed powers of 56 times powers of 4 times group sizes, as in the
imported accounting. The estimator remains blind to `h` and `B`.

## 4. Case (b): a strengthened single-cycle threshold

### 4.1 The variance improvement

**Lemma 4.1 (proved here).** For every truth, pattern of degree `r`
and span `b` with `q = L-b >= 1`,

```
Var(Z_P) <= r^2 alpha^{2r}/q + 1/4.
```

In particular `Var_P <= 4 alpha^4 + 1/4 = 12732017/2458624 < 5.18` for
`r <= 2`, and for letters `Var_P <= alpha^2/L + 1/4`.

*Proof.* Condition on the clean window `W`. As in the audited proof of
Lemma 3.1 of [x7-tail-506.md](x7-tail-506.md),
`Var(Z_P | W) <= r^2 alpha^{2r}/q` (at most `r^2` overlapping placement
indices per index, Cauchy-Schwarz, conditional independence of
non-overlapping summands). The conditional mean `E[Z_P | W]` is the
average over placements of clean-window match indicators, hence lies
in `[0,1]`; for any `[0,1]`-valued variable `X`,
`Var(X) = E[X^2] - E[X]^2 <= E[X] - E[X]^2 <= 1/4`
since `X^2 <= X` pointwise. Total variance adds the two terms. This
replaces the `+1` in the audited lemma by `+1/4`. `[]`

Write `Var_P^{new} = r^2 alpha^{2r}/q + 1/4` (exact `Fraction`).

### 4.2 The strengthened arm

Assume the training difference graph is a single cycle `C` of length
`p` (guard (G1) of the tail note: `J = 1` and every eligible
`H = H_- mod p`), so candidate means satisfy, for a searched
letter/pair pattern `P`,

```
mu_H - mu_{H+p} = N_P / (H(H+p)),   N_P = |p d_{H-} - e_P H_-| >= 0,
```

with `N_P` the exact integer of the tail note (Sec. 3.1 there; on `E`
it equals `|p d_h(P) - e_P h|`). The **strengthened arm** fires only if
(G1) holds, `N_P > 0` for the selected pattern, and

```
(G3new)   m * N_P^2 >= 60 * Var_P^{new} * U^4      (exact).
```

Per group the output is the eligible `H` minimizing
`|d_H(P)/H - zbar|` (exact comparisons); majority over the `g = u+4`
groups, else abstain.

**Lemma (majority bound; proved here).** If each of `g` independent
groups is wrong with probability at most `q <= 1/15`, then
`Pr[majority wrong] <= (4q(1-q))^{g/2} <= (56/225)^{g/2} <= 2^{-g}`.

*Proof.* For `X ~ Bin(g,q)` and `theta = log((1-q)/q) > 0`,
`Pr[X >= g/2] <= e^{-theta g/2} (1-q+qe^theta)^g
= (2 sqrt{q(1-q)})^g = (4q(1-q))^{g/2}` by exponential Markov.
At `q = 1/15`: `4q(1-q) = 56/225 < 1/4` (since `224 < 225`), so the
bound is `<= (1/4)^{g/2} = 2^{-g}`. `[]`

**Theorem 4.2 ((P-sound); proved here).** The extended branch of Sec. 3
(including the strengthened arm) is `(P-sound)` at the unchanged
`52500 C_eff` scale: for every fixed `Q`, `L >= 2`, `B >= L`,
`S in C_506` with `|S| <= B`, `u >= 3`, `n >= C_{0,7}^{eff} N*`, the
probability of a wrong tag-0 emission is at most `2^-u`.

*Proof.* Previously present methods are sound by the audited assembly.
For the new arm: off `E` charge `2^{-u-7}`. On `E`, if the guards fail
it abstains. Suppose (G1), (G3new) pass for `P`. Adjacent candidate
means differ by `N_P/(H(H+p)) >= N_P/U^2`, so a group output is wrong
only if `|zbar - d_h/h| >= N_P/(2U^2)`. Chebyshev with Lemma 4.1 and
(G3new) gives per-group failure
`<= Var_P^{new} * 4U^4/(m N_P^2) <= 1/15`. The Lemma (majority bound)
gives majority failure `<= 2^{-g} = 2^{-u-4}` with `g = u+4`. Total
`< 2^-u`. No truth property beyond `h` eligible on `E` is used. `[]`

**Theorem 4.3 ((P-complete); proved here).** Let `S in R3`, `L >= 400`,
`D <= n/4` at `n >= N_7(B,L,u)`, `B >= |S|`, `u >= 3`. Suppose `S` has
a unique heavy cycle (of length `p`) — the same proof covers any truth
with a single varying cycle, as recorded in the tail audit — and some
searched letter/pair pattern `P` satisfies the pure threshold

```
N_P(S)^2 >= 560 Var_P^{new} L / C',   Var_P^{new} = r^2 alpha^{2r}/q + 1/4.
```

Then the extended branch returns a rotation of `S` with probability
at least `1 - 2^-u`.

*Proof.* Identical to Theorem 3.4 of the tail note with Lemma 4.1
replacing Lemma 3.1 there and (G3new) replacing (G3): on `E` the chain
contains `h`; if singleton, done; otherwise (G1) passes with the true
`p` and training numerator `N_P(S)`. Absorption (imported) gives
`m >= 3 C_eff U^4/(28L)`, so per-group failure is at most
`Var_P^{new} * 4U^4/(m N_P^2) <= Var_P^{new} * 112 L/(3 C_eff N_P^2)
<= 1/15` by the pure threshold, since
`112/(3*560) = 1/15` and `C' <= C_eff`. The majority Lemma gives failure
`<= 2^{-u-4}`; Euler spelling of `c_h` is a rotation of `S` by
singleton fibre. Total `< 2^-u`. `[]`

**Corollary 4.4 (exact cutoffs; proved here + verified finite).**
The uniform threshold `560 (4 alpha^4 + 1/4) L/C'` is `< 1` exactly
for `L <= 431969`. For a **letter** pattern the threshold
`560 (alpha^2 + L/4)/C'` is `< 1` exactly for `L <= 8947844`; for
pairs with `t <= L/2` (`Var <= 8 alpha^4/L + 1/4`) the cutoff is
`L <= 8947809`. Hence at those `L` any nonzero numerator (`N_P >= 1`)
for such a pattern already suffices. (Compare the old uniform cutoff
`L <= 87381` at threshold `14336 L/C'`; the new uniform coefficient
`560*Vmax = 63660085/21952 ≈ 2900` is smaller by the exact factor
`14336/(560 Vmax)`, verifier [A].)

*Proof.* Exact `Fraction` inequalities in verifier [A]: the general
coefficient is `560*Vmax = 63660085/21952`, with
`63660085*431969 < 21952*C' < 63660085*431970` (both sides checked);
the letter and pair bounds are
`L < C'/140 - 4 alpha^2` and `L < C'/140 - 32 alpha^4` respectively
(from `560(alpha^2 + L/4) < C'` and the analogue), with the maxima
`8947844`, `8947809` and both-side inequalities checked exactly. `[]`

So case (b) is closed for `J = 1` truths possessing a letter pattern
with `N_P >= 1` at every `L <= 8947844` — far beyond the old
`87381` — and for any searched pattern with `N_P >= 1` up to
`L <= 431969`. What remains at larger `L` is a truth all of whose
searched numerators satisfy `0 <= N_P^2 < 560 Var_P^{new} L/C'`
with at least one `N_P >= 1` (if all are `0` it is pair-balanced,
Sec. 2). No such truth is exhibited here.

### 4.3 Two further routes tried, and their exact obstructions

**Proposition 4.5 (majority shape; proved here).** Consider any decoder
that takes a majority over `g = u+4` independent groups, each wrong
with probability exactly `q in (0, 1/2)` (the same `q` for every group
and every `u`). If `4q(1-q) > 1/4`, i.e. `q > (2-sqrt(3))/4`, then for
all sufficiently large `u` the majority failure probability exceeds
`2^{-u-4} = 2^{-g}`. Hence no such decoder with a constant per-group
failure above `(2-sqrt(3))/4` meets the budget uniformly in `u`; the
threshold `q <= 1/15 < (2-sqrt(3))/4` used in Sec. 4.2 is essentially
tight for this decoder shape.

*Proof.* Let `k0 = ceil(g/2)`. Majority failure is at least the single
central term `C(g,k0) q^{k0} (1-q)^{g-k0}`. The largest binomial
coefficient satisfies `C(g,k0) >= 2^g/(g+1)`. Writing
`q^{k0}(1-q)^{g-k0} = (q(1-q))^{g/2} (q/(1-q))^{k0-g/2}` with
`0 <= k0-g/2 <= 1/2` and `q/(1-q) < 1` gives the factor
`>= (q/(1-q))^{1/2}`. Hence

```
Pr[maj wrong] >= 2^{-g} * (4q(1-q))^{g/2} * sqrt(q/(1-q)) / (g+1).
```

If `4q(1-q) > 1/4` then `(4q(1-q))^{g/2}` grows exponentially in `g`
while `sqrt(q/(1-q))/(g+1)` decays polynomially, so the ratio to
`2^{-g}` tends to infinity and exceeds 1 for large `g`. `[]`

Scope: this obstructs the majority-of-`(u+4)`-groups shape with
constant `q` above the threshold. It does **not** prove that a
sub-threshold truth's actual per-group failure `q` is above threshold
(Chebyshev gives an upper bound on `q`, not a lower bound).

**Proposition 4.6 (joint patterns under the triangle bound; proved
here).** Let `P_1,...,P_P` be searched patterns with adjacent-lap mean
gaps `Delta_i = s_i N_i/(H(H+p))` (`s_i = ±1`) and variances
`Var_i`. Form the scalar statistic `Z = sum_i w_i Z_{P_i}` with
training weights `w_i = s_i/sqrt{Var_i}`, so the total adjacent gap is
`Delta = (sum_i a_i)/(H(H+p))` with `a_i = N_i/sqrt{Var_i} >= 0`. If
its variance is certified only by the triangle bound
`Var(Z) <= (sum_i |w_i| sqrt{Var_i})^2 = P^2`, then the Chebyshev
certificate `Var(Z)/(m (Delta/2)^2) <= 1/15`, i.e.
`m Delta^2 >= 60 Var(Z)`, can hold only if

```
m * sum_i a_i^2 >= 60 P (H(H+p))^2,
```

i.e. the average `a_i^2 = N_i^2/Var_i` over the used patterns must
meet the single-pattern threshold `60 (H(H+p))^2/m` (whose uniform
sufficient form is the guard `m N^2 >= 60 Var U^4`). So this variance
bound buys nothing over a single pattern.

*Proof.* The certificate with the triangle bound requires
`m (sum_i a_i)^2 >= 60 P^2 (H(H+p))^2`. By Cauchy-Schwarz
`(sum_i a_i)^2 <= P sum_i a_i^2`, hence
`m P sum_i a_i^2 >= m (sum_i a_i)^2 >= 60 P^2 (H(H+p))^2`, and
dividing by `P` gives the claim. `[]`

Scope: the obstruction is for certifying the joint statistic through
the triangle (norm-sum) variance bound. A sharper covariance bound
(training-computed exact covariances of the pattern vector over
eligible spectra) is not developed here: computing it for all
eligible spectra costs more than the imported `O(nL)` pattern search
in the worst case, and no completeness theorem for it is proved.
Case (b) beyond Corollary 4.4 therefore remains **open**.

## 5. Case (c): the sparse coarse stage

Part (iv) is `not-(D)` with the runtime guard `D > n/4` (Sec. 5 of
[x7-tail-506.md](x7-tail-506.md)): on `R3`, `not-(D)` iff
`h^4 < L 4^L`, and at scale `n >= N_7` the guard failure forces
`h^4 < 4DL/(C_eff u)`. The dense stage (all `D = 4^L` word frequencies
by tensor inversion, `Theta(LD)` work) is unaffordable there since
`LD > nL`. We prove an exact cost obstruction for the direct sparse
replacement (per-candidate inversion summed over reads); a
`k`-mer sketch replacement is runtime-feasible but its statistics are
not proved here.

**Proposition 5.1 (direct sparse inversion cost; proved here modulo
the verified finite checks).** Consider the sparse coarse stage that
maintains the set `Cobs` of distinct observed noisy length-`L` windows
in the training block and computes each candidate frequency
`z_s = (1/n1) sum_{reads Y} prod_{i=1}^L M(s_i, Y_i)` by summing over
all `n1` training reads for every `s in Cobs`. On the ring family
`S = B^m W` with `B = A^{p-1}C`, `p = floor(L/2)+1`, `W = G^{L-1}`,
`m = m_K` least with `h = mp + L - 1 >= K` (`L >= 400`), at
`n >= N_7(h,L,3)` with `B = h`, `u = 3`, the cost is
`>= (2L-1) * n1 * L` elementary factor operations with probability at
least `99/100` over the reads. Since `n1 >= n/3` (imported training
split), the cost divided by `nL` is at least `(2L-1)/3`, unbounded in
`L`: this implementation is not `O(nL)` uniformly in `L`.

*Proof.* (i) *Distinct windows.* By the ring window partition (as in
[x7-q3-506.md](x7-q3-506.md) Sec. 7.5-7.6, audited import): the `p`
windows of `B^infty` are distinct (a length-`L` window is determined
by the offset of its first `C`, which lies in `[0,p)`), contain no
`G`, and occur `m - occ[s] >= m-2 >= 2` times each (`occ[s] <= 2`
since `p > (L-1)/2` bounds residues in the last `L-1` block positions,
and `m >= 11`: indeed `V > 21/20` and Bernoulli give
`V^{L/2} >= (21/20)^{200} >= 1 + 200/20 = 11` for `L >= 400`, so
`K >= 11L` and `m = ceil((K-L+1)/p) >= (10L+1)/L > 10` since
`p <= L`; at `L = 400` the verifier checks `m_K = 81374`). The
`w+L-1 = 2L-2` junction windows all contain `G` (starts in the last
`L-1` positions of a `B` block or in `W`), are distinct (trailing
`G`-count `L-d` distinguishes the `B`-side starts, leading `G`-count
distinguishes the `W`-side starts, and the two families differ in
first letter), disjoint from the `B` windows, and occur once. Total
distinct clean windows: `p + 2L - 2 >= 2L - 1`. By the ring lemma
(imported) `S` has singleton fibre, and a count-one window gives
primitivity by the audited RA6 argument. Write `T = L V^{L/2}`; then
`K <= T+1`, `V^{L/2} >= 11` gives `L <= T/11` and `T >= 4400`, so
`h < K + p <= T + 1 + L/2 + 1 <= 1.05 T` and
`h^4 <= 1.05^4 L^4 V^{2L} <= 1.22 L^4 V^{2L} < L 4^L` because
`(4/V^2)^L > (359/100)^L > 12 C' L^3 >= 1.22 L^3` (the audited tail
Theorem 5.1 inequalities). Hence `S in R3` (also `h < 2K < K4`) with
`not-(D)`, and at `u = 3`, `n0 = ceil(C' h^4 3/L) < 4D`: indeed
`n0 <= 3.66 C' L^3 V^{2L} + 1 <= 4.66 C' L^3 V^{2L} < 48 C' L^3 V^{2L}
< 4 * 4^L = 4D`, using `4^L > 12 C' L^3 V^{2L}` from the same display
and `1 <= C' L^3 V^{2L}`; checked exactly at `L = 400` in verifier [F].

(ii) *Each clean window is observed exactly.* A fixed clean window
`w*` with count `c >= 1` in `S` satisfies, per read,
`Pr[Y = w*] >= (c/h)(19/20)^L >= (19/20)^L/h` (choose a clean start
giving `w*` and no substitutions; other contributions are
nonnegative). With `n >= C' h^4 * 3/L` (from `n >= N_7`, `C_eff >= C'`,
`B >= h`, `u = 3`, dropping the ceiling),

```
n * Pr[Y = w*] >= 3 C' h^3 (19/20)^L / L >= 3 C' L^2 sigma^L,
sigma = V^{3/2} * 19/20,  sigma^2 = V^3 (19/20)^2 =: rho > 1
```

(verifier [F]: `rho > 1` exactly; `h >= K >= L V^{L/2}`).
Now `sigma^L >= rho^{(L-1)/2}` and `L rho^{(L-1)/2}` is increasing in
`L` (ratio `((L+1)/L) sqrt(rho) > 1`), with base
`3 C' * 400 * rho^199 > 900` (verifier [F], exact). Hence
`n Pr[Y=w*] >= 900 L` for all `L >= 400`. The reads that form `Cobs`
are the `n1` training reads, and `n1 >= n/3` (imported training split),
so `n1 Pr[Y=w*] >= 300 L`. By
`(1-p)^{n1} <= e^{-n1 p} <= 1/(n1 p)` and a union bound over the at most
`3L` distinct windows, all clean windows appear among the training reads
with probability `>= 1 - 3L/(300L) = 99/100`. On that event
`|Cobs| >= 2L-1`.

(iii) *Cost.* Each of the `|Cobs|` candidates requires `n1` sums of
`L` nonzero exact-rational factors (`M` entries are `59/56` or
`-1/56`, never `0`), i.e. `>= L` elementary operations per
(candidate, read) pair: total `>= |Cobs| * n1 * L >= (2L-1) n1 L` on
the event. With `n1 >= n/3` the ratio to `nL` is `>= (2L-1)/3`. `[]`

Scope: the obstruction is for the stated direct-summation
implementation (and, separately, for the dense transform, whose
`Theta(LD)` cost exceeds `nL` exactly in the part-(iv) range). It is
not a lower bound for sparse stages in general. The `L = 400` instance
checks are at the `C'` scale `n0` of (i), i.e. at a fixed `Q` with
`C_eff = C'` (e.g. `Q <= 2`); for a general fixed `Q` the part-(iv)
range `N_7 <= n < 4D` is nonempty only for `L` above a `Q`-dependent
threshold (at `Q = 1021`, `N_7 > 4^L` already at `L = 400`,
verifier [F]). In particular a
fixed-`k` sketch (`k = 9`: table of `4^9` counters, allocated only
after a runtime guard that passes only when `n` is at the passing
scale, where `n >> 4^9`) is runtime-feasible inside `O(nL)`, but no
eligible-list theory in the `k`-spectrum replacing the dense
`L`-window stage is proved here. Case (c) remains **open**.

## 6. Verifier

`python3 docs/research/verify_506_x7_balance.py` (all checks pass)
checks: `[A]` the case-(b) constants from definitions
(`C'`, `alpha`, `Vmax = 12732017/2458624`, the threshold
coefficient `560*Vmax = 63660085/21952`, the three exact cutoffs
`431969 / 8947844 / 8947809` on both sides, the `56/225 < 1/4`
majority fraction, the guard algebra, and unchanged scheduling with
exact `Qmax = 1021`); `[B]` the divisibility and support conclusions
of Theorem 2.1 on every pair-balanced census word; `[C]` the
length-14 obstruction word (all-even lag counts, non-invariance under
`+7`, primitivity, exhaustive 352 vs 128); `[D]` the `L = 400`
template word (pair balance at all 400 lags, template gaps, spectrum
equality with `(A^400 T)^3`, distinctness by 401-periodicity);
`[E]` the census (697690 checked, 216 found, all at `L = 3`,
`(p,w)` distribution, 156 template / 60 non-template, 0 singleton by
capped Euler-circuit count); `[F]` the case-(c) ingredients
(`rho > 1`, the `L = 400` base bound, `K(400)`, `m_K`, `h`, `R3`,
`not-(D)`, `D > n0`, 201 + 798 = 999 distinct windows by brute local
enumeration, heavy counts `>= 2`, and
`n0 p_w > 100 * 999`).

## Ledger

**Question.** At exactly `epsilon = 1/20` (scope lock; estimator knows
neither `h` nor `B`; `N_A <= C N*` uniformly; worst-case `O(nL)`),
close or obstruct the audited residual of leaf O1 parts (iii)/(iv)
after merge 156: (a) pair-balanced `J = 1`, `p >= L` truths with
`gcd > 1` at `L >= 400` — prove none in `C_506` or exhibit one with an
`O(nL)` arm; (b) sub-threshold nonzero-numerator truths at
`L > 87381`; (c) `not-(D)` with `D > n/4`.

**Result.** (a) Divisibility strengthened to all lags
(`p' | M_t(C)`, support `<= g`, Theorem 2.1). The period-descent route
is obstructed by an explicit length-14 word (Proposition 2.2). In the
template class (isolated markers in both `C` and `S`) pair balance +
primitivity + `h > p` provably excludes singleton fibre at every
`L >= 2` (Theorem 2.5, flower-graph loop/excursion analysis). An
explicit pair-balanced word at `L = 400` is given (Sec. 2.4) with an
explicit second fibre element. Census extended: 216 words, 0
singleton, 156 template (covered by Theorem 2.5), 60 non-template.
General non-template existence at `L >= 400` remains **OPEN**; no
`C_506` instance and no arm is claimed. (b) A strengthened
single-cycle arm is `(P-sound)` at the unchanged scale and
`(P-complete)` at the pure threshold `560 Var_P^{new} L/C'` with
`Var_P^{new} = r^2 alpha^{2r}/q + 1/4` (Theorems 4.2-4.3): any nonzero
letter numerator suffices up to `L <= 8947844`, any searched pattern
up to `L <= 431969` (Corollary 4.4). Majority-shape and
triangle-bound joint-pattern routes are obstructed exactly as scoped
(Propositions 4.5-4.6); sub-threshold truths beyond the cutoffs remain
**OPEN**. (c) Direct sparse per-candidate inversion is obstructed
(Proposition 5.1: cost `>= (2L-1)n1L` with probability `>= 99/100` on
the ring family in the part-(iv) range); the sparse coarse stage
remains **OPEN** (fixed-`k` sketch runtime-feasible, statistics not
proved). No new selector call: tag 0, `Q <= 1021`, `C = 2^4149`
unchanged. O1 stays **OPEN**.

**Epistemic class.** New analytical proofs (Theorems 2.1, 2.5,
Lemmas 2.3-2.4, 4.1 and the majority Lemma, Theorems 4.2-4.3,
Propositions 4.5-4.6, 5.1) modulo the audited imports; exact finite
computations (verifier [A]-[F]); finite census as evidence only;
explicitly scoped obstructions and open cases. Not an audit, not a
Lean result.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; Definition P/V as in the imports; design `s = 4`,
`G = 10^9` unchanged; fixed `Q` with scheduling at `Q <= 1021` as
audited.

**Evidence.** Proofs in Secs. 2-5; `verify_506_x7_balance.py` (exact
integers and `Fraction`s), all checks passing at the time of writing.

**Failed approaches.** Period-`p/q` descent from prime divisibility
(refuted by the length-14 word, Proposition 2.2 — the descent cannot
proceed from Theorem 2.1 alone). Exhibiting a `C_506` pair-balanced
instance at `L >= 400` (the template families provably have fibre
`>= 2`; the census finds no singleton). Joint-pattern aggregation
under the triangle variance bound (Proposition 4.6: no gain over the
average single-pattern threshold). Majority amplification past
`q* = (2-sqrt(3))/4` with `u+4` groups (Proposition 4.5). Direct
sparse per-candidate inversion for part (iv) (Proposition 5.1:
`Theta(|Cobs| n L)` with `|Cobs| >= 2L-1` w.h.p. on the ring family).
Routes already ruled out in the audited notes (annihilating
degree-`<=2` search, span-`p` at `p >= L`, count-one pinning,
deterministic-`z` interface) are cited, not repeated.

**Recommended next packet.** Independent audit of this note. Then
either (a) a non-template singleton-fibre pair-balanced instance at
mechanism scale (`L < 400`, DNA alphabet, ring form) or a proof that
singleton fibre + pair balance is impossible beyond the template
class (e.g. flower analysis at the most frequent `(L-1)`-mer);
(b) sub-threshold truths at `L > 8947844`: explicit construction
(near-balanced letter counts with `N_P` minimal) or a
training-computed exact-covariance joint-pattern arm with an `O(nL)`
variance computation; (c) a `k`-mer sketch coarse stage for
`D > n/4` with a proved eligible-list theory in the `k`-spectrum.

**Branch and commit.**
`research/506-s50-x7bal-20261213`, based on `origin/optimal-noisy` at
`17617c73` (merge 156); this note and `verify_506_x7_balance.py` are
committed on it (signed).
