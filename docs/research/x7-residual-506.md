# Decoding the residue of `X7'` on `R3`: a span-`p` arm, the explicit `(D)` guard, and exact obstructions (#506, milestone 2, leaf O1)

Status: **research note, new proofs here modulo the audited imports named
below; independently audited in
[x7-residual-audit-506.md](x7-residual-audit-506.md) (PASS with repairs
R1-R10, applied in this note; the repaired text is covered by the audit
verifier); no Lean; no manuscript change.**
Session 50, 2026-12-13, branch `research/506-s50-x7res-20261213`, based on
`origin/optimal-noisy` at `31549252` (plus the merged X7' packet
[x7-q3-506.md](x7-q3-506.md) / [x7-q3-audit-506.md](x7-q3-audit-506.md),
merge 142 not yet integrated). Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate. Milestone 2 is **not** claimed and no
general lower bound is proved. It addresses leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md): the residual `Res400` left inside
the home slice after every finite `Q`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; unknown-length primitive singleton-fibre truths, branching allowed,
common read length `L`, estimator knows neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`).

Companion finite check:
[`verify_506_x7_residual.py`](verify_506_x7_residual.py) (standard library
only; integers and `Fraction`s; no floating point in any decision). It
checks the finite arithmetic of Secs. 2-6; it does not check any
analytical proof.

Labels: **proved here** (argument below from the Sec. 1 imports),
**imported audited**, **verified finite** (exact bounded computation),
**open**, **refuted** (for the named method only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | A new fine-stage arm for the residual: a mismatch pattern at distance `p` | **PROVED here** (Theorems 2.3, 2.4): (P-sound) at `C_{0,7}^{eff} = 52500 C_eff` and (P-complete) at `c_eff = 105000 C_eff` on its home class, with `C' = 1252698796` and `C_eff = C'` for `Q <= 2`, tag 0, worst-case `O(nL)`, scheduled by the `c_q` route (`125 c_7' = 16441671697500000 < 2^4148` at `Q=2`) |
| 2 | Coverage of the arm | **PROVED here** (Theorem 2.4, Sec. 2.4): on `R3` with `L >= 400` and `D <= n/4` it decodes every truth whose varying heavy cycles have `lcm` at most `127L/128`. This includes the `Res400` home-slice instance of [x7-q3-506.md](x7-q3-506.md) Sec. 7.6 (`L=400`, `P={201}`) and its `not (D)` sibling of Sec. 4.3 below |
| 3 | The first dense clause of `(D)` as a home-class restriction | **PROVED here** (Theorem 4.1): on `R3` it can be replaced by the explicit guard `D <= n/4`; the training guard follows from `h >= K` and `C >= 122880`. Hence `not (D)` truths with an arm and `D <= n/4` are covered |
| 4 | The `not (D)` part | **Characterized exactly** on `R3` (`h^4 < L 4^L`), **instantiated** at `L=400` (Sec. 4.3), and split by `D <= n/4` (Sec. 4.4) |
| 5 | Obstructions | **Refuted for the named methods only** (Sec. 3): the `(C_Q)` pattern construction cannot produce a mismatch for `p > L/2`; the large-gap `(E)` argument needs a lap `p^2 >= L V^L`; pinning `h` from the count-one word needs an `L`-dependent constant; the full-window pattern has variance `4^L`; a detector with only the deterministic `z` error `u=1/(64U)` cannot resolve adjacent laps in the uniform configuration when `32U max(p,ell) <= h(h+p)` |
| 6 | What of `R3` remains | **OPEN** (Sec. 5): `p` in `(127L/128, infinity)` (in particular every `p >= L`), `not (D)` with `D > n/4`, and the `L < 400` slice |
| 7 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

## 1. Setting and imports

### 1.1 Benchmark and notation

Exactly as in [x7-q3-506.md](x7-q3-506.md) Sec. 1.1 (source facts):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`lambda = 14/15`, `C_506` the primitive circular DNA truths of length
`h >= L >= 2` with singleton own-length `L`-spectrum fibre, `n` iid
uniform-start oriented length-`L` reads, the estimator sees `n, L, delta`
and the reads, never `h` or `B`. Regimes `R0`-`R4`, `K = ceil(L
sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`, `V = 3307/3136`,
`D = 4^L`, `R3 = {K <= h < K4}`, `c_B = 1/52500`, `X5(2)`:
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`.

The spectrum graph has vertices the `(L-1)`-mers and edges the length-`L`
windows with multiplicity; a **heavy** edge has multiplicity at least
two; `P(S)` is the set of lengths of simple directed cycles of heavy
edges. `(A)-(E)` are the arms of [x7-q3-506.md](x7-q3-506.md) Sec. 2:
`(A)` `P` empty, `(B)` all periods divide some `q <= L/2`, `(C_Q)`
`|P| <= Q` and `4p+2 <= L`, `(E)` every `p^2 >= L V^L`.

### 1.2 Imports (each at its audited scope)

| Import | Statement used | Source |
|---|---|---|
| Dense coarse stage | on `(D)` and `n >= C_Q h^4 u/L`, with `U` the largest integer `C_Q U^4 u <= nL`: the support `A` is exactly the true one and `\|z_w - c(w)/h\| < u = 1/(64U)` for all `w in A`, on an event `E` of failure `<= 2^{-u-7}`; training guard `n1 >= 16384 U^2 V^L a`, `a = u+2L+8` | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Secs. 2-3 (audited), [dense-split-certificate-506.md](dense-split-certificate-506.md) |
| Monotone chain | eligible lengths `H` (with `7/8 <= H z_min <= 9/8`, total `H`, balanced) form a chain; any two eligible spectra differ by nonnegative integer laps with constant positive flow on disjoint heavy cycles; the support of the difference contains every edge that varies between eligible lengths | [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 3 (audited) |
| `X7'` at fixed `Q` | `out_7^{(Q)}` is promise-certified on `H7^Q` under tag 0 with `C_{0,7}(Q) = 52500 C_Q(Q)`, `c_7(Q) = 105000 C_Q(Q)`, worst-case `O_Q(nL)`, no shared self-check | [x7-q3-506.md](x7-q3-506.md) Secs. 2-5 (audited) |
| Selector | `X3'` with `k` branches, design `s=4`, `u = ti+4`, `G = 10^9`, final `C = 2^4149`; a branch with `125 c_q <= 2^4148` schedules unchanged | [x7-q3-506.md](x7-q3-506.md) Sec. 5.1 (audited) |

No import is used outside its audited scope. The `Q`-dependent pattern
stage of `X7'` is not used in Sec. 2; the new arm is added to the same
tag-0 branch.

## 2. A span-`p` arm for the residual

### 2.1 The annihilating pattern

Work on the event `E` of Sec. 1.2, so the support `A` and the eligible
chain are the true ones. Let `c_h` be the true spectrum and let
`C_1, ..., C_J` be the heavy cycles carrying the difference circulation
`c_{H_+} - c_{H_-}` between the extreme eligible lengths (constant
positive flow on each, monotone chain). Write

```
L0 = lcm(len C_1, ..., len C_J)      (saturated at L; L0 = 1 if J = 0)
```

and note that every edge of the difference lies on a cycle whose word is
`d`-periodic for some `d | L0`. `P(S)` is finite and `L0` divides
`lcm P(S)`.

**Definition 2.1 (the pattern).** If `L0 > 127L/128` or `L0 > L-1`, the
arm abstains. Otherwise set `p = L0`, `q = L-p` (so `q >= L/128 >= 1`),
let `T` be the circular Euler spelling of `c_{H_+}` (`H_+` the largest
eligible length, so `|T| = H_+ >= h > p`), choose `i` with
`T_i != T_{i+p mod |T|}`, and set

```
P = {(0, T_i), (p, T_{i+p})},         d = sum_w c_{H_+}(w) 1[w_0 = T_i, w_p = T_{i+p}].
```

**Lemma 2.1 (existence and constancy).** On `E`, if `L0 <= min(127L/128,
L-1)` then:
1. a mismatch `T_i != T_{i+p}` exists;
2. `d >= 1`, and `d_H = sum_w c_H(w) 1[w_0=T_i, w_p=T_{i+p}]` equals `d`
   for every eligible `H`;
3. no edge of any varying cycle matches the pattern.

*Proof.* (1) If `T` were `p`-periodic, every length-`L` window of `T`
would be `p`-periodic (`p <= L-1`). The support of `T` is `A`, the
support of `S`, so every window of `S` would be `p`-periodic, and then
`S_i = S_{i+p}` for every `i` (both positions lie in the window starting
at `i`), making `p < h` a period of `S`, contrary to primitivity.

(2) The window of `T` at `i` matches the pattern at offsets `0, p`, so
`d >= 1`. A varying cycle of length `d_0 | p` spells a `d_0`-periodic
bi-infinite word; every window `w` on it satisfies `w_0 = w_p` (both
positions exist since `p <= L-1`), while the pattern has unequal letters.
So every edge on which `c_H - c_{H'}` is supported contributes zero to
the sum, and the sum is constant in `H`. `[]`

Part (3) is the same statement.

### 2.2 The statistic

For a fresh noisy read `Y` let

```
Z(Y) = (1/q) sum_{j=0}^{q-1} M(T_i, Y_j) M(T_{i+p}, Y_{j+p}),
```

with `M(a,y) = 59/56` if `a = y` and `-1/56` otherwise, and `q = L-p`.

**Lemma 2.2 (moments).** For every truth and every read distribution,
`E[Z] = d/h` and `Var(Z) <= 16/q + d^2/q^2`.

*Proof.* The clean window starts at a uniform `s`. The product at
placement `j` has conditional expectation `1[S_{s+j}=T_i and
S_{s+j+p}=T_{i+p}]`; summing over `j` and using the `q`-fold coverage of
each occurrence gives `E[Z] = d/h` exactly as in
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 5.
The `q` summands use coordinate pairs `{j, j+p}`. Two pairs intersect
only if `j' = j` or `j' = j+p` or `j = j'+p`, so each summand overlaps at
most three others (itself and `j±p`); the pairs are pairwise disjoint
only when `p >= q`. Non-overlapping pairs are independent given the clean
window, so their covariances vanish. Each summand is a product of two
factors with absolute value at most `59/56`, hence `|X_j| <= (59/56)^2`
and `|Cov(X_j, X_j')| <= (59/56)^4` for overlapping pairs. There are at
most `3q` ordered overlapping pairs, so
`Var(Z | clean window) <= 3(59/56)^4/q <= 16/q`
(exactly `3*12117361/9834496 < 4`). Conditional on the clean window the
mean is `(1/q)` times the number of matching placements, at most `d/q`
(the placements start at distinct positions, each an occurrence of the
pattern in `S`); hence `Var(E[Z|clean window]) <= (d/q)^2` and
`Var(Z) <= 16/q + (d/q)^2`. `[]`

Work: the pattern costs `O(U)` after the Euler spelling `O(UL)`; the
statistic costs `O(q) <= O(L)` per read and the group pass `O(nL)`; no new
dense allocation.

**Remark 2.2 (choice of pattern).** Any pattern that occurs in `S` and
avoids the periodic word of every varying cycle satisfies Lemma 2.1(2)
with `d` its occurrence count in `S`. The mismatch pair at distance `p`
is the guaranteed choice (it kills every cycle whose length divides `p`);
a shorter available pattern is strictly better because `q = L-b` is
larger and `R = 2^r` smaller. For example, in the `L=18` analogue of
Sec. 6 the single letter `G` (span `0`) already avoids the `12`-periodic
word `(A^11 C)^infty` and has `d = 17` constant over every lap (verified
finite). The arm's guarantee does not depend on this optimization.

### 2.3 Soundness and completeness

Let `K' = 2^14` and `C'` the least integer with `12 C' - 56*2^14 K' >= 7`;
exactly `C' = 1252698796` (verified finite). Set `c_7' = 105000 C'`,
`C_{0,7}' = 52500 C'`, and let `C_eff = max(C_Q(Q), C')` (so `C_eff = C'`
for `Q <= 2` and `C_eff = C_Q(Q)` for `Q >= 3`) be the constant of the
extended branch: its ceiling `U` uses `C_eff`, its group guard is
`m >= 2^14 max(K_Q, K') U^4/L`, and it tries singleton, large-gap,
`(B)`/`(C_Q)` pattern, then the span-`p` arm, falling back only after all
fail. Write `C_{0,7}^{eff} = 52500 C_eff` and `c_eff = 105000 C_eff`.

**Theorem 2.3 ((P-sound); proved here).** For every fixed `Q`, every
`L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`, every integer `u >= 3`
and every `n >= C_{0,7}^{eff} N*(B,L,2^-u)`, the extended branch returns a
tag-0-verified pair `(g,C)` with `g` not a rotation of `S` with probability
at most `2^-u`. (At `Q <= 2`, `C_{0,7}^{eff} = C_{0,7}'`.)

*Proof.* The soundness of the other arms is Theorem 3.1 of
[x7-q3-506.md](x7-q3-506.md), applied with ceiling constant `C_eff`
(`C_eff >= C_Q(Q)` gives `U >= h` at the `C_{0,7}^{eff}` scale exactly as
there, and the absorption `12 C_eff - 56*2^14 K_Q >= 7` holds since
`C_eff >= C_Q(Q)`; the new arm needs the same inequality at `K'`, which
holds since `C_eff >= C'`). For the new arm: on `E` (failure
`<= 2^{-u-7}`) the support and chain are correct. If the arm abstains
nothing changes. If it fires, Lemma 2.1 gives `d >= 1` and mean `d/h`.
Use `g = u+4` fresh groups of `m = floor(n2/g)` reads and Chebyshev at
error `d/(16U^2)`, exactly as in the source assembly: with `q >= L/128`,

```
256 U^4 (16/q + d^2/q^2) / (m d^2)
    <= 256 U^4 (10240 d^2/L) / (m d^2)            (Sec. [A] finite)
    <= 2621440 / 2^28 < 1/64                      (m >= 2^14 K' U^4/L),
```

so each group's `d/z` is within `1/2` of `h` except with probability
`1/64`; the majority of `g` groups fails with probability
`2^{-2g} <= 2^{-u-4}`. If the group guard `m >= 2^14 K' U^4/L` fails the
branch abstains, which is sound; when it holds the display applies. On
the home class of Theorem 2.4 the guard follows from `n >= N_7` and the
absorption `12 C_eff - 56*2^14 max(K_Q,K') >= 7` (source Sec. 4.1, with
`C_eff` in place of `C_Q(Q)`). Total
`2^{-u-7} + 2^{-u-4} < 2^-u`. `[]`

**Theorem 2.4 ((P-complete); proved here).** Let `N_7(B,L,u) =
ceil(C_eff B^4 u/L)`, so `N_7 <= c_eff N*` with `c_eff = 105000 C_eff` by
`X5(2)`. For every `S in R3` with `L >= 400` and with an arm
`(A),(B),(C_Q),(E)` or with `L0 <= 127L/128`, every `B >= |S|`, every
`u >= 3` and every `n >= N_7(B,L,u)` with `D <= n/4`, the extended branch
returns a tag-0-verified rotation of `S` with probability at least
`1 - 2^-u`.

*Proof.* `U >= B >= h` from the definition of `U`; the dense guard is
assumed; the training guard is Sec. 4.1 below; on `E` the eligible chain
contains `h`. If an old arm fires, use Theorem 4.1 of the source. If
`L0 <= 127L/128`, Lemma 2.1 gives the pattern and `d`, and the majority
argument of Theorem 2.3 returns `H = h` except with probability
`2^{-u-4}`; the output is the Euler spelling of `c_h`, a rotation of `S`
by singleton fibre. `[]`

**Corollary 2.6 (a promise class independent of `n`).** Define

```
H7''^Q = {S in C_506 : L >= 400, K <= |S| < K4, 4^L <= 92160 |S|^4/L, and
          (A) or (B) or (C_Q) or (E) or lcm P(S) <= 127L/128}.
```

Then `out_7` extended as above is promise-certified on `H7''^Q` with the
constants of Theorems 2.3 and 2.4. `H7^Q` of the merged note is
contained in `H7''^Q` (the density clause is implied by `(D)`'s first
clause), and `H7''^Q` additionally contains every `R3` truth with
`4^L |S|^{-4} <= 92160/L` whose period-set `lcm` is at most `127L/128`,
`(D)` or not.

*Proof.* `C_eff >= 122880` and `u >= 3` give `C_eff u >= 4*92160`, so
`4^L <= 92160 |S|^4/L` implies `D <= C_eff B^4 u/(4L) <= n/4` at
`n >= N_7`. For a truth with `lcm P(S) <= 127L/128` we have
`L0 <= lcm P(S) <= 127L/128` since `L0` divides `lcm P(S)`. Apply
Theorems 2.3 and 2.4. `[]`

**Theorem 2.5 (scheduling; proved here from audited imports).** The arm
is added to the tag-0 branch, changing no call count of the selector.
The effective branch constants are `C_eff = max(C_Q(Q), C')`,
`c_eff = 105000 C_eff`. For `Q <= 1021`,

```
125 c_eff <= 2^4148,      so C_comp = 2^4148 and the final constant is 2^4149;
```

for every fixed `Q > 1021`, `C_comp(Q) = max(2^4148, 125 c_eff)` as in
Theorem 5.1 of [x7-q3-506.md](x7-q3-506.md) Sec. 5.1. At `Q = 2`:
`C_eff = C' = 1252698796`, `c_eff = 131533373580000`,
`125 c_eff = 16441671697500000`.

*Proof.* Same `c_q` route as Theorem 5.1 of [x7-q3-506.md](x7-q3-506.md)
Sec. 5.1; the dispatch gate uses `C_comp c_B >= (4/3)G`, true since
`C_comp = 2^4148`. The exact inequality is checked in the verifier. `[]`

### 2.4 Coverage

On `R3` with `L >= 400` and `D <= n/4` (Theorem 2.4), the arm decodes
whenever the varying cycles have `L0 <= 127L/128`. In particular:

* `P(S) = {p}` with `p <= 127L/128`, any `p` (single intermediate period
  or not);
* `P(S) = {1,p}` with `p <= 127L/128`;
* any `P(S)` whose `lcm` is at most `127L/128`.

The `Res400` home-slice instance of [x7-q3-506.md](x7-q3-506.md) Sec. 7.6
is `S = (A^200 C)^m G^399` at `L=400` with `P(S) = {201}` and
`201 <= 396 = 127*400//128`, `q = 199 >= 4`: it is decoded by the arm.
Its `not (D)` sibling of Sec. 4.3 is decoded as well. So the
arms-failing part of `Res400` is not uniformly open: this instance is
decoded.

## 3. Exact obstructions

All are obstructions for the named method, not lower bounds for the
problem.

### 3.1 Pattern span

Let `W = floor(L/2)` and `p > W`. Every length-`W` word has period `p`
vacuously: there is no `i` with `i+p < W`. Hence the key claim of
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) Sec. 4,
"there is some length-`W` substring of `S` that has none of these
periods", is **false** for a `p`-periodic `S`, and the bi-infinite
extension step ("each extends uniquely to a bi-infinite `p_i`-periodic
word") fails: a length-`W` word with `W <= p` has many `p`-periodic
extensions. The mismatch-pair construction `(a_i, a_i+p_i)` with
`a_i+p_i <= W-1` is impossible. This is an exact obstruction for the
`(C_Q)` construction at every `p > L/2`.

The guaranteed construction is a mismatch pair at distance `p`
(a word with period `d | p` has equal letters at distance `p`). Its span
is `p`, so `q = L-p < L/2` and the placement average has variance factor
`1/q > 2/L` (exact). Recomputing the absorption of Sec. 2 with
`Var <= 16/q + d^2/q^2` and `d >= 1` gives the requirement

```
C >= 32768 * (u+4)/u * L * (16/q + 1/q^2),
```

so an absolute constant is available only for `q = Omega(L)`: at
`q = L/128` the right side is bounded (at most `2^30` for `u=3`,
`400 <= L <= 3000`, verified finite), while at `q = 1` it is at least
`10^6 L`. The threshold `q >= L/128` used in Theorem 2.4 is a design
choice. For `p >= L` the pattern does not fit in a read at all
(`q <= 0`), so this arm covers no truth with `p >= L`.

### 3.2 Large-gap branch

The alternative branch of the source Sec. 6 needs `Delta^2 >= L V^L`
with `Delta` the minimum positive gap between eligible lengths. Its
`(E)`-completeness argument is that every nonzero circulation between
eligible spectra contains a lap on a cycle of length at least
`sqrt(L V^L)`, forcing every candidate gap to pass the guard. For a
single varying cycle the lap is `p` itself, and the residual
intermediate `p` satisfies `p^2 < L V^L` by definition (least instance
`L=49`, `p=25`: `625 < 49 V^49`, verified finite; note `(2p)^2 >= 49 V^49`
there). Hence that argument cannot fire on the
single-intermediate-period residual: an obstruction for the
`(E)`-completeness route. It does not by itself exclude realized
eligible gaps larger than the lap (consecutive eligible lengths could
in principle skip a lap, and a gap `2p` would pass the guard whenever
`4p^2 >= L V^L`); whether such skipping occurs under event `E` is not
proved here and is not needed for the obstruction as stated.

### 3.3 Pinning `h` from the count-one word

The dense coarse stage has `z_min` achieved at a count-one word, with
`|z_min - 1/h| < u = 1/(64U)`. Since consecutive values `1/h`, `1/(h+1)`
with `h + 1 <= U` differ by `1/(h(h+1)) >= 1/(U(U-1))`, pinning every
`h <= U` would need `2u <= 1/(U(U-1))`, i.e. `U <= 33` (exact). A sharper
`u = 1/(64U^2)` needs
`n1 u^2 >= 3 V^L a`, i.e. `n1 >= 12288 V^L U^4 a`; with
`n < 16 C U^4 t/L` this forces `C > 768 V^L L a/t`, which is strictly
increasing in `L` (verified finite; at `L=400`, `t=3` it is already
about `1.4*10^17`). Hence no `L`-independent constant pins `h` this way.
This obstructs that estimator, not the problem.

### 3.4 Full-window pattern

For `p >= L` the mismatch-pair certificate of Sec. 3.1 does not fit in a
read. The remaining guaranteed certificate is a full light window: a
light word is not a window of the `p`-periodic word (otherwise it would be
a cycle word), so the complete `L`-letter word is a span-`L-1` pattern
that occurs in `S` and avoids `W_inf`. Whether a shorter guaranteed
certificate exists for `p >= L` is **open**. For the full window
`R^2 = 4^L = D`, so a group needs `m >= 16384 D U^4` reads. With `U` the
branch ceiling, `n < 16 C U^4 t/L`, so `m <= n` forces
`C > 1024 D L/t` for the branch constant `C`; at `L=400`,
`1024 D L > 2^818` (exact), so for every `t <= 2^700` such an arm needs
`C > 2^118` — in particular the requirement grows like `4^L`, so no
`L`-independent constant certifies `p >= L` by the full-window pattern.

### 3.5 Deterministic-error interface

If only `|z_w - p_w| <= u = 1/(64U)` is used, two candidate spectra that
differ by at most `2u` in every coordinate cannot be told apart. For the
uniform-multiplicity configuration (`m_w = (h-ell)/p`, where
`ell = h - p m_w` is the number of light edges) the difference
between adjacent laps is `ell/(h(h+p))` on each cycle edge and
`p/(h(h+p))` on each light edge, so it is at most
`max(p,ell)/(h(h+p))`. If `32 U max(p,ell) <= h(h+p)`, no test with only
the deterministic guarantee can decide. At `U = h` this holds for the
`L=400` family (`32*h*798 <= h(h+201)`, i.e. `25536 <= h+201`, true).
This is an obstruction for the interface only, not for the reads: the
exact KL between adjacent laps is positive (it is
`p^2 ell^2/h^4` to leading order in the uniform case).

## 4. The `not (D)` part

### 4.1 The explicit guard

On `R3`, `h >= K = L sqrt(V^L)` gives `h^2 >= L^2 V^L`: the second dense
clause is automatic. The first clause `h^4 >= L D` is used in
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 2 only to conclude `D <= n/4` for the dense allocation; the training
guard there uses `U >= h >= K`, i.e. the second clause, which is `R3`'s
definition. The allocation is already guarded at runtime by
`saturated D <= n/4`. For the training guard: `U >= h >= K` gives
`U^2 >= L^2 V^L`, hence `U^4 >= L^2 V^L U^2` and

```
n1 >= n/3 >= C U^4 u/(3L) >= (C L V^L u/3) U^2.
```

So `n1 >= 16384 U^2 V^L a` follows from `C u L >= 49152 a` with
`a = u+2L+8`; `C = 122880` suffices because
`122880 u L >= 49152 (u+2L+8)` for `u >= 3`, `L >= 2` (equality at
`(u,L) = (3,2)`, verified finite). The branch constants
`C_eff >= C' > 122880` already satisfy this.

**Theorem 4.1 ((D)-guard replacement; proved here).** In Theorem 2.4 the
condition `(D)` on the home class may be replaced by the explicit
runtime guard `D <= n/4`. Equivalently, the branch is complete on
`{S in R3 : D <= n/4, and (A) or (B) or (C_Q) or (E) or L0 <= 127L/128}`.

*Proof.* The dense proof uses `D <= n/4` for allocation and the training
guard above; every other step uses `h >= K` (`R3`) or the support and
chain imports. `[]`

### 4.2 Characterization

Inside `R3`:

```
not (D)  <=>  h^4 < L 4^L  <=>  h < H1 := ceil((L 4^L)^{1/4}),
```

and `K <= h < H1` is nonempty for `L` large since `K ~ L V^{L/2}` while
`H1 ~ L^{1/4} 2^{L/2}` and `sqrt(V) < 2`.

### 4.3 Instance

Take the Sec. 2.4 family at `L=400`, `p=201`, `g=399`, and let
`m0 = max(ceil((H1-399)/201), ceil(801/201))` be the least `m` meeting
`(D)`'s first clause (as in the merged note). Then `h1 = 201(m0-1)+399`
satisfies

* `h1^4 < 400*4^400` (so `not (D)`), `K <= h1 < K4`,
* `P = {201}`, singleton fibre, primitive (the merged note's Lemma 7.1
  argument for this family, unchanged by `m`),
* `D L / h1^4` is a fraction in `(1, 4/3)` (verified finite), so
  `D <= n/4` at `n >= N_7` with `B = h1` since `C_eff u >= 16/3`
  (indeed `C_eff >= C'`),
* `201 <= 127*400/128`: the span-`p` arm decodes it.

So the `not (D)` part of `Res400` is nonempty **and** decoded in this
instance. The exact `not (D)` characterization above is all that is known
in general.

### 4.4 Split

For `n >= N_7 = ceil(C_eff B^4 u/L)` and `D <= n/4`, Theorem 4.1 covers
`not (D)` truths with an arm (or `L0` small). If `D > n/4`, the dense
allocation guard fails and the branch abstains. In that range `n < 4D`
and `B >= h` give

```
h^4 <= nL/(C_eff u) < 4DL/(C_eff u),      so      h < (4DL/(C_eff u))^{1/4}.
```

That range is untouched by the dense method (and by any method proved
here).

## 5. What of `R3` remains uncovered

After Theorems 2.4 and 4.1, the truths of `R3` not covered by the
extended `X7'` are exactly those with

* `L < 400` (outside the home slice of the imported proof), or
* `D > n/4` (only possible with `not (D)`, Sec. 4.4), or
* `lcm` of the varying heavy cycles `> 127L/128` and no arm
  `(A),(B),(C_Q),(E)`.

The third set is `{lcm(varying) > 127L/128 and no arm}`. It contains
every truth with a varying cycle of length `p > 127L/128` (then the
`lcm` is at least `p`), in particular every single-cycle `P(S) = {p}`
with `p > 127L/128` and `p <= h/7` (the chain is nontrivial there by
Remark 5.1), where `p` may be as large as `sqrt(L V^L)`, and every
`{1,p}` type with such a varying `p`. It also contains period sets with
no common multiple below the threshold, e.g. two varying cycles whose
lengths are coprime and both large. No lower bound is known for any of
these; they are simply not decoded by any proved branch.

For `L < 400` the merged note's `SHORT` tag 10 covers `R0-R3` under
Definition P (see [m2-gap-map-506.md](m2-gap-map-506.md) O3), so that
slice is not necessarily open; it is outside the `L >= 400` home slice
of the imports used here.

Remark 5.1 (the chain is already a singleton for large gaps; elementary,
proved here). Suppose the varying circulation is a single cycle of
length `p`. On `E`, `|z_min - 1/h| < u` and `h <= U`, so
`(1-1/64)/h <= z_min <= (1+1/64)/h`. If `H = h+kp`, `k >= 1`, is
eligible then `H z_min <= 9/8`, hence `H/h <= (9/8)(64/63) = 8/7` and
`kp/h <= 1/7`. If `k <= -1` then `H z_min >= 7/8`, hence
`H/h >= (7/8)(64/65) = 56/65` and `|k|p/h <= 9/65`. Therefore
`p > h/7` makes the eligible chain `{h}`, and the source branch outputs
the true length directly (no arm needed). So the single-period truths
still open necessarily satisfy `p <= h/7` in addition to
`p > 127L/128`.

## 6. Census

### 6.1 The `(D)` residual rows (merged note, recomputed)

| `L` | `h` | `C506(D)` | residual | residual `P` |
|---|---|---|---|---|
| 2 | 8 | 1164 | 24 | `{1,2}` |
| 2 | 10 | 2334 | 264 | `{1,2}` (240), `{1,3}` (24) |
| 3 | 9 | 23212 | 12 | `{1,2}` |
| 4 | 9 | 28880 | 0 | - |

The totals and residuals match [x7-q3-506.md](x7-q3-506.md) Sec. 7.1 (verified
finite). All twelve `L=3, h=9` residual truths pass the arm mechanism
check (Sec. 2, with `p = L0 = 2`), while none of the `L=2` residual truths
does (`p >= L` there). This is mechanism evidence only: `L=3 < 400` lies
outside Theorem 2.4's home slice.

### 6.2 The `not (D)` census (new)

Counts over **all** canonical words, imprimitive included, of primitive
singleton-fibre truths with `not (D)`, `h = L..K+2`:

| `L` | `h` | `not (D)` | `P` sets |
|---|---|---|---|
| 2 | 2 | 6 | `{}` |
| 3 | 3 | 20 | `{}` |
| 4 | 4, 5 | 60, 204 | `{}` |
| 5 | 5, 6 | 204, 670 | `{}` |
| 5 | 7 | 2340 | `{1}`: 12, `{}`: 2328 |
| 5 | 8 | 8160 | `{1}`: 48, `{}`: 8112 |
| 6 | 6, 7 | 670, 2340 | `{}` |
| 6 | 8 | 8160 | `{1}`: 12, `{}`: 8148 |
| 6 | 9 | 29120 | `{1}`: 48, `{2}`: 12, `{}`: 29060 |
| 6 | 10 | 104754 | `{1}`: 192, `{2}`: 36, `{3}`: 12, `{}`: 104514 |

So `not (D)` truths are abundant and include arms `(A)` and `(B)`; the
`(D)`-replacement of Theorem 4.1 is not a vacuous extension. These small
`L` rows lie outside the `L >= 400` home slice and are mechanism
evidence only.

## 7. Verifier

`python3 docs/research/verify_506_x7_residual.py` checks: `[A]` the arm
constants `K'`, `C'`, `c_7'`, `C_{0,7}'`, scheduling, variance and
Chebyshev budgets, rounding margin, majority bound; `[B]` the explicit
`(D)` guard arithmetic and `C_Q(1) >= 122880`; `[C]` the vacuous-period
grid, the `W`-lemma converse, the `1/q` factor, the full-window
impossibility, the `L=49` large-gap instance, and the finite annihilation
equivalence (a pattern kills every `L`-window of a `p`-periodic word at
every placement iff it does not occur in the `p`-periodic word); `[D]`
the count-one pinning arithmetic; `[E]` the `L=400` family formulas, the
`(D)` instance, the `not (D)` sibling, `R3`/`K4` membership, arm
coverage, and the full `L=18` analogue (support, ring shape, mismatch
pattern, `d` constant over every removable lap, no cycle match); `[F]`
the census rows above and the arm mechanism on every residual truth at
`L=3, h=9`.

## Ledger

**Question.** At exactly `epsilon = 1/20`, decode the residual `Res400` of
`X7'` on `R3` (gap-map O1): a length-blind input-linear branch with
(P-sound)/(P-complete) and `L`-independent constants for single
intermediate periods and `{1,p}` types, or an exact characterization and
obstruction; the same for the `not (D)` part; and what of `R3` remains.

**Result.** A new fine-stage arm: the mismatch pattern at distance `p`,
which annihilates every heavy cycle whose length divides `p`. It is
(P-sound) for every truth and (P-complete) whenever the varying cycles'
`lcm` is at most `127L/128`, with `K' = 2^14`, `C' = 1252698796`,
`c_7' = 131533373580000`, tag 0, `O(nL)`, scheduled unchanged
(`125 c_7' < 2^4148`). It decodes the merged note's `L=400` `Res400`
instance (`p=201`) and its `not (D)` sibling, and every residual truth at
`L=3, h=9`. Separately, on `R3` the first dense clause may be replaced by
the explicit guard `D <= n/4` (Theorem 4.1), extending coverage to
`not (D)` truths with an arm. Obstructions are exact for the named
methods at `p > L/2` (pattern), at `p^2 < L V^L` (large gap), for
count-one pinning, and for the full-window pattern. What remains: `p` in
`(127L/128, infinity)` (in particular `p >= L`), `not (D)` with `D > n/4`,
and `L < 400`.

**Epistemic class.** New analytical proofs (Lemmas 2.1-2.2, Theorems
2.3-2.5, 4.1) modulo the audited imports of Sec. 1.2; exact finite
computations (the verifier); explicitly labelled obstructions for named
methods. Not an audit, not a Lean result, not a milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; Definition P/V; the imports of Sec. 1.2 at their stated
scopes; design `s=4`, `G=10^9` unchanged.

**Evidence.** Proofs in Secs. 2-4; `verify_506_x7_residual.py` (exact
integers and `Fraction`s).

**Failed approaches.** Extending the `(C_Q)` mismatch-pair construction
to `p > L/2` (vacuous periods; Sec. 3.1). The large-gap branch on
`p^2 < L V^L` (Sec. 3.2). Pinning `h` from `z_min` (Sec. 3.3). A
full-window junction pattern for `p >= L` (variance `4^L`; Sec. 3.4).
Distinguishing laps from the deterministic `z` error only (Sec. 3.5).
Extending the arm beyond `p = L-1` by the same pattern (span does not
fit).

**Recommended next packet.** Decode `p >= L`: the cycle is longer than a
read, so no pattern at distance `p` exists; candidates are a likelihood
ratio computed on read pairs, or an exact multiplicity-calibration
argument using the count-one words. Also audit this note independently.

**Branch and commit.** `research/506-s50-x7res-20261213`, based on
`origin/optimal-noisy` at `31549252` with the X7' audit branch merged;
this note and `verify_506_x7_residual.py` are committed on it (signed).
