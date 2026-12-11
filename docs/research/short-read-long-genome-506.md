# `R4` at fixed read length: a finite-candidate branch from the dense chain plus a coordinate certificate (#506)

Status: **research note, partial result** (`X6'` at each fixed `L`);
**independently audited in `short-read-long-genome-audit-506.md` (`a8bb59b`):
imports PASS with repairs; the 5K-candidate claim PASS; the union bound PASS
only with the holdout repair (run the certificate on the ceil(n/2) reads not
used for training, doubling `C0`); the verifier PASS with qualifications; the
audit reads `C0(L)` as unbounded in `L`, so uniformity over `L < 400` (a
finite range) is checked in a follow-up note**, session
49, 2026-12-11, branch `research/506-s49-r4short-20261211`, base
`origin/optimal-noisy` at `0e88b676`. No Lean formalization, no manuscript
claim, no milestone completion. Milestone 2 remains open, because `X7'`-`X10'`
are not discharged uniformly in `L` and no single `L`-uniform algorithm is
produced here. This note proves one promise branch, `X6'`, for every fixed
read length `L` (in particular every `L < 400`), with constants that may
depend on `L` and are independent of `B`, `delta` and `h`.

The short answer:

* **Yes, an existing dense chain already supplies the missing completeness at
  fixed `L`.** The dense-prefix notes [dense-certified-prefix-506.md](dense-certified-prefix-506.md)
  (`#551`, P16) and [projected-dense-prefix-506.md](projected-dense-prefix-506.md)
  (`#553`, P17) are stated without any `L >= 400` condition; their dense
  hypotheses `h >= 64K`, `h^4 >= D K L` are exactly the definition of
  `R4 = {h >= K4}`. The `L >= 400` condition belongs to the `R1`/`R2`
  branches (`B*`, `B_R1*`, `B_gamma`), whose gap lemmas need `L >= 400`.
* **The dense selector is not enough by itself.** Its `(P-sound)` was open.
  This note supplies an `O(nL)` branch `F*` whose candidate generator is the
  audited dense training chain and whose acceptance test is the short-read
  coordinate certificate. On the training event the chain has at most
  `5K` candidates, all within `2K` of the truth length; the coordinate
  certificate then gives a union bound that closes at fixed `L`.
* **Result.** For every fixed `L >= 2` (finite checks for `L < 400`),
  `F*` is promise-certified on the home class `H_{F*} = R4` with
  `C_0 = c_q = C0(L)` of Sec. 6, `N_q(B,L,u) = C0(L) N*(B,L,2^-u)`, and
  worst-case `O(nL)` word-RAM work. `C0(L)` is explicit and independent of
  `B`, `delta`, `h`. This is `X6'` at fixed `L`.
* **Not claimed.** A single algorithm uniform in `L`, the other four
  branches, the target `T`, or milestone 2. No lower bound is claimed.

Sources read: the scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X1'`-`X5'`, `X4`, `X6'`, `X8'`, `X9'`);
`short-read-branch-506.md` with `short-read-branch-audit-506.md` (read from
the unmerged `research/506-s49-smallL-20261211` and
`research/506-s49-slaudit-20261211` worktrees: the finite home class
`H(L) = R0 u R1 u R2 u R3`, the ML-plus-coordinate-certificate branch, its
`(P-sound)` for every truth including `R4`, and the audit's repairs to the
`c_q` label, the completeness proof and the `K4` magnitude);
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (`#550`);
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) (`#551`);
[projected-dense-prefix-506.md](projected-dense-prefix-506.md) (`#553`);
[r2-length-composite-506.md](r2-length-composite-506.md) with its audit
`r2-length-composite-audit-506.md`;
[r2-residual-band-506.md](r2-residual-band-506.md) with its audit;
`r1-length-composite-506.md` with its audit (read from
`research/506-s49-r1len-20261211` / `research/506-s49-r1laudit-20261211`);
`r2-gamma-band-506.md` with its audit (read from
`research/506-s49-clust735-20261211` / `...-baaudit-...`);
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
their audits; [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(`X5(2)`) and [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`). Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[`verify_506_short_read_long_genome.py`](verify_506_short_read_long_genome.py)
(standard library only; exact integers and `Fraction`s; no Monte Carlo).
It checks the threshold arithmetic and every defining inequality of
`C0(L)` for `L = 2..399`, plus exhaustive small cases at `L = 2, 3`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `X6'` at each fixed `L`: a branch with `H_q = R4`, `C_0 = c_q = C0(L)`, `N_q = C0(L) N*`, `O(nL)` work | **PROVED here** (Theorem 6.3), conditional on the audited dense chain and the audited `nstar` separations |
| 2 | `C0(L)` independent of `B`, `delta`, `h` | **PROVED here** (Sec. 6); it depends on `L` only |
| 3 | The dense chain already gives `(P-complete)` on `R4` at fixed `L` | **SOURCE FACT** at its dense scope (`#553` P17, `#551` P16), used here |
| 4 | `(P-sound)` of the dense selector alone | **NOT NEEDED**; the branch here uses the chain and a separate certificate. The dense selector's own `(P-sound)` is not claimed |
| 5 | `R1`/`R2` branches at `L < 400` | **NOT APPLICABLE**: `B*`, `B_R1*`, `B_gamma` all require `L >= 400` (Sec. 2) |
| 6 | Uniformity in `L`, the target `T`, milestone 2 | **NOT CLAIMED** |
| 7 | A general lower bound | **NOT CLAIMED** |

## 1. Setting

### 1.1 Benchmark (source facts)

Fix `L >= 2`. The truth class `C_506 = C_506(L)` consists of primitive
circular DNA words `S` over `{A,C,G,T}` of unknown length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton. Reads are `n` iid
oriented uniform-start length-`L` windows with 5% symmetric substitution:
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)`, where
`K(a,a) = 19/20` and `K(a,b) = 1/60` for `a != b`. The estimator receives
`n, L, delta` and the reads, never `h` or `B`. This is the benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1.

`N*(B,L,delta)` is the minimax requirement of Definition P: the infimum of
`n` for which some estimator depending on `B, L, delta` has
`sup_{S in C_506, |S| <= B} Pr[output not a rotation of S] <= delta`.
The comparator knows `B`, not `h`.

### 1.2 Definition P and Definition V (source facts)

A branch `q = (H_q, N_q, out_q)` is **promise-certified** with constants
`C_0 >= 1`, `c_q` if `out_q` is `O(nL)` and uses a fixed deterministic
`O(nL)` verifier `VERIFY_u` such that, for every integer `u >= 3`:

* **(P-complete)** for every `S in H_q`, every `B >= |S|` and every
  `n >= N_q(B,L,u)` with `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q`
  returns a `VERIFY_u`-verified certificate for a rotation of `S` with
  probability at least `1 - 2^-u`;
* **(P-sound)** for every `B >= L`, every `S in C_506` with `|S| <= B`
  and every `n >= C_0 N*(B,L,2^-u)`, `Pr[out_q returns a verified (g,C)
  with g not a rotation of S] <= 2^-u`.

`VERIFY_u` is part of the interface; no soundness is assumed of it. This is
Definition P/V of [composition3-promise-506.md](composition3-promise-506.md)
Sec. 3.2, which is audited in [composition3-audit-506.md](composition3-audit-506.md).

### 1.3 Regimes (source facts)

With `V = 3307/3136`, `D = 4^L` and `K = ceil(L sqrt(V^L))`,

```
K4 = max(64 K, ceil((D K L)^{1/4})),
R0 = {h = L}, R1 = {L < h < 6L/5}, R2 = {6L/5 <= h < K},
R3 = {K <= h < K4}, R4 = {h >= K4}.
```

The five sets partition `{h >= L}` (`X4`). `K >= 6L/5 > L` and
`K4 >= 64K > K`. The point of the definition is that
`h >= K4` is exactly `h >= 64K` and `h^4 >= D K L`.

### 1.4 What "fixed `L`" changes

Here `L` is a constant of the analysis: `K`, `K4`, `D` and `4^L` are
constants, and `O(nL)` means `O(n)` with a constant depending on `L`.
The sample-count comparisons still use the exact `N*(B,L,delta)` of the
benchmark, whose comparator is allowed to know `B`. Nothing in the
statistical argument below assumes `L < 400`; the finite constant checks of
Sec. 6 are run for `L = 2..399` because that is the packet's range.

## 2. What the existing branches give at `L < 400`

### 2.1 The `R1`/`R2` branches need `L >= 400`

* `B*` of [r2-length-composite-506.md](r2-length-composite-506.md): its home
  class is `W_band = {S in C_506 : L >= 400, 6L/5 <= h < K, WinSep(...)}`,
  and its guard 1 is `L < 400: ABSTAIN`. The `L >= 400` condition is used
  in the gap lemma, not only in the definition: Lemma 5.1(iii) uses
  `P(P+1)/2 >= L` for `L >= 4650/49`, Lemma 5.2 uses `eps_L <= 1/50` and
  the per-position mean `>= 9/25` at `L >= 400`, and Lemma 6.2 uses
  `|S| >= L >= 400 >= 144`.
* `B_R1*` of `r1-length-composite-506.md`: it ports `B*` to
  `W_R1 = {S : L >= 400, L < h < 6L/5, WinSep(...)}`, abstains for
  `L < 400`, and its gap lemma explicitly uses `L >= 400`.
* `B_gamma` of `r2-gamma-band-506.md`: its home class
  `W_band^(7/20)` has `L >= 400`; the `Clust_gamma` tails are proved at
  `L >= 400` and the `gamma = 7/20` gap lemma uses `L >= 400`.

So none of them yields anything at `L < 400` without new constants; their
`L >= 400` conditions are load-bearing proof hypotheses.

### 2.2 The dense branch has no `L >= 400` condition

[projected-dense-prefix-506.md](projected-dense-prefix-506.md) proves, for
`B > L`, `t >= 3` and `n >= C N*(B,L,1/20,2^-t)` with an absolute `C`,
that a randomized length-blind estimator has `O(nL+L)` runtime and
rotation error at most `2^-t` on every truth satisfying

```
(A)   h >= 64K,   h^4 >= D K L.
```

[dense-certified-prefix-506.md](dense-certified-prefix-506.md) proves the
deterministic analogue with `h^4 >= D K^2` in place of `h^4 >= D K L`.
The set `(A)` is exactly `R4`. Thus at fixed `L` the dense chain already
supplies the `(P-complete)` half of `X6'`; what was missing in the source
status is `(P-sound)`.

The observation used below is that the dense chain's *training* part is
much stronger than its dense statement: on its training event the
candidate list has at most `5K` elements and every element is within `2K`
of the true length, for **every** truth with `h <= U`. This is the
content of [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 3 and [dense-certified-prefix-506.md](dense-certified-prefix-506.md)
Sec. 2, and it is independent of the dense truth restriction. The second
half of this note turns that finite list into a promise-certified branch
with the coordinate certificate.

## 3. The branch `F*`

### 3.1 The candidate chain

Fix `L >= 2` and the exponent `u >= 3` (the `t` of the dense notes). Put
`C_U = 2^13`, `D = 4^L`, `K = ceil(L sqrt(V^L))`, `a = u + 2L + 8`, and

```
U = max{ u0 in [0, n+L+1] : C_U u0^4 u <= nL }        (U = 0 if none).
```

On input `Y_1..Y_n`:

1. **Guards.** If `n < 4`, `u > n`, `U < L`, `U < 64K`, or `D > n/4`,
   return `ABSTAIN`.
2. **Training estimates.** `n1 = floor(n/2)`. From the first `n1` reads
   compute the empirical window law `p_hat` and
   `z_w = (K^{-tensor L} p_hat)(w)` for every `L`-window `w`. Put
   `u0 = K/U^2`.
3. **Support.** `A = {w : z_w > 2 u0}`. If `|A|` is empty or `> U`, or
   `sum_{w in A} z_w > 2`, or the de Bruijn graph of `A` is not weakly
   connected, return `ABSTAIN`. Let `z_min = min_{w in A} z_w`.
4. **Eligible lengths.** For `H = L,...,U` set
   `c_H(w) = floor(H z_w + 1/2)` for `w in A` and `0` outside. Call `H`
   eligible when `sum_w c_H(w) = H`, `c_H` is balanced at every de Bruijn
   vertex, and `|H z_min - 1| <= K/U`. If there are more than `5K`
   eligible `H`, return `ABSTAIN`.
5. **Certificate scan.** For each eligible `H` in increasing order, form
   the Euler spelling `g_H` of `c_H` (fixed tie order), set
   `C_H = (g_H, c_H)`, and run `VERIFY_u(C_H, Y_1..Y_n, L)` of Sec. 3.2.
   Return the first accepted `(g_H, C_H)`, or `ABSTAIN` if none.

The step-2 inverse tensor is the one of [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 2: `z_w` is the exact rational estimate of `p_S(w) = c(w)/h` with
`E[z_w] = c(w)/h` and `Var <= V^L/n1`.

### 3.2 The verifier

`VERIFY_u(g,c,Y_1..Y_n,L)`, with `A^2 = 2^13(u + K4 + L + 1)`:

1. Reject unless `L <= |g| <= n+L+1` and `c` is a vector of nonnegative
   integers summing to `|g|`.
2. Reject unless `c` is the multiset of length-`L` windows of `g`
   (recomputed in `O(|g| L)`).
3. Compute `N_y = #{i : Y_i = y}` and
   `q_g(y) = (1/|g|) sum_{r in Z_{|g|}} prod_i K(g_{i+r}, y_i)` for all
   `y in {A,C,G,T}^L`.
4. Accept iff for every `y`,
   `|N_y - n q_g(y)| <= A sqrt(n q_g(y)) + A^2`.

Both sides are rational. The comparison is decided exactly: if
`|N_y - n q_g(y)| <= A^2` accept that coordinate; otherwise square once,
`(|N_y - n q_g(y)| - A^2)^2 <= A^2 n q_g(y)`, and cross-multiply integers.
The verifier is deterministic and uses
`O(nL + D^2 L + |g| L) = O(nL)` word-RAM work at fixed `L` (`q_g` is
obtained from the `O(|g|L)` window counts of `g` by the `D`-by-`D` channel
tensor, or evaluated directly in `O(D |g| L)`; both are `O(nL)` because
`D` and `L` are constants). It deliberately
does not check that `g` is in `C_506`: `(P-sound)` is proved for the branch,
not for arbitrary certificates (Definition V assumes no soundness).

### 3.3 Work

The histogram costs `O(nL)`. The inverse tensor costs `O(n1 L + L D)`.
The event sweep over `H <= U` costs `O(U + D)`; there are at most `5K`
eligible lengths, each rounded in `O(D)` and spelled in `O(U)`. The
verifier is called at most `5K` times, each `O(nL)`. Since `K, D, L` are
constants and `U <= n+L+1`, the total is `O(nL)` word-RAM with a constant
depending on `L` only (and no factor depending on `B`, `delta` or `h`).

## 4. The candidate chain at fixed `L`

This section isolates what is used from the audited dense chain. It is a
statement at our explicit ceiling `C_U = 2^13`; the source uses its own
absolute work constant, and only the displayed inequalities matter.

**Lemma 4.1 (chain properties).** Let `L >= 2`, `u >= 3`, `S in C_506`,
`h = |S|`, `B >= h`, and `U >= h` (which holds under `n >= C0 N*` when
the guards pass, see Lemma 6.1). Suppose the guards of Sec. 3.1 pass and
`U >= 64K`. Let `E` be the event of step 2,
`E = {|z_w - c(w)/h| < u0 for all w}`, `u0 = K/U^2`. Then:

1. `Pr[E] >= 1 - 2^{-u-7}`;
2. on `E`, `A` is the exact support of `S`, `z_min` is attained at a
   count-one window, and `|z_min - 1/h| < u0`;
3. on `E`, `h` is eligible and `c_h = c`;
4. on `E`, every eligible `H` satisfies `|H - h| <= 2K`, and there are at
   most `4K+1 <= 5K` eligible lengths;
5. on `E`, for every eligible `H`, the rounded spectrum `c_H` is the
   own-length `L`-spectrum of a primitive word with singleton fibre; hence
   its Euler spelling `g_H` lies in `C_506`.

*Proof.* (1) This is Bernstein as in [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
Sec. 2. The guard is `n1 u0^2 >= 3 V^L a`. Since `U` is maximal,
`nL >= C_U U^4 u`, and `n1 >= n/4` for `n >= 4`:
`n1 u0^2 >= (n/4)(K^2/U^4) >= 2^11 u K^2/L >= 2^11 u L V^L`, which is at
least `3 V^L (u+2L+8)` for every `L >= 2`, `u >= 3`. The union bound over
the `D` windows gives failure `2^{-u-7}`.

(2) On `E`, for `w` in the support `c(w) >= 1`, so
`z_w >= 1/h - u0 >= 1/U - u0 > 2u0` because `U >= 64K` gives
`1/U > 3u0`. For `w` outside the support `z_w < u0 < 2u0`. Thus `A` is
the support. The count-one window exists by the kernel-checked
`SingletonBESTDegree.exists_count_one`; the gaps between successive true
masses are at least `1/h >= 1/U`, so `z_min` is at a count-one window and
`|z_min - 1/h| < u0`.

(3) For every `w`, `|h z_w - c(w)| < h u0 <= U u0 = K/U <= 1/64 < 1/2`,
so `c_h(w) = c(w)`. The total and balance are those of the true spectrum,
and `|h z_min - 1| < h u0 <= K/U`.

(4) For an eligible `H`,
`|H/h - 1| <= H|z_min - 1/h| + |H z_min - 1| <= H u0 + K/U <= 2K/U`
because `H <= U`. Since `h <= U`, `|H-h| <= 2K h/U <= 2K`. Hence all
eligible `H` lie in an interval of `4K+1` integers.

(5) This is the lap-closure argument of [dense-certified-prefix-506.md](dense-certified-prefix-506.md)
Sec. 3, which uses only `E` and `U >= 64K` (via `K/U <= 1/64`): every
count-one edge stays count one, any two eligible spectra differ by a
nonnegative circulation supported on the true heavy edges, the heavy
out-degree is unique, and the circulation is a disjoint union of simple
heavy cycles with constant flow. The resulting spectrum has a count-one
word, a unique cyclic Euler ordering, and is primitive; the unique cyclic
Euler ordering is exactly singleton own-length fibre. The source states
the comparator-class consequence for `H <= B`; the class membership of
the spelled word (`primitive`, singleton fibre) does not use `B`, and we
use it for every eligible `H`. `[]`

## 5. The coordinate certificate

### 5.1 Per-pair separation at arbitrary lengths

**Lemma 5.1 (proved here by assembly of audited bounds).** Let
`S, g in C_506`, not rotations of each other, `h = |S|`, `h_g = |g|`.
Then

```
KL(q_S || q_g) >= c_L / (h^2 h_g^2),     c_L = 2 lambda^2 (28/31)^{2L}.
```

*Proof.* This is the proof of `short-read-branch-506.md` Lemma 4.1; its
hypothesis `h_g < K4` is never used (the remark after that lemma says so,
and the three cases below confirm it). Let `k* in [1,L]` be the first
window order at which the two compositions differ.

* Same length: [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
  gives `KL >= (1/2)(4 lambda^2)^m/h^2` with `m >= 1`, hence
  `KL >= 2 lambda^2/h^2 = 2 lambda^2 h_g^2/(h^2h_g^2) >= c_L/(h^2h_g^2)`.
* Different lengths, `k* = 1`:
  [nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
  Proposition 4.1 gives `KL >= 2 lambda^2/(h^2h_g^2) >= c_L/(h^2h_g^2)`.
* Different lengths, `k* >= 2`:
  [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
  Theorem 1 gives
  `KL >= 8 lambda^4 (28/31)^{2k*-4} g_0^2/(h^2h_g^2)` with
  `g_0 = gcd(h,h_g) >= 1`. Since `k* <= L`,
  `KL >= 8 lambda^4 (28/31)^{2L-4}/(h^2h_g^2) >= c_L/(h^2h_g^2)`,
  because `4 lambda^2 (31/28)^4 = 923521/176400 > 1`.

The three source bounds are audited (see the audits of nstar5, nstar6 and
nstar7); the assembly is the one audited in
`short-read-branch-audit-506.md` with the presentation repairs recorded
there. `[]`

### 5.2 Acceptance probabilities

**Lemma 5.2 (proved here).** Fix `u >= 3`, `A^2 = 2^13(u+K4+L+1)`, a
truth `S in C_506` with `h = |S|`, `n` reads, and `g in C_506` with
`h_g = |g|`, `K_0 = KL(q_S||q_g)` for `g` not a rotation of `S`. Then

1. if `g` is a rotation of `S`, `Pr[VERIFY_u accepts] >= 1 - 2^{-u-1}`;
2. if `g` is not a rotation of `S`,
   `Pr[VERIFY_u accepts] <= 2 exp(-min(3A^2/26, 3 n K_0/(52 D)))`.

*Proof.* (1) `N_y ~ Bin(n, q_S(y))`. With
`t_y = A sqrt(n q_S(y)) + A^2`, Bernstein gives
`Pr[|N_y - n q_S(y)| >= t_y] <= 2 exp(-t_y^2/(2(nq_S(y)+t_y/3))) <= 2 exp(-A^2/2)`
(the displayed algebra of `short-read-branch-506.md` Theorem 5.1). The
union over `D` values is `2D exp(-A^2/2) <= 2^{-u-1}` because
`A^2/2 = 2^12(u+K4+L+1) >= (u+1) ln 2 + ln(2D)` for `L < 400` (checked in
the companion script).

(2) Let `p = q_S`, `q = q_g`. Choose `y` maximizing
`(p_y-q_y)^2/q_y`; then `(p_y-q_y)^2/q_y >= K_0/D`. With
`s = sqrt(n q_y)` and `X = n|p_y-q_y|`,
`X >= s sqrt(n K_0/D)`. If `VERIFY_u` accepts `g`, then
`|N_y - n p_y| >= X - A s - A^2`. If `X >= 2(As+A^2)`, Bernstein gives
`Pr[accept g] <= 2 exp(-X^2/(8 n p_y + (4/3)X))`. Using
`n p_y <= s^2 + X`:
* if `s^2 <= X`, the exponent is at least
  `X^2/((8+28/3)X) = 3X/52 >= 3A^2/26`;
* if `s^2 > X`, it is at least
  `X^2/((52/3)s^2) >= 3 n K_0/(52 D)`.
If `X < 2(As+A^2) <= 4As` (the last inequality uses `s >= A`), this
contradicts `X >= s sqrt(n K_0/D)` once `n K_0 >= 16 A^2 D`; the constant
`C0(L)` of Sec. 6 enforces the stronger `n K_0 >= 2^14 A^2 D`. `[]`

The exponent in Lemma 5.2(2) is the short-read exponent with the audit's
`3/52` correction; the difference from `short-read-branch-506.md` is that
`h_g` is no longer bounded by `K4`, which is absorbed in `K_0` in Sec. 6.

## 6. The promise clauses

### 6.1 Constants

Let `c_B = 1/52500` (`X5(2)`),

```
kappa(L) = c_L * min( c_B/(4L),
                      c_B L^3/(64 K^4),
                      10^{-8}/(L (L+2K)^2) ),
```

and

```
C0(L) = max( 573440000, 36, 16384, 23334,
             ceil(2^13 3 K4 60^L / (c_B L^3)),
             ceil(2^13 3 K4 60^L / (10^{-8} L)),
             ceil(2^27 3 K4 D / kappa),
             ceil((52 D/(3 kappa)) (K + 3/2)) ).
```

`573440000 = 2^13 4/(3 c_B)`. The companion script checks every defining
inequality for `L = 2..399`; `C0(L)` is a positive integer depending on
`L` only. Its maximum on `L < 400` is at `L = 399` and is astronomical
(the script prints it), which is allowed: the packet asks for a constant
independent of `B`, `delta`, `h`, not a small one.

**Lemma 6.1 (guard arithmetic).** Let `S in C_506`, `h = |S| <= B`, and
`n >= C0(L) N*(B,L,2^-u)` with `u >= 3`. Then the guards of Sec. 3.1
pass whenever `B >= K4` (in particular on `R4`), and `U >= h` always when
the guard `U >= 64K` passes.

*Proof.* `U >= h`: if `B > L`, `X5(2)` and `X1'` with
`C0 c_B >= (4/3) 2^13` give `U >= B >= h`; if `B = L`, `h = L <= U` from
the guard `U >= L` (and `U >= 64K` implies it). `U >= 64K` on `R4`:
`n >= C0 N* >= C0 c_B B^4 u/L` and `B >= h >= K4`, so
`nL >= C0 c_B K4^4 u`; since the first entry of `C0` gives
`C0 c_B >= (4/3) C_U >= C_U`, we get `C_U K4^4 u <= nL`, hence
`U >= K4 >= 64K` by maximality of `U`. `D <= n/4`: the same chain gives
`n >= C0 c_B D K u/L >= 4D` because `K4^4 >= D K L` and
`C0 c_B K u >= 4` (checked at `u = 3`). Finally `n >= 4` and `u <= n` follow from `N* > 0` and
`n >= C0 N* >= C0 c_B L^3 u >= u`. `[]`

### 6.2 `(P-complete)` on `R4`

**Theorem 6.2.** Let `H_q = R4`, `N_q(B,L,u) = C0(L) N*(B,L,2^-u)` and
`c_q = C0(L)`. For every `S in R4`, every `B >= |S|`, every `u >= 3` and
every `n >= N_q`, the branch `F*` returns a verified rotation of `S` with
probability at least `1 - 2^-u`.

*Proof.* Fix `S in R4`, so `h >= K4 >= 64K`, and `B >= h`. Lemma 6.1 gives
all guards and `U >= h`. Apply Lemma 4.1. On `E` (`Pr >= 1-2^{-u-7}`),
`h` is eligible and the list has `M <= 5K` elements, all in `C_506` and
all with `h_g <= h+2K`.

For a wrong candidate `g` (not a rotation of `S`), let
`K_0 = KL(q_S||q_g)`. Since `h_g <= h+2K <= (1+2/64)h <= 2h`,
Lemma 5.1 gives `K_0 >= c_L/(4h^4)`. With `n >= C0 N*` and
`X5(2)` (`B > L` because `h >= K4 > L`),
`n K_0 >= C0 (c_B B^4 u/L) c_L/(4h^4) >= C0 c_B c_L u/(4L) >= C0 kappa u`.
By the choice of `C0` (the `2^27` and `52/3` entries; the latter is used
as `C0 kappa 3/(52D) >= K+3/2 >= [(u+2) ln 2 + ln(4M)]/u`) and
Lemma 5.2(2), `Pr[VERIFY_u accepts g] <= 2^{-u-3}/M` for every wrong `g`
in the list.

Independently, Lemma 5.2(1) gives
`Pr[VERIFY_u rejects h] <= 2^{-u-1}`. Therefore
`Pr[no verified rotation] <= 2^{-u-7} + 2^{-u-1} + 2^{-u-3} <= 2^-u`. `[]`

### 6.3 `(P-sound)` for every truth

**Theorem 6.3.** Let `C_0 = C0(L)`. For every `B >= L`, every
`S in C_506` with `|S| <= B`, every `u >= 3` and every
`n >= C_0 N*(B,L,2^-u)`, the probability that `F*` returns a verified
`(g,C)` with `g` not a rotation of `S` is at most `2^-u`.

*Proof.* If a guard fails, the branch returns `ABSTAIN` and the probability
is zero. Otherwise `U >= h` by Lemma 6.1. If `E` fails, charge
`2^{-u-7}`. On `E`, the list has `M <= 5K` elements, each in `C_506` and
each with `h_g <= h+2K` (Lemma 4.1(4),(5)).

For a wrong `g` in the list, bound `K_0 = KL(q_S||q_g)` by `kappa`:
* if `B > L` and `h >= 2K`, then `h_g <= 2h` and
  `n K_0 >= C0 (c_B h^4 u/L) c_L/(4h^4) = C0 c_B c_L u/(4L) >= C0 kappa u`;
* if `B > L` and `h < 2K`, then `h_g < 4K` and
  `K_0 >= c_L/(64K^4)`, while `n >= C0 c_B L^3 u`, so
  `n K_0 >= C0 c_B c_L L^3 u/(64K^4) >= C0 kappa u`;
* if `B = L`, then `h = L`, `h_g <= L+2K` and
  `K_0 >= c_L/(L^2(L+2K)^2)`, while `n >= C0 10^{-8} L u`, so
  `n K_0 >= C0 10^{-8} c_L u/(L(L+2K)^2) >= C0 kappa u`.

The choice of `C0` then gives `Pr[VERIFY_u accepts g] <= 2^{-u-3}/M` by
Lemma 5.2(2). The union bound over the at most `M` wrong candidates gives
`2^{-u-3}`. Together with `2^{-u-7}`, the total is at most `2^-u`. `[]`

**Corollary 6.4 (`X6'` at fixed `L`).** For every fixed `L >= 2`
(finite checks for `L < 400`), the branch `F*` is promise-certified with

```
H_q = R4,   C_0 = c_q = C0(L),   N_q(B,L,u) = C0(L) N*(B,L,2^-u),
```

in `O(nL)` worst-case word-RAM work. In particular `X6'` holds at each fixed
`L`, and every `S in R4` is covered by both clauses. The constants are
independent of `B`, `delta` and `h`; they depend on `L` through
`K, K4, D, c_L`.

*Proof.* `N_q <= c_q N*` is equality with `c_q = C0`; Theorems 6.2 and
6.3 are (P-complete) and (P-sound); work is Sec. 3.3. `[]`

**Remark 6.5 (the dense selector variant).** If one is willing to use the
dense selector's own correctness statement, the same `R4` conclusion
follows more directly: on `R4` the guards `U >= K4 >= 64K` and `D <= n/4`
hold, and the proof of [projected-dense-prefix-506.md](projected-dense-prefix-506.md)
uses its dense truth hypothesis only to pay those two guards and the work
accounting. At fixed `L` the work accounting is unconditional, so the
selector is `h`-correct for every truth whenever its guards pass. This
would give `(P-sound)` with the trivial verifier and `C0` the source's
absolute constant. We do not rely on this reading: the branch above uses
only the training chain and proves soundness explicitly. The two routes
agree on `R4`; the explicit route has the advantage that every constant is
displayed.

## 7. What is not claimed

* **No uniformity in `L`.** `C0(L)` and the work constant depend on `L`;
  the branch is re-parameterized for each fixed `L`. The benchmark's
  target quantifies over all `L >= 2` with one algorithm, which is not
  what Corollary 6.4 gives.
* **No milestone completion.** Only `X6'` is discharged at fixed `L`.
  `X7'`, `X8'`, `X9'`, `X10'` remain open; the short-read branch covers
  `R0`-`R3` at fixed `L` in the Definition-P sense but with its own
  constants, and `X7'`-`X10'` are not proved uniformly.
* **No lower bound.** Nothing here says that `C0(L)` is necessary, or
  that an `L`-uniform constant is impossible.
* **No claim about the dense selector's `(P-sound)`** beyond Remark 6.5.

## 8. Finite verifier

`python3 docs/research/verify_506_short_read_long_genome.py` (standard
library only; exact integers and `Fraction`s; no Monte Carlo) checks:

* **A-C** for `L = 2..399`: `K >= 6L/5`, `K4 >= 64K`, `K4^4 >= D K L`,
  `c_L > 0`, `c_L >= 2^-130`, `kappa(L) > 0`, and every defining
  inequality of `C0(L)` (the guards, the `2^27` and `52/3` Bernstein
  entries, the verifier completeness, and the `3A^2/26` exponent). It
  prints the maximum `C0`, the maximum `K4`, the minimum `c_L` and the
  minimum `kappa`.
* **D** at `L = 2` (`h <= 8`) and `L = 3` (`h <= 6`): all words are grouped
  by their `L`-spectrum; groups are unions of rotation classes;
  singleton groups are exactly the `C_506` rotation classes; the window
  law is injective on them; for every heavy simple cycle a `+1` or `-1` lap
  preserves balance, connectivity, a count-one edge, singleton fibre and
  primitivity.
* **D'** the rounded chain: at the guarded ceiling `U = 64K` every
  eligible `H` equals `h` and `c_h = c`; at the unguarded `U = h` the
  eligible `H` still satisfy `|H-h| <= 2K` (the proximity algebra), with
  the finite observation that on these small cases they also spell
  truths.

The script checks finite arithmetic and small instances only; it is not a
proof of the analytical statements.

## Ledger

* **Question.** At fixed read length `L < 400`, give an `O(nL)` branch that
  is (P-complete) on `R4` (or an exactly stated part) and (P-sound) for
  every benchmark truth of length `<= B` at `n >= C0 N*(B,L,delta)` with
  `C0` independent of `B`, `delta`, `h`; check first whether an existing
  dense or long-genome branch works once constants may depend on `L`.
* **Result.** Yes for the dense chain: `#551`/`#553` have no `L >= 400`
  hypothesis and their dense class is exactly `R4`. The `R1`/`R2`
  branches (`B*`, `B_R1*`, `B_gamma`) all need `L >= 400` in their gap
  lemmas and abstain below it. The note builds `F*` from the dense training
  chain plus the coordinate certificate: on the training event the chain
  has at most `5K` candidates, all within `2K` of `h`, and the coordinate
  union bound closes with an explicit `C0(L)`. Hence `X6'` is proved at
  every fixed `L >= 2` (checked for `L < 400`): `H_q = R4`,
  `C_0 = c_q = C0(L)`, `N_q = C0(L) N*`, `O(nL)` work.
* **Epistemic class.** Proved analytical results conditional on audited
  imports (the dense training chain of `#550`/`#551` at their audited
  scopes, the `nstar` separation bounds, `X4`, `X5(2)`, `X5(3)`,
  Definition P/V); exact finite computations (companion script). Not a
  Lean result, not a uniform-in-`L` result, not milestone completion, no
  lower bound.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; oriented
  uniform-start reads of common length `L`; the comparator knows `B` but
  not `h`; the audited dense chain and `nstar` bounds at their stated
  scopes; constants may depend on `L`.
* **Evidence.** Proofs in Secs. 3-6; the audited dense and `nstar` notes
  cited at section level; `verify_506_short_read_long_genome.py`.
* **Failed approaches.** Treating the dense selector's `(P-sound)` as
  available: it is not in the source status, and the selector alone does
  not bound wrong outputs for short truths. A union bound over all home
  words for `R4`: the home class is infinite. Using `B*`/`B_R1*`/`B_gamma`
  at `L < 400`: their `L >= 400` gap-lemma constants are load-bearing.
* **Recommended next packet.** (i) Independent audit of the `5K`-candidate
  union bound and of `C0(L)`. (ii) Apply the same fixed-`L` reading to
  `X7'`-`X10'`, or prove the shared `(P-sound)` certificate self-check of
  composition3 Sec. 7.2. (iii) Seek an `L`-uniform version, or a lower
  bound against one; neither is claimed here.
* **Branch and commit.** `research/506-s49-r4short-20261211`, based on
  `origin/optimal-noisy`; this note and its verifier are committed on it
  (signed).
