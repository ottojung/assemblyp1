# `R4` at `L < 400`, final: the holdout repair, one absolute constant, and the combined short-read picture (#506)

Status: **research note, finalization of one promise branch** (`X6'` on `R4`
for `L < 400`); **independently audited in
`short-read-long-genome-final-audit-506.md` (`5e6419f`): the holdout repair
PASS with repairs (one missing length line; read Theorem 2.5 at `L < 400`);
the uniform constant `C0* < 2^2599` PASS; F* on R4 at every `L < 400` PASS
with repairs (the R0-R4 family is an interface statement, not a rebuilt
selector); R4 at `L >= 400` OPEN (the dense prefix's (P-sound) is open)**, session 49, 2026-12-11, branch
`research/506-s49-r4fix-20261211`, base `origin/optimal-noisy` at `b9eb267`.
No Lean formalization, no manuscript claim, no milestone completion. This
note repairs and finalizes `short-read-long-genome-506.md` (the `R4` branch
`F*`) following its independent audit `short-read-long-genome-audit-506.md`.
Where the note and the audit disagree, the audit's corrected statement is
used. The two documents are not on this base, so they are cited by name
rather than linked.

The short answer:

* **The audit's holdout repair is applied and re-derived.** The candidate
  list is trained on the first `n1 = floor(n/2)` reads; the coordinate
  certificate is run only on the `n2 = ceil(n/2)` holdout reads. Conditional
  on the training block (hence on the candidate list), the holdout reads are
  iid from `q_S`, so the per-pair certificate bounds apply with `n2` reads.
  Since `n2 >= n/2`, the promise constant doubles: `C0'(L) = 2 C0(L)`.
* **On its own finite scope `L in {2,...,399}`, `F*` is uniform.** The single
  number `C0* = max_{2 <= L <= 399} C0'(L)` is finite, absolute, and
  independent of `B`, `delta`, `h`; it makes `F*` promise-certified on
  `R4` at every `L < 400`. Explicitly `C0* < 2^2599 < 2^4096`, far below
  the short-read branch's `2^4096`. So **`R4` at `L < 400` is closed in the
  uniform sense over that finite range**.
* **This is not uniformity over all `L`.** `C0(L)` diverges:
  `C0(L) >= c L^2 (961/196)^L -> infinity`. The work constant also depends
  on `L` and is unbounded. Hence `F*` supplies no single constant for all
  `L >= 2`, and `R4` at `L >= 400` still needs an `L`-uniform argument (or a
  lower bound, which is not claimed here).
* **Combined picture for `L < 400`.** The short-read branch covers
  `R0`-`R3` with `C_0 = 2^4096`, `c_q <= 2^4140`; `F*` covers `R4` with
  `C0* < 2^2599`. One constant `2^4096` works for all five home classes.
  `X6'` is closed for `L < 400`; the composition still needs `L >= 400` in
  `R4` (and the `L >= 400` `R1`-`R3` promise clauses).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Holdout repair: train on `n1 = floor(n/2)`, verify on `n2 = ceil(n/2)` | **PROVED here** (Lemma 2.1, Theorem 2.5) |
| 2 | Every constant and the union bound with the doubled constant `C0'(L) = 2 C0(L)` | **PROVED here** (Theorem 2.5), finite checks in `verify_506_short_read_long_genome_final.py` |
| 3 | `C0* = max_{L<400} C0'(L)` is one finite absolute constant making `F*` (P-complete) on `R4` and (P-sound) for every truth at every `L < 400` | **PROVED here** (Theorem 3.1), conditional on the audited imports of `F*` |
| 4 | Explicit bound for `C0*` | **FINITE CHECK**: `C0* < 2^2599 < 2^4096`, attained at `L = 399` (Prop. 3.2) |
| 5 | `C0(L) -> infinity`, so no `L`-uniform constant from this construction | **PROVED here** (Prop. 3.3); matches the audit §4.4 |
| 6 | Work constant bounded uniformly on `L < 400` | **YES on the finite range**; **NOT bounded as `L -> infinity`** (Sec. 3.3) |
| 7 | Combined short-read picture at `L < 400`; `X6'` closed there | **PROVED here from the two branches** (Theorem 4.1) |
| 8 | Shared verifier for the selector | **INTERFACE OBSERVATION with proof** (Lemma 4.2), not rebuilt into the composition |
| 9 | `R4` at `L >= 400` | **OPEN**: needs an `L`-uniform constant (and work bound) |
| 10 | Milestone 2, a general lower bound, Lean | **NOT CLAIMED** |

## 1. Setting

### 1.1 Benchmark (source facts)

This is the benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
and [composition3-promise-506.md](composition3-promise-506.md) Sec. 1. Fix
`L >= 2`. The truth class `C_506 = C_506(L)` consists of primitive circular
DNA words `S` over `{A,C,G,T}` of unknown length `h = |S| >= L` whose
own-length `L`-spectrum fibre is a singleton. Reads are `n` iid oriented
uniform-start length-`L` windows with 5% symmetric substitution:
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)`, where `K(a,a) = 19/20`
and `K(a,b) = 1/60` for `a != b`. The estimator receives `n, L, delta` and
the reads, never `h` or `B`.

`N*(B,L,delta)` is the minimax requirement of Definition P: the infimum of
`n` for which some estimator depending on `B, L, delta` has
`sup_{S in C_506, |S| <= B} Pr[output not a rotation of S] <= delta`. The
comparator knows `B`, not `h`.

### 1.2 Definition P and Definition V (source facts)

A branch `q = (H_q, N_q, out_q)` is **promise-certified** with constants
`C_0 >= 1`, `c_q` if `out_q` is `O(nL)` and uses a fixed deterministic
`O(nL)` verifier `VERIFY_u` such that, for every integer `u >= 3`:

* **(P-complete)** for every `S in H_q`, every `B >= |S|` and every
  `n >= N_q(B,L,u)` with `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns
  a `VERIFY_u`-verified certificate for a rotation of `S` with probability
  at least `1 - 2^-u`;
* **(P-sound)** for every `B >= L`, every `S in C_506` with `|S| <= B` and
  every `n >= C_0 N*(B,L,2^-u)`, `Pr[out_q returns a verified (g,C) with g
  not a rotation of S] <= 2^-u`.

`VERIFY_u` is part of the interface; no soundness is assumed of it. This is
Definition P/V of [composition3-promise-506.md](composition3-promise-506.md)
Sec. 3.2, audited in [composition3-audit-506.md](composition3-audit-506.md).

### 1.3 Regimes (source facts)

With `V = 3307/3136`, `D = 4^L` and `K = ceil(L sqrt(V^L))`,

```
K4 = max(64 K, ceil((D K L)^{1/4})),
R0 = {h = L}, R1 = {L < h < 6L/5}, R2 = {6L/5 <= h < K},
R3 = {K <= h < K4}, R4 = {h >= K4}.
```

The five sets partition `{h >= L}` (`X4`). `K >= 6L/5 > L` and
`K4 >= 64K > K`, and `K4^4 >= D K L` by definition. Thus `R4` is exactly
`{h >= 64K} cap {h^4 >= D K L}`.

### 1.4 The branch `F*` (from the parent note)

Fix `L >= 2` and `u >= 3`. Put `C_U = 2^13`, `a = u + 2L + 8`, and

```
U = max{ u0 in [0, n+L+1] : C_U u0^4 u <= nL }        (U = 0 if none).
```

`F*` on reads `Y_1..Y_n`:

1. **Guards.** If `n < 4`, `u > n`, `U < L`, `U < 64K`, or `D > n/4`,
   return `ABSTAIN`.
2. **Training estimates.** `n1 = floor(n/2)`. From the first `n1` reads
   compute the empirical window law `p_hat` and `z_w = (K^{-tensor L} p_hat)(w)`
   for every `L`-window `w`; put `u0 = K/U^2`.
3. **Support.** `A = {w : z_w > 2 u0}`. If `A` is empty or `> U`, or
   `sum_{w in A} z_w > 2`, or the de Bruijn graph of `A` is not weakly
   connected, return `ABSTAIN`. Let `z_min = min_{w in A} z_w`.
4. **Eligible lengths.** For `H = L,...,U` set `c_H(w) = floor(H z_w + 1/2)`
   for `w in A` and `0` outside. Call `H` eligible when `sum_w c_H(w) = H`,
   `c_H` is balanced at every de Bruijn vertex, and `|H z_min - 1| <= K/U`.
   If there are more than `5K` eligible `H`, return `ABSTAIN`.
5. **Certificate scan.** For each eligible `H` in increasing order, form the
   Euler spelling `g_H` of `c_H` (fixed tie order), set `C_H = (g_H, c_H)`,
   and run `VERIFY_u(C_H, Y_{n1+1}..Y_n, L)` of Sec. 1.5 on the **holdout**
   reads. Return the first accepted `(g_H, C_H)`, or `ABSTAIN` if none.

The only change from the parent note is that step 5 verifies on the `n2 =
n - n1 = ceil(n/2)` holdout reads instead of all `n` reads. Step 2-4 are
unchanged and use only the training block.

### 1.5 The verifier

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

Both sides are rational and the comparison is decided exactly. The
verifier is deterministic and uses `O(nL)` word-RAM work at fixed `L`. It
deliberately does not check that `g` is in `C_506`.

## 2. The holdout repair

### 2.1 Independence

**Lemma 2.1 (proved here).** Let `S in C_506`, `n >= 2`, `n1 = floor(n/2)`
and `n2 = n - n1`. Conditional on the training block `Y_1..Y_{n1}`, the
holdout block `Y_{n1+1}..Y_n` is iid with law `q_S`. Consequently the
candidate list of `F*` (a function of the training block) is independent of
the holdout block.

*Proof.* The `n` reads are iid with law `q_S`, and the two blocks are
disjoint coordinate sets, so they are independent; conditioning on one
leaves the other's law unchanged. The candidate list is determined by
`z`, which is determined by the training histogram. `[]`

**Corollary 2.2.** `n2 = ceil(n/2) >= n/2`.

*Proof.* `n2 = n - floor(n/2) = ceil(n/2) >= n/2`. The verifier checks
`2 n2 >= n` exactly for `n <= 10000`. `[]`

### 2.2 The candidate chain (source fact, parent note Lemma 4.1, audited)

**Lemma 2.3 (parent chain).** Let `L >= 2`, `u >= 3`, `S in C_506`,
`h = |S|`, `B >= h`, `U >= h`, guards of Sec. 1.4 pass and `U >= 64K`.
Let `E = {|z_w - c(w)/h| < u0 for all w}`, `u0 = K/U^2`. Then:

1. `Pr[E] >= 1 - 2^{-u-7}`;
2. on `E`, `A` is the exact support of `S`, `z_min` is attained at a
   count-one window, and `|z_min - 1/h| < u0`;
3. on `E`, `h` is eligible and `c_h = c`;
4. on `E`, every eligible `H` satisfies `|H - h| <= 2K`, and there are at
   most `4K+1 <= 5K` eligible lengths;
5. on `E`, for every eligible `H`, the rounded spectrum `c_H` is the
   own-length `L`-spectrum of a primitive word with singleton fibre; hence
   its Euler spelling `g_H` lies in `C_506`.

This is `short-read-long-genome-506.md` Lemma 4.1, re-derived and passed in
`short-read-long-genome-audit-506.md` Sec. 3. The Bernstein guard there uses
`n1 >= n/4` (from `n >= 4`) and `nL >= C_U U^4 u`. It uses the training block
only; the dense truth restriction is not used.

### 2.3 The per-pair certificate on the holdout

**Lemma 2.4 (proved here, with Lemma 2.1).** Fix `u >= 3`,
`A^2 = 2^13(u + K4 + L + 1)`, a truth `S in C_506` with `h = |S|`, and
`g in C_506` with `h_g = |g|`, `K_0 = KL(q_S||q_g)`, and let `c` be the
length-`L` window multiset of `g`. Run `VERIFY_u(g,c,.,L)` on `n2` iid reads
from `q_S`. Then:

1. if `g` is a rotation of `S`,
   `Pr[VERIFY_u accepts] >= 1 - 2^{-u-1}`;
2. if `g` is not a rotation of `S`,
   `Pr[VERIFY_u accepts] <= 2 exp(-min(3A^2/26, 3 n2 K_0/(52D)))`.

*Proof.* This is the per-pair algebra of `short-read-long-genome-506.md`
Lemma 5.2 (itself the audited short-read assembly with the `3/52` correction
and the `h_g <= K4` hypothesis removed), stated for `n2` iid reads. Part (1)
is Bernstein with `t_y = A sqrt(n2 q_S(y)) + A^2` and the union over `D`
values; the bound `2D exp(-A^2/2) <= 2^{-u-1}` uses
`A^2/2 = 2^12(u+K4+L+1) >= (u+1) ln 2 + ln(2D)` and does not involve `n2`.
Part (2) chooses `y` maximizing `(p_y-q_y)^2/q_y`, uses
`(p_y-q_y)^2/q_y >= K_0/D`, `s = sqrt(n2 q_y)`, `X = n2|p_y-q_y|`,
`X >= s sqrt(n2 K_0/D)`, the two cases `s^2 <= X` and `s^2 > X`, and the
case `X < 2(As+A^2)` which is excluded once `n2 K_0 >= 2^14 A^2 D`. `[]`

### 2.4 The branch with the doubled constant

**Theorem 2.5 (proved here).** Let `L >= 2`, `C0(L)` be the eight-term
constant of Sec. 2.5 and `C0'(L) = 2 C0(L)`. With the holdout verifier of
Sec. 1.4, `F*` is promise-certified with

```
H_q = R4,   C_0 = c_q = C0'(L),   N_q(B,L,u) = C0'(L) N*(B,L,2^-u),
```

in worst-case `O(nL)` word-RAM work.

*Proof.* Fix `S`, `B >= L`, `u >= 3` and `n >= C0'(L) N*(B,L,2^-u)`. Since
`C0'(L) >= C0(L)`, the guard arithmetic of the parent note Lemma 6.1 applies:
the guards pass on `R4` and `U >= h` whenever `U >= 64K` (and on `R4`,
`U >= 64K`). Write `n1 = floor(n/2)`, `n2 = n - n1`, so `n2 >= n/2`.

*Completeness on `R4`.* Fix `S in R4`, so `h >= K4`. By Lemma 2.3(1), `E`
holds with probability `>= 1 - 2^{-u-7}`; on `E`, `h` is eligible
(Lemma 2.3(3)), and the list has `M <= 5K` elements, all in `C_506` with
`h_g <= h+2K <= 2h` (Lemma 2.3(4),(5)). For a wrong candidate `g`,
`K_0 >= c_L/(4h^4)`. With `n2 >= n/2 >= C0 N*` and `X5(2)` (`B > L` because
`h >= K4 > L`),

```
n2 K_0 >= C0 (c_B B^4 u/L) c_L/(4h^4) >= C0 c_B c_L u/(4L) >= C0 kappa u.
```

The choices of the `2^27` and `52/3` entries then give
`Pr[VERIFY_u accepts g] <= 2^{-u-3}/M` (Lemma 2.4(2)). Independently,
Lemma 2.4(1) gives `Pr[VERIFY_u rejects h] <= 2^{-u-1}`. Hence
`Pr[no verified rotation] <= 2^{-u-7} + 2^{-u-1} + 2^{-u-3} <= 2^-u`.

*Soundness for every truth.* If a guard fails, the branch abstains. Else
`U >= h`. On `E` the list is as above. For a wrong `g`, one of the three
cases applies, exactly as in the parent note:

* `B > L`, `h >= 2K`: `h_g <= 2h` and
  `n K_0 >= C0' c_B h^4 u/L * c_L/(4h^4) = C0 c_B c_L u/(2L)`, so
  `n2 K_0 >= C0 c_B c_L u/(4L) >= C0 kappa u`;
* `B > L`, `h < 2K`: `h_g < 4K`, `K_0 >= c_L/(64K^4)` and
  `n >= C0' c_B L^3 u`, so `n2 K_0 >= C0 c_B c_L L^3 u/(64K^4) >= C0 kappa u`;
* `B = L`: `h = L`, `K_0 >= c_L/(L^2(L+2K)^2)` and
  `n >= C0' 10^{-8} L u`, so
  `n2 K_0 >= C0 10^{-8} c_L u/(L(L+2K)^2) >= C0 kappa u`.

In each case Lemma 2.4(2) gives `<= 2^{-u-3}/M` per wrong candidate; the
union over at most `M` candidates plus the `E` failure is at most `2^-u`.

*Work.* The training histogram, inverse tensor, event sweep, at most `5K`
roundings and spellings, and at most `5K` verifier calls are each `O(nL)` at
fixed `L`, with no factor depending on `B`, `delta` or `h` (parent note
Sec. 3.3). The holdout verifier sees `n2 <= n` reads. `[]`

**Remark 2.6 (the repair is load-bearing).** Without the holdout split, the
verifier reads the same block that selected the candidate list, so
conditional on the list the reads are not iid and Lemma 2.4 does not apply;
the audit Sec. 4.2 shows the training shift is not controlled by the
verifier threshold. The statements may still be true without the repair,
but they are not proved. The repair costs exactly the factor `2` in `C_0`
and `c_q`.

### 2.5 The constant `C0(L)`

With `c_B = 1/52500`,

```
kappa(L) = c_L * min( c_B/(4L), c_B L^3/(64 K^4), 10^{-8}/(L (L+2K)^2) ),

C0(L) = max( 573440000, 36, 16384, 23334,
             ceil(2^13 3 K4 60^L / (c_B L^3)),
             ceil(2^13 3 K4 60^L / (10^{-8} L)),
             ceil(2^27 3 K4 D / kappa),
             ceil((52 D/(3 kappa)) (K + 3/2)) ).
```

The entries `36`, `16384`, `23334` are harmless lower bounds not tied to a
step of the proof (audit Sec. 4.3); the other terms are the guard `U >= h`,
the two `s >= A` bounds, the `X >= 128 A s` bound and the Bernstein-exponent
bound. `C0(L)` is a positive integer depending on `L` only. The companion
script checks every defining inequality and the union-bound exponent for
`L = 2..399`, at `u = 3` where each is linear in `u`.

## 3. Uniformity on the finite scope

### 3.1 One constant for `L < 400`

**Definition 3.0.** `C0* = max_{2 <= L <= 399} C0'(L) = max_{2 <= L <= 399} 2 C0(L)`.

**Theorem 3.1 (proved here).** For every `L in {2,...,399}`, `F*` with the
holdout verifier is promise-certified with

```
H_q = R4,   C_0 = c_q = C0*,   N_q(B,L,u) = C0* N*(B,L,2^-u),
```

in `O(nL)` worst-case word-RAM work with a constant that is bounded on
`{2,...,399}`. Hence `F*` is (P-complete) on `R4` and (P-sound) for every
truth at every `L < 400`, with `n >= C0* N*`, and `C0*` is independent of
`B`, `delta`, `h` and the truth.

*Proof.* Fix `L < 400`. By Definition 3.0, `C0* >= C0'(L)`. A promise that
holds with constants `(C_0, c_q, N_q)` holds with any larger
`(C_0', c_q', N_q')`: the (P-complete) threshold only increases, and the
(P-sound) event probability is bounded at the smaller threshold. Apply
Theorem 2.5 at this `L`. The algorithm is the same for every `L` (it reads
`L` as input and computes `K, K4, D, U` from it), so one algorithm serves the
whole finite range. The work constant at each `L` is finite and depends on
`L` only; the maximum over the finite set is finite. `[]`

**Proposition 3.2 (finite check).** `C0*` is attained at `L = 399`,
`C0(399)` has 2598 bits, `C0*` has 2599 bits, and

```
C0* < 2^2599 < 2^4096.
```

In particular the `R4` soundness constant is far below the short-read
branch's `2^4096`. The script computes the exact value of `C0*`; only the
bound is recorded here.

*Proof.* Exact integer computation of `C0(L)` for `L = 2..399` with the
definitions of Sec. 2.5, in `verify_506_short_read_long_genome_final.py`
(block D, with the constants computed in blocks A-C). The computation uses
exact rational arithmetic and no floating point. `[]`

### 3.2 No `L`-uniform constant for all `L`

**Proposition 3.3 (proved here).** For every `L >= 2`,

```
C0(L) >= c L^2 (961/196)^L,     c = 2^27 3 (384/5) 210000 225/392 = 26091926323200000/7.
```

Hence `C0(L) -> infinity` and `C0'(L) -> infinity`. No single constant works
for all `L >= 2` with this construction.

*Proof.* `C0(L)` is at least its seventh term `2^27 3 K4 D/kappa`. We have
`K4 >= 64K >= 64 (6L/5) = 384L/5` (since `K >= 6L/5`), `D = 4^L`, and
`kappa <= c_L c_B/(4L) = (392/225)(28/31)^{2L}/(210000 L)`. Therefore

```
C0(L) >= 2^27 3 (384L/5) 4^L (210000 L) (225/392) (31/28)^{2L}
       = c L^2 (4 (31/28)^2)^L
       = c L^2 (961/196)^L,
```

and `961/196 > 1`. `[]`

The script checks `C0(L) >= c L^2 (961/196)^L` for `L = 2..399` and that
the right-hand side is strictly increasing. The divergence is the audit's
Sec. 4.4 observation, with the same mechanism.

### 3.3 Work

At each fixed `L` the work is `O(nL)` with a constant depending on `L` only
(parent note Sec. 3.3; audit Sec. 5). It is bounded on the finite range
`L < 400` because the range is finite. It is **not** bounded as
`L -> infinity`. Indeed, on a guard-passing input the training step touches
all `D = 4^L` windows, and `U >= 64K` forces
`nL >= C_U (64K)^4 u`; since `K^4 >= L^4 V^{2L}`, any `O(nL)` constant is at
least

```
4^L / (C_U 64^4 K^4 u) >= (4/V^2)^L / (C_U 64^4 L^4 u),
```

and `4/V^2 = 4 (3136/3307)^2 = 39337984/10936249 > 3`, so this diverges. The
audit's `2^{O(K4(L))}` scale with `K4(L) >= 384L/5 -> infinity` points the
same way.

### 3.4 Precise verdict on uniformity

On its own scope `{2,...,399}`, yes: `C0*` is a single finite absolute
constant, independent of `B`, `delta`, `h`, and `R4` at `L < 400` is closed
in the uniform sense over that finite range. This is **not** the `#506`
target's uniformity in `L` over all `L >= 2`: the target asks for one
algorithm with one constant for every `L`, while `C0(L)` and the work
constant diverge (Prop. 3.3, Sec. 3.3). The finite-range statement is a
fixed-`L` extension restricted to finitely many `L`; it is recorded here as
the finalization of the `R4` branch, not as milestone progress.

## 4. The combined short-read picture

### 4.1 The two branches

**Short-read branch (source facts, audited).** At each `L < 400`, the branch
of [short-read-branch-506.md](short-read-branch-506.md), audited in
[short-read-branch-audit-506.md](short-read-branch-audit-506.md), is
promise-certified on the finite home class `H(L) = R0 u R1 u R2 u R3` with
`C_0 = 2^4096`, `c_q <= 2^4140` (the note's `c_q = 2^4096` label is
corrected by the audit), and `O(nL)` work with an `L`-only constant. Its
(P-sound) covers every truth of length `<= B`, including `R4`; its home
class excludes `R4`.

**The `R4` branch (`F*`).** By Theorem 3.1, at each `L < 400`, `F*` is
promise-certified on `R4` with `C_0 = c_q = C0* < 2^2599`.

### 4.2 The combined constant

**Theorem 4.1 (proved here).** For every `L < 400`, the family

```
{ short-read branch on H(L) = R0 u R1 u R2 u R3,   F* on R4 }
```

is promise-certified with the single constants

```
C_0 = 2^4096,    c_q <= 2^4140,
```

and the home classes partition `C_506` (by `X4`). In particular `X6'` is
closed for `L < 400`, and all five home classes have (P-complete) on their
class and (P-sound) for every truth, with absolute constants on that finite
range.

*Proof.* `C0* < 2^2599 < 2^4096` (Prop. 3.2), so `2^4096` dominates the
soundness constant of both branches, and `2^4140` dominates their
completeness constants (the short-read branch's `c_q' <= 2^4140` and
`C0* < 2^2599`). Apply each branch's promise-certified theorem with the
larger constants; monotonicity as in Theorem 3.1. The home classes are
disjoint and cover `C_506` by `X4`. `[]`

### 4.3 The shared verifier

The selector `X3'` of [composition3-promise-506.md](composition3-promise-506.md)
Sec. 3.3 assumes one fixed `VERIFY_u`. The two branches do not use literally
the same predicate: both use the coordinate test with the same
`A^2 = 2^13(u+K4+L+1)`, but the short-read verifier
([short-read-branch-506.md](short-read-branch-506.md) Sec. 3.2) additionally
requires `L <= h_g < K4` and the singleton-fibre reconstruction, while the
`R4` verifier (Sec. 1.5) requires `L <= |g| <= n+L+1` and the integer
spectrum consistency.

**Lemma 4.2 (proved here).** On inputs with `L <= |g| <= n+L+1`, every
certificate accepted by the short-read verifier is accepted by the `R4`
verifier. Consequently:

1. `F*`'s promise proof is unchanged with the `R4` verifier;
2. the short-read branch's (P-complete) proof gives (P-complete) with the
   `R4` verifier;
3. the short-read branch's (P-sound) with the `R4` verifier follows from its
   proof, which bounds the probability that the branch returns a wrong word
   by the coordinate test alone (its Theorem 6.1), not by the extra clauses.

*Proof.* The short-read verifier's step 1 gives `L <= h_g`; under the stated
range `h_g <= n+L+1`. Its step 2 gives that `c` sums to `h_g` and is the
`L`-spectrum of `g`, which is the `R4` verifier's steps 1-2. Both then run
the same coordinate test with the same `A^2`. For (3), the short-read
branch returns only words from its home list and its (P-sound) bound is on
the event that the coordinate test passes for a wrong word; the `R4`
verifier can only reject more often than the short-read one on the extra
clauses, so the bound stands. `[]`

This is an interface observation; the full composition with the common
verifier is not rebuilt in this note.

### 4.4 What remains for `L >= 400` in `R4`

The exact gap is an `L`-uniform constant for `F*`'s soundness (and an
`L`-uniform work bound). Prop. 3.3 shows `C0(L) >= c L^2 (961/196)^L`, so no
finite constant can be extracted from this construction for all `L`. What
would close `R4` at `L >= 400` is one of:

* a different estimator/verifier for `R4` with `C_0` and work constant
  independent of `L` (the present dense-chain route has `D = 4^L` windows and
  a per-pair separation decaying like `(28/31)^{2L}`);
* a different regime argument that removes the `R4` promise obligation at
  large `L` (not available);
* a lower bound showing the target cannot be met, which is not claimed.

For the full composition at `L >= 400` one also needs the `L >= 400` clauses
of `X7'`-`X10'` (the `B*`, `B_R1*`, `B_gamma` branches exist only there and
their (P-sound) is open), and one fixed verifier across all branches. None of
these is settled here.

## 5. What is not claimed

* **Not milestone 2.** Only `X6'` on `R4` for `L < 400` is finalized; the
  other branches, the target `T` and the `L >= 400` range are not.
* **No `L`-uniform algorithm.** The constant and the work bound depend on
  `L`; Prop. 3.3 and Sec. 3.3 show they diverge.
* **No lower bound.** Nothing says `C0*` is necessary or that an
  `L`-uniform constant is impossible.
* **No Lean, no manuscript change.**
* **No claim about the dense selector's own (P-sound)** beyond what `F*`
  proves with the coordinate certificate.

## 6. Finite verifier

`python3 docs/research/verify_506_short_read_long_genome_final.py`
(standard library only; exact integers and `Fraction`s; a rigorous
`atanh(1/3)` bracket for `ln 2`; no Monte Carlo) checks for `L = 2..399`:

* **A-C** the regime arithmetic (`K >= 6L/5`, `K4 >= 64K`, `K4^4 >= D K L`),
  `c_L > 0`, `c_L >= 2^-130`, `kappa > 0`, and every defining inequality of
  `C0(L)` at `u = 3`, including the two guards, the two `s >= A` bounds, the
  `2^27` bound, the Bernstein exponent, verifier completeness and the
  `3A^2/26` union-bound exponent for `M <= 5K`;
* **D** the holdout arithmetic `2 ceil(n/2) >= n` for `n <= 10000`, the
  doubling `C0'(L) = 2 C0(L)` (and that at `n = C0'(L)` the holdout has
  `ceil(n/2) >= C0(L)` reads), and that
  `C0* = max_{L<400} C0'(L) < 2^2599 < 2^4096` is attained at `L = 399`;
* **E** `C0(L) >= c L^2 (961/196)^L` with the exact rational `c`, strictly
  increasing, hence `C0(L) -> infinity`.

The script checks finite arithmetic only; it is not a proof of the
analytical statements, and it does not re-check the audited imports.

## Ledger

* **Question.** Repair the `R4` branch `F*` at `L < 400` with the audit's
  holdout split, re-check the constants and union bound with the doubled
  `C0`, and settle whether a single finite absolute constant makes `F*`
  promise-certified on `R4` for every `L in {2,...,399}`; give an explicit
  bound and compare with the short-read branch's `2^4096`; state the
  combined short-read picture for `L < 400` and what `R4` still needs at
  `L >= 400`.
* **Result.** The holdout repair is valid and costs a factor `2`:
  `C0'(L) = 2C0(L)`. On `L in {2,...,399}` the single constant
  `C0* = max C0'(L)` works: `F*` is (P-complete) on `R4` and (P-sound) for
  every truth, independent of `B`, `delta`, `h`, in `O(nL)` work with an
  absolute constant on the finite range. `C0* < 2^2599 < 2^4096`, so `R4` at
  `L < 400` is closed in the uniform sense over that finite range. But
  `C0(L) >= c L^2 (961/196)^L -> infinity`, so this is not uniform in all
  `L`. Combined with the short-read branch (`R0`-`R3`, `C_0 = 2^4096`,
  `c_q <= 2^4140`), one constant `2^4096` covers all five home classes at
  `L < 400`. `R4` at `L >= 400` still needs an `L`-uniform constant and work
  bound.
* **Epistemic class.** Proved analytical results (the holdout independence,
  the doubled-constant promise theorem, the finite-scope uniformity, the
  divergence) conditional on audited imports (the dense training chain of
  `#550`/`#551` at their audited scopes, the `nstar` separation bounds,
  `X4`, `X5(2)`, `X5(3)`, Definition P/V, the short-read branch's audited
  statements); exact finite computations (companion script). Not a Lean
  result, not a uniform-in-all-`L` result, not milestone completion, no
  lower bound.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; oriented
  uniform-start reads of common length `L`; the comparator knows `B` but
  not `h`; the audited sources at their corrected statements; constants may
  depend on `L` on the finite range.
* **Evidence.** Lemmas 2.1, 2.4, Theorems 2.5, 3.1, 4.1, Prop. 3.2, 3.3,
  Lemma 4.2; the audited parent note and audit (by name); the audited
  documents linked in Sec. 1; `verify_506_short_read_long_genome_final.py`.
* **Failed approaches.** Verifying on the training reads without accounting
  for the conditioning (the audit's gap; it makes the per-pair bound
  inapplicable). Reading `C0(L)` as uniform in `L` because the range
  `L < 400` is finite: the finite max is absolute, but `C0(L)` diverges and
  the finite-range statement is not the target's `L`-uniformity. Treating
  the `(28/31)^{2L}` decay as harmless at large `L`.
* **Recommended next packet.** (i) An `L`-uniform `R4` branch or verifier,
  or a lower bound against one; the obstruction is the `D = 4^L` window
  space and the `(28/31)^{2L}` separation decay. (ii) Apply the same
  holdout/uniform treatment to `X7'`-`X10'` and rebuild the composition with
  one common verifier (Lemma 4.2). (iii) Independent audit of `C0*` and the
  holdout union bound.
* **Branch and commit.** `research/506-s49-r4fix-20261211`, based on
  `origin/optimal-noisy` at `b9eb267`; this note and its verifier are
  committed on it (signed).
