# Short-read home classes under one shared verifier, and the composition repairs (#506, milestone 2)

Status: **research note, audited PASS with local repairs (short-read-shared-verify-audit-506.md, 8708d12): at B = L the line n >= 2^4096 c_B L^3 u is false and the separate 10^-8 bound gives s >= A; tag 10 extends the ten-tag VERIFY_u as Definition V allows; u-uniformity holds for O(log n)-bit u**. Session
49, 2026-12-12, branch `research/506-s49-srfit-20261212`, based on
`origin/optimal-noisy` at `0921f1da` (which already contains
[shared-verify-composition-506.md](shared-verify-composition-506.md) and
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)).
It (i) adds the short-read home classes `R0`-`R3` at `L < 400` to the
shared verifier of the composition note by a fixed tag whose work is
`O(nL)` with an **absolute** constant, and proves `(P-complete)` and
`(P-sound)` for it under Definition P/V with the explicit constants
`C_0 = 2^4096` and `c_q = 2^4140`; (ii) applies the four composition-audit
open points (the dense `D^2 L` witness, the near-periodic `R2`
concentration/bias item, the `+1` integer ceiling, the loose `5/4` step);
and (iii) restates the composition theorem with the new coverage and one
explicit absolute `C = 2^4149`, listing exactly what remains open.
Exactly `epsilon = 1/20` symmetric substitution; no other noise rate; no
Lean; no manuscript change. Milestone 2 is **not** claimed: `R0`-`R3` at
`L >= 400` remain open (Sec. 5.5).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | A fixed tag `SHORT` for the short-read branch, `O(nL)` with an absolute constant on every input | **PROVED here** (Theorem 2.2, constant `2^1016`): the tag caps `L < 400`, where `D = 4^L <= 4^399` is absolute |
| 2 | `(P-sound)` of the short-read branch under the shared tag, every truth `\|S\| <= B`, explicit absolute `C_0` | **PROVED here** with `C_0 = 2^4096` (Theorem 2.4), re-deriving the audited source proof |
| 3 | `(P-complete)` on `H(L) = R0 u R1 u R2 u R3` at `L < 400`, explicit `c_q` | **PROVED here** with `c_q = 2^4140` (Theorem 2.5), using the audit's repaired certificate proof |
| 4 | The branch is promise-certified under Definition P with the shared `VERIFY_u` | **PROVED here** (Theorem 2.6): `H_q = H(L)`, `N_q = 2^4096 B^4 u/L`, `C_0 = 2^4096`, `c_q = 2^4140` |
| 5 | Dense `D^2 L` witness at `n = 4D` | **DEFECT CONFIRMED, REPAIRED** (Sec. 3): at `n = 4D`, `K4 > U`; at `n_0 = ceil(2 C_U K4^4 u/L)` the verifier is reached and the ratio diverges |
| 6 | Near-periodic `R2` concentration/bias item in Theorem 4.6's inline list | **APPLIED** (Sec. 4.3): added, with the `H_q subset R0` context |
| 7 | The `+1` integer ceiling in `N_A <= C N*` | **APPLIED** (Sec. 4.1): `N_A <= (2^4148+1) N* <= 2^4149 N*` |
| 8 | The loose `5/4` step | **APPLIED** (Sec. 4.2): `u+1+ln L <= (4/3)(u+ln L)`, so `c_V = 2 x 10^12` holds |
| 9 | Composition with the new coverage, one explicit absolute `C` | **PROVED here** (Theorem 5.2) with `C = 2^4149` on `{L < 400}` u `R4 u W_R1 u H_gamma3` |
| 10 | Composition on all truths | **CONDITIONAL** on `X7'`-`X10'` at `L >= 400` (Theorem 5.3); none is claimed |
| 11 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

## 1. Setting and sources

### 1.1 Benchmark and truth class (source facts)

As in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1:
`epsilon = 1/20` symmetric substitution, `K(a,a) = 19/20`,
`K(a,b) = 1/60` for `a != b`, `lambda = 14/15` so
`K = lambda I + (1-lambda) Pi` with `Pi = 11^T/4`. `C_506 = C_506(L)` is the
set of primitive circular DNA words `S` over `{A,C,G,T}` of length
`h = |S| >= L >= 2` whose own-length `L`-spectrum fibre is a singleton.
Reads are `n` iid uniform-start oriented length-`L` windows with per-
coordinate substitution,
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{i+r}, y_i)`. The estimator
receives `n, L, delta` and the reads, never `h` or `B`.
`N*(B,L,delta)` is the minimax read requirement of Definition P, whose
comparator knows `B` but not `h`.

### 1.2 Definition P and Definition V (source facts, quoted)

From [composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2
(audited in [composition3-audit-506.md](composition3-audit-506.md)):

**Definition V.** For every integer `u >= 3`, `VERIFY_u` is a fixed
deterministic predicate on `(C, Y_1..Y_n, L)` with worst-case `O(nL)`
word-RAM work; a branch run at exponent `u` returns `ABSTAIN` or a pair
`(g,C)` with `VERIFY_u(C, Y_1..Y_n, L) = accept`. No soundness is assumed
of `VERIFY_u`.

**Definition P.** A branch `q = (H_q, N_q, out_q)` with `out_q` in
worst-case `O(nL)` work and using `VERIFY_u` is promise-certified with
constants `C_0 >= 1`, `c_q` if

* **(P-complete)** for every `S in H_q`, `B >= |S|`, integer `u >= 3` and
  `n >= N_q(B,L,u)` with `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns
  a verified certificate for a rotation of `S` with probability
  `>= 1 - 2^-u`;
* **(P-sound)** for every `L >= 2`, `B >= L`, `S in C_506` with
  `|S| <= B`, integer `u >= 3` and `n >= C_0 N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

### 1.3 Regimes and thresholds (source facts)

With `V = 3307/3136`, `D = 4^L`, `b = ceil(log2 L)`,

```
K  = ceil(L sqrt(V^L)),     K4 = max(64 K, ceil((D K L)^{1/4})),
R0 = {h = L}, R1 = {L < h < 6L/5}, R2 = {6L/5 <= h < K},
R3 = {K <= h < K4}, R4 = {h >= K4}.
```

`R0`-`R4` partition `{h >= L}` (`X4`), and `L < 6L/5 <= K < K4`
([composition3-promise-506.md](composition3-promise-506.md) Sec. 4,
audited). The yardstick facts used are `X5(2)`
(`N* >= c_B B^4 t/L` for `B > L`, `c_B = 1/52500`), `X5(3)`
(`N* >= 10^-8 L(t + ln L)` at `B = L`) and `X2'(c)`
(`N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)`), all audited in
[composition3-audit-506.md](composition3-audit-506.md) and the notes cited
there. Write `H(L) = {S in C_506(L) : |S| < K4(L)}`; by `X4`,
`H(L) = R0 u R1 u R2 u R3` as sets over the length coordinate.

### 1.4 Sources read on `origin/optimal-noisy`

[shared-verify-composition-506.md](shared-verify-composition-506.md) and
its [audit](shared-verify-composition-audit-506.md);
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) and its
[audit](dense-long-read-sound-audit-506.md);
[short-read-long-genome-506.md](short-read-long-genome-506.md) with its
[audit](short-read-long-genome-audit-506.md) and
[short-read-long-genome-final-506.md](short-read-long-genome-final-506.md)
with its [audit](short-read-long-genome-final-audit-506.md);
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md);
[near-periodic-decline-506.md](near-periodic-decline-506.md) with
[near-periodic-decline-audit-506.md](near-periodic-decline-audit-506.md);
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md).
Where a note and its audit disagree, the audit's corrected statement is
used.

### 1.5 What this note adds

1. An additional tag `SHORT = 10` (extending the shared tag set
   `{0,...,9}` to `{0,...,10}`) of the shared `VERIFY_u` of
   [shared-verify-composition-506.md](shared-verify-composition-506.md)
   Sec. 2 that accepts the short-read branch's certificates at `L < 400`
   and rejects at `L >= 400`, with an absolute work constant
   (Theorem 2.2), and a promise-certification proof for it
   (Theorems 2.4-2.6).
2. A repair of the dense `F*` work witness (Sec. 3).
3. The three remaining audit repairs in the composition (Sec. 4).
4. The restated composition with `C = 2^4149` (Sec. 5).

## 2. The `SHORT` tag: `R0`-`R3` at `L < 400` under the shared verifier

### 2.1 Certificate and the tag check

A `SHORT` certificate is `C = (10, g, c, ())`: the shared core `c` is the
sparse length-`L` window multiset of `g`, and the payload is empty. The
tag check is the coordinate part of the short-read branch's verifier
([short-read-branch-506.md](short-read-branch-506.md) Sec. 3.2):

```
check_SHORT(g, c, Y_1..Y_n, L, u):
  1. if L >= 400: reject                                  # absolute cap
  2. h := |g|;  reject unless h < K4(L)                    # h >= L is in the envelope
  3. reject unless g is primitive
  4. compute the read histogram N_y, y in {A,C,G,T}^L;
  5. A^2 := 2^13 (u + K4(L) + L + 1);
     for every y in {A,C,G,T}^L:
        reject unless |N_y - n q_g(y)| <= A sqrt(n q_g(y)) + A^2;
  6. accept
```

The short-read branch's own verifier also checks that the spectrum graph has a
unique Eulerian circuit up to rotation. **The tag deliberately omits that
check**: it is not needed for either half of Definition P. `(P-sound)` is
proved from the coordinate test and `h_g < K4` alone, and a weaker tag only
makes `(P-sound)` easier; `(P-complete)` needs acceptance of the branch's own
output, which the coordinate test already gives on the good event. Keeping
the tag minimal also keeps its work and its proof free of a
matrix-tree/BEST implementation.

Here `q_g(y) = sum_w (c_w/h) prod_i K(w_i, y_i)` is computed from the
sparse `c`, never from a dense `4^L` vector; `A` is the fixed real
`sqrt(A^2)`. All comparisons are exact integer/rational comparisons after
clearing denominators and squaring (Sec. 6). The check is fixed: it
depends only on `(g,c,Y,L,u)`, not on a branch identity, `B` or `h`.

**Lemma 2.1 (what acceptance gives).** If `check_SHORT` accepts
`(g,c,Y,L,u)`, then (i) `L < 400`, `L <= |g| < K4(L)`; (ii) `g` is
primitive and `c` is the spectrum of `g` (enforced by the shared core); and
(iii) the coordinate test of step 5 holds for every `y`.

*Proof.* Immediate from the steps. `[]`

### 2.2 Work: `O(nL)` with an absolute constant

**Theorem 2.2.** `check_SHORT` runs in worst-case `O(nL)` word-RAM work
with the absolute constant `C_w = 2^1016`, uniformly in `L`, `n`, `u`, `g`,
`c` and the reads.

*Proof.* If `L >= 400` or the envelope fails, it rejects in `O(1)`. Assume
`L < 400`, so `D = 4^L <= 4^399 = 2^798`, and `n >= L` (envelope), so
`nL >= L^2 >= 4`.

*Step 3.* The primitive check on `h < K4 <= 2^209` costs `O(h log h)` =
an absolute constant.

*Step 5.* For each of the `D` words `y`, computing `q_g(y)` costs at most
`|support(c)| L <= h L < K4 L` rational multiplications, and the
comparison is `O(1)` word operations. Hence step 5 costs at most
`D (K4 L + 1) <= 2^798 (2^209 * 399 + 1) < 2^1016` word operations,
an absolute constant.

*Step 4.* The histogram costs `nL` word operations.

Total at most `nL + 2^1016 <= (1 + 2^1014) nL < 2^1016 nL`
(the middle step since `nL >= 4`). Numbers have `O(log n + L) = O(log n)`
bits, i.e. `O(1)` words. `[]`

### 2.3 `(P-sound)`: every truth, `C_0 = 2^4096`

The branch `out_q` is defined for every `L`: if `L >= 400` or `n < L` it
returns `ABSTAIN` at once. For `L < 400` it is the decoder of
[short-read-branch-506.md](short-read-branch-506.md) Sec. 3.1: it scans the
finite home list `[H]` of rotation classes in `C_506` with `h < K4`,
computes `R_g = max_y (|N_y - n q_g(y)| - A sqrt(n q_g(y)))`, takes
`g* = argmin R_g` (fixed tie order) and returns `(g*, (h_{g*}, n_{g*}(.)))`
if `R_{g*} <= A^2`, else abstains, wrapped as the shared certificate
`(10, g*, spectrum(g*), ())`. Its work is the histogram `O(nL)` plus a scan
of at most `|[H]| D K4 L <= 4^{K4} 4^L K4 L < 2^{2^211}` word operations,
independent of `n` (using `K4 <= 2^209`, `D <= 2^798` for `L < 400`), and
`nL >= 4` whenever it does not abstain at once; hence `O(nL)` with an
absolute constant on `L < 400`, and `O(1)` at `L >= 400`.

**Lemma 2.3 (separation; audited source).** Let `L >= 2`, `S in C_506`
with `h = |S|`, `g in H(L)` not a rotation of `S`. Then

```
KL(q_S || q_g) >= c_L/(h^2 h_g^2),      c_L = 2 lambda^2 (28/31)^{2L}.
```

This is Lemma 4.1 of [short-read-branch-506.md](short-read-branch-506.md),
whose assembly from the audited `nstar` bounds
[short-read-branch-audit-506.md](short-read-branch-audit-506.md) Sec. 3.1
confirms (the numeric display there is repaired to the exact
`4 lambda^2 (31/28)^4 = 923521/176400 > 1`). For `L < 400`,
`c_L >= 2^-130` (finite check, Sec. 6 block B).

**Theorem 2.4 (`(P-sound)`).** Let `L < 400`, `u >= 3`, `B >= L`, and
`S in C_506` with `|S| <= B`. For every `n >= 2^4096 N*(B,L,2^-u)`, the
probability that the branch returns a `SHORT`-verified `(g,C)` with `g`
not a rotation of `S` is at most `2^-u`.

*Proof.* For `L >= 400` the branch abstains and the tag rejects, so the
probability is `0`. Assume `L < 400` and fix such a `g in H(L)` (if the tag
accepts, Lemma 2.1 gives `h_g < K4`). Let `p = q_S`, `q = q_g`, `h = |S|`, `K0 = KL(p||q)`.
Choose `y` maximizing `(p_y-q_y)^2/q_y`; then
`(p_y-q_y)^2/q_y >= K0/D`. Put `s = sqrt(n q_y)` and
`X = n|p_y-q_y|`; then

```
X >= s sqrt(n K0/D).                                        (2.1)
```

*Lower bound on `n K0`.* If `B > L`, `n >= 2^4096 N* >= 2^4096 c_B B^4 u/L`,
and `c_B = 1/52500 >= 2^-16`, so with `h <= B`, `h_g < K4`,
`K0 >= c_L/(h^2 h_g^2) >= 2^-130/(B^2 K4^2)`:

```
n K0 >= 2^{4096-16-130} B^2 u/(L K4^2) >= 2^{3950} L u/K4^2 >= 2^{3532} u
```

because `L >= 2`, `u >= 3`, `K4^2 <= 2^418`. If `B = L`, then `h = L` and
`n >= 2^4096 * 10^-8 L(u + ln L) >= 2^4096 * 10^-8 L u`, so

```
n K0 >= 2^{4096} * 10^-8 * 2^-130 u/K4^2 >= 2^{3512} u.
```

In both cases, and `A^2 D <= 2^1022 u` (Sec. 6 block C), we get

```
n K0 >= 2^14 A^2 D.                                         (2.2)
```

*Also `s >= A`.* By `q_y >= (1/60)^L` and `n >= 2^4096 c_B L^3 u` (both
cases), `s^2 = n q_y >= 2^4096 * 2^-16 * L^3 u * 60^{-L} >= A^2` (Sec. 6
block C; `60^L <= 2^{6L}` and `L < 400`).

*Case analysis.* If `X >= 2(As+A^2)`, then on acceptance
`|N_y - n p_y| >= X - As - A^2 >= X/2`, and Bernstein gives
`P[accept g] <= 2 exp(-X^2/(8 n p_y + (4/3)X))`. Using `n p_y <= s^2 + X`
and (2.1)-(2.2): if `s^2 <= X` the exponent is
`>= 3X/52 >= 384 A^2/52 >= 6A^2`; if `s^2 > X` it is
`>= 2^14 A^2 * 3/52 >= 900 A^2 >= 6A^2`. If
`X < 2(As+A^2) <= 4As`, this contradicts `X >= 128 As` from (2.1)-(2.2).
Hence `P[accept g] <= 2 exp(-6A^2) <= 2^{-u-1}/4^{K4}` because
`6A^2 >= (u+2) ln 2 + K4 ln 4` (Sec. 6 block C). There are at most
`4^{K4}` home words; the union bound gives `2^{-u-1}`. `[]`

### 2.4 `(P-complete)` on `H(L)`, `c_q = 2^4140`

**Theorem 2.5 (`(P-complete)`).** Let `L < 400`, `u >= 3`, `S in H(L)`,
`B >= |S|`, and `n >= N_q(B,L,u) = 2^4096 B^4 u/L`. Then the branch returns
a `SHORT`-verified certificate for a rotation of `S` with probability at
least `1 - 2^-u`. Moreover
`N_q(B,L,u) <= 2^4140 N*(B,L,2^-u)`.

*Proof.* *The comparison `c_q`.* If `B > L`,
`N* >= c_B B^4 u/L` gives `N_q/N* <= 2^4096/c_B = 2^4096 * 52500 < 2^4112`.
If `B = L`, `N* >= 10^-8 L(u + ln L) >= 10^-8 L u` gives
`N_q/N* <= 2^4096 L^2 10^8 <= 2^4096 * 400^2 * 10^8 < 2^4140`
(`10^8 * 400^2 = 1.6 x 10^13 < 2^44`). Hence
`c_q = 2^4140` works.

*The certificate.* For a wrong home `g`, let `E_g` be the event that `g`
passes the coordinate test. On `E_g`, the calculation of Theorem 2.4
applies with `n = N_q` instead of `n >= C_0 N*`: it uses only `h <= B`,
`h_g < K4`, `h >= L`, and

```
n K0 >= 2^4096 c_L B^2 u/(L K4^2) >= 2^3548 u >= 2^14 A^2 D,
```

so by the same case analysis `P[E_g] <= 2 exp(-6A^2) <= 2^{-u-1}/4^{K4}`.
The union over at most `4^{K4}` home words gives `P[some wrong E_g] <=
2^{-u-1}`.

Independently, for the truth `S` the coordinate certificate fails with
probability at most `2D exp(-A^2/2) <= 2^{-u-1}`: `N_y ~ Bin(n, q_S(y))`
and Bernstein with `t_y = A sqrt(n q_S(y)) + A^2` gives
`2 exp(-t_y^2/(2(nq+t_y/3))) <= 2 exp(-A^2/2)` by the exact algebra
`t^2 - (A^2/2)(2x^2 + 2xA/3 + 2A^2/3) = (5/3)A^3 x + (2/3)A^4 >= 0`
for `x = sqrt(nq)`, and `A^2/2 >= (u+2) ln 2 + L ln 4` (Sec. 6 block C).

On the complement (probability `>= 1-2^-u`), `R_S <= A^2` and no wrong
home word passes the coordinate test. Since `g*` minimizes `R`,
`R_{g*} <= R_S <= A^2`, so `g*` is accepted; if `g*` were not a rotation of
`S` it would be one of the `E_g`, a contradiction. The returned certificate
is a home word with its spectrum and is primitive, so
`check_SHORT` accepts it; the envelope holds because `n >= N_q >= 2^4096`
and `h_g < K4 <= 2^209 <= n+L+1`. `[]`

### 2.5 Promise certification under the shared verifier

**Theorem 2.6.** The short-read branch (defined for all `L`, abstaining
at `L >= 400`) is promise-certified in the sense of Definition P under the
shared `VERIFY_u` with the `SHORT` tag, with home class the union over
`L < 400` of `H(L)`, i.e.

```
H_q = {S : L < 400, |S| < K4(L)} = R0 u R1 u R2 u R3 at L < 400,
N_q(B,L,u) = 2^4096 B^4 u/L,   C_0 = 2^4096,   c_q = 2^4140,
```

and `out_q` in `O(nL)` word-RAM work with an absolute constant (the scan
is `< 2^{2^211}` word operations independent of `n`, and the tag is
Theorem 2.2).

*Proof.* `out_q` work is Sec. 2.3 (the scan is `2^{O(K4)} nL` with
`K4 <= 2^209`); the tag work is Theorem 2.2. `(P-sound)` is Theorem 2.4,
`(P-complete)` is Theorem 2.5, and `N_q <= c_q N*` is the second half of
Theorem 2.5. `[]`

### 2.6 Why not the observed-window shortcut

The audit of the shared verifier notes that the coordinate predicate is
"decided by the at most `n` observed words: when `N_y = 0` the inequality
holds automatically since the right side is non-negative". That shortcut
is **not valid**: the inequality at `N_y = 0` reads `n q <= A sqrt(n q) +
A^2`, which fails once `sqrt(n q) > A(1+sqrt 5)/2`.

*Explicit counterexample (exact, Sec. 6 block F).* `L = 2`, `u = 3`,
`K4(2) = 192`, `A^2 = 2^13 * 198 = 1622016`, `g = AA`,
`q_{AA}(AA) = (19/20)^2 = 361/400`, `n = 10^7`, and a read histogram with
`N_{AA} = 0` (e.g. every read is `CC`). Then
`n q = 9025000 > A sqrt(9025000) + A^2` (the left side minus the right
side is positive, exactly checked). So a test that only examines observed
windows is a strictly weaker predicate, and the coordinate proof does not
transfer to it without a separate argument for unobserved `y`. The
absolute-constant route of this section avoids the issue entirely.
The audit's main conclusion on the `Omega(D)` loop is unaffected.

### 2.7 Why the tag needs the `L < 400` cap

At `n = L`, `nL = L^2` while `D = 4^L > L^2` for every `L >= 2`. A tag
that computes `q_g` on all `D` words at every `L` therefore costs
`Omega(4^L)` on a legal input, which is not `O(nL)` with any fixed
constant. The cap `L < 400` is what turns `4^L` into an absolute constant
(`4^399 = 2^798`). This is a statement about this tag, not a lower bound
against other verifiers (see
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
Sec. 3).

## 3. The dense `D^2 L` witness: defect and repair

### 3.1 The defect at `n = 4D`

**Proposition 3.1.** At `n = 4D` and `u >= 3`, with
`U = max{u0 in [0,n+L+1] : C_U u0^4 u <= nL}`, `C_U = 2^13`, one has
`K4 > U`.

*Proof.* `K4^4 >= D K L` by definition. `U^4 <= nL/(C_U u) = 4DL/(C_U u)`.
Hence `(K4/U)^4 >= D K L C_U u/(4 D L) = C_U K u/4 = 2048 K u > 1`. `[]`

So the sentence in [dense-long-read-sound-506.md](dense-long-read-sound-506.md)
Sec. 7 that "on a dense truth `h <= U` the verifier is reached" at `n = 4D`
is not established: no `R4` truth has `h <= U`. The corrected inequality
and the divergence conclusion are independent of this and stand.

### 3.2 The repaired witness

**Proposition 3.2.** Let `L >= 2`, `u >= 3` and
`n_0 = ceil(2 C_U K4^4 u/L)`. Then at `n = n_0`:

1. the `F*` guards pass (`n_0 >= 4`, `u <= n_0`, `U >= L`, `U >= 64K`,
   `D <= n_0/4`);
2. the dense truth `S = A^{K4-1} C` (which is in `C_506` by Lemma 3.3 and
   has `h = K4 in R4`) satisfies `h <= U`, so the verifier is reached;
3. the verifier's work divided by `n_0 L` is at least

```
   min( (D/K^2)^2 L/(48 C_U 65^4 u),  D/(48 C_U K u) )  ->  infinity.
```

*Proof.* (2) `n_0 L >= 2 C_U K4^4 u`, so every integer `<= 2^{1/4} K4`
satisfies the defining inequality of `U`; in particular `K4` itself does
(`K4 <= 2^{1/4} K4`), and `K4 <= n_0 + L + 1`, so `U >= K4`.
(1) `n_0 >= 2 C_U K4^4 u/L >= 2 C_U (D K L) u/L = 2 C_U D K u >= 4`;
`u <= n_0`; `U >= K4 >= 64 K >= L`. For the `D` guard,
`n_0/4 >= C_U K4^4 u/(2L) >= C_U D K u/2 >= D`.
(3) `K4 = max(64K, ceil((DKL)^{1/4})) <= 65K + (DKL)^{1/4}
<= 2 max(65K, (DKL)^{1/4})`, so `K4^4 <= 16 max(65^4 K^4, DKL)`.
Also `n_0 <= 2 C_U K4^4 u/L + 1 <= 3 C_U K4^4 u/L`. The verifier computes
`q_g` over all `D` windows by the `D`-by-`D` channel tensor, `D^2 L` work
(source: [short-read-long-genome-506.md](short-read-long-genome-506.md)
Sec. 3.3, as quoted in the dense note). Hence

```
work/(n_0 L) >= D^2 L/(n_0 L) = D^2/n_0 >= D^2 L/(3 C_U K4^4 u)
             >= min( D^2 L/(48 C_U 65^4 K^4 u), D^2 L/(48 C_U D K L u) )
             = min( (D/K^2)^2 L/(48 C_U 65^4 u), D/(48 C_U K u) ).
```

`D/K^2 = 4^L/(L^2 V^L) = (4/V)^L/L^2 -> infinity` and
`D/K = 4^L/(L V^{L/2}) -> infinity`, so both terms diverge as
`L -> infinity` at fixed `u`. `[]`

**Lemma 3.3.** For every `h >= L >= 2`, `S = A^{h-1} C` lies in `C_506`.

*Proof.* The `L`-windows are `A^L` with multiplicity `h-L` and the `L`
distinct words `A^{L-1}C, A^{L-2}CA, ..., C A^{L-1}` with multiplicity 1.
The spectrum graph is the loop `A^{L-1} -> A^{L-1}` with multiplicity
`h-L` plus the path through the `C`-windows from `A^{L-1}` back to
`A^{L-1}`; it is connected and Eulerian. Every Eulerian circuit must
traverse the path once and the loop `h-L` times, all loops at the single
vertex `A^{L-1}`, so there is exactly one circuit up to rotation. `S` is
primitive because it has exactly one `C`. `[]`

### 3.3 What is unchanged

The dense note's Theorems 5.1/6.1 and `C0 = 2^42` are untouched. The audit
repairs 1-4, 6, 7 of the shared-verify note stand; only the replacement
witness of repair 5 is corrected here (and `n = 4D` remains the correct
place for the separate `D/(nL) = 1/(4L)` direction check).

## 4. The composition repairs

### 4.1 The `+1` integer ceiling

`N*` is an infimum over real read counts, while the estimator's read count
is an integer. If error `<= delta` holds for every `n >= C N*`, then

```
N_A <= ceil(C N*) <= C N* + 1 <= (C+1) N* <= 2 C N*
```

where the last two steps use `N* >= 1` and `C >= 1`. `N* >= 1` is audited:
`A^{L-1}C` and `A^{L-1}G` are distinct rotation classes in `C_506`, so a
read-free estimator errs with probability at least `1/2 > 1/8 >= delta`
([dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
Sec. 1, repair 2). Hence the final constant of this note is
`2^4149 = 2 * 2^4148`, not `2^4148`.

### 4.2 The loose `5/4` step

The alignment branch justifies `c_V = 2 x 10^12` by
`14000L(u+1+ln L) <= 14000 (5/4) L(u+ln L)`
([alignment-promise-check-506.md](alignment-promise-check-506.md) Sec. 3).
The `5/4` factor is false at `u = 3`, `L = 2`:
`4 + ln 2 = 4.693... > (5/4)(3 + ln 2) = 4.616...` (exact with a rational
bracket for `ln 2`, Sec. 6 block G). The correct elementary bound is

```
u + 1 + ln L <= (4/3)(u + ln L)      for u >= 3, L >= 2,
```

because it is equivalent to `1 <= (u + ln L)/3`, and `u + ln L >= 3`.
Therefore

```
14000(u+1+ln L) <= (4/3) 14000 (u+ln L) <= 2 x 10^12 (u+ln L),
```

and with `N* >= 10^-8 L(u+ln L)`,
`N_V <= 2 x 10^12 N*`. The constant is unchanged; only the displayed
sufficient condition is tightened.

### 4.3 The near-periodic `R2` obligation

[near-periodic-decline-506.md](near-periodic-decline-506.md) Sec. 4 lists
the open pieces of that route as: the **marginal band**, the
**high-frequency total `>= 2`** case, the **`R2` concentration/bias
control under selection** (`(H-NOBIAS)` + `(H-CONC)`), and full
`(P-sound)`. The shared-verify note's Theorem 4.6 inline parenthetical
named only the first two; the restated theorem below names all four. Also,
`H_q^NP` as defined in Sec. 3.0 does not by itself force `h = L`: the
near-periodic branch is a `B = L` branch, so its composed home class is
`H_q^NP cap R0`, and only that intersection is inside `R0`.

## 5. The restated composition

### 5.1 The family and the constants

At `L < 400` the selector schedules `G*` (tag 0) as in
[shared-verify-composition-506.md](shared-verify-composition-506.md) and
`SHORT` (tag 10) **unconditionally** (no dispatch gate: its work is
`O(nL)` with an absolute constant, Sec. 2.3, and its affordability at the
promise scale is Lemma 5.1). At `L >= 400` it schedules `G*`, `B_R1*`
(tag 1) and `B_gamma3` (tag 5) as there. The
conditional completion additionally allows one branch each for `X7'`
(`R3`), `X8'` (`R2 \ H_gamma3`), `X9'` (`R1 \ W_R1`) and `X10'` (`R0`); the
near-periodic branch is an optional `B = L` route inside `R0`. The family
has `k <= 8` (or `k <= 9` with near-periodic), and the selector uses the
fixed design value `s = 4`, `u = ti + 4` (`2^4 = 16 >= k+1`).

Branch constants used (`C_0`, `c_q`): `G*` `2^42`, `2^42`; `B_R1*`
`10^8`, `215040000`; `B_gamma3` `10^13`, `1.4 x 10^13`; `SHORT`
`2^4096`, `2^4140`; near-periodic `3.31 x 10^10`, `3.15 x 10^11`; the
conditional branches are assumed inside the envelope `1.4 x 10^13`. The
dispatch constants are `G = 10^9`, `G_= = 10^5`, `c_B = 1/52500`,
`c_= = 10^-8`.

**Lemma 5.1 (constant bookkeeping; exact).** `C_0^comp = 2^4148`
satisfies `C_0^comp >= 125 C_0,q`, `125 c_q` for every scheduled branch,
`C_0^comp >= (4/3) G/c_B = 7 x 10^13`, and
`C_0^comp >= 4 G_=/c_= = 4 x 10^13`.

*Proof.* `125 * 2^4140 < 2^4147 < 2^4148` since `125 < 2^7`; all other
`125 *` terms are at most `125 * 2^42 < 2^49` or `125 * 1.4 x 10^13 =
1.75 x 10^15 < 2^51`; `125 * 2^4096 < 2^4103`; the dispatch terms are
`7 x 10^13` and `4 x 10^13`, far below `2^4148`. Exact checks in Sec. 6
block A. `[]`

### 5.2 Unconditional coverage with the new tag

**Theorem 5.2 (unconditional on `U_aud'`).** Let

```
U_aud' = {L < 400} u R4 u W_R1 u H_gamma3.
```

For every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506` with
`|S| <= B` and `S in U_aud'`, and every `n >= 2^4148 N*(B,L,delta)`, the
selector of Sec. 5.1 returns a rotation of `S` with probability at least
`1 - delta`, in worst-case `O(nL)` word-RAM work. Hence the least integer
read count with error `<= delta` satisfies
`N_A <= ceil(2^4148 N*) <= (2^4148+1) N* <= 2^4149 N*` (Sec. 4.1).

*Proof.* `t = log2(1/delta) >= 3`, `ti = ceil(max(3,t))`, `u = ti+4`,
`t <= ti <= t+1`, so `u - t <= 5` and `5^{ceil((u-t)/2)} <= 125`.
By Lemma 5.1 and `n >= 2^4148 N*(B,L,t)`, every scheduled branch has

```
N_q <= c_q N*(B,L,2^-u) <= 125 c_q N*(B,L,t) <= 2^4148 N* <= n,
C_0,q N*(B,L,2^-u) <= 125 C_0,q N* <= 2^4148 N* <= n,
```

using `X2'(c)`; the dispatch guards are inactive by `X1'` and
`C_0^comp c_B >= (4/3)G`, `C_0^comp 10^-8 >= 10^5 * 4` (Lemma 4.2 of
[shared-verify-composition-506.md](shared-verify-composition-506.md)
repeats verbatim with `C_0^comp`). The truth `S` lies in some home class:
at `L < 400`, `h < K4` gives `S in H(L)` (`SHORT`) and `h >= K4` gives
`S in R4` (`G*`); at `L >= 400`, by `U_aud'` and the coverage
`W_R1 subset R1`, `H_gamma3 subset R2`, `R4`. Let `q*` be that branch.
The selector errs only if some scheduled branch returns a verified wrong
word (probability `<= k 2^-u` by `(P-sound)`) or `q*` returns no verified
rotation (`<= 2^-u` by `(P-complete)`). Total
`(k+1)2^-u <= 16 * 2^{-ti-4} = 2^{-ti} <= 2^{-t} = delta`. Work is one
call and one verification per branch, `O(nL)` by Theorem 2.2 and the branch
work sections. `[]`

### 5.3 Conditional completion on all truths

**Theorem 5.3 (conditional).** Assume that at every `L >= 400` the
following obligations are supplied by branches fitting the shared
verifier with constants in the envelope of Lemma 5.1:

* `X7'`: `(P-complete)` and `(P-sound)` on the full `R3` home class;
* `X8'`: `(P-complete)` and `(P-sound)` on `R2 \ H_gamma3`;
* `X9'`: `(P-complete)` and `(P-sound)` on `R1 \ W_R1`;
* `X10'`: `(P-complete)` and `(P-sound)` on `R0`.

Then for every `L >= 2`, `B >= L`, `0 < delta <= 1/8`, every `S in C_506`
with `|S| <= B`, and every `n >= 2^4148 N*(B,L,delta)`, the selector
returns a rotation of `S` with probability at least `1 - delta`, in
`O(nL)` work, and `N_A <= 2^4149 N*` by Sec. 4.1.

*Proof.* At `L < 400` Theorem 5.2 applies. At `L >= 400`, `R0`-`R4`
partition `{h >= L}` and each is covered: `R4` by `G*`, `R1` by
`B_R1*` on `W_R1` and `X9'` on the complement, `R2` by `B_gamma3` on
`H_gamma3` and `X8'` on the complement, `R3` by `X7'`, `R0` by `X10'`.
The union bound and work are as in Theorem 5.2. `[]`

The near-periodic route can replace `X10'` only on `H_q^NP cap R0`; its
remaining pieces (Sec. 4.3) are not needed if `X10'` holds, but they are
part of that route.

### 5.4 Corollary at `B = L` (unchanged scope)

With `B = L`, `H_V` contributes only its `L <= 9` part (the rest is
`(H) cap R1`, and `R1` forces `h > L`); the substantive `B = L` coverage
outside `L < 400` is ACAG's (`L >= 1600`). The `C_BL = 3 x 10^14` bound of
[shared-verify-composition-506.md](shared-verify-composition-506.md)
Corollary 4.5 is unaffected; with `L < 400` now covered, the `B = L` slice
is unconditional for `L < 400` by Theorem 5.2.

### 5.5 What remains open (exact list)

* **`R0`-`R3` at `L >= 400`:** `X7'` (`R3`), `X8'` (`R2 \ H_gamma3`),
  `X9'` (`R1 \ W_R1`) and `X10'` (`R0`), each with `(P-complete)` on its
  full home class and `(P-sound)`. This is the only gap in coverage left by
  Theorem 5.3.
* **`R4`:** covered at every `L >= 2` by `G*` (Theorems 5.1/6.1 of the
  dense note), so it is not in this list.
* **Near-periodic route** (`B = L`, `H_q^NP cap R0`): the marginal band,
  the high-frequency total `>= 2` case, the `R2` concentration/bias
  control under selection, and full `(P-sound)`
  ([near-periodic-decline-506.md](near-periodic-decline-506.md) Sec. 4).
* **The shared verifier is not sound by itself:** acceptance never implies
  correctness; each branch keeps its own `(P-sound)`.
* **Lean and manuscript:** nothing here is formalized or changed.
* **Audit:** this note and its verifier have not been independently
  audited.

## 6. Finite verifier

`python3 docs/research/verify_506_short_read_shared_verify.py` (standard
library only; exact integers and `Fraction`s; a rigorous rational bracket
for `ln 2`; no Monte Carlo) checks:

* **A** the constant bookkeeping of Lemma 5.1 exactly, and
  `2^4148 + 1 <= 2^4149`, `125 * 2^4140 < 2^4148`;
* **B** for `L = 2..399`: `K`, `D`, `K4` by exact integer square/fourth
  roots; the ordering and the regime boundary; `K4 <= 2^209`,
  `D <= 2^798`, `c_L >= 2^-130` (exact integer inequality);
* **C** for `L = 2..399` at `u = 3`: the soundness and completeness
  constant inequalities `nK0 >= 2^14 A^2 D` in the `B > L` and `B = L`
  forms, `s >= A`, `A^2 D <= 2^1022 u`, and
  `6A^2 >= (u+2) + 2K4` (which implies the logarithmic form since
  `ln 2 < 1`, `ln 4 < 2`);
* **D** `c_q' = 2^4096 max(52500, 10^8 * 400^2) <= 2^4140` and the
  `N_A` ceiling arithmetic;
* **E** the dense witness: `K4 > U` at `n = 4D` for `L = 2..399`; the
  repaired `n_0` gives `U >= K4` and `D <= n_0/4`; both divergence terms
  exceed 1 for `L >= 50` and exceed `2^{L/8}` at `L = 100,200,399`;
* **F** the unobserved-window counterexample of Sec. 2.6 exactly, and the
  `SHORT` tag on exhaustive small cases (`L = 2`, `|g| <= 6`; `L = 3`,
  `|g| <= 5`): with the histogram `N = c` the tag accepts exactly the
  primitive words with `|g| < K4(L)`, rejects the `h`-cap and `L`-cap test
  words, and the coordinate test flips under an injected deviation;
* **G** the tightened `5/4` step: `4 + ln 2 > (5/4)(3 + ln 2)` with the
  rational bracket, and `3 <= u + ln L` at `u = 3`, `L = 2`;
* **H** `A^{h-1}C in C_506` (primitive, fibre size 1) for `L = 2..4`,
  `L <= h <= 8`.

The script checks finite arithmetic and small instances; the analytical
steps are the proofs above and the audited branch theorems.

## Ledger

* **Question.** Can the short-read home classes `R0`-`R3` at `L < 400` be
  certified by one fixed `O(nL)` absolute-constant tag of the shared
  verifier, with explicit absolute `C_0` and `c_q`; and can the
  composition audit's four open points be repaired, giving one restated
  composition theorem with an explicit absolute `C` and an exact list of
  what remains?
* **Result.** Yes: the `SHORT` tag of Sec. 2 is fixed, deterministic,
  `O(nL)` with constant `2^1016`, and the branch is promise-certified under
  it with `H_q = R0 u R1 u R2 u R3` at each `L < 400`, `C_0 = 2^4096`,
  `c_q = 2^4140`. Hence at `L < 400` all of `C_506` is covered
  unconditionally (`SHORT` for `R0`-`R3`, `G*` for `R4`). The dense
  `D^2 L` witness is repaired at `n_0 = ceil(2 C_U K4^4 u/L)`; the
  near-periodic `R2` item, the `+1` ceiling and the `5/4` step are applied.
  The composition is restated with `C = 2^4149`; what remains is exactly
  `R0`-`R3` at `L >= 400` (plus the optional near-periodic pieces).
* **Epistemic class.** New analytical proofs conditional on audited
  imports at their scopes (Definition P/V, `X2'`, `X4`, `X5(2)`, `X5(3)`,
  the `nstar` separation bounds, the short-read branch's audited
  soundness and repaired completeness); exact finite computations in the
  companion script. Not a Lean result, not an audit, not milestone 2, no
  lower bound.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  single-strand oriented uniform-start common-length reads;
  `N*` with a comparator that knows `B` but not `h`; `t >= 3`; Definition
  P with Definition V; the audited branch statements at their corrected
  scopes; `k <= 16` design cap with every scheduled call enumerated.
* **Evidence.** The proofs of Secs. 2-5; the audited notes of Sec. 1.4;
  `verify_506_short_read_shared_verify.py`.
* **Failed approaches.** An `L`-uniform all-window tag
  (`4^L > nL` at `n = L`). The observed-window-only test (the inequality
  is not automatic at `N_y = 0`; explicit counterexample). Reading
  `C_0` and `c_q` as the same constant. The `n = 4D` dense witness
  (`K4 > U`). The source's `5/4` step at `u = 3`, `L = 2`. Treating
  `C_BL` or the `B = L` V-branch as covering `H_V` at `B = L`.
* **Recommended next packet.** (i) `X7'`/`X8'`/`X9'`/`X10'` at `L >= 400`
  with certificates fitting the shared verifier, starting from the
  short-read branch's absolute-constant method: it already covers these
  regime classes at `L < 400`, and the only obstruction past 400 is the
  `4^L` all-window loop (a sparse or observed-window certificate with a
  proved bound for unobserved windows would remove it). (ii) Independent
  audit of this note, especially Theorems 2.2-2.6 and the constants of
  Sec. 5.
* **Branch and commit.** `research/506-s49-srfit-20261212`, based on
  `origin/optimal-noisy` at `0921f1da`; this note and its verifier are
  committed on the branch (signed).
