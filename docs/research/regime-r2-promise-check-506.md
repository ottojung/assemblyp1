# R2 promise self-check: the B-scaled certificate and the composite Chernoff gap (#506)

Status: **research note, partial result, independently audited** in
[regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md):
the (P-complete) R2 branch on `W_band`, the Chernoff benchmark and the
exact-window bounds pass with repairs, and the exact refutation `(0011, 01)`
passes. **Failures and gaps:** the balanced second-moment condition is a
hypothesis, not established (`a = 4` fails on the exact class pair
`q_01, q_0011`, ratio about `5.27` at `s = 1`); Lemma 4.1 needs
`Z = log(Q'/Q)`; the composite statement (6.1) is necessary but not
sufficient, quantifies `g` only over `W_band`, and its `kappa` is dangling;
a KL bound such as `(US)` does not lower-bound the Chernoff information.
Earlier status: **research note, partial result, not audited**, session 49,
2026-12-11,
branch `research/506-s49-mbcheck-20261211`. No Lean formalization, no
manuscript claim, no milestone completion. It builds on
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P and the regimes `R0`-`R4`),
[composition-506.md](composition-506.md) with
[composition-audit-506.md](composition-audit-506.md),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
(the R2 decoder on `W_band`), and the separation notes
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md),
[nstar5-cross-length-separation-506.md](nstar5-cross-length-separation-506.md)
with [nstar5-audit-506.md](nstar5-audit-506.md), and
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md) with
[nstar7-audit-506.md](nstar7-audit-506.md), under the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite verifier:
[`verify_506_regime_r2.py`](verify_506_regime_r2.py) (standard library only;
exact integer/`Fraction` arithmetic except the explicitly labelled
floating-point logarithms).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | R2 decoder on `W_band` and the `O(nL)` work bound | **PROVED** (imported audited theorem plus this note's certificate check, Sec. 3) |
| 2 | (P-complete) for `H_q = W_band` at `N_q = 192 B^4 t / L` | **PROVED** (Sec. 3.3) |
| 3 | (P-sound) for all `S in C_506`, `|S| <= B`, at `C_0 N*` | **OPEN**. Proved below only for the pairwise oracle test (Sec. 4), not for an implementable self-check |
| 4 | Candidate-only score self-check with a B-scaled threshold | **REFUTED exactly**: a class pair with *identical* score distributions (Sec. 5.1, Prop. 5.1) |
| 5 | Exact-window / Hamming-ball self-check | **not a uniform route**: the exact-window mass is `<= (19/20)^L`, so the test loses `e^{L}` (Sec. 5.2) |
| 6 | Pairwise B-scaled threshold `kappa L/(2 B^4)` with explicit constants | **PROVED** for the Neyman-Pearson test (Sec. 4); the KL inventory gives `kappa = 8 lambda^4` for same-length pairs, and only `kappa = O(1/L)` or worse for every cross-length case (Sec. 2.3) |
| 7 | Definition P for R2 outright | **NOT PROVED**. The note reduces the remaining step to a composite Chernoff statement (Sec. 6) |

The construction of this note is the R2 branch of Sec. 3 together with the
B-scaled testing interface of Secs. 4-6. It is promise-complete and linear
time, but it is not promise-sound for all truths with an absolute constant.
The missing ingredient is isolated in Sec. 6.3 and is *not* a lower bound.

## 1. Setting and the interface

The benchmark is the #506 one: `epsilon = 1/20` symmetric substitution,
`F(a,a) = 19/20`, `F(a,b) = 1/60` for `a != b` on the DNA alphabet,
`lambda = 14/15`, `F = lambda I + (1-lambda) Pi`, `Pi = 11^T/4`.
For a truth `S` of length `h`, `p_S` is its length-`L` window law and
`q_S = F^{tensor L} p_S` its read law. `C_506 = C_506(L)` is the class of
primitive circular words with `h >= L` and singleton own-length
`L`-spectrum fibre. `t = log2(1/delta)` and `u = ceil(max(3,t))`.

The regime partition of `composition-506.md` (`X4`) is

    R0 = {h = L}, R1 = (L, 6L/5), R2 = [6L/5, K),
    R3 = [K, K4), R4 = [K4, infinity),

with `K = ceil(L sqrt(V^L))`, `V = 3307/3136`, and
`K4 = max(64K, ceil((4^L K L)^{1/4}))`.

**Definition P** (the mbsaudit repair of Definition 3.1; quoted from
`middle-band-certified-audit-506.md` Sec. 4.1). A branch
`q = (H_q, N_q, out_q)` with `out_q` in worst-case `O(nL)` word-RAM work is
*promise-certified* with constants `C_0 >= 1` and `c_q` if:

* **(P-complete)** for every `S in H_q`, `B >= |S|`, integer `u >= 3`, and
  `n >= N_q(B,L,u) <= c_q N*(B,L,2^{-u})`, `out_q` returns a verified
  certificate for a rotation of `S` with probability `>= 1-2^{-u}`;
* **(P-sound)** for every `L >= 2`, `B >= L`, `S in C_506` with
  `|S| <= B`, integer `u >= 3`, and `n >= C_0 N*(B,L,2^{-u})`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^{-u}`.

All probabilities are over the reads and the branch coins (the R0 reading of
the audit). This note works with the integer exponent `u`; the real-`delta`
conversion is `X2(a)` of `composition-506.md` and costs a factor `4/3` in
the constant.

The home class used below is the `WinSep` band

    W_band = {S in C_506 : L >= L0 = 400, 6L/5 <= |S| < K,
              Hamming(W_x,W_y) >= 2L/5 - 1 for all x != y},

which is exactly the class on which the R2 decoder is proved in
`middle-band3-clustering-chernoff-506.md` (Definition 1.2, Theorem 6.1).

## 2. The separation inventory

Write `h = |S|`, `h' = |T|`, `g = gcd(h,h')`, `m = min{|J| : D_J != 0}` for
`D = p_S - p_T`, and `k* = min{k <= L : P_S^{(k)} != P_T^{(k)}}` for the
first differing contiguous window order.

### 2.1 Imported lower bounds

| Case | Lower bound on `KL(q_S || q_T)` | Source |
|---|---|---|
| same length `h = h'`, `k* >= 2` | `8 lambda^4 / h^2 >= 8 lambda^4 L / B^4` | nstar6, audited |
| same length, general | `(1/2)(4 lambda^2)^m / h^2` | nstar6, audited |
| cross length, general | `(1/2)(4 lambda^2)^m g^2/(h^2 h'^2)` | nstar6 audit Sec. 7 |
| cross length, proportional, `k* >= 2` | `8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2)` | nstar7, audited |
| cross length, `k* = 1` | `2 lambda^2/(h^2 h'^2) >= 2 lambda^2/B^4` | nstar5 audit Sec. 3 |

Numerically `8 lambda^4 = 307328/50625 = 6.070677...`,
`32 lambda^4 = 1229312/50625 = 24.2827...`, and
`(28/31)^2 = 784/961 = 0.815817...`.

### 2.2 What the inventory gives in normalized `kappa L / B^4` form

To compare a bound with a B-scaled threshold `kappa L / B^4` we must exhibit `kappa`:

* same length: `kappa = 8 lambda^4` (an absolute constant);
* cross length, `k* = 1`: the bound is `2 lambda^2/B^4 = (2 lambda^2/L) L/B^4`,
  so `kappa = 2 lambda^2/L`;
* proportional, `k* >= 2`: the best normalized form is
  `kappa = 32 lambda^4 (28/31)^{2k*-4}/L`, at most `32 lambda^4/L`
  and exponentially small in `k*`;
* proportional, `k* >= 3` at the `k*`-level: `kappa >= 32 lambda^4
  (28/31)^{2L-4}/L`, exponentially small in `L`.

So the only case with an absolute-constant `kappa` is the same-length case.
This is the precise sense in which the cross-length separation is the open
part of the inventory: `(US)` asks for `kappa = Omega(1)` uniformly.

### 2.3 Consequence for a constant-competitive P-branch

Suppose a test between two laws has sum of errors at most `2^{-u}` at `n`
reads. Then its Neyman-Pearson version has the same or smaller errors, so the
Chernoff information `C(q_S,q_T)` satisfies `n C >= u ln 2 - O(1)` (standard
Chernoff-Stein; we use it only as a necessary condition). Since
`C(q_S,q_T) <= min(KL(q_S||q_T), KL(q_T||q_S))`, the KL inventory supplies
lower bounds on an *upper* bound for `C`: it cannot certify a test exponent.
The inventory of Sec. 2.1 therefore does not by itself certify any pair; it
bounds how large the Chernoff exponent can be.

The one inequality in the other direction is Pinsker. If a P-branch exists
with both errors `<= 2^{-u}` at `n`, then for the induced test
`TV(q_S^{tensor n}, q_g^{tensor n}) >= 1 - 2^{1-u}`, hence

    KL(q_S || q_g) >= 2(1-2^{1-u})^2 / n.                      (2.1)

At `n >= C_0 N* >= C_0 c_B B^4 u/L` this is a necessary lower bound of order
`L/(B^4 u)` (with an extra `1/C_0 c_B`), weaker than `(US)` by the factor
`u` and constants. It is a necessary condition only; it proves no branch.

## 3. The R2 branch and its certificate

### 3.1 The branch

`B_R2` is the following branch on inputs `(Y_1..Y_n, L, u)`.

1. Set `t = u`, `b = ceil(log2 L)`, and guard: if `n < L`, return
   `ABSTAIN`.
2. Run the estimator `E` of `middle-band3-clustering-chernoff-506.md`
   Theorem 6.1 with `G = 64`, `C = 192` (block splitting `g = ceil(t/3)`,
   `Clust` at base confidence, Boyer-Moore majority). If it returns a
   failure token, return `ABSTAIN`.
3. Otherwise it returns a word `g` and, from the winning block, an integer
   multiset `M` of `L`-mers (the majority words with their counts).
4. Verify `(M,g)` by the checks (V1)-(V3) below and run the data test (V4) if
   one is available. Return `(g,M)` if all requested checks pass, else
   `ABSTAIN`.

The certificate `C = M` is verified against `(g,C)` by the selector's
`VERIFY`, which performs the deterministic checks (V1)-(V3) and the
statistical check (V4):

* **(V1) shape.** `M` is a multiset of `L`-mers with total
  `h_g = sum_w M(w)` in `[L, U]`, `U = max{u' : G u'^4 t <= nL}`; all counts
  are nonnegative integers.
* **(V2) Eulerian.** The spectrum graph on `(L-1)`-mers with `M(w)` parallel
  edges `prefix(w) -> suffix(w)` is balanced and connected.
* **(V3) singleton fibre and spelling.** The graph is a single directed cycle
  (every vertex has in-degree and out-degree one, all multiplicities one,
  and g's `L` windows are exactly the edges), and the Euler spelling of the
  cycle is a rotation of `g`. This is a *sufficient* structural condition for
  a singleton own-length fibre: it is checked in `O(h_g L)` by walking the
  cycle. For a general multiset `M` with branching the branch returns
  `ABSTAIN`; the exact BEST-theorem count
  `tau * prod_v (outdeg(v)-1)!` would decide it but is not needed on `W_band`
  and is not charged here.
* **(V4) data consistency.** A test `Psi(Y_1..Y_n,g,u)` of the read data
  against the candidate. Sec. 4 gives the pairwise benchmark for `Psi`; no
  implementable `Psi` is proved sound for all alternatives in Secs. 5-6.

### 3.2 Work

`Clust` and the amplification are `O(nL)` (`middle-band3` Lemma 3.2 and
Theorem 6.1). (V1)-(V3) cost `O(h_g L)`: building the `(L-1)`-mer dictionary
and walking the cycle. (V4) costs `O(nL)` for the tests of Sec. 4 under
`(O3)` and `O(nL)` for the exact-window counts of Sec. 5.2. The output has
`h_g` words of `L` letters, `O(h_g L) = O(nL)`. Hence `B_R2` is worst-case
`O(nL)` word-RAM, with `O(nL)` storage.

### 3.3 (P-complete) on `W_band`

**Proposition 3.1.** Let `L >= 400`, `t >= 3`, `S in W_band`, `B >= |S|`, and
`n >= 192 B^4 t / L`. Then `B_R2` returns a certificate that passes
(V1)-(V3) for a rotation of `S` with probability at least `1-2^{-t}`, in
`O(nL)` work. Consequently `N_q(B,L,u) = 192 B^4 u/L` and
`N_q <= (192/c_B) N*(B,L,2^{-u})`.

*Proof.* Theorem 6.1 gives the exact window multiset of `S` (all
multiplicities one) with error `<= 2^{-t}`. `WinSep` makes the windows and
the `(L-1)`-mers distinct (`middle-band3` Lemma 1.4), so the spectrum graph is
one directed cycle, (V2) and (V3) hold, `h_g = h <= B <= U` by `X1` of the
composition, and `g` is `S` up to rotation. Work is Sec. 3.2. The scale
comparison uses `X5(2)`: `N*(B,L,2^{-u}) >= c_B B^4 u/L` for `B > L`, and
`S in W_band` has `h >= 6L/5 > L`, so `B > L`. `[]`

(V4) is not needed for Proposition 3.1; it is the part that P-soundness
needs, and it is not proved here.

## 4. The B-scaled pairwise benchmark

Let `Q = q_S`, `Q' = q_T` be two read laws, `kl = KL(Q||Q')`,
`kl' = KL(Q'||Q)`, and `Z = log(Q/Q')` per read. The Neyman-Pearson test of
`Q` against `Q'` has sum of errors `<= exp(-n C(Q,Q'))` where `C` is the
Chernoff information; this is the optimal exponent and the correct
B-scaled object.

**Lemma 4.1 (Chernoff lower bound under a balanced second moment).** Put
`f(s) = log E_Q exp(s Z)` on `[0,1]`, so `f(0) = f(1) = 0`, `f'(0) = -kl`,
`f'(1) = kl'`, and `C = -min_{[0,1]} f`. If `A := max_{[0,1]} f'' <= a kl`
for some `a >= 1`, then

    C >= kl / (2a).

*Proof.* `f'' <= a kl` gives `f(s) <= -kl s + a kl s^2/2` on `[0,1]` (the
difference is concave with value and derivative zero at `0`). Minimizing the
right side at `s = 1/a in [0,1]` gives `C >= -min f >= kl/(2a)`. `[]`

The same holds with `(kl', a)` by reversing the roles. `f''(s)` is the
variance of `Z` under the tilted law `Q_s prop Q^{1-s}Q'^s`.

**Corollary 4.2 (B-scaled threshold).** Suppose `kl, kl' >= kappa L/B^4`
and the balanced condition of Lemma 4.1 holds with an absolute `a`. Then at

    n >= (2a ln 2 / (c_B kappa)) * B^4 u / L

the pairwise test has both errors at most `2^{-u}`; this is `O(N*)` with
`C_0 = 2a ln 2 / (c_B^2 kappa)` because `N* >= c_B B^4 u/L` for `B > L`. Its
optimal threshold is the midpoint of the two means, of size
`(kl+kl')/2 = Omega(kappa L/B^4)`, which is B-scaled.

For same-length pairs `kappa = 8 lambda^4` by Sec. 2. For every cross-length
case the inventory gives `kappa = O(1/L)` or worse, so the required `n` is at
least a factor `L` above `N*` in the best cross-length case (`k* = 1`), and
exponentially above it when `k*` or `L` is large. The verifier tabulates
`L/kappa` for the four case bounds.

The pairwise benchmark is an *oracle* test: it uses `Q' = q_T`, i.e. it knows
the alternative `T`. It is not an implementable self-check. Its role is to
show that a B-scaled threshold is the right target and that the KL inventory
alone is not enough to reach it.

## 5. Candidate-only self-checks

A self-check sees only the reads and the candidate `g`. Its alternative class
is every `S` with `|S| <= B` that is not a rotation of `g`. Two natural
implementable statistics are now examined.

### 5.1 The score `s_g = log q_g` is exactly blind on a class pair

**Proposition 5.1 (exact finite computation).** Let `L = 2`, `g = 0011`
(`h_g = 4`) and `S = 01` (`h_S = 2`) on the DNA alphabet. Both are in
`C_506(2)` and neither is a rotation of the other. The statistic
`T_g(y) = sum_{w in W_g} 57^{#matches(y,w)}`, hence also `s_g = log(60^{-L} T_g / h_g)`,
has *exactly the same law* under `q_g` and under `q_S`.

*Proof.* This is a finite exact computation: enumerate the `4^2 = 16` read
patterns, compute the exact rational masses `q_g(y)` and `q_S(y)` (`Fraction`),
group by `T_g(y)`, and compare. The verifier does exactly this. Both fibre
checks enumerate binary words; this is exhaustive because a spectrum built
from `0/1` windows forces every position of a matching word to be `0` or
`1`. `[]`

Consequently every test based on `s_g` alone has zero power for this pair,
whatever the threshold: the two error probabilities of any such test sum to
one. This refutes the constant-threshold score test of the audited
Proposition 5.4 *and* its B-scaled repair. The underlying identity is

    E_{q_S} s_g - E_{q_g} s_g = -KL(q_S||q_g) - (H(q_S)-H(q_g)),   (5.1)

so the score's mean shift is not controlled by `KL` alone; here it is exactly
zero while `KL(q_S||q_g) = 0.5094...`. The full likelihood ratio
`s_g - s_S` has mean `KL` under `S` and separates the pair; the branch does
not know `s_S`.

The one-C pair of the mbsaudit has a score mean gap of magnitude
`~ c L^{3/2}/B^2` (the verifier reproduces `2.667e-4` at `B = 200`,
`L = 3`), which is larger than the score's standard deviation at
`n = B^4 t/L`; that pair is therefore *not* a counterexample to a B-scaled
score test. Proposition 5.1 is the counterexample, and it is exact.

### 5.2 Exact-window and Hamming-ball counts lose `e^{L}`

For a candidate `g` with simple spectrum `W`, the probability that one read
equals a given window is

    q_g(w) >= 60^{-L} 57^L / h_g = (19/20)^L / h_g ,
    q_g(w) <= (19/20)^L.                                        (5.2)

So any test whose signal is "reads equal to a window of `g`" works with a
per-read probability at most `(19/20)^L = e^{-0.0513 L}`. At
`n = O(B^4 u/L)` the expected number of such reads is
`O(B^4 (19/20)^L u/L)`, which is below one for `L >= C log B`. The same loss
applies to Hamming balls of radius `r`: their mass is at most
`P(Bin(L,1/20) <= r)`, and counting membership costs
`O(sum_{j<=r} binom(L,j) 3^j)` per read, so only `r = O(1)` is affordable, and
then the mass is still `e^{-Theta(L)}`. Exact spectrum counting is therefore
not a route to (P-sound) at the competitive scale, even though it is a
perfectly good route to (V1)-(V3). The finite one-C window chi-square is large
because the candidate has exponentially rare windows, but its noncentrality
shrinks as `e^{-L}` in the uniform comparison; the verifier records the exact
values at small `L`.

## 6. The composite Chernoff problem

### 6.1 What is left

Definition P for R2 needs a single `Psi` that is sound for every `S` with
`|S| <= B` while being complete on `W_band`. In the language of Sec. 4, it
needs for every pair `(S,g)` with `g in W_band`, `S in C_506`,
`|S| <= B`, `S` not a rotation of `g`:

    n C(q_S,q_g) >= u ln 2 - O(1)    at    n >= C_0 N*(B,L,2^{-u}).   (6.1)

The pairwise inventory supplies KL bounds, hence upper bounds on `C`; it does
not supply (6.1). The optimal test for the composite alternative is the
generalized likelihood ratio (GLR)

    sup_{S in C_506, |S| <= B} log(q_S(Y_1..Y_n)/q_g(Y_1..Y_n)),

which is statistically optimal (minimax) but is not known to be computable in
`O(nL)`; it needs the likelihood at every alternative, i.e. an optimisation
over the class.

### 6.2 What can be proved about composite tests

* **List form (positive).** Suppose a branch produces a list `List` of
  `M = O(1)` candidate words, and the truth's rotation class is in `List`.
  Run the pairwise test of Sec. 4 between every pair and return the unique
  survivor. If `(US)` holds with `kappa` and the balanced condition of
  Lemma 4.1 holds, then at `n >= C B^4 u/L` the survivor is the truth with
  probability at least `1 - (M+1)2^{-u}`, and the work is
  `O(M^2 nL) = O(nL)`. This is a promise-certified branch with
  `H_q = {S : S in List}`, but the promise `S in List` is not checked by the
  branch, so it does not give (P-sound) for `S` outside the list.
* **Necessary condition (positive).** Every P-branch satisfies (2.1), hence
  pairwise KL at least `Omega(1/n) = Omega(L/(B^4 u))` up to `1/(C_0 c_B)`.
* **Score form (negative).** Proposition 5.1 kills every candidate-only score
  test, regardless of threshold scaling.
* **Mixture form (not implemented).** A Bayes test with a prior `pi` on the
  alternative class uses the martingale `W = int (q_R/q_g)^n d pi(R)`, whose
  null tail is exactly `e^{-n rho}`. Its power against `S` is governed by
  `int exp(-n KL(q_S||q_R)) d pi(R)`, which is large when `pi` has mass near
  `S`; this is the standard composite-testing route. No `O(nL)` computation
  of `W`, and no proof that its second moment is small for a computable
  prior, is supplied here.

### 6.3 The exact open statement

**Open (Composite Chernoff for R2).** Prove or refute: there is an absolute
`kappa > 0` and an `O(nL)`-time test `Psi` such that for every `L >= 400`,
`B >= L`, `S in C_506` with `|S| <= B`, and every `g in W_band` that is not a
rotation of `S`, at `n >= C B^4 u/L` both errors of `Psi` are at most
`2^{-u}`.

A proof needs (i) the pairwise separation `(US)` with `kappa = Omega(1)` (for
every `S`, not only same-length) and (ii) an `O(nL)` approximation of the GLR
with a second-moment control. Neither is supplied by the current separation
notes: same length gives (i) with `kappa = 8 lambda^4`; every cross-length
case gives at best `kappa = O(1/L)`.

### 6.4 What does not block it

The audited Proposition 5.4 assumed `|g| <= B`. The formulation here does not
assume it: (P-sound) is quantified over `S` with `|S| <= B` and over whatever
`g` the branch returns. But an analysis with `h_g > B` would have to work at
ceiling `max(B,h_g)`, where `N*` may exceed `n`; no proof for `h_g > B` is
supplied here. On the home class `h_g = h <= B` by Prop. 3.1. The `(O3)`
interface is not needed for (V1)-(V3); it is needed only for a
likelihood-based `Psi`. The exact-window route bypasses `(O3)` but fails at
the competitive scale by Sec. 5.2.

## 7. The other regimes

The construction of Sec. 3 is regime-agnostic: it only needs a decoder that
returns a candidate with a valid spectrum, plus the composite test. The
following table records what the same skeleton handles today.

| Regime | Decoder available | Candidate length | What the skeleton gives | What blocks it |
|---|---|---|---|---|
| `R0` `h=L` | subclasses of `X10` (bounded rotation, separated, band-separated, pinning, `L <= 9` k-mer decoders) | `h_g = L` on the decoded subclass | (P-complete) on those subclasses; same-length separation `kappa = 8 lambda^4` applies once `h_g = h` | no `O(nL)` decoder for all primitive `L`-words; P-sound for `S` of other lengths |
| `R1` `L<h<6L/5` | subclasses of `X9` | `h_g` from the subclass decoder | same | decoder coverage; cross-length separation |
| `R2` `6L/5<=h<K` | `W_band` (Theorem 6.1) | `h_g = h` on `W_band` | (P-complete) at `192 B^4 t/L`, `O(nL)` | composite Chernoff / `(US)` for cross-length pairs |
| `R3` `K<=h<K4` | `(D)+(A)-(E)` only | `h_g` from the `#550` chain | same | decoder complement; cross-length separation |
| `R4` `h>=K4` | dense prefix on its subclass | `h_g` from the prefix certificate | same | all-input soundness of the prefix certificate; cross-length separation |

So the same construction handles R2 on `W_band` in the (P-complete) half, and
the other regimes on their decoded subclasses. The two blockers are common:
(i) decoder coverage of the regime, and (ii) the composite Chernoff step,
which is exactly the cross-length part of the separation inventory. R2 is the
best case because its decoder is unconditional on `W_band` and because
same-length pairs already have `kappa = 8 lambda^4`.

## 8. Finite verifier

`python3 docs/research/verify_506_regime_r2.py` checks exactly:

1. the channel identity and the constants `lambda`, `4 lambda^2`,
   `8 lambda^4`, `32 lambda^4`, `(28/31)^2`, `30/31`, `lambda*30/31 = 28/31`;
2. the regime arithmetic `K = min{k>=L : k^2 3136^L >= L^2 3307^L}`,
   `K > L`, `5K >= 6L`, `K4 > K` for `L = 2..200` (exact big integers);
3. the B-scaled normalizations of Sec. 2.2 and the factors `L/kappa` for the
   same-length, `k* = 1`, `k* = 2` and `k* = L` cases;
4. Proposition 5.1 exactly (`Fraction`, DNA alphabet): both words are in
   `C_506(2)` (singleton fibre checked exhaustively), and the grouped score
   distributions under `q_g` and `q_S` are equal;
5. the one-C family at `L = 2,3` and `h = 20..400` with exact rational read
   laws: `KL`, the score gap and the score standard deviation at
   `n = h^4 t/L`, and the tilted variance at `s = 1/2` over `KL` (labelled
   floats, below 4 here); the gap-to-deviation ratio is recorded (it is
   about 7, so this family does not refute a B-scaled score test);
6. the exact-window mass bounds (5.2) on the same family, and the
   Chernoff arithmetic of Sec. 4 with labelled floats;
7. the `(US)`-normalized table: for `L = 10, 20, 100` the cross-length factor
   `L/kappa` at `k* = L` is `L^2 (31/28)^{2L-4}/(32 lambda^4)`, so no absolute
   `kappa` is available from the inventory.

The script uses exact arithmetic for items 1-4 and 6 (weights) and labelled
floating-point logs for items 5 and 7; finite checks are evidence only, not a
substitute for the proofs.

## 9. Ledger

**Question.** For R2, construct a branch satisfying Definition P with a
B-scaled (not constant) self-check separation threshold, prove the error and
work bounds, and say which regimes the construction handles.

**Result.** The R2 branch `B_R2` is built and proved (P-complete) on `W_band`
at `N_q = 192 B^4 u/L <= (192/c_B) N*` in `O(nL)` word-RAM work (Prop. 3.1).
The B-scaled pairwise benchmark is proved with explicit constants (Lemma 4.1,
Cor. 4.2): a threshold `Omega(kappa L/B^4)` is correct, and the KL inventory
gives `kappa = 8 lambda^4` for same-length pairs but only `O(1/L)` or worse
for every cross-length case. The candidate-only score self-check is refuted
exactly: the class pair `(0011, 01)` at `L = 2` has identical score
distributions (Prop. 5.1). Exact-window counting bypasses `(O3)` but loses
`e^{L}` (Sec. 5.2). Definition P for all `S` is reduced to the composite
Chernoff statement (6.1), which is not proved; the necessary condition (2.1)
is recorded. The same skeleton applies to every regime on its decoded
subclass; the common blockers are decoder coverage and the cross-length
composite step.

**Epistemic class.** Partial analytical result with exact finite checks.
Prop. 3.1 is an imported audited theorem plus a deterministic certificate
argument. Lemma 4.1 and the score identity (5.1) are proved here. Prop. 5.1
is a finite exact computation. The Chernoff/composite discussion is a
reduction, not a theorem about Definition P. No lower bound, no Lean, no
milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; `L >= 400` for the imported
R2 decoder; the Definition-P reading of the mbsaudit; the imported
separation bounds at their stated scopes; the balanced second-moment
condition of Lemma 4.1 wherever Cor. 4.2 is invoked.

**Evidence.** Proofs in Secs. 1-7; `verify_506_regime_r2.py`; the imported
notes and audits linked above.

**Failed approaches.** Constant-threshold score test (killed exactly by
Prop. 5.1); B-scaled score test alone (the mean shift is not controlled by KL,
Eq. (5.1)); exact-window counting (loses `e^{L}`); deriving the Chernoff
exponent from the KL inventory (`C <= KL`, so a KL lower bound does not
lower-bound `C`); applying the support lemma at the contiguous level `k*` as
if all sub-marginals vanished (they do not; only contiguous ones do, so
nstar6's Lemma 1 does not apply at level `k*`).

**Recommended next packet.** Prove (i) a cross-length separation with an
absolute `kappa` (the `(US)` question, now the only pairwise gap) and (ii) a
computable composite test, e.g. by bounding the second moment of a mixture
likelihood over a computable prior, or by approximating the GLR with the
list of Euler circuits of the recovered spectrum. A cheaper intermediate is to
prove `(US)` for `W_band` candidates, where `WinSep` gives extra structure.

**Branch and commit.** `research/506-s49-mbcheck-20261211`; this note and its
verifier are committed on that branch (commit in the branch history).
