# Independent audit of the assignment-free `R2` mass note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit, complete for the finite and exact-arithmetic
claims; several analytic claims of the audited note are repaired below.**
Session 50, 2026-12-13, branch `research/506-s50-r2massaudit-20261213`, based
on `origin/research/506-s50-r2mass-20261213` at `f6b0b4d8` (the audited note
is [r2-mass-506.md](r2-mass-506.md), verifier
[verify_506_r2_mass.py](verify_506_r2_mass.py)). Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion. `(SUP')` on all of
`R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.

I wrote none of the audited note. This audit is exact where a claim admits a
finite check and analytic otherwise. Companion verifier:
[verify_506_r2_mass_audit.py](verify_506_r2_mass_audit.py) (standard library
only; every decision is an `int`/`Fraction` comparison; rational logarithm
bounds only; no randomness; **972 exact checks**, all passing). It does *not*
check the audited verifier's script: it re-derives the claims independently.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

## 0. Verdicts, in packet order

| # | Packet item | Verdict |
|---|---|---|
| 1a | `K = (14/15) I + (1/60) J`, `K^{-1} = (15/14) I - (1/56) J`, `||K^{-1}||_inf = 31/28`, `||K^{-tensor L}||_inf = (31/28)^L`, spectral `(15/14)^L`, against the merged read model | **PASS** |
| 1b | Offset averaging `P(Y[j..j+k)=x) = (1/h)(K^{tensor k} N_k)(x)`, independent of `j`, including rotation and boundary effects | **PASS** |
| 1c | Marginal tower `N_k = margin_k N_{k0}` | **PASS with repair** (the identity is right; the "fixed offset" wording is wrong) |
| 1d | Whitening `Nhat_k` unbiased for `N_k`, with the stated covariance (Lemma 2.4) | **FAIL** (the mean is `N_k/h`; the covariance term is `N_k N_k^T/h^2`) |
| 2a | `E[T_G]/n = (19/20)^k (M theta)_G` (Lemma 3.1, first display) | **PASS** |
| 2b | `rho <= 1/4` and `k = 52` at `L = 400, h = 1200` | **FAIL** (a factor `57^2` is missing; the proved bound needs `k = 74`, or `73` with `tau-2`) |
| 2c | Condition number at most `5/3` | **PASS with repair** (only for the `D`-scaled matrix `D^{-1}M`; `kappa_inf(M)` is larger) |
| 2d | The estimator `theta_hat = (1/n)(20/19)^k M^{-1} T` is computable | **FAIL** (`M = M(theta)` depends on the unknown `theta`; no fixed-point step is proved) |
| 2e | `(I_7)` is what the `R2` interface needs | **PASS with repair** (it is a stronger sufficient condition for the same rounding step, met at a larger `n`; it is not a new interface) |
| 2f | `(I_7)` holds at `n >= 2 * 57^4 h^4 Bcap_eff^2 Lambda (20/19)^{2k}/(1-rho)^2` | **FAIL** (at that `n`, `E_seed = Delta`, so the positive proportion terms break `(I_7)`) |
| 2g | The read count is `h^{6+o(1)} Lambda` | **FAIL** (at `L = 400` and `Bcap = h` it is `h^{6.34+o(1)}`; and `Bcap(n) > h` at that `n`, so the true scale is larger) |
| 2h | The estimator is `O(nL)` word-RAM | **FAIL for the all-`n` requirement** (`O(nL + h log h)`, `O(L)`-bit rationals; the bounded-word claim is open in the imported notes) |
| 3a | Blindness theorem (Theorem 4.1) | **PASS** |
| 3b | The explicit pair is in `C_506 cap R2`, profiles equal for all `k <= L-1`, `L`-spectra differ | **PASS with repair** (the `R2` certificate should use `h^2`, not `(h-1)^2`; the pair itself is correct) |
| 3c | "Identically distributed" conclusion for every single-block statistic of span `<= L-2` | **PASS with repair** (the common index set of the sup must be stated; `A_S != A_T`) |
| 3d | Status honesty (an obstruction for a class is not a general lower bound) | **PASS**, with one overstatement to qualify ("the only surviving `k`-mer scale") |

Nothing open is called proved. The obstruction is to a stated statistic
family, not to all `O(nL)` algorithms, and no general lower bound is claimed
here either.

## 1. Sources, merged definitions and method

### 1.1 The merged read model and the `1/20` channel

Source facts (read in this worktree):

* `AssemblyP1/NoisyReadModel.lean`: `baseChannel ε x y = if x = y then 1-ε
  else ε/3`; the read channel is the product over positions.
* `AssemblyP1/Noisy5ChannelAlgebra.lean`: `K5 a b = 19/20` if `a=b` else
  `1/60`, `M5 a b = 59/56` if `a=b` else `-1/56`, and `K5_cast_real` proves
  `(K5 a b : R) = baseChannel (1/20) a b`. So the note's `K` and `K^{-1}` are
  exactly the merged model's channel and inverse, and `M5` is exactly
  `(15/14) I - (1/56) J` (diagonal `59/56`, off-diagonal `-1/56`).
* `AssemblyP1/FiniteReadRecoveryGenome.lean`: `circularReadPMF S L w =
  sum_{t : Fin S.len} if S.window L t = w then 1/S.len else 0`, i.e. the
  uniform start over the `h` positions, oriented reads.

So packet item (1)'s channel claim (`K`, `K^{-1}`, the norm) is checked against
the merged read model and is correct; see Sec. 2.

### 1.2 `C_506`, `R2`, `N*` and `(I_6)`

Imported from [r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1,
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1 and
[r2-sup6-506.md](r2-sup6-506.md) Sec. 3 (all audited): `C_506` is the class of
primitive circular DNA words `S` with `h = |S| >= L >= 2` and singleton
own-length `L`-spectrum fibre; `K = ceil(L sqrt(V^L))`, `V = 3307/3136`,
`R2 = {ceil(6L/5) <= h < K}`; `(I_6)` is the pair/triple condition with
`E_mass(G)`, `Delta = 1/(2hBcap_eff)`, `Bcap_eff = min(Bcap, Kguard)`,
`Bcap = max{L, max{b : 30000 b^4 u <= nL}}`, `Kguard = L 2^{ceil(L/25)} + L`.
`(I_6)` is consumed only by the rounding step: sup3 Lemma 6.5 needs
`max_w |thetahat_w - m_w/h| <= Delta` with `Delta < 1/(2hBcap_eff)` and returns
`h = min H_acc`, `m_w = round(thetahat_w h)` ([r2-sup3-506.md](r2-sup3-506.md)
Lemma 6.5).

### 1.3 What the companion verifier checks

[verify_506_r2_mass_audit.py](verify_506_r2_mass_audit.py) (972 exact checks)
checks: the channel algebra (Block A); offset invariance for every offset and
the exact `(1/h)` normalisation, the marginal tower for all `k <= k0 <= h`,
and the fixed-offset counterexample (Block B); the whitening mean and
covariance, including the failure of the note's formula (Block C); Lemma 3.1's
expectation formula by exact enumeration on a toy word, both for a singleton
partition and a grouped one (Block D); the hypergeometric mean bound and the
`57^2`/`57^4` seed-size arithmetic (Block E); the exact identity
`E_seed = 1/(2hBcap)` at the stated `n` (Block F); the `k = Theta(log h)`
slope and `(20/19)^{2k} > h^{1/4}` at several `h` (Block G); `Bcap(h^6) > h`
and the failure of the threshold at `n = h^6` (Block H); the explicit pair,
its profiles, spectra, primitivity and both `R2` certificates (Block I);
blindness exhaustively over all seeds on small analogues and a brute-force
`k0 = 2` instance (Block J); and the read-count comparison (Block K).

## 2. Packet item 1: the `1/20` channel and `k`-mer identities

### 2.1 Lemma 2.1 (channel): PASS

`K = (14/15)I + (1/60)J` entrywise (`14/15+1/60 = 57/60 = 19/20` on the
diagonal), eigenvalues `1` on constants and `14/15` on the complement,
`K^{-1} = (15/14)I - (1/56)J`, `||K^{-1}||_inf = 59/56 + 3/56 = 31/28`, and
`||A tensor B||_inf = ||A||_inf ||B||_inf` gives `(31/28)^L`; the spectral
ratio is `(15/14)^L`. Re-derived exactly. This matches `AssemblyP1`'s `K5` and
`M5`.

### 2.2 Lemma 2.2 (offset invariance): PASS

The read start is uniform over `Z_h`, and `Y[j..j+k) = S[i+j..i+j+k)`; as `i`
ranges, `i+j` ranges over `Z_h`, so the offset only rotates the summation
index. There is no boundary term because the word is circular. The normalisation
is exactly `(1/h)`: `sum_x P = 1` and
`P = (1/h) K^{tensor k} N_k` are both checked exactly, for every offset
`j in [0, L-k]`, on a small word and its shift.

### 2.3 Lemma 2.3 (marginal tower): PASS with repair

The identity `sum_{y contains x} N_{k0}(y) = (k0-k+1) N_k(x)` is correct when
the sum runs over all `k0`-windows containing `x` **with all offsets counted**
(each occurrence of `x` lies in `k0-k+1` windows). Checked exhaustively for
all `k <= k0 <= h` including `k0 = h`.

**Repair.** The clause "and each fixed offset of `x` inside `y`" is wrong: at a
*fixed* offset the sum is `N_k(x)`, not `(k0-k+1)N_k(x)` (e.g. `h = 5`,
`k0 = 3`, `k = 1`, `x = A`: the fixed-offset count is `N_1(A) = 2`, while
`(k0-k+1)N_1(A) = 6`). Replace the clause by "with all `k0-k+1` offsets
counted".

### 2.4 Lemma 2.4 (whitening): FAIL

Let `A = (K^{-1})^{tensor k}`, `P_j` the law of Lemma 2.2 and `delta` the
indicator of one read block. Since `A P_j = (1/h) N_k` (because
`P_j = (1/h)K^{tensor k}N_k` and `A K^{tensor k} = I`), the note's estimator

```
Nhat_k = (1/n) sum_reads A delta
```

has `E[Nhat_k] = N_k/h`, **not** `N_k`. Equivalently, the covariance is

```
Cov(Nhat_k) = (1/n)[ A diag(P_j) A^T - N_k N_k^T / h^2 ],
```

not `... - N_k N_k^T`. Both are checked exactly on `AACGA`, `k = 2`, `j = 0`.
No verifier block checks Lemma 2.4, which is why the audited script passes.

**Repair.** Either multiply by `h` (`Nhat_k := (h/n) sum_reads A delta`) or
state unbiasedness for `N_k/h`; and replace the covariance term by
`N_k N_k^T/h^2`. This does not affect Sec. 3 or 4 (which use Lemma 2.2 and the
marginal tower, not Lemma 2.4), but the lemma as stated is false.

## 3. Packet item 2: full-span spaced seeds, `(I_7)`, the read count

### 3.1 Lemma 3.1, expectation formula: PASS

By Lemma 2.2 applied to the gapped seed,
`E[T_G]/n = sum_w theta_w (19/20)^{k-d_P}(1/60)^{d_P}
= (19/20)^k (M theta)_G` with `M_{G,G'} = sum_{w in G'} theta_w (1/57)^{d_P}`,
since `(1/60)/(19/20) = 1/57`. Checked exactly by enumerating all reads on a
toy word (`h = 5`, `L = 3`), for several seeds and both a singleton and a
grouped component partition.

### 3.2 Lemma 3.1, the `rho` bound and `k = 52`: FAIL

The off-diagonal step is
`d_P(w0(G), w) >= d_P(w0(G), w0(G')) - d_P(w0(G'), w) >= d_P(w0(G), w0(G')) - 2`
(the last inequality uses diameter `<= 2`). Raising `1/57` to this inequality
costs a factor

```
(1/57)^{-2} = 57^2.
```

Together with `1/M_GG <= 57^2 h` this gives

```
rho <= 57^4 h (1 - (k/L)(56/57))^{tau-4},
```

not `57^2 h (...)^{tau-4}`. (Using the sharper `d(w0(G),w0(G')) >= tau`, which
holds directly for distinct components, one gets `d_P >= ... - 2` with
exponent `tau-2` instead of `tau-4`; the `57^2` is independent of that choice.)

**Exact consequence at `L = 400, h = 1200`** (`tau = 127`):

* with the note's `57^2` and exponent `123`: `k = 52` (their arithmetic is
  internally consistent) but the value is `0.1957... <= 1/4`;
* with the correct `57^4` and exponent `123`: at `k = 52` the bound is
  `635.9...`, and the least `k` with `<= 1/4` is **`k = 74`** (`0.2439...`);
* with `57^4` and exponent `125` (`tau-2`): the least `k` is **`73`**
  (`0.2376...`).

So `k = 52` is not established. Whether the true `rho` at `k = 52` happens to
be `<= 1/4` for every admissible `theta` is a separate (open, finite) question;
the proof as written does not show it. The audited verifier's Block E
reproduces the missing `57^2`, so it cannot catch this.

### 3.3 Condition number: PASS with repair

From `M = D(I + D^{-1}E)` and `||D^{-1}E||_inf = rho` one gets
`kappa_inf(D^{-1}M) <= (1+rho)/(1-rho) <= 5/3` at `rho <= 1/4`. This is the
condition number of the **preconditioned** system. The plain condition number
is larger:

```
||M||_inf <= max_G M_GG (1+rho) <= 1+rho,
||M^{-1}||_inf <= 57^2 h/(1-rho),
kappa_inf(M) <= 57^2 h (1+rho)/(1-rho).
```

**Repair.** Say "the condition number of `D^{-1}M` is at most `5/3`", not
"the condition number is at most `5/3`". Theorem 3.2's error bound only uses
the `D`-scaled bound, so the proof is unaffected.

### 3.4 Theorem 3.2, computability of `M^{-1}`: FAIL

`M_{G,G'} = sum_{w in G'} theta_w (1/57)^{d_P(w0(G),w)}` is a function of the
**unknown** `theta` (both the off-diagonal weights and the diagonal
`D = diag(M_GG)` depend on it). The estimator
`theta_hat = (1/n)(20/19)^k M^{-1} T` therefore presumes `M` at the truth,
which the algorithm does not know. The note calls the system linear, but it is
linear only for fixed `theta`; as a function of the unknown it is a fixed-point
equation

```
theta = (20/19)^k M(theta)^{-1} T/n.
```

**Repair.** Either (i) prove that the map is a contraction (e.g. in the
`D`-norm, using `rho <= 1/4` and a Lipschitz bound on `M(theta)`), so that
iteration converges and the error bound propagates; or (ii) estimate `M` from a
first-stage estimate and carry the extra error; or (iii) restrict to a class
where `M` is known. No such argument is in the note, and without one
Theorem 3.2's estimator is not well-defined.

### 3.5 The `n` threshold for `(I_7)`: FAIL

At

```
n = 2 * 57^4 h^4 Bcap^2 Lambda (20/19)^{2k}/(1-rho)^2
```

a direct substitution gives, exactly and for every `Lambda`,

```
E_seed^2 = 1/(4 h^2 Bcap^2),   i.e.  E_seed = 1/(2 h Bcap).
```

Since `Bcap_eff <= Bcap`, `Delta = 1/(2hBcap_eff) >= 1/(2hBcap)`, and if
`Bcap_eff = Bcap` (which happens whenever `Bcap <= Kguard`; at the tested
point `n = h^6` one has `Bcap = 10723 < Kguard(400) = 26214800`, and at the
stated threshold `n_req` one has `n_req L < 30000 u Kguard^4`, checked
exactly in the audit verifier) the stated threshold gives `E_seed = Delta`
exactly. The proportion term
`(M_G/h) t_P` is strictly positive, so `(I_7_pair)` fails at the stated `n`.
No verifier block checks this.

**Repair.** Require `E_seed <= Delta/2`, i.e.

```
n >= 8 * 57^4 h^4 Bcap_eff^2 Lambda (20/19)^{2k}/(1-rho)^2
```

(four times the stated threshold), and then check the proportion terms
separately: at that `n`, with `p0 <= 1/2` so `n1 >= n/2`, `M_G <= 1` and
`Bcap_eff >= h`, one has `(M_G/h) t_P <= (15/14) sqrt(ln(4hL/eps) h/(n1))
<= Delta/2` for `L >= 400`; the triple term is analogous. With the corrected
`k = 74` the threshold is correspondingly larger.

### 3.6 `(I_7)` versus `(I_6)`: PASS with repair on the description

`(I_6)` is the interface of sup6 Sec. 3, consumed by sup3 Lemma 6.5. `(I_7)`
replaces `E_mass` by `E_seed` but keeps the same `t_P`, `t_T`, `Delta` and the
same rounding consumer. Since `E_seed >= E_mass` (at `theta_G = 1/h`,
`E_seed/E_mass = (57^2/(2(1-rho))) h^{3/2}(20/19)^k`), `(I_7)` implies
`(I_6)` at any `n` where it holds. So `(I_7)` is a **stronger sufficient
condition**, not a weaker interface; the resulting guarantee is weaker
because it is met at a much larger `n`. The note's phrase "strictly weaker
interface" should be read as "weaker sample-complexity guarantee".

What `(I_7)` does **not** give:

1. `(I_6)` (or `(I_7)`) at the promise scale `n = C N*`; it is met only at a
   much larger `n` (Sec. 3.5, 3.7), so it does not give `N_A <= C N*`;
2. the mass term at the minimax scale, since `N* >= c_B B^4 u/L` is only a
   lower bound (`X5(2)`) and `X5(5)`, the upper bound, is open;
3. assignment-free within-component proportions: `t_P`, `t_T` still come from
   the assigned reads of `G` (the note says this);
4. support recovery, `(SUP')`, `(PSOUND)` or `X8'`;
5. a bounded-word `O(nL)` algorithm (Sec. 3.7);
6. any lower bound.

It *does* give, if it holds, `max_w |thetahat_w - m_w/h| <= Delta`, hence exact
`(m, h)` and weights by Lemma 6.5 exactly as `(I_6)` does.

### 3.7 The read count `h^{6+o(1)}`: FAIL

There are two independent problems.

**(a) The `(20/19)^{2k}` factor is `h^{Theta(1)}`, not `h^{o(1)}`.** From
`57^2 h (1-(k/L)(56/57))^{tau-4} <= 1/4`,

```
k = (L/((56/57)(tau-4))) ln h + O(1) = Theta(log h),
(20/19)^{2k} = h^{2 ln(20/19) L/((56/57)(tau-4)) + o(1)}.
```

At `L = 400` the exponent is `0.3395...` (in general, as `L -> infinity`, it is
`2 ln(20/19) * 25/(8 * 56/57) = 0.3263...`). Hence even in the most favourable
case `Bcap = h` the scale is

```
n = h^{6.3396... + o(1)} Lambda  at L = 400,
```

not `h^{6+o(1)}`. The companion verifier checks `k/ln h` converges to
`3.3101...` and `(20/19)^{2k} > h^{1/4}` for `h = 10^6, 10^9, 10^12`.

**(b) `Bcap` is not `h` at the claimed `n`.** `Bcap = Bcap(n)` with
`Bcap^4 = nL/(30000u)` (when uncapped). At `n = h^6`, for `L = 400, h = 1200,
u = 3`, exact integer arithmetic gives `Bcap = 10723 > h = 1200` (because
`h^6 L > 30000 u h^4`). So evaluating at `Bcap = h` is not the value of the
parameter at the claimed `n`, and the threshold at `n = h^6` already exceeds
`n`. Substituting `Bcap(n)^4 = nL/(30000u)` into the threshold
`n >= A h^4 Bcap^2` gives `n >= A^2 h^8 (L/(30000u))` in the uncapped regime
(and `n >= A h^4 Kguard^2` once the cap binds), so the self-consistent scale
is far above `h^6`, not at it.

**(c) The quoted number.** The audited verifier computes
`n_req = 2.292...e29` with `k = 52` (and `2.190...e30` with `k = 74`), not the
`2.5e31` printed in the note; and `2.5e31 > h^6 2^40 = 3.28e30`, so the note's
own quoted number violates the verifier's guard `n_req < h^6 2^40`. That guard
is only a constant-factor check (`2^40`), which is why it does not detect the
exponent error.

**Repair.** Replace `h^{6+o(1)}` by `h^{6+Theta(1)}` (exactly
`h^{6.3396+o(1)}` at `L = 400` with `Bcap = h`), and state that `Bcap` is
evaluated at the final `n` (so the scale is `h^8` or larger in the uncapped
regime). Correct the printed `2.5e31` and the `h^{3/2+o(1)}` of Remark 3.3
(the latter is `h^{1.67+o(1)}` at `L = 400`).

### 3.8 The `O(nL)` time claim: FAIL for the all-`n` requirement

Sec. 3.1's construction hashes `h` projections (`O(hk)`) and extracts one seed
per read (`O(nk)`), i.e.

```
O((n+h) k) = O(nL + h log h)
```

word operations. This is `O(nL)` only when `h = O(n)`. At the `(I_7)` scale
`n >> h`, so it is `O(nL)` there, but the scope lock asks for worst-case
`O(nL)` for `n >= 1`, including undersampled inputs: for `n = 1` and `h` up to
`Kguard = L 2^{L/25}` the `h`-projection dictionary is not `O(nL)`. In
addition, the note's "`O(L)`-bit rationals" are not bounded words; sup5
Theorem 9.1 and sup6 Sec. 3 record the bounded-word `O(nL)` claim for the mass
stage as **OPEN**, and nothing here closes it. The combinatorial `O(nL)` at
the deployment scale is fine; the all-`n` and bounded-word claims are not
established.

**Repair.** State `O(nL + h log h)` and prove `h = O(n)` on the inputs where
the estimator is deployed, or restrict the claim to the deployment scale and
say explicitly that the all-`n` worst-case and bounded-word requirements are
not met by this construction.

## 4. Packet item 3: the exact obstruction

### 4.1 Theorem 4.1 (blindness): PASS

If `N_{k0}(S) = N_{k0}(T)` and `span(P) <= k0-1`, then for every `i` the tuple
`(S[i+p])_{p in P}` is a function of the `k0`-mer at `i + min P`; summing over
`i` (equivalently over `i + min P`) gives the same function of `N_{k0}`, and
`K^{tensor |P|}` is applied coordinatewise. Offsets only rotate the index, as
in Lemma 2.2. This is correct. My verifier checks it exhaustively over all
seeds on small analogues of the pair construction (several `v`), and
brute-force at `k0 = 2` over all binary words of length six.

### 4.2 Theorem 4.2 (explicit pair): PASS with repair

Independently checked in the audit verifier (`L = 400`, `h = 1200`):

* `v` is a `398`-mer over `ACGT`; `S = v AC v GT v CA`, `T = v GT v AC v CA`,
  both length `1200 = 3L`;
* `N_{L-1}(S) = N_{L-1}(T)` (in fact this holds for **every** `v`: the
  `(L-1)`-multiset is `{v c0, v[t:] c0 c1 v[:t-1] (t>=1), c0 c1 v[:L-3], c1 v}`
  over the three connectors, and permuting the connectors permutes it);
  the marginal tower then gives all `k <= L-1` (checked for several `k`);
* all `1200` `(L-1)`-mers are distinct in each, so the de Bruijn graph is a
  single cycle and the `L`-spectrum fibre is the rotation class;
* both words are primitive, `h = 3L >= 6L/5`, and `h < K`;
* the `L`-multisets differ with sup multiplicity gap exactly `1`.

**Repair (the `R2` certificate).** `h < K = ceil(L sqrt(V^L))` is equivalent to
`h^2 3136^L < L^2 3307^L` (when `L sqrt(V^L)` is not an integer), not to
`(h-1)^2 3136^L < L^2 3307^L`: the latter is equivalent to `h <= K`. At
`L = 2`, `h = 3`, `K = 3`: `(h-1)^2 < L^2 V^L` holds but `h < K` fails. Both
inequalities hold for the actual pair, so the pair *is* in `R2`; the audited
verifier just checks the weaker one. Use `h^2`.

### 4.3 Corollary 4.3: PASS with repair

For the pair, the two supports differ: `A_S` and `A_T` each have `1200`
windows and their symmetric difference has `6` windows, and the multiplicity
gap of `1` occurs at windows with multiplicities `(1,0)` (three in each
direction). An estimator that is a function of the single-block statistics of
span `<= L-2` has the same output distribution on both truths. To conclude
`sup_w |thetahat_w - m_w/h| >= 1/(2h)` for at least one truth, the sup must run
over a common index set (all `k`-mers, with `thetahat_w = 0` off `Ahat`):
then for the witness `w` the triangle inequality
`|thetahat_w - m_w/h| + |thetahat_w - m'_w/h| >= 1/h` gives the claim. If the
sup is only over `Ahat`, then `A_S != A_T` already forces a support failure for
one truth.

**Repair.** State the common index convention (or the support failure)
explicitly. The conclusion "no estimator from those statistics meets the
interface on both truths at any `n`" is otherwise correct, and the loss is
infinite for that family.

### 4.4 Status honesty: PASS, with one overstatement

The note says in Remark 4.4(iii) and in the ledger that no lower bound for
general `O(nL)` algorithms is claimed, and that the obstruction is for a
stated statistic family. That is honest and correct.

**Overstatement to qualify.** The introduction says "the only surviving
`k`-mer scale is `k = L`". Multi-block statistics at `k < L` are not covered
by Theorem 4.1 (Remark 4.4(ii) says so), so the correct statement is "the
only surviving **single-block** `k`-mer scale is `k = L`".

## 5. The audited verifier [verify_506_r2_mass.py](verify_506_r2_mass.py): what it does and does not check

It passes (`336 exact checks`) and its arithmetic is internally consistent.
It does not check:

* Lemma 2.4 at all (which is false as stated);
* the factor `57^2` of Lemma 3.1 (it re-derives the bound with `57^2`);
* the computability of `M(theta)^{-1}`;
* that `(I_7)` follows from the stated `n` (it checks neither `E_seed` nor
  `Delta`);
* `Bcap(n)` at the claimed `n` (it fixes `B = h`);
* the exponent `h^{6+o(1)}` (its guard is only `n_req < h^6 2^40`);
* the `(h-1)^2` versus `h^2` `R2` certificate;
* the support mismatch in Corollary 4.3.

These are exactly the points repaired above; the finite checks it does make
(the explicit pair, the channel, the offset invariance, the tower, the
hypergeometric bound) reproduce correctly.

## 6. What is established, finite, open

**Established by the audited note (after the repairs above).** The exact
`1/20` channel algebra (`K`, `K^{-1}`, `(31/28)^L`, `(15/14)^L`); offset
invariance with the `(1/h)` normalisation; the marginal tower; the seed
expectation formula; `rho <= 1/4` at `k = O(log h)` with an explicit `k`
(`74` at `L = 400, h = 1200` for the proved bound); the blindness theorem;
the explicit pair and its profile/spectrum properties.

**Finite computations (evidence/illustration only).** The audited verifier's
Blocks A-G and my Blocks A-K.

**Open or false as stated.** Lemma 2.4 (false as stated; repair above);
`k = 52`; `kappa(M) <= 5/3` (only the scaled version); computability of the
estimator; `(I_7)` at the stated `n`; the read count `h^{6+o(1)}`; the all-`n`
bounded-word `O(nL)` claim; multi-block blindness; a lower bound for all
`O(nL)` algorithms; `(SUP')` on `R2_open`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** Independently audit [r2-mass-506.md](r2-mass-506.md) before it
  is merged into `optimal-noisy`: the exact `1/20` channel algebra, the
  offset-averaged `k`-mer identities, the full-span spaced-seed conditioning
  and `k = O(log h)`, `(I_7)` versus the `R2` interface, the read count, the
  explicit `C_506 cap R2` pair and its blindness conclusion, the `O(nL)` time
  claim, and status honesty.
* **Result.** PASS: the channel algebra against the merged read model;
  offset invariance; the seed expectation formula; the blindness theorem.
  PASS with repair: the marginal-tower wording; the condition number
  (`D`-scaled only); `(I_7)`'s description; the pair's `R2` certificate
  (`h^2`); the corollary's index set; one overstatement. FAIL: Lemma 2.4
  (`N_k/h`, `h^2` in the covariance); the `rho` bound (`57^2` missing, so
  `k = 52` is not established; the proved bound needs `74`); computability of
  `M(theta)^{-1}`; `(I_7)` at the stated `n` (a factor `4`); `h^{6+o(1)}`
  (`h^{6.34+o(1)}` at `L = 400` even for `Bcap = h`, and `Bcap(n) > h` at that
  `n`); all-`n` bounded-word `O(nL)` (`O(nL + h log h)`).
* **Epistemic class.** Exact finite checks (972) in the audit verifier plus
  analytic arguments in this note. The audited note's obstruction remains an
  obstruction for a stated statistic family, not a general lower bound. No
  milestone is completed.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`; the merged
  read model of `AssemblyP1`; `R2`/`C_506` of the audited definitions;
  `L >= 400` in the sup-interface parts; `u >= 3`; support recovery for the
  seed section.
* **Evidence.** Secs. 2-5;
  [verify_506_r2_mass_audit.py](verify_506_r2_mass_audit.py) (972 exact
  checks); [verify_506_r2_mass.py](verify_506_r2_mass.py) (the audited
  verifier, 336 checks).
* **Failed approaches.** Trusting the `57^2` bound (the `-2` of the diameter
  costs `57^2`); treating `Bcap` as `h` at the claimed `n` (it is `10723` at
  `n = h^6` for the tested point); treating `M` as known (it depends on
  `theta`); reading `h^{6+o(1)}` from `k = O(log h)` (the exponent is
  `Theta(1)`); using the `(SUP')` tolerance `1/(8hBcap)` where the mass
  interface uses `Delta = 1/(2hBcap_eff)`.
* **Recommended next packet.** (i) Prove or refute the contraction for the
  fixed-point estimator (Sec. 3.4), which would make the seed route
  well-defined; (ii) settle the true `rho` at `k = 52` by an exact count over
  admissible `theta` (or accept `k = 74`); (iii) extend the obstruction to
  multi-block statistics of span `O(L)`; (iv) re-derive the read count with
  `Bcap = Bcap(n)` and the corrected `k`.
* **Branch and commit.** `research/506-s50-r2massaudit-20261213`, based on
  `origin/research/506-s50-r2mass-20261213` (`f6b0b4d8`); commits below.
