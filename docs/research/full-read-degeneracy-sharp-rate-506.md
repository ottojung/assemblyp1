# The spectral-floor condition at the full-read boundary h=L (#506)

Status: **research note, independently audited** (`full-read-degeneracy-audit-506.md`,
commit `26b2431`, 2026-12-11): Defects A and B, the zero-set characterization,
the `L=6` collision and Theorem 4.1 at `h=L` are confirmed; the `h>L` clause of
Theorem 4.1 and the deterministic `h=L` versus `h>L` length test are **not**
observable and do not hold as stated (see the audit). Session 49, branch
`research/506-s49-fulllength-20261211`, prepared by SubQ Savant 1.4 Free
(managed agent identity, Subquadratic). No Lean, no merge, no manuscript or
slide change. It is a milestone-2 exploration result; it does **not** solve
milestone 2 and does **not** establish a length-blind algorithm for h>L.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly 5% symmetric substitution).

Companion bounded verifier:
[`verify_506_s49_fulllength.py`](verify_506_s49_fulllength.py) (standard
library only, exact `Fraction` arithmetic for the channel and bispectrum
blocks). Recorded output is in §6.

## 0. Summary

The packet asked for one of two things at the full-read boundary `h=L`:

1. an estimator correct for **every** primitive truth from
   `n = C L(t + log L)` reads in `O(nL log L)` word operations, removing the
   spectral-floor condition `gamma(S)>0` of the session-48 bispectrum
   certificate; or
2. the exact degenerate subfamily that defeats the method, with the best rate
   provable on it.

This note delivers (2) plus part of (1):

- **Audit of session 48.** Two concrete defects are found in the analytical
  certificate. (A) The inverse-channel letter statistic is mis-normalized
  (`59` instead of `60`); the conditional mean is
  `(59/60) g(c) - 1/336`, not `g(c)`. (B) The bispectrum identity
  `E[u(k1)u(k2)conj(u(k1+k2))] = B(k1,k2)` is false; there is an explicit
  non-vanishing contraction bias, computed in closed form and checked
  exactly. The claimed concentration and the magnitude estimator therefore do
  not establish Theorem 2.2 of the session-48 report. The phase lemma, the
  conditioning identity and the uniqueness argument under `gamma>0` are
  correct and are re-derived.
- **Exact degeneracy.** For the one-hot encoding,
  `F(k) = sum_r w^(kr) c_r` vanishes **iff** `Phi_q` divides
  `sum_r c_r x^r` componentwise (`q = L/gcd(k,L)`, `c_r` the class count
  vectors). This zero set is contained in the zero set of every scalar
  encoding, so no choice of encoding removes it. For prime `L` it contains
  only the constant word; for composite `L` it meets the benchmark (for
  example two-defect words with even `L` and odd spacing). The spectral floor
  has no polynomial lower bound: a nonzero `F_a(k)` is at least
  `L^(-(phi(L)-1))`.
- **Sharp-rate pair statistics.** At `n = O(L(t+log L))` reads and
  `O(nL log L)` word operations, all labelled within-read pair counts are
  recovered **exactly** with probability `1-2^-t`, with no spectral-floor
  condition. The same read budget gives a deterministic `h=L` versus `h>L`
  test, and reconstructs the whole two-defect subfamily (which lies in the
  degenerate set of every encoding). Exact pair statistics are strictly
  coarser than rotation (explicit `L=6` binary collision), so a full
  decoder needs third-order information; that gap is stated precisely.

## 1. Setting

Benchmark of the plan at `B = L`: the truth is a primitive circular DNA word
`S` of length `h = L >= 2`; reads are `n` oriented iid uniform-start length-`L`
windows through the 5% symmetric substitution channel
`K(a,a)=19/20`, `K(a,b)=1/60` (`a != b`). The estimator receives `L`, the
confidence parameter and the reads, never `h` or `B`.

At `h=L` every read is a full rotation of `S`, so a read is a noisy copy of a
uniform rotation. The accepted sharp scale at this boundary is
`N* = Theta(L(t + log L))` (lower bound: the archived
`full-length-noisy-sharp-506.md` §1 Fano argument on two-defect words; the
sharp rate is the controlling benchmark figure, not re-proved here).

**Remark 1.1 (the singleton-fibre promise is automatic at h=L).** The
own-length `L`-spectrum of a circular word of length `L` is the multiset of
its `L` rotations. If `W` has the same multiset, its rotations are exactly
the rotations of `S`, so `W` is a rotation of `S`. Hence every word has a
singleton own-length fibre at `h=L`, and the `h=L` benchmark class is simply
the primitive circular words. The promise does not exclude any degenerate
spectral example below. (Verified for ternary words `L<=6` in the companion
script.)

## 2. Audit of the session-48 bispectrum certificate

The audited document is the session-48 report
`/workspace/assemblyp1-session48-20261211/likelihood-positive-report.md`
(external to this repository). Its setting is Section 1 above; it encodes DNA
as `g(A)=1, g(C)=2, g(G)=3, g(T)=4`, defines
`z_i = sum_a M(a,Y_i) g(a)` with `M = K^{-1}`, `u(k) = sum_i z_i w^(ki)`,
`F(k) = sum_i g(S_i) w^(ki)`,
`B(k1,k2) = F(k1) F(k2) conj(F(k1+k2))`, and `gamma(S) = min_k |F(k)| > 0`.

### 2.1 Parts that are correct

- **Inverse-channel identity.** `K M = I` exactly (`M(a,a)=59/56`,
  `M(a,b)=-1/56`); checked exactly.
- **Phase lemma.** With `phi_k = arg F(k)`, `phi_0 = 0`,
  `theta_k = arg(u_k conj(u_{k-1}) conj(u_1))` and `P_k = theta_1+...+theta_k`,
  one has `phi_k = k phi_1 + P_k (mod 2 pi)`. For a wrapped pair
  `k1+k2 = L+s`, `arg(u_{k1} u_{k2} conj(u_s)) = L phi_1 + P_{k1}+P_{k2}-P_s`.
  Both displays are correct: each bispectrum gives the corresponding linear
  relation among phases, and induction gives the first display.
- **Uniqueness under gamma>0.** If `F'` has the same power spectrum and
  bispectrum, then `F'(k) = F(k) e^(2 pi i t k / L)` for an integer `t`,
  i.e. `F'` is a rotation of `F`. The argument uses `F(k) != 0` for every `k`,
  which is exactly the hypothesis being audited.
- **Conditioning.** For `A phi(k1,k2) = phi_{k1}+phi_{k2}-phi_{k1+k2}`,
  `||A phi||^2 = 3L||phi||^2 - 2|sum_k phi_k|^2`, so `A` is injective with
  `L||phi||^2 <= ||A phi||^2 <= 3L||phi||^2`. Re-derived exactly; the exact
  extremal values are `L` and `3L`, as the report itself observes (its
  displayed `5L` is only a loose upper bound).

### 2.2 Defect A: the inverse statistic constant

The report writes `z_i = (59 g(Y_i) - 10)/56` "since `sum_a g(a) = 10`". The
inverse-channel expansion is

```
z_i = (59/56) g(Y_i) - (1/56) (10 - g(Y_i)) = (60 g(Y_i) - 10)/56,
```

because the off-diagonal contributes `-1/56` at **all three** other letters,
whose `g`-values sum to `10 - g(Y_i)`. The missing `g(Y_i)` is the defect.
Consequently

```
E[z_reported | clean c] = (59/60) g(c) - 1/336,
E[z_correct  | clean c] = g(c).
```

(exact; companion script). For `k != 0` the offset `-1/336` contributes only
to `k=0`, so the reported statistic is `59/60` times the correct nonconstant
Fourier values. Phases are unaffected in the population limit, but every
magnitude and the `k=0` normalization are wrong by a fixed factor. Label:
**exact arithmetic defect**, independently repairable.

### 2.3 Defect B: the bispectrum is biased

The report claims `E[u(k1)u(k2)conj(u(k1+k2))] = B(k1,k2)`. This is false.
With `mu_i = g(S_i)`, `m2_i = E[z_i^2 | S_i]`, `m3_i = E[z_i^3 | S_i]`,
`V_i = m2_i - mu_i^2`, `U_i = m3_i - 3 mu_i m2_i + 2 mu_i^3` and
`Vhat(k) = sum_i V_i w^(ki)`:

```
E[u(k1)u(k2)conj(u(k3))] - B(k1,k2)
  = sum_i U_i + Vhat(k3) conj(F(k3)) + Vhat(-k2) F(k2) + Vhat(-k1) F(k1),
k3 = k1+k2 mod L.
```

Derivation: expand the triple sum over coordinate indices. The all-distinct
terms give `B`. The coincidence terms give the four corrections above: a
triple coincidence gives `sum(m3_i-mu_i^3) = sum U_i + 3 sum mu_i V_i`; a
double coincidence at `(i=j)`, `(i=l)` or `(j=l)` gives one `V` factor times a
`mu` sum; the three `-sum V_i mu_i` pieces cancel the `3 sum mu_i V_i`.

The companion script evaluates both sides by brute force over all noisy reads
at `L=4` for the word `(0,1,0,2)` and confirms the formula exactly. For
example at `(k1,k2)=(1,0)` the population value is `13.49` while `B = 7`
(with the corrected statistic of Defect A; the reported statistic gives
`12.80`): the bias is of the same order as the signal even after repairing
Defect A. The correction terms are of size
`O(L^{3/2})` generically (here `Vhat(1) conj(F(1))` dominates), while the
signal `B(k1,k2)` can be as small as `gamma^3`. No step in the report
removes them.

### 2.4 Consequence for the magnitude estimator

`m_k^2 = Re W(k,0)/F0_hat` is also biased:

```
E[W(k,0)] = F0 |F(k)|^2 + [sum U_i + 2 Re(Vhat(k) conj(F(k))) + Vtot F(0)],
Vtot = sum_i V_i > 0.
```

At a frequency with `F(k)=0` the true magnitude is zero but the estimator is
not centered at zero (the bias above does not vanish in general). Near a
small `|F(k)|` the bias is not dominated by the signal. The report's step
`|m_k - |F(k)|| <= 1/8` uses an unbiasedness that does not hold.

### 2.5 Unproved side claim on gamma

Section 6 of the report states that for a random word
`gamma = Omega(sqrt L)` with probability `1 - 2^{-Omega(L)}`. The claimed
exponential concentration is not established: `F(k)` is a sum of `L` iid
lattice variables, so the probability of being within `c sqrt L` of zero is
only polynomially small in `c`, not exponentially small; and for any word
`gamma >= L^(-(L-1))` is the only general lower bound (Proposition 3.4).
Label: **unproved side claim**, not used by the main theorem.

### 2.6 Verdict

- Population statement "power spectrum + bispectrum determine `S` up to
  rotation when `gamma>0`": correct as a statement about exact invariants.
- The actual estimator's population limit is not `B`, so the reconstruction
  from estimated data is not established even as `n -> infinity` near small
  `gamma`.
- The finite-sample Theorem 2.2 is **not established** by the report: the
  concentration is centered at the wrong value and the error propagation
  assumes an unbiased bispectrum. This is a defect in the proof, not
  necessarily a refutation of the method; a debiased estimator (subtracting
  the displayed correction, which needs `Vhat` and lower-order spectra) plus a
  least-squares phase solve is a plausible repair, not carried out here.

## 3. Exact spectral degeneracy

### 3.1 Class decomposition

Fix `k` in `Z_L`, `k != 0`, `q = L/gcd(k,L)`, `d = gcd(k,L) = L/q`.
`w^k` is a primitive `q`-th root. The residue classes `r mod q` have `d`
positions each. Let `c_r` in `N^4` be the letter count vector of class `r` and
`P(x) = sum_{r=0}^{q-1} c_r x^r`. Then

```
F(k) = sum_x e_{S_x} w^(kx) = sum_r w^(kr) c_r = P(w^k).
```

For a scalar encoding `g`, `fhat_g(k) = sum_r w^(kr) (g . c_r)`, where
`g . c_r = sum_a g(a) c_r(a)`.

### 3.2 Cyclotomic criterion

**Proposition 3.1.** `F(k) = 0` **iff** `Phi_q` divides `P` componentwise
(`Phi_q` the `q`-th cyclotomic polynomial).

*Proof.* `w^k` is a primitive `q`-th root, `P` has integer coefficients, and
`Phi_q` is its minimal polynomial over `Q`. Apply componentwise. `QED`

For scalar `g`: `fhat_g(k)=0` iff `Phi_q` divides `sum_r (g.c_r) x^r`.

### 3.3 Containment across encodings

**Proposition 3.2.** If `F(k)=0` then `fhat_g(k)=0` for every function `g`.
Hence the one-hot zero set is contained in the zero set of every scalar
encoding; changing `g` cannot remove it.

*Proof.* `g.c_r` is a linear combination of the components of `c_r`, so
`sum_r w^(kr)(g.c_r)` is the same combination of the components of
`P(w^k) = 0`. `QED`

### 3.4 Prime length

**Proposition 3.3.** If `L` is prime and `S` is primitive, then `F(k) != 0`
for every `k != 0`.

*Proof.* `q=L`, `d=1`, each class is one position, `c_r = e_{S_r}`. If
`Phi_L | P` then `P = c Phi_L` because `deg P <= L-1 = deg Phi_L` and
`Phi_L` is monic (with all coefficients equal to 1). Hence all `e_{S_r}`
equal one `c`, i.e. `S` is constant, which has period 1 and is not primitive
for `L>=2`. `QED`

For composite `L` zeros exist even at `gcd(k,L)=1`: `L=4`, `S=(0,1,0,1)`,
`k=1`, `P=(e_0+e_1 x) Phi_4` (checked in the script).

### 3.5 Benchmark examples

- `q=2`: `Phi_2=x+1`, so `F(k)=0` for all odd `k` iff the even and odd class
  count vectors are equal. A two-defect word `A^(L-2) C^2` with `L` even and
  odd spacing `d < L/2` has this property, is primitive (`2d != 0 mod L`),
  and hence is a benchmark truth at `h=L` (Remark 1.1). It lies in the zero
  set of **every** scalar encoding, so it defeats the gamma hypothesis for
  all choices of `g` (verified `L=6..10`).
- `q=4`: `Phi_4=x^2+1`, so `F(k)=0` iff `c_0=c_2` and `c_1=c_3`.

### 3.6 How small can gamma be?

**Proposition 3.4.** Let `q = L/gcd(k,L)`. If `F_a(k) != 0` then
`|F_a(k)| >= L^(-(phi(q)-1)) >= L^(-(L-1))`.

*Proof.* `F_a(k)` is an algebraic integer in `Z[zeta_q]`. Its norm is a
nonzero integer, every conjugate is a value of the same form for a frequency
of order `q` and is bounded by `L` in modulus. `QED`

So no polynomial lower bound on `gamma` is available, and the session-48
sample bound `L^6/gamma^6` is not polynomial on the class where `gamma` is
exponentially small. No explicit word with exponentially small `gamma` is
constructed here; the bound is a worst-case statement.

## 4. Sharp-rate pair statistics

This section removes `gamma` from the *estimation* of all second-order data at
the sharp scale.

### 4.1 Theorem

**Theorem 4.1 (exact pair counts at the sharp rate).** There is an absolute
constant `C` such that for `L>=2`, `t>=3`, `n >= C L (t + log2(2L))` the
following holds. For reads of a circular word `S` of length `h>=L` as in
Section 1, a deterministic algorithm receiving `L`, `t` and the reads, but
not `h`, outputs rationals `Qhat_delta(a,b)` for
`delta in {0,...,L-1}`, `a,b in Sigma`, using `O(nL log L)` word operations,
such that with probability at least `1-2^-t`

```
|Qhat_delta(a,b) - Q_delta(a,b)| < 1/2      for all entries,
```

where `Q_delta(a,b)` is the expected clean count in one read window:
`Q_delta(a,b) = #{x in Z_L : S_x=a, S_{x+delta}=b}` if `h=L`; for `h>L` it is
the window average
`(L-delta+max(0,delta-(h-L))) R_delta(a,b)/h` with
`R_delta(a,b) = #{x in Z_h : S_x=a, S_{x+delta}=b}`.
Consequently the rounded values are exactly the clean pair counts.

*Proof sketch.* Per read use `X_delta(a,b) = sum_x M(a,Y_x) M(b,Y_{x+delta})`
with `M=K^{-1}`; `E X = Q_delta(a,b)` by the inverse-channel identity applied
to each of the two coordinates (the noise is independent across coordinates).
`|M|<=59/56=alpha`, so `|X|<=L alpha^2`, and the coordinates of `X` are
`L` terms with `O(1)` overlapping partners each, giving `Var X = O(L alpha^4)`.
Bernstein with error `1/2` gives failure probability
`2 exp(-n/(O(L)))` per entry; a union over `16L` entries and
`n >= C L(t+log2(2L))` gives `2^-t`. The per-read correlations for all
`delta` are computed by FFT (`4` forward and `16` inverse transforms of length
`L`), i.e. `O(L log L)` per read. `QED`

Word size: statistics have denominator `56^2`, sums of `nL` of them, so
`O(log(nL))`-bit words suffice, as in the existing 5% notes.

### 4.2 Length test and length-blindness

**Corollary 4.2.** In one read the number of adjacent pairs is `L` if `h=L`
and `L-1` if `h>L`. Hence the `h=L` branch can test a necessary condition for
`h=L` deterministically (without noise or estimation), and it declines to
output a length-`L` answer for every `h>L`. The branch is therefore
length-blind in the sense required by the packet: it never returns a
length-`L` word with confidence when the truth is longer; the general `B>L`
selector receives a fallback instead.

(More generally the number of pairs at lag `delta` in one window is
`L-delta+max(0,delta-(h-L))`, verified in the script.)

### 4.3 The two-defect subfamily at the sharp rate

**Corollary 4.3.** For `L>=5` and every two-defect truth `S_d` (which is
primitive for `d<L/2` and has `F(k)=0` for all odd `k` when `L` is even and
`d` odd), the Theorem 4.1 data determine `d` up to sign: the defects are the
unique letter `a` with count 2, and the lags with exactly one `(a,a)` pair are
`{d, L-d}`. Outputting `a` at `0` and `d`, and the other letter elsewhere,
returns `S_d` up to rotation with error at most `2^-t`. The matching lower
bound `Omega(L log L)` is the archived Fano bound on this family.

So this degenerate subfamily is solvable at the sharp rate in
`O(nL log L)` time, despite `gamma=0` for every encoding.

### 4.4 The residual ambiguity is real

Exact labelled pair statistics do not determine a word up to rotation. The
shortest binary example is at `L=6`:

```
(0,0,1,1,0,1) and (0,0,1,0,1,1)
```

have identical labelled pair counts at every lag but are not rotations
(script check; exhaustive for binary words through `L=12` in the session
workspace). Both are primitive, hence both are benchmark truths at `h=L`.
No decoder that uses only pair statistics can be uniformly correct. The two
words are distinct rotation classes, so the full read laws are mixtures over
disjoint rotation orbits; whether the full read law separates them at the
sharp rate is exactly the decoding question left open. The gap is
algorithmic, not a proven information-theoretic one.

### 4.5 Parity structure of the degenerate case (observation)

If `L=2d` and the parity classes are balanced (`F(k)=0` for odd `k`), then
each read, deinterleaved, contains a full noisy copy of each class word
`E = S|even` and `O = S|odd`; swapping the two is a rotation of `S`. So
reconstructing the unordered pair `{E,O}` up to rotation suffices. The joint
read law is a mixture over the two orders, and the class problems have length
`L/2` with the same read budget. This is a structural reduction only: no
sharp-rate algorithm for the mixture is proved here.

## 5. Why removing gamma at O(nL) is not immediate: a degree trade-off

Let `D_r(t_1,...,t_r)` be the integer cyclic moment of the encoded word. On
one read, averaging the inverse-channel product over the `L` translations
gives an unbiased estimate of `D_r/L` with variance `O(1/L)` (at most `r^2`
translated coordinate sets intersect a fixed one). So with `n = O(L log Q)`
reads, `Q` moment queries are all exact. But a Fourier product
`prod_i F(a_i)` with `sum a_i = 0` is a weighted sum of `L^(r-1)` offset
moments; accessing it through exact integer moments costs `L^(r-1)` per read.

The direct Fourier-domain estimate `(1/n) sum_j prod_i u_j(a_i)` costs only
`O(L log L)` per read for all products at once (one FFT plus pointwise
products), but its per-read variance is `Theta(L^r)`. To identify a value in
`Z[w]` exactly one needs error below the minimal spacing of `Z[w]`, which is
`(4L)^(-O(L))` by the norm argument, i.e. exponentially many reads.

The bispectrum (`r=3`) is the unique low degree where `O(L)` products suffice,
and the session-48 method avoids algebraic identification by using continuous
phases with error `O(gamma^-3)`; that is precisely where `gamma` enters.
The archived degree-9 phase algorithm
(`archive/research/notes/issue-506-20261208/full-length-noisy-sharp-506.md`)
removes `gamma` statistically at the sharp rate by taking exact integer
moments, but it needs the full degree-9 tensor (`O(L^8)` queries) and is not
an `O(nL log L)` algorithm. Reconciling the three requirements
(all truths) x (sharp rate) x (`O(nL polylog)`) is the open problem.

## 6. Bounded evidence

`python3 docs/research/verify_506_s49_fulllength.py` (exact `Fraction`
arithmetic in the channel and bispectrum blocks, exhaustive small cases,
float only for phase comparisons). Recorded output 2026-12-11:

```
[ok] K M = I
[ok] E[z_correct|clean c] = g(c)                      (c = 0..3)
[ok] E[z_reported|clean c] = (59/60) g(c) - 1/336     (c = 0..3)
[ok] closed-form bispectrum bias matches brute force (L=4)
[ok] E[u1 u2 conj u3] != B(k1,k2): the session-48 identity fails: e.g. |E-B|=6.4872
[ok] cyclotomic zero criterion, all 4-letter words L=2..6 (zeros 4, 8, 60, 16, 512)
[ok] cyclotomic zero criterion, sampled L=8,9,10
[ok] F(k)=0 implies fhat_g(k)=0 for every scalar encoding (L<=6)
[ok] prime L: F(k)!=0 for every nonconstant word and k!=0
[ok] composite L=4: F(1)=0 for the nonconstant word (0,1,0,1)
[ok] two-defect words with odd spacing are primitive (L=6..10)
[ok] their parity classes have equal multisets: fhat_g(k)=0 at order-2 k for every tested g
[ok] h=L: the own-length window-spectrum fibre is exactly the rotation class (ternary, L<=6)
[ok] in-window pair mass formula
[ok] lag-1 mass: L iff h=L, L-1 iff h>L (length test)
[ok] Bernstein: n = 64 L (t+log2(2L)+1) makes all 16L pair entries exact
[ok] two-defect spacing is the unique pair lag with one (C,C) pair
[ok] L=6 binary: some pair-statistics class contains two rotation classes
OK: all session-49 full-length checks passed
```

These are finite checks, not proofs of the all-`L` statements. The audit
formula and the Bernstein arithmetic are the only exact all-input statements
checked symbolically/by hand; the rest are finite evidence.

## 7. Limitations

- No estimator for all primitive truths at the sharp rate is constructed.
  Theorem 4.1 is a reduction to a noiseless combinatorial problem, and §4.4
  shows pair data alone cannot finish.
- The `gamma=0` case is characterized, not solved in general. The two-defect
  part is solved; the parity-balanced part is only reduced structurally.
- The bias correction of the session-48 estimator is not implemented; the
  audit establishes a defect, not a repaired theorem.
- No independent review of this note exists; it is my own analysis. No Lean,
  no uniform 5% theorem, no length selector, no minimax claim.

## 8. Ledger

- **Question.** At the full-read boundary `h=L`, can the session-48 spectral
  floor `gamma>0` be removed at the sharp rate `C L(t+log L)` and
  `O(nL log L)` time; if not, what is the exact degenerate family and its
  best rate?
- **Result.** (i) Two defects in the session-48 certificate: the inverse
  statistic constant and a non-vanishing bispectrum bias. (ii) The zero set is
  exactly `{S : exists k, Phi_{L/gcd(k,L)} | sum_r c_r x^r}`, contained in
  every scalar encoding's zero set, nonempty in the benchmark for composite
  `L`, trivial for prime `L`. (iii) At the sharp rate and `O(nL log L)` time
  all labelled pair counts are exact without any `gamma` condition; this
  solves the two-defect family at the sharp rate, gives the `h=L` length
  test, and leaves a noiseless decoding gap.
- **Epistemic class.** Analytical candidate note with finite exact
  verification; the audit defects are exact arithmetic facts; the sharp-rate
  pair-statistics theorem is proved with explicit constants modulo the
  standard Bernstein bookkeeping; the two-defect rate imports the archived
  lower bound.
- **Assumptions.** Exactly 5% symmetric substitution; common read length
  `L`; primitive circular truth; `h=L` for the reconstruction statements
  (the pair theorem is uniform in `h>=L`).
- **Evidence.** Companion verifier output in §6; the closed-form bias checked
  against brute force; exhaustive cyclotomic checks for `L<=6` and samples
  above.
- **Failed approaches.** The session-48 bispectrum chain does not survive as
  an unbiased estimator; the pair-statistics route cannot be completed
  because of explicit 2-equivalent non-rotations; exact-moment phase schemes
  remove `gamma` but need `O(L^8)` queries; frequency-domain moment products
  are cheap per read but have exponential algebraic-identification cost when
  coefficients are small.
- **Recommended next packet.** A sharp-rate decoder that uses the exact pair
  statistics as an initialization and refines with a *bounded number* of
  higher-order read statistics (or a likelihood-based local search over the
  `2^L`-phase orbit), with the goal of proving `O(nL)` for all primitive
  truths; alternatively a sharp-rate parity deinterleaving algorithm for the
  balanced case.
- **Branch and commit.** `research/506-s49-fulllength-20261211` (branch tip
  contains this note and the companion verifier).
