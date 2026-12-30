# BL-balanced spread near-periodic (A=3, h=L): FFT all-lag certificate candidate (#506 M2)

Status: research note; not audited; not Lean-checked. 2026-12-30, written
against `origin/optimal-noisy` at
`research/506-s51-bl-balanced-spread-fft-cert-20261230`.
It targets the h=L spread near-periodic all-lag/certificate gap recorded in
the S51 handover (priority 2) and the audited
[bl-balanced-spread-nearperiodic-audit-506.md](bl-balanced-spread-nearperiodic-audit-506.md)
(A=2 family) / [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
(general obstruction). No milestone 2 closure is claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation), **[open]**.

## Question

For the explicit A=3 fixed spread-near-periodic `B=L=h` exact-positive family
below, is there an explicit non-quadratic/FFT/convolution-style certificate
candidate evaluable in `O(L log L)` per read? If so, does it give the needed
uniform `O(nL)` certificate? (One small concrete step only; no M2 closure.)

## Exact family (A=3, spread near-periodic, g_* periodic)

Fix `m >= 3`, `L = 3m = B = h`. Let `a` be a background DNA letter and
`b != a` a defect letter. Define the circular word `S = S_{3,m}` over
`{a,b,c,d}` by
```
P = {0, m, 2m},   S(x)=b for x in P,   S(x)=a otherwise.
```
This is a constant-background (`g_* = a^L`, periodic) word with `A=|P|=3`
defects, placed at equal spread `m=L/3` (spread near-periodic / near-constant,
defect fraction `3/L <= 1/3`). The autocorrelation is exact-positive at the
period lags. [proved by definition]

## A. Profile (exact)

**Lemma A1 (three-spike profile).** [proved]
For `L=3m`, `P={0,m,2m}`,
`c_P(0)=3`, `c_P(m)=c_P(2m)=3`, and `c_P(d)=0` for every other `d mod L`.

*Proof.* `x+d in P` for `x in P` iff `d` is a difference of two elements of
`P={0,m,2m} mod 3m`. Differences are `0,m,2m,-m=2m,-2m=m,0`, so every defect
is hit exactly when `d in {0,m,2m}` and no defect is hit otherwise. ∎

Thus the family is an exact-positive periodic-spike profile: the only nonzero
nonidentity lags are the two spread lags `m,2m`, each with correlation 3.

## B. FFT/convolution all-lag certificate candidate (O(L log L) per read)

**Definition (chi autocorrelation).** [proved setup, as in the audited
correlation notes] For one read `Y` of length `L`,
`z_j=[Y_j!=a]`, `chi_j=(60 z_j-3)/56`, and
`X_d(Y)=sum_{j in Z_L} chi_j chi_{j+d}`, `d in Z_L`.
Then `E[X_d(Y)|R]=c_P(d)` for `d!=0` and `E[X_0(Y)|R]=sum_j E[chi_j^2|R]`.

**Lemma B1 (affine reduction).** [proved]
With `A=57/56`, `B=-3/56`, `Z=sum_j z_j`,
`X_d = L B^2 + 2(A-B)B Z + (A-B)^2 N(d)`, where
`N(d)=sum_{j in Z_L} z_j z_{j+d}` is the cyclic autocorrelation of the binary
mark vector. (Same identity as spread-nearperiodic2-alllag-506 Lemma ALL-1.)

**Lemma B2 (FFT evaluation).** [proved, standard convolution + arithmetic]
Let `F` be the length-`L` discrete Fourier transform over C (or over a suitable
integer/number-theoretic ring; real FFT in word-RAM accounting). Since `N` is
the cyclic autocorrelation of `z`, `N(d)=sum_j z_j z_{j+d}`,
`N = IDFT(|DFT(z)|^2)`, computed as one forward DFT, `L` pointwise squares, and
one inverse DFT. Therefore the whole vector `(N(d))_{d=0}^{L-1}`, and hence the
whole chi statistic vector `(X_d)_{d=0}^{L-1}`, is computable in `O(L log L)`
arithmetic operations per read (FFT model / word-RAM with the usual
fixed-precision real or integer FFT accounting; the integer values `N(d) <= L`
can be recovered by rounding/NTT). This is non-quadratic in `L` (it beats direct
`Theta(L^2)` all-lag evaluation) but not `O(L)`.

*Proof.* Let `w(j)=z(-j)`. Then the cyclic convolution
`(w * z)(d)=sum_j z(-j)z(d-j)=sum_i z(i)z(i+d)=N(d)`, and for real `z`,
`DFT(w)(k)=conj(DFT(z)(k))`. Hence
`DFT(N)(k)=DFT(w)(k)DFT(z)(k)=|DFT(z)(k)|^2`. ∎

**Certificate candidate (mean/profile level, this family).** [proved at profile
level for `d != 0`; finite-sample decision rule not proved here]
For `S_{3,m}` the defect autocorrelation profile is `c_P(0)=3`, `c_P(m)=c_P(2m)=3`,
and `c_P(d)=0` otherwise (Lemma A1). For `d != 0`, `E[X_d(Y)|R]=c_P(d)`, so an FFT
computation of `(X_d(Y))_{d=0}^{L-1}` gives the full chi statistic vector in
`O(L log L)` per read, and averaging the `d != 0` entries over `n` reads gives an
unbiased estimator of the nonzero-lag defect profile. (The `d=0` entry has mean
`sum_j E[chi_j^2|R]=(L-3)s0+3*s1`, not `c_P(0)`.) A threshold rule on the averaged
nonzero-lag profile is therefore a natural certificate candidate for this family,
not a proved finite-sample uniform certificate.

## C. Why this does NOT give the needed uniform certificate

**Proposition C1 (log-factor budget gap).** [proved arithmetic]
The #506 M2 budget is worst-case `O(nL)` total, i.e. `O(L)` per read. FFT gives
`O(L log L)` per read, hence `O(n L log L)` total, a `Theta(log L)` factor over
budget. For example at `L=262144`, `log2 L = 18`, so the FFT route is 18x over
the linear per-read accounting (operation-count level, before constants).
Therefore the FFT all-lag certificate candidate does NOT satisfy the stated
`O(nL)` uniform requirement.

**Proposition C2 (naive FFT is also not a finite-sample certificate as stated).**
[proved as an obstruction statement]
Even ignoring the log factor, the raw FFT output is the exact all-lag statistic
vector, not a finite-sample decision certificate: one still needs (i) a
finite-sample concentration bound for the averaged all-lag vector under the
epsilon=1/20 read noise, (ii) a uniform threshold/selection rule over all
`B>=L`, `0<delta<=1/8`, and (iii) word-RAM-realizable bounded-precision
arithmetic. None of (i)-(iii) is supplied here. Moreover, per-read sparse
recovery of the two spike lags is not directly available because the spike is in
the mean over `n` reads while individual reads have dense Bernoulli(1/20)
noise marks.

**Corollary C3 (status).** [judgement]
FFT/convolution gives an explicit non-quadratic all-lag profile *candidate*
for this A=3 family at `O(L log L)` per read, but it is not an `O(L)`-per-read
certificate and not a proved finite-sample uniform certificate under the #506
budget. The O(L)-per-read all-lag gap remains open.

## D. Small-L verification (exact/profile + FFT candidate)

The verifier checks, for `m in {3,4,5,7,11,37}` (`L=3m`):
- Lemma A1 profile exactly.
- Lemma B1 affine reduction exactly on all binary vectors of small L and on
  deterministic samples for larger L.
- FFT/inverse-FFT circular autocorrelation equals direct `N(d)` exactly over
  integer-exact DFT checks on small L and numerically (integer-rounded) on
  larger L.
- The averaged FFT profile over a deterministic pseudo-sample has its two
  largest nonzero-lag means at `m,2m` for the stated instances.
- The O(L log L) vs O(L) operation-count gap is recorded.

## Evidence

- `python3 -I docs/research/verify_506_bl_balanced_spread_nearperiodic_fftcert.py`
  (stdlib-only; exact `Fraction` arithmetic for profile/affine checks; exact
  integer/complex FFT-vs-direct checks on small instances; `--mutate` flips one
  assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [bl-balanced-spread-nearperiodic-audit-506.md](bl-balanced-spread-nearperiodic-audit-506.md)
- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the A=3 spread near-periodic `B=L=h` family (`P={0,m,2m}`,
`L=3m`), give an explicit O(L log L)-per-read FFT/convolution all-lag
certificate candidate or a sharper obstruction.

**Result:** [proved] Lemma A1 gives the exact three-spike profile
(`c_P(m)=c_P(2m)=3`, else 0). [proved] Lemma B2 gives an explicit
FFT/convolution computation of the full all-lag vector in O(L log L) per read
(same statistic as direct all-lag correlation). [proved] This is a log(L)
factor over the #506 O(nL) budget and is not a finite-sample uniform
certificate as stated (Proposition C1/C2). [open] O(L)-per-read all-lag
certificate, finite-sample decision rule, and M2 remain open.

**Epistemic class:** proved profile/affine/FFT-identity + proved budget-gap
obstruction + finite exact/numeric checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L=h=3m`; A=3 periodic-spike family; branching allowed;
estimator blind to `h,B`; target `N_A <= C N*(B,L,delta)` uniformly.

**Evidence:** `verify_506_bl_balanced_spread_nearperiodic_fftcert.py`
(`OK ...`); `--mutate` fails. `check-research-docs.py` passes.

**Failed approaches / judgement:** Direct all-lag evaluation is Theta(L^2) per
read. FFT gives the full profile in O(L log L) per read but overshoots the
O(nL) total budget by log L and does not by itself supply a finite-sample
uniform certificate. No O(L)-per-read all-lag certificate exhibited.

**Recommended next packet:** Either (a) prove a word-RAM lower bound/obstruction
showing all-lag certification for this family needs omega(L) per read (or
omega(nL) total) in the relevant model, or (b) find a genuinely sub-L-log-L /
O(L)-amortized certificate exploiting the 3-spike mean structure (not per-read
sparse recovery of dense-noise reads). No M2 closure claim.

**Branch:** `research/506-s51-bl-balanced-spread-fft-cert-20261230`
**Commit:** (this commit)
