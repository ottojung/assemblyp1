# h=L spread near-periodic: explicit O(L log L) FFT all-lag autocorrelation candidate with a pass/fail witness (#506, M2)

Status: research note; not audited; not Lean-checked. 2026-12-30, written
against `origin/optimal-noisy` at `8915e1e12`. It builds on
[spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
(audited PASS with repairs),
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md) (not audited),
[spread-alllag-hL-506.md](spread-alllag-hL-506.md) (not audited), and
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) (not
audited). The requested filename
`bl-balanced-spread-nearperiodic-fftcert-506.md` was not present in this
checkout or in the reachable git history; this note uses the nearest merged
all-lag/near-periodic notes instead. No leaf label is changed and milestone 2
is not claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation), **[open]**.

Companion finite verifier:
[verify_506_spread_nearperiodic_fft_alllag.py](verify_506_spread_nearperiodic_fft_alllag.py)
(stdlib only; `python3 -I`; exact rational comparisons for the pass/fail
witness; FFT/inverse-FFT over complex floats is used only as the O(L log L)
computation route and is checked to round to the exact integer autocorrelation
on the tested instances).

## Question

Give one concrete alternative O(L log L)-candidate statistic for the exact h=L
spread near-periodic / two-defect unique-lag family, with an explicit pass/fail
witness. This does not close M2.

## Setup (inherited, `h = L`)

`L = h >= 2`, circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`, lag profile
`c_P(d) = #{x in P : x+d in P}` for `d != 0 mod L`. Read
`Y_j = S_{R+j}` with iid symmetric substitution, `epsilon = 1/20`. Mark
`z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`, with
`p_bg = 1/20`, `p_def = 59/60`,
`E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`.
For lag `d != 0 mod L`,
`X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` and `E[X_d(Y) | R] = c_P(d)`.
[proved: correlation note Lemma 1; all-lag-hL verifier [A]-style checks.]

## 1. O(L log L) FFT candidate statistic (alternative to direct O(L^2))

**Definition (FFT all-lag chi autocorrelation).** [proved formula]

Let `v_j := 56 * chi_j in {-3,57}` be the integer-scaled chi vector. Define the
DFT and inverse DFT (unscaled forward convention)
`V_k = sum_{j=0}^{L-1} v_j * exp(-2*pi*i*j*k/L)`,
`v_j = (1/L) sum_{k=0}^{L-1} V_k * exp(2*pi*i*j*k/L)`.
The all-lag circular autocorrelation is

```
N_v(d) := sum_{j in Z_L} v_j v_{j+d} = (IFFT(|V_k|^2))_d,    d in Z_L,
X_d(Y)  = N_v(d) / 56^2.
```

*Proof of the identity.* `|V_k|^2 = sum_{j,m} v_j v_m exp(-2*pi*i*(j-m)*k/L)`,
and `(1/L) sum_k exp(2*pi*i*k*(d-(j-m))/L)` is `1` when `j-m == d mod L` and
`0` otherwise, so the inverse DFT gives `sum_m v_{m+d} v_m = N_v(d)`.  ∎
[proved algebra; verifier `check_fft_matches_direct` confirms the rounded FFT
output equals the exact direct integer autocorrelation on the tested instances.]

**Cost.** [proved, standard] One forward DFT, one pointwise product, one inverse
DFT: `O(L log L)` arithmetic operations per read (Cooley-Tukey when `L` is a
power of two, Bluestein/chirp-Z in general). This computes the whole vector
`(X_d)_{d=0}^{L-1}` in one pass, in contrast to direct per-lag evaluation which
costs `O(L)` per lag and `O(L^2)` for all lags. [proved]

**Budget status (no M2 closure).** [proved arithmetic] With `n = Theta(L log L)`
reads, the FFT-all-lag route costs `O(n L log L) = O(L^2 (log L)^2)`, which is a
`log L` factor above the `O(nL)=O(L^2 log L)` budget. The direct all-lag route
costs `O(n L^2)`. Therefore this is an explicit over-budget candidate, not an
M2-closure route. [numerical: verifier `check_cost_boundary`.]

## 2. Pass/fail witness (same certificate, FFT-computed)

Use the ALLLAG-hL certificate condition (all-lag-hL-506.md, Lemma 2): for a
finite admitted candidate class `C_adm(L)`, candidate profile `c_P`, empirical
profile `barX_d = (1/n)sum_r X_d(Y^(r))`, margin `gamma>0`,

```
PASS  iff  err(P) < gamma/2  AND  sep(P, C_adm) >= gamma,
FAIL  otherwise,
```

where `err(P)=max_{d!=0} |barX_d-c_P(d)|` and
`sep(P,C_adm)=min_{Q!=P} max_{d!=0} |c_P(d)-c_Q(d)|`.

PASS implies `P` is the unique minimizer of `err(*)` over `C_adm(L)` (Lemma 2 of
all-lag-hL-506.md). [proved; this note does not re-prove it.]

**Concrete finite witness (two-defect unique-lag family).** [proved finite check]

Family: odd `L>=5`, `P_{L,d0}={0,d0}`, `d0 in {1,...,(L-1)/2}`, `f=2`.
Profile: `c(d0)=c(L-d0)=1`, else `0`; hence `sep=1` for distinct members.
(verifier `check_fft_matches_direct`, `check_affine_identity`, and the family
separation logic inherited from all-lag-hL.)

Witness instance (`L=11`, true `P={0,3}`, `gamma=1`, 200 deterministic LCG
pseudo-reads, noise model parameters used by the generator as a concrete finite
sample; this is a finite witness, not a concentration proof):

- `barX` is computed by the FFT route and equals the direct route exactly on the
  integer-scaled values (`bar_fft == bar_direct`).
- `err(P)=max_d |barX_d-c_P(d)| < 1/2`, `sep(P,C_adm)=1`, therefore **PASS** for
  the true candidate.
- the same `barX` evaluated against wrong candidate `Q={0,1}` has `err(Q)>1/2`,
  therefore **FAIL** for `Q`.
- the null profile `barX=0` has `err(P)=1`, therefore **FAIL**.
- a borderline perturbation with error exactly `gamma/2` is **FAIL** (strict
  inequality). [proved finite witness; verifier `check_pass_fail_witness_fft`.]

## 3. Obstruction / boundary (sharpened statement)

**A. What this gives.** [proved/judgement] The full all-lag chi profile is a
concrete `O(L log L)`-per-read computable candidate statistic, and the ALLLAG-hL
pass/fail condition gives an explicit finite certificate rule on that statistic
for the exact two-defect unique-lag family.

**B. Why it does not close M2.** [proved/open]
1. Computation: `O(L log L)` per read is `log L` above the `O(L)` per-read /
   `O(nL)` total budget required by #506 M2.
2. Statistics: the witness above is a finite deterministic sample; a uniform
   finite-sample concentration proof that `err(P) < gamma/2` holds with the
   required probability under the #506 read budget is not proved here.
3. Class: the witness is for the exact two-defect unique-lag family, not the
   full spread near-periodic `h=L` class.

**C. Sharpened obstruction to this FFT/quadratic certification route.** [proved
route obstruction + judgement] For this quadratic all-lag statistic, the
computation obstruction is exactly the `log L` FFT factor (not larger) while the
direct route is `L`; the statistical obstruction is the per-lag SNR/certification
load recorded in the correlation note (Proposition 3 / Lemma 2) and the all-lag
necessity in spread-nearperiodic2-alllag (Proposition QS / ALL-3). Therefore any
closure along this same quadratic all-lag route would need either an `O(L)`-time
all-lag autocorrelation computation (open; Conjecture ALL-C in
spread-nearperiodic2-alllag) or a different proof that avoids materializing all
lags separately. No such `O(L)` computation or alternative certificate is given
here. [open]

## 4. Status

- [proved] FFT circular-autocorrelation identity for `X_d`; exact integer
  agreement with direct O(L^2) computation on tested instances.
- [proved] explicit finite PASS/FAIL witness for the two-defect unique-lag
  family using the FFT-computed empirical profile.
- [proved arithmetic] FFT route is O(L log L) per read, hence log L over the
  O(nL) total budget; direct is O(L^2) per read.
- [open] O(L)-per-read all-lag computation/certification; finite-sample
  concentration under the #506 budget; extension beyond the two-defect family;
  any non-quadratic route; M2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_fft_alllag.py`
  (includes `--mutate` failure mode)

No closure claim.
