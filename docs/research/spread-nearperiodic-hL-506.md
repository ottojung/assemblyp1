# h=L spread near-periodic: obstruction/certificate boundary (follow-up) (#506, M2)

Status: research note; not audited; not Lean-checked. 2026-12-28, written
against `origin/optimal-noisy` at `6c0ab9be`. It isolates the exact `h = L`
near-periodic boundary left by the direct-correlation note
[spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
(audited PASS with repairs R-SPCA-1..R-SPCA-4,
[spread-nearperiodic-correlation-506-audit.md](spread-nearperiodic-correlation-506-audit.md)).
It also uses the `h = L` row in
[list-completeness-map-506.md](list-completeness-map-506.md) (audited) for
context. The requested file `docs/research/spread-shift-direct-506.md` was not
present in this checkout; this note therefore builds on the correlation note and
list-completeness map only. No leaf label is changed and milestone 2 is not
claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, what is the
exact obstruction/certificate boundary left by the existing direct-correlation
note? Give one explicit sufficient condition or one explicit finite witness
family that would close/open that subcase.

## Setup (inherited, `h = L`)

`L = h >= 2`, circular word `S` over DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`. Read
`Y_j = S_{R+j}` with iid symmetric substitution, `epsilon = 1/20`. Mark
`z_j = [Y_j != a]`, chi feature
`chi_j = (60 z_j - 3) / 56`, with
`p_bg = 1/20`, `p_def = 59/60`,
`E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`.
For lag `d != 0 mod L`,
`X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` and `c_P(d)=#{x in P : x+d in P}`.
[proved: correlation note Lemma 1 setup; verifier [A].]

## A. What the existing h=L direct correlation note already gives

The existing note already gives the following exact h=L boundary pieces.

1. **Per-lag unbiased O(L) statistic.** [proved, correlation note Lemma 1]
   For fixed `R` and `d != 0`, `E[X_d(Y) | R] = c_P(d)`, computable by one
   `O(L)` pass per read using only `Y,a,d`.
2. **k-lag vector.** [proved, Corollary 1a] `T_D(Y)=(X_d(Y))_{d in D}` has
   mean `(c_P(d))_{d in D}` and costs `O(kL)` per read; hence `O(L)` per read
   only when `k=O(1)`.
3. **Exact null variance.** [proved, Lemma 2]
   On `a^L`, `E[X_d]=0` and `Var(X_d)=L*s0^2` when `2d != 0 mod L`, else
   `2L*s0^2`.
4. **Direct-route SNR/coverage obstruction.** [proved algebra + Gaussian-
   surrogate threshold, Proposition 3] For `n <= C L (u+ln L)` reads and direct
   per-lag evaluation of `m_u` candidate lags, certifying every lag at
   combined SNR threshold `T(L,delta)=2 ln(m_u/delta)` needs
   `k_avg >= m_u*s0^2*T(L,delta)/(C(u+ln L)) ~ (s0^2/C)L`; fixed `k=O(1)` fails
   for all sufficiently large `L`. This is a route obstruction, not a word-RAM
   lower bound.
5. **Fixed-lag counterexample.** [proved, correlation note §3] `L=11`,
   `P={0,3}` gives `c_P(3)=c_P(8)=1` and other nonzero lags 0, so `X_1` has
   the same mean as null for every read.
6. **Noise-pair density.** [proved, Lemma 4] Expected marked-pair count is
   `E[Z(Z-1)] >= L^2/400 - L/400` for all `f>=0`, so pair enumeration is
   `Theta(L^2)` expected per read even for sparse defects.

## B. Exact h=L boundary left open

The h=L near-periodic subcase is not closed by the correlation note. The exact
remaining boundary is:

- **Certified:** for every fixed lag `d`, the direct estimator `X_d` is an
  explicit unbiased `O(L)`-per-read certificate of `c_P(d)` (moment level), and
  any fixed constant-size lag set `D` is `O(L)` per read. [proved]
- **Obstructed (direct per-lag route only):** certifying the whole candidate lag
  profile by separate direct lag evaluations under the read budget of #506 needs
  `Theta(L)` lag-evaluations per read, hence `Theta(L^2)` work/read. Pair
  enumeration is also `Theta(L^2)` expected. [proved / proved algebra +
  surrogate threshold]
- **Open:** a non-enumerative all-lag `O(L)`-per-read statistic/certifier for the
  relevant h=L near-periodic class; any finite-sample (non-surrogate) certificate
  for the direct statistic; any word-RAM lower bound; any FFT/sub-quadratic
  method; and therefore milestone 2. [open]

This is consistent with the list-completeness map: `R0` (`h=L`) has listed
separated/rigid/near-periodic special rows, while near-periodic full-length
truths with `D(S) < tau_0(L)` remain open in general (LC-O4 context). The
correlation note addresses a spread near-constant defect profile, not the whole
`R0` near-periodic class. [judgement]

## C. One explicit finite witness family (opens the direct fixed-lag route)

The family below is a small exact witness family. It does **not** close h=L; it
makes the direct-route gap concrete.

### Definition (two-defect unique-lag family)

For odd `L >= 5` and `d0 in D_u(L) := {1, ..., (L-1)/2}`, let
`S_{L,d0}` be the circular word of length `h=L` over `{a,b,c,d}` with
`a` background and exactly two defects

```
P_{L,d0} = {0, d0},   S_{L,d0}(0)=b, S_{L,d0}(d0)=b, S_{L,d0}(x)=a otherwise.
```

(Any defect letter `!=a` gives the same mark profile; `b` is fixed for
concreteness.) This is near-constant with `f=2`; it lies in the spread
near-periodic regime when `f <= L/8`, i.e. `L >= 16`. [proved by definition]

### Lemma C1 (unique-lag profile). [proved]

For odd `L >= 5` and `d0 in D_u(L)`,
`c_{P_{L,d0}}(d0)=c_{P_{L,d0}}(L-d0)=1` and `c_{P_{L,d0}}(d)=0` for every other
nonzero `d mod L`.

*Proof.* `P={0,d0}` has ordered equalities `0+d=d0` and `d0+d=0 mod L`, i.e.
`d=d0` or `d=-d0`. No other translate of a defect lands on a defect.  ∎

### Corollary C2 (fixed direct lag misses the family). [proved]

For fixed `d != 0` and any `d0 in D_u(L) \ {d, L-d}`,
`E[X_d(Y) | R, S_{L,d0}] = 0 = E[X_d(Y) | R, a^L]` (same as the null
expectation for this lag, at expectation level), while
`E[X_{d0}(Y) | R, S_{L,d0}] = 1`. Therefore no single fixed-lag direct statistic
`X_d` certifies the family `{S_{L,d0} : d0 in D_u(L)}`. [The equality is an
expectation-level obstruction; finite-sample separation needs the variance/SNR
bound of correlation note Lemma 2/Corollary 2a.]

### Corollary C3 (constant-certificate sufficient condition, restricted).
[proved at expectation/profile level; finite-sample certificate open]

If a constant-size set `D` is known a priori to contain the true unique lag
`d0` (up to `±`) for a word in this family, then `T_D` is an explicit
`O(|D|L)=O(L)`-per-read unbiased statistic whose mean profile contains the
coordinate `d0` with value 1 and all other family coordinates 0. This is a
sufficient condition for the restricted known-candidate subcase only; it does
not supply the candidate set `D` from reads, does not give a finite-sample
decision rule, and does not close the unrestricted h=L near-periodic case.

## Explicit finite witness instances (labeled numerical/exact)

The verifier checks the following instances (exhaustive small-channel
enumeration for `L in {7,11}` in the fixed-lag/mean checks; exact
algebraic/profile checks for the unique-lag family over
`L in {5,7,11,17,31,401}`; and exact/concrete arithmetic for the
constant-certificate profile and direct-route cost/SNR formulas):

- `L=11, d0=3` (the correlation-note counterexample instance): profile
  `[0,0,1,0,0,0,0,1,0,0]` over `d=1..10`; `X_1` mean 0, `X_3` mean 1.
- `L=17, d0 in {1,...,8}`: every member has unique-lag profile and is missed by
  every fixed lag not equal to `±d0` (algebraic/profile check; not
  channel-enumerated).
- `L=401, d0 in {1,2,200}`: unique-lag profile and cost arithmetic
  (algebraic/profile and arithmetic checks only, not 2^401 channel enumeration;
  all-lag direct evaluation `m_u*L = 200*401` per read, while one certified
  lag costs `L=401`; the SNR/coverage obstruction is asymptotic and is not
  active at this small `L` under the stated budget constants).

These are finite witness instances, not a proof for all L beyond Lemma C1/C2.

## Consequence (boundary statement)

The h=L near-periodic direct-correlation route is exact and useful at the
per-lag level, but the unrestricted all-lag certification needed by this family
is not provided by any fixed O(1)-lag statistic and is obstructed for direct
per-lag evaluation by Proposition 3 of the correlation note. Closing the
subcase would require either a new O(L)-per-read global certificate (not
exhibited) or a proved way to produce a constant-size true-candidate lag set
from reads within the #506 budget. [judgement]

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL.py`
  (stdlib-only; exact `Fraction` arithmetic and exhaustive small-channel
  enumeration for the channel/mean checks, plus `float`/`log` arithmetic for
  the SNR-threshold cost comparison; `--mutate` flips one assertion and exits
  1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [spread-nearperiodic-correlation-506-audit.md](spread-nearperiodic-correlation-506-audit.md)
- [list-completeness-map-506.md](list-completeness-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
