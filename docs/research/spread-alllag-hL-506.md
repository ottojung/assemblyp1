# h=L spread all-lag: one explicit finite correlation certificate condition / obstruction boundary (#506, M2)

Status: research note; not audited; not Lean-checked. 2026-12-28, written
against `origin/optimal-noisy` at `73bfc21a`. It builds on
[spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
(audited PASS with repairs R-SPCA-1..R-SPCA-4),
[spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md) (not audited),
[spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md) (not
audited), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label
is changed and milestone 2 is not claimed.

Scope lock: exactly `epsilon = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates.

Labels: **[proved]** (proved here / direct finite-exact check), **[numerical]**
(exact arithmetic on stated instances), **[judgement]** (interpretation), **[open]**.

## Question

For `h = L` spread near-periodic (near-constant, few defects) words, isolate one
explicit all-lag finite certificate condition (inputs/inequality/pass-fail) that
would imply the needed separation, or give a precise obstruction.

## Setup (inherited, `h = L`)

`L = h >= 2`, circular word `S` over a DNA alphabet of size 4 with background
letter `a`, defect set `P = {x : S_x != a}`, `f = |P|`, lag profile
`c_P(d) = #{x in P : x+d in P}` for `d != 0 mod L`. Read
`Y_j = S_{R+j}` with iid symmetric substitution, `epsilon = 1/20`. Mark
`z_j = [Y_j != a]`, chi feature `chi_j = (60 z_j - 3) / 56`, with
`p_bg = 1/20`, `p_def = 59/60`, `E[chi|bg]=0`, `E[chi|def]=1`,
`s0 = E[chi^2|bg] = 171/3136`, `s1 = E[chi^2|def]=3195/3136`. For lag `d != 0`,
`X_d(Y) = sum_{j in Z_L} chi_j chi_{j+d}` and `E[X_d(Y) | R] = c_P(d)`.
[proved: correlation note Lemma 1; verifier [A].]

Let `D_all(L) := {1, ..., L-1}` (all nonzero directed lags modulo `L`; note
`c_P(d)=c_P(L-d)`, so the undirected candidate set of size `(L-1)/2` used in the
correlation-note SNR boundary is the corresponding quotient). For a finite read sample
`Y^(1),...,Y^(n)` define the all-lag empirical mean

```
barX_d := (1/n) * sum_{r=1}^{n} X_d(Y^(r)),    d in D_all(L).
```

## 1. One explicit all-lag finite certificate condition (inputs/inequality/pass-fail)

**Definition (ALLLAG-hL certificate).** [definition]

*Inputs (all finite/explicit):*
- `L >= 5` odd (for the concrete unique-lag family below; the condition is
  stated for general `L>=2`),
- background letter `a`,
- a finite admitted candidate class `C_adm(L)` of circular length-`L` words with
  background `a` (or equivalently their defect sets/profiles),
- a candidate `P` with profile `c_P`,
- a read sample `Y^(1),...,Y^(n)`,
- confidence parameter `delta in (0,1/8]` (intended for the open finite-sample
  attainment theorem; this pass/fail inequality itself does not use `delta`),
- separation margin `gamma > 0` (a fixed rational/real threshold).

*Finite computation:*
- compute `c_P(d)` for all `d in D_all(L)` (finite table),
- compute `barX_d` for all `d in D_all(L)` (finite statistic),
- let `err(P) := max_{d in D_all(L)} |barX_d - c_P(d)|`,
- let `sep(P, C_adm) := min_{Q in C_adm(L), Q != P} max_{d in D_all(L)} |c_P(d) - c_Q(d)|`.

*Pass/fail inequality:*

```
PASS  iff  err(P) < gamma/2  AND  sep(P, C_adm) >= gamma.
FAIL  otherwise.
```

This is an all-lag condition: it inspects every `d in D_all(L)`. It is finite
whenever `C_adm(L)` is finite (the two-defect family below is finite). It is a
certificate condition on observed statistics and declared profiles, not a
proof that the reads were generated from `P`.

## 2. What PASS implies (needed separation) [proved]

**Lemma 2 (PASS implies profile separation / nearest-profile identification).**
[proved]

Assume PASS holds for candidate `P` with margin `gamma > 0`. Then for every
`Q in C_adm(L)`, `Q != P`,

```
max_{d in D_all(L)} |barX_d - c_Q(d)| > gamma/2 > err(P).
```

Consequently `P` is the unique minimizer of `err(*)` over `C_adm(L)`: no other
admitted candidate is within all-lag empirical error `gamma/2` of the sample.

*Proof.* By PASS, `sep(P,C_adm) >= gamma`, so choose `d` with
`|c_P(d)-c_Q(d)| >= gamma`. By PASS, `|barX_d-c_P(d)| < gamma/2`. Therefore
`|barX_d-c_Q(d)| >= |c_P(d)-c_Q(d)| - |barX_d-c_P(d)| > gamma - gamma/2 = gamma/2`.
The minimizer claim follows since `err(P) < gamma/2`.  ∎

**Corollary 2a (two-defect unique-lag family).** [proved]

For odd `L >= 5`, let `C_adm(L) := {{0,d0} : d0 in {1,...,(L-1)/2}}` (defect
sets up to the convention of Corollary C2 in the h=L note; background `a`). The
lag profile is rotation-invariant (`c_{rot^k P}=c_P`), so this is identification
of the rotation/profile class; the representative `{0,d0}` is used (consistent
with h=L note Corollary C2). For `P={0,d0}` and `Q={0,d1}`, `d0!=d1`, Lemma C1
of [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md) gives
`c_P(d0)=1, c_Q(d0)=0`, hence `sep(P,C_adm) >= 1`. Therefore PASS with
`gamma = 1` implies exact identification of this profile class (equivalently of
`d0` in this representative family) among `C_adm(L)` by the all-lag empirical
profile. [proved: profile separation is an exact finite identity; statistical
attainment of `err(P) < 1/2` is not proved here.]

## 3. Finite pass/fail witness (exact, small L) [proved / numerical]

The verifier checks the following explicit finite instances of the ALLLAG-hL
condition.

- **PASS witness (exact synthetic profile).** `L=11`, `P={0,3}`, `C_adm` the
  two-defect unique-lag family, `gamma=1`. For the exact profile `barX_d :=
  c_P(d)` (zero-noise/infinitely concentrated sample surrogate), `err(P)=0 < 1/2`
  and `sep(P,C_adm)=1 >= 1`, so PASS. The nearest wrong candidate `Q={0,1}` has
  `max_d |barX_d-c_Q(d)| = 1 > 1/2`. [proved finite check]
- **FAIL witness (wrong candidate).** Same `L,P,C_adm,gamma`, but certificate
  evaluated at wrong candidate `Q={0,1}` against the same sample profile
  `barX_d=c_P(d)`: `err(Q)=1`, so FAIL. [proved finite check]
- **FAIL witness (noise-swamped sample).** `L=11`, `P={0,3}`, `gamma=1`,
  `barX_d := 0` for all d (null-like sample): `err(P)=1`, so FAIL. [proved finite
  check]
- **Family separation.** For `L in {5,7,11,17,31,401}` and all distinct members of
  the two-defect family, `sep(P,C_adm)=1`. [proved finite/exact profile check]

These witnesses certify the condition's pass/fail semantics and its separation
implication; they do not certify that real noisy reads satisfy PASS within the
#506 read budget.

## 4. Cost / obstruction boundary (why this is not an O(nL) closure) [proved / open]

**Lemma 4 (direct all-lag evaluation cost).** [proved]

Evaluating `barX_d` for every `d in D_all(L)` by the direct formula costs
`O(L)` word-RAM work per lag per read (with chi values handled in integer or
rational scaled form, as in the correlation-note cost model) and therefore
`O((L-1) * L) = O(L^2)` per read, or `O(n L^2)` for `n` reads. This is a
factor `L` above the #506 `O(nL)` per-sample runtime obligation. [proved by
Lemma 1 / Corollary 1a of the correlation note.]

**Obstruction 5 (direct-route SNR/read-budget boundary; inherited).** [proved
algebra + Gaussian-surrogate threshold; not a word-RAM lower bound]

Let `m_u` be the number of candidate undirected nonzero lags to be certified
(for the full all-lag profile this is `(L-1)/2` after the `c_P(d)=c_P(L-d)`
identification; a restricted family may use its own candidate count as in the
correlation note), let `u` be the log-size parameter of the admitted class
(`|C_adm(L)| <= e^u`, giving the #506 read-budget form
`n <= C L (u + ln L)`), and let `T(L,delta)=2 ln(m_u/delta)` be the
Gaussian-surrogate threshold (parameters as in correlation-note Proposition 3).
The direct per-lag route under `n <= C L (u + ln L)` reads needs
`k_avg >= m_u*s0^2*T(L,delta)/(C(u+ln L)) ~ (s0^2/C)L` lag-evaluations per read
to certify all `m_u` candidate undirected lags at that threshold; fixed
`k=O(1)` fails for all sufficiently large `L` (Proposition 3 of the
correlation note / §D of the h=L note). This blocks the direct fixed-k
all-lag certification route, not every possible algorithm.

**Open.** [open]
- An `O(L)`-per-read all-lag evaluator of `(X_d)_{d!=0}` (or an equivalent
  all-lag certificate) for the relevant h=L near-periodic class.
- A finite-sample (non-surrogate) theorem proving that PASS holds with high
  probability for reads from `P` within the #506 budget.
- Any word-RAM lower bound, any FFT/sub-quadratic method, and milestone 2.

## 5. Boundary statement

The ALLLAG-hL condition is an explicit finite all-lag certificate: its inputs,
inequality, and pass/fail outcome are fully specified, and PASS implies the
needed lag-profile separation on finite admitted classes (Lemma 2, Corollary
2a). The obstruction is computational/statistical rather than definitional:
direct evaluation is `O(L^2)` per read and the direct fixed-k route is blocked
at the surrogate SNR boundary; no `O(nL)` all-lag certifier is exhibited.
[judgement]

## Evidence

- `python3 -I docs/research/verify_506_spread_alllag_hL.py`
  (stdlib-only; exact `Fraction` arithmetic and finite exhaustive/profile checks;
  prints `verify_506_spread_alllag_hL: OK` on success; `--mutate` flips one
  assertion and exits 1).
- `python3 scripts/check-research-docs.py` passes.

## References

- [spread-nearperiodic-correlation-506.md](spread-nearperiodic-correlation-506.md)
- [spread-nearperiodic-correlation-506-audit.md](spread-nearperiodic-correlation-506-audit.md)
- [spread-nearperiodic-hL-506.md](spread-nearperiodic-hL-506.md)
- [spread-nearperiodic2-alllag-506.md](spread-nearperiodic2-alllag-506.md)
- [list-completeness-map-506.md](list-completeness-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
