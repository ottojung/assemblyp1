# `B > L` near-twin g0=1 drift certificate (exact `epsilon = 1/20`)

Status: **small exact certificate note + finite verifier; not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-31, branch `research/506-s51-neartwin-residual6-20261231`, based on `origin/optimal-noisy`. It packages the g0=1,k=1 drift sufficient condition of [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md) as an explicit fast discharge certificate for a named subclass of the remaining `B>L` near-twin residual candidates. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B)`, `G0 = 0.0111 C`, `Q_LC = 4.2 x 10^-4 C`, `Q_B = 2.1 x 10^7`.

This note targets the `g0=1` part of the `B>L` near-twin residual candidate class `R_{B>L}` of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). Assumed candidate regime (imported): `S,g in C_B` primitive circular DNA genomes (singleton own-length `L`-spectrum fibre, unknown true lengths `L <= |S|,|g| <= B`), `B>L>=2`, `|S| != |g|`, `g` not a rotation of `S`, `g0 := gcd(|S|,|g|)=1`, near-twin hypothesis `D_B(q_S,q_g) < kappa*L/B^3` where used, and R2/Guard-T failure as in the residual definition. Under R2 and `L < 2.2 x 10^9`, Lemma K forces `k(S,g)=1` (proved; [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)); in particular the whole g0=1 residual regime is k=1.

## 2. Named subclass (discharged by this certificate)

**Name:** `DCert_{g0=1,B4}` (g0=1 drift-B4 discharge subclass).

A candidate pair `(S,g;L,B,delta,n)` is in `DCert_{g0=1,B4}` if it satisfies the scope preconditions P0-P3 of [contest-residual-certificate-506.md](contest-residual-certificate-506.md), has `g0=gcd(|S|,|g|)=1`, `k(S,g)=1`, and passes certificate route `D-DRIFT-B4` below.

This is a **discharged** subclass: membership means the pair is certified out of `R_{B>L}`. It is not a subclass of unresolved residual members.

A second named route `D-DRIFT-2PT` (two-point drift) is also recorded; it is sufficient but uses `Gamma` (or the near-twin upper bound) and is therefore not purely a word-drift check unless the near-twin bound is supplied.

## 3. Certificate objects (fast, finite)

For a cyclic word `T` over alphabet `Sigma={A,C,G,T}` and window length `L` (`1 <= L <= |T|`):

- `p_T^{(1)}(x) = c_T^{(1)}(x)/|T|`, letter composition.
- `n_{x,T}(s;L)` = number of occurrences of letter `x` in the cyclic window of `T` starting at `s` (`s in Z/|T|Z`).
- `Drift_T(L) := (1/L) * E_{s in Z/|T|Z} [ ||n_T(s;L) - L*p_T^{(1)}||_2^2 ] = (1/L) * sum_x Var_s(n_{x,T}(s;L))`.
- `Dmax := max(Drift_S(L), Drift_g(L))`.
- `lcm := |S||g|` (since g0=1).

The Cauchy-Schwarz drift bound (proved in [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md), rechecked by verifier) gives, for the singleton contrast `f_* = lcm*D_1`:
`beta_{f_*}(T) <= Drift_T(L)`, hence `beta(f_*) <= Dmax`.

## 4. Fast computation

`Drift_T(L)` is computable exactly (rational) by a sliding window over the doubled word:

1. Build prefix sums / sliding counts for each letter `x` over `T T` (length `2|T|`).
2. For each start `s=0,...,|T|-1`, read `n_{x,T}(s;L)` and accumulate `sum_x (n_{x,T}(s;L)-L*p_T(x))^2`.
3. Divide by `|T|*L`.

Cost: `O(|T|*|Sigma|)` time and `O(|T|*|Sigma|)` integers/rationals (or `O(|Sigma|)` working memory with a sliding window). This is linear in `|T|` for fixed alphabet, hence "fast" relative to any exhaustive read-law computation; it uses only the two genomes and `L`, not `q_S,q_g`.

The verifier uses the direct exact rational sliding-window formula (equivalent, small finite words).

## 5. Pass/fail checklist

### P (scope preconditions)

P0-P3 as in [contest-residual-certificate-506.md](contest-residual-certificate-506.md): `S,g` nonempty over `A,C,G,T`, `B>L>=2`, lengths in range, `0 < delta <= 1/8`, `g` not a rotation of `S` (assumed/external), promise `n >= C*N*(B,L,delta)` (assumed). In addition:

| ID | Condition | Pass | Fail |
|---|---|---:|---|
| P-g0 | `g0=gcd(|S|,|g|)==1` | g0=1 candidate | not this subclass |
| P-k | `k(S,g)==1` (first differing level is 1: letter compositions differ). Under P-g0+R2 this is forced. | g0=1,k=1 | not this subclass |

### D-DRIFT-B4 (B^4 drift certificate, purely arithmetic from words)

| ID | Condition | Pass | Fail |
|---|---|---:|---|
| D1 | compute `Dmax = max(Drift_S(L), Drift_g(L))` | finite rational | error |
| D2 | compute `lcm = |S|*|g|` (g0=1) | finite integer | error |
| D3 | check `(1 + Dmax) * lcm^2 <= Q_B * B^4` | **PASS: discharged** | not discharged by this route |

Pass of P-g0,P-k,D1-D3 discharges the pair: by Lemma 3.3/Cor A of [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) and `beta(f_*) <= Dmax` (proved), the B^4 sufficient condition holds, so the `f_*` contest is certified and `(S,g)` is not in `R_{B>L}`.

### D-DRIFT-2PT (two-point drift certificate)

| ID | Condition | Pass | Fail |
|---|---|---:|---|
| T1 | compute `Dmax` as above | finite rational | error |
| T2 | supply/compute `Gamma = D_B(q_S,q_g) * lcm^2` (or a certified upper bound) | finite | incomplete |
| T3 | check `(1 + Dmax) * Gamma <= Q_LC * L` | **PASS: discharged** | not discharged |

Under the near-twin hypothesis alone, T2 gives `Gamma < kappa * L * lcm^2 / B^3`; therefore T3 is implied by the sufficient condition `1 + Dmax <= Q_LC * B^3 / (kappa * lcm^2)` (route D-DRIFT-NT, a corollary recorded but not a general proof).

## 6. What is proved / not proved

**Proved (imported/elementary):** g0=1 implies k=1 (Lemma K); `beta_{f_*}(T) <= Drift_T(L)` (Cauchy-Schwarz, [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)); D-DRIFT-B4 pass implies B^4 certification (Cor A); D-DRIFT-2PT pass implies two-point certification (Lemma 3.3/Cor A); `Drift_T(L) <= L`.

**Not proved:** that any real R_{B>L} candidate passes D-DRIFT-B4; that D-DRIFT-B4 fails for all real R_{B>L} candidates; that R_{B>L} is empty; any closure of milestone 2; any general lower bound.

## 7. Verifier

[verify_506_bl_neartwin_g01_drift_certificate.py](verify_506_bl_neartwin_g01_drift_certificate.py) (stdlib only, deterministic) checks:
- constants/identities;
- g0=1 => k=1 specialization;
- exact `Drift_T(L)` sliding-window computation and the `beta <= Drift` bound on sampled words;
- D-DRIFT-B4 / D-DRIFT-2PT pass-fail logic on explicit toy certificates (one pass, one fail);
- `Drift_T(L) <= L` bound;
- a tiny sanity search (no B^4 drift-certificate pass/fail claim about the real residual regime).

Run: `python3 -I docs/research/verify_506_bl_neartwin_g01_drift_certificate.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g01_drift_certificate.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g01-506.md](bl-neartwin-g01-506.md)
- [bl-neartwin-g01-generalk-506.md](bl-neartwin-g01-generalk-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [contest-residual-certificate-506.md](contest-residual-certificate-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one fast contest/certificate on an explicit named subclass of the remaining `B>L` near-twin residual follow-up (g0=1 case), or an exact obstruction/witness.

**Result:** Defined the named discharge subclass `DCert_{g0=1,B4}` (g0=1,k=1 drift-B4 certificate). The certificate computes `Dmax=max(Drift_S(L),Drift_g(L))` by an exact linear-time sliding-window word computation and passes when `(1+Dmax)*lcm^2 <= Q_B*B^4` (equivalently `(1+Dmax)*(lcm/B^2)^2 <= Q_B`), which by the proved drift bound and imported Cor A certifies the `f_*` contest and discharges the pair from `R_{B>L}`. A two-point drift route is also recorded. No real residual witness is constructed; no closure claim.

**Epistemic class:** exact certificate definition + proved/imported implication; finite verifier checks arithmetic/certificate logic. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=1 candidate regime; imported audited statements cited above.

**Evidence:** [verify_506_bl_neartwin_g01_drift_certificate.py](verify_506_bl_neartwin_g01_drift_certificate.py) (`OK`, `--mutate`); `python3 scripts/check-research-docs.py` passes.

**Failed approaches:** none (certificate/packaging packet; no closure attempted).

**Recommended next packet:** either compute/prove a nontrivial upper bound on `Drift_T(L)` for singleton-fibre cyclic words in the residual regime (which would upgrade D-DRIFT-B4 toward a real discharge), or construct an explicit high-drift g0=1 candidate satisfying the R1-R3 necessary conditions as an obstruction witness.

**Branch:** `research/506-s51-neartwin-residual6-20261231`
**Commit:** (this commit)
