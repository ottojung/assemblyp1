# Contest-residual discharge certificate (B>L near-twin, epsilon=1/20)

Status: **small exact checklist/certificate note; not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-contest-residual-cert-20261228`, based on `origin/optimal-noisy`. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This note defines one explicit finite certificate/checklist that would discharge a pair from the remaining `B>L` near-twin contest residual `R_{B>L}` of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (Family II of [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)). It is a certificate format: a passing certificate discharges the certified pair; it does **not** claim that any residual pair exists, that every residual pair admits such a certificate, or that milestone 2 is closed.

## 1. Scope and fixed parameters (exact)

As in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md): primitive circular DNA genomes `S,g in C_B` (`C_506(L)`, singleton own-length `L`-spectrum fibre, unknown true length `h=|S|`, `L <= h <= B`), `B > L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; symmetric substitution `epsilon = 1/20`, `lambda = 14/15`. `0 < delta <= 1/8`, `t = log2(1/delta) >= 3`. Promise `n >= C N*(B,L,delta)`, `C = 3 x 10^14` (unless named), `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B)`, `G0 = 0.0111*C`, `Q_LC = 4.2e-4*C`, `Q_B = 2.1e7`. Near-twin: `g` not a rotation of `S` and `D_B(q_S,q_g) < kappa*L/B^3`. `g0 = gcd(|S|,|g|)`, `a=|S|/g0`, `b=|g|/g0`, `lcm=|S|*|g|/g0`, `D = p_S-p_g`, `k=k(S,g)` first differing level, `Gamma = D_B(q_S,q_g)*lcm^2`.

Menu/contest objects (imported, [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)): `J` inclusion-minimal separating set, `m=|J|`, `d_J = max J - min J`, `N = L-d_J`, `f_* = lcm D_J` (integer pure-top), `Phi_{f_*}=sum_v f_*(v)^2`, `beta(f_*) = max_{T in {S,g}} Var_{X~p_T}(W_{f_*}(X))/(nu Phi_{f_*})`, `nu=ceil(N/m)`, `W_{f_*}(X)=sum_{s in Sel} f_*(X_{J+s})`.

## 2. The remaining contest-residual subcase being targeted

The remaining subcase is a pair `(S,g)` in `R_{B>L}` [open class, bl-neartwin-residual-506.md Def. §4]: `S,g in C_B`, `B>L>=2`, `|g|!=|S|`, `D_B(q_S,q_g) < kappa*L/B^3`, Guard `T` fails for the relevant promise-sized `n` (`4^L (B+1) > n`, hence under promise `4^L*L > (9/4)*C*c_B*B^3`), and no menu contest of `TOUR5_B` is certified.

A **discharge** of this subcase for `(S,g)` means: a finite checkable witness that `(S,g)` is not in `R_{B>L}` (either not in its scope, or already excluded, or certified by a menu contest). Discharging one pair does not discharge `R_{B>L}`.

## 3. Certificate inputs (finite)

A certificate is a record `Cert(S,g;L,B,delta,n)` containing:

- `S,g`: explicit circular words over `{A,C,G,T}` (finite).
- `L,B,n`: positive integers; `delta`: rational/real in `(0,1/8]`.
- `route`: one of `D1`-`D7` or `SPREAD`.
- Route-specific finite data:
  - `D1`: lengths.
  - `D2`: `B*L` and threshold.
  - `D3`: a rational/lower-bound value `D_B_lower` or exact `D_B(q_S,q_g)` and `kappa*L/B^3`.
  - `D4`: `4^L*(B+1)` and `n`.
  - `D5`: `Gamma` (or `D_B` and `lcm`) and `G0`.
  - `D6`: `L*lcm^2/B^4` and `5.5e8`.
  - `D7`: explicit level `L-1` laws/witness that `p_S^{(L-1)} == p_g^{(L-1)}`.
  - `SPREAD`: `J`, `k=k(S,g)`, `N=L-k+1` (pinned theory form; Lemma GJ gives `d_J=k-1` for the greedy/minimal separating set, so `N=L-d_J=L-k+1`), `f_*` (or `D_J`), `Phi_{f_*}`, `beta(f_*)` (or the variance/range data used), `Gamma` (or `D_B`,`lcm`), and the inequality evaluation.

All arithmetic is over rationals/integers/reals as given; the verifier below checks the finite arithmetic identities/inequalities.

## 4. Pass/fail checklist

### 4.0 Scope preconditions (must pass before any route)

| ID | Condition | Pass | Fail |
|---|---|---:|---|
| P0 | `S,g` are nonempty words over `A,C,G,T`; `B > L >= 2`; `L <= |S| <= B`; `L <= |g| <= B`. `S,g in C_B` membership (singleton own-length `L`-spectrum fibre, primitive/circular class structure as used by the residual class) is an **assumed semantic precondition**, not decided by this finite verifier | in scope (given C_B assumption) | out of scope |
| P1 | `0 < delta <= 1/8`; `t=log2(1/delta) >= 3` | in scope | out of scope |
| P2 | `g` is not a rotation of `S` (assumed/externally checked; not decided by this finite verifier) | candidate pair | not a near-twin candidate |
| P3 | promise hypothesis recorded: `n >= C*N*(B,L,delta)` (not recomputed here) | assumed | certificate incomplete |

P3 is a hypothesis input (N* is the minimax quantity); the certificate does not recompute N*. P0/P2 include semantic conditions (`C_B` membership, non-rotation) that are assumed/externally checked rather than arithmetic checks; a passing certificate therefore does not by itself establish residual-class membership.

### 4.1 Already-proved discharge routes (any one passing discharges the pair)

These are **already proved** by cited notes; the certificate only records the finite witness.

| Route | Finite check | Why it discharges (proved source) |
|---|---|---|
| D1 same-length | `|g| == |S|` | same-length members are not near-twins: `D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa/B^2 >= kappa*L/B^3` (Cor 1 exact chain; last step uses `L<=B`) [near-twin-narrow-506.md Cor 1] |
| D2 BL-small | `B*L <= (98/225)/kappa` | no near-twins exist in this size regime [near-twin-narrow-506.md Cor 2] |
| D3 not-near-twin | `D_B(q_S,q_g) >= kappa*L/B^3` | fails near-twin definition [bl-neartwin-residual-506.md Def/§4] |
| D4 Guard T | `4^L*(B+1) <= n` | `TOUR3_B` is correct and `O(nL)` for every truth [near-twin-narrow-506.md Thm T] |
| D5 low-gain | `Gamma(S,g) <= G0` (`G0=0.0111*C`) | one-marginal contest certified [uniform-near-twin-contest-506.md Thm G] |
| D6 marginal-auto | `L*lcm(|S|,|g|)^2 / B^4 <= 5.5e8` | marginal/B^4 certificate automatic under promise [uniform-near-twin-contest-506.md Thm 5(3)(b), Cor A] |
| D7 equal-(L-1)-law | `p_S^{(L-1)} == p_g^{(L-1)}` (as level laws) | forces `g0 >= L`, contradicting R2; cannot lie in `R_{B>L}` [near-twin-residual-506.md Cor N1] |

Pass condition for a D-route: P0-P2 pass and the route's finite check is true. P3 is needed only where the cited theorem uses the promise (D4,D5,D6).

### 4.2 SPREAD certificate (discharges the remaining target subcase)

This is the **open target formula** turned into a finite certificate format. The inequality is sufficient by Lemma 3.3/Corollary A of [uniform-near-twin-contest-506.md] (imported, audited); satisfying it is not claimed here.

| ID | Condition | Pass | Fail |
|---|---|---:|---|
| S0 | Meta/dispatch (not an arithmetic check): D1-D7 do not apply (pair is in the remaining residual candidate class) | remaining subcase | use a D-route instead |
| S1 | `J` is an inclusion-minimal separating set for `(p_S)_J != (p_g)_J`; `k=k(S,g)` first differing level; use the pinned theory form `N=L-k+1` (Lemma GJ: for the greedy/minimal separating set `d_J=k-1`, hence `N=L-d_J=L-k+1`; S4 uses this form) | well-formed | ill-formed |
| S2 | `f_* = lcm * D_J` is integer pure-top on the `J` coordinates; `Phi_{f_*}=sum_v f_*(v)^2 > 0` | well-formed | ill-formed |
| S3 | `beta(f_*)` computed as `max_{T in {S,g}} Var_{X~p_T}(W_{f_*}(X))/(nu*Phi_{f_*})`, `nu=ceil(N/m)` | well-formed | ill-formed |
| S4 | **Target inequality (Phi-kept spread certificate):** `(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * (L-k+1)` | **PASS: discharged** | not discharged by this certificate |
| S5 (equiv. form) | equivalently `(1 + beta(f_*)) * Gamma(S,g) / N <= Q_LC` when `N=L-k+1>0` | same as S4 | same |

Pass condition for SPREAD: P0-P3 hold, S0 applies (D1-D7 do not apply), and S1-S4 pass. Then Lemma 3.3/Corollary A certifies the `f_*` aggregated contest under the promise (`n_2*e(f_*) >= ln(4k/delta)` in the imported notation), so `(S,g)` is not in `R_{B>L}`.

### 4.3 First-target specialization (g0=1,k=1)

For `L < 2.2 x 10^9`, R2 forces `g0=1` and `k=1` [proved arithmetic, bl-neartwin-residual-506.md §4/§5]. In that subcase the SPREAD certificate reduces to:

- `J` singleton, `N=L`, `f_* = lcm * D_1` (a single-letter contrast).
- Check: `(1 + beta_{lcm D_1}) * D_B(q_S,q_g) * lcm(|S|,|g|)^2 <= Q_LC * L`.

This is a finite certificate for that specialization; no claim that it holds for all such pairs.

## 5. What is already proved vs. what the certificate would add

**Already proved (imported, audited):** D1-D7 exclusions; Theorem G / Cor A / Lemma 3.3 implication "S4 implies contest certified under promise"; R_{B>L} necessary conditions (R1)-(R3), Theorem R narrowing; the g0=1,k=1 reduction for `L < 2.2 x 10^9`.

**Not proved here / open:** that any remaining residual pair satisfies S4; that S4 holds uniformly for the g0=1,k=1 subcase; that R_{B>L} is empty; any milestone-2 closure.

## 6. Verifier

[verify_506_contest_residual_certificate.py](verify_506_contest_residual_certificate.py) (stdlib only, deterministic) checks the certificate logic/arithmetic:

- fixed constants and threshold identities used by D1-D7/S4;
- D-route implication arithmetic (D1,D2,D4,D6,D7 side conditions) on finite cases;
- S4/S5 equivalence;
- a synthetic PASS SPREAD certificate and synthetic FAIL certificates (mutation-style checks);
- g0=1,k=1 specialization arithmetic.

Run: `python3 -I docs/research/verify_506_contest_residual_certificate.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_contest_residual_certificate.py --mutate` (prints `MUTATION FAIL`, exit 1). Mutation surface (non-vacuousness demo only): `--mutate` inflates `Q_LC` inside the SPREAD-logic check, so the synthetic residual-like SPREAD case would wrongly pass; it does **not** mutation-test constant identities or D-route implication checks (accepted as a format/arithmetic checker).

## References

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (R_{B>L}, target formula)
- [blgt-contest-residual-506.md](blgt-contest-residual-506.md) (B>L residual boundary)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md) (Family II)
- [near-twin-residual-506.md](near-twin-residual-506.md) (Theorem R, Cor N1)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (Thm G, Lemma 3.3, Cor A)
- [near-twin-narrow-506.md](near-twin-narrow-506.md) (Cor 1/2, Thm T)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock)

## Ledger

**Question:** Give one explicit finite certificate/checklist that would discharge the remaining contest-residual subcase (B>L near-twin, epsilon=1/20), with inputs/inequalities/pass-fail conditions clearly separated from what is already proved.

**Result:** Defined `Cert(S,g;L,B,delta,n)` with scope preconditions P0-P3, already-proved discharge routes D1-D7, and the SPREAD certificate (S0-S5) for the remaining R_{B>L} target formula `(1+beta(f_*))*Gamma <= Q_LC*(L-k+1)`, plus the g0=1,k=1 specialization. A passing certificate discharges the certified pair only.

**Epistemic class:** checklist/certificate definition; arithmetic consistency checked by finite verifier. Imported discharge implications are cited as audited/proved elsewhere. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); epsilon=1/20; imported audited statements cited above.

**Evidence:** [verify_506_contest_residual_certificate.py](verify_506_contest_residual_certificate.py) (`OK`); `python3 scripts/check-research-docs.py` passes.

**Failed approaches:** none (formatting/organization packet; no closure attempted).

**Recommended next packet:** produce an actual SPREAD certificate for a concrete nontrivial g0=1,k=1 candidate pair satisfying R1-R3 necessary conditions, or prove the g0=1,k=1 inequality uniformly.

**Branch:** `research/506-s51-contest-residual-cert-20261228`
**Commit:** (this commit)
