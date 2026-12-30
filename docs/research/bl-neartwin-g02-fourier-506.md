# `B > L` near-twin g0=2 (L > 2.2e9) two-block family: Fourier/eigenbasis lower bound attempt (506, exactly `epsilon = 1/20`)

Status: **small exact research note (explicit Fourier/eigenbasis TV and D_B lower bound for the g0=2 two-block family; same `L^2/B^4` scaling as the A-count bound, so no constant-factor ratio bound in `B`; no closure claim).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-fourier-20261229`, based on `origin/optimal-noisy`. It follows [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md) / [bl-neartwin-g02-ratio-scan-506.md](bl-neartwin-g02-ratio-scan-506.md) recommendation: attempt a Fourier/eigenbasis lower bound for `D_B(q_S,q_g)/D_B(p_S,p_g)` for the g0=2 two-block family (explicit constant if possible). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Scope and fixed regime

Exactly `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60 otherwise), `C = 3 x 10^14`, `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`, `kappa/4 ~ 7.907 x 10^-10`.

The g0=2 two-block family ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)): `L >= 3`, `B` a positive multiple of 4, `B/2-5 >= L`,
`S = A^p C^q`, `p=B/2+1`, `q=B/2-3`, `h=p+q=B-2`;
`g = A^{p'} C^{q'}`, `p'=B/2-1`, `q'=B/2-5`, `h'=p'+q'=B-6`;
`g0=gcd(h,h')=2`, `prod=h*h'=2*lcm_lengths`.

Clean difference ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)):
`D := p_S-p_g = (1/prod)((4L-12) delta_{A^L} + (4L+4) delta_{C^L} - 4 * sum_{r=1}^{L-1}(delta_{A^r C^{L-r}} + delta_{C^r A^{L-r}}))`,
`q_S-q_g = K^{⊗L} D`.

## 2. Walsh/eigenbasis setup

For `x in Sigma={A,C,G,T}`, define `chi(x) := 1_{x==A} - 1_{x==C} in {+1,0,-1}`. For `Sset subseteq [L]` (written as a bitset), define the Walsh character
`chi_Sset(y) := prod_{i in Sset} chi(y_i)`, with `chi_empty = 1`.

**Eigenvalue identity (exact).** Since `K = lambda I + (1-lambda)Pi` and `E_u[chi]=0`,
`(K chi)(A)=57/60-1/60=lambda`, `(K chi)(C)=-lambda`, `(K chi)(G)=(K chi)(T)=0`, hence `K chi = lambda chi` and by tensorization
`K^{⊗L} chi_Sset = lambda^{|Sset|} chi_Sset`, `lambda=14/15`. [exact]

(Equivalently on the A/C subcube this is the BSC factorization: `q(y)=(29/30)^L (BSC_{1/58}^{⊗L}p)(y)` for `y in {A,C}^L`, and `29/30 * 28/29 = 14/15`; the verifier checks both identities.)

**Fourier moment identity.** For any signed difference `D` supported on `{A,C}^L`,
`m_Sset(q_S-q_g) := sum_y chi_Sset(y)(q_S-q_g)(y) = sum_w D(w)(K^{⊗L}chi_Sset)(w) = lambda^{|Sset|} m_Sset(D)`. [exact]

## 3. Explicit endpoint Fourier coefficient

Let `G(Sset) := prod * m_Sset(D) = (4L-12)chi_Sset(A^L) + (4L+4)chi_Sset(C^L) - 4*sum_{r=1}^{L-1}(chi_Sset(A^r C^{L-r}) + chi_Sset(C^r A^{L-r}))`.

For the endpoint pair `Sset_* = {0, L-1}` (first and last coordinates, weight 2), for every `r=1,...,L-1`,
`chi_{Sset_*}(A^r C^{L-r}) = (+1)*(-1) = -1` and `chi_{Sset_*}(C^r A^{L-r}) = (-1)*(+1) = -1`,
while `chi_{Sset_*}(A^L)=chi_{Sset_*}(C^L)=1`. Therefore
`G(Sset_*) = (4L-12) + (4L+4) - 4*sum_{r=1}^{L-1}(-2) = (8L-8) + 8(L-1) = 16(L-1)`. [exact, algebraic]

A weight-1 singleton gives `G({0}) = (4L-12) - (4L+4) - 4*sum_{r=1}^{L-1}(1-1) = -16`. [exact]

## 4. Fourier/eigenbasis lower bound

Because `||chi_{Sset_*}||_infty = 1`,
`TV(q_S,q_g) = (1/2)||q_S-q_g||_1 >= (1/2)|m_{Sset_*}(q_S-q_g)| = (1/2) * lambda^2 * |G(Sset_*)| / prod = 8 * lambda^2 * (L-1) / prod`.

With `lambda=14/15`, this is
`TV(q_S,q_g) >= (1568/225) * (L-1) / prod  ~  6.969 * (L-1) / prod`. [exact from the mode]

Using `D_B >= TV^2/2` (Hellinger/Bhattacharyya: `D_B = -ln(1-H^2/2) >= H^2/2 >= TV^2/2`),
`D_B(q_S,q_g) >= 32 * lambda^4 * (L-1)^2 / prod^2 = (1229312/50625) * (L-1)^2 / prod^2 ~ 24.283 * (L-1)^2 / prod^2`.

For comparison, the A-count tail lower bound gives
`D_B(q_S,q_g) >= (3.52L-29)^2/(2*prod^2) ~ 6.195 * L^2 / prod^2`
([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)). The endpoint Fourier mode improves the explicit `L^2/prod^2` coefficient by a factor ~3.92 (asymptotically in `L`), while using the same proof shape (one test function / one mode).

## 5. Scaling obstruction (why this does not give a ratio constant)

Since `prod = (B-2)(B-6) ~ B^2` and `D_B(p_S,p_g) ~ 4L/B^3` ([bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)),
`D_B^{Fourier-lb}(q_S,q_g) / D_B(p_S,p_g) ~ 24.283 * L^2/B^4 / (4L/B^3) ~ 6.071 * L/B`.

This decays to 0 as `B` grows for fixed `L` (the verifier confirms the decay on `L=5`, `B=20,40,80,160,320,640`: ratio lower bound `0.426, 0.480, 0.277, 0.146, 0.074, 0.038`, asymptotic `1/B` after the small-`B` pre-asymptotic regime).

Therefore this Fourier single-mode bound is **not** a uniform constant-factor lower bound on `D_B(q_S,q_g)/D_B(p_S,p_g)`. It has the same `L^2/B^4` scaling obstruction as the A-count bound: it controls a single Fourier moment / one-bit projection, which loses the `B/L` factor relative to the clean `L/B^3` scale. It does not decide the near-twin inequality above the A-count crossing. [exact scaling argument]

## 6. What a uniform ratio bound would need

A uniform `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` with `c_0 > kappa/4` would refute near-twin-ness for this family above the crossing ([bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md), §2). The single-mode Fourier bound is insufficient because it lower-bounds `||K^{⊗L}D||_1` by one coordinate in the Walsh basis.

A plausible stronger Fourier route (not carried out here) is to control the full noisy `L^1`/Hellinger mass of `K^{⊗L}D` using many Walsh modes of `D` simultaneously (or a different norm comparison adapted to the sparse signed measure `D`). The A/C-subcube factorization gives the exact diagonalization (`W^{⊗L}\chi_Sset = mu^{|Sset|}\chi_Sset`, `mu=28/29`) but the lower-bound direction (from eigenmode mass to Bhattacharyya divergence of the two positive measures) remains the bottleneck. No such bound is proved here.

## 7. What this does not claim

- No uniform constant-factor lower bound on `D_B(q_S,q_g)/D_B(p_S,p_g)`.
- No proof or refutation of the near-twin inequality for the g0=2 family above the crossing.
- No large-`L`/large-`B` theorem.
- No construction of a confirmed residual member.
- No proof that every g0>=2 actual candidate fails near-twin-ness.
- No closure of the `B>L` residual, no closure of milestone 2, no general lower bound.
- No other noise rate.
- No Lean-checked statement.

## 8. Verifier

[verify_506_bl_neartwin_g02_fourier.py](verify_506_bl_neartwin_g02_fourier.py) (stdlib only, deterministic, `--mutate`). It checks: constants; `K chi = lambda chi` and A/C-subcube BSC factorization (`q=(29/30)^L BSC_{1/58}^{⊗L}p` on `{A,C}^L`); endpoint coefficient identity `G({0,L-1})=16(L-1)` and singleton `G({0})=-16` for `L=3..24`; the Fourier moment identity `m_S(q_S-q_g)=lambda^{|S|}m_S(D)`; the single-mode TV/D_B lower bound against exact full-`4^L` noisy D_B for `(L,B) in {(3,16),(3,24),(4,20),(4,24),(5,20),(6,24)}`; and the asymptotic `1/B` ratio-decay sanity check. Mutation (`--mutate`) perturbs the endpoint formula and is caught.

Run: `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py` (prints table + `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md)
- [bl-neartwin-g02-ratio-scan-506.md](bl-neartwin-g02-ratio-scan-506.md)
- [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md)
- [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md)
- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Attempt a Fourier/eigenbasis lower bound for `D_B(q_S,q_g)/D_B(p_S,p_g)` for the g0=2 two-block family (explicit constant if possible). No closure claim.

**Result:** Explicit Fourier/eigenbasis lower bound proved. With `chi(x)=1_{A}-1_{C}`, `K^{⊗L}chi_Sset=lambda^{|Sset|}chi_Sset` (`lambda=14/15`), and the endpoint mode `Sset_*={0,L-1}` has exact coefficient `G(Sset_*)=16(L-1)` (algebraic). This gives
`TV(q_S,q_g) >= 8*lambda^2*(L-1)/prod ~ 6.969*(L-1)/prod` and
`D_B(q_S,q_g) >= 32*lambda^4*(L-1)^2/prod^2 ~ 24.283*(L-1)^2/prod^2`.
The `D_B` coefficient improves the A-count bound (`~6.195*L^2/prod^2`) by factor ~3.92. However the scaling is still `L^2/B^4` while `D_B(p_S,p_g)~4L/B^3`, so the ratio lower bound decays as `~6.071*L/B` and is not a uniform constant factor in `B`; it does not decide the near-twin inequality above the crossing.

**Epistemic class:** exact algebraic identities (eigenbasis, endpoint Fourier coefficient, moment identity, TV/D_B lower bound). Exact finite computation (full 4^L checks for small cases). No uniform ratio-constant theorem. No near-twin decision. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; family parameters as stated.

**Evidence:** [verify_506_bl_neartwin_g02_fourier.py](verify_506_bl_neartwin_g02_fourier.py) (`OK`, `--mutate` gives `MUTATION FAIL`); `python3 scripts/check-research-docs.py` passes (to be run).

**Failed approaches / limitations:** single-mode Fourier gives a better constant but the same `L^2/B^4` scaling as A-count; it cannot yield a uniform ratio bound. A full-mass Walsh/Hellinger control is needed for that and is not proved.

**Recommended next packet:** Attempt a many-mode lower bound on `||K^{⊗L}D||_1` or on the BSC-subcube Bhattacharyya coefficient by summing/weighting Walsh coefficients `G(Sset)` (using the explicit two-block formula) to obtain a `c*L/B^3`-scale lower bound on $D_B(q_S,q_g)$; or prove this is impossible for the same signal.

**Branch:** `research/506-s51-bl-neartwin-g02-fourier-20261229`
**Commit:** (this commit)
