# Audit: `B > L` near-twin g0=2 (L > 2.2e9) two-block — second channel-aware (Fourier/L2) bound (506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).** Audited branch `research/506-s51-bl-neartwin-g02-channel2-20261229` at commit `1af597ab2020c57b8e713a34eb25b474baba4922` ("Add second channel-aware Fourier/L2 bound for g0=2 near-twin (#506)"). Audit branch: `research/506-s51-bl-neartwin-g02-channel2-audit-20261229` (based on the audited commit). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setup / commands run

- `git fetch origin research/506-s51-bl-neartwin-g02-channel2-20261229` (fetched).
- `git rev-parse FETCH_HEAD` = `1af597ab2020c57b8e713a34eb25b474baba4922` (matches requested commit).
- `git switch -c research/506-s51-bl-neartwin-g02-channel2-audit-20261229 FETCH_HEAD`.
- `python3 -I docs/research/verify_506_bl_neartwin_g02_channel2.py` → `OK` (table matched note).
- `python3 -I docs/research/verify_506_bl_neartwin_g02_channel2.py --mutate` → `MUTATION FAIL`, exit 1 (kappa perturbation caught by constant check).
- `python3 scripts/check-research-docs.py` → `research documentation integrity checks passed`.

## 2. Files audited

- `docs/research/bl-neartwin-g02-channel2-506.md`
- `docs/research/verify_506_bl_neartwin_g02_channel2.py`

Read for context (not modified): `docs/research/joint-input-linear-goal-506.md`, `docs/research/bl-neartwin-g02-channel-506.md`, `docs/research/bl-neartwin-g02-largeB-506.md`, and adjacent g0=2 notes on `origin/optimal-noisy`.

## 3. Checklist

| Check | Result | Notes |
|---|---|---|
| Scope lock (`epsilon=1/20` only, fixed regime/family/target) | PASS | Note states exactly `epsilon=1/20`, `lambda=14/15`, `K=lambda I+(1-lambda)Pi`, near-twin threshold `D_B(q_S,q_g) < kappa*L/B^3`, g0=2 two-block singleton-fibre family, unknown `B>=L>=2`, no other noise rates. |
| Family structural identities | PASS | `p+q=h=B-2`, `p'+q'=h'=B-6`, `g0=gcd(h,h')=2`, `prod=h*h'=2*lcm`, `B/2-5>=L`, coprime block counts. |
| D-formula coefficients / sum-to-zero | PASS | `(p-L+1)h'-(p'-L+1)h = 4L-12`, `(q-L+1)h'-(q'-L+1)h = 4L+4`, `h'-h=-4`; sum `(4L-12)+(4L+4)+2(L-1)(-4)=0`. |
| Count-projection obstruction | PASS | On `{A,C}^L` support `N_C=L-N_A`, so `(N_A,N_C)` is equivalent to `N_A`. For source `A` or `C`, output in `{G,T}` has prob `1/60+1/60=2/60`; hence `N_{G+T}(Y) ~ Bin(L,2/60)` is source-independent. Count refinements cannot improve A-count bound for this A/C-supported family. |
| Binary Fourier reduction | PASS | With `A=(0,0),C=(1,0),G=(0,1),T=(1,1)`, `chi_alpha(y)=(-1)^{sum alpha_i.y_i}` depends on `b_i=alpha_{i,1}` only on `{A,C}^L`; `hat D(alpha)=hat D_bin(b)` with stated formula. |
| K eigenvalues / spectral factorization | PASS | `sum_y K(A,y)(-1)^{alpha.y}` gives eigenvalue 1 for `(0,0)` and `lambda=14/15` for the three nonzero characters; tensor eigenvalue `lambda^{w(alpha)}`. Summing second bits gives factors `1+lambda^2` (`b_i=0`) and `2*lambda^2` (`b_i=1`), yielding `||K^{⊗L}D||_2^2 = sum_{k>=1} rho_k B_k`, `rho_k=((1+lambda^2)/2)^{L-k}(lambda^2)^k`. |
| Parseval / L2 identity | PASS | `||D||_2^2 = 4^{-L} sum_alpha |hat D(alpha)|^2 = 2^{-L} sum_b |hat D_bin(b)|^2 = sum_k B_k`; `B_0=0` since `hat D_bin(0)=sum D=0`. Verifier cross-checks direct support L2 and Fourier/Parseval identity for `L=3..6`. |
| Contraction envelope | PASS | `lambda^2 < (1+lambda^2)/2 < 1` implies `rho_L=lambda^{2L} <= rho_k <= rho_1=((1+lambda^2)/2)^{L-1}lambda^2` for `k>=1`; with `B_0=0` this gives the stated `R_2` envelope. |
| TV/L2/D_B lower-bound chain | PASS | `||x||_1 >= ||x||_2` gives `TV=(1/2)||diff||_1 >= (1/2)||diff||_2`; `D_B >= TV^2/2` (natural log, BC <= sqrt(1-TV^2)) gives `D_B >= ||K^{⊗L}D||_2^2/8`. Verifier asserts both on small-L full noisy cases. |
| Small-L exact table | PASS | Reproduced by verifier: `(L,B)=(3,24),(4,24),(4,32),(5,40)` give the note's `D_B(clean/full/Acount)`, ratios, and full/Fourier L2 equality. |
| Crossing / gap arithmetic | PASS | For `L0=3e9`, `B_cross = 6.1952*L0/kappa ~ 5.876e18`, with `2^62 < B_cross < 2^63`. Verifier confirms A-count lower bound below threshold and `4*L0/B^3` above threshold for `B=2^63,2^64,2^20000`; `4/kappa ~ 1.2646e9`. |
| No closure / no near-twin certificate | PASS | Note explicitly states "no closure claim", no large-L/large-B constant-factor channel-preservation theorem, no proof/refutation above crossing, no confirmed residual member, no closure of `B>L` residual / milestone 2, no general lower bound, no other noise rate, no Lean claim. |
| Verifier / mutation / docs checks | PASS | `python3 -I docs/research/verify_506_bl_neartwin_g02_channel2.py` = `OK`; `--mutate` = `MUTATION FAIL` (exit 1); `python3 scripts/check-research-docs.py` = pass. |

## 4. Independent spot checks

- Recomputed `kappa = 18.08/(C*c_B) = 3.1629021293...e-9`, `B_cross = 6.1952*L0/kappa = 5.8761223838...e18`, `log2(B_cross)=62.34957...`, confirming `2^62 < B_cross < 2^63`.
- Recomputed Fourier envelope factors for `L=3`: `rho_0..rho_3` match `(1+lambda^2)/2`/`lambda^2` powers and `min_{k>=1}=rho_3=lambda^6`, `max_{k>=1}=rho_1=((1+lambda^2)/2)^2*lambda^2`.
- Confirmed K character eigenvalues on `(Z/2)^2`: `A=(0,0),C=(1,0),G=(0,1),T=(1,1)` gives eigenvalues `1,14/15,14/15,14/15`.

## 5. Minor notes (no repair required)

- R-001 (wording, non-blocking): the note repeats the cited largeB-note phrasing "clean upper bound is still `~4L/B^3`". Direct Decimal evaluation gives `D_B(clean) ~ 4L/B^3 * 1.000000000317` at `L=3e9,B=2^63` (and ratio ~1.001012 for `L=1000,B=10^6`), so `4L/B^3` is a close asymptotic approximation but not a strict upper bound. The qualitative conclusion is safe (the actual clean value is even farther above threshold); the verifier uses the same expression only as a threshold-comparison witness. No claim of closure depends on this.
- R-002 (wording, non-blocking): "L2 ratio decreases with `L` (as forced by the `rho_k` envelope)" is slightly stronger than needed for monotonicity; the envelope forces exponential decay bounds but monotonicity of the exact ratio is an observed small-L fact here. The computed values do decrease.

No code/claim repair was needed.

## 6. Verdict

**PASS.**

The audited note's proved claims (count-projection obstruction, binary-Fourier reduction, Parseval/spectral identity, contraction envelope, TV/L2/D_B lower-bound chain) are mathematically consistent with the stated model and are supported by the deterministic verifier and mutation check. The note keeps the scope lock (`epsilon=1/20` only) and makes no near-twin closure/certificate claim.

## 7. Ledger

- **Question:** Independently audit `research/506-s51-bl-neartwin-g02-channel2-20261229` commit `1af597ab2020c57b8e713a34eb25b474baba4922` (second channel-aware Fourier/L2 bound for g0=2 near-twin, `epsilon=1/20`).
- **Result:** Audit passes. Verifier and mutation check ran as claimed; core arithmetic/Fourier/inequality claims reproduced; no closure/near-twin certificate claim found.
- **Epistemic class:** audit / independent check of a small exact/numerical research note. No new theorem, no closure.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; g0=2 two-block family as stated; natural-log `D_B`.
- **Evidence:** commands listed above (`verify_506_bl_neartwin_g02_channel2.py` OK; `--mutate` exit 1; `scripts/check-research-docs.py` pass); manual recomputation of kappa/crossing/Fourier factors/eigenvalues.
- **Failed approaches:** none needed; no repair required.
- **Recommended next packet:** follow the note's own recommendation only if still on-scope for milestone 2: seek an arrangement/order-sensitive channel-aware lower bound (low-degree Fourier/chi-square projection on the A/C subcube restricted to this support, or a structured Hellinger/SDPI bound) aiming for a uniform `c_0 > kappa/4` factor on `D_B(p_S,p_g)`; do not claim closure without such a proof.
- **Branch / commit:** `research/506-s51-bl-neartwin-g02-channel2-audit-20261229` / (this audit commit).
