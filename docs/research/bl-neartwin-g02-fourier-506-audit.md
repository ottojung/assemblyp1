# Audit: `bl-neartwin-g02-fourier-506` (506, M2)

**Target:** `research/506-s51-bl-neartwin-g02-fourier-20261229` at `54ada4e38d3aadde4aa588b5a8bb0453d8b792e6` ("506: Fourier/eigenbasis lower bound for g0=2 two-block near-twin family").
**Audit branch:** `research/506-s51-bl-neartwin-g02-fourier-audit-20261229` (based on the target commit).
**Auditor:** independent session audit (OpenCode Iceman Free), 2026-12-30.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2 only: exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)`). No other noise rates, no closure claim.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Setup / identity | PASS | Fetched target branch, verified `FETCH_HEAD == 54ada4e38d3aadde4aa588b5a8bb0453d8b792e6`, branched audit branch from it. |
| Scope lock / no closure claim | PASS | Note states exactly `epsilon=1/20`, g0=2 two-block family with `B` multiple of 4, `B/2-5 >= L`, `L>=3`; cites scope lock. §7 explicitly disclaims uniform constant-factor ratio bound, near-twin decision, large-L/B theorem, confirmed residual member, g0>=2 closure, B>L residual closure, milestone-2 closure, general lower bound, other noise rates, Lean. |
| Constants | PASS | `lambda = 1-4*eps/3 = 14/15`; `K_DIAG=57/60`, `K_OFF=1/60`; `BSC_p=1/58`, `AC_STAY=29/30`, `MU_BSC=28/29`; `AC_STAY*MU_BSC=14/15=lambda`; `kappa=113/35718750000 ~ 3.1636e-9`, `kappa/4 ~ 7.9090e-10` (matches note). |
| Eigenvalue identity | PASS | For `chi=1_A-1_C`, `(K chi)(A)=57/60-1/60=14/15=lambda`, `(K chi)(C)=-lambda`, `(K chi)(G)= (K chi)(T)=0`; tensorization gives `K^{⊗L}chi_S = lambda^{|S|}chi_S`. Verifier checks directly. |
| Fourier moment identity | PASS | `m_S(q_S-q_g)=sum_y chi_S(y)(K^{⊗L}D)(y)=sum_w D(w)(K^{⊗L}chi_S)(w)=lambda^{|S|}m_S(D)` (self-adjointness of symmetric K on the real inner product / direct summation). Verifier checks endpoint-mode identity exactly on small cases. |
| Endpoint coefficient `G({0,L-1})=16(L-1)` | PASS | Algebraic: for `r=1..L-1`, `chi_{0,L-1}(A^r C^{L-r})=(+1)(-1)=-1`, `chi_{0,L-1}(C^r A^{L-r})=(-1)(+1)=-1`, endpoints give +1; so `G=(4L-12)+(4L+4)-4*sum_{r=1}^{L-1}(-2)=(8L-8)+8(L-1)=16(L-1)`. Verifier checks `L=3..24`. Singleton `G({0})=-16` also checked. |
| TV/D_B lower bound chain | PASS | `TV=(1/2)||q_S-q_g||_1 >= (1/2)|m_{S_*}(q_S-q_g)|` since `||chi_{S_*}||_inf=1`; gives `TV >= 8*lambda^2*(L-1)/prod = (1568/225)*(L-1)/prod`. `D_B=-ln(1-H^2/2)>=H^2/2` and `H^2>=TV^2` give `D_B >= TV^2/2`, hence `D_B >= 32*lambda^4*(L-1)^2/prod^2`. Verifier confirms TV and D_B lower bounds <= exact full-4^L values on 6 small cases. |
| A/C-subcube BSC factorization | PASS | `q(y)=(29/30)^L (BSC_{1/58}^{⊗L}p)(y)` on `{A,C}^L`; consistent with `AC_STAY*MU_BSC=lambda`. Verifier checks exactly for `(L,B)=(3,16),(4,20)`. |
| Scaling obstruction argument | PASS | `prod=(B-2)(B-6)~B^2`; clean `D_B(p_S,p_g)~4L/B^3` cited from [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md); Fourier D_B lower bound scales as `L^2/B^4`, so ratio lower bound decays as `~6.071*L/B` (after repair). Verifier asymptotic sanity on `L=5, B=20,40,80,160,320,640` gives ratio lower bounds `0.426,0.480,0.277,0.146,0.074,0.038` (matches note). |
| Arithmetic coefficients in prose | REPAIRED (R-001) | Note wrote `32*lambda^4 = 2458624/50625 ~ 24.566` and derived factor `~3.96`, ratio `~6.142*L/B`. Correct values are `32*lambda^4 = 1229312/50625 ~ 24.283` (since `lambda^4=38416/50625`), factor `~3.92`, ratio `~6.071*L/B`. The verifier computed the bound structurally (correct) but did not assert these written decimal/fraction literals. Repaired in note body and ledger. |
| Verifier run | PASS | `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py` => `OK`. |
| Mutation run | PASS (script convention) | `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py --mutate` prints `MUTATION FAIL (endpoint formula perturbation caught)` and exits 1 (the script's intended caught-mutation convention). |
| Research-docs check | PASS | `python3 scripts/check-research-docs.py` passes. |

## Repairs

- **R-001 (arithmetic, note prose/ledger):** corrected the D_B lower-bound coefficient from `2458624/50625 ~ 24.566` to `1229312/50625 ~ 24.283` (`32*lambda^4`, not `64*lambda^4`), and propagated to the A-count improvement factor (`~3.96` -> `~3.92`) and asymptotic ratio (`~6.142*L/B` -> `~6.071*L/B`) in §4, §5, and the ledger. Also changed "Pinsker/Le-Cam side" to "Hellinger/Bhattacharyya" for the D_B-vs-TV chain naming. No mathematical claim changed; the structural bound and the scaling obstruction remain the same.

## Verdict

**PASS with repairs (R-001).**

The note's mathematical claims are correct and within scope: the eigenbasis identity, endpoint Fourier coefficient, TV/D_B single-mode lower bound, and scaling obstruction are all verified. The note makes no closure/near-twin certificate claim and explicitly records the scaling limitation. A small arithmetic transcription error in the written D_B coefficient/factor/ratio was repaired; the verifier's computed bound was already correct.

## Ledger

- **Question:** Independent audit of `54ada4e` (`bl-neartwin-g02-fourier-506`): Fourier/eigenbasis lower bound for `D_B(q_S,q_g)/D_B(p_S,p_g)` on the g0=2 two-block near-twin family (exactly `epsilon=1/20`, M2 scope lock).
- **Result:** Claims verified; one arithmetic transcription repair applied (R-001, coefficient/factor/ratio decimals and fraction). No closure/near-twin certificate claim present. Verifier and mutation check behave as documented.
- **Epistemic class:** audit of an exact algebraic/finite-computation note; no new theorem, no closure.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); target note's stated family/parameters; cited clean `D_B(p_S,p_g)~4L/B^3` / A-count bound from upstream notes (not re-audited here).
- **Evidence:** `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py` (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_g02_fourier.py --mutate` (prints `MUTATION FAIL (endpoint formula perturbation caught)`, exit 1); `python3 scripts/check-research-docs.py` (pass); manual re-derivation of constants, eigenvalue/moment identities, endpoint coefficient, D_B coefficient (`32*lambda^4=1229312/50625`), and scaling ratio.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** per target note: attempt a many-mode lower bound on `||K^{⊗L}D||_1` or on the BSC-subcube Bhattacharyya coefficient by summing/weighting Walsh coefficients `G(S)` to obtain a `c*L/B^3`-scale lower bound on `D_B(q_S,q_g)`; or prove this is impossible for the same signal.
- **Branch:** `research/506-s51-bl-neartwin-g02-fourier-audit-20261229`
- **Commit:** (this audit commit; see `git log -1 --oneline`)
