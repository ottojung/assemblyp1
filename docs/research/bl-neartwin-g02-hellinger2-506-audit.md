# Audit: `bl-neartwin-g02-hellinger2-506` (g0=2 near-twin Hellinger/Le Cam chi-square decomposition)

**Audit target:** `research/506-s51-bl-neartwin-g02-hellinger2-20261229` at commit `e72c29fe96442e053468b9a6f97185e845394ef2` ("Add g0=2 near-twin Hellinger/Le Cam chi-square decomposition (506 M2)").
**Audit branch:** `research/506-s51-bl-neartwin-g02-hellinger2-audit-20261229` (based on the target commit).
**Scope lock (audited):** exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n>=1`. Milestone 2 only. No other noise rates, no general lower bound, no closure claim.

## Files audited

- `docs/research/bl-neartwin-g02-hellinger2-506.md`
- `docs/research/verify_506_bl_neartwin_g02_hellinger2.py`

## Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `e72c29fe96442e053468b9a6f97185e845394ef2` fetched and branched from. |
| Scope lock `epsilon=1/20` explicit | PASS | Stated in title/header, §1, §7, §8, ledger assumptions; no other noise rates mentioned. |
| No closure / no near-twin certificate claim | PASS | §7 explicitly denies uniform constant-factor lower bound, near-twin decision (either direction), large-`L`/large-`B` preservation, residual construction, residual closure, milestone-2 closure, general lower bound, Lean claim. Ledger repeats. |
| No general lower bound claim | PASS | None made; note frames result as metric-sharp decomposition with explicit obstruction. |
| Verifier runs (`python3 -I ...verify_506_bl_neartwin_g02_hellinger2.py`) | PASS | Prints constants/family/sandwich/decomposition/L2-sandwich checks, table, scaling, `OK` (exit 0). |
| Mutation check (`--mutate`) | PASS | Catches false worst-mode constant-factor claim (`ratio 0.083234 < 0.1`), prints `MUTATION FAIL`, exit 1. |
| `python3 scripts/check-research-docs.py` | PASS | `research documentation integrity checks passed`. |
| Constants/arithmetic | PASS | `lambda=14/15`, `eta=29/30`, `delta_BSC=1/58`, `mu=28/29`, `57/60/eta=57/58`, `1/60/eta=1/58`, `eta*mu^2+(1-eta)=271/290=0.9344827586...`, `kappa~3.163e-9` all verified by verifier and spot-checked. |
| Family / clean difference formula | PASS | `D(A^L)=(4L-12)/prod`, `D(C^L)=(4L+4)/prod`, boundary `-4/prod`; algebra checked manually: `(B/2-L+2)(B-6)-(B/2-L)(B-2)=4L-12`, `(B/2-L-2)(B-6)-(B/2-L-4)(B-2)=4L+4`, `1/h-1/h'=-4/prod`; verifier confirms for tested `(L,B)`. |
| TV formula `TV=(8L-8)/prod` | PASS | `(1/2)(4L-12 + 4L+4 + 4*(2L-2))/prod=(8L-8)/prod` (L>=3); verifier confirms. |
| Le Cam/Hellinger sandwich derivation | PASS | `(sqrt P-sqrt Q)^2=(P-Q)^2/(sqrt P+sqrt Q)^2` and `P+Q <= (sqrt P+sqrt Q)^2 <= 2(P+Q)` => pointwise `(P-Q)^2/(2(P+Q)) <= (sqrt P-sqrt Q)^2 <= (P-Q)^2/(P+Q)`. Summing with `H^2=(1/2)sum(sqrt P-sqrt Q)^2`, `Delta=sum(P-Q)^2/(P+Q)` gives `Delta/4 <= H^2 <= Delta/2`. Verifier asserts on clean/noisy/A-count laws. |
| `Delta/4 >= TV^2/2` (Cauchy-Schwarz) | PASS | `Delta >= (sum|P-Q|)^2/sum(P+Q) = (2TV)^2/2 = 2TV^2`; hence `Delta/4 >= TV^2/2`. Verifier asserts. |
| `D_B >= H^2` | PASS | `D_B=-ln(1-H^2) >= H^2`. Consistent with table (`D_B/H2 ~ 1.00024..1.00085` clean). |
| Conditional mixture identity (common observed `J`) | PASS | Standard common-observable decomposition; verifier checks `H^2/Delta/TV` equality to `E_J` of conditional values for `L=3,4` (exact in rational arithmetic up to float comparison 1e-9). |
| Chi-square/L2 pointwise bounds | PASS | `Delta_J >= ||diff||_2^2/2` since `P+Q <= 2`; `Delta_J <= ||diff||_2^2/min_{P+Q>0}(P+Q)`. Verifier checks over all `J` for `L=3,4`. |
| Recovered spectral lower bound | PASS (by citation + arithmetic) | `||BSC_delta^{⊗J}D_J||_2^2 >= mu^{2|J|}||D_J||_2^2` is the Walsh/product spectral bound cited from `bl-neartwin-g02-product-506.md` (present, same regime). Combined chain gives `D_B(q_S,q_g) >= (1/8)E_J[mu^{2|J|}||D_J||_2^2]`; table column `worst-L2/8` matches verifier. |
| Table values match verifier | PASS | All reported values match verifier output to stated rounding (including `worst-L2/8` and noisy/clean ratio). |
| Obstruction stated quantitatively | PASS | Worst-mode prefactor `(eta*mu^2+1-eta)^L=(271/290)^L=0.9344827586...^L` correctly computed; no false uniform-preservation claim. |
| Epistemic class honest | PASS | "Proved ... Exact small-L computation. No near-twin decision. Not Lean-checked." |

## Repairs applied

- **R1 (minor, formatting):** fixed mixed Markdown/LaTeX delimiters in the "Recommended next packet" ledger line (`E_J H^2(... )$` / `$D_J$` / `$r_{S,J}+r_{g,J}$` / `$c*L/B^3$` -> backtick code spans) for consistency with the rest of the note.
- **R2 (minor, stale text):** removed stale "(to be run)" from the Evidence ledger line; the verifier and `scripts/check-research-docs.py` were run during this audit.

No mathematical claim was changed.

## Verdict

**PASS with repairs (R1-R2, minor formatting/staleness only).**

The mathematical claims audited are correct within the stated scope: the Le Cam/triangular-discrimination sandwich, the common-observable H2/Delta/TV mixture identities, the chi-square/L2 pointwise bounds, the recovered exponentially-weak worst-mode spectral lower bound, the family/D/TV identities, and the small-L table. The note makes no closure, no near-twin certificate, and no general lower-bound claim, and it keeps the scope lock at exactly `epsilon=1/20`.

## Ledger

- **Question:** Independent audit of `research/506-s51-bl-neartwin-g02-hellinger2-20261229` commit `e72c29fe96442e053468b9a6f97185e845394ef2`.
- **Result:** PASS with minor repairs (R1 formatting, R2 stale evidence text). All verifier/checks pass; no mathematical or scope errors found.
- **Epistemic class:** audit record (checks proved identities/computations in the target note; does not promote the target beyond its stated class).
- **Assumptions:** scope lock as stated above; audit based on source note, verifier, local execution, and spot-check algebra.
- **Evidence:** `python3 -I docs/research/verify_506_bl_neartwin_g02_hellinger2.py` => `OK`; `python3 -I docs/research/verify_506_bl_neartwin_g02_hellinger2.py --mutate` => `MUTATION FAIL` (expected, exit 1); `python3 scripts/check-research-docs.py` => pass; manual algebra for D/TV formulas and Le Cam/Cauchy-Schwarz steps.
- **Failed approaches:** none (audit only).
- **Recommended next packet:** none from audit; follow the target note's recommended next packet if pursued (signal-specific lower/upper bound for `E_J Delta_J` / `E_J H^2_J` on the two-block support).
- **Branch:** `research/506-s51-bl-neartwin-g02-hellinger2-audit-20261229`
- **Commit:** (see git log on this branch)
