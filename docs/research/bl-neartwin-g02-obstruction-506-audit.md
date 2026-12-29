# Audit: `B > L` near-twin g0>=2 A-count obstruction narrowing (506)

**Audited target:** `research/506-s51-bl-neartwin-g02-obstruction-20261229` at commit `7d1b89a8a33fa5b5a595bd59bf008e93f35ba537` (`Add g0>=2 near-twin A-count obstruction narrowing note (506)`).
**Audit branch:** `research/506-s51-bl-neartwin-g02-obstruction-audit-20261229` (based on the target commit).
**Auditor worktree:** `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blneartwin_g02_obstruction_audit`.
**Scope lock (confirmed):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), issue #506, milestone 2 only: exactly `epsilon = 1/20`, symmetric substitution, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output. No other noise rates, no general lower bound, no milestone completion claimed.

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | `git fetch` + `git rev-parse FETCH_HEAD` = `7d1b89a8a33fa5b5a595bd59bf008e93f35ba537`. Audit branch created from `FETCH_HEAD`. |
| 2 | Scope lock / no goal drift | PASS | Note states exactly `epsilon=1/20`, imports 506 scope lock, no other noise rates, no closure/general-lower-bound/milestone-completion claim. "What this does not claim" is explicit. |
| 3 | Constants match 506 regime | PASS | `C=3e14`, `v5=45472/855`, `c_B=ln 2/(684*v5)`, `kappa=18.08/(C*c_B) ~ 3.163e-9`, `G0=0.0111*C=3.33e12`, `Q_B=2.1e7`, `lam=14/15`, `K = lam I + (1-lam) Pi` (57/60 identity, 1/60 otherwise). Verifier reproduces and range-checks kappa/G0/lam. |
| 4 | A-count channel formula | PASS | `P(observe A | source A)=lam+(1-lam)/4=57/60`; `P(observe A | source !=A)=(1-lam)/4=1/60`; independence across positions gives `M_{L,r}(m)=P(Bin(r,57/60)+Bin(L-r,1/60)=m)`. Depends only on `r=N_A(w)`. Verifier checks `pA_A/pA_notA` and kernel row sums. |
| 5 | Projection / data-processing reduction | PASS | `q_S^(A)-q_g^(A)=M_L(p_S^(A)-p_g^(A))` is linearity of pushforward. Data-processing gives `D_B(q_S,q_g) >= D_B(q_S^(A),q_g^(A)) >= H^2 >= TV^2/2 >= (p(E)-q(E))^2/2` (standard; TV <= sqrt(1-BC^2), H^2=1-BC => TV^2/2 <= H^2 <= D_B). Verifier brute-forces identity and both D_B/TV data-processing inequalities on a tiny two-block case. |
| 6 | Narrowing lemma | PASS | Direct contrapositive of (5): a projection separation above `sqrt(2*kappa*L/B^3)` contradicts near-twin threshold `D_B(q_S,q_g) < kappa*L/B^3`. R1/clean-upper simultaneous window also follows. |
| 7 | g0=2 two-block family coefficients | PASS (after repair R-001) | Family params/identities match cited largeB note: `h=B-2, h'=B-6, g0=2, p+p'=h, q+q'=h'`, `cA=4L-12, cC=4L+4, cM=h'-h=-4`, sum zero, l1/TV numerators. Clean A-count masses `(p-L+1)/h`, `(q-L+1)/h`, `2/h` per middle r are correct by cyclic-window counting; middle difference `2/h-2/h'=-8/prod` correct. R-001 fixed a garbled parenthetical that misdescribed the per-window coefficient. |
| 8 | Hoeffding/tail lower bound | PASS | For `E_A={N_A>=0.9L}`: `P_L(E_A) >= 1-exp(-0.005*L)` (Hoeffding on Bin(L,0.95), gap 0.05L). `P_0(E_A) <= exp(-L/90)` is a loose but valid upper bound (true gap gives much tighter exp(-~1.56L)). For `r<=0.94L`, mean <=0.894L so Hoeffding gives `P_r(E_A) <= exp(-0.000072*L)`; at most `0.06L` larger r's bounded by 1. Algebra gives `diff >= (3.52L-12 - (4L-12)exp(-0.005L) - 7.52L exp(-0.000072L))/prod >= (3.52L-29)/prod` in the relevant `L>2.2e9` regime (exponential terms negligible). Arithmetic consequence reproduced by verifier. |
| 9 | Crossing / gap arithmetic | PASS | Asymptotic crossing `B_cross = 6.1952*L/kappa` (~5.88e18 for `L=3e9`, between `2^62` and `2^63`) follows from `(3.52L)^2/(2*kappa*L)`. Verifier uses exact `prod=(B-2)(B-6)` for the actual lower-bound comparisons: `B=2^41` refuted (lower > threshold), `B=2^63,2^64,2^20000` undecided by A-count (lower < threshold) while clean upper `~4L/B^3` remains `4/kappa ~1.26e9` above threshold. Gap grows by ~1 bit per doubling. R1 `Gamma >= (3.52L-29)^2/8 >= 1.39e19 > G0`. |
| 10 | Small exact channel/projection sanity | PASS | Tiny family `L=4,B=20` (p=11,q=7,p'=9,q'=5): singleton-fibre checks pass; full `K^{⊗L}` noisy law sums/nonnegative; A-count projection identity `q_S^(A)-q_g^(A)=M_L(p_S^(A)-p_g^(A))` holds to 1e-9; D_B and TV data processing hold; event identity holds. |
| 11 | Clean D_B/TV asymptotic sanity | PASS | Exact Decimal check for small family instances (`B=10^6,10^7,10^8, L=1000`) gives `TV*B^2/L -> 8`, `D_B*B^3/L -> 4`; coefficients match. |
| 12 | Mutation / docs integrity | PASS | `python3 -I docs/research/verify_506_bl_neartwin_g02_obstruction.py` -> `OK` (exit 0). `--mutate` -> `MUTATION FAIL: kappa-range` (exit 1). `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0). |
| 13 | Epistemic labeling | PASS | Note labels proved parts, arithmetic/exact-Decimal parts, and brute-force sanity checks; explicitly states no general obstruction, no large-B near-twin decision, no channel-preservation/SDPI bound, no residual member, no milestone-2 closure, no Lean. |

## Repairs

- **R-001 (clarity, applied):** Fixed garbled Section 4 parenthetical describing middle-r clean A-count difference coefficients. The total coefficient `-8/prod` was correct; the parenthetical wrongly suggested `2(L-1)` positions each with coefficient `-4/prod`. Replaced with an explicit per-r decomposition: two boundary windows per middle `r` (`A^r C^{L-r}` and `C^{L-r}A^r`), each contributing clean mass difference `1/h - 1/h' = -4/prod`, same A-count but different strings.

No mathematical claim required correction. No scope-lock violation found.

## Verdict

**PASS with repairs (R-001 clarity only).**

The note's proved projection/narrowing claims are correct, the g0=2 family arithmetic/crossing is reproduced (exact prod in verifier, asymptotic crossing formula consistent), the A-count obstruction/crossing decision is sound, and the non-claims are appropriately explicit. The isolated minimal counterexample candidate shape is a useful narrowing, not a closure claim.

## Ledger

- **Question:** Is the A-count projection narrowing / obstruction attempt for g0>=2 near-twins mathematically sound, scope-locked, and honestly labeled?
- **Result:** Yes. The projection reduction and narrowing lemma are proved; the g0=2 two-block application reproduces the A-count lower bound and crossing and correctly identifies the large-B gap as undecided. No general g0>=2 obstruction is proved.
- **Epistemic class:** audit (mathematical/provenance check) of a proved-narrowing + exact-arithmetic + small-brute-force note. No new theorem, no residual closure, no milestone-2 closure.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; `B>L>=2`; R2-admissible g0>=2 residual candidates as imported from cited 506 notes.
- **Evidence:** commands run in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blneartwin_g02_obstruction_audit`: `git rev-parse FETCH_HEAD` = `7d1b89a8a33fa5b5a595bd59bf008e93f35ba537`; `python3 -I docs/research/verify_506_bl_neartwin_g02_obstruction.py` -> `OK` (exit 0); `python3 -I docs/research/verify_506_bl_neartwin_g02_obstruction.py --mutate` -> `MUTATION FAIL: kappa-range` (exit 1); `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0). Manual checks: constants, channel probabilities, A-count histogram coefficients, Hoeffding gaps, crossing algebra, BC/clean-DB formula, scope/claim labels.
- **Failed approaches:** none needed; only a clarity repair (R-001).
- **Recommended next packet:** Prove or refute a structured channel-preservation/SDPI lower bound for the isolated g0=2 two-block cyclic-window difference above `B_cross` (enough to decide `D_B(q_S,q_g)` vs `kappa*L/B^3`), or produce an actual near-twin/residual member in that shape. Keep projection-only arguments labeled as insufficient above crossing.
- **Branch:** `research/506-s51-bl-neartwin-g02-obstruction-audit-20261229`
- **Commit:** see `git log -1 --oneline` on this branch (audit commit)
