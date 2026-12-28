# Independent audit: 506 singleton-fibre 1/20 repair (`abde627e` context, target `187b4eb7`)

Status: **independent audit note; not Lean-checked.** Session 51 (2026-12-28).
Target: `origin/research/506-s51-singletonfibrepair-20261228` @ `187b4eb7de7b737058fa2052d3e31b645389baf8` ("Repair singleton-fibre 1/20 note/verifier (R-SF-1..R-SF-5)").
Target files: `docs/research/noisy1-20-singleton-fibre-506.md`, `docs/research/verify_1-20-singleton-fibre.py`.
Prior FAIL context (from task): `docs/research/noisy1-20-singleton-fibre-506-audit.md` on optimal-noisy (local m3singletonfibreaudit finding); this repair claims to fix R-SF-1..R-SF-5.

Scope lock (audited): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) — exactly epsilon=1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`. No other noise rates. No milestone closure claim.

## Checklist

1. **R-SF-1..R-SF-5 fixed (as stated).** PASS.
   - R-SF-1 (per-base prob 1/60): note states `P(match)=19/20`, `P(specific wrong)=(1/20)/3=1/60`; verifier asserts `P_WRONG == EPS/3` and `P_MATCH + 3*P_WRONG == 1`. Correct.
   - R-SF-2 (uniform-start mixture explicit): note gives `P(r|X)=(1/L) sum_{j=0}^{L-1} P_{1/20}(r|X,j)` and states no single fixed alignment is assumed; verifier computes this mixture (`p_read_mixture_frac` / C `mix[i][r]=s/L`) and checks rotation invariance of the mixture.
   - R-SF-3 (fixed-alignment identity correct): see math check below; verifier asserts exact ratio `57^(a_j-b_j)` per read/start and expectation `d_j*D_{1/20}` by direct summation.
   - R-SF-4 (uniform-start KL computed from actual mixture): note computes `D_KL(P_S||P_T)=sum_r P(r|S)log(P(r|S)/P(r|T))` from actual mixture likelihoods (no Hamming-only closed form claimed); verifier computes this directly and asserts positivity (`>1e-9`) for every tested canonical non-rotation-equivalent primitive pair.
   - R-SF-5 (verifier non-vacuous): verifier computes actual likelihoods, reproduces the audit counterexample, checks sum-to-1, ratio identity, expectation identity, and mixture KL; not a vacuous counter. Mutation spot checks: changing `D_DIFF_CLOSED` to `(55/60)*LOG57` fails `model-constants`; changing ratio base `57` to `56` fails with `(AC,AG,0,AC,Fraction(57,1),Fraction(56,1))`.

2. **Math verification.** PASS.
   - Fixed-alignment ratio: for differing-position cases `r_i==S_{j,i}` gives factor `(19/20)/(1/60)=57`; `r_i==T_{j,i}` gives `(1/60)/(19/20)=1/57`; equal or both-different gives `1`. Therefore `P(r|S,j)/P(r|T,j)=57^(a_j-b_j)`. Correct.
   - Fixed-alignment expectation: on each of the `d_j` differing positions, `E[1_{r_i==S_{j,i}}-1_{r_i==T_{j,i}} | S,j]=19/20-1/60=56/60=14/15`; agreeing positions contribute 0. Hence `E_{r~P(.|S,j)}[log ratio]=d_j*(56/60)*log(57)=d_j*D_{1/20}`, `D_{1/20}=3.77351451664558...>0`. This matches the verifier's two-term KL form `(19/20)log(57)+(1/60)log(1/57)=(56/60)log(57)`. Correct.
   - Mixture KL: `D_KL(P_S||P_T)=sum_r P(r|S)log(P(r|S)/P(r|T))>=0` by Gibbs' inequality, strictly positive when `P(.|S)!=P(.|T)`. The note claims only finite exhaustive positivity for `L<=5` and explicitly does not promote to a general theorem. Correct.

3. **Verifier run / non-vacuity.** PASS.
   - `python3 -I docs/research/verify_1-20-singleton-fibre.py` => `OK: 3962 checks passed` (on target-branch file; also reproduced from extracted copy).
   - Coverage: model constants; audit counterexample (`L=2,S=AC,T=AG,r=AC`, mixture ratio/log, fixed-alignment ratio, old wrong formula negative); rotation invariance of mixture; L=2..4 exact Fraction exhaustive (all primitive canonical reps, all canonical non-rotation-equivalent pairs, every start, every read: sum-to-1, ratio identity, expectation identity; mixture KL); L=5 compiled-C exhaustive (204 reps, 20706 pairs, 106014720 fixed-alignment read checks, 20706 mixture KL checks).
   - Non-vacuity: checks compare computed values to expected identities/thresholds; mutation spot checks fail as above.

4. **Scope/claims.** PASS.
   - Note is explicitly "small exact research note (finite verifier); not Lean-checked; no milestone 2 closure claim."
   - Scope line matches #506 M2: epsilon=1/20 only, primitive circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`.
   - No other noise rates. No general lower bound claim. No closure claim. L<=5 positivity not promoted to general theorem.

5. **Docs check.** PASS.
   - `python3 scripts/check-research-docs.py` passes on the target branch (`origin/research/506-s51-singletonfibrepair-20261228` worktree).

## Minor notes (non-blocking)

- The note references `docs/research/noisy1-20-singleton-fibre-506-audit.md` (local audit commit `7a2e6fd4`, target `abde627e`) which is not present in this target branch; this is context provenance, not a mathematical claim.
- The note states "float with 1e-12 tolerance for L=5" for sum-to-1; the C helper uses 1e-12 for sums but 1e-9 for the fixed-alignment ratio/expectation assertions. Both are tight enough for the claim and the checks are non-vacuous.
- `check_pair_fixed_float` is defined but unused (dead code); the L<=4 path uses exact Fraction and L=5 uses the C helper with actual log-likelihood ratios. No effect on the checked result.
- The verifier checks all canonical non-rotation-equivalent primitive pairs of the same length (a superset of "singleton fibre" pairs), which is stronger than needed and not a scope violation.

## Verdict

**PASS** (for the claimed finite/exact identity + exhaustive L<=5 verifier scope). R-SF-1..R-SF-5 are addressed by the target commit. No R-SFRA-* repairs required.

## Evidence

- Target commit: `187b4eb7de7b737058fa2052d3e31b645389baf8` (Otto Jung author/committer, GPG subkey `1BEDDF96D7B1BA2B`, co-author `Iceman Free (OpenCode) <iceman-free@opencode.local>`).
- `python3 -I docs/research/verify_1-20-singleton-fibre.py` => `OK: 3962 checks passed`.
- Mutation spot checks: wrong `D_DIFF_CLOSED` and wrong ratio base both fail.
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed` (target worktree).
- Math spot-check: `19/20-1/60=56/60=14/15`; `D_{1/20}=(56/60)*log(57)=3.77351451664558...`; counterexample `L=2,S=AC,T=AG,r=AC` gives `P(r|S)=65/144`, `P(r|T)=29/3600`, `log ratio=4.025967264777364...`

## Ledger

**Question:** Are R-SF-1..R-SF-5 fixed in `187b4eb7`, and is the repaired singleton-fibre 1/20 note/verifier mathematically correct within its stated finite scope?

**Result:** PASS. The repaired note gives the correct symmetric-substitution probabilities, explicit uniform-start mixture, exact fixed-alignment ratio/expectation identity, and mixture KL computed from actual mixture likelihoods. The verifier is non-vacuous and passes exhaustive L=2..5 checks.

**Epistemic class:** independent audit of a finite exhaustive verifier / small exact algebraic identity; not Lean-checked.

**Assumptions:** #506 M2 scope lock as stated above (epsilon=1/20 only, singleton own-length L-spectrum fibre, uniform-start oriented reads, unknown h,B).

**Evidence:** commands/results listed above; mutation failures; direct algebraic check.

**Failed approaches:** None needed; no repairs required.

**Recommended next packet:** proceed to the recommended next packet in the repaired note (finite-sample decision bound for epsilon=1/20 singleton own-length L-spectrum fibres using the corrected mixture likelihood ratio / fixed-alignment D_{1/20}, with explicit n,B,L,delta dependence and no access to h or B), but keep it within #506 M2 scope and do not claim milestone closure.

**Branch / commit:** `audit/506-s51-singletonfibrepair-20261228` (audit note commit; see git log).
