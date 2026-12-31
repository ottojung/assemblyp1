# Independent audit: two-balanced-invariant-obstruction-506.md (#506 M2)

**Date:** 2026-12-30
**Audit target:** commit `945a29b0f` (`research: add TWO balanced-invariant WM obstruction witness (#506 M2)`) in `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_fam_506`, files:
- `docs/research/two-balanced-invariant-obstruction-506.md`
- `docs/research/verify_506_two_balanced_invariant_obstruction.py`

**Scope lock (audited as stated):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output. No closure claim.

## 0. Verdict

**PASS (defensible). No M2 closure.** The algebraic obstruction is correct, the concrete witnesses match their stated counts, the WM mean/singularity consequence is correctly derived from the cited WM mean identity, and the original verifier passes with `--mutate` exiting 1. Minor caveats are recorded below; none require repair to the mathematical claim.

## 1. Checks performed

- Read the target commit diff and full note/verifier (`945a29b0f`).
- Cross-checked cited sources present on this base: [two-meter-506.md](two-meter-506.md) (WM notation/mean identity), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) (O-TWO-BAL / original TWO witness context), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
- Confirmed the note discloses that `two-weighted-multirun-meter-candidate-506.md` is not in this worktree (merged candidate note, commit `ce634ce83` per note); the audited core claim does not depend on its unavailable text.
- Re-derived Proposition (1)-(4) algebra by hand:
  - (1) `A_{v,1}=v0+vA=0`, `A_{v,2}=3v0+vC+vG+vT=0` gives `(a,-a,b,c,-3a-b-c)`.
  - (2) `D_v = a*h - a*fA + b*fC + c*fG + (-3a-b-c)*fT = a(h-fA-3fT)+b(fC-fT)+c(fG-fT)` and `h-fA-3fT=(fC-fT)+(fG-fT)`, hence `D_v=(a+b)(fC-fT)+(a+c)(fG-fT)`.
  - (3) balanced => zero; converse via basis weights `(0,0,1,0,-1)` and `(0,0,0,1,-1)` (both winding-invariant).
  - (4) counts: `A^4500 -> (4500,0,0,0)`, `(CGT)^400 -> (0,400,400,400)`, `R1+R2 -> (300-6m,2m,2m,2m)`, total `(4800-6m,400+2m,400+2m,400+2m)`.
- Re-derived mean/singularity: WM(2) gives `E Z_v = q0*sum_b v_b + (K-q0)*(D_v - v0*h)/h`; with `D_v==0` this is `q0*sum_b v_b - (K-q0)*v0` (independent of `h`/windings). Candidate denominator `(E Z_v - q0*sum_b v_b)/(K-q0)+v0 = 0`, numerator `D_v=0` (0/0 at mean); for any noisy sample with nonzero denominator perturbation the estimator evaluates to 0, not `h`.
- Verified concrete mixed witness counts: `R1=A^30 C^20 G^25 T^30 A^45`, `R2=T^20 G^25 C^30 A^75` have combined counts `(150,50,50,50)` (m=25).
- Verified original-TWO contrast against [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md): `f=(4561,471,491,477)`, `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8` (same Random(50657) construction).
- Structural sanity (not a run-decomposition certificate): for `L=1000`, `p_R(L)=floor((L-1-floor(L/2))/2)=249`; residuals have length 150 < 249, while `A^4500` and `(CGT)^400` are far above threshold. This supports the TWO-shaped A/CGT class-structure reading.
- Ran original verifier and mutation test in source worktree.
- Ran independent audit verifier and mutation test in this worktree.
- Ran `python3 scripts/check-research-docs.py`.

## 2. Claim audit

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock / no-closure language | PASS | Exact epsilon=1/20, M2 only, no closure/XREP-RM/label change claimed. |
| Prop (1) winding-invariant form | PASS | Algebraically correct; checked by original+audit verifiers. |
| Prop (2) D_v identity | PASS | Algebraically correct; random exact checks pass. |
| Prop (3) balanced iff D_v==0 on all winding-invariant v | PASS | Basis witnesses `(0,0,1,0,-1)`, `(0,0,0,1,-1)` are winding-invariant. |
| Prop (4) family counts/balance | PASS | All five concrete instances (m=1,10,25,50; mixed m=25) match. |
| Mean is length/winding-blind when D_v==0 | PASS | Direct consequence of WM(2). |
| Reciprocal WM candidate singular/useless on family | PASS | Numerator identically 0; denominator 0 at exact mean (0/0); noisy denominator gives output 0, not h. |
| Original TWO contrast (D_{C-G}=-20 etc.) | PASS | Matches cited TWO witness counts. |
| TWO-shaped structural classification | PASS (minor caveat) | Explicit construction makes A/CGT run structure obvious; original verifier checks long-run presence/counts but not a full maximal-run-class decomposition. |
| Source disclosure for candidate note | PASS | Note discloses merged candidate note is not in worktree. |

## 3. Minor caveats (no repair required)

- **C1 (structural certification level):** the verifier certifies counts, balance, basis D_v=0, and run-string presence, but does not mechanically certify the maximal run-class decomposition under the `p_R(L)` threshold. Given the explicit `A^4500 / 150 / (CGT)^400 / 150` layout and `p_R(1000)=249`, this is straightforward.
- **C2 (external context):** the note cites `two-weighted-multirun-meter-candidate-506.md` as merged-candidate context not present in this worktree. The algebraic obstruction does not depend on it.
- **C3 (naming):** "route A/D / branch m" wording is informal but the substantive condition is explicit (no absent letter; every letter used by some run word; `J!=1`).

## 4. Evidence

- Original verifier (source worktree, commit 945a29b0f):
  - `python3 -I docs/research/verify_506_two_balanced_invariant_obstruction.py` -> `OK: 2600 checks passed`.
  - `python3 -I docs/research/verify_506_two_balanced_invariant_obstruction.py --mutate` -> exit 1 (`AssertionError: FAILED: winding-invariant form`).
- Independent audit verifier (this worktree):
  - `python3 -I docs/research/verify_506_two_balanced_invariant_obstruction_audit.py` -> `OK: 3250 checks passed`.
  - `python3 -I docs/research/verify_506_two_balanced_invariant_obstruction_audit.py --mutate` -> exit 1 (`AssertionError: FAILED: param form is winding-invariant`).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## 5. Failed approaches / residual risks

- No repair was needed. The only nontrivial audit risk was over-reading "TWO-shaped" as a fully machine-certified run-decomposition claim; the note's algebraic claim is independent and the structural reading is supported by construction.
- This audit does not claim O-TWO-BAL is absolute, does not close M2, and does not assess unrelated M2 fronts.

## 6. Recommended next packet

Per the target note: characterize O-TWO-BAL more generally (`J>=2`) as a graph/layout linear constraint and decide certifiability from `G_S`; or find a non-WM statistic for balanced-invariant TWO cases. Keep scope lock and no-closure discipline.

## 7. Ledger

**Question.** Is commit `945a29b0f`'s TWO balanced-invariant WM obstruction witness mathematically defensible and correctly scoped for #506 M2 (epsilon=1/20)?

**Result.** PASS (defensible). The A/CGT balanced-count family gives `f_C==f_G==f_T` and hence `D_v==0` for every winding-invariant weight, making the WM reciprocal candidate singular/useless on that family; original and independent audit verifiers pass and detect mutation.

**Epistemic class.** Independent audit record (algebraic re-derivation + exact finite witness checks). No theorem closure, no M2 closure.

**Assumptions.** Scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); WM mean/notation imported from [two-meter-506.md](two-meter-506.md); original TWO witness context from [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md).

**Evidence.** This audit note; [verify_506_two_balanced_invariant_obstruction_audit.py](verify_506_two_balanced_invariant_obstruction_audit.py); original verifier/note in audited commit `945a29b0f`; commands in §4.

**Failed approaches.** None needed; no overclaim detected.

**Recommended next packet.** General O-TWO-BAL characterization / certifiability from `G_S`, or a non-WM statistic for balanced-invariant TWO cases (no closure claim).

**Branch and commit.** `research/506-s51-two-balanced-invariant-obstruction-audit-20261230`; commit records this audit.
