# Independent audit: contest-residual discharge certificate (B>L near-twin, epsilon=1/20)

Status: **independent audit note; PASS with minor repairs (R-CRCA-1..R-CRCA-4).** Session 51, 2026-12-28, branch `research/506-s51-contest-residual-cert-audit-20261228`, based on `origin/optimal-noisy`. Audited target: `origin/research/506-s51-contest-residual-cert-20261228` @ `4f984b43ccf12bcf9268bda4ffe2327562a05dae` ("Add B>L contest-residual discharge certificate checklist (#506)"). The prompt supplied hash `4f984b43ac4937a7f4f6c7d62f4ca021da71ae13` (transcription mismatch); the audited object is the named remote branch tip above.

Scope lock (verbatim constraints): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly epsilon=1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL) for n>=1 including preprocessing and output). No other noise rates. No milestone closure claim.

## 1. Files audited

- `docs/research/contest-residual-certificate-506.md`
- `docs/research/verify_506_contest_residual_certificate.py`

## 2. Checklist

### 2.1 Certificate exactness / discharge representation (PASS with repairs)

- **Scope parameters** (§1) match the scope lock and the imported sources: epsilon=1/20, lambda=14/15, 0<delta<=1/8, t>=3, C=3e14, c_B=ln2/(684*v5), v5=45472/855, kappa=18.08/(C*c_B), G0=0.0111*C, Q_LC=4.2e-4*C, Q_B=2.1e7, near-twin D_B(q_S,q_g) < kappa*L/B^3, B>L>=2. Consistent with [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) and [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md).
- **Residual target** (§2) correctly represents R_{B>L} as the open class from bl-neartwin-residual-506.md Def. §4 (S,g in C_B, B>L>=2, |g|!=|S|, near-twin, Guard T fails for relevant promise-sized n, no menu contest of TOUR5_B certified). "Discharge" is correctly defined as pairwise ("a finite checkable witness that (S,g) is not in R_{B>L} ... Discharging one pair does not discharge R_{B>L}").
- **D1-D7 routes** correctly map to imported audited/proved exclusions:
  - D1 same-length: R_{B>L} requires |g|!=|S|; source Cor 1 [near-twin-narrow-506.md] gives D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa/B^2 >= kappa*L/B^3. The certificate compresses the chain to `> kappa*L/B^3` (omits the explicit kappa/B^2 step); mathematically correct since L<=B and 98/225 > kappa. See R-CRCA-2.
  - D2 BL-small: matches Cor 2 (B*L <= (98/225)/kappa => no near-twins). Correct.
  - D3 not-near-twin: negation of near-twin definition. Correct.
  - D4 Guard T: Guard T holds => TOUR3_B correct for every truth (Thm T); equivalently pair not in R_{B>L} because R_{B>L} requires Guard T to fail for relevant promise-sized n. Correct (n is an input).
  - D5 low-gain: Gamma <= G0 => one-marginal contest certified (Thm G / Thm 5(3)(a)). Correct.
  - D6 marginal-auto: L*lcm^2/B^4 <= 5.5e8 is the automatic range for Theorem M / Thm 5(3)(b) under promise. Correct condition and citation.
  - D7 equal-(L-1)-law: Cor N1 [near-twin-residual-506.md] proves p_S^{(L-1)}==p_g^{(L-1)} => g0 >= L, contradicting R2 (g0 < sqrt(L/5.5e8)); hence cannot lie in R_{B>L}. Correct.
- **SPREAD S4** matches Corollary A two-point form [uniform-near-twin-contest-506.md]: `(1+beta) Gamma(S,g) / N <= Q_LC` with N = L-k+1 is equivalent to the certificate's `(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * (L-k+1)`. S5 equivalence is algebraically correct for N>0. The pass condition correctly requires P0-P3 and S1-S4 and cites Lemma 3.3/Cor A as the imported certification. Correct.
- **g0=1,k=1 specialization** (§4.3): for L < 2.2e9, R2 gives g0 < sqrt(L/5.5e8) < 2 so g0=1 and k<=g0 gives k=1; N=L, J singleton, f_* = lcm*D_1. Matches bl-neartwin-residual §5. Correct (boundary L=2.2e9 also gives sqrt(4)=2 hence g0<2; the note states "L < 2.2 x 10^9", conservative).

Repairs:
- **R-CRCA-1 (minor, clarity):** P0 checks alphabet/lengths but not C_B membership (singleton own-length L-spectrum fibre, primitiveness/circular structure as used by the class). C_B is semantic and not decided by the finite verifier. The note should state C_B membership as an assumed scope precondition (and P2 non-rotation as assumed/externally checked) so a passing certificate cannot be read as establishing class membership.
- **R-CRCA-2 (minor, fidelity):** D1 chain omits the source's intermediate `kappa/B^2` step (`... >= (98/225)/B^2 > kappa/B^2 >= kappa L/B^3`); add it or cite Cor 1's exact chain. Also verifier `check_d_routes` D1 general-inequality assertions are guarded by `if B*L < BL_THRESHOLD`, so they do not execute outside the D2 regime despite the comment "Cor1 states this holds; verify on sampled range" — either assert generally (the inequality holds generally) or narrow the comment.
- **R-CRCA-3 (minor, precision):** S1 allows `N=L-d_J` "if diameter form used" but S4 is written with k (`L-k+1`) only; pin the intended form: for the greedy/minimal separating set used by the theory, Lemma GJ gives d_J=k-1 and N=L-d_J=L-k+1 (the form used by the target formula). Mark S0 as a meta/dispatch condition rather than an arithmetic check.
- **R-CRCA-4 (minor, verifier):** `--mutate` demonstrates non-vacuousness only by inflating Q_LC in `check_spread_logic`; constant identities and D-route implication checks are not mutation-tested. Acceptable for a format/arithmetic checker, but the note could state the mutation surface.

### 2.2 Proved vs open/certificate-only separation (PASS)

The note clearly labels status "small exact checklist/certificate note; not Lean-checked; no milestone 2 closure claim". §2 states "open class" and "Discharging one pair does not discharge R_{B>L}`". §5 separates "Already proved (imported, audited)" from "Not proved here / open: that any remaining residual pair satisfies S4; that S4 holds uniformly for the g0=1,k=1 subcase; that R_{B>L} is empty; any milestone-2 closure." P3 is explicitly an assumed hypothesis. The SPREAD route is labeled "open target formula turned into a finite certificate format".

### 2.3 Verifier run / non-vacuousness (PASS)

Executed in the audit worktree (file copied from target commit for execution; source is the audited commit):

- `python3 -I /tmp/verify_506_contest_residual_certificate.py` => `OK` (exit 0).
- `python3 -I /tmp/verify_506_contest_residual_certificate.py --mutate` => `MUTATION FAIL: SPREAD fail residual-like` (exit 1). Non-vacuous for the mutated S4/spread path.

Spot checks (independent): constants recomputed (`c_B ~ 1.905423e-5`, `kappa ~ 3.162902e-9`, `BL threshold ~ 1.3770757e8`, `Q_LC = 1.26e11`); D1 general inequality holds outside D2 regime (sample B=L=h=20000: lhs 1.089e-9 > rhs 7.907e-18 while B*L is above threshold) — confirms D1 is generally valid but the verifier's gated assertion does not exercise that case (R-CRCA-2).

### 2.4 Scope / closure (PASS)

No closure claim. No other noise rates. No general lower bound. Scope lock cited. The note states "not Lean-checked; no milestone 2 closure claim" and "no milestone-2 closure".

### 2.5 check-research-docs.py (PASS)

`python3 scripts/check-research-docs.py` passes in this audit worktree after adding this note (see Evidence).

## 3. Verdict

**PASS with minor repairs (R-CRCA-1..R-CRCA-4).** The certificate/checklist is mathematically aligned with the cited audited sources for the stated scope, correctly represents pairwise discharge of an R_{B>L} member, and cleanly separates imported/proved exclusions from the open SPREAD target. No closure claim and no scope drift. Repairs are clarity/fidelity/verifier-surface improvements, not mathematical corrections to the discharge logic.

## 4. Evidence

- Target audited: `origin/research/506-s51-contest-residual-cert-20261228` @ `4f984b43ccf12bcf9268bda4ffe2327562a05dae`.
- Commands:
  - `python3 -I /tmp/verify_506_contest_residual_certificate.py` -> `OK`
  - `python3 -I /tmp/verify_506_contest_residual_certificate.py --mutate` -> `MUTATION FAIL: SPREAD fail residual-like` (exit 1)
  - `python3 scripts/check-research-docs.py` -> `OK`

## 5. Ledger

**Question:** Is the contest-residual discharge certificate/checklist packet exact, correctly representing discharge of the stated residual subcase, with proved vs open separated, a non-vacuous verifier, and no closure/scope drift?

**Result:** PASS with minor repairs R-CRCA-1..R-CRCA-4 (C_B-membership assumption explicitness, D1 chain/verifier-gating fidelity, S1/N-form pinning, mutation-surface note). Core discharge logic and S4/COR-A formula match cited sources.

**Epistemic class:** audit (source cross-check + finite verifier execution + spot arithmetic). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); audited target commit as named; imported source notes are as on `origin/optimal-noisy`.

**Evidence:** verifier `OK`; mutation `MUTATION FAIL` (exit 1); spot-checked constants and D1 general inequality; source cross-check against bl-neartwin-residual-506.md, near-twin-narrow-506.md, near-twin-residual-506.md Cor N1, uniform-near-twin-contest-506.md Cor A/Lemma 3.3.

**Failed approaches:** none.

**Recommended next packet:** apply R-CRCA-1..R-CRCA-4 to the certificate note/verifier on the target branch (small edit), then produce an actual SPREAD certificate for a concrete nontrivial g0=1,k=1 candidate satisfying R1-R3, or prove the g0=1,k=1 inequality uniformly.

**Branch:** `research/506-s51-contest-residual-cert-audit-20261228`
**Commit:** (this commit)
