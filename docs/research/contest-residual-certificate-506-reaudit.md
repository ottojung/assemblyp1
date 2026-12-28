# Re-audit: contest-residual discharge certificate repair (B>L near-twin, epsilon=1/20)

Status: **independent re-audit note; PASS (R-CRCA-1..R-CRCA-4 applied; no remaining repairs).** Session 51, 2026-12-28, branch `research/506-s51-contest-residual-cert-reaudit-20261228`, based on `origin/optimal-noisy`. Re-audited target: `origin/research/506-s51-contest-residual-cert-repair-20261228` @ `40aa6b8314a69089c40ebd7ec4dc06a303713a10` ("Repair contest-residual certificate per audit R-CRCA-1..R-CRCA-4 (#506)"). Prior audit: `docs/research/contest-residual-certificate-506-audit.md` on `origin/research/506-s51-contest-residual-cert-audit-20261228` @ `783c98096ab8a28bc5d3ef092453fc3f3c553d2c` (PASS with minor repairs R-CRCA-1..R-CRCA-4).

Scope lock (verbatim constraints): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly epsilon=1/20 symmetric substitution, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B, target N_A <= C N*(B,L,delta) uniformly in B>=L and 0<delta<=1/8, worst-case word-RAM O(nL) for n>=1 including preprocessing and output). No other noise rates. No milestone closure claim.

## 1. Files re-audited

- `docs/research/contest-residual-certificate-506.md`
- `docs/research/verify_506_contest_residual_certificate.py`

## 2. R-CRCA-1..R-CRCA-4 application check

| Repair | Required | Applied in target | Verdict |
|---|---|---|---|
| R-CRCA-1 | Make C_B membership and P2 non-rotation explicit assumed/externally checked semantic preconditions (not decided by finite verifier); prevent passing certificate from being read as establishing class membership. | P0 now states `S,g in C_B` membership (singleton own-length L-spectrum fibre, primitive/circular class structure) as an assumed semantic precondition and marks pass as "in scope (given C_B assumption)". P2 now states non-rotation is assumed/externally checked. Paragraph after P3 states "P0/P2 include semantic conditions (`C_B` membership, non-rotation) that are assumed/externally checked rather than arithmetic checks; a passing certificate therefore does not by itself establish residual-class membership." | **Applied correctly.** |
| R-CRCA-2 | Restore Cor 1 exact D1 chain (including `kappa/B^2` step) or cite exact chain; fix verifier D1 general-inequality assertion being gated by D2 regime / narrow comment. | D1 now gives `D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa/B^2 >= kappa*L/B^3` with "(Cor 1 exact chain; last step uses `L<=B`) [near-twin-narrow-506.md Cor 1]". This matches Cor 1 in [near-twin-narrow-506.md](near-twin-narrow-506.md) exactly. Verifier `check_d_routes` now asserts the constant `98/225 > kappa` and the full chain (`h_term >= b_term > kappa_b >= kappa_l`, hence `h_term > kappa_l`) over sampled `B,h,L` ranges including `B=10^7` (outside the old D2-only gate); the BL-threshold gate is removed. | **Applied correctly.** Minor note: the verifier exercises sampled ranges (not exhaustive over all B,h,L), but the algebra is trivial and the note cites Cor 1 as the proved source; acceptable as a finite sanity check. |
| R-CRCA-3 | Pin S1/N to intended form (Lemma GJ gives d_J=k-1 for greedy/minimal separating set, N=L-d_J=L-k+1); mark S0 as meta/dispatch condition. | S0 now reads "Meta/dispatch (not an arithmetic check): D1-D7 do not apply..." S1 pins `N=L-k+1` and states "Lemma GJ: for the greedy/minimal separating set `d_J=k-1`, hence `N=L-d_J=L-k+1`; S4 uses this form". SPREAD input description also pins the same form. SPREAD pass condition now requires "P0-P3 hold, S0 applies (D1-D7 do not apply), and S1-S4 pass". This matches Lemma GJ in [near-twin-residual-506.md](near-twin-residual-506.md) ("So `d = max J - min J = k - 1` and the number of allowed shifts is `N = L - k + 1`") and the target formula in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md). | **Applied correctly.** |
| R-CRCA-4 | State mutation surface (inflates Q_LC in SPREAD logic only; constants/D-route implications not mutation-tested). | Verifier `run(mutate=True)` comment: "Mutation surface (non-vacuousness demo): inflate Q_LC in SPREAD logic only. Constant identities / D-route implications are not mutation-tested." Note §6 states the same and labels it "accepted as a format/arithmetic checker". | **Applied correctly.** |

## 3. Math / scope / closure spot checks

- **Constants/formulas:** `C=3e14`, `v5=45472/855`, `c_B=ln 2/(684*v5)`, `kappa=18.08/(C*c_B)`, `G0=0.0111*C`, `Q_LC=4.2e-4*C`, `Q_B=2.1e7`, `BL threshold=(98/225)/kappa` match the scope lock and cited notes ([uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) Cor A/Theorem G, [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md), [near-twin-narrow-506.md](near-twin-narrow-506.md)).
- **S4/COR-A formula:** S4 is `(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * (L-k+1)` with `N=L-k+1`; equivalent ratio form S5 is `(1 + beta(f_*)) * Gamma(S,g) / N <= Q_LC`. Matches Corollary A two-point form in uniform-near-twin-contest-506.md (`(1 + beta) Gamma(S, g) / N <= Q_LC := 4.2 x 10^-4 C`).
- **D-route discharge logic:** D1/D2/D3/D4/D5/D6/D7 are pairwise discharge witnesses against R_{B>L} or out-of-scope/non-candidate conditions, as before; no route claims global residual emptiness. D4/D5/D6 correctly note P3/promise dependence.
- **No scope drift / no closure claim:** epsilon fixed at 1/20 only; no other noise rates; no general lower bound; no milestone-2 closure claim. Status lines in the certificate remain "not Lean-checked; no milestone 2 closure claim" and §5 states "No ... R_{B>L} is empty; any milestone-2 closure."

## 4. Verifier / docs-check evidence

Executed against target commit content (`/tmp` copy of `verify_506_contest_residual_certificate.py` from `40aa6b83`):

- `python3 -I /tmp/opencode/verify_target.py` -> `OK` (exit 0).
- `python3 -I /tmp/opencode/verify_target.py --mutate` -> `MUTATION FAIL: SPREAD fail residual-like` (exit 1). Non-vacuous for the documented SPREAD mutation surface.
- `python3 scripts/check-research-docs.py` in a detached worktree at `40aa6b83` -> `research documentation integrity checks passed` (exit 0).

## 5. Verdict

**PASS.** R-CRCA-1..R-CRCA-4 are applied correctly. The repaired certificate remains a small exact checklist/certificate note (not Lean-checked, no closure claim) with correct D1 chain, explicit semantic preconditions, pinned S1/N form, and documented mutation surface. No remaining R-* repairs.

## 6. Ledger

**Question:** Were R-CRCA-1..R-CRCA-4 from the prior contest-residual certificate audit applied correctly, and is the repaired certificate/math still correct with no scope drift or closure claim?

**Result:** PASS. All four repairs are present and mathematically/factually aligned with the cited sources (Cor 1 chain, Lemma GJ N=L-k+1, Cor A S4 formula) and the scope lock. No remaining repairs.

**Epistemic class:** independent re-audit (diff inspection + source cross-check + finite verifier execution + mutation non-vacuousness check + docs-check). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); target branch is `origin/research/506-s51-contest-residual-cert-repair-20261228` @ `40aa6b83`; prior audit is `783c9809`; cited source notes on `origin/optimal-noisy` are the referenced audited/proved notes.

**Evidence:** repair diff `40aa6b83`; verifier `OK`; mutation `MUTATION FAIL: SPREAD fail residual-like` (exit 1); `python3 scripts/check-research-docs.py` passes on target worktree and on this audit branch.

**Failed approaches:** none.

**Recommended next packet:** produce an actual SPREAD certificate for a concrete nontrivial g0=1,k=1 candidate pair satisfying R1-R3, or prove the g0=1,k=1 inequality uniformly.

**Branch:** `research/506-s51-contest-residual-cert-reaudit-20261228`
**Commit:** (this commit)
