# Audit: `B > L` balanced-composition near-twin contest residual (#506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs). Not Lean-checked. No milestone 2 closure claim.** Session 51, 2026-12-30, branch `research/506-s51-bl-balanced-neartwin-contest-residual-audit-20261230`, based on `origin/optimal-noisy`. Audits [bl-balanced-neartwin-contest-residual-506.md](bl-balanced-neartwin-contest-residual-506.md) and [verify_506_bl_balanced_neartwin_contest_residual.py](verify_506_bl_balanced_neartwin_contest_residual.py) (producer artifact present in producer worktree `.../blbalanced_neartwin_contest_residual_506/`; copied into this audit worktree for review/repair). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Question audited

Is the balanced-composition (`k(S,g) >= 2`, equal level-1 letter laws) subclass claim correct as stated, and does its verifier meaningfully support the claimed arithmetic/combinatorial implications?

## 2. Inputs checked

- Target note: [bl-balanced-neartwin-contest-residual-506.md](bl-balanced-neartwin-contest-residual-506.md).
- Target verifier: [verify_506_bl_balanced_neartwin_contest_residual.py](verify_506_bl_balanced_neartwin_contest_residual.py).
- Cited sources on `origin/optimal-noisy`: [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md), [near-twin-residual-506.md](near-twin-residual-506.md), [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md), [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md), [near-twin-narrow-506.md](near-twin-narrow-506.md), [gcd1-near-twin-residual-506.md](gcd1-near-twin-residual-506.md).
- Independent audit verifier added: [verify_506_bl_balanced_neartwin_contest_residual_audit.py](verify_506_bl_balanced_neartwin_contest_residual_audit.py).

## 3. Claim-by-claim audit

| Claim | Verdict | Notes |
|---|---|---|
| Constants `c_B, C*c_B, kappa, G0, Q_LC, (98/225)/kappa, R2 threshold` | PASS | Match cited sources and independent recomputation (`kappa ~ 3.1628e-9`, `G0=3.33e12`, `Q_LC=1.26e11`, `C*c_B ~ 5.7163e9`). |
| Lemma GCD / (R2) import (`R2 => g0 < sqrt(L/5.5e8)`, quotients, `g0==1` for `L<2.2e9`) | PASS | Matches [near-twin-residual-506.md](near-twin-residual-506.md) Lemma GCD / Theorem R and [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) Thm 5(3)(b) context. Boundary `L==2.2e9` gives equality in sqrt and is excluded (see R-BLNTA-2). |
| Lemma K import (`p_S^(j)=p_g^(j), 1<=j<min(|S|,|g|) => g0>=j+1`; hence `k<=g0` when first differing level exists) | PASS after repair | Source statement is correct; note's "equivalently..." phrasing was loose (R-BLNTA-3). |
| Theorem 5(3)(b) / Theorem M import (`not (R2)` certified under promise) | PASS | Matches [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) Theorem 5(3)(b)/M(2). |
| Corollary N1 / Proposition E import (equal-`(L-1)`-law => `g0>=L`, family certified, `g0=L`, level-1 law `((L-1)/L,1/L,0,0)`, `Gamma <= 80612.2 < G0`) | PASS | Matches [near-twin-residual-506.md](near-twin-residual-506.md) Corollary N1 / Proposition E. Independent family check confirms `k=L`, `g0=L`, level-1 law. |
| Def. balanced-composition (`k(S,g)>=2` iff equal level-1 laws) | PASS | Equivalent under first-differing-level definition. |
| Prop. claim 1 (`g0 >= k(S,g) >= 2`) | PASS after repair | Claim is true. Original proof invoked Lemma K only at `j=1`, proving `g0>=2` but not `g0>=k(S,g)`; repaired to apply Lemma K at `j=k-1` with the `k<=L<=min(|S|,|g|)` bound (R-BLNTA-1). |
| Prop. claim 2 (small-`L` exclusion, `L <= 2.2e9`) | PASS after repair | Core exclusion is correct. Original proof text used strict `<2` for the `L<2.2e9` case only, missing the `L==2.2e9` boundary in that sentence (R-BLNTA-2); the direct inequality `L*lcm^2/B^4 <= L/g0^2 <= L/4 <= 5.5e8` already covered the boundary. |
| Prop. claim 3 (large-`L` obstruction form) | PASS | Contrapositive of claim 2 plus Theorem R (R3-wide/spread). Requires (R2) for residual members; this is implied because `R_{B>L}` requires no menu contest certified while failure of (R2) certifies one-marginal contest under promise. |
| Prop. claim 4 (Proposition E witness) | PASS | `g0=L` makes (R2) fail (`L/g0^2=1/L <= 1/3`), and imported `Gamma <= 80612.2 < G0` certifies by Theorem G. |
| "No R_{B>L} empty claim / no closure / no general lower bound" scope | PASS | Explicitly stated. |

## 4. Repairs applied

- **R-BLNTA-1 (proof gap, repaired):** claim 1 proof now applies Lemma K at `j=k(S,g)-1` (with `k(S,g)<=L<=min(|S|,|g|)` from Lemma D/near-twin hypothesis) to justify `g0 >= k(S,g)`, not only `g0>=2`.
- **R-BLNTA-2 (boundary wording, repaired):** claim 2 proof now handles `L <= 2.2e9` boundary explicitly (`sqrt(...) <= 2`, integer `g0 <= 1`) and keeps the direct `L/g0^2 <= L/4 <= 5.5e8` inequality.
- **R-BLNTA-3 (citation phrasing, repaired):** Lemma K import restated as "in particular `k(S,g) <= g0` when the first differing level exists (`p_S != p_g`)".
- **R-BLNTA-4 (verifier coverage, repaired):** strengthened [verify_506_bl_balanced_neartwin_contest_residual.py](verify_506_bl_balanced_neartwin_contest_residual.py) with an explicit Proposition E family check and named mutations (`--mutate [small-L-r2|boundary|lemma-k|prop-e]`), preserving default `--mutate` = `small-L-r2` / `MUTATION FAIL`. Added independent [verify_506_bl_balanced_neartwin_contest_residual_audit.py](verify_506_bl_balanced_neartwin_contest_residual_audit.py) with direct logic checks and its own mutations.

## 5. Verifier / mutation assessment

Original verifier (`OK: 18246 checks passed`, default mutation `MUTATION FAIL`) covered constants, (R2) arithmetic, a small Lemma K exhaustive check, ad-hoc balanced examples, and one mutation. Coverage was directionally relevant but thin for the exact proposition boundary and did not test the named Proposition E family.

Repaired source verifier: `OK: 18489 checks passed`; mutations `small-L-r2`, `boundary`, `lemma-k`, `prop-e` all give `MUTATION FAIL` (exit 1). Default `--mutate` remains `MUTATION FAIL`.

Independent audit verifier: `OK: 7730 checks passed`; same four mutation names all give `MUTATION FAIL` (exit 1).

## 6. Residual risks / non-claims

- Not Lean-checked.
- No claim that `R_{B>L}` is empty and no milestone 2 closure claim.
- The Proposition E `Gamma <= 80612.2` bound is imported from [near-twin-residual-506.md](near-twin-residual-506.md) Proposition E, not recomputed here.
- The argument is a composition of audited imported statements (Lemma GCD/K, Theorem 5(3)(b)/M, Theorem R, Corollary N1/Proposition E) plus finite arithmetic/combinatorial sanity checks.
- The next real obstruction remains the unbalanced `g0==1`, `k==1`, `L < 2.2x10^9` case.

## 7. Verdict

**PASS with repairs (R-BLNTA-1..R-BLNTA-4).** The mathematical claim is correct: balanced-composition (`k>=2`) cross-length near-twins are excluded from `R_{B>L}` for every `L <= 2.2 x 10^9` by Lemma K + Lemma GCD + Theorem 5(3)(b), and for larger `L` they can lie in `R_{B>L}` only under the stated tiny-gcd / short-first-difference / spread obstruction. Repairs fixed proof-text precision and strengthened mutation/coverage; no milestone claim is justified.
