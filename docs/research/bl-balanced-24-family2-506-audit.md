# Audit: `B = L` balanced `(2,4)` block-base boundary-swap family (`epsilon = 1/20`)

Status: **independent audit note (PASS with minor repairs).**
Session 51 audit, 2026-12-30, branch
`research/506-s51-bl-balanced-24-family2-audit-20261229`, based on
`research/506-s51-bl-balanced-24-family2-20261229` (commit
`b9defb70191c6ec984545d133f9fb4f5901c0202`), which is based on
`origin/optimal-noisy`.

Audited target:
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [verify_506_bl_balanced_24_family2.py](verify_506_bl_balanced_24_family2.py)

Scope lock (unchanged):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2 only). Exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates, no fixed-`L` extension,
no general lower bound, no milestone completion claim.

## Commands run

- `python3 -I docs/research/verify_506_bl_balanced_24_family2.py`
  -> `TOTAL=8518 / FAILS=0 / OK` (exit 0).
- `python3 -I docs/research/verify_506_bl_balanced_24_family2.py --mutate`
  -> `MUTATION FAIL (1 bad cases): - MUT: block-family beta limit should cross 0.40 (false)` (exit 1).
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed` (exit 0).

## Checklist

| Check | Result | Notes |
|---|---|---|
| Setup / commit identity | PASS | `git fetch` obtained target branch; `FETCH_HEAD` = `b9defb70191c6ec984545d133f9fb4f5901c0202`; audit branch created from `FETCH_HEAD`. |
| Scope lock (`epsilon=1/20` only) | PASS | Note states scope lock and `epsilon = 1/20` repeatedly; no other noise rates. |
| No closure / no milestone-completion claim | PASS | Title/body/ledger state "no witness; no milestone 2 closure claim"; §4 states "No closure of BAL-BL-SEP, O1/O2/O3, or milestone 2". |
| O1 / `L_cp` caveat | PASS with repair | O1/O3 named as not closed in §4 and `L_cp` appears in recommended next packet ("keep O1/`L_cp` and non-closure explicit"), but §4 has no explicit `L_cp`/residual-membership caveat sentence. See R-03. |
| `B = L` / balanced / primitive / singleton-fibre context | PASS | Note is explicitly in the `B=L` balanced equal-composition primitive singleton own-length `L`-spectrum fibre setting; matches scope lock. |
| Construction definition | PASS | `B_m = A^m C^m G^m T^m`, `S^B_m = swap(B_m,m-1,m)` (0-based, `A|C` boundary) matches verifier (`block_base`, `swap_at(g,m-1,m)`). |
| `D(B_m,1)=4` / boundary mismatches | PASS | General argument is correct: shift-by-1 mismatches are exactly the four block boundaries `m-1,2m-1,3m-1,4m-1`; verifier checks representative `m` including `49,50`. |
| `(e1,e2)=(2,4)`, realizing shifts `delta=1,L-1` | PASS | `mm(g,S)=2` by transposition; `mm(rot_1(g),S)=4` follows by the local delta formula (one boundary mismatch repaired, one new mismatch created, other three unchanged); `mm(rot_{L-1}(g),S)=4` verified by direct recomputation and by verifier. Prose justification for the `L-1` case is slightly informal (R-01). |
| Profile formula / sum identity | PASS | Formula `(2,4,4,8,8,...,4(m-1),4(m-1),4m-1,4m-1,4m,...,4m)` has sum `2 + 8 + 8*sum_{k=2}^{m-1} k + 2(4m-1) + (2m-1)4m = 12m^2 = 3L^2/4`; verifier checks exact profile shape and sum for `m=5..30,40,49,50,60,80,100,120`. Note correctly labels formula as finite-checked. |
| Beta formula / limit | PASS | `beta = f^2 + 2*sum_{k=1}^{m-1} f^{4k} + 2*f^{4m-1} + (2m-1)*f^{4m} -> f^2 + 2*f^4/(1-f^4) = 0.0945034520953945... < 0.40`; local recomputation confirms `m=5` difference `~1.75e-10 < 2e-10` and double-precision equality for `m>=10`; verifier checks formula and bound. |
| `Phi` boundary values | PASS | Verifier confirms `U_24(192)=0.39787735586995354 <= 0.40`, `U_24(196)=0.4044743454859817 > 0.40`, `U_24(200)=0.4110713351020099 > 0.40`; matches imported full-profile-polar boundary. |
| D=4-only / exhaustive scan claim | PASS | Verifier exhaustively scans all different-letter swaps of `B_m` for `m=5,10,20,30,49` and of `g_m` for `m=10,20,49`; confirms `(2,4)` swaps occur only with `D=4` realizations and max beta equals boundary value. Note correctly scopes this as finite observation, not a general proof. |
| Verifier integrity / mutation | PASS | Stdlib-only deterministic verifier; `--mutate` supported and fails (mutates beta-limit constant). Scan uses the standard local transposition-distance formula; spot-checked algebraically. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` passed. |

## Repairs

- **R-01 (minor prose, not applied):** §1 says "By the same boundary count,
  `mm(rot_{L-1}(B_m),S^B_m)=4` (the symmetric `T|A` boundary)". The value is
  correct and verifier-checked, but the parenthetical explanation is
  imprecise (the -1-shift mismatch set is not just the `T|A` boundary).
  Suggested wording: "by the symmetric `-1`-shift calculation (verified)".

- **R-02 (minor wording, not applied):** §1 states "`B_m` is balanced and
  primitive" as a general sentence, while primitivity is only checked for
  representative `m` (and the note's epistemic class is finite-checked).
  The claim is plausible/easy to prove generally, but as written it slightly
  overstates what is proved. Suggested wording: "balanced by construction and
  primitive for the checked `m` (verifier)".

- **R-03 (minor caveat placement, not applied):** §4 lists no closure of
  BAL-BL-SEP/O1/O2/O3 but does not explicitly mention `L_cp` /
  residual-membership. The recommended next packet does mention
  `O1/`L_cp``. Add an explicit `O1/L_cp` caveat in §4 for auditability.

No mathematical repair required.

## Verdict

**PASS with minor repairs (R-01..R-03).**

The audited note makes a bounded, correctly scoped claim: an explicit second
balanced `(2,4)` family at the first `Phi`-uncertified range, with a
finite-checked profile formula and finite D=4-only swap-scan observation.
The verifier supports the stated finite claims; the mutation check fails as
expected; no closure/milestone/general-lower-bound claim is made; scope lock
`epsilon=1/20` is respected.

## Ledger

- **Question:** Independently audit `research/506-s51-bl-balanced-24-family2-20261229` commit `b9defb70191c6ec984545d133f9fb4f5901c0202` (balanced `(2,4)` block-base boundary-swap family note + verifier).
- **Result:** Audit PASS with minor repairs. The finite-checked construction/profile/beta/bounded-scan claims are supported by the verifier and local recomputation; no non-`SEP*` witness or closure claim is made.
- **Epistemic class:** audit of a finite-checked construction/family note + deterministic verifier run + local arithmetic recomputation. Not Lean-checked.
- **Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon=1/20`; `B=L`, balanced equal-composition primitive singleton own-length `L`-spectrum fibre truths; imported `Phi`/balanced-floor facts as cited by the target note.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_24_family2.py` -> `TOTAL=8518 / FAILS=0 / OK`; `python3 -I docs/research/verify_506_bl_balanced_24_family2.py --mutate` -> expected mutation failure (exit 1); `python3 scripts/check-research-docs.py` -> pass; direct algebraic checks for D(B_m,1)=4, delta=1 distance formula, profile sum, beta formula/limit.
- **Failed approaches:** None needed; no mathematical repair identified. Minor prose/caveat-placement issues recorded as R-01..R-03.
- **Recommended next packet:** apply R-01..R-03 as prose-only clarifications if the note is touched again; otherwise proceed with the note's recommended D=5/6 or non-block-base balanced `(2,4)` search / structural proof packets, keeping O1/`L_cp` and non-closure explicit.
- **Branch:** `research/506-s51-bl-balanced-24-family2-audit-20261229`
- **Commit:** (this commit)
