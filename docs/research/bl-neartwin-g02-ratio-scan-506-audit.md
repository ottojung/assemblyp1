# Audit: `bl-neartwin-g02-ratio-scan-506.md` / `verify_506_bl_neartwin_g02_ratio_scan.py`

Audit of commit `c091ec9d21413e8db079284ffec3a9ccbb61db0f`
(`research/506-s51-bl-neartwin-g02-ratio-scan-20261229`), performed on audit
branch `research/506-s51-bl-neartwin-g02-ratio-scan-audit-20261229` based on
that commit.

Scope lock (from [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `epsilon = 1/20`, primitive circular singleton own-length L-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates. No
closure/lower-bound/milestone-completion claim unless proved.

## Checklist

- [x] **Setup verified.** `git fetch` obtained
  `c091ec9d21413e8db079284ffec3a9ccbb61db0f`; audit branch created from
  `FETCH_HEAD`.
- [x] **Verifier runs.** `python3 -I docs/research/verify_506_bl_neartwin_g02_ratio_scan.py`
  prints the full/A-count tables and `OK`.
- [x] **Mutation check runs.** `python3 -I docs/research/verify_506_bl_neartwin_g02_ratio_scan.py --mutate`
  prints `MUTATION FAIL` and exits 1 (mutates a D-formula coefficient identity).
- [x] **Research-docs check passes.** `python3 scripts/check-research-docs.py`
  reports `research documentation integrity checks passed`.
- [x] **Scope/claim discipline.** Note states "no large-L theorem; no closure
  claim", "No proof or refutation of the near-twin inequality...", "No closure
  of the `B>L` residual, no closure of milestone 2, no general lower bound. No
  other noise rate. No Lean-checked statement." Epistemic class is "exact
  finite computation..." only. No closure/near-twin certificate claim.
- [x] **Scope lock epsilon=1/20.** Note fixes `epsilon = 1/20`,
  `lambda=14/15`, `K = lambda I + (1-lambda) Pi` (57/60 identity, 1/60
  otherwise) and uses only this channel. No other noise rate appears.
- [x] **Constants reproduced.** `C = 3 x 10^14`, `v5=45472/855`,
  `c_B = ln 2/(684*v5)`, `kappa = 18.08/(C*c_B) ~ 3.163e-9`,
  `kappa/4 ~ 7.907e-10` match the scope-lock constants; verifier asserts the
  numeric ranges.
- [x] **Family structure reproduced.** For the stated two-block family
  (`p=B/2+1, q=B/2-3, h=B-2; p'=B/2-1, q'=B/2-5, h'=B-6; B` multiple of 4,
  `B/2-5 >= L`): `gcd(h,h')=2`, `h-h'=4`, `p-p'=q-q'=2`, `prod=h*h'=2*lcm`,
  coprime block counts, and D-coefficient identities
  `num_A=4L-12`, `num_C=4L+4`, `num_M=-4`, sum zero. Independently spot-checked
  for `L in {3,4,5,8,20,100}`.
- [x] **Clean D_B formula/value reproduced.** Independent Decimal computation
  for `L=3,B=16` gives `D_B(clean)=0.015675508489...` (matches 1.567551e-02)
  and TV `4/35=0.1142857...`, consistent with the note's formula.
- [x] **Full noisy / A-count computation reproduced (independent).** Independent
  transparent Fraction enumeration for `L=3,B=16` (per-position 57/60/1/60
  channel, all 4^3 outputs, A-count projection) gives
  `D_B(full)=0.013408168639...` (ratio 0.8553578), `D_B(A-count)=0.012577056412...`
  (ratio 0.8023380), matching the note/script to reported precision.
- [x] **Table consistency.** Note tables match verifier output (rounded):
  full-scan rows `L=3..9` and larger-`B` rows `(4,40),(6,48),(8,56)`; A-count
  smallest-`B` rows through `L=120,B=252`; larger-`B` rows
  `(10,128),(10,400),(20,208),(20,800),(40,368),(40,1600),(80,688),(80,3200)`.
- [x] **Ratio/threshold claims.** Full ratio range `0.799086..0.901617` on
  scanned full cases (`L<=9` plus the three larger-`B` cases) matches output.
  Minimum A-count ratio `0.500244` at `(L,B)=(120,252)` is
  `6.326e8 * kappa/4` (note states `6.33 x 10^8`), far above `kappa/4`.
- [x] **Data-processing direction.** A-count is a deterministic projection of
  the read output, so `D_B(A-count) <= D_B(full)`; noisy read law is a channel
  of clean, so `D_B(full noisy) <= D_B(clean)`. The script asserts both on all
  full cases. The note states this as rationale (not a Lean proof) and the
  epistemic class remains finite computation.
- [x] **Small-B/larger-B scan coverage as stated.** `B_min(L)=smallest multiple
  of 4 >= 2L+10` matches the family constraint `B/2-5 >= L`. Script covers the
  stated full and A-count cases.
- [x] **No hidden scope expansion.** Only docs/research note + verifier added;
  no Lean/model/goal changes.

## Repairs

None required.

- `R-000` (not issued, informational): the note ledger line `Commit: (this commit)`
  is a placeholder. This is cosmetic and not a mathematical/claim issue; the
  actual commit is identified by git history.

## Verdict

**PASS.**

The verifier runs and its mutation check fails as expected. The audited
computations I independently reproduced (constants, family coefficients, clean
`D_B`, one full noisy `4^L` case, and its A-count projection) match the
note/script. Table values and the `6.33e8 * kappa/4` margin claim match the
script output. The note keeps scope discipline: exact `epsilon=1/20` only, no
large-`L` constant-factor theorem, no near-twin decision/certificate, no `B>L`
residual closure, no milestone-2 closure, no general lower bound, no Lean claim.

## Ledger

- Question: Independent audit of commit `c091ec9d21413e8db079284ffec3a9ccbb61db0f`
  (g0=2 two-block ratio scan note + verifier).
- Result: PASS. Verifier `OK`, mutation `MUTATION FAIL` (exit 1),
  `scripts/check-research-docs.py` passes. Independent Fraction/Decimal checks
  reproduce representative clean/full/A-count values and family coefficients;
  note tables/claims match output.
- Epistemic class: audit of exact finite computation / verifier-backed note.
  No new mathematical claim; no closure claim.
- Assumptions: scope lock `epsilon=1/20` only; family/notation as in the audited
  note; standard data-processing rationale for Bhattacharyya distance (script
  confirms ordering on scanned full cases).
- Evidence: `python3 -I docs/research/verify_506_bl_neartwin_g02_ratio_scan.py`
  (`OK`); `--mutate` -> `MUTATION FAIL` exit 1;
  `python3 scripts/check-research-docs.py` pass; independent Python
  Fraction/Decimal reproduction for `L=3,B=16` and coefficient identities.
- Failed approaches: none needed.
- Recommended next packet: only if mathematically justified within #506
  milestone 2 scope, attempt a channel-aware projection/tensor-eigenbasis lower
  bound for `D_B(q_S,q_g)/D_B(p_S,p_g)` on this family (or a tighter lower
  bound than A-count) with an explicit constant; no closure claim.
- Branch: `research/506-s51-bl-neartwin-g02-ratio-scan-audit-20261229`
- Commit: (this audit commit)
