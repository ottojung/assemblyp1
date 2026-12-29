# Independent audit: g0=2 near-twin candidate repair (506)

Status: independent audit note (not Lean-checked). Session 51, 2026-12-29.
Audited target: `origin/research/506-s51-bl-neartwin-g02-candidate-repair-20261229` @ `c23aebef595b9f266d8265546b1ff640dd2370f1` (target branch / commit as supplied).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, `B > L`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator gets
neither `h` nor `B`; no closure claim).

## Files audited

- `docs/research/bl-neartwin-g02-candidate-506.md`
- `docs/research/verify_506_bl_neartwin_g02_candidate.py`

Original audit (repaired): `bl-neartwin-g02-candidate-506-audit.md` (from commit `0a980ee643d8826e8b23a0dfcce0775746e73f4f`, not in this branch's ancestry).

Reference context (read on `origin/optimal-noisy`): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) scope lock and accepted `*-506` notes.

## Checklist

1. **R-001 fixed (beta numeric reporting)?** PASS.
2. **R-002 fixed (mutation hygiene / semantic catch)?** PASS.
3. **No new mathematical errors introduced by the repair?** PASS.
4. **Scope lock preserved (`epsilon=1/20` only, no closure claim)?** PASS.
5. **Verifier run, `--mutate`, and `check-research-docs.py`?** PASS.

## R-001 (beta numeric reporting) — fixed

Original audit R-001: §6/§7 reported `beta_S, beta_g ~ 3.74e8` and used
`3.74e8` in target/B^4 displayed arithmetic, but the stated formula gives
`beta_lb ~ 1.492e9` for this candidate (stronger; no conclusion change).

Repair (c23aebef): §6 now reports
`beta_S, beta_g >= ~1.492e9 > 2.1e7` with the formula
`L/2 - 2L^2/h` (up to negligible `(p-q)^2/h^2` term). Target/B^4 displayed
arithmetic updated consistently: `(1+1.492e9)*1.39e19 = 2.07e28` and
`(1.492e9)*(1/4) = 3.73e8 > Q_B = 2.1e7`.

Independent check (arithmetic): `p-q = 4` for both `S` and `g`;
`beta_lb = (L/2)*(1 - (p-q)^2/h^2) - 2L^2/h`.
With `L=3e9`, `h=B-2=2^41-2`, `2L^2/h = 8.1855e6`, so
`beta_lb(S) ~ 1.5e9 - 8.1855e6 = 1.491814e9` (and `g` is within ~2.7e-6 of
`S`; the `(p-q)^2/h^2` term is ~3.3e-24). The reported `~1.492e9` is correct.
The target product `1.492e9 * 1.39e19 = 2.0739e28` and B^4 ratio
`1.492e9/4 = 3.73e8` are correct. The verifier's `beta lower bound > 3.7e8`
check remains a safe weaker bound consistent with the stronger reported value.

## R-002 (mutation hygiene) — fixed

Original audit R-002: `--mutate` flipped `kappa *= 1.01`, caught only by the
constant-range check `3.162e-9 < kappa < 3.164e-9`; the end-of-function guard
`ratio < 3.15e8` would not catch that mutation, so mutation mode did not
exercise a semantic near-twin/R1 claim.

Repair (c23aebef): `constants()` no longer mutates `kappa` (mutation is
explicitly deferred to the semantic check). Under `--mutate`,
`gamma_lower` is divided by `10^30`, which destroys the A-count R1 lower bound.
This is caught by the semantic assertion
`check("R1 via A-count: Gamma lower > 1.39e19", gamma_lower > 1.39e19)`
(before any constant-range check could mask it). Reproduced:
`python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py --mutate`
-> `MUTATION FAIL`, exit 1.

Minor observation (not a repair): the end-of-function line
`if mutate: check("mutation: kappa ratio shifted", ratio < 3.15e8)` remains in
the verifier but is now unreachable under mutation because the semantic
`gamma_lower` check fails earlier. It is dead code for mutation purposes and
slightly misleading in name, but it does not make `--mutate` pass spuriously
and does not affect the audited claims. No new R-ID required.

## Scope / no-new-errors review

- The diff is limited to the two audited files (note + verifier); no other files
  changed.
- No closure claim added. The note still states "not a residual member; not a
  g0>=2 closure; not Lean-checked" and §7 "What this does not claim" is
  unchanged in meaning.
- Scope lock preserved: exactly `epsilon = 1/20`, same regime/constants.
- The repaired beta is stronger than the old reported value, so no conclusion is
  weakened; target/B^4 violations remain violated by a larger margin.
- Verifier structural/R1/near-twin/menu/small-B checks are unchanged except the
  mutation mechanism; normal run still prints `OK`.

## Verifier reproduction

Commands run in the audited worktree (this audit branch, based on target commit):

- `python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py` -> `OK`
- `python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py --mutate` -> `MUTATION FAIL` (exit 1)
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

## Verdict

**PASS.**

R-001 and R-002 from the original audit (`0a980ee`) are fixed. The beta
reporting now matches the stated formula (~1.492e9) with consistent
target/B^4 arithmetic, and `--mutate` is caught by a semantic R1/gamma
assertion rather than a constant-range check. No new mathematical errors or
scope drift were introduced.

## Ledger

**Question:** Independent audit of
`origin/research/506-s51-bl-neartwin-g02-candidate-repair-20261229` @
`c23aebef595b9f266d8265546b1ff640dd2370f1` (repairs g02-candidate note/verifier
per audit R-001/R-002 from `0a980ee`).

**Result:** PASS. R-001 fixed (beta reported as ~1.492e9, formula/target/B^4
arithmetic consistent; independently recomputed). R-002 fixed (`--mutate`
perturbs `gamma_lower` by 10^-30 and is caught by semantic R1 assertion; no
constant-range catch). No new errors; scope lock/no-closure preserved.

**Epistemic class:** audit (independent arithmetic recheck + verifier
reproduction). Not a Lean proof. Not a residual member. Not a g0>=2 closure.

**Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B>L>=2`; candidate parameters as stated.

**Evidence:** audited commit `c23aebef595b9f266d8265546b1ff640dd2370f1`;
original audit `0a980ee643d8826e8b23a0dfcce0775746e73f4f`;
`python3 -I docs/research/verify_506_bl_neartwin_g02_candidate.py` -> `OK`;
`--mutate` -> `MUTATION FAIL` (exit 1);
`python3 scripts/check-research-docs.py` -> pass; independent Python
recomputation of beta/target/B^4 values.

**Failed approaches:** none (audit packet).

**Recommended next packet:** apply the note's own next packet (larger-B g0>=2
candidate where the A-count lower bound falls below the near-twin threshold, or
a general g0>=2 obstruction in the R2-admissible regime). Optionally delete the
now-dead `mutation: kappa ratio shifted` end-guard in a future hygiene pass (no
claim impact).

**Branch and commit:** `research/506-s51-bl-neartwin-g02-candidate-repair-audit-20261229` @ (this commit).
