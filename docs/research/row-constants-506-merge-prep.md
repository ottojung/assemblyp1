# Merge prep: row-constants-506 repair (row 29, proof hygiene, #506 M2)

**Packet:** merge-prep for row29const repair branch (#506, HANDOVER priority 5 / proof hygiene).  
**Date:** 2026-12-26  
**Merge-prep branch:** `research/506-s51-row29constmergeprep-20261226`  
**Base:** current `origin/optimal-noisy` at `c134a5a55d01899056007fed7bb45468158de602`.

**Scope lock (unchanged, #506 milestone 2):** exactly `epsilon = 1/20`
symmetric substitution, primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`. No other noise
rates, no general lower bound, no milestone completion claimed.

## What this branch contains

This clean merge-prep branch is based on current `origin/optimal-noisy`
(`c134a5a5`) and carries, with no math changes, the repaired row-constants
note+verifier plus the repair audit note (PASS):

- `docs/research/row-constants-506.md` — explicit constants for the
  session-44/45/46 rows and the Lemma M guard (row 29, proof hygiene). Source:
  `origin/research/506-s51-row29constrepair-20261226` tip `92dd7a621f751287aecbb68a62ef28ccb28a450d`
  (contains `87d92331` + repair `92dd7a62`).
- `docs/research/verify_506_row_constants.py` — finite verifier for the note
  (same source commit).
- `docs/research/row-constants-506-repair-audit.md` — independent repair audit
  verdict PASS (no math regression; minor repairs from original audit
  addressed). Source: `origin/research/506-s51-row29constrepairaudit-20261226`
  tip `1c5396846ba530927a7fa06e5b85c87928205207`.
- `docs/research/row-constants-506-audit.md` — original audit (PASS with minor
  repairs), carried for completeness because the repair audit references it.
  Source: `91b38c2c` (git history).

This merge-prep does not alter any carried file's mathematical content.

## Merge-prep confirmation

Commands (run in this worktree, no Lean build):

```sh
python3 -I docs/research/verify_506_row_constants.py
python3 -I docs/research/verify_506_row_constants.py --mutate
python3 scripts/check-research-docs.py
```

Observed:

- `OK: 768168 checks passed (A separated  B bounded-ambiguity  C markers  D K_M/Lemma-M  E sanity)`
- `MUTATION OK: 5/5 mutations detected` (exit 1 as designed)
- `research documentation integrity checks passed`

## Verdict

**PASS (merge-ready).** Clean branch on current `origin/optimal-noisy` carrying
the repaired row-constants note/verifier and the PASS repair audit note; no
math changes; verifier and research-doc checks pass.
