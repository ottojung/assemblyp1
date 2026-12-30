# Audit: `bl-balanced-23-d5-direct-506.md` / `verify_506_bl_balanced_23_d5_direct.py`

Audit target commit: `761087f6b0876a1664828e97e7a0a693f9715409`
(`research/506-s51-bl-balanced-23-d5-direct-20261229`).
Audit branch: `research/506-s51-bl-balanced-23-d5-direct-audit-20261229`
(based on the target commit). Auditor: Iceman (OpenCode), 2026-12-30.

Scope lock (read before audit): `docs/research/joint-input-linear-goal-506.md`
(issue #506, milestone 2 only, exactly `epsilon=1/20`, primitive circular
singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`,
`0<delta<=1/8`, worst-case word-RAM `O(nL)`). No other noise rates, no closure
claim, no general lower bound.

## Files audited

- `docs/research/bl-balanced-23-d5-direct-506.md`
- `docs/research/verify_506_bl_balanced_23_d5_direct.py`

## Commands run

- `git fetch origin research/506-s51-bl-balanced-23-d5-direct-20261229` (fetched
  `761087f6...`, matches requested commit).
- `python3 -I docs/research/verify_506_bl_balanced_23_d5_direct.py`
  -> `OK (960 checks)`, exit 0. Reported:
  `C: (20,3)/(15,4)/(12,5)/(10,6) constructed=0 bal_prim=0 struct005=0 cand_23=0 nonsep=0`;
  `D: L=60 random g_tested=4000 D5_hits=0 struct005=0 cand_23=0 nonsep=0`;
  `E: L=72 random g_tested=2000 D5_hits=0 struct005=0 cand_23=0 nonsep=0`;
  `G: L=60 delta=6 constructed=0 ...; L=60 delta=5 constructed=120 bal_prim=120 struct005=120 cand_23=120 nonsep=0`.
- `python3 -I docs/research/verify_506_bl_balanced_23_d5_direct.py --mutate`
  -> `FAIL: mutated sentinel (forced failure)`, exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Checklist

| Item | Result | Notes |
|---|---|---|
| Target commit verified | PASS | Fetched branch tip is `761087f6b0876a1664828e97e7a0a693f9715409`. |
| Scope lock epsilon=1/20 | PASS | Stated in title/status/ledger and in scope-lock reference; verifier uses f=(sqrt(57)+1)/30 for epsilon=1/20. No other noise rates. |
| No closure claim | PASS | Status/section 4/ledger explicitly say "no nonexistence/closure claim", "No ... milestone-2 closure claim", "not a nonexistence claim". |
| O1/L_cp caveat | PASS | Section 4 states "A found witness would still require O1/`L_cp` and residual-menu obligations before any residual-membership claim" and "No O1 / residual-menu / milestone-2 closure claim". |
| D=5 (0,0,5) characterization | PASS | Algebra is correct: for a 2-swap at {p,q} subset C (|C|=5, D_g(delta)=5), e_0=2 and e_delta = 3 + [g[(p+delta)%L]!=g[q]] + [g[(q+delta)%L]!=g[p]], so (0,0,5) cross-match iff both bracketed terms are 0 iff disjoint M1,M2 and e_delta=3. Verifier confirms by formula check (F) and structure_from_pair on hits. Independent check of the concrete example matches (C=[0,15,25,40,55], cross match, profile [2,3,6,7,10,11,...], beta ~0.1050666). |
| delta=4,d=4 D=5 obstruction | PASS | (5) partition: 3 constant cycles of length 15 force remainder [0,0,0,15] or negative (64 assignments checked exhaustively by verifier) so 4th cycle constant, contradiction. (3,2) partition: 2 constant cycles consume two letters completely (balanced 15 each), leaving only 2 letters for both nonconstant cycles; a 3-change cycle needs 3 distinct boundary letters (v1!=v2!=v3!=v1), impossible on 2 letters. Verifier sanity-checks the 3-distinct-boundary-letter lemma exhaustively for m'=3,4,5,6 (929 B-checks total). General argument is sound. |
| Search/claim consistency | PASS | Small-m (m=3,4,5,6) exhaustive-over-cycle-lists construction: 0 realizations (verifier C). Sampled larger-m: delta=6 (d=6,m=10) 0 constructed; delta=5 (d=5,m=12) 120 constructed/bal_prim/struct005/cand_23, all SEP* beta ~0.105067, 0 non-SEP* (verifier G). Random any-delta D=5: L=60 4000 g's / 0 D5 hits; L=72 2000 g's / 0 D5 hits (D,E). Numbers match note. |
| No false-negative in candidate selection | PASS | Candidates are selected by the exact cross-match condition on g,S positions (not by the buggy e_delta stat), then actual profile/beta/structure are computed from the concrete S. A true (0,0,5) cross-match cannot be missed by this condition. |
| No overclaim | PASS | No Lean claim, no general lower bound, no nonexistence claim, no exhaustive all-delta coverage claim, no (3,3)/C-e2/BAL-BL-SEP/O1/residual-menu closure claim, no other noise rates. |
| Mutate guard | PASS (weak) | `--mutate` exits 1 via sentinel; this is a guard, not a logic-mutation test. Acceptable as "supported" but not strong. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` passes. |

## Repairs

No code/note repairs applied in this audit (audit note only). Recommended
non-blocking repairs:

- **R1 (verifier bug, non-semantic).** In `try_005_candidates`,
  `edelta = 2 + ...` should be `3 + ...` per the stated formula and the
  adjacent comment (`e_delta = 3 + [g[(p+delta)%L] != g[q]] + [g[(q+delta)%L] != g[p]]`).
  The miscomputed `edelta` is used only for unused `e2/e3/e4` stats; candidate
  selection uses the exact cross-match condition and actual profile/structure,
  so the reported witness/candidate counts and PASS result are unaffected.
- **R2 (note clarity).** Section 0 imports "D_w(h)=4 balanced decomposition is
  (4) or (2,2)" as 23struct context, but this D=5 note's own obstruction uses
  D=5 partitions (5),(3,2). Add "(D=5 partitions are (5),(3,2) by the same
  argument)" or a short clarifying phrase to avoid a copy-paste misread.
- **R3 (verifier strength, optional).** `check_C`/`check_G` print constructed
  counts but do not assert the note's key deterministic numbers (e.g. delta=5
  gives 120/120/120/120/0). Since the generator is deterministic, asserting
  these would make the verifier pin the reported evidence more tightly.
- **R4 (cleanup, optional).** Remove unused `all_cycle_seqs_with_changes_tiny_check = None`
  dead variable in `check_B_delta4_impossible`.

## Verdict

**PASS with repairs (non-blocking).**

The reported computations reproduce (`OK (960 checks)`, mutate exit 1, research
docs check pass). The (0,0,5) characterization and delta=4 D=5 obstruction are
mathematically sound; the search logic selects candidates by the correct
cross-match condition and confirms actual profile/beta/structure. No semantic
error found that would invalidate the "no non-SEP* witness in range" result.
R1 is a real but non-semantic verifier stats bug; R2-R4 are clarity/strength
improvements.

## Ledger

- Question: Independent audit of commit `761087f6b0876a1664828e97e7a0a693f9715409` (balanced (2,3) direct D=5 (0,0,5) search note/verifier).
- Result: PASS with non-blocking repairs R1-R4. No semantic error found; no witness-in-range / non-SEP* claim invalidated.
- Epistemic class: audit (reproduced finite computation + source/logic inspection). Not a proof of nonexistence; not Lean-checked.
- Assumptions: scope lock in `docs/research/joint-input-linear-goal-506.md`; imported 23struct/D4-direct/23l60 facts as cited; epsilon=1/20; balanced equal-composition primitive pairs.
- Evidence: `python3 -I docs/research/verify_506_bl_balanced_23_d5_direct.py` -> `OK (960 checks)`; `--mutate` exit 1; `python3 scripts/check-research-docs.py` pass; independent concrete-example check (g, C, cross-match, profile, beta); pattern-breakdown check (delta=5 L=60: pattern5 gives 120 bal_prim, pattern32 gives 0).
- Failed approaches: none (audit only; no new search/proof attempted).
- Recommended next packet: fix R1 (edelta formula) and optionally pin R3 counts in verifier; then proceed per note recommendation (widen D=5 direct search to other L=60 deltas / exhaustive larger-m, or attempt algebraic obstruction for (0,0,5) cross-match under full-profile/balanced constraints).
- Branch: `research/506-s51-bl-balanced-23-d5-direct-audit-20261229`
- Commit: (this audit commit)
