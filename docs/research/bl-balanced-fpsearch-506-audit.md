# Audit: `B = L` balanced FP-remaining finite witness search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51, 2026-12-29,
branch `research/506-s51-bl-balanced-fpsearch-audit-20261229`, based on target
commit `6f51410b7b36d48b00e017618f9ac6a72183a1f8` on
`research/506-s51-bl-balanced-fpsearch-20261229` (itself based on
`origin/optimal-noisy`, commit `d3e4c262`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2,
exactly `epsilon=1/20`).

## 0. Target and setup

Audited target (fetched and verified):

- `6f51410b7b36d48b00e017618f9ac6a72183a1f8`
  `Add B=L balanced FP-remaining finite witness search (506)`
- files: `docs/research/bl-balanced-fpsearch-506.md`,
  `docs/research/verify_506_bl_balanced_fpsearch.py`

Setup performed: `git fetch origin research/506-s51-bl-balanced-fpsearch-20261229`;
verified FETCH_HEAD = `6f51410b7b36d48b00e017618f9ac6a72183a1f8`; created audit
branch `research/506-s51-bl-balanced-fpsearch-audit-20261229` on that commit.
No other branches edited; no GitHub posts.

## 1. Checks run

| Check | Command | Result |
|---|---|---:|
| Verifier | `python3 -I docs/research/verify_506_bl_balanced_fpsearch.py` | `OK (165 checks)` |
| Mutation | `python3 -I docs/research/verify_506_bl_balanced_fpsearch.py --mutate` | `MUTATION FAIL (22 failures)`, exit 1 |
| Research-doc integrity | `python3 scripts/check-research-docs.py` | passed |

Independent witness spot-check (stdlib, separate from verifier): the pinned
`L=156`, `m=39`, `S="CGTA"+("TGCA")^38`, `g=swap(S,0,4)` pair is balanced,
primitive, non-rotation, has sorted profile prefix `(2,2)`, profile sum
`3*L^2/4 = 18252`, `D_g(4)=4`, and
`beta = sum_r f^{e_r} = 0.40653232439424564 > 0.40` (`f=(sqrt(57)+1)/30`).
Matches the note.

## 2. Checklist

- **Witness claim ((2,2), L=156, beta>0.40): PASS.** Independently recomputed;
  values match note/verifier (`beta=0.40653232439424564`, `D_g(4)=4`,
  `e1=e2=2`, balanced/primitive/non-rotation, sum `3L^2/4`).
- **Searched ranges/seeds reported honestly: PASS with repairs.** Code ranges
  match the note's stated ranges/seeds: `(2,2)` exhaustive `L=8,12` and sampled
  `L=16,20,24` (1200/800/400, seeds 5062201-5062203); `(2,3)` exhaustive
  `L=8,12` and sampled `L=16,20,24,60,80` (800/500/300/120/80, seeds
  5062301-5062305); `(3,3)` exhaustive `L=8,12` and sampled `L=16,20,24,80`
  (600/400/250/60, seeds 5063301-5063304); `(2,4)` exhaustive `L=8,12` and
  sampled `L=16,20,24,200` (600/400/250/40, seeds 5062401-5062404). Exhaustive
  means full canonical balanced primitive `g` class lists (312 for `L=8`,
  30798 for `L=12`) with all shifts `delta` and all D-construction
  assignments; this is not claimed beyond those class lists / stated sampled
  ranges. The note explicitly marks sampled ranges as sampled and notes the
  `L=20,24` zero-candidate sampling limitation.
- **No false exhaustiveness beyond stated ranges: PASS.** The note states
  "exhaustive where feasible..." and "sampled with explicit ranges/seeds
  otherwise"; sampled cases are labelled sampled and absence is qualified as
  weak evidence only.
- **No nonexistence/closure claim: PASS.** The note repeatedly states "No
  nonexistence claim beyond checked ranges", "does not decide O1 / BAL-BL-SEP
  / C-e2, and does not close milestone 2", "does not give a general lower
  bound".
- **Scope lock epsilon=1/20: PASS.** Header and scope line state exactly
  `epsilon=1/20`; script header states the same; no other noise rates are
  considered.

## 3. Additional audit observations

- **D-construction completeness (for the stated constraint):** for fixed
  `g,b=rot_delta(g), D=|T|`, the partition identities `p+qg+qb_t=D`,
  `k+p+qg=e1`, `k+p+qb_t=e2` are necessary and sufficient for `mm(S,g)=e1`,
  `mm(S,rot_delta g)=e2` under the construction's variable choices; the
  enumerator covers all partitions/assignments (cartesian product over T
  partitions and outside/p-position letter choices). The search then filters by
  actual sorted profile prefix `(e1,e2)`, balanced/primitive/non-rotation, so
  it does not over-claim a witness from the construction alone. This supports
  the "exhaustive over checked canonical class lists" reading for L=8,12.
- **Mutation strength:** `--mutate` only flips the SEP threshold to 0.0 (making
  every found pair a "non-SEP*" witness). It confirms the threshold gate is
  live but does not mutate algebraic/profile logic. Adequate for this finite
  witness-search note; not a proof of verifier completeness.
- **FP-remaining summary:** the note imports the FP-remaining candidate-set
  boundaries from `bl-balanced-fullprofile-polar-506.md` (not reproved here).
  The script includes boundary sanity checks consistent with that summary
  (e.g. `(2,4)` certified at `L=192`, uncertified at `L=196/200`); the note's
  "such as `(2,4)` (`L>=200`)" is a loose but non-false example, not an exact
  boundary claim.

## 4. Repairs

- **R-001 (applied):** corrected a pair-count transcription in
  `docs/research/bl-balanced-fpsearch-506.md` for `(2,3)`, `L=8` exhaustive:
  `72 (D=4) + 96 (D=5)` -> `96 (D=4) + 96 (D=5)`, matching the verifier
  output and the actual exhaustive D-construction result.
- **R-002 (applied):** corrected the script header comment in
  `docs/research/verify_506_bl_balanced_fpsearch.py` to remove a stale `64`
  from the `(2,3)` sampled-range summary (`L=16,20,24,60,64,80` ->
  `L=16,20,24,60,80`), matching the code and the note.

No semantic/math claim changed; no witness/nonexistence/closure claim changed.

## 5. Verdict

**PASS with repairs (R-001, R-002).**

The pinned `(2,2), L=156, beta=0.40653232439424564 > 0.40` witness is
independently confirmed. The reported exhaustive/sampled ranges and seeds match
the code. No false exhaustiveness beyond stated ranges, no nonexistence/closure
claim, and scope lock (`epsilon=1/20`, milestone 2) is explicit. The two small
reporting inconsistencies were repaired.

## 6. Ledger

- **Question:** Is the target fpsearch note/verifier an honest finite
  witness-search record for the stated FP-remaining balanced `(2,2),(2,3),
  (3,3),(2,4)` candidates at exactly `epsilon=1/20`?
- **Result:** Yes, with two small reporting repairs. Pinned `(2,2)` `L=156`
  witness confirmed (`beta=0.40653232439424564`); no `(2,3),(3,3),(2,4)`
  non-`SEP*` witness in the checked ranges; no nonexistence/closure claim.
- **Epistemic class:** finite computation / explicit witness check + sampled
  search audit (not Lean-checked; not a proof).
- **Assumptions:** scope lock in `joint-input-linear-goal-506.md`; exactly
  `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
  non-rotation pairs; FP-remaining/orbit constraints as imported from cited
  notes.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_fpsearch.py`
  -> `OK (165 checks)`; `--mutate` -> `MUTATION FAIL (22 failures)`, exit 1;
  `python3 scripts/check-research-docs.py` passed; independent manual
  recomputation of the `L=156` witness.
- **Failed approaches:** none (audit packet). Mutation only flips threshold.
- **Recommended next packet:** targeted constructive search for `(2,3)` /
  `(3,3)` / `(2,4)` families at first FP-uncertified lengths (`L>=60,80,196/200`
  respectively) using the D-construction parametrization with periodic balanced
  structure, or a structural obstruction proof; do not claim closure.
- **Branch:** `research/506-s51-bl-balanced-fpsearch-audit-20261229`
- **Commit:** (this commit)
