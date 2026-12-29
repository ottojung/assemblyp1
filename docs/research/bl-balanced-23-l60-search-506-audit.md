# Audit: `B = L` balanced `(2,3)` L=60 targeted D=4/D=5 search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51,
2026-12-29, branch `research/506-s51-bl-balanced-23-l60-search-audit-20261229`,
based on `origin/research/506-s51-bl-balanced-23-l60-search-20261229` at
`4715429210f0477082cc4dfad5870fa7a4efb63e`. Audited note/script:
[bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md),
[verify_506_bl_balanced_23_l60_search.py](verify_506_bl_balanced_23_l60_search.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon=1/20`).

## Checklist

- **Scope / headline:** `epsilon=1/20` only, `B=L=60`, primitive circular
  singleton own-length `L`-spectrum fibre, balanced equal composition,
  unknown `h>=L`, n iid uniform-start oriented reads of common length `L`.
  No general `epsilon`, no general lower bound, no milestone completion.
  **PASS.**
- **No false exhaustiveness/nonexistence/closure claim:** status says
  "no `(2,3)` candidate / no non-`SEP*` witness in range; not Lean-checked;
  no nonexistence/closure claim". Section 4 lists non-claims (no
  nonexistence for `L=60`, no coverage of all D=4/D=5 realizations, no
  `L>60`/`(3,3)`/C-e2/BAL-BL-SEP/O1/residual-menu/milestone-2 closure, no
  general lower bound, no other noise rates, no Lean). Ledger repeats
  "No witness in range" and "No nonexistence/closure". **PASS.**
- **O1/`L_cp` caveat:** section 4 states "A found witness would still require
  the O1/`L_cp` and residual-menu obligations before any residual-membership
  claim." **PASS.**
- **Verifier run:** `python3 -I docs/research/verify_506_bl_balanced_23_l60_search.py`
  -> `OK (715 checks)`, exit 0. Output:
  `L=60 D4_delta4_g=4032 (2,3)_candidates=0 nonSEP*=0 best_beta=0`;
  `Random/structured g: checked=1212 delta45_hits=132 (2,3)=0 nonSEP*=0 best_beta=0`;
  `Other-delta D=4 constructions: g=403 (2,3)=0 nonSEP*=0 best_beta=0`.
  Matches note claims. **PASS.**
- **Mutation:** `python3 -I docs/research/verify_506_bl_balanced_23_l60_search.py --mutate`
  -> `FAIL (1 failures)` (`[MUT] mutation sentinel: no witness should be claimed as found`),
  exit 1. **PASS.**
- **Research-doc integrity:** `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`. **PASS.**
- **Search ranges/claims (code audit):**
  - D=4 delta=4 construction is canonical run-start-at-0 only, `(2,2)` cycle
    pattern only (`construct_D4_delta4_g`, `run_start_samples=0`). It
    enumerates 6 const-cycle pairs x 2! letter assignments x 2x2 run-letter
    orders x 14x14 run lengths, filtered by balance/primitivity/D_g(4)==4,
    yielding 4032 unique g's. The note states "canonical run starts" and
    section 4 caveats non-exhaustiveness over cycle-run rotations. **PASS.**
  - For each constructed/random/structured g, `search_g_for_23` checks all
    deltas with `D_g(delta) in {4,5}` and all balanced 2-swaps
    (`g[i]!=g[j]`, O(L^3) per g worst case), which is exhaustive over that
    g's deltas and balanced e_0=2 partners. **PASS.**
  - Random/structured range: 1200 random balanced primitive g's
    (`random.Random(5062360)`) + 12 structured bases = 1212, 132 delta45
    hits. **PASS (matches code).**
  - D=5 opportunistic coverage exists (search filters `D in {4,5}`); no
    explicit D=5 construction is used in the search. The unused
    `construct_D5_delta4_g` is dead code (not a correctness issue). **NOTE.**
  - The D=4 delta=4 `(4)` partition (3 constant + 1 four-change cycle) is
    impossible by the same balance argument as D=5 `(5)` (3 constant cycles
    force the 4th constant), so restricting the explicit delta=4 construction
    to `(2,2)` is justified; the note does not state this explicitly but the
    non-exhaustiveness caveat covers it. **NOTE.**
- **D=5 impossibility (delta=4, d=4):** the `(5)` case is exhaustively
  enumerated (96 forced-constant assignments, all `D_g(4)=0`) - correct.
  The `(3,2)` case has a sound general proof in the note (a 3-change cycle
  requires 3 cyclically distinct run values, but balance leaves only a
  2-letter set); the code's parameter enumeration is canonical-run-start
  only (start at 0), not exhaustive over all run starts/rotations. The note
  previously said "exhaustive parameter search" for this case; repaired to
  distinguish the general proof from the canonical-start enumeration.
  **PASS after R-002.**
- **Sanity check claim:** the note's "(2,2) ... 504 found among the first
  500 ..." count was not asserted by the committed verifier and was not
  reproducible as stated (an independent quick check found abundant (2,2)
  hits, e.g. 7360 total (g,delta,swap) hits among the first 500 g's, but the
  note's counting unit was unclear). Repaired to mark as manual/unverified.
  **PASS after R-003.**

## Repairs

- **R-001 (applied, minor factual precision):** section 2 item 3 claimed D=4
  constructions for `delta in {1,2,3,5,6,10,15}` as covered; the script's
  constructor actually yielded only `delta=2 -> 3` and `delta=6 -> 400`
  (total 403), with `delta=1,3,5,10,15` yielding 0 under that constructor
  (and `delta=10,15` structurally unreachable by the current d-2/d-1
  branches). Note updated to report per-delta yields and distinguish
  "attempted" from "yielded".
- **R-002 (applied, wording):** D=5 `(3,2)` "exhaustive parameter search"
  wording in section 1 and section 5 replaced by "canonical-run-start
  parameter enumeration ... consistent with the general run-value/balance
  proof" (the proof is general; the code enumeration is canonical-start).
- **R-003 (applied, wording):** the unverified "(2,2) 504 among first 500"
  sanity-count claim replaced with "manual sanity check during development;
  not asserted by the committed verifier".

No code-semantic repair was needed; verifier output/exit codes unchanged
(`OK (715 checks)`, `--mutate` fails).

## Verdict

**PASS with repairs (R-001..R-003 applied).** The reported no-witness-in-range
result is supported by the committed verifier for the stated ranges. No
nonexistence/closure/O1-L_cp/milestone-completion claim is made.

## Ledger

- **Question:** Independent audit of `4715429` (balanced `(2,3)` L=60
  D=4/D=5 targeted search note/script, #506 M2).
- **Result:** PASS with repairs R-001..R-003. Verifier and mutate behaved as
  claimed; search ranges match code except the note overstated other-delta
  D=4 construction coverage and used "exhaustive" for a canonical-start
  (3,2) enumeration whose general proof is sound. No witness in range; no
  nonexistence/closure claim.
- **Epistemic class:** audit of finite explicit/sampled search + small
  structural check; not Lean-checked.
- **Assumptions:** scope lock (`epsilon=1/20`, `B=L=60`, balanced primitive
  singleton own-length L-spectrum fibre); 23struct D-window/intersection
  formulas; script run with `python3 -I`.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_23_l60_search.py`
  -> `OK (715 checks)`; `--mutate` -> FAIL (1); `python3 scripts/check-research-docs.py`
  -> pass; direct code audit; quick independent (2,2) sanity probe found
  abundant hits.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** if this front continues, make the other-delta
  D=4 constructor report per-delta yield (or constructively cover the listed
  deltas) and/or add a verifier-asserted (2,2) sanity counter; keep any
  extension explicitly "no witness in range".
- **Branch:** `research/506-s51-bl-balanced-23-l60-search-audit-20261229`
- **Commit:** (this commit)
