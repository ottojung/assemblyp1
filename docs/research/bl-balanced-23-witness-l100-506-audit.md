# Audit: `B = L` balanced `(2,3)` L=100 targeted D=4/D=5 witness/non-`SEP*` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).** Session 51, 2026-12-30, branch
`research/506-s51-bl-balanced-23-witness-l100-audit-20261229`, based on
`origin/research/506-s51-bl-balanced-23-witness-l100-20261229` at
`5e3c095d9d81d91ab9d92237c3aec1e3cede44bf`. Audited note/script:
[bl-balanced-23-witness-l100-506.md](bl-balanced-23-witness-l100-506.md),
[verify_506_bl_balanced_23_witness_l100.py](verify_506_bl_balanced_23_witness_l100.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon=1/20`).

## Checklist

- **Scope / headline:** `epsilon=1/20` only, `B=L in {96,100,104}` (targeted
  search at `L=100`, nearby random checks at `L=96,104`), primitive circular
  singleton own-length `L`-spectrum fibre, balanced equal composition, unknown
  `h>=L`, n iid uniform-start oriented reads of common length `L`. No general
  `epsilon`, no general lower bound, no milestone completion. **PASS.**
- **No false exhaustiveness/nonexistence/closure claim:** status says
  "no non-`SEP*` witness in range; not Lean-checked; no nonexistence/closure
  claim". Section 2 states "No non-`SEP*` balanced `(2,3)` witness was found in
  this range" (range-limited). Section 3 lists non-claims (no nonexistence for
  `L=100` or nearby, no exhaustive coverage of all D=4/D=5 realizations, no
  `(3,3)`/C-e2/BAL-BL-SEP/O1/residual-menu/milestone-2 closure, no general
  lower bound, no other noise rates, no Lean). Ledger repeats "No
  nonexistence/closure". **PASS.**
- **O1/`L_cp` caveat:** section 3 states "A found witness would still require
  O1/`L_cp` and residual-menu obligations before any residual-membership claim."
  Also states "no ... O1 / residual-menu / milestone-2 closure claim." **PASS.**
- **Verifier run:** `python3 -I docs/research/verify_506_bl_balanced_23_witness_l100.py`
  -> `OK (88 checks)`, exit 0. Observed output matches note:
  - `L=100 delta=25 m=4 (4)`: realizations=1500, `(2,3)`=6000, nonSEP*=0.
  - `L=100 delta=25 m=4 (2,2)`: realizations=0, `(2,3)`=0, nonSEP*=0.
  - `L=100 delta=25 m=4 (5)`: realizations=0, `(2,3)`=0, nonSEP*=0.
  - `L=100 delta=25 m=4 (3,2)`: realizations=716, `(2,3)`=716, nonSEP*=0.
  - `L=100 delta=20 m=5`: all four patterns 0/512/0/0 realizations,
    0 `(2,3)` candidates, nonSEP*=0.
  - `L=100 delta=10 m=10`: all four patterns 0/35/0/0 realizations,
    0 `(2,3)` candidates, nonSEP*=0.
  - `L=100` random: `g=2000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`.
  - `L=96` random: `g=1000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`.
  - `L=104` random: `g=1000 D4hits=0 D5hits=0 (2,3)=0 nonSEP*=0`.
  **PASS.**
- **Mutation:** `python3 -I docs/research/verify_506_bl_balanced_23_witness_l100.py --mutate`
  -> `FAIL: mutated sentinel (forced failure)`, exit 1. **PASS (sentinel
  mutation supported).**
- **Research-doc integrity:** `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`. **PASS.**
- **Search ranges/claims (code audit):**
  - Construction searches are for `L=100` only, selected deltas
    `delta=25 (d=25,m=4)`, `delta=20 (d=20,m=5)`, `delta=10 (d=10,m=10)`,
    and patterns `(4),(2,2)` for D=4 and `(5),(3,2)` for D=5. This matches
    the note's "selected deltas" / table A. **PASS.**
  - For `m<=6` (`delta=25,m=4` and `delta=20,m=5`) cycle sequences with the
    target change count are enumerated exhaustively by
    `all_cycle_seqs_with_changes`; the overall g-construction is still sampled
    (random constant-cycle assignments, `max_yield` caps, random seed). For
    `m=10` cycle sequences are sampled. The note's "sampled cycle-pattern
    constructions" / "sampled-construction outcomes" is therefore conservative
    and accurate. **PASS.**
  - `search_constructed` filters to balanced+primitive g and dedupes by exact
    string key (not rotation-canonical). It tests every direct D=4/D=5
    hetero 2-swap on `C_delta` via `try_23_candidates_direct` and confirms
    full sorted profile prefix `(2,3)`. "Realizations" in the note correspond
    to these unique balanced-primitive strings tested, not rotation-unique
    classes; this is not claimed otherwise. **PASS (minor ambiguity only).**
  - Random searches (`search_random`) test every delta with
    `D_g(delta) in {4,5}` for each sampled balanced primitive g (2000 for
    `L=100`, 1000 for `L=96`, 1000 for `L=104`, fixed seeds). The reported
    `D4hits/D5hits` are (g,delta) pairs with that D value; zero hits means the
    2-swap (2,3) test was never reached on a D=4/D=5 pair in those samples.
    The note reports this accurately as "no D=4/D=5 hits and no `(2,3)`
    candidates". **PASS.**
  - The D4/D5 candidate test is restricted to 2-swaps on the change set
    `C_delta` with the direct `e_delta` formula / profile-prefix confirmation,
    which matches the note's stated "direct D=4/D=5 realization search"
    framing; the note does not claim this covers non-2-swap realizations.
    **PASS.**
- **Reported examples:** independently reproduced with the verifier's own
  functions/seeds: `delta=25,(4)` D=4 gives a `(1,1,4)` candidate with
  profile prefix `[2,3,3,4,66,66,66,66]`, `beta ~ 0.134114404...`; `delta=25,(3,2)`
  D=5 gives a `(0,0,5)` candidate with profile prefix
  `[2,3,5,6,60,60,60,60,...]` (first 10 `[2,3,5,6,60,60,60,60,60,60]`),
  `beta ~ 0.106785560...`. Both match the note. **PASS.**
- **Scope-lock details:** note keeps `epsilon=1/20`, `B=L`, balanced primitive
  singleton own-length L-spectrum fibre, unknown `h>=L`, and does not claim
  other noise rates / heterogeneous lengths / fixed-L-only extension /
  general lower bounds. **PASS.**

## Notes (non-repair)

- The verifier's `--mutate` is a sentinel failure (not a property mutation);
  acceptable as a supported mutation hook but weaker than a semantic mutation.
- The verifier confirms non-`SEP*` and structural/range properties but does not
  hard-assert the exact realization/candidate counts reported in the note; the
  counts were reproduced by running the deterministic script.
- `verify_506_bl_balanced_23_witness_l100.py` contains a dead unused `main()`
  after the actual `if __name__ == '__main__'` block; no semantic effect.
- `search_constructed` dedupes by exact g string only; not a claim in the note.

## Repairs

None.

## Verdict

**PASS.** The reported no-witness-in-range result is supported by the committed
deterministic verifier for the stated ranges. No nonexistence/closure/O1-L_cp/
milestone-completion claim is made. Scope lock (`epsilon=1/20`, milestone 2) is
respected.

## Ledger

- **Question:** Independent audit of `5e3c095d9d81d91ab9d92237c3aec1e3cede44bf`
  (balanced `(2,3)` L=100 D=4/D=5 targeted witness/non-`SEP*` search note/script,
  #506 M2).
- **Result:** PASS (no repairs). Verifier and mutate behaved as claimed; search
  ranges/claims match code/output; reported D4/D5 example prefixes/betas
  reproduced; no witness in range; no nonexistence/closure claim.
- **Epistemic class:** audit of finite explicit/sampled search; not Lean-checked.
- **Assumptions:** scope lock (`epsilon=1/20`, `B=L in {96,100,104}`, balanced
  primitive singleton own-length L-spectrum fibre, unknown `h>=L`); 23struct
  D-window/intersection formulas; D4/D5 direct e-delta formulas; script run
  with `python3 -I`.
- **Evidence:** `python3 -I docs/research/verify_506_bl_balanced_23_witness_l100.py`
  -> `OK (88 checks)`; `--mutate` -> `FAIL: mutated sentinel (forced failure)`
  (exit 1); `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`; direct code audit;
  independent reproduction of reported D4/D5 example profiles/betas.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** per note: widen direct D=4/D=5 construction
  coverage at `L=100` to other deltas (`d=1,2,4,5`) and/or attempt an algebraic
  obstruction for `(1,1,4)`/`(0,0,5)` cross-match under full-profile /
  balanced-composition constraints.
- **Branch:** `research/506-s51-bl-balanced-23-witness-l100-audit-20261229`
- **Commit:** (this commit)
