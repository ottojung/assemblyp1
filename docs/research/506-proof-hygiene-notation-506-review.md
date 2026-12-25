# Independent audit: 506-proof-hygiene-notation-506.md (#506, M2)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-proofhygiene3-20261225` at `1e8d0e5a38a5794b0931d3bea044324a465ca1bf` — `docs/research/506-proof-hygiene-notation-506.md` and `docs/research/verify_506_proof_hygiene_notation.py`.
**Audit branch:** `research/506-s51-proofhygiene3audit-20261225` (based on target; merged `origin/optimal-noisy` at `0430904318eeb61831bcbb188b549a8f677a5f6a` cleanly).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). No closure/milestone-2 claim audited as proved.

## Files reviewed

- `docs/research/506-proof-hygiene-notation-506.md` (target)
- `docs/research/verify_506_proof_hygiene_notation.py` (target)
- Cross-linked notes on the merged branch: `506-proof-hygiene-meters-506.md`, `list-completeness-map-v2-506.md`, `spread-obstruction-506.md`, `bal-meter-506.md`, `two-meter-506.md`, `band-two-block-506.md`, `three-block-o3-506.md`, `medium-and-dominant-runs-506.md`.

## Verifier rerun (independent)

Commands run in this worktree (`python3 -I`, from repository root):

| Command | Result |
| --- | --- |
| `python3 docs/research/verify_506_proof_hygiene_notation.py` | `OK: 506 proof-hygiene notation cross-links/notation factual checks passed` (exit 0) |
| `python3 docs/research/verify_506_proof_hygiene_notation.py --mutate` | `MUTATION DETECTED: removed unified-notation heading caught` (exit 0 as coded) |
| `python3 scripts/check-research-docs.py` | `research documentation integrity checks passed` (exit 0) |

## Item (1): notation observations accurate

Most observations were confirmed against the cited notes:

- `D_v` in `two-meter-506.md` (winding-invariant integer; `D_v != 0` usable signal).
- `D_end`, `D_S`, `D_full`, `D(H)` in `band-two-block-506.md` (span/test families).
- `D(S)`, `D(S,s)` in `list-completeness-map-v2-506.md` (Hamming self-distance).
- `C` as family/tournament constant in map-v2 vs flow total `C := H_{nc} + sum ...` in `two-meter-506.md` / `medium-and-dominant-runs-506.md`.
- `S` (truth) vs `S_{v,s}` (weighted window sum) in `two-meter-506.md`.
- `R1`,`R2` spacer strings in the TWO witness vs `R0..R4` regimes/clauses.
- "branch `m`"/"branch `s`" in `two-meter-506.md` and `medium-and-dominant-runs-506.md` vs `XREP-RMs`/`XREP-RMm` in map-v2.
- `O3` witness vs "O3-type" local class vs map-v2 `O2`/`O3` labels.
- BAL witness vs BAL obstruction vs "pair meter (Lemma PM)".

Two inaccuracies were found and repaired in place:

- **R-PH3-1.** The D-family table and the `medium-and-dominant-runs-506.md` cross-link row listed a symbol `D_b` for that note. `medium-and-dominant-runs-506.md` defines `delta_b` (the single-letter meter gap `p f_b - n_b h`) and the winding integer `D'`, but no `D_b`. The row was corrected to `delta_b` only, and the cross-link row was corrected to drop `D_b`. (The `D_b`/`delta_b` proposed alias in that row was likewise removed; `delta_b^{LM}` is retained.)
- **R-PH3-2.** The `medium-and-dominant-runs-506.md` cross-link row listed `R1..R4 (regimes)` as colliding symbols present. That note uses `R1`,`R2` as XREP-RM conditions (and `(R3M)`,`(R4)`,`(R5)`,`(R6+)`,`(L*)`), not as the map-v2 length regimes `R0..R4`. The row was corrected to `R1`, `R2` (XREP-RM conditions), `(R3M)`, `(R4)`, `(R5)`, `(R6+)`, `(L*)`.

No other notation observation in the note is inaccurate. The note remains a proposal only: it does not rename symbols in merged notes and does not change any mathematical claim.

## Item (2): `python3 scripts/check-research-docs.py` passes

Rerun above: `research documentation integrity checks passed` (exit 0). The target verifier also passes, including `--mutate`.

## Item (3): no closure/milestone-2 claim

The note is explicitly hygiene-only: "small hygiene note (no math changes)", "does not edit [list-completeness-map-v2-506.md]", "does not change any mathematical claim", and states "No closure claim for milestone 2" in its Status and Ledger. The ledger's epistemic class is limited to string/file existence for the verifier and judgement for alias proposals. No milestone-2 closure, no new proposer, no lower-bound or contest-resolution claim is made.

## Repairs applied in place

- **R-PH3-1:** removed nonexistent `D_b` from the D-family table and the medium-note cross-link row.
- **R-PH3-2:** corrected the medium-note cross-link row's `R1..R4 (regimes)` to the XREP-RM conditions actually used there.

## Ledger

**Question.** Audit `506-proof-hygiene-notation-506.md` (#506 M2): are its notation observations accurate, does `python3 scripts/check-research-docs.py` pass, and is there any closure/milestone-2 claim? Apply repairs in place if needed.

**Result.** The note is a sound hygiene-only notation proposal. Two small inaccuracies were found and repaired in place (R-PH3-1, R-PH3-2). After repair, `verify_506_proof_hygiene_notation.py` (and `--mutate`) and `scripts/check-research-docs.py` pass. No closure/milestone-2 claim is made.

**Epistemic class.** [proved]: file/string existence checked by the verifier. [judgement]: alias proposals and conventions. [repaired]: R-PH3-1, R-PH3-2 (notation-table accuracy only). No mathematical claim changed.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); merged notes cited above at their current `origin/optimal-noisy` state.

**Evidence.** `verify_506_proof_hygiene_notation.py` (`OK`, `--mutate` caught); `python3 scripts/check-research-docs.py` (`passed`); `git merge-tree` clean into `origin/optimal-noisy`.

**Failed approaches.** None.

**Recommended next packet.** Proceed with the next #506 M2 packet (e.g. J>=2 weighted multi-run meter for TWO) using the corrected notation conventions above.

**Branch and commit.** `research/506-s51-proofhygiene3audit-20261225`, based on `origin/research/506-s51-proofhygiene3-20261225` with `origin/optimal-noisy` merged; merge-tree into `origin/optimal-noisy` clean.

Overall for merge into `optimal-noisy`: **PASS with repairs R-PH3-1 and R-PH3-2 (notation observations corrected in place; verifier and check-research-docs pass; no closure/milestone-2 claim).**
