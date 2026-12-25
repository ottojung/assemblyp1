# Independent audit: 506-proof-hygiene-meters-506.md (#506, M2)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-maphygiene-20261225` at `f3bd4cb8486500a0819393c1b0e2aa89f1e1d9f6` — `docs/research/506-proof-hygiene-meters-506.md` and `docs/research/verify_506_proof_hygiene_meters.py`. Audited from scratch (this agent did not write the target).
**Audit branch:** `research/506-s51-maphygieneaudit-20261225` (based on target; merged `origin/optimal-noisy` at `2de2a132409d26afa67b527d9cdcd749e886e50b` cleanly).
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). No closure/milestone-2 claim audited as proved.

## Files reviewed

- `docs/research/506-proof-hygiene-meters-506.md` (target)
- `docs/research/verify_506_proof_hygiene_meters.py` (target)
- Cross-linked notes/reviews on the merged branch: `list-completeness-map-v2-506.md`, `spread-obstruction-506.md`, `spread-obstruction-506-review.md`, `bal-meter-506.md`, `bal-meter-506-review.md`, `two-meter-506.md`, `two-meter-506-review.md`, `band-two-block-506.md`, `band-two-block-506-review.md`, `three-block-o3-506.md`, `three-block-o3-506-review.md`.

## Verifier rerun (independent)

Commands run in this worktree (`python3 -I`, from `docs/research/`):

| Command | Result |
| --- | --- |
| `python3 -I verify_506_proof_hygiene_meters.py` | `OK: 506 proof-hygiene meters cross-links/notation factual checks passed` (exit 0) |
| `python3 -I verify_506_proof_hygiene_meters.py --mutate` | `MUTATION DETECTED: removed R-BALM-1 cross-link caught` (exit 0 as coded) |

## Item (1): cross-links / notation observations accurate (no false merged-content claims)

**Cross-links.** Each table row points to an existing note/review pair and names labels that are present in the cited note:

- `spread-obstruction-506.md`: contains `Lemma NF (noise floor)`, `Proposition O (uniform obstruction for the SNC route)`, `Corollary R-LOG` (verified). Description matches note content (AC reduction, `O(nL log L)` FFT cap / `O(nL^2)` direct cap, noise-floor obstruction, route-only obstruction). R-SPDO-1 repair is present in the spread note (corrected `q_f`/variance formula) and review states PASS with R-SPDO-1 applied.
- `bal-meter-506.md`: contains `Lemma PM (pair meter)`, `Proposition BAL-PM`, `Proposition BAL-OB`. Description matches: `delta_{AA}=26 != 0`, route A for pairs, read count `Bpair(AA) = 2,025,514,118,961` (~`2.03 x 10^12`) far above `c_B h^4/L`, obstruction for every pair composition balanced with run word. R-BALM-1 is present in note/review and numbers match repaired value.
- `two-meter-506.md`: contains `Lemma WM (weighted multi-run meter)`, `Proposition WM-COST`, `Proposition TWO-WM`, `Obstruction O-TWO-LCM`, `Obstruction O-TWO-BAL`, `R1,R2`, `branch m`/`branch s`. Description matches (algebra available on witness; no closure because `D_v != 0` / spatial-variance / lcm/common-multiple route not certified from `G_S` alone). Review records PASS with repairs R-2M-1..R-2M-2.
- `band-two-block-506.md`: contains `Lemma B1 (band forces the end regime at the truth scale)`, `Witness B2 (band SHADOW)`, `Corollary B3`, `D_end`, `H_0(h) = 2L`. Description matches (band forces end regime at truth scale; explicit B2 where no contiguous `k_S`-mer and no end pattern certifies a non-run window). Review states PASS with repair R-B2B-1 applied.
- `three-block-o3-506.md`: contains `Lemma 1 (block lower bound, MB specialization)`, `Lemma 2 (three-block certificate for an O3-type window)`, `O3-type`. Description matches (block lower bound, explicit O3 three-block certificate, `Theta(L^{r-1})` new placements / factor `L` over two-block, no affordable three-block proposer/closure). Review states PASS with repairs R-3BO3-1..R-3BO3-3 applied.

**Merge/presence status claims.** `spread-obstruction`, `bal-meter`, and `two-meter` are present on `origin/optimal-noisy` (and in this merged audit branch); calling them "merged, audited PASS..." is accurate. `band-two-block` and `three-block-o3` are also present in the tree/on `origin/optimal-noisy` in the current merged state; the note conservatively states "present in tree, audited PASS...; merge status not re-proved here", which is not a false merged-content claim. `bal-meter` is accurately described as "present/merged on `origin/optimal-noisy` (audited R-BALM-1)".

**Notation observations.** All seven recorded collisions/risks were spot-checked against the cited notes: (1) `R1,R2` are random spacer strings in `two-meter-506.md` while `R0..R4`/`R1`-`R3` are regimes in map-v2; (2) `C` is family constant in map-v2 and `C := H_{nc} + sum_{j=1}^{J} sum_phi Delta_{j,phi}` in `two-meter-506.md`; (3) `S` (truth) vs `S_{v,s}` (weighted window sum) in `two-meter-506.md`; (4) `D(S,s)`/`D(S)` in map-v2, `D_v` in `two-meter-506.md`, `D_end`/`D_S`/`D_full`/`D(H)` in `band-two-block-506.md` are distinct; (5) `branch m`/`branch s` appear in `two-meter-506.md` while map-v2 uses `XREP-RMs`/`XREP-RMm`; (6) `O3`/`O3-type` in `three-block-o3-506.md` is locally defined as stated and consistent with map-v2 O2/O3 witness labels; (7) BAL meter status is described as cross-linked without closure upgrade, matching the cited note/review.

**No false claims about merged content found.** The note does not claim closure, does not claim the cross-linked notes close map rows, and does not claim to have edited map-v2.

## Item (2): verifier + `--mutate`

Both pass as rerun above. The verifier is a narrow factual/existence/string check (as the note states: "string/existence check only (no mathematical claim is verified)"). The mutation removes `R-BALM-1` from the hygiene note and confirms the verifier catches it.

## Item (3): scope is hygiene-only, no closure/milestone-2 claim

The note is explicitly hygiene-only: "small hygiene note (no math changes)", "does **not** edit [list-completeness-map-v2-506.md]", "does **not** change any mathematical claim", and Non-claims state no closure claim for milestone 2, no new proposer/lower bound/contest-resolution claim, no map-v2 edit, and no claim that BAL/TWO/O3/SHADOW/SAMECTX are outside every merged proposer row except where cited notes already state so. The ledger/evidence is limited to the string/existence verifier. No milestone-2 closure claim is made.

## Non-blocking notes

- The hygiene note's table uses "merged, audited PASS with repairs R-2M-1..R-2M-2" for `two-meter-506.md` (matching the review verdict) but does not say "repairs applied"; the two-meter review records R-2M-1/R-2M-2 as needed repairs. This is not a false merged-content claim and does not affect the hygiene note's cross-link/notation observations.
- The verifier's "map-v2 should not already contain these note names" assumption is currently true; if future map-v2 edits add these cross-links, the verifier will need a matching hygiene-note update.

## Repairs

No repairs required (R-PHM-none).

Overall for merge into `optimal-noisy`: **PASS (hygiene-only cross-link/notation audit; verifier+mutate rerun clean; no closure/milestone-2 claim).**
