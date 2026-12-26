# Independent audit: list-completeness-map-v2 repair verification 2 (#506, exactly `epsilon = 1/20`)

**Date:** 2026-12-26
**Audit target:** `origin/research/506-s51-mapv2fix-20261225` repair pass (R-V2-1..R-V2-10), merged into `origin/optimal-noisy` at `8222bdab`, and the current note `docs/research/list-completeness-map-v2-506.md` on `origin/optimal-noisy` at `1fe7df28` (HEAD of the packet base).
**Packet branch:** `research/506-s51-listmapv2repair2-20261225`, based on `origin/optimal-noisy`.
**Audited from scratch; this agent is not the author of the target.**
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

## 0. Verdict

**PASS.** All ten repairs R-V2-1..R-V2-10 are present in the current note and are consistent with the review that requested them, including the R-V2-2 handling of the gap-map replacements (G3 and G4 dropped; G14 kept verbatim with the required update paragraph). The fast family is documented as `k = 46` with `FMARK` merged and counted at `9b85b6e`; the reduced family is `k = 39` by the stated containments. No theorem of the note is false, no existing leaf label is changed, and no milestone-2 completion claim is made (`U(a)` is proved nonempty by Proposition SPREAD). All required checkers pass; the merged map audit checker `verify_506_list_completeness_map_audit.py` passes.

## 1. Checks run

All commands were run in the packet worktree on `research/506-s51-listmapv2repair2-20261225`, foreground, with the downloaded cache only where Lean would apply (no Lean build was needed for this packet).

- `python3 -I scripts/check-research-docs.py` -> `research documentation integrity checks passed` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2.py` -> `OK: 644471 checks passed (9 blocks: F K W D C H L T G)` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2.py --mutate` -> `MUTATION: 9/9 blocks caught` (exit 1, expected).
- `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research"` -> `OK: 702195 checks passed` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research" --mutate` -> `MUTATION: 10/10 blocks caught` (exit 1, expected).
- `python3 -I docs/research/verify_506_list_completeness_map_audit.py --repo "$(pwd)/docs/research"` -> `OK: 814264 checks passed` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_audit.py --repo "$(pwd)/docs/research" --mutate` -> `mutations caught: ABCDEFGHIJKLPQ (14/14)` then `FAIL: --mutate run (expected)` (exit 1, expected).
- `python3 -I docs/research/verify_506_m2_gap_map.py` -> `OK: 1844 gap-map checks passed` (exit 0).

The v2 verifier's [G] block also applies the gap-map replacements G1, G2, G5..G14 to a copy and runs both `verify_506_m2_gap_map.py` (`OK: 1909 gap-map checks passed`) and `verify_506_list_completeness_map_audit.py` (`OK: 814264 checks passed`), confirming R-V2-2's patch safety.

## 2. Repair-by-repair verification (R-V2-1..R-V2-10)

Each row states the repair as required by the original R-V2-1..R-V2-10 review (preserved in git history as `b0dd9a2b:docs/research/list-completeness-map-v2-506-review.md`; repair application summarized in [list-completeness-map-v2-506-repair-audit.md](list-completeness-map-v2-506-repair-audit.md)), the evidence found in the current note, and the verdict.

| Repair | Required (review) | Evidence in current note | Verdict |
|---|---|---|---|
| R-V2-1 | Rename the 39-branch family to "reduced family"; add the non-minimality sentence after `k = 39`; add the `NPOW0` numerical caveat for rows 17/18 and for `BALC_Q ∩ {h = L}`; replace the summary sentence; add the `h = L` caveat in the §5 first input bullet. | `### 2.3 The reduced family` present; "It is not minimal: `BRA_Q ∩ P_L ⊆ H_NP0` is also a proved containment..." follows `k = 39`; rows 17 and 18 of §1.1 carry the `NPOW0` caveat in their "Because" cells; summary reads "46 are merged... reduced family of 39"; §5 first input bullet carries the caveat. No `minimal family` string remains (verifier [F]). | PASS |
| R-V2-2 | Drop G3 and G4; keep G14's old sentence verbatim followed by a blank line and the required Update paragraph; state in §7 that G3/G4 are dropped so both `verify_506_m2_gap_map.py` and `verify_506_list_completeness_map_audit.py` pass; run both in [G]. | §7 states "G3 and G4 are dropped, so E30's label is left unchanged..." and names line 557 of the merged map audit checker; only G1, G2, G5..G14 blocks are present (no `gapmap-old/new G3` or `G4`); G14 is the old "Attack the shared `(P-sound)` self-check (O7)..." sentence verbatim plus the required Update paragraph. [G] runs both checkers and they pass. | PASS |
| R-V2-3 | Define `U(b) = U(b)(n, delta)` with dependence on `n, delta`; add `4^L (|S| + 1) > n` (LO-F(3)(a)) to both residual bullets; change the `B = L` threshold to `(1 - 10^-6)(1 - 1/C) C/R(k)`; change the Theorem M2-C quantifier to `... and every n >= C N*(B,L,delta) with S notin U(a) ∪ U(b)(n,delta)`; optionally add the `n`-free superset sentence. | §4 opens with the required definition and dependence explanation; both residual bullets contain `4^L (|S| + 1) > n`; the `B = L` bullet uses `(1 - 10^-6)(1 - 1/C) C/R(k)`; Theorem M2-C, proof step 3, the inputs, and the ledger use `U(b)(n, delta)` and the required quantifier order; the `n`-free superset sentence is present. Verifier [K] checks the wording. | PASS |
| R-V2-4 | Rebase `FMARK` to merged at `9b85b6e`: legend/state row 46 `M` with FMARK and review links; §1.3 count sentence; remove stale FMARK count/failed-approach text; G10/G13 say "46 merged"; §5 no "not yet merged"; verifier [F]/[L]/[T] updated. | Row 46 is `M` with FMARK and its review linked; §1.3 gives `k = 46` at `9b85b6e` and "The `FMARK` note, merged at `9b85b6e`, also counts 46"; no "pending"/"not yet merged" FMARK text; the failed approach "Counting `FMARK` as the 45th..." is absent; G10/G13 say "46 merged"; [F], [L], [T] pass. | PASS |
| R-V2-5 | Add row 29 to the judgement list where needed (intro, §1.3, §5 equality/input bullets, ledger) and add `K_M > 2^4123` to the equality caveats. | Intro: "read constants of rows 17–24 and 29 are [judgement]"; §1.3 and §5 equality caveats include "rows 17–24 and 29 ... or `K_M > 2^4123`" / "rows 19–24 and 29 ... or `K_M > 2^4123`"; §5 input bullet names row 29 ("monotone lap ... sufficiently large fixed integer `C = C_Q`"); ledger judgement list includes row 29. Verifier [I] checks this. | PASS |
| R-V2-6 | G3/G4 dropped => status "No existing leaf label is changed; five new entries (E44–E48) are proposed"; G13 same; G10 caveat about three removals resting on unaudited RET-A/RET-D. | Status line and G13 both state "No existing leaf label is changed; five new entries (E44–E48) are proposed" (G13 also "milestone 2 not claimed"); G10 states "39 after removing branches..." plus "(three of the seven removals rest on this note's unaudited Propositions RET-A and RET-D)". | PASS |
| R-V2-7 | Replace the false RET-A(ii) bound `5.6 sqrt(L ln L)` by `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`. | RET-A(ii) proof contains the required bound; "5.6 sqrt(L ln L)" does not appear (verifier [W] asserts its absence). | PASS |
| R-V2-8 | SPREAD fully proved: header `[proved; verifier [H]]`; `H_ACAG^bal` proved by the three-letter shape; `a^k` count gives `L - fk >= 2` for `L > 4^9`; table row "open [proved]"; ledger updated. | Header is `[proved; verifier [H]]`; `H_ACAG^bal` bullet: "its members use three letters (`A`, `C`, `G`), and `S` uses two"; `H_FM` bullet includes "`a^k` occurs `L - fk >= 2` times" with the `fk < ... < L - 1` argument; witness table row is "**open** [proved]"; ledger no longer lists `H_ACAG^bal` as judgement. Verifier [G] and [H] check. | PASS |
| R-V2-9 | `HIGH-P` `dmin = 149` (`0`/`81`/`149` breakdown), below `tau_LW(1000, 5100) = 223` and `tier(1000) = 289`. | §3.4 states `dmin <= 149` with the `0`/`81`/`149` breakdown and the comparison with `tau_LW(1000, h) = 223` and `tier(1000) = 289`. Verifier [H] checks. | PASS |
| R-V2-10 | TR cites x10-decoder §6.3 (`out12`/`R1mult`); step 1 cites map §2.1 conversions/TC/R-TC-3/R-TC-8; verifier [G] runs both checkers; [D] has the shadow analogue; [F] checks retired-row targets; [T] has content checks; [H] covers larger `f`/BEST count; [L]/[T] not stale. | TR proof ends with "(also by `out12`: [x10-decoder-506.md](x10-decoder-506.md) §6.3 shows `R1mult`)"; step 1 cites the map §2.1 conversions (TC §1; `X5(2)`–`X5(4)`, R-TC-3; raw completeness, R-TC-8); the verifiers pass with the strengthened checks described in §1 of the repair audit. | PASS |

## 3. R-V2-2 specific check: G3, G4 and G14

- **G3 and G4 are dropped, not applied.** The note's §7 contains replacement blocks G1, G2, G5–G14 only; there are no `gapmap-old`/`gapmap-new` blocks labelled G3 or G4. §7 explains why: changing E30's label would require editing the merged map audit checker `verify_506_list_completeness_map_audit.py`, which asserts `LABEL: PROVED-UNAUDITED` at line 557, and the patch changes no existing leaf label. The audit verifier's [J] block confirms "old patch fails [P], [Q]" for the old G3/G4 patch, i.e. the merged checker would not pass with those changes.
- **G14 is kept old plus update.** The `gapmap-new G14` block begins with the old "Attack the shared `(P-sound)` self-check (O7) first..." sentence verbatim and then adds the blank line and the required "Update (2026-12-24, head-to-head route)..." paragraph.
- **Both checkers pass.** `verify_506_m2_gap_map.py` gives `OK: 1844 gap-map checks passed` on the unpatched copy and `OK: 1909` on the patched copy; `verify_506_list_completeness_map_audit.py` gives `OK: 814264 checks passed` on both. This is exactly the R-V2-2 requirement.

## 4. Fast family of 46 proposers (FMARK included)

- The §1.1 table has 46 rows (rows 1–46, with combined rows 11–15, 19–23, 30–34), and row 46 is `FMARK`, merged and counted at `9b85b6e`, with its review [full-length-marker-proposer-506-review.md](full-length-marker-proposer-506-review.md) (PASS with repairs R-FM-1..R-FM-7) cited. Verifier [F] counts `46` and [A] of the audit verifier counts `46 rows (34 M, 7 R, 5 opt)`.
- §1.3 records the count history `35 -> 37 -> 41 -> 40 -> 41 -> 42 -> 43 -> 44 -> 44 -> 45 -> 46`, with the last step being `FMARK`, and states "The `FMARK` note, merged at `9b85b6e`, also counts 46".
- The family-size arithmetic at `k = 46` is recorded and checked: `R(46) = 80.9410`, `a_c(46) = 4.6753`, `C c_B kappa_k = 18.701`, LO-F budget `0.8357 delta`, `C_LO(46) = 8.050 x 10^14`. Verifier [K] checks these against the §1.3 table.
- The reduced family is rows 1–15, 19–25, 27, 29–40, 42, 44–46, i.e. `k = 39`, obtained by retiring seven branches (16, 17, 18, 26, 28, 41, 43) on the stated containments (four audited: `B_R1*`, `B*`, `SEEDR`, `LMARK`; three by the unaudited Propositions RET-A and RET-D: separated length certificate, `BALC_1`, `ONEDEF`). Verifier [F] checks the retired set and the target 39.
- The family is not claimed minimal: `BRA_Q ∩ P_L ⊆ H_NP0` is a proved containment, and the five `BRA` rows are kept only because `NPOW0` is numerical beyond `L = 2000` (R-SEPG-4). Retiring them would give `k = 34`; verifier [K] checks the `k = 34` arithmetic.
- No closure or milestone-2 completion claim is made. Theorem M2-C is conditional on `U(a) ∪ U(b)(n, delta)`, and `U(a)` is proved nonempty by Proposition SPREAD (plus the six named long-range witnesses).

## 5. Scope and claims

- Scope lock respected: exactly `epsilon = 1/20`; no other noise rates; no general lower bound; no known-length-only or heterogeneous-length claim; no milestone completion claim.
- No new axiom, `sorry` or `admit`; no Lean changes; no merged-note edits beyond the audited repairs.
- RET-A and RET-D are still marked unaudited in the note, and the three retirements that rest on them are flagged in G10 and in the §5 input list. Row 29 and rows 17–24 remain judgement-level for their read constants, as required.
- E30's label is left unchanged (`PROVED-UNAUDITED`), as required by R-V2-2.

## 6. Ledger

**Question.** Independently verify that repairs R-V2-1..R-V2-10 were correctly applied to `list-completeness-map-v2-506.md` (including the R-V2-2 decision that G3 and G4 are dropped while G14 keeps its old sentence plus the update), that the fast family of 46 proposers including FMARK is correctly documented, that `verify_506_list_completeness_map_audit.py` passes, and that no closure/milestone-2 claim is made.

**Result.** PASS. All ten repairs are present and consistent; G3/G4 are dropped and G14 is old-plus-update; the gap-map patch safety is confirmed by both checkers; the fast family is `k = 46` with FMARK merged at `9b85b6e` and the reduced family is `k = 39`; `verify_506_list_completeness_map_audit.py` passes with `OK: 814264 checks passed` (mutate: 14/14 caught); `scripts/check-research-docs.py` passes; no milestone-2 completion claim is made.

**Epistemic class.** [verified by checker] for the arithmetic, containment, family-count and checker-pass claims; [audited] for the repair application and the gap-map patch; [proved] only where the note itself proves (Propositions RET-A..SPREAD, Theorem M2-C as a composition); [judgement] for the read constants of rows 17–24 and 29, the multi-cycle monotonicity, and the ranking of §6.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); audit target as stated in §0; the merged map audit checker is authoritative for the E30 label and for the gap-map patch safety.

**Evidence.** Checker outputs in §1; repair table in §2; G3/G4/G14 check in §3; family-count evidence in §4; the note's own Status, §1.1, §1.3, §2.3, §3, §5, §7 and ledger sections.

**Failed approaches.** None. The only caveat carried forward is the invocation-robustness note of the repair audit: `verify_506_list_completeness_map_v2_audit.py` requires an absolute `--repo` path (it fails with a relative path in `make_copy()`); this packet used the absolute path and the checker passed. No code change was made.

**Recommended next packet.** Per the note's §6: a placement-free `O(nL)` proposer for spread near-periodic words at `h = L` (Proposition SPREAD's family), in parallel with two-block certificates and length meters for the run proposers at `h >= 2L` (SHADOW, SAMECTX, BAL, TWO). No further map-v2 repair is needed.

**Branch and commit.** `research/506-s51-listmapv2repair2-20261225`, based on `origin/optimal-noisy` at `1fe7df28`. Commit `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`; `git ls-remote origin refs/heads/research/506-s51-listmapv2repair2-20261225` shows `cf44695c8214ebdee6ed9ea6a18aaac9ceac37b9`.
