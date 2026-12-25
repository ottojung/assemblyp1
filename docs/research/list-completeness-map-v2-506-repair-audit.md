# Independent audit: list-completeness-map-v2-506 repair commit (R-V2-1..R-V2-10, #506 milestone 2, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** `origin/research/506-s51-mapv2fix-20261225` at `8222bdaba5d693bb3843111df3eb82b8b3c98ad8` ("research: apply v2 list-completeness map audit repairs (#506)"), based on `origin/optimal-noisy` at `9b85b6eb` and merged into it on this audit branch without conflict. Audited from scratch (not the author). No target file was edited except this audit note.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; unknown length `h >= L >= 2`; primitive circular singleton own-length `L`-spectrum fibre truths; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

**Read:** handover `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/HANDOVER.md`; [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md) (R-V2-1..R-V2-10); target [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md), [verify_506_list_completeness_map_v2.py](verify_506_list_completeness_map_v2.py), [verify_506_list_completeness_map_v2_audit.py](verify_506_list_completeness_map_v2_audit.py); optimal-noisy [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), [list-completeness-map-506.md](list-completeness-map-506.md), [m2-gap-map-506.md](m2-gap-map-506.md), [verify_506_m2_gap_map.py](verify_506_m2_gap_map.py), [verify_506_list_completeness_map_audit.py](verify_506_list_completeness_map_audit.py); target diff `b0dd9a2b..8222bdab`.

## 1. R-V2-1..R-V2-10 applied

Verdict: **PASS** (all ten applied as required; no silent weakening found).

| Repair | Required by review | Checked in target | Verdict |
|---|---|---|---|
| R-V2-1 | Rename "minimal family" to "reduced family" throughout (keep `F_min` symbol allowed); add the non-minimality sentence after `k = 39`; row 17/18 §2.3 "Because" cells give the `h = L` NPOW0 numerical caveat (R-SEPG-4) / same caveat; replace the `BRA`-optional caveat paragraph with "Already in `F_min`..." including the random-20000 / `L >= 22666` facts; replace summary sentence; add `h = L` caveat parenthetical in §5 first input bullet. | No `minimal family` string remains (verifier [F] asserts). `### 2.3 The reduced family` present; "It is not minimal..." sentence present after `k = 39`; row 17/18 cells match the required text; caveat paragraph is the required "Already in `F_min`..." form; summary reads "46 are merged..." / "reduced family of 39" and names NPOW0 numerical caveat; §5 first input bullet includes "(among them, since rows 17 and 18 are retired, the `h = L` parts of class (A) and of `BALC_1`)". | PASS |
| R-V2-2 | Drop G3 and G4; keep G14 old text verbatim followed by a blank line and the required Update paragraph; §7 states G3/G4 dropped and that both `verify_506_m2_gap_map.py` and merged map audit checker `verify_506_list_completeness_map_audit.py` pass; [G] runs both. | No `gapmap-old/new G3` or `G4` block markers (only G1,G2,G5-G14 present); prose states "G3 and G4 are dropped..." and gives the line-557 reason. G14 is the old "Attack the shared `(P-sound)`..." sentence verbatim plus the required Update paragraph. §7 says "keep [verify_506_m2_gap_map.py] and the merged map audit checker `verify_506_list_completeness_map_audit.py` passing". [G] block applies G1,G2,G5..G14 and runs both checkers. | PASS |
| R-V2-3 | Define `U(b) = U(b)(n, delta)` with dependence on `n,delta`; add `4^L (|S| + 1) > n` (LO-F(3)(a)) to both residual bullets; change `B = L` threshold to `(1 - 10^-6)(1 - 1/C) C/R(k)`; change Theorem M2-C quantifier to `... and every n >= C N*(B,L,delta) with S notin U(a) ∪ U(b)(n,delta)`; optionally add `n`-free superset sentence. | §4 opens with the required `U(b) = U(b)(n, delta)` definition and dependence explanation. Both residual bullets contain `4^L (|S| + 1) > n` (LO-F(3)(a)). `B = L` bullet uses `(1 - 10^-6)(1 - 1/C) C/R(k)`. Theorem M2-C, proof step 3, inputs, and ledger use `U(b)(n, delta)` and the required quantifier order. The `n`-free superset sentence is present. | PASS |
| R-V2-4 | Rebase FMARK status to merged at `9b85b6e`; legend/state row 46 M with link + review link; §1.3 count sentence; delete stale FMARK count / failed-approach; G10/G13 "46 merged"; §5 no "not yet merged"; verifier [F]/[L]/[T] updated. | Status/legend row 46 are M merged/counted at `9b85b6e` with FMARK and review links. §1.3 gives `k = 46` at `9b85b6e` and "The `FMARK` note, merged at `9b85b6e`, also counts 46". No "pending"/"not yet merged" FMARK text; failed approach "Counting `FMARK` as the 45th..." removed. G10/G13 say "46 merged". Verifier [F] expects 46 merged/no pending; [L] requires FMARK links resolve; [T] reads FMARK from docs/research only. | PASS |
| R-V2-5 | Add row 29 to judgement list everywhere needed (intro, 1.3, §5 equality/input bullets, ledger) and add `K_M > 2^4123` to equality caveats. | Intro: "read constants of rows 17–24 and 29 are [judgement]". §1.3 and §5 equality caveats include "rows 17–24 and 29 ... or `K_M > 2^4123`" / "rows 19–24 and 29 ... or `K_M > 2^4123`". §5 input bullet names row 29 ("monotone lap ... sufficiently large fixed integer `C = C_Q`"). Ledger judgement list includes row 29. | PASS |
| R-V2-6 | G3/G4 dropped => status "No existing leaf label is changed; five new entries (E44–E48) are proposed"; G13 same; G10 caveat about three removals resting on unaudited RET-A/RET-D. | Status line and G13 both state "No existing leaf label is changed; five new entries (E44–E48) are proposed" (G13 also "milestone 2 not claimed"). G10 states "39 after removing branches..." plus "(three of the seven removals rest on this note's unaudited Propositions RET-A and RET-D)". | PASS |
| R-V2-7 | Replace RET-A(ii) false bound `5.6 sqrt(L ln L)` by `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`. | RET-A(ii) proof contains the required bound; "5.6 sqrt(L ln L)" does not appear (verifier [W] asserts absence). | PASS |
| R-V2-8 | SPREAD fully proved: header `[proved; verifier [H]]`; `H_ACAG^bal` proved by three-letter shape; `a^k` count gives `L - fk >= 2` for `L > 4^9`; table "open [proved]"; ledger updated. | Header is `[proved; verifier [H]]`. `H_ACAG^bal` bullet: "its members use three letters (`A`, `C`, `G`), and `S` uses two." `H_FM` bullet includes `a^k` occurs `L - fk >= 2` times and the `fk < ... < L - 1` argument. Witness table row is "**open** [proved]". Ledger no longer lists `H_ACAG^bal` as judgement. | PASS |
| R-V2-9 | `HIGH-P` `dmin = 149` (0/81/149 breakdown), below `tau_LW(1000,5100)=223` and `tier(1000)=289`. | §3.4 states the required `dmin <= 149` breakdown and the `tau_LW`/`tier` comparison. | PASS |
| R-V2-10 | TR cites x10-decoder §6.3 (`out12`/`R1mult`); step 1 cites map §2.1 conversions/TC/R-TC-3/R-TC-8; verifier [G] runs both checkers, [D] has shadow analogue, [F] checks retired-row targets, [T] has content checks, [H] covers larger `f`/BEST count, [L]/[T] not stale. | TR proof ends with "(also by `out12`: [x10-decoder-506.md](x10-decoder-506.md) §6.3 shows `R1mult`)". Step 1 includes the map §2.1 conversions citation (TC §1; `X5(2)`–`X5(4)`, R-TC-3; raw completeness, R-TC-8). Verifier has the listed strengthened checks (confirmed by code diff and passing mutate modes). | PASS |

## 2. Gap-map patch safety (R-V2-2)

Verdict: **PASS**.

Applied G1,G2,G5-G14 (no G3/G4) from the target note to a temporary copy of `docs/research/` containing the target note and ran:

- `python3 docs/research/verify_506_m2_gap_map.py` on the patched copy: `OK: 1909 gap-map checks passed` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_audit.py --repo <copy>` on the same patched copy: `OK: 814264 checks passed` (exit 0).

This confirms the patch does not break the merged map audit checker and matches the review's R-V2-2 requirement ("old G14 verbatim plus the exact Update paragraph; no leaf label changed"). The target verifier's [G] block also reports the same two passing checks on its own patched copy.

## 3. Verifier quality

Verdict: **PASS**.

Commands run (foreground, repo root, target-branch worktree after clean merge of `origin/optimal-noisy`):

- `python3 -I docs/research/verify_506_list_completeness_map_v2.py` → `OK: 644471 checks passed (9 blocks: F K W D C H L T G)` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2.py --mutate` → `MUTATION: 9/9 blocks caught` (exit 1, expected).
- `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research"` → `OK: 702195 checks passed` (exit 0).
- `python3 -I docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research" --mutate` → `MUTATION: 10/10 blocks caught` (exit 1, expected).

The audit verifier's mutate mode is present and catches all 10 blocks. The verifier edits (diff `b0dd9a2b..8222bdab`) strengthen or align checks with the repaired note (FMARK merged/pending removed, reduced-family/non-minimality/retirement-target checks, `U(b)(n,delta)`/row-29/`K_M` wording checks, RET-A(ii) bound and 5.6-absence check, RET-D shadow analogue, SPREAD BEST-count/`a^k`/H_ACAG wording checks, FMARK link resolution/content checks, G block runs both gap-map and merged map audit checker on G1,G2,G5-G14). No weakened test was identified.

**Minor verifier robustness note (not a repair; no note/code change made).** `verify_506_list_completeness_map_v2_audit.py --repo docs/research` (relative path, as written in the packet) fails before checks with `FileNotFoundError` in `make_copy()` because it symlinks `os.path.join(RES,e)` relative paths into `/tmp`; the symlink targets resolve incorrectly from `/tmp`. Passing an absolute repo path (`--repo "$(pwd)/docs/research"`) passes. The target note's own status line uses `$PWD` (absolute), and the target verifier's [G] passes an absolute copy path. This is an invocation-robustness issue in the audit verifier, not a wrong mathematical claim; per packet rule I made no code change.

## 4. Scope/labels

Verdict: **PASS**.

- No new research claims; the diff applies the requested repairs and records audit/repair status.
- No theorem/proof-claim beyond the reviewed map v2 was added; theorem-composition math unchanged except the required R-V2-3 quantifier/threshold wording, R-V2-7 constant correction, R-V2-8 proof completion, and R-V2-9 numeric correction.
- Labels/honesty preserved: "research note; independently audited ... repairs applied; not Lean-checked"; "No existing leaf label is changed; five new entries (E44–E48) are proposed; no merged note is edited, and milestone 2 is not claimed"; RET-A/RET-D remain "unaudited" in the note; row 29/rows 17-24 remain judgement where required.
- E30 label unchanged (G3/G4 dropped); G14 is old sentence plus update.
- Map v2 remains a consolidation/conditional note (Theorem M2-C conditional on `U(a) ∪ U(b)(n,delta)`), not M2 completion.
- Scope lock respected (`epsilon = 1/20` only; no other noise rates; no general lower bound; no milestone completion claim).

## Remaining repairs

None (no R-V2F-n). The relative-path robustness note above does not affect the audited mathematical/content claims and was not fixed.

Overall for merge into `optimal-noisy`: **PASS**
