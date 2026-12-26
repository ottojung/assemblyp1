# Independent verification audit: list-completeness-map-v2 repairs and the fast family of 46 (#506, exactly `epsilon = 1/20`)

**Date:** 2026-12-25
**Audit target:** `origin/optimal-noisy` at `1fe7df28` (includes the v2 note, its review, the repair commit `8222bdab`, the repair pass `af254757`, and the map-v2 audit `36f6c181`), audited from the packet branch `research/506-s51-listmapv2verify-20261225`. Audited from scratch; not the author of the target.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only; exactly `epsilon = 1/20`; unknown length `h >= L >= 2`; primitive circular singleton own-length `L`-spectrum fibre truths; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B, L, delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
**Read:** [docs/research/joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), [docs/research/list-completeness-map-506.md](list-completeness-map-506.md), [docs/research/list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) (branch `research/list-completeness-map-v2-506`, commit `b0dd9a2b`), [docs/research/list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md), [docs/research/list-completeness-map-v2-506-repair-audit.md](list-completeness-map-v2-506-repair-audit.md), and the checker [docs/research/verify_506_list_completeness_map_audit.py](verify_506_list_completeness_map_audit.py).

## 0. Verdict

**PASS.** All ten repairs R-V2-1..R-V2-10 are applied in the merged note as required; R-V2-2 is applied in its specified "NOT applied" form for G3/G4 (dropped) and its specified "applied" form for G14 (old sentence verbatim plus the required Update paragraph). The fast family of 46 proposers, including `FMARK` as row 46 in state M merged at `9b85b6e`, is correctly documented: 46 merged, reduced family of 39, optional 34, retired 7. The required checker `verify_506_list_completeness_map_audit.py` passes (`OK: 814264 checks passed`). The extended checker `verify_506_list_completeness_map_v2_audit.py` also passes (`OK: 702195 checks passed`). No closure or milestone-2 completion claim is made.

## 1. Checks run

- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_v2.py`: `OK: 644471 checks passed (9 blocks: F K W D C H L T G)` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_v2.py --mutate`: `MUTATION: 9/9 blocks caught` (exit 1, expected).
- `python3 docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research"`: `OK: 702195 checks passed` (exit 0).
- `python3 docs/research/verify_506_list_completeness_map_v2_audit.py --repo "$(pwd)/docs/research" --mutate`: `MUTATION: 10/10 blocks caught` (exit 1, expected).
- `python3 docs/research/verify_506_list_completeness_map_audit.py --repo "$(pwd)/docs/research"`: `OK: 814264 checks passed` (exit 0).
- `python3 docs/research/verify_506_m2_gap_map.py` (on the patched copy produced by the checker's [G] block): `OK: 1909 gap-map checks passed` (exit 0).
- Independent text checks: no occurrence of the string `minimal family` in the note; no `gapmap-old G3`/`gapmap-new G3` or `gapmap-old G4`/`gapmap-new G4` markers; `G14` occurs and is accompanied by the required Update paragraph; row 46 is in state `M`; the FMARK row links to `full-length-marker-proposer-506.md` and `full-length-marker-proposer-506-review.md`.

## 2. R-V2-1..R-V2-10 verification

Verdict: **PASS** (all ten applied as required by the review; no silent weakening found).

| Repair | Required by review | Checked in merged note | Verdict |
|---|---|---|---|
| R-V2-1 | Rename "minimal family" to "reduced family" throughout (keep `F_min` symbol); add the non-minimality sentence after `k = 39`; row 17/18 §2.3 "Because" cells carry the `h = L` `NPOW0` numerical caveat (R-SEPG-4); replace the `BRA`-optional caveat paragraph with "Already in `F_min`..." including the random-20000 / `L >= 22666` facts; replace summary sentence; add `h = L` caveat parenthetical in §5 first input bullet. | No `minimal family` string remains (independent count 0); `### 2.3 The reduced family` present; "It is not minimal..." sentence present after `k = 39`; row 17/18 cells match the required text; caveat paragraph is the required "Already in `F_min`..." form; summary reads "46 are merged..." / "reduced family of 39" and names the `NPOW0` numerical caveat; §5 first input bullet includes "(among them, since rows 17 and 18 are retired, the `h = L` parts of class (A) and of `BALC_1`)". | PASS |
| R-V2-2 | Drop G3 and G4; keep G14 old text verbatim followed by a blank line and the required Update paragraph; §7 states G3/G4 dropped and that both `verify_506_m2_gap_map.py` and the merged map audit checker `verify_506_list_completeness_map_audit.py` pass; [G] runs both. | No `gapmap-old/new G3` or `G4` block markers (only G1, G2, G5–G14 present); prose states "G3 and G4 are dropped..." and gives the line-557 reason. G14 is the old "Attack the shared `(P-sound)`..." sentence verbatim plus the required Update paragraph. §7 says "keep [verify_506_m2_gap_map.py] and the merged map audit checker `verify_506_list_completeness_map_audit.py` passing". [G] block applies G1, G2, G5–G14 and runs both checkers (patched gap map `OK: 1909`, map audit `OK: 814264`). | PASS (G3/G4 NOT applied; G14 applied as specified) |
| R-V2-3 | Define `U(b) = U(b)(n, delta)` with dependence on `n, delta`; add `4^L (|S| + 1) > n` (LO-F(3)(a)) to both residual bullets; change `B = L` threshold to `(1 - 10^-6)(1 - 1/C) C/R(k)`; change Theorem M2-C quantifier to `... and every n >= C N*(B,L,delta) with S notin U(a) ∪ U(b)(n,delta)`; optionally add `n`-free superset sentence. | §4 opens with the required `U(b) = U(b)(n, delta)` definition and dependence explanation. Both residual bullets contain `4^L (|S| + 1) > n` (LO-F(3)(a)). `B = L` bullet uses `(1 - 10^-6)(1 - 1/C) C/R(k)`. Theorem M2-C, proof step 3, inputs, and ledger use `U(b)(n, delta)` and the required quantifier order. The `n`-free superset sentence is present. | PASS |
| R-V2-4 | Rebase FMARK status to merged at `9b85b6e`; legend/state row 46 M with link + review link; §1.3 count sentence; delete stale FMARK count / failed-approach; G10/G13 "46 merged"; §5 no "not yet merged"; verifier [F]/[L]/[T] updated. | Status/legend row 46 are M merged/counted at `9b85b6e` with FMARK and review links. §1.3 gives `k = 46` at `9b85b6e` and "The `FMARK` note, merged at `9b85b6e`, also counts 46". No "pending"/"not yet merged" FMARK text; failed approach "Counting `FMARK` as the 45th..." removed. G10/G13 say "46 merged". Verifier [F] expects 46 merged/no pending; [L] requires FMARK links resolve; [T] reads FMARK from docs/research only. | PASS |
| R-V2-5 | Add row 29 to judgement list everywhere needed (intro, 1.3, §5 equality/input bullets, ledger) and add `K_M > 2^4123` to equality caveats. | Intro: "read constants of rows 17–24 and 29 are [judgement]". §1.3 and §5 equality caveats include "rows 17–24 and 29 ... or `K_M > 2^4123`" / "rows 19–24 and 29 ... or `K_M > 2^4123`". §5 input bullet names row 29 ("monotone lap ... sufficiently large fixed integer `C = C_Q`"). Ledger judgement list includes row 29. | PASS |
| R-V2-6 | G3/G4 dropped => status "No existing leaf label is changed; five new entries (E44–E48) are proposed"; G13 same; G10 caveat about three removals resting on unaudited RET-A/RET-D. | Status line and G13 both state "No existing leaf label is changed; five new entries (E44–E48) are proposed" (G13 also "milestone 2 not claimed"). G10 states "39 after removing branches..." plus "(three of the seven removals rest on this note's unaudited Propositions RET-A and RET-D)". | PASS |
| R-V2-7 | Replace RET-A(ii) false bound `5.6 sqrt(L ln L)` by `(3.031 + 3.188 + 2/0.83) sqrt(L ln L) <= 8.7 sqrt(L ln L)`. | RET-A(ii) proof contains the required bound; "5.6 sqrt(L ln L)" does not appear (verifier [W] asserts absence). | PASS |
| R-V2-8 | SPREAD fully proved: header `[proved; verifier [H]]`; `H_ACAG^bal` proved by three-letter shape; `a^k` count gives `L - fk >= 2` for `L > 4^9`; table "open [proved]"; ledger updated. | Header is `[proved; verifier [H]]`. `H_ACAG^bal` bullet: "its members use three letters (`A`, `C`, `G`), and `S` uses two." `H_FM` bullet includes `a^k` occurs `L - fk >= 2` times and the `fk < ... < L - 1` argument. Witness table row is "**open** [proved]". Ledger no longer lists `H_ACAG^bal` as judgement. | PASS |
| R-V2-9 | `HIGH-P` `dmin = 149` (0/81/149 breakdown), below `tau_LW(1000,5100)=223` and `tier(1000)=289`. | §3.4 states the required `dmin <= 149` breakdown and the `tau_LW`/`tier` comparison. | PASS |
| R-V2-10 | TR cites x10-decoder §6.3 (`out12`/`R1mult`); step 1 cites map §2.1 conversions/TC/R-TC-3/R-TC-8; verifier [G] runs both checkers, [D] has shadow analogue, [F] checks retired-row targets, [T] has content checks, [H] covers larger `f`/BEST count, [L]/[T] not stale. | TR proof ends with "(also by `out12`: [x10-decoder-506.md](x10-decoder-506.md) §6.3 shows `R1mult`)". Step 1 includes the map §2.1 conversions citation (TC §1; `X5(2)`–`X5(4)`, R-TC-3; raw completeness, R-TC-8). Verifier has the listed strengthened checks (confirmed by code inspection and passing mutate modes). | PASS |

## 3. Fast family of 46 proposers

Verdict: **PASS** (correctly documented).

- Total count: 46 merged, including `FMARK` as row 46 (state M, merged and counted at `9b85b6e`), with links to `full-length-marker-proposer-506.md` and `full-length-marker-proposer-506-review.md` (review PASS with repairs R-FM-1..R-FM-7).
- Reduced family: 39 (rows 1–15, 19–25, 27, 29–40, 42, 44–46), stated as "reduced" (not "minimal") with the non-minimality sentence naming `NPOW0`'s numerical caveat (R-SEPG-4).
- Optional family: 34 (five further branches removable only by leaning on the numerical `NPOW0` step).
- Retired: 7 (`B_R1*`, separated length certificate, `BALC_1`, `B*`, `ONEDEF`, `SEEDR`, `LMARK`), with retirement justifications in §2.3.
- Arithmetic: `k = 34, 39, 45, 46` table with `R(k)`, `a_c(k)`, `C c_B kappa_k`, LO-F budget, `C_LO(k)`; all far inside Proposition LC-K's `k <= 128`. Family constant `C >= 18 x 2^4140 + 1` because `SHORT` (row 1) is present.
- Open sets: `U(a)` (per-regime) and `U(b)(n, delta)` (contest residual) are defined; named open examples (`SPREAD`, `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P`) are listed; no named example is open at `L >= 400` in the dense-intermediate range beyond the residual.
- Theorem M2-C is stated as a conditional theorem over `U(a) ∪ U(b)(n, delta)`; no milestone-2 completion claim is made (stated twice: in the repair-status block and in the status line).
- Every row carries its state, home class, `h`/`L` range, `c_q`, time, source and audit label; read constants of rows 17–24 and 29 are marked [judgement].

## 4. Scope and claims

- Scope lock respected: exactly `epsilon = 1/20`; no other noise rates; no general lower bound; no known-length-only or heterogeneous-length claims; no milestone completion claim.
- No new axiom/sorry/admit; no Lean changes; no merged-note edits.
- Labels/honesty preserved: the note remains "research note; independently audited ... repairs applied; not Lean-checked"; RET-A and RET-D remain "unaudited"; row 29 and rows 17–24 remain judgement where required.
- The repair-status block now correctly states that the R-V2 repairs are applied and merged (commit `8222bdab`), and lists R-MV2R-1 and R-MV2-1.

## 5. Merge cleanliness

`git merge-tree` (base `1fe7df28`, `origin/optimal-noisy`, HEAD) reports 0 conflicts; the packet branch is based directly on `origin/optimal-noisy` and adds only this audit note.

## 6. Ledger

- **Question:** Independently verify that repairs R-V2-1..R-V2-10 were correctly applied (or NOT applied as specified for G3/G4/G14), and that the fast family of 46 proposers (`FMARK` included) is correctly documented; check `verify_506_list_completeness_map_audit.py` passes; no closure claim.
- **Result:** PASS. All ten repairs applied as required (R-V2-2 in its specified drop-G3/G4 plus verbatim-G14-plus-Update form); fast family of 46 correctly documented (46 merged, reduced 39, optional 34, retired 7); required checker passes (`OK: 814264 checks passed`); extended v2 audit checker passes (`OK: 702195 checks passed`); v2 main checker passes (`OK: 644471 checks passed`) and its mutate mode catches all 9 blocks; no milestone-2 completion claim.
- **Epistemic class:** [verified by checker] for arithmetic/containment/row-count checks; [audited] for prose repair application and documentation consistency.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); audit target as stated; repairs as specified in [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md) R-V2-1..R-V2-10.
- **Evidence:** checker outputs in §1; repair verification table in §2; family documentation in §3; merge-tree result in §5.
- **Failed approaches:** none (the relative-path invocation quirk of `verify_506_list_completeness_map_v2_audit.py` noted in the repair audit is an invocation-robustness issue, not a failed mathematical check; absolute paths pass).
- **Recommended next packet:** none required for this audit; the map-v2 note is ready for integration review on its merits; milestone 2 remains unclaimed.
- **Branch:** `research/506-s51-listmapv2verify-20261225`
- **Commit:** the commit introducing this note (see `git log` on the branch).
