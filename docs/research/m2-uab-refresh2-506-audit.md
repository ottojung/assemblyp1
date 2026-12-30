# Audit: M2 U(a)/U(b) refresh 2 (#506, exactly `epsilon = 1/20`)

**Audit result:** PASS.

**Audited target:** `research/506-s51-m2-uab-refresh2-20261229` at commit
`88c8d5627bfe900a21daa2997c81fe1898c960ba` ("Add M2 U(a)/U(b) refresh2 bookkeeping note (#506)").
**Audit branch:** `research/506-s51-m2-uab-refresh2-audit-20261229` (based on the target commit / `FETCH_HEAD`).
**Auditor:** Iceman Contributor Free (OpenCode), independent audit packet.

Scope lock (confirmed): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), issue #506, milestone 2 only:
exactly `epsilon = 1/20`, symmetric substitution, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates, no general lower bound, no
milestone completion claimed.

## Checklist

| # | Check | Result | Notes |
|---|---|---|---|
| 1 | Target commit verified | PASS | `git fetch origin research/506-s51-m2-uab-refresh2-20261229` then `git rev-parse FETCH_HEAD` = `88c8d5627bfe900a21daa2997c81fe1898c960ba`. Audit branch created from `FETCH_HEAD`. |
| 2 | Scope lock / no goal drift | PASS | Note title/body state exactly `epsilon = 1/20`; scope lock cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only). No other noise rates, no general lower bound, no closure/milestone-completion claim. `epsilon=1/20` appears throughout; no other rate is introduced. |
| 3 | Conservative labeling | PASS | Status is "conservative bookkeeping refresh; no new theorem, no closure claim, no label change." Body/conclusion repeat "No U(a)/U(b) label change is forced", "Milestone 2 is not claimed closed", "Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`", "obstruction-shaped residual", "default: no label changes". Each table row ends with "No (default).". |
| 4 | Verifier runs | PASS | `python3 -I docs/research/verify_506_m2_uab_refresh2.py` -> `verify_506_m2_uab_refresh2: 100 checks, 0 failures` (exit 0). |
| 5 | Mutation check | PASS | `python3 -I docs/research/verify_506_m2_uab_refresh2.py --mutate` -> `100 checks, 1 failures`, `FAIL: v2 map contains: Proposition SPREAD` (exit 1). Mutate mode is supported and catches injected fault. |
| 6 | Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| 7 | Cited files/identifiers exist | PASS | Verifier confirms all 34 cited local files exist, including the 10 newly listed notes, their audits (11 audit files: the 23-witness-l72 repair audit and two construct audits are cited), prior status/map/contest-residual sources, scope lock, and the verifier itself. Key identifiers/phrases checked in v2 map, m2-uab-status, m2-map-refresh, scope lock, length-ordered-tournament, contest-residual/near-twin/logclose sources, and the 10 cited notes. |
| 8 | Merge SHAs / merge numbers / base / coverage | PASS (manual) | Git history on `origin/optimal-noisy` confirms: target parent/base is `46e53b4b` (merge 748). Previous map-refresh base `a3a6caa9` is merge 736. Post-map-refresh merges are 737 `150b7a45` (balanced-23-witness-l72 repair), 738 `34c4b9b0` (balanced-24-l200-search), 739 `37cc55ff` (balanced-24-family), 740 `30308bab` (m2-map-refresh bookkeeping, correctly excluded), 741 `bf51b554` (balanced-24-l200-construct audit 1), 742 `2858443e` (balanced-33-l80-search), 743 `90dff001` (balanced-24-l200-construct audit 2), 744 `4e702878` (balanced-33-family), 745 `9f88cb84` (neartwin-g02-fourier), 746 `4f163903` (balanced-23-d4-direct), 747 `570eb846` (balanced-24-family2), 748 `46e53b4b` (neartwin-g02-channel2). The note's 741/743 row correctly combines the two audits for the same construct note. No post-map-refresh balanced/near-twin note merge was missed. |
| 9 | Ten-note claim alignment (spot-check) | PASS | Table claims match cited note Status lines: 23-witness-l72 = explicit balanced (2,3) transposition witnesses at L=72,80,96 in feasible D=4/D=5 structure, no non-`SEP*` witness in searched range, no closure; 24-l200-search = Phi-uncertified range L>=196 targeted search, no witness found in range, no nonexistence/closure; 24-family = proved Phi boundary + ideal 4k-pattern threshold + proved S_m-transposition obstruction for natural family, no witness, no closure; 24-l200-construct = explicit realizable balanced (2,4) D-constraint family at L>=196 plus bounded non-`SEP*` search, no closure; 33-l80-search = targeted L=80 search, no non-`SEP*` witness in searched range, no nonexistence/closure; 33-family = explicit parametric balanced (3,3) block-base family/obstruction at L>=72, no witness in this family, no nonexistence/closure; neartwin-g02-fourier = explicit Fourier/eigenbasis TV and D_B lower bound, same L^2/B^4 scaling as A-count bound, no constant-factor ratio bound in B, no closure; 23-d4-direct = direct D=4 (1,1,4) structural search at L=60 and sampled L=72, no (2,3) candidate/no non-`SEP*` witness in range, no nonexistence/closure; 24-family2 = explicit second balanced (2,4) block-base boundary-swap family at L>=196 with finite-checked profile formula and family-specific obstruction, no witness, no closure; neartwin-g02-channel2 = second channel-aware Fourier/L2 spectral bound, count-projection obstruction recorded, no closure. Family I/II classification is correct (all balanced B=L notes = Family I; both near-twin B>L g0=2 notes = Family II). Refresh note's "no label change" is conservative relative to all ten. |
| 10 | Imported U(a)/U(b) status fidelity | PASS (spot-check) | Sections 3–4 are labeled "unchanged, imported" from m2-uab-status §2–§3 and list-completeness-map-v2 §§3–4/§4. Spot-checked regime structure, named witnesses (`SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P`, `SPREAD2`), key class names (`H_NP0`, `H_FM`, `H_RMs`, `H_RMm`, `H_NP(L,16)`, `BALC_{2..6}`, `H_gamma3`, `F_min`), cheap-phase threshold `L_cp(C,k)`, Family I/II boundary text, and Theorem M2-C conditionality against m2-uab-status/v2 map; consistent. No item added, removed, or relabeled. |
| 11 | No forbidden claims | PASS | No general lower bound, no milestone-2 closure, no non-scope noise rate, no claim that a residual obstruction is closed, no U(a)/U(b) boundary/resolution change. |

## Repairs

None. No mathematical or provenance defect requiring a note/verifier change was found.

Observation (non-repair): the mechanical verifier does not check merge numbers/SHAs recorded in the note prose/table; this audit verified them manually (check 8). The note already labels the verifier as "Mechanical only (no mathematics checked)".

## Verdict

**PASS.**

The refresh2 note is conservative, scope-locked to `epsilon = 1/20` milestone 2, correctly based on the stated target/base (`46e53b4b`, merge 748), and accurately summarizes the ten post-map-refresh balanced/near-twin notes (merges 737–748, excluding 740) as bookkeeping/narrowing/evidence only with no forced U(a)/U(b) label change. The cited files/identifiers exist, the mechanical verifier passes and its mutation mode catches an injected fault, and `check-research-docs.py` passes. No closure, no general lower bound, and no milestone-completion claim is made.

## Ledger

- **Question:** Is `88c8d5627bfe900a21daa2997c81fe1898c960ba` (`docs/research/m2-uab-refresh2-506.md` + `docs/research/verify_506_m2_uab_refresh2.py`) a conservative, scope-locked bookkeeping refresh that correctly records the merged balanced/near-twin notes after the m2-map-refresh base without forcing U(a)/U(b) label changes or claiming closure?
- **Result:** Yes. The note is an accurate conservative bookkeeping refresh; no label change/closure/lower-bound claim; cited files/identifiers/merge references check out; verifier and mutation check pass.
- **Epistemic class:** audit (provenance/mechanical consistency check of a bookkeeping note). No new theorem, no residual closure, no milestone-2 closure.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon = 1/20`; milestone 2 only. The ten cited notes/audits are treated as the merged evidence surface named by the refresh2 note; this audit spot-checked their Status claims and Family I/II classification but did not re-audit their mathematics.
- **Evidence:** `git fetch origin research/506-s51-m2-uab-refresh2-20261229` (FETCH_HEAD `88c8d5627bfe900a21daa2997c81fe1898c960ba`); `python3 -I docs/research/verify_506_m2_uab_refresh2.py` -> `100 checks, 0 failures` (exit 0); `python3 -I docs/research/verify_506_m2_uab_refresh2.py --mutate` -> `100 checks, 1 failures`, `FAIL: v2 map contains: Proposition SPREAD` (exit 1); `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`; manual git-history check of merges 736–748/base/parent and coverage (740 excluded as map-refresh bookkeeping); manual spot-check of cited note Status lines and m2-uab-status/v2-map consistency.
- **Failed approaches:** none needed.
- **Recommended next packet:** none required by this audit. Keep future U(a)/U(b) refresh notes synchronized with merged evidence and preserve the "no label change unless forced" discipline; if a future refresh claims a boundary change, require the supporting theorem/witness note and its audit in the same packet.
- **Branch:** `research/506-s51-m2-uab-refresh2-audit-20261229`
- **Commit:** see `git log -1 --oneline` on this branch (this audit commit).
