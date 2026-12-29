# Audit: M2 U(a)/U(b) map refresh (#506, exactly `epsilon = 1/20`)

**Audit result:** PASS.

**Audited target:** `research/506-s51-m2-map-refresh-20261229` at commit
`ad0b8d3d501fd09be2e9f1ae39118b2222db3a90` ("Add M2 U(a)/U(b) map refresh bookkeeping note (#506)").
**Audit branch:** `research/506-s51-m2-map-refresh-audit-20261229` (based on the target commit / `FETCH_HEAD`).
**Auditor:** Iceman Free (OpenCode), independent audit packet.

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
| 1 | Target commit verified | PASS | `git fetch origin research/506-s51-m2-map-refresh-20261229` then `git rev-parse FETCH_HEAD` = `ad0b8d3d501fd09be2e9f1ae39118b2222db3a90`. Audit branch created from `FETCH_HEAD`. |
| 2 | Scope lock / no goal drift | PASS | Note title/body state exactly `epsilon = 1/20`; scope lock cites [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only). No other noise rates, no general lower bound, no closure/milestone-completion claim. |
| 3 | Conservative labeling | PASS | Status is "conservative bookkeeping refresh; no new theorem, no closure claim, no label change." Body/conclusion repeat "No U(a)/U(b) label change is forced", "Milestone 2 is not claimed closed", "Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`", "obstruction-shaped residual". Each table row ends with "No (default)." |
| 4 | Verifier runs | PASS | `python3 -I docs/research/verify_506_m2_map_refresh.py` -> `verify_506_m2_map_refresh: 72 checks, 0 failures` (exit 0). |
| 5 | Mutation check | PASS | `python3 -I docs/research/verify_506_m2_map_refresh.py --mutate` -> `72 checks, 1 failures`, `FAIL: v2 map contains: Proposition SPREAD` (exit 1). Mutate mode is supported and catches injected fault. |
| 6 | Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| 7 | Cited files/identifiers exist | PASS | Verifier confirms all 22 cited local files exist, including the five new notes, their five audits, v2 map, m2-uab-status, scope lock, and the verifier itself. Key identifiers/phrases checked in v2 map, m2-uab-status, scope lock, length-ordered-tournament, and the five cited notes. |
| 8 | Merge SHAs / merge numbers / base | PASS (manual) | Git history confirms: base `e5986b8a` is merge 730 (ancestor of target). Post-status merges are 731 `e438f8b5` (g0>=2 obstruction), 732 `1d8ff153` (g0=2 chicontract), 733 `6c54e251` (m2-uab-status itself, correctly excluded from "newly merged" table), 734 `77edfda8` (balanced 33 L=72 search), 735 `4ca55000` (balanced 23 L=60 search), 736 `a3a6caa9` (g0=2 ratio scan). Target commit parent is `a3a6caa9` (tip at note time). No post-status merge missed. |
| 9 | Five-note claim alignment (spot-check) | PASS | Table claims match cited note statuses/audits: obstruction note = general A-count projection lemma / sharp narrowing for g0=2 two-block family / no general g0>=2 obstruction proved (audit PASS with repairs R-001); chicontract = explicit finite-case constant-factor lower bounds on `D_B(q_S,q_g)/D_B(p_S,p_g)` for g0=2 two-block family, no large-L/large-B constant-factor proof, no closure (audit PASS with repairs R-001); 33-L72 search = targeted L=72 D=4/5/6, no non-`SEP*` witness in searched range, no nonexistence/closure (audit PASS with repairs); 23-L60 search = L=60 D=4/D=5, no (2,3) candidate / no non-`SEP*` witness in range, no nonexistence/closure (audit PASS with repairs); ratio scan = ratio scan on explicit larger-L g0=2 two-block members, no large-L theorem, no closure (audit PASS). Refresh note's "no label change" is conservative relative to all five. |
| 10 | Remaining-open-items fidelity | PASS (spot-check) | Section 2 is labeled "unchanged, imported" from m2-uab-status §2–§3 and v2 map §§3–4. Spot-checked regime structure, named witnesses (`SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P`, `SPREAD2`), key class names (`H_NP0`, `H_FM`, `H_RMs`, `H_RMm`, `H_NP(L,16)`, `BALC_{2..6}`, `H_gamma3`, `F_min`), Family I/II boundary text, and Theorem M2-C conditionality against m2-uab-status; consistent. No item added or removed. |
| 11 | No forbidden claims | PASS | No general lower bound, no milestone-2 closure, no non-scope noise rate, no claim that a residual obstruction is closed. |

## Repairs

None. No mathematical or provenance defect requiring a note/verifier change was found.

Observation (non-repair): the mechanical verifier does not check merge numbers/SHAs recorded in the note prose/table; this audit verified them manually (check 8). The note already labels the verifier as "Mechanical only (no mathematics checked)".

## Verdict

**PASS.**

The refresh note is conservative, scope-locked to `epsilon = 1/20` milestone 2, correctly based on the stated target/base, and accurately summarizes the five post-status merged notes as bookkeeping/narrowing/evidence only with no forced U(a)/U(b) label change. The cited files/identifiers exist, the mechanical verifier passes and its mutation mode catches an injected fault, and `check-research-docs.py` passes. No closure, no general lower bound, and no milestone-completion claim is made.

## Ledger

- **Question:** Is `ad0b8d3d501fd09be2e9f1ae39118b2222db3a90` (`docs/research/m2-map-refresh-506.md` + `docs/research/verify_506_m2_map_refresh.py`) a conservative, scope-locked bookkeeping refresh that correctly records the five post-m2-uab-status merged notes without forcing U(a)/U(b) label changes or claiming closure?
- **Result:** Yes. The note is an accurate conservative bookkeeping refresh; no label change/closure/lower-bound claim; cited files/identifiers/merge references check out; verifier and mutation check pass.
- **Epistemic class:** audit (provenance/mechanical consistency check of a bookkeeping note). No new theorem, no residual closure, no milestone-2 closure.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `epsilon = 1/20`; milestone 2 only. The five cited notes/audits are treated as the merged evidence surface named by the refresh note; this audit spot-checked their statuses/claims but did not re-audit their mathematics.
- **Evidence:** `git fetch origin research/506-s51-m2-map-refresh-20261229` (FETCH_HEAD `ad0b8d3d501fd09be2e9f1ae39118b2222db3a90`); `python3 -I docs/research/verify_506_m2_map_refresh.py` -> `72 checks, 0 failures` (exit 0); `python3 -I docs/research/verify_506_m2_map_refresh.py --mutate` -> `72 checks, 1 failures`, `FAIL: v2 map contains: Proposition SPREAD` (exit 1); `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`; manual git-history check of merges 730-736/base/parent; manual spot-check of cited note statuses and m2-uab-status/v2-map consistency.
- **Failed approaches:** none needed.
- **Recommended next packet:** none required by this audit. Keep future U(a)/U(b) refresh notes synchronized with merged evidence and preserve the "no label change unless forced" discipline; if a future refresh claims a boundary change, require the supporting theorem/witness note and its audit in the same packet.
- **Branch:** `research/506-s51-m2-map-refresh-audit-20261229`
- **Commit:** see `git log -1 --oneline` on this branch (this audit commit).
