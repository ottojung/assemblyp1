# Independent audit: m2-stat-core-506.md

**Date:** 2026-12-23  
**Branch:** research/506-s50-m2stataudit-20261223  
**Base:** origin/research/506-s50-m2stat-20261223 (target 94619d76) merged with origin/optimal-noisy (tip cd1fbcf3, already ancestor)  
**Audit target:** docs/research/m2-stat-core-506.md and docs/research/verify_506_m2_stat_core.py at 94619d76  
**Scope lock:** exactly epsilon = 1/20 symmetric substitution; primitive circular singleton own-length L-spectrum fibre truths of unknown length h >= L >= 2; branching allowed; n iid uniform-start oriented reads of common length L; estimator gets neither h nor B; target N_A <= C N*(B,L,delta) uniformly in B >= L and 0 < delta <= 1/8; worst-case word-RAM O(nL) for n >= 1. No other noise rates, no general lower bound, no milestone-2 completion claim.

## Method

Independent read of the target note and its verifier, plus the cited source records on the merged branch: joint-input-linear-goal-506.md (scope lock), m2-gap-map-506.md sections/entries E03-E07,E09,E10,E12-E18,E20-E24,E26,E27,E29,E31-E38, composition3-promise-506.md (Theorem 3.1'', Definition P/V, Remark 3.3'', Proposition 5.1'', X5/X6' status table), composition3-audit-506.md verdicts (items 7,9 PASS), shared-verify-composition-506.md, dense-long-read-sound-506.md and dense-long-read-sound-audit-506.md (E09 source), and spot checks of cited obstruction notes (x10-o1-pair-506.md / review presence for S_401). No code was reused from the target verifier. Independent verifier: `docs/research/verify_506_m2_stat_core_audit.py` (standard library only; `--self-test` catches stale X6' P-sound-open and false YES mutations).

This is a documentary/source-status audit, not a re-proof of the underlying mathematical notes.

## Item verdicts

### 1. Section 1 main claim "NO, the statistical target is not known to be achievable"
**Verdict: PASS.**

The claim is supported by the cited conditional composition. Composition3 Theorem 3.1'' (repaired, audited PASS item 7) is explicitly conditional on X1',X2',X4,X5(1-4) and X6'-X10' on their full home classes with (P-complete) and (P-sound); composition3 states "Since `X6'`-`X10'` are not proved in general, this note proves no milestone." Gap-map entries E10/E13/E16/E18/E22/E23 remain OPEN for X7'-X10' full obligations. The note does not understate an existing proof: X6' is now PROVED-AUDITED (E09) but X7'-X10' remain open, so no unconditional estimator achieving the #506 statistical target is established by merged notes. The "unbounded running time" phrasing is conservative and correct (dropping O(nL) does not remove the open statistical clauses).

### 2. Section 1 "What is proved and audited"
**Verdict: FAIL as written, repaired (R-M2ST-1, R-M2ST-2).**

- X1'-X5 items 1-4 PROVED-AUDITED (E03-E07): **PASS**. E03-E07 are PROVED-AUDITED with matching statuses; E08 separately records X5(5) OPEN.
- X6' claim: **FAIL as written**. The target note said "(P-sound) is **OPEN**" for X6' and cited only projected-dense-prefix/dense-certified-prefix P-complete. Gap-map E09 (`dense-long-read-sound-506.md`, audit PASS with repairs) records X6' dense branch R4 as PROVED-AUDITED for both (P-complete) and (P-sound) on full H_6, conditional on audited #550/#551/#553 imports. The note's statement was stale/wrong. **R-M2ST-1** narrowed the note to the E09-backed full closure claim.
- VERIFY_u O(nL), not sound by itself (E26 / composition3-audit E26): **PASS**. E26 is PROVED-AUDITED; Def V states no soundness is assumed of VERIFY_u.
- O6 (H_conn) CLOSED (E24): **PASS**. E24 is PROVED-AUDITED; E25 records the E_15 Euler branch.

### 3. Section 1 "What is NOT proved" (X7'-X10' / P-sound)
**Verdict: FAIL as written, repaired (R-M2ST-2, R-M2ST-3).**

The per-branch open/full-home-class conclusions are directionally supported (E10/E13/E16/E18/E22/E23 OPEN), but the note made two wrong blanket/attribution claims:
- "Every (P-sound) clause outside the noted slices is open. No branch has a proved (P-sound) clause..." was false after E09 (X6' full P-sound proved) and also ignored PROVED-AUDITED P-sound arm/slice clauses (E12, E29, E31, E33, E35, E37). **R-M2ST-2** replaced this with a narrow accurate statement.
- The X7' line misattributed E31/E32 and E35-E38 and described the P-sound situation incorrectly. E31 is fixed-Q (P-sound), E32 fixed-Q (P-complete) on H_7^Q, E33/E35/E37 are arm (P-sound) clauses, E34/E36/E38 are P-complete/subclass clauses at stated scopes. **R-M2ST-3** corrected the attribution.

Checked residual/obstruction claims (supported by cited gap-map entries/notes, documentary level): X7' residual `lcm(varying) > 127L/128` / part (iv) D > n/4 untouched (E10/E33-E39 context); X8' R2_open no branch and natural sub-read interface provably impossible (E13, r2-open cited) / full-read frontier expensive (r2-full cited) — stated as cited note results; X9' W_R1 P-complete only, full R1 no branch (E16/E17) and c=2 chain gap / c>=3 not started as cited; X10' three decoder pieces missing and B>L P-sound open (E18/E22/E23), H_R1 slice closed (E19/E29), Psi_long guard half closed (E20), Psi_U refuted (E21), exact-window collision at L=2000 cited (x10-decoder/collision context). I did not re-prove these source-note theorems; statuses match gap-map entries and cited note labels.

### 4. Section 1 conditional status / Proposition 5.1''
**Verdict: PASS.**

Composition3 Theorem 3.1'' is conditional on X1',X2',X4,X5(1-4) and X6'-X10' on full home classes (composition3 §5.1); audit item 7 PASS. Proposition 5.1'' states no cross-length (US) separation is used and only X5(1)-(4) are used; audit item 9 PASS. The note's restatement matches this, including "X5 item 5 is OPEN and not needed by the theorem" (composition3 §4.5/§5.3). The note's "full home classes" / silent-misdecode warning is consistent with Remark 3.3'' and audit item 8.

### 5. Section 2 attempted proof / exact obstruction
**Verdict: PASS with repairs R-M2ST-2/R-M2ST-4 (scope of obstruction statement).**

The per-branch obstruction bullets distinguish proved/refuted/open states and cite concrete sources. R-M2ST-4 narrowed "obstruction is the open (P-sound) clauses..." to "remaining open (P-complete) and/or (P-sound) clauses..." because X7'-X10' also have P-complete/full-class gaps. No method obstruction is stated as a general lower bound. Specific checked points: S_401/triple-arm citation exists in x10-o1-pair note/review; r2-open impossibility is cited as Theorem 3.2 (source note present); Psi_long/SG-ALL is PROVED-AUDITED (E20) while Psi_U is REFUTED (E21); exact-window L=2000 collision is cited as a data/method obstruction, not a general lower bound. The shared (P-sound) O7 obstruction summary is supported by E27/gap-map O7 notes.

### 6. Section 3 leaf classification (O1-O7)
**Verdict: PASS with repairs R-M2ST-3/R-M2ST-5 (wording precision).**

- O1 ALGORITHMIC: **supported JUDGEMENT**. Evidence is combinatorial/residual-coverage (arm union incomplete, TB/part (iv) untouched) rather than a statistical impossibility; consistent with "O(nL) procedure unknown / proof missing" rather than "unbounded-time impossible".
- O2 ALGORITHMIC: **supported JUDGEMENT**. No positive branch on R2_open and cited natural-interface impossibility / expensive full-read frontier support algorithmic obstruction; note does not call it a lower bound.
- O3 STATISTICAL: **supported JUDGEMENT**. P-complete only on W_R1, no full R1 branch, P-sound untouched; classification as statistical is plausible but not a theorem.
- O4 ALGORITHMIC: **supported JUDGEMENT**. Missing decoder pieces / collision obstruction to those data methods; stated as method obstruction.
- O5 STATISTICAL: **supported JUDGEMENT**. Universal B=L slice P-sound unresolved despite many slices.
- O7 INTERFACE: **supported RECORD/JUDGEMENT**. Def P/Def V make P-sound a promise-certificate interface clause; composition3 Remark 3.3'' explains the interface nature. "Would disappear for an unrestricted estimator" is an interface observation, not a proof of an unrestricted estimator.

R-M2ST-5 fixed O1's garbled "tag-0 branch (P-sound) at 52500 C_eff is PROVED-AUDITED (E35-E38)" wording to the correct E31/E33/E35/E37 arm-soundness attribution.

### 7. Section 4 plain-words summary and ledger
**Verdict: PASS with repairs R-M2ST-1/R-M2ST-2/R-M2ST-4.**

After repairs, summary/ledger match sections 1-3: NO statistical target known, X6' closed, X7'-X10' open on full home classes, no M2 completion claim. Scope lock preserved (epsilon=1/20, length-blind, N_A <= C*N*, B>=L, 0<delta<=1/8, O(nL)). Ledger does not claim a new estimator, lower bound, or Lean.

### 8. Verifier docs/research/verify_506_m2_stat_core.py
**Verdict: PASS with caveats (no repair applied).**

Reran: `python3 docs/research/verify_506_m2_stat_core.py` prints `OK: all stat-core checks passed`. It is honest about scope (docstring says it checks note citation existence, label tokens in ENTRY blocks, and ledger fields). It makes no false "proved statistical target" claim.

Caveats: many checks are vacuous for this note's format because the note contains no `ENTRY` blocks, so the LABEL/STATUS/AUDIT-STATUS logic never triggers; alias map is dead code (never used); markdown-link existence and ledger-field substring checks are weak; it does not check the main NO claim, X6'/P-sound status, composition3 conditionality, or stale-claim absence. I did not modify it (it is the target artifact); the independent audit verifier `docs/research/verify_506_m2_stat_core_audit.py` covers those missing documentary checks and passes `--self-test` mutation checks.

### 9. Gap-map / scope hygiene
**Verdict: PASS.**

No gap-map file was changed and no gap-map label was upgraded. The note contains no `ENTRY` block. The X6' correction is consistent with existing gap-map E09 (already PROVED-AUDITED on optimal-noisy) and does not upgrade any OPEN leaf. No claim removed by earlier audits was reintroduced; no merged theorem contradicted. Milestone 2 is not claimed complete.

No gap-map AUDIT-STATUS entry was added because the target note did not add a gap-map entry; no gap-map label changed.

## Repairs made

- **R-M2ST-1:** corrected X6' status from stale "(P-sound) is OPEN" to PROVED-AUDITED full (P-complete)+(P-sound) on H_6 per gap-map E09 / dense-long-read-sound-506.md (audit PASS with repairs, conditional on #550/#551/#553).
- **R-M2ST-2:** removed the false blanket "No branch has a proved (P-sound) clause" / "every (P-sound) clause is open" claims; replaced with a narrow statement that X6' is closed and X7'-X10' remain open on full home classes while some arm/slice P-sound clauses are PROVED-AUDITED.
- **R-M2ST-3:** corrected X7' attribution to distinguish E31/E33/E35/E37 (P-sound arms) from E32/E34/E35/E36/E38 (P-complete/subclass clauses) at stated scopes.
- **R-M2ST-4:** narrowed section 2 obstruction sentence to "remaining open (P-complete) and/or (P-sound) clauses..." (X6' closed).
- **R-M2ST-5:** fixed O1 wording to remove garbled tag-0 P-sound attribution.
- Added a dated repair note in `docs/research/m2-stat-core-506.md`.

## Checks run

- `python3 docs/research/verify_506_m2_stat_core.py` -> `OK: all stat-core checks passed`
- `python3 docs/research/verify_506_m2_stat_core_audit.py --self-test` -> `OK: m2-stat-core audit checks passed` (includes stale-X6 and false-YES mutation catches)
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1624 gap-map checks passed`
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`

Overall for merge into `optimal-noisy`: **PASS with repairs** R-M2ST-1..R-M2ST-5 (stale X6'/P-sound and X7' attribution claims corrected in the target note; no gap-map label changed; M2 remains open).
