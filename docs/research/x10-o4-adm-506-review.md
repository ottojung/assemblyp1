# Independent audit of `x10-o4-adm-506.md`: the `ADM` branch at tag `21` in the shared-verify selector and the `B = L` slice `(P-sound)` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4A-1--R-O4A-6**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-21, branch `research/506-s50-o4admaudit-20261221`, based
on `origin/research/506-s50-o4adm-20261221` (`b7f623c4`) with
`origin/optimal-noisy` (`f999ccd5`) merged first (it is an ancestor of the
target). I did not write the audited note and I did not reuse its verifier
code: my verifier is
[verify_506_x10_o4_adm_audit.py](verify_506_x10_o4_adm_audit.py) (standard
library only, exact integers and `Fraction`s, written from the definitions;
whole-statement pins with occurrence counts, statement-level mutations, and
pinned totals).

Audit target: [x10-o4-adm-506.md](x10-o4-adm-506.md) at
`origin/research/506-s50-o4adm-20261221` (`b7f623c4`: signed commits
`b5817bba` and merge `b7f623c4`), companion verifier
[verify_506_x10_o4_adm.py](verify_506_x10_o4_adm.py), and the O4/E22 entries
of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Registration of `ADM` (tag `21`) in the selector: exactly the audited `ADM` branch at `10^13 N*`, no hypothesis silently strengthened | **PASS with repair R-O4A-2**. The tag fit and the `(P-sound)` transfer are the audited ones (`VERIFY_u` at tag `21` accepts iff `VERIFY^{ADMG}_u` does on `ADMG` outputs; `C_0 = 2^205`/`2^210`, `c_q = 10^18`), and `s = 4` is admissible (`2^4 >= 8`). The `(P-complete)` summary said `10^13 N*` at `2^-u` with failure `2^-u`; the audited theorem is at `2^-v`, `v = u+3`, with failure `2^-v`. It is not used that way (the selector uses `N_q^G <= 10^18 N*(2^-u)` and `C_0 = 2^205`), and the summary is repaired. |
| 2 | The slice `(P-sound)` at `B = L` for all length-`L` truths: statement, proof line by line, exact constants, side conditions; the general `H_10` clause left open | **PASS**. I re-derived Theorem 3.1 from Definition 3.1 and the read law: `2 tau_L = beta/L`, `2 tau_P = beta^2/L`, the Bernstein coefficients `98/365`, `2401/25366800`, the union `4 + 16*2000 = 32004 < 2^16`, the gate `10^5 L(v+2) <= 10^13 N*` from `(I-YARD)` and `ln L >= 2`, the antipodal-once rule at `d = L/2`, the Fill rule and the `|U| = 0`/`{b}` cases, and the `2^205` conversion with `25*10^13 <= 2^205`. The guard is used only as a filter at `h = L`, so no guard soundness is needed. `H_adm(D)` is a proper subset of `H_10` and the general clause stays open. |
| 3 | The exact obstruction at `C = 2 x 10^15`: exact values and whether it blocks that constant | **PASS**. The shared-verify composition indeed has `C_0,q, c_q <= 1.4 x 10^13` and `C = 2 x 10^15` (its §4.2-4.3, Lemma 4.1: `125 * 1.4e13 = 1.75e15 <= 2e15`). `2^205 > 1.4e13`, `10^18 > 1.4e13`, `125*2^205 > 2e15`, `125*10^18 = 1.25e20 > 2e15`, `625*10^13 = 6.25e15 > 2e15`, the ratio is exactly `25/8` and the completeness quotient `62500`. Stronger than the displayed `125`/`625` route: at `delta = 2^-u`, monotonicity gives `N*(2^-u) >= N*(delta)`, so any `C < C_0 = 2^205` (or `C < c_q = 10^18`) fails; `2e15` is blocked regardless of the shift factor. |
| 4 | The `O(nL)` claim of the composed branch: cost arithmetic | **PASS**. `ADM` scans `6 D` statistics per anchor over at most `4` anchors, each costing at most `L` per read: `24 D n L <= 48000 nL` at `D <= 2000`, plus `nL` letter counts and `O(D+L)` placement; the per-lag cost is `L-d`, whose slack covers the placement, so `48001 nL` is a valid loose bound. The guard is `O(nL)`, the shared core is `O(|g| L) = O(nL)` under `n >= L`, and `k = 7` is constant, so the selector is worst-case `O(nL)` for `n >= 1` including output. |
| 5 | Every exact computation: rerun (default, `--long`), `254963`/`1895381`, `16/16`; recompute a meaningful part independently | **PASS with repair R-O4A-6**. The default count reproduces (`254963`), the recorded `--long` count does **not**: the target commit gives `1895521`, not `1895381`; the gap-map paragraph's `254823` was also wrong. `16/16` statement mutations are caught. My independent verifier recomputes the constants, the read law by literal enumeration, an exhaustive decoder census, the real-scale instances and the `m = 3` homometry. |
| 6 | Imports at their audited scopes in repaired form; the `m = 3` reflected triangle is homometric; the lag bound cannot grow with `L` in `O(nL)`; no removed claim reintroduced | **PASS with repairs R-O4A-1--R-O4A-4**. I checked the directly used rows against the merged sources: `(I-MEAN)`/`(I-LET-VAR)` (nonloc Lemmas 2.1/2.2), `(I-PAIR-VAR)` = `1002/L` (next Lemma 4.1), the guard constants `(2^29, 2^200)`/`2^205` (guard-long), `(I-ENV)`/`(I-SHARED)` (shared-verify §2-3), `(I-WIDE2)` (next GCW2/GSW2/REG2 with R2/R3), the `ADM` theorems with R-O4D-1--7 in force (`D = {1000, 2000}`, antipodal once, `m = 3` only), and `(I-REG)` tags `0`-`20` plus `21`/`22` (R-O4NP-9). No removed claim reappears (no `(MI)`/`(D1)` constants, no `Psi_U` route, no one-defect rigidity, no growing lag bound). |
| 7 | Failed approaches recorded, not used | **PASS**. The `2 x 10^15` registration attempt is recorded as the exact obstruction and not used; the repeated anchor is recorded as homometric at `m = 3`; the growing lag bound is recorded as outside the `O(nL)` budget. None is used as a premise. |
| 8 | Scope: O4 and E22 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/sorry/admit | **PASS**. Both entries stay `LABEL: OPEN`, the note says O4 and E22 are not closed, milestone 2 is not claimed, exactly `eps = 1/20` is used throughout, and `grep` finds no `axiom`, `sorry` or `admit` in the note or either verifier. |
| 9 | The verifier: counts pinned, block failures fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations | **PASS with repair R-O4A-6**. Counts: now asserted per mode (default `255018`, `--long` `1895576`, `--mutations` `255018`, both `1895576`); the target's recorded counts were wrong (item 5). Every `check` failure is fatal; there is no handler around the blocks. `[F]` is a semantic parser with per-token occurrence counts, not substring pins: `16/16` of its own mutations are caught, and `14` further statement-level mutations (slice bound, all-truths quantifier, `10^13` exponent, obstruction sign, work value, `m = 3`, `C_0`, family `k`, family `s`, `D` cutoff, `C`, `C_0^comp`, tag, keep-open) are all caught by my whole-statement pins. `[C]` is non-vacuous (`58620` words default, `533756` `--long`; five semantic mutants each fail) and `[D]`/`[E]` are literal instances. Limitation recorded: the author's pins are token-level, so a statement mutation that preserves every pinned token could survive; the exact statement parsing is supplied by my verifier. |
| 10 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4A-6**. The paragraph is labelled **unaudited**, keeps O4 and E22 **OPEN** and upgrades nothing. Its counts were wrong (`254823` and `1895381`); they are corrected to the measured target-commit values `254963`/`1895521` and the post-audit values `255018`/`1895576`, with the timings and memory updated. This audit appends its own paragraph and the `AUDIT-STATUS` below. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4A-1-R-O4A-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the merged sources it cites:
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3,
[shared-verify-composition-506.md](shared-verify-composition-506.md) with its
[audit](shared-verify-composition-audit-506.md),
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--7 in force),
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--7),
[x10-o4-np1-506.md](x10-o4-np1-506.md) with its
[review](x10-o4-np1-506-review.md) (R-O4NP-1--9),
[x10-o4-ho-506.md](x10-o4-ho-506.md) with its
[review](x10-o4-ho-506-review.md) (R-O4H-1--9),
[x10-o4-ho2-506.md](x10-o4-ho2-506.md) with its
[review](x10-o4-ho2-506-review.md) (R-O4H2-1--6),
[x10-o4-nonloc-506.md](x10-o4-nonloc-506.md) with its
[review](x10-o4-nonloc-review-506.md) (R1),
[x10-o4-next-506.md](x10-o4-next-506.md) with its
[review](x10-o4-next-review-506.md) (R1-R4),
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md), and
[x10-shiftmass-506.md](x10-shiftmass-506.md).
I re-derived every new statement of the target from the read law and the
quoted audited imports; no unaudited statement is used as a premise in my
checking. My verifier is a fresh implementation (own decoder, own census,
own read-law enumeration, own homometry and statement parser).

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The branch, exactly (Section 1, imported) | PASS with R-O4A-2 | The `ADM` home class, the `D(L)` convention, the antipodal-once rule, the `m = 3`-only narrowing and the `(P-sound)`/`(P-complete)` interfaces are the repaired audited ones. The `10^13` gate is stated at `2^-v` (repaired). `c_q = 10^18` and `C_0 = 2^205`/`2^210` match Lemma 7.1 and Theorem 7.2. |
| The slice `(P-sound)` re-derived (Section 3) | PASS | Theorem 3.1 is correct as stated for every `S in C_506(L)`, with the sharp `10^13` and the registered `2^205` forms. The constants and side conditions are those of Section 4 below. |
| The selector composition (Section 4) | PASS | Lemma 4.1: `(k+1)2^-u <= 2^-ti <= delta`; `125*2^205 <= 2^4148`; `125*10^18 <= 2^4148`; the gate and the guard completeness `2^4148/10^8 >= 4*2^29` and `(ti+7+ln L)/(t+ln L) <= 4`. Theorems 4.2/4.3 and Corollary 4.4 then follow with `k = 7` and `C = 2^4149`. |
| The exact obstruction (Section 5) | PASS with R-O4A-5 | All inequalities are exact; the soundness gap is between `2^161` and `2^162`, not `2^161.2...` (repaired). |
| What remains (Section 6) | PASS | `H_adm(D)` is a proper subset of `H_10`; the other pieces of E22, the non-`SING` parts, `L in [400, 2000)`, the general `H_10` clause and the `B > L` bookkeeping stay open. O4 and E22 stay OPEN and `(Info-Upper)` stays a conjecture. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | The O4/E22 question at exactly `eps = 1/20` with the #506 scope. |
| Result | PASS with R-O4A-2, R-O4A-5 | It summarizes the actual content; the `10^13` gate and the `2^161` gap are repaired. |
| Epistemic class | PASS | "Analytical research note ... not Lean-checked; unaudited" is accurate at the target commit; this audit is independent and the note remains unaudited. |
| Assumptions | PASS | Exactly `eps = 1/20`; the scope lock; `B = L`, `L >= 2000`; `D(L) in {1000, 2000}`; `u >= 3`; Definition P/V; the imports at their audited scopes. The `m = 3` and antipodal repairs are in force. |
| Evidence | PASS | Sections 2-5; the verifier's blocks [A]-[F] (counts in Section 6). |
| Failed approaches | PASS | The `2e15` obstruction, the `m = 3` homometry and the growing-lag bound are recorded and not used. |
| Recommended next packet | PASS | The right next steps: the residual outside `H_adm`, the `L in [400, 2000)` range and the `B > L` slice half. |
| Branch and commit | PASS | `research/506-s50-o4adm-20261221`, based on `optimal-noisy` (`a4662b04`, then merged to `f999ccd5`); signed commits per `AGENTS.md`. Historical base, not wrong. |

## 4. The mathematical audit

### 4.1 Registration at tag `21`

`ADMG_u` is `ADM` followed by `Psi_long_{u+3}` (Definition 7.1) and
`check_ADM` is the tag-`21` payload check of Definition 8.1. The transfer is
shared-verify Corollary 3.2: on `ADMG` outputs the shared `VERIFY_u` accepts
iff `VERIFY^{ADMG}_u` accepts, because the envelope passes (`|g| = L`,
`c = spectrum(g)` has support `<= L` and counts `<= L <= n+L+1` under
`n >= L`) and `check_ADM` is exactly "`ADM` recomputes `[g]` with certificate
`x` and `Psi_long` accepts". Both are fixed, deterministic, length-blind and
`O(nL)` (`48001 nL` for the `ADM` stage plus one `O(nL)` guard call). Tag
`21` is the decoder note's registered `ADMG` tag; R-O4NP-9 records that tags
`21` and `22` belong to audited notes.

The only strengthening was in the summary of the `(P-complete)` gate:
Theorem 5.1 of the decoder note is at `v = u+3`,
`N_q = 10^5 L(u+5) <= 10^13 N*(B,L,2^-v)`, failure `2^-v`. The target wrote
`10^13 N*` with failure `2^-u`, which would require the gate at `N*(2^-u)`;
since `N*(2^-v) >= N*(2^-u)` this does not follow. The selector never uses
that form: completeness at `(k+1)2^-u` uses `N_q^G = 2^29 L(u+3+b) <=
10^18 N*(2^-u)` (Lemma 7.1) and `C_0 = 2^205` for soundness. Repaired to the
audited form (R-O4A-2).

### 4.2 The slice `(P-sound)`

The good event is the decoder note's Definition 3.1 verbatim: all four
letters and all `16 D(L)` ordered pairs at every `1 <= d <= D(L)` within
`tau_L = 7/(15L)` and `tau_P = 98/(225L)`. The two exact identities
`2 tau_L = beta/L` and `2 tau_P = beta^2/L` make the nearest-integer recovery
of the multiplicities and of every scanned pair count unique (strict
half-spacing), which is Lemma 3.2. Bernstein with per-read variance `s/L`
gives the coefficients `98/365` (letters) and `2401/25366800` (pairs); at
`n = 10^5 L(v+2)` the pair exponent dominates `(7/10)(v+17)` for every
`v >= 3` (value `47.3...` at `v = 3`, slope `9.46...`), and the union is over
`4 + 16*2000 = 32004 < 2^16` statistics, so `P[E_v^c] < 2^-v`. The gate
`10^5 L(v+2) <= 10^13 N*` is `(I-YARD)` plus `ln L >= 2`.

On `E_v`: an anchor `x` with `m_x = 1` at `p0` places only true positions
(`N_d(x,y) >= 1` forces `S_{p0+d} = y`, `N_d(y,x) >= 1` forces
`S_{p0-d} = y`), the antipodal position is counted once at `d = L/2` (the
two counts are equal because `m_x = 1`), and positions are distinct. If
`U` is empty all positions are placed; if `U = {b}` the unplaced positions
are exactly the remaining `b`s and the Fill rule is sound. So on `E_v`
every `ADM` output is a rotation of the truth. `check_ADM` accepts only an
`ADM` output plus guard acceptance, hence a `VERIFY^{ADMG}`-accepted word
that is not a rotation has probability at most `P[E_v^c] <= 2^-v`. The
`2^205` form is `(I-SHIFT)` at `s' = 3` (factor `25`) with
`25*10^13 <= 2^205`. The general `H_10` clause is not touched: the theorem
is for all length-`L` truths at the slice, and `H_adm(D)` is a proper subset
of `H_10` (the far-marker word is primitive, hence in `H_10`, and outside
`H_adm`).

### 4.3 The obstruction at `C = 2 x 10^15`

The shared-verify composition's envelope and constant are exactly as quoted:
`C_0,q <= 1.4 x 10^13`, `c_q <= 1.4 x 10^13`, `C = 2 x 10^15`, checked by
`125 * 1.4e13 = 1.75e15 <= 2e15` (its Lemma 4.1). The `ADMG` constants are
`C_0 = 2^205` and `c_q = 10^18`, both far above `1.4e13` and above
`2e15`: `2^205 ≈ 5.14e61` and `10^18`. Since `N*(B,L,2^-u) >= N*(B,L,delta)`
for `2^-u <= delta`, the selector promise at `C N*` cannot dominate the
branch threshold `C_0 N*(2^-u)` unless `C >= C_0`, so `C = 2e15` is
impossible on its own. The note's displayed `125 * 2^205 > 2 x 10^15` and
`125 * 10^18 > 2 x 10^15` are the sufficient-route form of the same fact;
the sharp-slice display `625 * 10^13 = 6.25e15` with ratio `25/8` is exact.
The quotient `125*2^205/(2e15)` is between `2^161` and `2^162`; the
completeness quotient is exactly `62500`.

### 4.4 Work

For one anchor the decoder scans `3` letters in `2` directions at `D` lags,
each statistic costing at most `L` per read: `6 D n L`; four anchors give
`24 D n L <= 48000 nL` at `D <= 2000`. Letter counts are `nL`, placement and
the candidate rule are `O(D + L) <= O(nL)` at `n >= 1`, so the `ADM` stage is
`O(nL)` with the audited loose constant `48001`. The guard is `O(nL)`, the
shared core is `O(|g| L) = O(nL)` under `n >= L`, and the selector makes a
constant `k = 7` calls and verifications. The composed branch is therefore
worst-case `O(nL)` for `n >= 1`, including preprocessing and output.

## 5. Scope

The note keeps every distinction: the read law and the merged definitions are
source facts, the Section 1.2 table is audited imports, Sections 2-5 are
proofs here, the verifier is finite evidence, and Section 6 is open. It
claims no general lower bound and no milestone completion. O4 and E22 stay
OPEN, no leaf is upgraded, `(Info-Upper)` stays a conjecture, exactly
`eps = 1/20` appears, and there is no axiom, `sorry` or `admit` in the note
or the verifiers. The `m = 3` homometry, the merged `D(L)` convention and the
antipodal-once rule are the repaired forms; the lag bound is fixed at
`D(L) in {1000, 2000}`, which is what makes the `O(nL)` budget possible, and
the note does not claim a general impossibility for growing lag bounds.

## 6. The verifiers

**The author's verifier.** At the target commit:
`OK: 254963 exact checks passed` (3.8 s, 16.7 MB), `OK: 1895521 exact checks
passed` with `--long` (42.8 s, 16.6 MB), `16/16` statement mutations caught.
The gap-map paragraph recorded `254823` and the commit message and gap map
recorded `1895381`; neither `--long` number reproduces and `254823` is not the
default count either. After the audit repairs:
`OK: 255018` (default and `--mutations`), `OK: 1895576` (`--long` and
`--long --mutations`), all four totals now asserted by the verifier itself.
The blocks are genuine exact computations, every failure is fatal, and `[F]`
parses the note semantically with exact occurrence counts; its remaining
limitation is that the pins are tokens, not whole statements.

**My verifier.** `python3 docs/research/verify_506_x10_o4_adm_audit.py`:
`OK: 13370 exact checks passed` (11.8 s, 25.3 MB), `OK: 35690` with
`--long` (11.6 s, 25.0 MB); both totals are pinned at the end of the run.
It shares no code with the author's. Blocks: [A] the constants and exact
inequalities (including `2^161 <= quotient < 2^162`, the `25/8` ratio,
`62500`, the `D` convention and the budget grid); [B] the read law by literal
enumeration at `L = 2, 3` with the mean formulas; [C] an independent
exhaustive census of `ADM` on exact counts for binary `L <= 8` and DNA
`L <= 5`, every `D <= L/2` (the `L = 2D` boundary included), soundness for
every word, completeness on `H_adm`, and a twice-antipodal mutant that fails
somewhere; [D] the antipodal `L = 2000` word, the `R-O4D-1` boundary at
`L = 4000`, the strictness witness against `WIDE2`, the far-marker exclusion,
and the `m = 3` reflected-triangle homometry at `L = 2000` for all `16`
ordered pairs and all lags (with a brute-force spot check); [E] the selector
arithmetic and the exact budget `(k+1)2^-u <= 2^-t` on the whole grid; [F]
whole-statement pins with occurrence counts and `14` statement-level
mutations, all caught; [G] the gap-map entry (O4/E22 OPEN, paragraph
labelled unaudited, counts quoted, no label upgrade).

## 7. The gap-map update

The target's paragraph is under O4, labelled **unaudited**, keeps O4 and E22
**OPEN** and upgrades no label. Its exact counts were wrong and are corrected
(R-O4A-6): the target commit measured `254963` (default) and `1895521`
(`--long`), and after the audit repairs the counts are `255018` and
`1895576`. The timings and peak memory are updated to the measured values
(about 4 s / 43 s, about 17 MB). This audit adds a dated paragraph and the
`AUDIT-STATUS` below it; the O4 label itself is unchanged.

## 8. Repairs applied

* **R-O4A-1.** Section 4.1: `s = ceil(log2(k+1)) = 4` is replaced by
  `s = 4 (2^s >= k+1)`. For `k = 7`, `ceil(log2 8) = 3`; `s = 4` is the value
  kept from the current composition and satisfies the actual requirement
  `2^s >= k+1` (composition3 Section 2.2). Dated repair note in the note.
* **R-O4A-2.** The first Result bullet and the `(I-ADM-C)` row now state the
  audited gate `N_q = 10^5 L(u+5) <= 10^13 N*(B,L,2^-v)` with failure
  `2^-v <= 2^-u` (`v = u+3`), not `10^13 N*` at `2^-u` with failure `2^-u`.
* **R-O4A-3.** The `(I-SHIFT)` row now states the correct factor `25` at
  `s' = 3` (`125` is the factor at `s' <= 5`).
* **R-O4A-4.** Section 4.1: `k = 6` at `400 <= L < 2000` is corrected to
  `k = 5` (`PAIRWG2` and `ADMG` are both gated at `L >= 2000`); the
  `(I-CUR)` row is aligned to `k = 6` at `L >= 2000`, `5` at
  `400 <= L < 2000`, `2` below `400`.
* **R-O4A-5.** Remark 5.2: `2^161.2...` is replaced by the statement
  `2^161 < 125*2^205/(2*10^15) < 2^162` (the logarithm is about `161.14`).
* **R-O4A-6.** The gap-map counts `254823`/`1895381` are corrected to the
  measured target-commit `254963`/`1895521` and the post-audit
  `255018`/`1895576`; the author verifier's totals are now asserted per
  mode. The recorded `--long` count `1895381` (commit message and gap map)
  does not reproduce.

## 9. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic statements are checked as proofs plus exact finite instances;
the general statements rest on the audited imports at their scopes. The
`ADM` decoder is checked exhaustively only at small scale and at the
displayed real-scale instances; the class containment `WIDE2 subset H_adm` is
the imported general proof, sampled exactly at the boundaries. The `m = 3`
homometry is one exact instance plus the general `m = 3` argument; no other
multiplicity is claimed. No general lower bound and no milestone completion is
established.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4A-1-R-O4A-6 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.
