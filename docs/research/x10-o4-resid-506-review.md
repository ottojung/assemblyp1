# Independent audit of `x10-o4-resid-506.md`: the fixed-width blindness, the order-3 collision and the `NP1-home` `10`-mer obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4RS-1--R-O4RS-9**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-21, branch `research/506-s50-o4residaudit-20261221`, based
on `origin/research/506-s50-o4resid-20261221` at `b48a37b3` (signed target
commit) with `origin/optimal-noisy` (`5cc61a48`) merged first (it is an
ancestor of the target). I did not write the audited note and I did not reuse
its verifier code: my verifier is

[verify_506_x10_o4_resid_audit.py](verify_506_x10_o4_resid_audit.py)

(standard library only, exact integers and `Fraction`s; rolling base-4 window
multisets, correlations counted directly from sets, decks canonicalised over
every anchor, and exact whole-sentence pins of the note with `22`
statement-level mutations).

Audit target: [x10-o4-resid-506.md](x10-o4-resid-506.md) at
`origin/research/506-s50-o4resid-20261221` (`b48a37b3`), companion verifier
[verify_506_x10_o4_resid.py](verify_506_x10_o4_resid.py), and the O4/E22
entries of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed;
`n` iid uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The residual decoder statistic beyond the pair pattern: exact statement, `k`, parameters, side conditions; proof line by line; whether any claim says fixed-order statistics are obstructed for `RES \ H_R1`, and if so whether the obstruction is exact | **PASS with repairs R-O4RS-1, R-O4RS-2, R-O4RS-3, R-O4RS-4, R-O4RS-5, R-O4RS-8**. The two fixed-order obstructions are exact at their stated orders: every fixed-width `k`-mer spectrum with `k <= 400` fails on the block pair at `L = 2000` (Theorem 2.1(3) + Theorem 2.2), and the full order-`3` profile fails on the `Z_12` lift at `L = 2400` (Theorem 3.4). The note does **not** claim that all fixed orders are obstructed: order `k >= 4` is explicitly open (after R-O4RS-7). The primitivity proof had a wrong shift claim (R-O4RS-1), the `NP1-home` mismatch count was wrong at `q = 1,2,3` (R-O4RS-3), and the `Delta` formula and the sharpness sentence were off (R-O4RS-4, R-O4RS-5); all conclusions survive. |
| 2 | The `10`-mer classification on `NP1-home`, if used: exactness | **PASS**. The `p >= 30`, `L = p^3` pair of [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.4 (R-O4H-2 in force) lies in `NP1-home`: `L >= 2000`, `p | L`, `2p <= L`, `p <= H_max` (`p^2 ln L = 3p^2 ln p <= p^3`), one defect, background of minimal period `p`; the `p = 30` instance is recomputed exactly (equal `9`/`10`-window multisets, equal counts, distinct classes, `D_p = 2`). The selector-interface conclusion is exact: the listed word-side data are identical for the two classes, so no predicate of them is both sound and `(P-complete)`. |
| 3 | The `L in [400, 2000)` range is not claimed if not attempted | **PASS**. It appears only in the ledger's Question row; no theorem, Result bullet or Section 6 item claims it. |
| 4 | Every exact computation: rerun the verifier; recompute a meaningful part with own code | **PASS**. The packet verifier reruns at `208809` checks (default) and `209194` (`--long`), both totals now asserted (R-O4RS-9). My independent verifier reproduces the `Z_12` homometry, the scaling identity, the `L = 2400` and `L = 2000` pair statistics and memberships, all `401` blind widths plus the width-`402` separation, the `p = 30` instance, and a brute-force order-3 profile at `L = 48`: `6715` exact checks, about `21` s, `16` MB peak (`6721` with `--long`). No discrepancy. |
| 5 | Imports: every imported statement at its audited scope, in repaired form; no claim removed by an earlier audit reintroduced | **PASS with repair R-O4RS-6**. The ten imports are the merged statements with their repairs in force (`2 <= k <= L` for the family theorem, the marker/`9`-mer definitions, `RIG10` at Theorem 2.4's repaired scope, `NP1-home` from the np1 note). No removed claim reappears (the `M = O(1)` claim, the general `10`-mer clause, the `Psi_U` route and the one-defect rigidity are absent). The one interpretive input is the `REFL` reading (R-O4RS-6): F11 does not fix it, and the note now says so. |
| 6 | Failed approaches recorded, not used | **PASS**. Pair-only separation, `10`-mer plus fixed lags, `10`-mer classification on `NP1-home`, fixed-width spectra up to `L/5` and order 3 are recorded as refutations only; order `k >= 4` is recorded as open with the finite searches explicitly labelled evidence. None is used as a closure. |
| 7 | Scope: O4 and E22 OPEN, `(Info-Upper)` a conjecture, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, `sorry` or `admit` | **PASS**. Both gap-map entries stay `LABEL: OPEN`, `(Info-Upper)` is a conjecture, milestone 2 is not claimed, exactly `eps = 1/20` is used, and no `axiom`, `sorry` or `admit` occurs in the note or either verifier. |
| 8 | The verifier: counts pinned, every block failure fatal, exact parsing (not substring), non-vacuous; at least 10 further mutations including statement-level ones | **PASS with repair R-O4RS-9**. Every failure is fatal and the blocks are non-vacuous; the totals are now asserted. But `[H]` is a list of normalised substring pins: `19` of `22` statement-level note mutations survive it (3 are caught). My verifier's exact whole-sentence pins catch all `22`. The `--mutations` mode claimed by the note did not exist (the mutation block is default); the note is corrected. |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair R-O4RS-7**. The author's paragraph is labelled **unaudited**, cites the note, keeps O4/E22 **OPEN** and upgrades no label; its counts and membership summaries are accurate. Its "the surviving routes are whole-read" is narrowed (R-O4RS-7). This audit appends its own paragraph and `AUDIT-STATUS` below it. |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4RS-1-R-O4RS-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target note and its
verifier, and the merged sources it cites or that constrain it:
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3.2
with [composition3-audit-506.md](composition3-audit-506.md),
[x10-decoder-506.md](x10-decoder-506.md) Sections 2 and 6.2 with
[x10-decoder-audit-506.md](x10-decoder-audit-506.md),
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2 and 5.2
with [full-read-bl-anchor-reaudit-506.md](full-read-bl-anchor-reaudit-506.md),
[x10-o4-np1-506.md](x10-o4-np1-506.md) with its
[review](x10-o4-np1-506-review.md) (R-O4NP-1--9),
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--7),
[x10-o4-sep2-506.md](x10-o4-sep2-506.md) with its
[review](x10-o4-sep2-506-review.md) (R-O4S2-1--6),
[x10-o4-ho-506.md](x10-o4-ho-506.md) with its
[review](x10-o4-ho-506-review.md) (R-O4H-1--9),
[x10-o4-ho2-506.md](x10-o4-ho2-506.md) with its
[review](x10-o4-ho2-506-review.md) (R-O4H2-1--6),
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--7),
[x10-o4-adm-506.md](x10-o4-adm-506.md) with its
[review](x10-o4-adm-506-review.md) (R-O4A-1--6),
[x10-o4-pcomp-506.md](x10-o4-pcomp-506.md) with its
[review](x10-o4-pcomp-506-review.md) (R-O4PC-1--10),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with its
[audit](shared-verify-composition-audit-506.md), and
[x10-res-506.md](x10-res-506.md) with its
[audit](x10-res-audit-506.md) (F1-F15). I re-derived every new statement from
the read law and the quoted imports; no unaudited statement is used as a
premise in my checking.

Labels: **PASS** (the target's claim is correct at the stated scope),
**repaired** (wrong or incomplete as stated and narrowed to what is proved),
**computed exact** (exact bounded computation, evidence only).

## 2. The Result, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The fixed-width spectrum is blind on the piece | **PASS with R-O4RS-1, R-O4RS-5** | Theorem 2.1(3) is re-derived: for `t <= min_i g_i` no window meets two blocks and each block is met by `t + 3` windows, so the multisets agree. My rolling verifier confirms equality for **every** `1 <= t <= 401` at `L = 2000` and separation at `t = 402`. The primitivity proof is repaired (R-O4RS-1); primitivity is also computed exact. `S, S' in RES \ H_R1` is checked from the definitions (counts, `R1` under both readings, `H_ACAG^bal`, `NP1-home`, `A_dag`, `REFL` under its stated reading). |
| Order 3 does not separate the piece | **PASS with R-O4RS-4** | `D` and `D'` are exactly 3-homometric and not 4-homometric (ordered patterns); scaling by `200` preserves `m`-homometry for `m <= 3` (Lemma 3.1 re-derived and checked literally on `Z_60`); the labelled correlations of `M` inherit; the order-3 profiles agree. A sampled check at the real `L = 2400` (`243` entries) and a brute-force check at `L = 48` (`1081` offset triples) find no difference. |
| The positive side | **PASS with R-O4RS-4** | `S` uses three letters, `m_C = m_G = 6 <= 8`, `k = 8 <= 2400`, and `Delta = 50 + 200(D' - D)` is aperiodic (support `50 mod 200`, no nonzero period checked at every multiple of `200`); the family theorem (R-O4S2-1 in force) applies. The frontier is exactly `3` because order `4` already separates. |
| The `10`-mer classification on `NP1-home` is obstructed | **PASS** | Theorem 5.1: the imported pair lies in `NP1-home` and has equal `D_9`, `D_10`, counts and distinct classes, so the selector-interface payload cannot be both sound and complete. The `p = 30` instance is recomputed exactly. |
| What remains | **PASS with R-O4RS-7** | O4/E22 stay OPEN, milestone 2 is not complete, `(Info-Upper)` is a conjecture; the "surviving routes are whole-read" sentence is narrowed because order `k >= 4` is open. |

## 3. The mathematical audit

### 3.1 Theorem 2.1 (the block pair)

(3) is correct as proved (each block met by `t + 3` windows, no window meets two blocks, identical block multiset). (2) is correct: a rotation would identify the cyclic block-letter sequences `C C G G` and `C G C G`, impossible.

(1) as written claimed that the only nonzero letter-preserving shift is the shift by `2`, and that it forces `g_1 = g_2`, `g_3 = g_0`. Both statements are wrong: for `S` (`C C G G`) no nonzero shift preserves the letters, and for `S'` (`C G C G`) the shift by `2` preserves them and forces `g_1 = g_3`, `g_2 = g_0`. In both cases the forced equalities contradict the distinctness of the gaps, so the conclusion `r = 0 mod L` is correct; the proof text is repaired (R-O4RS-1) and the verifier computes the least periods exactly.

### 3.2 Theorem 2.2 and Corollary 2.3 (membership at `L = 2000`)

- Counts `(1984, 8, 8, 0)`: no multiplicity `1, 2, 3`, so `SING`, `C2odd`, `C3neq` are excluded under the recorded readings.
- `H_R1`: at `A^8` the non-loop out-multiplicity is `4` (`A^8C` twice, `A^8G` twice), so `R1mult` fails.
- `H_V`: `H_V ⊆ R1` for `L >= 100`; `R1` fails under the multiplicity reading and also under the distinct-edge reading (two distinct non-loop out-edges at `A^8`). The original inference from `R1mult` to the distinct-edge reading was not valid in general; repaired (R-O4RS-2).
- `H_ACAG^bal`: requires a `C`-block and a `G`-block of length `>= ceil(L/8) = 250`; every block has length `4`. (The class also has a fixed four-block shape, which `S` does not have.)
- `NP1-home`: `H_max(L) < 19` for `L >= 2000` (exact bracket `e^7 < 2000`, `2000/7 < 19^2`), and for a divisor period `q <= 400` we need `D_q(S) > 2`. For `4 <= q <= 400` the four positions before each block give `16` mismatches; for `q = 1, 2, 3` the counts are `8, 16, 24`. The original "`16` for every `q <= 400`" was wrong at `q = 1`; repaired (R-O4RS-3), conclusion unchanged.
- `A_dag`: every occurring `9`-mer has multiplicity at least `2` (the two blocks of each letter have identical all-`A` neighbourhoods), so no `9`-mer is unique and the admission fails.
- `REFL`: under the reading `[rev S]` in the pair class of `S`, a pair-equivalent reversal would force `N_d^{CG} = N_d^{GC}` for every `d`; these counters differ at a lag (and reversal swaps them). The reading is an interpretation, not a fixed definition (F11); the note now says so (R-O4RS-6).
- `H_10`: Theorem 2.1(1). Hence `S, S' in RES \ H_R1`.

Corollary 2.3 is then immediate: a statistic that is a function of one `W_t` (`t <= 400`) has the same value on two distinct classes of the piece.

The sharpness sentence was wrong: equality holds at `t = 401` too, and `402` is the first separating width (R-O4RS-5).

### 3.3 Theorem 3.4 (order 3 at `L = 2400`)

The proof chain is: exact `Z_12` 3-homometry -> Lemma 3.1 scaling (`q = 200 | 2400`) -> Lemma 3.2 labelled correlations -> Lemma 3.3 (I-PROF). Each step is re-derived:

- `D` and `D'` have equal ordered `m`-pattern multisets for `m = 1, 2, 3` and differ at `m = 4` (recomputed with permutations, and with a faithful all-anchor deck).
- Lemma 3.1: checked literally for all two-point tuples on `Z_60` (`q = 5`) and for sampled three-point tuples; the count over `x = qy + r` is the count over `y` for the unique admissible residue.
- Lemma 3.2: exact identity for the labelled correlations of `M = C u (C + sigma)` (with `C` and `C + sigma` disjoint).
- Non-congruence of `C` and `C'` follows from the residue argument; the words are therefore in distinct classes.

The membership items are recomputed exactly: counts `(2388, 6, 6, 0)`, no unique `9`-mer, `R1mult` fails (out-multiplicity `12` at `A^8`), `12` fold defects at every divisor `q <= 18`, `C`-`G` counts differ from `G`-`C`, primitive. No block of length `300` exists.

The `Delta` formula in Corollary 4.2 was `50 + 200(D - D)`; the correct multiset is `D' - D` (they differ: multiplicity `5` versus `6` at `0`). The aperiodicity itself is true and checked (R-O4RS-4).

### 3.4 Theorem 5.1 (`NP1-home`)

The pair is the audited one of [x10-o4-ho-506.md](x10-o4-ho-506.md) Theorem 2.4, whose statement (after R-O4H-2) gives `p | L`, `p <= H_max`, `D_p = 2`, equal `D_9`, `D_10`, counts, majority of minimal period `p` and distinct classes. The only new content is membership in `NP1-home`, which is exactly the `NP1-home` structural definition from [x10-o4-np1-506.md](x10-o4-np1-506.md) Section 2. The selector-interface conclusion is the repaired Theorem 2.7 argument (R-O4H-4): a predicate of the listed data gives `S` and `g` the same verdict, so it cannot be both sound and complete.

### 3.5 What is not claimed

No closure of E22 or O4, no order `k >= 4` separation or obstruction, no `L in [400, 2000)` decoder, no `B > L` statement, no general lower bound. The finite searches are evidence only. This matches the scope lock.

## 4. Exact computations and the verifier

Packet verifier rerun (after the repairs, which keep the count): `208809`
checks default (about `29` s here), `209194` with `--long` (about `100` s
here); both totals are now asserted in the script (R-O4RS-9). Every block
failure is fatal.

Independent verifier: [verify_506_x10_o4_resid_audit.py](verify_506_x10_o4_resid_audit.py),
`6715` exact checks default and `6721` with `--long`, about `21` s and
`16` MB peak (under the `1.5` GB limit), no shared code. It verifies, among
others: all ordered `m`-pattern multisets and all correlation tuples for the
`Z_12` pair at `m <= 3` and the failure at `4`; the literal scaling identity;
`j`-window equality for every `1 <= j <= 401` on the `L = 2000` pair and
separation at `402`; exact mismatch counts `D_q` (`8, 16, 24` at `q = 1,2,3`,
`>= 16` for `4 <= q <= 400`); all membership items; the sampled order-3
profile entries at `L = 2400`; and the `p = 30` instance.

Text pins: the audit verifier pins `30` whole sentences exactly (occurrence
counts asserted) and applies `22` statement-level note mutations, all
caught. The packet verifier's `[H]` is substring-based: of the same `22`
mutations, only `3` are caught and `19` survive. This is the recorded
limitation of the author's text pins (R-O4RS-9); exact parsing is supplied by
the audit verifier, not by the author's.

## 5. Imports, failed approaches and scope

Every import is used at its audited scope with its repairs in force. The one
interpretive input is the `REFL` reading (R-O4RS-6). No claim removed by an
earlier audit reappears. The failed approaches are recorded and not used.
Both gap-map entries stay `OPEN`; `(Info-Upper)` stays a conjecture; no leaf
is upgraded; milestone 2 is not complete; exactly `eps = 1/20`; no new axiom,
`sorry` or `admit`.

## 6. The gap-map update

The author's O4 paragraph is labelled **unaudited**, keeps O4/E22 **OPEN** and
upgrades no label. Its counts (`208809`/`209194`) and its membership summary
reproduce. The sentence "the surviving routes are whole-read" is narrowed
(R-O4RS-7) in this audit's paragraph; the paragraph's `L in [400, 2000)`,
`B > L` and `O4`/`E22` statements are accurate. No label is upgraded.

## 7. Ledger

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | Exactly the O4/E22 question at `eps = 1/20` with the slice and the two routes. |
| Result | PASS with R-O4RS-1--R-O4RS-5 | It summarizes the actual content; the repaired statements are the ones proved. |
| Epistemic class | PASS | Analytical note, exact bounded computation as evidence, not Lean-checked, unaudited at the target commit; the repaired note is unaudited. |
| Assumptions | PASS | Exactly `eps = 1/20`; the scope lock; the slice; the interpreted `REFL` reading now stated. |
| Evidence | PASS | Sections 2-5 and the verifier blocks; the counts reproduce. |
| Failed approaches | PASS | Recorded and not used. |
| Recommended next packet | PASS | The audit it names is this one; the remaining alternatives are the right ones. |
| Branch and commit | PASS | The branch is the target's, based on `origin/optimal-noisy` (`5cc61a48`). |

Overall for merge into `optimal-noisy`: **PASS with repairs R-O4RS-1-R-O4RS-9; the repaired note is unaudited, O4 and E22 stay OPEN, `(Info-Upper)` stays a conjecture, and milestone 2 is not complete.**
