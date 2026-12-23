# Independent audit of `x10-o7-foblind-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7FOB-1

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27 keeps its label; no milestone completion.** Session 50, 2026-12-23, branch `research/506-s50-o7foblindaudit-20261223`, based on `origin/research/506-s50-o7foblind-20261223` at `e7df799b` with `origin/optimal-noisy` merged in. I wrote none of the audited material and reused none of its code: my independent exact verifier is [verify_506_x10_o7_foblind_audit.py](verify_506_x10_o7_foblind_audit.py) (standard library and `fractions.Fraction` only, no randomness, no floating point in any decision). Exactly `epsilon = 1/20`; no Lean.

Scope lock and benchmark: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue #506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate is considered. This audit proves no general lower bound, closes no leaf and does not claim milestone 2.

Labels: **PASS**, **PASS with repair**, **FAIL**; the repair is R-O7FOB-1, applied inline to the audited note with a dated marker.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Candidate class definition (§1): fixed finite-order-`R` class stated precisely (order independent of `L,h,S,g`; dependence only through order-`<=R` read/sample statistics / span-`<=R` union) and blindness notion matches the P-sound self-check interface | **PASS with repair** R-O7FOB-1 |
| 2 | Imported result citation (§2): Theorem FO-R, Corollary FO-L/8, Span-R, Marginal-q, Corollary R1/Theorem Blind cited at their audited scopes with correct hypotheses/parameters | **PASS** |
| 3 | Proposition/consequence (§3): logical consequence valid - FO-R gives the pair, Span-R/profile-equality gives identical transcript/output law for the stated class, blindness contradicts simultaneous completeness at `g` and soundness against `g` at truth `S` | **PASS** (after R-O7FOB-1 narrows §1 to the Span-R union-`<=R` condition) |
| 4 | Scope boundary (§3): does not refute order-growing-with-`L` / full-window / width-`L` / full-spectrum / likelihood-ratio checks, and does not close O7 or claim a lower bound/milestone completion | **PASS** |
| 5 | Classification/ledger (§4-5): labels honest (proved by citation to audited results; O7 remains OPEN; no new theorem/computation) | **PASS** |
| 6 | Scope/hygiene: O7 remains OPEN, no gap-map label upgraded, no merged theorem contradicted, no withdrawn claim reintroduced, exactly `epsilon=1/20` scope preserved | **PASS** |
| 7 | Verifier: no computation claim in the note requires one; independent audit verifier provided | **PASS** |

AUDIT-STATUS: <<Independent audit `o7foblindaudit-20261223` (2026-12-23), [x10-o7-foblind-506-review.md](x10-o7-foblind-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_foblind_audit.py](verify_506_x10_o7_foblind_audit.py), `OK (3418 exact checks)`, no shared code): overall **PASS with repairs** (R-O7FOB-1; O7 remains **OPEN**, E27 keeps its label): item 1 **PASS with repairs** (R-O7FOB-1 narrowed the candidate-class wording: the original "equivalently/more generally ... function of the empirical/noisy order-`<=R` profile" over-broadened beyond the Span-R union-`<=R` condition; the repaired class is exactly the Span-R/union-`<=R` class); item 2 **PASS** (FO-R/FO-L/8/Span-R/Marginal-q citations match the audited source statements, hypotheses and parameters, including R-O7BL-2); item 3 **PASS** (the blindness consequence is logically valid under the repaired union-`<=R` condition; quantifiers `every fixed R`, `every L >= max(128,8R)` correct); item 4 **PASS** (scope boundary explicit: does not refute order-growing-with-`L` / full-window / width-`L` / full-spectrum / likelihood-ratio checks; does not close O7 or claim lower bound/milestone completion); item 5 **PASS** (labels honest: proved by citation to audited results; O7 OPEN; no new theorem/computation); item 6 **PASS** (O7/E27 unchanged, no label upgraded, no merged theorem contradicted, no withdrawn claim reintroduced, exactly `epsilon=1/20`); item 7 **PASS** (no computation claim in the note; independent verifier checks cited-parameter claims and the blindness/boundary mechanism on a small explicit pair).>>

## 1. What was audited, and how

The target is [x10-o7-foblind-506.md](x10-o7-foblind-506.md) (session 50, 2026-12-23) at `e7df799b` on `origin/research/506-s50-o7foblind-20261223` (one file: the note). The instruction named `x10-o7-fo-r-506.md` as an additional read; no such file exists on `origin/optimal-noisy` or on the target branch (searched). The relevant FO-R source is [x10-o7-blind-506.md](x10-o7-blind-506.md) and its review [x10-o7-blind-506-review.md](x10-o7-blind-506-review.md), which the target note cites.

Read first on `origin/optimal-noisy` (tip `780785c5` locally / `6ac6b249` remote at audit time; merged into the audit branch): the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O7/E27 context in [m2-gap-map-506.md](m2-gap-map-506.md); [m2-stat-core-506.md](m2-stat-core-506.md) and its audit [m2-stat-core-506-review.md](m2-stat-core-506-review.md) (PASS with repairs R-M2ST-1--R-M2ST-5); [x10-o7-blind-506.md](x10-o7-blind-506.md) and its audit [x10-o7-blind-506-review.md](x10-o7-blind-506-review.md) (PASS with repairs R-O7BL-1--R-O7BL-3); the cited composition/shared-verify notes [composition3-promise-506.md](composition3-promise-506.md) (Definition P/V) and [shared-verify-composition-506.md](shared-verify-composition-506.md).

The independent audit verifier [verify_506_x10_o7_foblind_audit.py](verify_506_x10_o7_foblind_audit.py) was written for this audit (no shared code with any other 506 verifier). It prints `OK (3418 exact checks). peak RSS 12.1 MB` in under 2 seconds.

## 2. Item-by-item audit

### 1. Candidate class definition (§1) - PASS with repair R-O7FOB-1

The definition correctly states `R >= 1` fixed, independent of `L,h,S,g`, and that the order does not grow with `L`. It correctly names the Definition-V/shared-verify interface. The blindness definition ("law of its whole transcript/output is the same under `S`-reads and under `g`-reads") matches the Span-R conclusion and is the right notion for contradicting `(P-sound)` / completeness at a wrong candidate.

**R-O7FOB-1 (applied).** The original text said "dependence on the hidden truth factors through order-`<=R` clean/noisy statistics: equivalently, its queried coordinates have union `U` with `|U| <= R` (Span-R form), or more generally it is a function of the empirical/noisy order-`<=R` profile / any order-`<=R` marginal law." The "equivalently" is false and the "more generally" over-broadens beyond Span-R. A function of the *whole* order-`<=R` profile family can query shapes whose union is `[0,L-1]` (for `R>=2`, shapes `{0,1}` and `{0,L-1}` already force a large union), so it is not covered by Span-R/Lemma Joint; FO-R gives equality of each order-`<=R` profile but not equality of the joint law over a union larger than `R`. The repaired text makes `|U| <= R` (Span-R form) the condition and lists only the safe included cases (single order-`<=R` shape; `q` order-`<=r` coordinates with `q(r-1)+1 <= R`; per-coordinate threshold tests on such coordinates). The excluded case "a statistic combining many order-`<=R` shapes whose union exceeds `R`, including the whole order-`<=R` profile family when that union is the full window" is stated explicitly.

This repair narrows wording only; it does not weaken the note's intended consequence (the fixed-finite-order route that was being considered is the Span-R/union-bounded route) and does not close O7.

### 2. Imported result citation (§2) - PASS

Checked against [x10-o7-blind-506.md](x10-o7-blind-506.md) (audited PASS R-O7BL-1--R-O7BL-3):

- **Theorem FO-R.** Hypothesis `L >= 32`, `1 <= R <= L`, `2^{L-1} >= L + (L-1) N_tot(R,L)`, `N_tot(R,L)=sum_{s=1}^{R} C(L-1,s-1)4^s`: matches source §0/§2 exactly. Conclusion (prime `h` in `(2^{L-2},2^{L-1})`, `S,g` in `C_506(L)`, distinct rotation classes, same-length, `P^J_S=P^J_g` for every `|J|<=R`, hence `gamma_R=0`, `q_S != q_g`): matches. The note correctly does not call the pair explicit.
- **Corollary FO-L/8.** `L >= 128`, `R=floor(L/8)`: matches source §2.1. The consequence "for every fixed `r>=1` and every `L >= max(128,8r)` there is an in-class same-length pair..." is the correct quantifier unpacking (since `floor(L/8) >= r`).
- **Theorem Span-R.** Union `<=R` condition, identical transcript/output law under `S` and `g`, `Pr_S[accept]=Pr_g[accept]`, consequence that a span-`R` branch complete at `g` is not `(P-sound)` against `g` at truth `S`: matches source §3.2/Corollary Span-Cert.
- **Theorem Marginal-q.** "Repaired R-O7BL-2" is cited; the note states the repaired direction (`Pr_S[accept] >= 1-2^{-u-1}` and `Pr_g[accept] >= 1-2^{-u-1}`), not the wrong original direction. The hypothesis `q(r-1)+1 <= R` matches.
- **Corollary R1/Theorem Blind context.** Corollary R1 is imported audited from b-gt-l-lemmaw2 (repaired/audited) as a different reflection-symmetry obstruction; Theorem Blind is the `R=4` case. Both accurate.

The verifier independently confirms the `N_tot` formula (enumeration for `L=2..9`, all `R`), the FO-L/8 hypothesis for `L=128..400`, fixed-`R` coverage for `R<=32` and `L<=200`, and Bertrand-interval prime witnesses for representative `L` including `32,40,64,80,128`.

### 3. Proposition/consequence (§3) - PASS

The proof is: take `L >= max(128,8R)`, apply FO-L/8 to get a FO-R pair (same prime length, distinct classes, identical order-`<=R` profiles, `q_S != q_g`), apply Span-R/Lemma Joint under the union-`<=R` condition to get identical transcript/output law, then derive the completeness-vs-soundness contradiction. This is valid given R-O7FOB-1.

Quantifiers are correct: "Fix any finite order `R >= 1` and any fixed-order-`R` check family..." then "for every `L >= max(128,8R)` there exists..." - the pair depends on `L,R` (as FO-R states: nonconstructive). The conclusion "cannot provide the shared `(P-sound)` clause ... uniformly over `C_506(L)` at that `L` (and in particular cannot be a general shared `(P-sound)` self-check for all `L>=2`)" is correctly scoped.

The completeness/soundness contradiction is the right one: completeness at truth `g` gives acceptance probability >= `1-2^{-u}` for a verified rotation of `g`; blindness transfers this to truth `S`; soundness at truth `S` against wrong candidate `g` requires <=`2^{-u}`; contradiction for `u>=2` (Definition P uses `u>=3`). The note's parenthesis states this.

No hidden assumption smuggled: the argument uses only the audited FO-R pair and Span-R/Lemma Joint, both at the cited scopes.

### 4. Scope boundary (§3) - PASS

The note explicitly excludes: order/union growing with `L` (full `L`-window spectrum, `r=L` aggregate, width-`L` studentised coordinates, full-window likelihood ratio); aggregated `r`-mer spectrum over all positions at `1 <= r <= L-1` on FO-R pairs (profile-determined in aggregate sense but specific FO-R aggregate separation OPEN, o7spec/o7prof/o7agg2 line); per-regime / non-fixed-order soundness arguments; reversal-invariant checks at every order (Corollary R1, different obstruction); and existence of some non-fixed-order shared self-check (OPEN, E27). It says "Not refuted..." and "remains open for them". This matches the source boundary in x10-o7-blind-506 §4/§6.

### 5. Classification/ledger (§4-5) - PASS

The note classifies the consequence as "proved by citation to audited results (FO-R/Span-R/Marginal-q, audited PASS R-O7BL-1--R-O7BL-3) plus the logical consequence stated in §3" and marks O7/E27 OPEN, no milestone completion, no general lower bound, no Lean. The ledger repeats this. No new theorem or computation is claimed. This is honest.

### 6. Scope/hygiene - PASS

O7 remains OPEN throughout. E27 keeps its label. No gap-map label is upgraded. No merged theorem is contradicted. No withdrawn claim is reintroduced (the note does not mention Theorem Q / Corollary M0-7 / Lemma SEP as open in the bad direction; it cites only audited results). Exactly `epsilon=1/20` is preserved in the scope lock line and in all statements.

### 7. Verifier - PASS

The note makes no new finite-computation claim; it says "This note adds no new computation and no new verifier" in §5. The independent audit verifier [verify_506_x10_o7_foblind_audit.py](verify_506_x10_o7_foblind_audit.py) is provided as required by the audit packet. It checks the mechanical claims that can be checked: `N_tot` formula by direct enumeration; FO-L/8 hypothesis for `L=128..400`; fixed-`R` coverage; Bertrand-interval prime witnesses; the union bound `q(r-1)+1`; the Span-R/Lemma-Joint blindness mechanism on an explicit small pair (`AACC`/`ACAC`, `L=3`, equal order-1 profiles, different read laws, same joint law on a union of size 1, different joint law on a union of size 2) and on the cited order-2 pair (`AACACC`/`AACCAC`, `L=4`); and the quantifier equivalence. It runs in under 2 seconds at 12.1 MB peak RSS.

## 3. Repairs made

- **R-O7FOB-1 (applied to [x10-o7-foblind-506.md](x10-o7-foblind-506.md) §1, 2026-12-23).** Narrowed the fixed-order-`R` candidate class: replaced the false "equivalently..." / over-broad "more generally a function of the empirical/noisy order-`<=R` profile / any order-`<=R` marginal law" wording by the actual Span-R condition (queried coordinate union `|U| <= R`). Listed the safe included cases and explicitly excluded whole-profile-family combinations whose union exceeds `R`. Updated the §3 proof sentence to say "queried coordinate union has size `<=R`". The consequence and scope boundary are unchanged.

## 4. Required checks

- `python3 docs/research/verify_506_x10_o7_foblind_audit.py` -> `OK (3418 exact checks). peak RSS 12.1 MB`.
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 1634 gap-map checks passed`.
- `python3 scripts/check-research-docs.py` -> `OK (research docs check passed)`.

## 5. Scope / non-claims

This audit does not close O7, does not prove or refute the existence of a non-fixed-order/order-growing-with-`L` shared `(P-sound)` self-check, does not prove a general lower bound, and does not claim milestone 2 completion. It only audits the route-clarification consequence recorded by x10-o7-foblind-506.md.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7FOB-1). O7 remains OPEN; E27 keeps its label; no milestone completion.**
