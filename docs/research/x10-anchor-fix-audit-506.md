# Independent re-audit of `x10-anchor-506.md` after R-A8, R-A10--R-A12 (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit research note, PASS per item; no new decoder is
claimed here, no lower bound, no milestone completion; not Lean-checked.**
Session 50, 2026-12-14, branch `research/506-s50-x10anchorfixaudit-20261214`,
based on `research/506-s50-x10anchorfix-20261213` at `65bfe302` (which already
merges `origin/optimal-noisy` at `fb663a51`). The re-audited note is
[x10-anchor-506.md](x10-anchor-506.md); I wrote none of it.

Companion finite verifier:
[`verify_506_x10_anchor_fix_audit.py`](verify_506_x10_anchor_fix_audit.py)
(standard library and `fractions.Fraction` only; exact integer/`Fraction`
arithmetic; no randomness; no floating point in any decision; 243 recorded
checks). It does not import or copy the author's verifier
(`verify_506_x10_anchor_fix.py`) or the auditor's verifier
(`verify_506_x10_anchor_audit.py`); every quantity is recomputed from the
definitions of the note.

Labels: **proved** (argument from imported statements), **verified finite**
(exact bounded computation; evidence only), **open**, **conjecture** (labelled).

## 0. Verdicts

| Item (packet order) | Verdict | Exact repair |
|---|---|---|
| `p_loc` exact value for `L >= 17` | **PASS** | none; independently recomputed as `2019089894973348173767/2621440000000000000000 = Q^16 * 7/4 = 0.770221...` |
| `p_loc` at `L = 16` (`S = A^15 C`) | **PASS** | none; `p16 = q^16 + 15 q^14/3600 = 13583113658309030057/30720000000000000000 = 0.442158... < 1/2` |
| `p0` exact value (non-anchor mean) | **PASS** | none; `p0 = A_1 + 1/20 = 4895006685782884121/81920000000000000000 = 0.059753... < 1/16` |
| KL / binomial-tail step, `exp(-n/7)` | **PASS** | none; `D(1/2||p_loc) >= D(1/2||3/4) >= 1/7`, all exact rationals |
| Anchor-union closure at `n/4` for all `L >= 17` | **PASS** | none; boundary at `L=17,u=3` verified exactly, monotone in `L` and `u` |
| Four-term error sum `= 2^-u` | **PASS** | none; `2^-(u+1)+2^-(u+2)+2^-(u+3)+2^-(u+3) = 2^-u` |
| Each term's event bounded at `N_q = 4L(u+2)` | **PASS** | none; multiplicity, true anchors, non-anchor union, located tail, consensus all close at the boundary |
| Theorem A' (slice `P`-sound on `H^(16)`) | **PASS** | none; consensus argument (R-A5) unchanged by R-A10--R-A12 |
| Theorem B (audited pair obstructions) | **PASS** | none; exact means and locator failure unchanged |
| Worst-case `O(nL)` | **PASS** | none; R-A8 binary search over 16 sorted anchor values |
| `L = 16` refutation vs. merged items | **PASS** | none; nothing merged relies on `L = 16` being `(P-complete)`; gap-map O4/O5 stay OPEN |
| Audit's original `FAIL` verdicts stay visible | **PASS** | none; audit Section 0 verdicts unedited, repair recorded in audit Section 9 |

Overall: **PASS**. All independently recomputed values agree with the
repaired note; every concentration inequality closes at `N_q = 4L(u+2)` for
all `L >= 17`, `u >= 3`; the `L = 16` refutation is exact; nothing in the
merged `origin/optimal-noisy` is affected.

## 1. Scope and sources

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output). This re-audit works in the `X10'` slice `h = L`
(`B = L`), as the repaired note does.

Imports used by the repaired note (all imported audited, unchanged by this
re-audit):

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + audit | imported audited |
| (I-YARD) | `N*` monotone in `B`; `10^-8 L(u+ln L) <= N*(L,L,2^-u)` | composition3 `X5`(1)(3) | imported audited |
| (I-DEF) | the classes of Section 0 | x10-decoder-half + x10-remainder | imported audited definitions |
| (I-T16) | `E_k` classes, the order-16 branch, the remainder display after audit R1 | x10-t16 + audit PASS with repairs R1-R8 | imported audited |
| (I-REM) | the remainder display | x10-remainder + audit PASS with repairs R-1--R-4 | imported audited |
| (I-SPEC) | at `h = L` the own-length fibre is automatic; `C_506(L) = H_10(L)` | composition3 Section 1.1 | imported audited |
| (I-PU) | `S_U, S_U' in U \ E_16`, distinct classes, `D_16` equal | x10-pu-remainder + audit R-A1--R-A7 | imported audited |

## 2. Independent recomputation of `p_loc` and `p0`

### 2.1 `p0` (non-anchor mean, Lemma 3.2 / R-A12)

Recomputed from scratch: the per-distance mean `A_m` for `m` occurrences of
`c` in a non-anchor 16-mer `w`, plus the exact `c`-free surplus.

* `A_1 = Q^15 * M + 15 * Q^14 * M^2 = 799006685782884121/81920000000000000000`
* `A_2 = 2 * Q^15 * M + 14 * Q^14 * M^2 = 799006685782884121/46080000000000000000`
* `A_m = m * Q^(17-m) * M^(m-1) + (16-m) * Q^(16-m) * M^m` for `m >= 3`
* `c`-free surplus `= (1/20)^m` exactly for `m = 1..4` (and in fact for all
  `m`: each `c`-position contributes `3 * M = 1/20`, each non-`c` position
  contributes `Q + 3M = 1`)

Hence `p0 = A_1 + 1/20 = 4895006685782884121/81920000000000000000 = 0.059753... < 1/16`.
The old 16-window overcount `0.175750...` is strictly larger (verified
exactly). `A_2 + 1/400 < p0` and the `m >= 3` tail is below `p0`, so the
maximum is at `m = 1`. **PASS.**

### 2.2 `p_loc` (located probability, Lemma 3.5 / R-A11)

Recomputed two independent ways and cross-checked:

**(a) Inclusion-exclusion over the 2^16 window masks**, exact, for `L = 17..40`:
for a set `J` of window offsets with span `s`, the covered positions form one
cyclic arc of length `min(L, 16+s)`, so `P(all windows in J clean) = Q^min(L,16+s)`.
`p_loc(L) = sum_{non-empty J} (-1)^(|J|+1) Q^min(L,16+span(J))`.

**(b) Closed form for `L >= 31`**: with `a` (resp. `b`) the nearest corrupted
distance on the right (resp. left), in `{1,...,15}` or sentinel `16`,
`Pr[a=d] = Q^(d-1)P` for `d <= 15` and `Pr[a=16] = Q^15`. The surviving
offsets are `[16-a, b-1]`, non-empty iff `a+b >= 17`. Then
`P(a+b <= 16) = 1 - Q^15(1+15P)`, so `p_loc = Q * Q^15(1+15P) = Q^16 * 7/4`.

**Result:** both methods agree exactly:
`p_loc = 2019089894973348173767/2621440000000000000000 = Q^16 * 7/4 = 0.77022167014059...`
for every `L = 17..40` (and hence for all `L >= 17` by the closed form for
`L >= 31` plus inclusion-exclusion for `17 <= L <= 30`). `p_loc >= 3/4`.
**PASS.**

### 2.3 `L = 16`

`located_ie(16) = Q^16 = (19/20)^16 < 1/2` (all windows cover all positions).
For `S = A^15 C`, a read is located iff it is a rotation of `S`, with
probability `p16 = Q^16 + 15 * Q^14 / 3600 = 13583113658309030057/30720000000000000000 = 0.442158... < 1/2`.
Note `p16 > Q^16`: more reads are located than just the all-clean ones, but
still below half. **PASS.**

## 3. The `L = 16` refutation (Remark 3.7)

For `S = A^15 C in H_SING16` at `L = 16`: on the event `Ahat` is the 16
rotations of `S` (probability `>= 1 - 2^{-(u+1)}` at `n >= max(N_q, 315)`,
the `L = 16` anchor union closes exactly at `n = 320` for `u = 3`), a read is
located iff it is a rotation of `S`, with probability `p16 = 0.442158... < 1/2`.
Hence `P[n' >= n/2] <= exp(-n D(1/2||p16)) <= exp(-n/150)` (since
`D(1/2||p16) >= 1/150`, exact rational atanh bound), and `exp(-n/150) <= 2^{-u}`
once `n >= 105u` (using `ln 2 <= 7/10`). At `u = 3`, `n = max(320, 315) = 320`
and `320/150 = 2.133... >= 2.1 >= 3 ln 2`. At `u >= 4`, `n = 105u >= 64(u+2) =
N_q`, so the feasible set is nonempty. Then
`P(failure) >= 1 - 2^{-u} > 2^{-u}`, so ANCHOR is **not** `(P-complete)` at
`L = 16`. **PASS.** (This is a refinement, not a contradiction: the repaired
Theorem A covers `L >= 17`; `L = 16` is excluded.)

## 4. KL / binomial-tail step and `exp(-n/7)`

All KL lower bounds use the exact three-term atanh bound
`ln r >= 2(t + t^3/3 + t^5/5)` (no floating point):

* `D(1/4 || 43/100) >= 7/100` (true-anchor Chernoff)
* `D(1/4 || p0) >= 9/50` (non-anchor union)
* `D(1/2 || 3/4) >= 1/7`, via `ln(4/3) >= 2/7` (located tail domination)
* `D(1/2 || p16) >= 1/150` (`L = 16` refutation)

Since `p_loc >= 3/4` and `D(1/2 || x)` is decreasing in `x` for `x < 1/2`,
`D(1/2 || p_loc) <= D(1/2 || 3/4)` — wait: `D(1/2 || x)` for `x > 1/2` is
*increasing* in `x`, and `p_loc > 1/2`, so `D(1/2 || p_loc) >= D(1/2 || 3/4) >= 1/7`.
Thus `P[Bin(n,p_loc) < n/2] <= exp(-n D(1/2||p_loc)) <= exp(-n/7)`. At
`n = 4L(u+2)`, `n/7 >= (u+3) ln 2` for `L >= 17, u >= 3` (`40L(u+2) >= 49(u+3)`,
linear, checked at boundary and monotone). So the located tail is `<= 2^{-(u+3)}`.
**PASS.**

## 5. Anchor-union closure at `n/4` for every `L >= 17`

The non-anchor union requires
`nL exp(-9n/50) <= 2^{-(u+3)}` at `n = 4L(u+2)`, i.e.
`(18/25)L(u+2) >= (7/10)(u+3) + ln(4L^2(u+2))` (using `ln 2 <= 7/10`).

* Boundary `L = 17, u = 3`: `2^{floor(10*61.2/7)} = 2^87 >= 2^5 * 4 * 17^2 * 5`,
  verified exactly (enormous slack).
* Monotone in `u`: derivative `(18/25)L - 7/10 - 1/(u+2) > 0` at `L=17,u=3`
  and nondecreasing in `u` (the `-1/(u+2)` term increases).
* Monotone in `L`: derivative `(18/25)(u+2) - 2/L > 0` at `u=3,L=17` and
  nondecreasing in `L` (the `-2/L` term increases).

Empirically confirmed at `(L,u) = (17,3), (17,4), (18,3), (31,3), (40,3),
(100,3), (400,3), (1000,3), (1000,10), (43046737,3)`. So the anchor union
closes at `n/4` for **every** `L >= 17`, `u >= 3`, not just at the boundary.
**PASS.**

The other three concentration inequalities (multiplicity, true anchors,
consensus) were likewise checked at the boundary and across the same spread of
points, with exact monotonicity in `L` and `u`. All close at `N_q = 4L(u+2)`.
**PASS.**

## 6. Four-term error sum

`2^{-(u+1)}` (multiplicity, Lemma 3.4) `+ 2^{-(u+2)}` (anchor set, Lemma 3.3)
`+ 2^{-(u+3)}` (located tail, Lemma 3.5 via `exp(-n/7)`) `+
2^{-(u+3)}` (consensus, Lemma 3.6) `= 2^{-u}`, verified exactly for `u = 3..11`.
Each term's event is bounded at `n = 4L(u+2)`:
* multiplicity: `8 exp(-(n/L)(98/365)) <= 2^{-(u+1)}` via `1365u >= 2380`;
* true anchors: `16 exp(-7n/100) <= 2^{-(u+3)}` via `14L(u+2) >= 35(u+7)`;
* non-anchor union: as in Section 5;
* located tail: `exp(-n/7) <= 2^{-(u+3)}` via `40L(u+2) >= 49(u+3)`;
* consensus: `L exp(-(81/100)L(u+2)) <= 2^{-(u+3)}` via
  `(81/100)L(u+2) >= (7/10)(u+3) + ln L`.
**PASS.**

## 7. Theorem A', Theorem B, and `O(nL)` after the changes

* **Theorem A'** (slice `P`-sound on `H^(16)`, R-A5): the final inference uses
  the consensus over located reads (the 16 windows around `c_g` cover only 31
  positions), not the windows themselves. R-A10--R-A12 do not touch Theorem A';
  the consensus exponent `81/200` and the boundary check at `L=400,u=3`
  (`1215 > 3 ln 2 + ln 400`) are unchanged. **PASS.**
* **Theorem B** (audited pair `S_U`/`S_U'`): exact anchor means
  `15.534073668...n` and `0.280512929...n > n/4`, max-match locator failure
  `0.354368068... > 7/20`, marker-gap ratio `3249L/(L+59)^2` (`> 1` iff
  `L <= 3129`), lag-200 means `328/225` vs `44/75`. None of these depend on
  R-A10--R-A12. **PASS.**
* **Worst-case `O(nL)`** (R-A8): step 4 binary-searches the 16 sorted anchor
  values (deterministic `O(log 16)` per window, no hash table); counting,
  radix sort, localisation and consensus are all `O(nL)` word-RAM. **PASS.**

Repaired Theorem A (as re-verified): at `B = L`, `N_q = 4L(u+2)` (`u >= 3`),
`c_q = 6 x 10^8`, ANCHOR is `(P-complete)` on `H_SING16` for every `L >= 17`
with error at most `2^{-(u+1)} + 2^{-(u+2)} + 2^{-(u+3)} + 2^{-(u+3)} = 2^-u`,
worst-case `O(nL)` word-RAM. For `2 <= L <= 15` the chain check cannot pass;
`L = 16` is not `(P-complete)` (Section 3). **PASS.**

## 8. `N_q <= 6 x 10^8 N*`

`4(u+2) <= 6(u+ln L)` for `u >= 3, L >= 2`: for `u >= 4`, `4(u+2) <= 6u`;
for `u = 3`, `20 <= 18 + 6 ln L` since `ln L >= ln 2 >= 1/3` (exact atanh
lower bound `ln 2 >= 1/3`, verified). So `N_q = 4L(u+2) <= 6L(u+ln L) <=
6 x 10^8 * 10^{-8} L(u+ln L) <= 6 x 10^8 N*` by (I-YARD), for `B = L` and,
by `X5(1)` monotonicity, for every `B >= L`. **PASS.**

## 9. `L = 16` refutation vs. merged items

Nothing in `origin/optimal-noisy` (or any merged note) relies on `L = 16`
being `(P-complete)`: gap-map O4/O5 stay **OPEN** precisely because
`U ∩ H_SING16` is not known to be nonempty and no `A`-rich `SING` decoder is
known. The repaired Theorem A covers `L >= 17`; `L = 16` is excluded. No
merged statement is invalidated. **PASS.**

## 10. The audit's original `FAIL` verdicts stay visible

The audit note [x10-anchor-audit-506.md](x10-anchor-audit-506.md) Section 0
verdicts are **not edited**:

* Theorem A, `(P-complete)`: **FAIL as stated** (`2 <= L <= 15`), **PASS
  with repair** on the gap-map slice `L >= 400` — the repair extends this to
  `L >= 17`, and the original `FAIL` for `2 <= L <= 15` remains on record.
* Error `<= 2^-u`: **FAIL at `N_q = 3L(u+2)`** (`u = 3,4` multiplicity; `L =
  16` anchor union and located tail), **PASS with repair** for `L >= 400` —
  the repair extends this to `L >= 17` with `N_q = 4L(u+2)`, and the original
  `FAIL` at `N_q = 3L(u+2)` remains on record.

The repair is recorded in audit Section 9 (R-A8, R-A10--R-A12 applied) while
the Section 0 verdicts stand unedited. **PASS.**

## Ledger

- **Question.** Independently re-audit the repaired `x10-anchor-506.md`
  (R-A8, R-A10--R-A12): recompute `p_loc` and `p0` exactly, verify the
  `L = 16` refutation, the KL/binomial-tail `exp(-n/7)` step, the
  anchor-union closure at `n/4` for every `L >= 17`, the four-term error sum,
  Theorem A' / Theorem B / `O(nL)`, and confirm the original audit `FAIL`
  verdicts stay visible.
- **Result.** PASS per item. Independently recomputed:
  `p_loc = 2019089894973348173767/2621440000000000000000` (two methods agree,
  all `L = 17..40`), `p0 = 4895006685782884121/81920000000000000000 < 1/16`,
  `p16 = 13583113658309030057/30720000000000000000 < 1/2`, all KL bounds and
  concentration inequalities close at `N_q = 4L(u+2)` for all `L >= 17`,
  `u >= 3`; error sum `= 2^-u`; `4(u+2) <= 6(u+ln L)`; `L = 16` refuted;
  Theorem A', Theorem B, `O(nL)` unaffected; original audit `FAIL` verdicts
  visible and unedited. No gaps found; no repairs needed to the repaired note.
- **Epistemic class.** Independent re-audit note: exact finite verification
  (243 exact integer/Fraction checks; no floating point in decisions). The
  underlying theorems are analytical research notes, not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the `h = L` (`B = L`) slice; the
  audited imports of the repaired note's Section 1; `ln 2 <= 7/10` and
  `ln 2 >= 1/3` as exact rational atanh bounds.
- **Evidence.** `verify_506_x10_anchor_fix_audit.py` (243 checks), Sections
  2-10 above, cross-checked against `verify_506_x10_anchor_fix.py` (82 checks)
  and `verify_506_x10_anchor_audit.py` (140 checks), all passing.
- **Failed approaches.** None: every independently recomputed value agrees
  with the repaired note. The `cf_surplus(m) = (1/20)^m` identity holds for
  all `m` (not just 1..4); `p_loc` is genuinely constant for `L = 17..30`
  (verified by inclusion-exclusion), not merely asserted.
- **Recommended next packet.** Settle `U ∩ H_SING16` (witness or emptiness);
  the `A`-rich `SING` constellation statistic (Lemma 4.4's `3249L/(L+59)^2`
  is the quantitative obstacle); `P \ E_16` slice `(P-sound)`; `T_16 \ E_16`.
- **Branch and commit.** `research/506-s50-x10anchorfixaudit-20261214`, based
  on `research/506-s50-x10anchorfix-20261213` (`65bfe302`, with
  `origin/optimal-noisy` merged at `fb663a51`); signed commits per AGENTS.md.
