# Independent re-audit of the repaired `R2_open'` `W*` note (#506 milestone 2, `X8'`, `L >= 400`)

Status: **independent re-audit**, session 49, 2026-12-12, branch
`research/506-s49-r2wreaudit-20261212`, based on `origin/optimal-noisy` at
`7d4c4d4e`. I wrote neither the audited note nor its repair. Audited objects:
`docs/research/r2-open-wstar-506.md` and
`docs/research/verify_506_r2_open_wstar.py` at `a17d8102` on
`origin/research/506-s49-r2wfix-20261212` (repair commit, verifier commit
`9fd1a050`, based on `b6daa59a`). The first audit is `6235ee6` on
`origin/research/506-s49-r2waudit-20261212`
(`docs/research/r2-open-wstar-audit-506.md`). Exactly `epsilon = 1/20`
throughout; no other noise rate is considered. No Lean, no manuscript change,
no milestone completion. **Full `X8'` and milestone 2 remain open.**

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every finding of the first audit is repaired | **PASS** for all ten sub-items (Theorem 3.2 all `k`, quantisation citation, `W*` quantifier, `F_L` `Theta` only at `h_T = 2L+1`, sparse lower only, family upper, `p_S != p_T`, Proposition 6.1, `beta` census, Block J); Sec. 2 below |
| 2 | The new item-6 reduction | **PASS for `F_L`; scope correction for general letter-matching pairs** (Sec. 3): it is correctly called a reduction, not a decision, but `g = Omega(H)` / bounded reduced lengths is not what the proved bound gives in general (comparable reduced lengths is) |
| 3 | No new error; nothing open called proved; no impossibility | **PASS** with the Sec. 3 scope slip; every status is `NOT DECIDED`/`PARTIAL`/`NOT CONSTRUCTED`/`OPEN`, and the `L = 12` finite finding is explicitly not an impossibility of the list route |
| 4 | Verifier runs and is exact (2138); float labelled; numerals; merge safety | **PASS**: the repaired verifier prints 2138 exact checks and an independent count of its `check()` calls is also 2138; block J ratios are labelled float evidence; my independent verifier reproduces every key numeral and all nine ratios; the four branches merge cleanly into the tip with no merge commits in their ranges |

Headline: **the repair addresses every finding of the first audit, and I found
no new error in any theorem, import or status.** The one new imprecision is a
general-letter-matching sentence in the new Sec. 5.1 whose conclusion is
correct in the `F_L` case it immediately specialises to. `W*` is still not
decided in general, the list is still not constructed, and no impossibility
is claimed.

## 1. Method

I read the first audit in full, then the repaired note and verifier at
`a17d8102`, and the imports at their audited scopes on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock),
[r2-open-rivals-506.md](r2-open-rivals-506.md) with
[r2-open-rivals-audit-506.md](r2-open-rivals-audit-506.md),
[r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) with
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md)
(the lcm theorem), [r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md)
with [r2-low-distance-unequal-audit-506.md](r2-low-distance-unequal-audit-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) (Proposition 4.1),
[composition3-promise-506.md](composition3-promise-506.md) (Definition P/V,
`X5(2)`, `X5(3)`), and
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(`VERIFY_u`). I re-derived the analytic claims from the definitions rather
than from the audited arithmetic, wrote an independent verifier
([`verify_506_r2_open_wstar_reaudit.py`](verify_506_r2_open_wstar_reaudit.py)),
ran the repaired verifier separately, and counted its `check()` calls by
wrapping the function rather than trusting the printed total. No verdict
rests on agreement between agents.

## 2. Item 1: the first audit's findings, one by one

**(1a) Theorem 3.2 for every `k >= 1`.** **PASS.** The new case split is
correct. If `k+2 >= L/48`, the audited lcm bound gives
`C >= (98/225) g^2/H^4`, and
`(98/225)/(lambda^2/96) = 48 >= L/(k+2)` turns it into the theorem's target.
Otherwise `k < L/48 < L`, so `k^2 <= kL <= (k+1)L` and the `V_S` line
`L/4 + k^2 <= (k+2)L` holds. Both remaining cases (`V + L Delta` bounded by
`3(k+2)L` or by `3L^2 d`) re-derive with the stated constants. At `L = 400`
the split is `k = 6` versus `k = 7`; the audit boundary `k = 401` holds and
`k = 402` fails as recorded, and the lcm bound covers `k = 402` and
`k = 1000` (my verifier checks `k = 1..2000`).

**(1b) Quantisation citation.** **PASS.** The proof now cites Lemma 4.1 of
[r2-open-rivals-506.md](r2-open-rivals-506.md), which is the general
`d >= g/(2 h_S h_T)` lemma. The unequal note's Lemma 4.1 is the Bernstein mgf
lemma, and its Sec. 4 derives `d >= g/(4Lh)` only for `F_L`, exactly as the
first audit said.

**(1c) `W*` with an explicit quantifier.** **PASS.** Sec. 1 defines
`W*(S;R)` and `W*(H;R)` with the rival set, unequal length and non-rotation
conditions, and every later use names its truth/class and rival set. I found
no bare use of `W*` as an unscoped quantity.

**(1d) `F_L` `Theta` only at `h_T = 2L+1`.** **PASS.** The only `F_L`
`Theta` is `W*({F_L}; {h_T = 2L+1})`; for other `h_T` the note states the
lower bound only. The `h_T = 2L+1` rival set has no letter-matching member
because letter matching forces `2L | h_T`, so the mismatch lower bound covers
the whole set.

**(1e) Sparse truths: lower bound only.** **PASS.** The table and the short
answer give the lower bound for every sparse `S` and the `Theta` only for
`S = S_h` on slices containing the family rival.

**(1f) Upper bound attributed to the family truths `S_h`.** **PASS.** The
uniform upper bound is now explicitly "for the family truth `S_h`", with the
`h >= 2L`, `g | h`, `h+g < K` scope of the rivals note.

**(1g) `p_S != p_T` cited.** **PASS.** It is cited in Sec. 2 and in the
Theorem 3.2 proof, to
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
Proposition 4.1, which proves `p_S != p_T` for cross-length class pairs.

**(1h) Proposition 6.1.** **PASS as restated.** It is now a conditional
statistical statement on the single home class `{F_L}`, assumes
`List(Y) subset C_506 cap R2_open' cap {|T| <= B}`, and claims no
Definition-P branch. The error bound `2^{c'u} e^{-n c_W/(LB^2)}` follows from
the union bound and the Chernoff bound at `n = (c'+1)(ln 2) u L B^2/c_W`.
`(P-sound)` over all truths and the `VERIFY_u` certificate are named open.
The paragraph "not Definition P" is correct: `(P-sound)` quantifies over every
truth `|S| <= B`, and the proposition only handles the home-class element.

**(1i) The `beta` census.** **PASS.** It is explicitly withdrawn and not
replaced; no "`L <= 16`" sentence survives. The exact `L = 12` survivor
remains as a finite finding.

**(1j) Block J.** **PASS.** The read law is now
`R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)`; I re-derived the integer
form `57^L R = 57^{L + eq - nA}` and checked it against the exact `Fraction`
definition for several words. The audit counterexample is exact:
`w = AC`, `L = 2`, `y = AA` gives `S_w = 2/57`, while the old formula gives
`114`. My own Chernoff computation reproduces all nine ratios:
`52.93968, 68.26185, 84.10069`; `18.59518, 33.95112, 54.05045`;
`13.84053, 13.70413, 13.64289` (the note quotes four digits). The old ratios
appear only in the explicit withdrawal. The smallest corrected ratio is
`13.64289`, so "at or above `13.64`" is literal, and it is evidence only.

## 3. Item 2: the new Sec. 5.1 reduction

**PASS for `F_L`; the general letter-matching phrasing needs a correction.**

*What is correct.* The section is explicitly a reduction, not a decision
("This reduces the search but does **not** decide it"; "The lcm-scale
question stays **open**"), and in the `F_L` case it is right: letter matching
forces `2L | h_T`, the closure bound is `C >= 2lambda^4/h_T^2` with
`lcm = h_T`, and if `g = o(H)` the ratio to the lcm scale is
`2lambda^4 H^2/g^2 -> infinity`. Hence an lcm-scale pair for `F_L` needs
`g = Omega(L)` and `h_T = O(L)`.

*What is not correct in general.* The bound `C >= 2lambda^4/h_T^2` is the
`F_L` bound of closure Sec. 4.2 (it uses `freq_G(F_L) = 1/(2L)`). For a
general letter-matching pair the proved bound is
`C >= 2lambda^4/lcm^2` (closure Theorem 3.1 at `m >= 2`). Writing
`a = h_S/g`, `b = h_T/g` (coprime), the ratio of that bound to
`g^2/H^4` is `2lambda^4 max(a,b)^4/(a^2 b^2)`, which is at least
`2lambda^4` and grows only when `max(a,b)/min(a,b)` grows. So the necessary
condition is **comparable** reduced lengths, not bounded ones. The note's own
two-block family is a counterexample to the stronger reading: `a = L`,
`b = 2L-1` are coprime and both unbounded, `g = 2 = o(H)`, and the ratio is
`2lambda^4 (2L-1)^2/L^2 -> 8lambda^4`, a constant. My verifier checks the
arithmetic (`a = 1000`, `b = 1001`: ratio `< 1.02 * 2lambda^4`; `a = 1`,
`b = 1000`: ratio `> 10^6`). For `F_L`, `a = 1`, so comparable does mean
bounded and the note's `F_L` sentence is right.

This is a scope slip in a reduction, not an error in a theorem: the lcm-scale
question is still open either way, and the `F_L` conclusion used later is
correct.

## 4. Item 3: new errors, statuses, impossibility

No new error was introduced in any theorem, import or status. Theorem 3.2's
new branch, the `W*` definitions, the Proposition 6.1 restatement and the
withdrawal of the census all re-derive. Nothing open is called proved: the
statuses are `NOT DECIDED`, `PARTIAL`, `NOT FOUND, NOT EXCLUDED`,
`NOT CONSTRUCTED`, `OPEN`. No impossibility is claimed; the `L = 12` survivor
refutes a statistic-matching method only, and the note says it "does not
refute the list route".

Three minor residual points, none introduced by the repair:

1. **Rotation caveat in Proposition 6.1.** The union bound ranges over every
   list member `T != F_L`, but a rotation of `F_L` has `C = 0`, and
   Definition P treats returning a rotation as correct. The bound should
   range over list members that are not rotations of `F_L` (or the list
   should be a set of rotation classes); the equal-length lcm step also
   invokes closure Corollary 3.2, which is stated for `T` not a rotation of
   `S`. This caveat is inherited from Reduction 6.1.
2. **Block G label.** "letter `l1` distance `= 4/lcm`" is only the `C+G+T`
   part. The full letter `l1` distance is `8/lcm` (`A` contributes
   `-4/lcm`); the exact check is true but the label understates it.
3. **Remark 4.1 quantifier.** It says "every pair of length-`L` truths", but
   the two-point bound used excludes rotations; for a rotation pair `C = 0`
   and the displayed positive lower bound is false. It should say every
   non-rotation pair.

## 5. Item 4: verifier, numerals, merge safety

**Repaired verifier.** `python3 verify_506_r2_open_wstar.py` runs in about
one second and ends
`OK: 2138 exact checks passed (blocks A-I and the read-law checks in J), block J ratios are float evidence`.
Wrapping `check()` in a fresh import counts exactly 2138 calls, so the number
is not merely printed. Blocks A-I and the block-J read-law checks use
`int`/`Fraction`; the block-J ratios are float and are labelled evidence; no
theorem uses them.

**My verifier.**
[`verify_506_r2_open_wstar_reaudit.py`](verify_506_r2_open_wstar_reaudit.py)
(standard library only, imports no shipped verifier) runs 3931 checks in
about 1.3 seconds. It re-derives: `E_{q0} r^2 = 46327/855 <= 55`;
`C_1 = 115^2 * 4991250 = 66009281250`;
`lambda^2/192 = 49/10800`, `lambda^2/3072 = 49/172800`,
`lambda^2/768 = 49/43200`; `143498438 = ceil(115*2495625/2)`;
`30*55^3 = 4991250`; the `R2` inequality `(2L+1)^2 3136^L < L^2 3307^L` at
`L = 400`; the window-variance obstruction values `208.5`, `1/4`, `0` at
`h = 100`, `L = 50,99,100`; the exact read law against its Fraction
definition (the `AC/AA` counterexample and normalization); the `L = 12`
survivor with BEST count `58060800`, 35 windows, 33 vertices, maximum edge
multiplicity 10; the `G` quantum `1/lcm` and the full letter `l1` `8/lcm`;
and the nine float ratios above. Block F is float evidence only.

**Merge safety.** With `origin/optimal-noisy` at
`7d4c4d4e8ea7d6c29ec9050332383c6399994ddd`:

| branch | merge-base | merge commits in range | `git merge-tree --write-tree` |
|---|---|---|---|
| `origin/research/506-s49-r2wstar-20261212` (`b6daa59a`) | `5e477498` | 0 | exit 0, tree `6e771cc887e0d39c18134e0db430a508e512f477` |
| `origin/research/506-s49-r2waudit-20261212` (`6235ee6`) | `208f4e8` | 0 | exit 0, tree `c61ae578960e338100e49da7b1914662f0589d33` |
| `origin/research/506-s49-r2wfix-20261212` (`a17d8102`) | `5e477498` | 0 | exit 0, tree `df0732e870ade4b95de8ccf47a364feec20d540e` |
| this branch | `7d4c4d4e` (direct base) | 0 | exit 0 (linear non-merge commits on the tip) |

The three audited branches only add or edit `docs/research` files and do not
conflict with the tip. All commits are signed by the repository key
(`U` = good signature, unknown trust) under the Otto Jung identity.

## 6. Findings

1. **Minor, new (scope):** Sec. 5.1 states the letter-matching reduction for
   general pairs but proves it for `F_L`; the general bound forces comparable,
   not bounded, reduced lengths. The `F_L` conclusion is correct.
2. **Minor, pre-existing:** the Proposition 6.1 union bound does not quotient
   rotations (Sec. 4.1 above).
3. **Minor, pre-existing:** the Block G `l1` label and the rotation
   quantifier of Remark 4.1.

## Ledger

* **Question.** Independent re-audit of the repaired `R2_open'` `W*` note at
  `a17d8102`: is every finding of the first audit (`6235ee6`) repaired, is the
  new Sec. 5.1 reduction correct, did the repair introduce an error or an
  overclaim, and are the verifier and the merge facts sound?
* **Result.** Yes on all ten first-audit findings (Theorem 3.2 for every
  `k >= 1` by the lcm/`V_S` split, the quantisation citation, the explicit
  `W*` quantifier, the `F_L` `Theta` at `h_T = 2L+1` only, the sparse lower
  bound separated from the family upper bound, `p_S != p_T`, the conditional
  Proposition 6.1 on `{F_L}` with `|T| <= B`, the withdrawn census, and the
  recomputed Block J). The new Sec. 5.1 reduction is correct for `F_L` and
  correctly labelled a reduction; for general letter-matching pairs the
  proved bound only forces comparable reduced lengths. No new error in a
  theorem, nothing open called proved, no impossibility. The verifier prints
  2138 exact checks (independently counted) and my 3931-check verifier
  reproduces the key numerals and all nine float ratios. All four branches
  merge cleanly into `origin/optimal-noisy` at `7d4c4d4e` with no merge
  commits in their ranges.
* **Epistemic class.** Independent re-audit: analytic re-derivations
  conditional on the audited imports at their scopes, exact finite
  computations in my own verifier, a separate run of the repaired verifier,
  and git merge tests. Block F is float evidence. No Lean.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `C_506`, `R2`, `R2_open'` as quoted; the audited lcm theorem with
  cross-length `p_S != p_T`; the audited Bernstein/Chernoff lemmas with the
  Lemma 4.3 repair; Definition P/V and the shared `VERIFY_u`; `X5(2)` and
  `X5(3)`.
* **Evidence.** Secs. 2-5;
  [`verify_506_r2_open_wstar_reaudit.py`](verify_506_r2_open_wstar_reaudit.py)
  (3931 checks, block F float only); the repaired verifier run separately
  (2138 exact checks, independently counted); the `git merge-tree` table.
* **Failed approaches.** Using `C >= 2lambda^4/h_T^2` for general
  letter-matching pairs (it is the `F_L` bound; the general lcm bound gives
  only a constant factor when reduced lengths are comparable); treating the
  printed BEST quotient as an integer count for every spectrum (it can be
  non-integral when the fibre contains imprimitive words; only the value-1
  implication is used); looking for the withdrawn `beta` census (nothing
  reproducible remains).
* **Recommended next packet.** (i) Requalify Sec. 5.1 to comparable reduced
  lengths and look for the lcm-scale pair there (the two-block family is the
  natural first test). (ii) Quotient rotations in Proposition 6.1's union
  bound. (iii) Correct the Block G label and the Remark 4.1 quantifier.
  (iv) Continue on `W*` for clustered truths or letter-matching pairs at
  comparable reduced lengths.
* **Branch and commit.** `research/506-s49-r2wreaudit-20261212`, based on
  `origin/optimal-noisy` at `7d4c4d4e`; this note and the verifier are
  committed on the branch (signed), not merged.
