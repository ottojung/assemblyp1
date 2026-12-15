# Independent re-audit of the repairs to the `#506` milestone-2 `B > L` partial result: PASS with repairs

Status: **independent re-audit**, session 50, 2026-12-15, branch
`research/506-s50-bgtlreaudit-20261215`. I wrote none of the material
re-audited here. Re-audited source: `origin/research/506-s50-bgtlaudit-20261215`
at `534d6ec0`, whose base is `origin/research/506-s50-bgtl-20261215` at
`9f0b781b` with `origin/optimal-noisy` merged first (`04b7ede1`); the repairs
are commit `499392c1`, the audit note is
[b-gt-l-audit-506.md](b-gt-l-audit-506.md) and the audit's verifier is
`verify_506_b_gt_l_audit.py`. The two repaired notes are
[b-gt-l-map-506.md](b-gt-l-map-506.md) and
[b-gt-l-width9-506.md](b-gt-l-width9-506.md); the dated gap-map entry is in
[m2-gap-map-506.md](m2-gap-map-506.md) §O7 (added in `9f0b781b`).

My own checker (written from scratch for this packet; it imports no branch
verifier and shares no code with them):

    python3 docs/research/verify_506_b_gt_l_reaudit.py

Standard library and `fractions.Fraction` only; exact arithmetic; no
randomness; no floating point in any decision; **657 exact checks**, about
2.5 minutes. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate; no Lean; no milestone completion and no general lower bound claimed.

The three repaired statements were (a) "`h` is not recoverable from the read
law" (false on `C_506`), (b) "exact variance" (an upper bound), (c) Theorem C
stated without `L <= 1.6 x 10^6` and `u <= 64`.

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | (a) `h`-identifiability: repaired text everywhere, downstream uses, the collision reproduced, Theorem R(3) at its audited scope | **PASS with repair** (§1): all four spots scoped; no proof step uses the strong form; my collision is outside the class, consistent with Theorem R(3); the two width9 citations of Theorem R lacked the `(LA-L)` qualifier and are repaired |
| 2 | (b) variance: repaired text everywhere, nothing uses it as an equality | **PASS with repair** (§2): notes repaired; the gap-map entry still said "variance" and is repaired; my 12560-case enumeration has the bound strict in every case |
| 3 | (c) Theorem C restriction: everywhere, downstream uses | **PASS with repair** (§3): Theorem C and Lemma A carry it; the width9 ledger and the gap-map entry did not, and are repaired |
| 4 | Corrected union bound `(u+1) ln 2`, the range `L <= 1.6 x 10^6`, `u <= 64`, and failure beyond | **PASS** (§4): exact rational `ln 2` brackets; the range holds at its worst point; both claimed failures reproduce; the shipped width9 verifier's block C was stale and is repaired |
| 5 | `h_min(g_L) = L+6` and the `Psi_k` mass argument | **PASS** (§5): `h_min = L+6` for `L = 10..30`; the mass argument holds on 2545704 binary primitive pairs; the shipped verifier's block F checked a gcd, not `h_min`, and is repaired |
| 6 | `(B-1)^4` and `B >= 2L` restatements against their sources | **PASS** (§6) |
| 7 | No closure claimed; O7 stays OPEN | **PASS** (§7) |

After the repairs of §8 no item is FAIL. The audit's PASS-with-repairs
verdict stands: each of the three false statements is now scoped everywhere
it appears, and no downstream use relies on the stronger form.

## 1. (a) `h`-identifiability

**Where it appears after the repairs.** Map §5 ("`h` is not determined by
low-order marginals, nor by the width-`k` normalized spectrum; on `C_506` the
full read law does determine it"), the map ledger (same, with "Theorem R"),
width9 §2 remark ("determined by the full read law on `C_506` ... but not by
width-`k` marginals"), width9 §8 failed approaches (same). I searched both
notes and the gap map; no other sentence asserts non-recoverability. The
remaining "blind" statements are about spans (`Proposition E`) or about
length-blind algorithms, and are correct.

**Downstream uses.** None of the proof steps uses `h`-recoverability.
Theorem C's proof uses only `U >= h`, `m <= U` and the candidate's own
spectrum; the map §6 uses the weaker statement ("`h` itself" is not available
to a length-blind width-`k` argument). So the weaker statement is all that is
needed.

**My own collision (§0 of my checker).** At `L = 2`, with `K(a,a) = 19/20`,
`K(a,b) = 1/60`, I enumerated the literal read law
`q_S(y) = (1/h) sum_r prod_i K(S_{r+i}, y_i)` exactly over all 16 reads and
found `q_S = q_g` for `S = CACAAA` (`h = 6`) and `g = CACACAAAA` (`m = 9`);
both are primitive. I also decided class membership by exhaustive fibre
search over all words with the same letter multiset (the 2-spectrum forces
the letter counts, so this is exhaustive) and the same 2-spectrum:
the fibre of `CACAAA` among length-6 words has 9 words against 6 rotations,
and the fibre of `CACACAAAA` among length-9 words has 30 words against 9
rotations, so **neither is in `C_506(2)`**. This is a collision over
unrestricted primitive words, exactly the scope the repaired text claims, and
it does not contradict Theorem R(3), which is about class pairs. The merged
pair is re-derived the same way: `q_{AACC} = q_{AAACCCAC}`, `AACC` is in
`C_506(2)` (its fibre is exactly its 4 rotations) and `AAACCCAC` is not
(`S^2 = AACCAACC` lies in its fibre).

**Theorem R(3) at its audited scope.** Theorem R is "PROVED here modulo
`(LA-L)`" (psound-noncentral §3; `(LA-L)` is the audited unique-mer import of
nstar8 §3 Lemma A item 3). The map cites it "audited modulo `(LA-L)`". Width9
§2 and §8 cited it without the qualifier; §6 already had it. Repaired (Q1).
Finite evidence in my checker: over all class words of length `<= 7` at
`L = 2` there are 1384 distinct read laws and no law is shared by two
lengths, consistent with R(3).

## 2. (b) The variance is an upper bound

**Where it appears.** Width9 §0 Lemma A states
`Var(p_hat_w) <= (1/n) ((2k-1) alpha^{2k}/(L-k+1) + D_w/h)`; §2 proves the two
bounded terms; §8 says explicitly "an upper bound, not an equality". The
width9 §5 width-`L` analysis uses the *exact* second moment `E[T^2] >= 6 V^L/h`
and says the exact width-`L` variance "is not pinned" - that is a different
object and not the Lemma A bound. The gap-map entry still said "variance
`(1/n)(...)`" without "upper bound"; repaired (Q3). No other downstream use:
the union bound uses the bound as a bound.

**My own enumeration.** Binary truths `S` of length `h = L..6` for `L = 2,3`,
all `k <= L`, all `4^k` words `w`, under the literal read law: 12560 cases.
`E[p_hat_w] = D_w/h` exactly in every case, and
`Var(T_w) <= beta_k/(L-k+1) + D_w/h` holds and is **strict in all 12560**
cases. So the repaired statement is right and "exact variance" would be
false; the equality fails even in this small range.

## 3. (c) Theorem C's restriction

**Where it appears.** Width9 §0 Theorem C now assumes `u <= 64` and
`L <= 1.6 x 10^6` ("so that Lemma A's displayed condition holds, §2");
Lemma A's statement carries the same range. Two restatements did not: the
width9 §8 ledger ("(Theorem C) ... at `C_0 N*(B,L,2^-u)`") and the gap-map
entry ("decides exactly whether `p_k(g) = p_k(S)` (Theorem C)"). Repaired
(Q2, Q3). The map note does not state Theorem C. No downstream use needs
Theorem C outside the range: the gap map entry is a summary, and §6 of
width9 uses Theorem C only through the `p_L(g) = p_L(S)` + membership
reduction, which is proved independently modulo `(LA-L)`.

**Range arithmetic.** See §4. Outside the range nothing is claimed, and the
audit note says so ("the milestone needs all `L >= 2`").

## 4. The union bound and the range

**Exact `ln 2` brackets.** I used `ln 2 = 2 atanh(1/3)` with 40 terms and the
geometric tail bound
`2 x^{2N+1}/((2N+1)(1-x^2)) > 0` for a rigorous rational upper bound (and the
partial sum for a lower bound).

**The condition in the stated range.** The needed inequality is
`G ti/(32 (9 beta_k + L + b_k/12)) >= k ln 4 + (u+1) ln 2 = (2k+u+1) ln 2`.
The left side is decreasing in `L` (its denominator is `32(9 beta_k + L +
b_k/12)`) and increasing in `ti`; the right side is increasing in `u`. So the
worst case is `ti = 3`, `L = 1.6 x 10^6`, and checking all `k = 1..9` and
`u = 3..64` there covers the whole stated range. It holds at the endpoint
(exact `Fraction` comparison against the `ln 2` upper bound) - the tightest
case is `k = 9`, `u = 64`, with the left side about `58.6` against about
`57.5`.

**Failure beyond.** At `ti = 3`, `u = 200`, `L = 1.6 x 10^6`, `k = 9`, the
left side is about `58.6` and the right side `(18+200+1) ln 2` about `151.8`,
so the condition fails; at `L = 10^9`, `ti = u = 3` it fails as well (left
side about `0.094` against `22 ln 2` about `15.2`). Both use the `ln 2`
lower bound, so the failure is rigorous. The family `ti = u` passes at every
`u` for `L <= 1.6 x 10^6`: the base case `u = 3` holds and the slope
`G/(32(9 beta_k + L + b_k/12))` exceeds `ln 2` there.

**Shipped verifier.** `verify_506_b_gt_l_width9.py` block C still tested the
superseded `k ln 4 + u ln 2`. Repaired to `(2k+u+1) * 7/10` (using
`ln 2 < 7/10`); the check count is unchanged (8057) because the loop and
counts are unchanged. The map verifier is untouched (99 citation checks).

## 5. `h_min(g_L) = L+6` and the mass argument

**`h_min`.** `h_min` is the lcm of the denominators of `D_w/h` in lowest
terms. For the pair `S_L = A^(L+5) C` (`h = L+6`) and
`g_L = A^(L+12) C A^(L-2) C` (`m = 2L+12`) the normalized 9-spectra are
equal, so the denominators are equal. My checker computes
`h_min(S_L) = h_min(g_L) = L+6` for every `L = 10..30`. This is in fact
general: the window `A^8 C` (or `A^{L-1} C` when `L < 9`) occurs exactly once,
so `1/(L+6)` is one of the rationals and `h_min` is a multiple of `L+6`,
while `h_min` divides `h = L+6`. The old gcd numbers (1 for `S_L`, 2 for
`g_L`) are reproduced by my checker and are not `h_min`. The shipped
verifier's block F checked only that gcd; repaired to check `h_min` (Q4).

**Mass argument.** Theorem C's proof needs: if `p_S(w) = p_g(w)` for every
`w` in the support of `g`, then `p_S = p_g` everywhere. Summing over
`supp(g)` gives `1`, and `p_S >= 0` with total mass `1` forces `p_S = 0`
outside `supp(g)`. I checked the implication exhaustively on all binary
primitive pairs with `h, m <= 10` (2545704 pairs), together with the gap
chain `|p_S(w) - p_g(w)| in {0} union [1/lcm(h,m), 1]` and
`1/lcm(h,m) >= 1/(hm) >= 1/U^2 > 1/(2U^2)` for `h, m <= U`. No violation.

## 6. `(B-1)^4` and `B >= 2L`

* **Sharpened lower bound.** nstar-scale §2 Theorem A is stated with `B^4`
  for `B >= 1000 L`, but the pair used is `(B-1, B)` with the KL evaluated at
  `h = B-1`; nstar-audit item 1b is explicit: the corrected statement is
  `(B-1)^4` for `B-1 >= 1000 L`, and `(B-1)^4/B^4 >= 0.998` for `B >= 2001`.
  The map's repaired text matches. I checked `(B-1)^4/B^4 >= 0.998` exactly at
  `B = 2001` (the ratio is increasing in `B`), and `B >= 1000L+1` with
  `L >= 2` gives `B >= 2001`.
* **`B >= 2L`.** nstar-scale §5's regime ledger has `O(B^4 t V^L)` only in
  the `B >= 2L` row; the `B = L+O(1)` and `L < B <= 2L` rows record only
  `O_L(B^4 t)` (dense split). The map's qualifier "(the second term for
  `B >= 2L`, per the §5 ledger; for `B < 2L` only the `O_L(B^4 t)` form is
  recorded)" is exactly the source.
* **`c_B`.** The map's `c_B = 1/52500` is below the honest source constant:
  I checked `1/52500 < (ln 2)/(684 v5)` with `v5 = 45472/855` from the
  rigorous `ln 2` lower bound (it is very tight: the ratio is about
  `0.6929` against `ln 2`).

## 7. Closure claims and O7

The width9 note says "It does **not** close O7" (§status) and "O7 stays
**OPEN**; no milestone is claimed" (§8). The gap-map entry ends "O7 remains
**OPEN**; E27 keeps its label." The map lists O7 as an open `B > L` leaf. The
only "closed" leaf in the map is O6 `(H_conn)`, a different leaf. No file
claims a closure or milestone completion.

## 8. Repairs applied on this branch (commit `a5e0805d`)

* Q1 (width9 §2 remark, §8): Theorem R cited modulo the audited unique-mer
  import `(LA-L)`.
* Q2 (width9 §8 ledger): Theorem C quoted in its stated range
  `u <= 64`, `L <= 1.6 x 10^6`.
* Q3 (gap map §O7 entry): variance restated as an upper bound, not an
  equality; Theorem C quoted with its stated range.
* Q4 (`verify_506_b_gt_l_width9.py`): block C checks the corrected union
  bound `(2k+u+1) ln 2`; block F checks `h_min = L+6`; the docstrings are
  updated. The check count is unchanged (8057), and the map verifier still
  passes (99).

After the repairs: `verify_506_b_gt_l_map.py` 99 checks pass,
`verify_506_b_gt_l_width9.py` 8057 checks pass,
`verify_506_b_gt_l_audit.py` 687251 checks pass (I reran it: 38 s), and
`verify_506_b_gt_l_reaudit.py` 657 checks pass.

## 9. Merge check

`git merge-tree --write-tree origin/optimal-noisy HEAD` reports no conflict
(exit 0): merging this branch into `origin/optimal-noisy` is clean.

## 10. Ledger

**Question.** Focused independent re-audit of the repairs `499392c1` made by
the audit of the `#506` milestone-2 `B > L` partial result (exactly
`epsilon = 1/20`), before merging into `optimal-noisy`: are the three
repaired statements - `h`-identifiability, the variance as an upper bound,
and Theorem C's `L <= 1.6 x 10^6`, `u <= 64` restriction - correct and
complete everywhere they appear, are the corrected union bound and the
`(B-1)^4` / `B >= 2L` restatements right, and is O7 still OPEN?

**Result.** PASS with repairs Q1-Q4. The three repaired statements are now
scoped everywhere they appear (both notes and the gap-map entry); no
downstream use needs the stronger form (Theorem C uses neither
`h`-recoverability nor the variance as an equality). My own exact computation
reproduces the collision `CACAAA` / `CACACAAAA` at `L = 2` and shows both
words are outside `C_506(2)`, consistent with Theorem R(3) modulo `(LA-L)`.
The corrected union bound `(2k+u+1) ln 2` holds throughout
`L <= 1.6 x 10^6`, `u <= 64`, `ti >= 3` (worst case checked exactly) and
fails at `u = 200`, `L = 1.6 x 10^6` and at `L = 10^9`. `h_min(g_L) = L+6`
for `L = 10..30`, and the mass argument holds on 2545704 binary primitive
pairs. `(B-1)^4` matches nstar-audit 1b, `B >= 2L` matches the nstar-scale
§5 ledger, and O7 stays OPEN with no closure claim.

**Epistemic class.** Independent re-audit: source-by-source scope check of
the repaired text and its downstream uses, plus exact finite computation in
my own verifier (literal read-law enumeration, class-membership fibres,
variance, union-bound arithmetic with derived rational `ln 2` brackets,
`h_min`, the mass argument, the `(B-1)^4` arithmetic). The general `h_min`
statement is a one-line proof from the single occurrence of `A^8 C`. The
repairs are proof-text and verifier corrections, not new theorems.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; single-strand oriented uniform-start cyclic reads;
`C_506`, `N*`, Definition P/V as in composition3; word-RAM
`Theta(log(nL+2))`-bit words; Theorem R modulo `(LA-L)`.

**Evidence.** `verify_506_b_gt_l_reaudit.py` (657 exact checks, blocks A-G);
the repair diff `499392c1` and the audit note; the rerun shipped verifiers
(99, 8057) and audit verifier (687251); the source statements of
nstar-scale §2/§5 and nstar-audit 1b; the clean merge-tree into
`origin/optimal-noisy`.

**Failed approaches.** My first verifier draft counted `D_w` on the
`L`-spectra instead of the `k`-spectra, which made `E[p_hat_w] = D_w/h` look
false; the mismatch exposed the bug before any verdict. The shipped width9
verifier's blocks C and F looked green but tested the superseded union bound
and a gcd mislabelled as `h_min`; green checks are not evidence that the
repaired text is what is checked.

**Recommended next packet.** Merge this branch (with the audit branch) into
`optimal-noisy` after the ordinary review; then attack Lemma W's width-`L`
piece as the audit recommends (pin `E[T^2]` asymptotics, or find a span-`L`
statistic with variance below `lcm(h,m)^{-2}`), and separately extend
Lemma A's union bound beyond `L <= 1.6 x 10^6` or record the precise
large-`L` limitation.

**Branch and commit.** `research/506-s50-bgtlreaudit-20261215`, based on
`origin/research/506-s50-bgtlaudit-20261215` at `534d6ec0` (itself
`origin/optimal-noisy` merged); repairs and verifier fixes in `a5e0805d`,
this note and `verify_506_b_gt_l_reaudit.py` committed on it. Not merged into
`optimal-noisy` or `main` by this packet.
