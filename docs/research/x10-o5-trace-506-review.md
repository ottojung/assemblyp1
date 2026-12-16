# Independent audit of the O5 exact-trace packet: the cyclic joint block, the margin identity, the exact `P_0` trace and the extended family certificate (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit research note, PASS / PASS with repairs per
item; two repairs applied on this branch (R-TRA-1, R-TRA-2, both in
[x10-o5-trace-506.md](x10-o5-trace-506.md)); no closure is claimed, no
general lower bound is proved, the universal O5 statement stays OPEN, and it
is not Lean-checked.**

Session 50 audit, 2026-12-16, branch
`research/506-s50-o5traceaudit-20261216`, based on
`origin/research/506-s50-o5trace-20261216` (tip `fdc80cc6`, which already
merges `origin/optimal-noisy`) with `origin/optimal-noisy` merged first. The
audited object is the packet [x10-o5-trace-506.md](x10-o5-trace-506.md), its
exact verifier [verify_506_x10_o5_trace.py](verify_506_x10_o5_trace.py), the
repaired [verify_506_x10_o5_next.py](verify_506_x10_o5_next.py) (repair
R-TR-1) and the updated O5 entry of
[m2-gap-map-506.md](m2-gap-map-506.md); I wrote none of them.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, primitive circular singleton own-length `L`-spectrum fibre
truths, `n` iid uniform-start oriented reads of common length `L`, estimator
given neither `h` nor `B`), at the slice `B = L`, `L >= 400`. No Lean, no
manuscript or slide change.

Independent exact checker:
[verify_506_x10_o5_trace_audit.py](verify_506_x10_o5_trace_audit.py)
(written from the definitions for this audit; standard library and
`fractions.Fraction`, with numpy int64 modular matmuls only in the `P_0`
block; no randomness; 514 exact checks). It shares no code with the
packet's verifier:

* hit and joint-hit probabilities are computed by a dynamic program over the
  Aho-Corasick state of the observed word plus one flag per required origin,
  not by the packet's per-origin run-length DP;
* `P_0` is evaluated by CRT over a **different prime prefix** (335 primes
  descending from `6499999`) with **int64** modular matmuls, so the packet's
  float64 exactness argument is not used (I did check its arithmetic
  separately: `208 * 5999993^2 = 7.488e15 < 2^53` and
  `208^2 * (6e6)^2 = 1.557e18 < 2^63`);
* the trace formula is validated against exhaustive enumeration on toy
  models written here (binary and ternary alphabets, three truths, general
  match weights), and the block decomposition against exact big-integer full
  products at `k = 2, 3`;
* logarithms are bracketed by my own atanh code, with `ln 2` cross-checked
  between `2 atanh(1/3)` and `2 atanh(1/5) + 2 atanh(1/7)`.

Labels: **proved** (my own argument), **verified finite** (exact bounded
computation; evidence for the displayed instances), **imported audited** (a
statement of another note at its audited scope), **open**, **repaired** (a
repair applied on this branch).

## 0. Verdicts

| Item | Claim re-audited | Verdict |
|---|---|---|
| 1 | the repaired joint block (R-TR-1): signed-offset cyclic joints with no boundary loss, the exact reflection `J(0,s) = J(0,L-s)`, the union condition at `Psi`, the constants `C`, `Sigma0(25)`, `P_lower(25)`, `Bmax(25)` and the range `25..40` | **PASS** |
| 2 | the margin identity `P - 2 B_r = P_0 - B_r + Good_r >= P_0 - B_r`, worst counter `r = 0` (unique `G`) | **PASS** |
| 3 | the exact `P_0(k)`, `25 <= k <= 80`, by the CRT Aho-Corasick trace (`337` primes below `6e6`, a priori bound `208 * 60^L`), `P_0(25) = 0.548783257...` | **PASS with repair** R-TRA-1 (the block-repetition justification is narrowed; every value is confirmed) |
| 4 | the certified range: `25..72` for `u >= 3`, `73/74/75` at `u >= 4/7/25` (`C_0 <= 6e8`), the stop at `76`, `Psi_lb(80) < 0`, unevaluated for `k > 80`, `k >= 414` unchanged | **PASS with repair** R-TRA-2 (the `Psi_lb(25)` display) |
| 5 | scope: the failed uniform `P_0` improvement labelled failed with no claim, seeded Monte Carlo evidence only, O5 OPEN, no other leaf upgraded, imports at audited scopes | **PASS** |
| 6 | the verifiers: rerun both, and whether the `434` and `253` checks test the stated claims and are not vacuous | **PASS with remarks** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-TRA-1--R-TRA-2 (applied on this review branch); the joint-block repair, the margin identity, the exact `P_0` trace and the certified range pass, and the universal O5 statement stays **OPEN**.>>

No counterexample was found to any proved claim of the packet. Reruns on
this branch: `verify_506_x10_o5_trace.py` prints `434 checks, 0 failed`; the
repaired `verify_506_x10_o5_next.py` prints `253 checks, 0 failed`; my
independent verifier prints `514 checks, 0 failed`.

## 1. Setting and the statements re-used

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`L >= 400`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and one read
has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

The family is `S_k = (A^15 C)^k` with the `A` at position `7` replaced by `G`,
`L = 16k`, `c* = G` at `p = 7`; `Z[v] = S[(7+v) mod L]`, the anchor windows
are `W_j = Z[-j..-j+15]` (`j = 0..15`), a hit is an occurrence of some `W_j`
at `t` with origin `t + j`, `P_d = P[located at d]`,
`f(sigma) = P[hit at sigma]`, `J(u,v) = P[hit at u and hit at v]`,
`p_loc = f(0)`, `S(k) = sum_{sigma != 0} f(sigma)`,
`bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`, `B_r = sum_{d in bad(r)} P_d`.

I use, at their audited scopes: the `ANCHOR`/`SING` definitions
([x10-anchor-506.md](x10-anchor-506.md)); `E1`, `E2`, chain rigidity and the
FKG-free vote bounds ([x10-anchor-off-506.md](x10-anchor-off-506.md)); the
`Z`-coordinate product law ([x10-o5-mass-506.md](x10-o5-mass-506.md)); the
singleton-origin bound and the gate ([x10-o5-vote-506.md](x10-o5-vote-506.md));
the residual packet ([x10-o5-res-506.md](x10-o5-res-506.md), audit repairs
R-O5R-1--R-O5R-4 in [x10-o5-res-review-506.md](x10-o5-res-review-506.md));
Definition P/V and `N*` ([composition3-promise-506.md](composition3-promise-506.md));
and the next packet as repaired
([x10-o5-next-506.md](x10-o5-next-506.md),
[x10-o5-next-506-review.md](x10-o5-next-506-review.md), R-O5N-1--R-O5N-4)
for Lemmas 2.1, 3.1-3.2, Theorem 3.3, Corollary 2.3 and Proposition 4.1. I do
not re-audit the interiors of those notes.

## 2. Item 1: the repaired joint block (PASS)

**The repair.** R-TR-1 changes the packet verifier's joint block to signed
representatives relative to `sigmas[0]`, scans the finite interval
`[min-15, max+15]` with truth letters `Z[v % L]`, checks
`J(0,s) = J(0,L-s)` and `f(s) = f(L-s)` exactly for `1 <= s <= 30`, keys the
near values by signed offsets (not `d % 400`), and imposes the union
condition at `Psi` instead of `Phi`. Each of these is exactly the defect or
the requirement recorded by the O5 next audit (R-O5N-1, R-O5N-2): the
wrapped-run loss, the `k = 25` keying, and the `Phi`/`Psi` confusion. The
repair is consistent with that audit's findings, and R-O5N-2's quantifier
(the union is over every counter) is a statement of Theorem 3.3, not of the
joint block.

**No boundary loss, independently.** My DP tracks the Aho-Corasick state and
one flag per origin; an output completing at `v` with pattern `j` has origin
`v - 15 + j` (reduced mod `L`), so every window of every required origin lies
inside the scan. It reproduces the note's displayed constants exactly, and the O5 next
audit's own telescoping verifier
([verify_506_x10_o5_next_audit.py](verify_506_x10_o5_next_audit.py)) reruns
green here (`375 checks, 0 failed`) with the same corrected values. The
reflection is not an accident:

**Proposition (proved here).** `S[(14-i) mod L] = S[i]` for every `i`
(checked exactly at `k = 25, 26, 73, 80`), hence `Z[-v] = Z[v]`, hence
`J(0,s) = J(0,L-s)` and `f(s) = f(L-s)` exactly for every `s`.

**The constants (verified finite; my independent values).**

```
C           = 0.000357136734782
Sigma0(25)  = 0.259392322031558
P_lower(25) = 0.510829348109032
Bmax(25)    = 0.068331296409295
Psi(25)     = 0.274166755290442
Psi(40)     = 0.049163884686
Psi(41)     = 0.033348410894
Psi(46)     = -0.037230886701
```

These reproduce every corrected value of the O5 next review
(`C = 0.000357137...`, `Sigma0 = 0.259392...`, `P_lower = 0.510829...`,
`B_max = 0.068331...`, `Psi(25) = 0.274167...`, `Psi(46) = -0.037231...`).
The Section 2 bracket `0.000357136 < C < 0.000357137` is true of the exact
value; the note's `C = 0.000357136...` is a truncation (the audit shows
`0.000357137...` by rounding) - both are correct displays inside the
bracket, no repair.

**The range `25..40`.** With the union condition at `Psi` and `u = 3`, the
contiguous scan from `k = 25` reaches exactly `k = 40` (holds at `40`, fails
at `41`), `Psi` is strictly decreasing on `25..80`, `Psi > 0` through
`k = 43`, and `Psi(44) < 0`. `Psi(k)` is `0.020131148777` at `k = 42`,
`0.004383712193` at `43` and `-0.008665435768` at `44`, matching the audit's
`0.020131`, `0.004384`, `-0.008665`.

Remark: `25..40` is the range at `u = 3`. At `k = 41` the coefficient
`A_Phi(k) = 2 L Psi^2` is `1.459 > ln 2` and `Psi(41) > 0`, so a larger `u`
can satisfy the joint-law union condition there; at `k = 42, 43`
`A_Phi = 0.545, 0.026 < ln 2`, and `Psi(44) < 0`. The note's parenthetical
"(union condition at `Psi` holding at `u = 3` ...)" states the `u = 3` range
precisely and makes no claim for larger `u`. No repair, but I record the
distinction.

## 3. Item 2: the margin identity (PASS)

**The statement and proof.** `P = sum_d P_d = P_0 + B_r + Good_r` is the
trivial partition of `{d != 0}` into `bad(r)` and its complement (`Good_r >=
0`), so `P - 2 B_r = P_0 - B_r + Good_r >= P_0 - B_r`. Combined with
(I-VOTE) and `B_r <= B_r^ub`, `P_0 >= P0_lb`, this gives
`E[G_r] - E[V_r] >= n (P0_lb - B_r^ub - 1/10)` for every counter. The algebra
is correct, and it is strictly better than the packet's
`P_lower - 2 B_r^ub` whenever `P0_lb - P_lower + B_r^ub > 0` (true for the
packet's own `P0_lb = P_lower` since `B_r^ub > 0`).

**The worst counter.** I checked `bad(0) = {1, ..., L-1}` exactly for the
family (the `G` at `p = 7` is unique), so `B_0^ub` is the full sum of the
nonnegative bounds, and every `bad(r)` is a subset of `{d != 0}`; brute-force
maxima over all `r` at `k = 25, 26, 40` equal the `r = 0` value. The
statement holds.

**A toy instance (verified finite).** On a small binary model I enumerated
every observed word, formed `P`, `B_r`, `Good_r` for every `r`, and checked
`P - 2 B_r = P_0 - B_r + Good_r` exactly.

## 4. Item 3: the exact `P_0` (PASS with repair R-TRA-1)

**The trace construction (checked).** I re-derived Lemma 5.1 from the
definitions. The Aho-Corasick automaton synchronises after 16 letters (the
state is the longest pattern-prefix suffix of the text, of length `<= 16`),
so a closed walk labelled by a word is unique; classifying words by their
active origin set gives `T_d - W = sum_{located at d} weight` and hence
`P_d = (T_d - W)/60^L`. The formula is confirmed here on toy models by
exhaustive enumeration (three truths over binary and ternary alphabets,
general match weights) and at `k = 2, 3` against exact big-integer full
products.

**The block decomposition.** `T_0 = trace(B_spec Q^{k-1})`,
`W = trace(B_no Q^{k-1})`, where `B_spec` is the 16-step defect block with
origin-0 outputs `j = 15-t` allowed and `Q` is the no-output period block.
The decomposition is right, but the note's stated reason is not:
"`Z[t+16] = Z[t]` for `t >= 1`" is **false** at `t = L-16`, because
`Z[L] = Z[0] = G` while `Z[L-16] = A`. The block equality still holds: every
block `[16b, 16b+15]`, `b >= 1`, equals `[16, 31]` letter by letter (for
offset `j >= 1` both indices are congruent mod 16 and away from the defect;
at offset `0` both letters are `A`). This is repair **R-TRA-1** (the sentence
is narrowed and a dated repair note is added); no value changes.

**The a priori bound (checked).** Every factor matrix has row sums `<= 60`
(checked exactly for all factors), so every entry of `B_spec Q^{k-1}` and
`B_no Q^{k-1}` is at most its row sum `<= 60^L`; hence
`0 <= D_k = T_0 - W <= 208 * 60^{16k}`. My verifier checks that every
reconstruction modulus exceeds the bound and that the reconstructed `D_k` is
in `[0, 208 * 60^{16k}]` (a negative `D_k` could not pass this range check
because the modulus is larger than the bound).

**The CRT (checked).** The packet's prefix is 337 primes below `6e6`; its
product has 7588 bits against 7569 for `208 * 60^1280` (confirmed by my own
sieve and exact bit-length arithmetic). The reconstruction takes the shortest
prefix exceeding `208 * 60^{16k}` and returns the unique residue in
`[0, M)`; since `M > D_k`'s bound, the residue is `D_k`. My own CRT uses 335
primes descending from `6499999` (a different prefix) and int64 matmuls; it
reproduces every displayed value.

**The values (verified finite; exact).** My `D_k/60^{16k}`:

```
P_0(25) = 0.548783257809848     P_0(46) = 0.408246819897
P_0(40) = 0.444253463890894     P_0(47) = 0.402536075695
P_0(72) = 0.283044523969042     P_0(73) = 0.279085167042
P_0(74) = 0.275181195421       P_0(75) = 0.271331834349
P_0(76) = 0.267536319910       P_0(80) = 0.252877821012
```

Every entry of the note's table (after R-TRA-2) is the correct 9-digit
rounding, and every Section 0 `...` display is the correct truncation or
rounding (the two conventions differ only in the last digit:
`0.548783257...` vs `0.548783258`). `P_0(25) = 0.548783257...` is confirmed. As a by-product `S(25) = 0.336312512...` is recomputed by
summing `f` over **every** origin `1..399` (no locality assumption) and
equals the imported fraction, and `S(26) = S(25) + T` exactly.

## 5. Item 4: the certified range (PASS with repair R-TRA-2)

**The margin.** `Psi_lb(k) = P_0(k) - Bmax_ub(k) - 1/10` (with `P_0` exact and
`Bmax_ub` the packet's joint-law bound at `r = 0`) is a uniform lower bound
on `P - 2B_r - 1/10` by Items 2 and 1.

**The range (verified finite with my own log brackets).**

* `Psi_lb(k) > 0` for `25 <= k <= 79`, `Psi_lb(80) < 0`;
* for every `25 <= k <= 72`: the union condition holds at `u = 3` with upper
  log bounds and `A(k) = 2 L Psi_lb^2 > ln 2` (so it holds for every
  `u >= 3`);
* `k = 73`: holds at `u = 4`, fails at `u = 3`, `A > ln 2`, exact threshold
  `u_0` in `(3, 4]`; `k = 74`: `(6, 7]`; `k = 75`: `(24, 25]`;
* `76 <= k <= 79`: `A(k) < ln 2` and `ln L + 3 ln 2 - 2A > 0`, so by the
  `u`-form the condition fails for every `u >= 0`; `A` decreases on `76..79`;
* `k > 80`: unevaluated; `k >= 414`: the located-mass obstruction is
  unchanged.

The two-sided brackets are essential at `k = 75` (`u = 25`: left side
`26.705`, right side `26.498`; `u = 24`: left `25.716`, right `25.805`).

**The repair R-TRA-2.** The table's `Psi_lb(25)` cell was `+0.380451962`;
the exact value is `0.380451961...` and the packet's own verifier prints
`+0.380451961`. Corrected, with a dated repair note. The packet verifier
checked only `0.380451 < Psi_lb(25) < 0.380453`, which is why the
transcription error survived.

**The `k >= 414` obstruction (verified finite, unchanged).** From my own
`f_0 = f(16) = 0.013512...` and `p_loc`: `P_upper(413) = 0.101154793 >=
1/10 > P_upper(414) = 0.099978824`, `m(414) = 206 > 74`, `(1-f_0) < 74/75`
and `P_upper` is decreasing in `m` for `m >= 74`; hence `K_0 = 414`.

## 6. Item 5: scope (PASS)

* **O5 OPEN.** Status, Section 0, Sections 6-7, Section 10 and the Ledger of
  the note all keep the universal O5 statement OPEN; the gap-map O5 label is
  unchanged. Nothing is upgraded.
* **No other leaf.** The packet branch's commits against
  `origin/optimal-noisy` touch exactly four files:
  `x10-o5-trace-506.md`, `verify_506_x10_o5_trace.py`,
  `verify_506_x10_o5_next.py` and the O5 entry of `m2-gap-map-506.md`. No
  Lean, no manuscript, no slides, no other leaf.
* **Monte Carlo is evidence only.** `[H]` is labelled "evidence only" in the
  note, the verifier and the ledger; no proof line uses it.
* **The failed attempt.** Section 4 is labelled "attempted/failed" and
  claims nothing; no uniform `P_0` improvement on `RES'` is stated.
* **Imports at audited scopes.** Every note cited in the import table exists
  and is audited at the cited scope (Section 1); the key imported facts
  (`p_loc`, `S(25)`, `T`) are in the residual packet, and Lemma 2.1,
  Lemmas 3.1-3.2, Theorem 3.3, Corollary 2.3 and Proposition 4.1 are in the
  next packet.
* Everything is at the slice `B = L`, `L >= 400`, `u >= 3` for
  `delta <= 1/8`.

## 7. Item 6: the verifiers (PASS with remarks)

Rerun on this branch: `verify_506_x10_o5_trace.py` prints `434 checks, 0
failed` (the block counts add up: `[0] 3`, `[A] 162`, `[B] 4`, `[C] 2`,
`[D] 133`, `[E] 3`, `[F] 3`, `[G] 118`, `[H] 2`, `[I] 4`) and the repaired
`verify_506_x10_o5_next.py` prints `253 checks, 0 failed`.

Most checks are substantive: the exact near values and their reflection, the
locality and `k`-independence spot checks, the toy-model trace formula, the
direct big-integer traces, the CRT range checks, the `Bmax` brackets, and the
union/threshold checks with two-sided log brackets. Weak or vacuous ones:

* `[A]` `check(joint_prob(S25, (0, s)) == J_signed[s])` for `s = 1..30`
  calls the same function with the same arguments as the dictionary entry: a
  tautology, it does not test the joint law;
* `[F]/[I]` are substring checks of the note and the gap map (documentation
  integrity, not mathematics);
* `[H]` is seeded Monte Carlo, correctly labelled evidence only;
* in the repaired next verifier `[E]`, `check(207 * 31 == 6417)` is pure
  arithmetic and unrelated to the note's `207 x 17` (already remarked in the
  O5 next review).

Neither verifier is vacuous overall. The trace verifier does not check the
`Psi_lb` table displays (only brackets for `k = 25, 75, 76`), which is how
R-TRA-2 survived; my verifier checks every table display.

## 8. Repairs applied on this branch

| Repair | Where | Change |
|---|---|---|
| R-TRA-1 | [x10-o5-trace-506.md](x10-o5-trace-506.md) Section 5.2 | The block-repetition justification "`Z[t+16] = Z[t]` for `t >= 1`" (false at `t = L-16`) is replaced by the true letter-by-letter statement; a dated repair note records it. No value changes. |
| R-TRA-2 | Section 5.2 table | `Psi_lb(25)`: `+0.380451962` -> `+0.380451961` (the exact value is `0.380451961...`; the packet verifier prints `+0.380451961`), with a dated repair note. |

Both are narrowing repairs; no theorem statement changes.

## 9. The independent verifier

`python3 docs/research/verify_506_x10_o5_trace_audit.py` (514 exact
checks, 0 failed):

* `[0]` the family, the reflection `S[14-i] = S[i]` for every `i` at
  `k = 25, 26, 73, 80`, `Z[-v] = Z[v]`, `c* = G` at `7`,
  `p_loc = (19/20)^16 (7/4)` = the imported fraction, and the 208-node
  Aho-Corasick automaton with 16 single-pattern output states;
* `[A]` the AC-state DP against exhaustive enumeration on three toy models,
  the 60 near values `f`, `J`, their exact reflection, `J <= f`, far
  factorisation, and `k`-independence at `k = 26`; `S(25)` summed over every
  origin equals the imported fraction;
* `[B]` `C`, `Sigma0(25)`, `P_lower(25)`, `Bmax(25)`, `Psi`, the range
  `25..40`, `f(32t) = f_0`, and the brute-force worst counter at
  `k = 25, 26, 40`;
* `[C]` `S(26) = S(25) + T` exactly, and the margin identity on a toy family;
* `[D]` the exact `P_0(k)`, `25 <= k <= 80`, by my own int64 CRT over a
  different prime prefix, with the factor row sums, the a priori bound, the
  packet's 337-prime prefix, and the exact big-integer full products at
  `k = 2, 3`;
* `[E]` my atanh log brackets (two `ln 2` series agreeing), `Psi_lb` signs,
  the `25..72` range, the `73/74/75` thresholds with failures one below, the
  `76..79` stop, every displayed decimal of the note, and the strict
  decrease of `Psi`;
* `[F]` the located-mass obstruction `K_0 = 414` and its monotonicity;
* `[G]` scope and note text (O5 OPEN, the failed attempt labelled, the MC
  labelled, the cited notes existing, the review's AUDIT-STATUS present).

Runtime 8m33s single-threaded (the CRT dominates); memory 208 x 208 int64 matrices only, tens of MB (0.2% of the 15 GB host was observed while running), far below the 3 GB budget.

## 10. Honesty

**Proved here (my own arguments):** the reflection proposition
`J(0,s) = J(0,L-s)` from `Z[-v] = Z[v]` (with the exact checks); the
re-derivation of the trace formula and of the block decomposition,
including the corrected letter-by-letter period argument (R-TRA-1); the
a priori bound argument; the margin identity and the worst-counter argument.

**Verified finite (exact, bounded):** all 60 near joints and `f` values, the
constants, `Bmax`, `Psi`, the range `25..40`, `S(25)` over every origin, the
exact `P_0(k)` for `25 <= k <= 80` by my own CRT, `Bmax_ub(k)`, `Psi_lb(k)`,
the `73/74/75` thresholds with my own log brackets, the `76..79` stop,
`Psi_lb(80) < 0`, and `K_0 = 414`.

**Imported audited:** the statements of Section 1 at their scopes.

**Repaired:** R-TRA-1, R-TRA-2 (Section 8), both in the packet note.

**Remarks (no repair):** the joint-law range `25..40` is the `u = 3` range;
the note's `C = 0.000357136...` truncates where the next audit rounds.

**Open:** the exact `P` and `B_r` of the family; the family for `k >= 76` by
this bound; the gate `{P <= 1/3}` for the family; the universal vote bound on
`RES'`; `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. No
general lower bound is claimed and no milestone is completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O5: are the repaired joint block (R-TR-1), the margin identity, the
  exact `P_0` trace by CRT, the extended certified range and its stop, the
  scope, and the two verifiers correct?
- **Result.** Yes, with two narrowing repairs. The joint block is exact
  (cyclic signed offsets, exact reflection, union at `Psi`); the constants
  and the range `25..40` reproduce. The margin identity and the worst counter
  are correct. The exact `P_0(k)` for `25 <= k <= 80` is confirmed by an
  independent int64 CRT over a different prime prefix (the a priori bound,
  the 337-prime prefix, the block decomposition and the trace formula all
  checked), `P_0(25) = 0.548783257...`. The certified range `25..72` for
  `u >= 3`, the `73/74/75` thresholds `4/7/25`, the stop at `76`, and
  `Psi_lb(80) < 0` are confirmed with independent log brackets; `K_0 = 414`
  is unchanged. Two display/justification errors are repaired (R-TRA-1,
  R-TRA-2). O5 stays OPEN.
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repairs, no closure, no general
  lower bound, no counterexample to the universal statement.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the packet's imports at their audited
  scopes.
- **Evidence.** Sections 2-9; `verify_506_x10_o5_trace_audit.py`
  (514 exact checks); the reruns of the packet's verifier (434) and
  of the repaired next verifier (253).
- **Failed approaches.** Not applicable to this audit; the packet's failed
  `RES'` improvement is recorded, not claimed. The packet's original
  non-cyclic joint scan and its union check at `Phi` were already repaired
  (R-O5N-1/R-TR-1) and are not reused here.
- **Recommended next packet.** Either exact traces for the remaining `P_d`
  classes to evaluate the true margin `2P_0 - P - 1/10` past `k = 75`, or a
  sharper concentration step replacing the Hoeffding union bound at small
  `Psi_lb`, or a uniform `P_0` lower bound on `RES'` beyond `Sigma0`. The
  universal O5 statement stays OPEN.
- **Branch and commit.** `research/506-s50-o5traceaudit-20261216`, based on
  `origin/research/506-s50-o5trace-20261216` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
