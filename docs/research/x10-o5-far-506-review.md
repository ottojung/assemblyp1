# Independent audit of the O5 far packet: the `k = 76` blocker, the counter-type grouping, the extended family certificate and the `K0 = 414` obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit research note, PASS / PASS with repairs per
item; four repairs applied on this branch (R-O5F-1--R-O5F-4, all in
[x10-o5-far-506.md](x10-o5-far-506.md)); no closure is claimed, no general
lower bound is proved, the universal O5 statement stays OPEN, and it is not
Lean-checked.**

Session 50 audit, 2026-12-16, branch
`research/506-s50-o5faraudit-20261216`, based on
`origin/research/506-s50-o5far-20261216` (tip `c980a4da`, which already
merges `origin/optimal-noisy`) with `origin/optimal-noisy` merged first
(already an ancestor, no merge commit needed). The audited object is the
packet [x10-o5-far-506.md](x10-o5-far-506.md), its exact verifier
[verify_506_x10_o5_far.py](verify_506_x10_o5_far.py) and the updated O5
entry of [m2-gap-map-506.md](m2-gap-map-506.md); I wrote none of them.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2, primitive circular singleton own-length `L`-spectrum
fibre truths, `n` iid uniform-start oriented reads of common length `L`,
estimator given neither `h` nor `B`), at the slice `B = L`, `L >= 400`. No
Lean, no manuscript or slide change.

Independent exact checker:
[verify_506_x10_o5_far_audit.py](verify_506_x10_o5_far_audit.py), written
from the definitions for this audit and sharing no code with the packet's
verifier (standard library and `fractions.Fraction`; numpy float64 modular
matmuls only in the `P_0` block, with the exactness bound argued and
validated against Python integers; threads pinned to 1; no randomness; 989
exact checks):

* the near and joint hit probabilities come from my own run-length DP over
  the observed letters, with one run per required origin;
* `P_0` is evaluated by CRT over **my own prime prefix**, 611 primes
  descending from `6500000` (the packet uses 614 primes below `5999990`),
  so the packet's prime list is not reused; every modulus satisfies
  `208 p^2 < 2^53` and the product has 13828 bits against 13807 for
  `208 * 60^{16*146}`;
* the period decomposition is checked against **direct full-length
  matrix products** at `k = 2, 3, 5, 8, 25`, and the trace formula against
  exhaustive enumeration on three toy models (binary and ternary);
* `chain_len` is computed by prefix sums over the forbidden near arcs and
  cross-checked against its direct definition at `k = 25, 76, 146`;
* logarithms are bracketed by my own `atanh` series (`ln 2` also
  cross-checked as `2 atanh(1/5) + 2 atanh(1/7)`), and the **exact minimal
  `u`** is computed for every `k = 25..146`, not only at the top of the
  range.

Labels: **proved** (my own argument), **verified finite** (exact bounded
computation; evidence for the displayed instances), **imported audited** (a
statement of another note at its audited scope), **open**, **repaired** (a
repair applied on this branch).

## 0. Verdicts

| Item | Claim re-audited | Verdict |
|---|---|---|
| 1 | the `k = 76` blocker: `Bmax_ub(76) = 0.151073791...` is the `r = 0` bound, its decomposition (near `0.006273414...`, far class-0 `0.139827049...`, far class-8 `0.003735487...`, rest), and the rigidity exemption of `r = 0` | **PASS with repair** R-O5F-1 (the "rest" display and the far class-0 count/size were wrong; every audited total is confirmed) |
| 2 | Lemma 3.1 (`C`-counters exclude class 0; `A`-counters take one residue class plus the defect origin) and `Bworst16(76) = 0.007145644...` | **PASS** |
| 3 | the certified ranges: slice `(P-sound)` on `S_k` with `C_0 <= 6 x 10^8` for `25..126` at every `u >= 3` and `127..132` at `u >= 5/6/9/14/27/92`; exact `P_0` by CRT to `146` (614 primes); the stop at `133..140` and `141..146`; exact arithmetic and inequality directions | **PASS with repair** R-O5F-2 (the "minimal certifying `u` is 0 through `k = 126`" sentence; the thresholds are `1, 1, 1, 2, 3, 3` at `k = 121..126`) |
| 4 | the majority route cannot reach `K0 = 414` at any `u`; the import at its audited scope; the value rechecked; what is and is not ruled out | **PASS with repairs** R-O5F-3 (the gate statements said the gate is unproved for the whole family; at `k >= 414` its hypothesis is proved) and R-O5F-4 (the `k >= 414` step is Corollary 4.2, not Proposition 4.1) |
| 5 | scope: O5 OPEN, the `133..413` margin labelled unknown, no other leaf upgraded, `B = L`, `L >= 400`, imports stated | **PASS** |
| 6 | the verifier: rerun; whether the 705 checks test the stated claims and are not vacuous | **PASS with remarks** (not vacuous; a few tautological or documentation-only checks and some unchecked displays, Section 7) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O5F-1--R-O5F-4 (applied on this review branch); the blocker decomposition, the counter-type grouping, the extended certified range with the exact `P_0` trace, the `K0 = 414` obstruction and the scope pass after the repairs, and the universal O5 statement stays **OPEN**.>>

No counterexample was found to any proved claim of the packet. Reruns on
this branch: `verify_506_x10_o5_far.py` prints `705 checks, 0 failed`
(4m31s single-threaded); my independent verifier prints `989 checks, 0
failed` (6m09s single-threaded).

## 1. Setting and the statements re-used

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`L >= 400`, `u >= 3`. At the slice `B = L` every truth has `h = L`,
`C_506(L) = H_10(L)` is the set of primitive length-`L` words, and one read
has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

The family is `S_k = (A^15 C)^k` with the `A` at position `7` replaced by
`G`, `L = 16k`, `c* = G` at `p = 7`; `Z[v] = S[(7+v) mod L]`, the anchor
windows are `W_j = Z[-j..-j+15]` (`j = 0..15`), a hit is an occurrence of
some `W_j` at `t` with origin `t + j`, `P_d = P[located at d]`,
`f(sigma) = P[hit at sigma]`, `J(u,v) = P[hit at u and hit at v]`,
`p_loc = f(0)`, `bad(r) = {d != 0 : S[p+r-d] != S[p+r]}`,
`B_r = sum_{d in bad(r)} P_d`, and `bound_d` is the Lemma 3.1/3.2 upper
bound on `P_d` of the next packet.

I use, at their audited scopes: the `ANCHOR`/`SING` definitions
([x10-anchor-506.md](x10-anchor-506.md)); `E1`, `E2`, chain rigidity
(Theorem 1), Corollary 2.5 and the FKG-free vote bounds
([x10-anchor-off-506.md](x10-anchor-off-506.md)); the `Z`-coordinate
product law ([x10-o5-mass-506.md](x10-o5-mass-506.md)); the singleton
bound and the gate, Theorem 4.1 ([x10-o5-vote-506.md](x10-o5-vote-506.md));
the residual packet ([x10-o5-res-506.md](x10-o5-res-506.md), repairs
R-O5R-1--R-O5R-4 in [x10-o5-res-review-506.md](x10-o5-res-review-506.md));
Definition P/V and `N*` ([composition3-promise-506.md](composition3-promise-506.md));
the trace packet as repaired
([x10-o5-trace-506.md](x10-o5-trace-506.md),
[x10-o5-trace-506-review.md](x10-o5-trace-506-review.md), R-TRA-1--R-TRA-2);
and the next packet as repaired
([x10-o5-next-506.md](x10-o5-next-506.md),
[x10-o5-next-506-review.md](x10-o5-next-506-review.md), R-O5N-1--R-O5N-4)
for Lemmas 2.1, 3.1-3.2, Theorem 3.3, Corollary 2.3, Proposition 4.1 and
Corollary 4.2. I do not re-audit the interiors of those notes; where the
far note's use of one of them is at issue (the rigidity exemption, the
gate, `K0 = 414`) I checked the cited statement at the source.

## 2. Item 1: the exact blocker at `k = 76` (PASS with repair R-O5F-1)

**The decomposition (verified finite; my exact values).**

```
Bmax_ub(76)         = 0.151073791480
  near part         = 0.006273414141   (min(d, L-d) < 31)
  far class 0 part  = 0.139827049314   (min(d, L-d) >= 31, d = 0 mod 16)
  far class 8 part  = 0.003735486879
  other far classes = 0.001237841145   (14 classes, each ~0.000088)
class-0 total       = 0.145299626750   (96.18% of Bmax_ub(76))
```

The note's displays `0.151073791`, `0.006273414`, `0.139827049`,
`0.003735487`, `0.145299627`, the share `92.6%` (exact `92.56%`) and the
share `96.2%` (exact `96.18%`) all reproduce. The table row
`other far classes = 0.005237901...` does not: the exact value is
`0.001237841...`, and with the note's figure the four displayed parts would
not even sum to `Bmax_ub(76)`. Likewise the text's "each is `~0.0012`, and
there are `~2k` of them" is wrong for the far class-0 terms: there are
`k-3 = 73` of them at `k = 76` (the multiples of `16` far from `0`), with
mean `0.001915` (minimum `0.001903`, maximum `0.001929`). Both displays are
repaired as **R-O5F-1**; the audited totals are unchanged.

**The rigidity exemption of `r = 0` (imported audited; checked at the
source).** `r = 0` is the `G`-counter (`q = 7`, the unique `G`), and the
note claims the 31 counters `|r| <= 15` need no majority bound. The
residual packet's Theorem 3.1 proof says exactly that: "For the remaining
31 counters `r in [-15,15]`, no majority bound is needed: on `E1 cap E2`
with the chain check passed, `Ahat = {W_j}` ((I-E12) Theorem 1), and an
accepted `g` has `g[0] = c` unique and its 16 anchor windows equal `Ahat`,
so `g[q] = S[p+q]` for `q in [-15,15]` (Corollary 2.5 of
[x10-anchor-off-506.md](x10-anchor-off-506.md))". Theorem 1 (chain
rigidity) and Corollary 2.5 are in that note at the cited scope. The
exemption is therefore used correctly, and only `|r| >= 16` counters enter
the union.

**The stop is a union-bound stop (verified finite).** With my exact
`P_0(76) = 0.267536319910`, `Psi_lb(76) = P_0 - Bmax_ub - 1/10 =
0.016462528430 > 0` and
`A(76) = 2 L Psi_lb^2 = 0.659108096498 < ln 2 = 0.693147...`; since
`ln L + 3 ln 2 - 2A > 0` (checked with lower log bounds), the `u`-form of
Lemma 2.1 gives failure for every `u >= 0`. So the trace packet's stop at
`76` is neither a `P_0` stop (`P_0(76)` is comfortably positive) nor a
margin stop; the diagnosis that the uniform `r = 0` grouping is the blocker
is correct.

## 3. Item 2: Lemma 3.1 and `Bworst16` (PASS)

**The statement (checked by exact set equality).** On `S_k`, for a counter
at `q = (7+r) mod L` with `|r| >= 16`:

* `S[q] = C` (`q = 15 mod 16`) iff `bad(r) = {d != 0 : d != 0 mod 16}`;
* `S[q] = A` iff `bad(r) = {d != 0 : d = e mod 16} u {d_G}` with
  `e = (q-15) mod 16`, `d_G = (q-7) mod L != 0`, and the two parts are
  disjoint;
* the only `G`-counter is `r = 0`.

I recomputed `bad(r)` as an exact set for every counter `|r| >= 16` at
`k = 76` and `k = 146` and compared with the formulas: equal everywhere,
and no `G`-counter has `|r| >= 16`. The proof in the note is correct: the
three letter types are exhaustive (`q = 7` is `G`, `q = 15 mod 16` is `C`,
else `A`), the defect position `7` is not a `C` position so the
`C`-counter formula needs no correction, and for an `A`-counter the
defect origin satisfies `d_G = r = e + 8 mod 16`, hence is not in the
class-`e` part. `B_r <= sum_{d in bad(r)} bound_d` is (I-NEXT)
Lemmas 3.1-3.2 plus (I-SINGLE).

**The values (verified finite).**

```
Bworst16(76)  = 0.007145643596  at the A-counter r = 16 (class 8 + near bound at d_G = 16)
B_C(76)       = 0.005774164730  (Bmax_ub - classsum_0)
Bworst16(100) = 0.007640583090
Bworst16(132) = 0.007947348425
Bmax_ub(132)  = 0.181138327891
```

Every display of the note reproduces, including the attribution of the
`k = 76` worst to the `A`-counter `r = 16` and the ratio
`Bmax_ub(76)/Bworst16(76) = 21.14`. I also recomputed the brute-force worst
over all `|r| >= 16` counters at `k = 25, 26` as exact `Fraction` sums over
the actual bad sets: it equals the type-formula worst in both cases.

## 4. Item 3: the certified range (PASS with repair R-O5F-2)

**The exact `P_0` (verified finite; my own CRT).** With 611 primes
descending from `6500000` (my prefix, not the packet's), product
`13828` bits against the `13807`-bit a priori bound `208 * 60^{16*146}`,
every reconstruction modulus exceeds `208 * 60^{16k}` and every
reconstructed `D_k` lies in `[0, 208 * 60^{16k}]` for `25 <= k <= 146`
(122 exact checks). The trace formula is confirmed on toy models and the
period decomposition `T_0 = trace(B_spec Q^{k-1})`,
`W = trace(B_no Q^{k-1})` against direct full-length products at
`k = 2, 3, 5, 8, 25`. My exact `P_0`:

```
k= 76  0.267536319910     k=132  0.121555505554     k=141  0.107081048610
k=100  0.190787843694     k=133  0.119855131259     k=146  0.099798176315
k=126  0.132276485120     k=140  0.108600198109
```

Every cell of the note's `P_0` table and every `P_0` display in Section 0 is the correct 9-digit display.

**The logic (checked direction by direction).** `Psi*(k) = P_0(k) -
Bworst16(k) - 1/10` is a uniform lower bound on the margin `P - 2B_r - 1/10`
for `|r| >= 16` (item 2 plus the margin identity of (I-TRA) Lemma 3.1), and
`|r| <= 15` are exempt (item 1). `(P-sound)` then follows from (I-VOTE)
when `Psi* > 0` and `2L(u+2)Psi*^2 >= ln L + (u+3)ln 2`. In the verifier,
"holds" is tested with **upper** bounds of the logarithms and "fails" with
**lower** bounds, `A > ln 2` is tested against the **upper** bracket of
`ln 2` (so the condition is monotone in `u` and a threshold is exact), and
the `A < ln 2` stop is tested against the **lower** bracket together with
`ln L + 3 ln 2 - 2A > 0` from lower bounds. Every direction is correct, and
I reproduce each with my own brackets.

**The range (verified finite with my own brackets).**

* `Psi*(k) > 0` for `25 <= k <= 140` and `Psi*(k) < 0` for `141 <= k <= 146`;
* the exact minimal `u` is `0` through `k = 120`, then
  `1, 1, 1, 2, 3, 3` at `k = 121..126`, then the note's
  `5, 6, 9, 14, 27, 92` at `k = 127..132` (each threshold holds with upper
  bounds and fails one below with lower bounds), so in particular every
  `u >= 3` works for `25 <= k <= 126`;
* at `133 <= k <= 140`, `Psi* > 0` but `A(k) < ln 2`, so no `u` certifies;
* at `141 <= k <= 146`, `Psi* < 0`; for `k > 146` the bound is
  unevaluated.

The repair **R-O5F-2** narrows the note's sentence "the minimal certifying
`u` is `0` (i.e. every `u >= 3` in scope) through `k = 126`": it is `0`
only through `k = 120`, and `1, 1, 1, 2, 3, 3` at `121..126`. The in-scope
statement (`u >= 3` through `126`) is true as stated.

## 5. Item 4: `K0 = 414` (PASS with repairs R-O5F-3, R-O5F-4)

**The import and the value (verified finite; imported audited).** The
imported bound is Proposition 4.1 of the next packet,
`P <= (1-f_0)^m + m f_0 (1-p_loc)(1-f_0)^{m-1}`, `m = floor((16k-31)/32)`.
At `k = 414` (`m = 206`) I recompute exactly
`0.099978824188 < 1/10`, and at `k = 413` (`m = 205`)
`0.101154792509 >= 1/10`. With `f_0 = 0.013512660880`,
`(1-f_0) < 74/75`, `m >= 206 > 74` and
`(m+1)(1-f_0) < m` at `m = 206`, the bound is decreasing for every
`m >= 206`; hence `P < 1/10` for every `k >= 414` (Corollary 4.2 of the
next packet). Consequently `P - 2 B_r - 1/10 <= P - 1/10 < 0` for every
counter `r` and every bound on `B_r`, so the majority certificate
`E[G_r] - E[V_r] >= n(P - 2B_r - 1/10)` can prove nothing at `k >= 414`,
at fixed or growing `u`. That is a genuine obstruction to **the majority
route**, not to `(P-sound)` and not to O5.

**What is not ruled out (and one repair).** The note said the gate
`{P <= 1/3}` is "not proved for the family" (Section 6) and listed "the
gate `{P <= 1/3}` for any `k`" among what is not proved (Sections 0, 7,
10). But at `k >= 414` the same imported bound proves `P < 1/10 < 1/3`,
and Theorem 4.1 of [x10-o5-vote-506.md](x10-o5-vote-506.md) (audited)
then gives `(P-sound)` for `S_k` by abstention with `C_0 <= 6 x 10^8`
(`S_k` is primitive and in `SING`). So what is unproved is the gate on
`133 <= k <= 413`, not on the whole family. This is **R-O5F-3**; no
majority-route statement changes. (The observation does not upgrade O5:
the gate theorem is conditional on `P <= 1/3` and says nothing about the
universal class.)

**The citation repair.** The `k >= 414` statement is Corollary 4.2 of the
next packet; Proposition 4.1 alone gives only the bound at each `m`, and
the far note rechecks only `k = 414`. The import label `(I-NEXT)` covers
the packet, and `Corollary 4.2` is audited there, so this is not a
mathematical gap, but the note's attribution ("Prop. 4.1") is incomplete;
**R-O5F-4** records `Prop. 4.1 + Cor. 4.2` at the three places.

## 6. Item 5: scope (PASS)

* **O5 OPEN.** The status line, Section 0, Sections 6-7, Section 10 and the
  Ledger of the note keep the universal statement OPEN; the gap-map O5
  label is `OPEN` (`ENTRY E23`, unchanged), and the note's progress
  paragraph is the only gap-map change of the packet.
* **No other leaf.** The packet branch's diff against `origin/optimal-noisy`
  touches exactly `x10-o5-far-506.md`, `verify_506_x10_o5_far.py` and the
  O5 entry of `m2-gap-map-506.md`. No Lean, no manuscript, no slides.
* **The unknown range is labelled.** Section 6 says the true margin on
  `133..413` is unknown, and the note never claims a certificate there.
* **No over-claim.** No milestone completion and no general lower bound
  are claimed; the obstruction is explicitly to the route.
* **Slice and imports.** `B = L`, `L >= 400` and the Section 1 import table
  are stated; each cited note exists and the three statements I checked at
  the source (rigidity, the gate, `K0 = 414`) are there.

## 7. Item 6: the verifiers (PASS with remarks)

Rerun on this branch: `verify_506_x10_o5_far.py` prints `705 checks, 0
failed` in 4m31s.

Most checks are substantive: the exact near values and their reflection,
the far factorisation and `k`-independence spot checks, the toy-model trace
formula, the 129 CRT range checks, the `P_0` brackets, the `Bmax_ub(76)`
bracket and decomposition identity, the brute-force worst counters at
`k = 25, 26`, the bad-set identities at `k = 76, 146`, the `K0` value, and
the union/threshold checks with two-sided log brackets. Weak or
non-mathematical ones:

* `[A]` `check(joint_prob(S25, (0, s)) == J_signed[s])` for `s = 1..30`
  calls the same function with the same arguments as the dictionary
  entry: a tautology (the same remark was made in the trace audit);
* `[H]` are substring checks of the note and the gap map (documentation
  integrity, not mathematics);
* `[G]` `check(PSI[k] <= 0)` at `141..146` repeats `check(PSI[k] < 0)`.

The verifier does **not** check the `P_0` table displays (only five
brackets), the exact minimal `u` for `k < 127`, the descriptive far
class-0 numbers, or the gate sentence - which is how R-O5F-1, R-O5F-2 and
R-O5F-3 survived. It is not vacuous overall.

My verifier prints `989 checks, 0 failed`: blocks `[1]` family/periods/
types, `[2]` near law by my own DP, `[3]` the automaton, `[4]` the trace
formula on toys, `[5]` the period decomposition against direct products,
`[6]` the CRT (exactness, primality, a priori range, `P_0` brackets),
`[7]` the counter bounds, `[8]` the union thresholds and the `K0` obstruction,
`[8b]` every displayed decimal, `[9]` note and gap-map text.

## 8. Repairs applied on this branch

| Repair | Where | Change |
|---|---|---|
| R-O5F-1 | [x10-o5-far-506.md](x10-o5-far-506.md) Section 2 | `other far classes = 0.005237901...` (14 classes, each `~0.0004`) -> `0.001237841...` (each `~0.000088`); the far class-0 terms are `k-3 = 73` at `k = 76` with mean `0.001915`, not `~2k` terms of `~0.0012`. Totals unchanged. |
| R-O5F-2 | Section 6 | "the minimal certifying `u` is `0` ... through `k = 126`" -> the exact thresholds `0` through `k = 120` and `1, 1, 1, 2, 3, 3` at `k = 121..126`. |
| R-O5F-3 | Sections 0, 6, 7, 10 | "the gate is not proved for the family" / "for any `k`" -> "on `133 <= k <= 413`"; at `k >= 414` the imported `P < 1/10` proves the gate hypothesis. |
| R-O5F-4 | Section 0, the import table, Section 6, the Ledger | the `k >= 414` step is attributed to `Prop. 4.1 + Cor. 4.2`, not to Proposition 4.1 alone. |

All four are narrowing or citation repairs; no theorem statement changes.

## 9. Remarks (no repair)

* [x10-o5-trace-506.md](x10-o5-trace-506.md) Section 5.2 describes the period block `Q` as
  "letters `A^9 C A^6`"; the exact block is `Z[16..31] = A^8 C A^7` (the
  `C` is at `Z[24]`). The trace note is outside this packet; I did not edit
  an already-audited merged note.
* The trace packet's verifier is the only one that prints the `Psi_lb`
  table; the display errors R-O5F-1/R-O5F-2 are of the same kind as the
  earlier R-TRA-2.
* `C = 0.000357136...` in the trace note truncates where the earlier audit
  rounds to `0.000357137...`; already recorded there.

## 10. Honesty

**Proved here (my own arguments):** the re-derivation of the trace formula
and the period decomposition (with the direct full-product checks); the a
priori bound argument `208 p^2 < 2^53` for the modular matmuls; the
counter-type analysis of Lemma 3.1 (re-derivation, exact set checks); the
direction analysis of every union-condition inequality; the monotonicity
step for `K0 = 414`.

**Verified finite (exact, bounded):** the near law and its reflection, the
16 anchor windows and the 208-state automaton, the exact `P_0(k)` for
`25 <= k <= 146` by my own CRT, `Bmax_ub(k)`, the `k = 76` decomposition,
`Bworst16(k)`, the brute-force worst counters at `k = 25, 26`, the bad-set
identities at `k = 76, 146`, `Psi*(k)`, the exact minimal `u` for every
`k`, the `A < ln 2` stop, and the `K0 = 414` value. These are exact
computations; the all-`u` statements are the arguments above.

**Imported audited:** the statements of Section 1 at their scopes.

**Repaired:** R-O5F-1--R-O5F-4 (Section 8), all in the packet note.

**Open:** the exact `P` and `B_r` of the family; the family for
`133 <= k <= 413`; the gate for the universal class; the universal vote
bound on `RES'`; `(P-complete)` on `U \ E_16`; `B > L`; composition into
`X10'`. No general lower bound is claimed and no milestone is completed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`,
  gap-map leaf O5: are the `k = 76` blocker diagnosis, Lemma 3.1 and
  `Bworst16`, the extended certified range with its exact `P_0` trace and
  stops, the `K0 = 414` obstruction and its scope, the scope of the note,
  and the packet verifier correct?
- **Result.** Yes, with four narrowing/citation repairs. The blocker
  decomposition is exact (`Bmax_ub(76) = 0.151073791480`, far class-0
  `92.56%`) and `r = 0` is correctly exempt by the audited rigidity; the
  counter-type bad sets are exact at every `|r| >= 16` counter and
  `Bworst16(76) = 0.007145643596`; my independent CRT (611 primes from
  `6500000`) reproduces the exact `P_0` for `25..146`, the range `25..126`
  at every `u >= 3`, the thresholds `5/6/9/14/27/92` at `127..132`, the
  `A < ln 2` stop at `133..140` and `Psi* < 0` at `141..146`; the
  `K0 = 414` obstruction is exact (`0.099978824188 < 1/10`, monotone). The
  note's remaining errors are displays and one threshold sentence
  (R-O5F-1--R-O5F-2) and the gate/citation scope at `k >= 414`
  (R-O5F-3--R-O5F-4). O5 stays OPEN.
- **Epistemic class.** Independent audit research note with exact finite
  verification: per-item PASS / PASS with repairs, no closure, no general
  lower bound, no counterexample to the universal statement.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the packet's imports at their
  audited scopes.
- **Evidence.** Sections 2-9; `verify_506_x10_o5_far_audit.py` (989 exact
  checks); the rerun of the packet's verifier (705 checks).
- **Failed approaches.** Not applicable to this audit; the packet's own
  inherited failed `RES'` improvement is recorded, not claimed.
- **Recommended next packet.** Exact traces for the remaining `P_d`
  classes on the family (class-`e` special blocks against `B_no Q^{k-2}`)
  to evaluate the true margin on `133..413`, or a gate proof for the
  universal class. The universal O5 statement stays OPEN.
- **Branch and commit.** `research/506-s50-o5faraudit-20261216`, based on
  `origin/research/506-s50-o5far-20261216` with `origin/optimal-noisy`
  merged; signed commits per `AGENTS.md`; pushed to `origin` by the ssh
  URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
