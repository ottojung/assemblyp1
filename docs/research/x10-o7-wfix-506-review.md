# X10 O7 W fix re-audit: (W), Lemma 2.2.1, QC, Theorem P's conditional form and the Theorem T withdrawal stand; Lemma 4.1's block-start bound needed a real repair

Status: **independent re-audit; PASS with repairs (R-O7WF-1--R-O7WF-3),
2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7wfixaudit-20261218`, based on
`origin/research/506-s50-o7wfix-20261218` at `ee60ca59` (the fix packet) with
`origin/optimal-noisy` (`9e35e05b`) merged in. It re-audits
[x10-o7-w-506.md](x10-o7-w-506.md) and
[verify_506_x10_o7_w.py](verify_506_x10_o7_w.py) after the first audit
[x10-o7-w-506-review.md](x10-o7-w-506-review.md) (`bd287e17`) and its
repairs R-O7W-1--R-O7W-7. It does not close O7 (O7 stays **OPEN**, E27 keeps
its label), proves no general lower bound and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md); the
box normal form LLT-1, the Hellinger criterion LLT-2, the per-read law LLT-3
and `(H-cov)` LLT-4 in [lemmaw-llt-506.md](lemmaw-llt-506.md)
(R-LLT-1--R-LLT-7, R-J5); the coefficient saddle and `(6.1*)` in
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) (R-SAD-1--R-SAD-8); `(H-cov)`,
M1--M5 in [lemmaw-multi-506.md](lemmaw-multi-506.md) (R-AUD1--R-AUD7);
`B_L`, `n_L` in [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2
(R-NEAR-1--6); the band reduction in [x10-o7-anti-506.md](x10-o7-anti-506.md)
(R-A1--R-A5, R-V1--R-V4); the exact range `[4,464] u [466,600]` and the
failure at `465` of [x10-o7-anti2-506.md](x10-o7-anti2-506.md) and
[x10-o7-anti3-506.md](x10-o7-anti3-506.md); the `L = 465` refutation of
[x10-o7-anti6-506.md](x10-o7-anti6-506.md) (R-O7A6-1--R-O7A6-6); the
uniform-in-`L` brackets and Theorem 2 of [x10-o7-anti7-506.md](x10-o7-anti7-506.md)
(R-O7A7-1--R-O7A7-14); the sparse structure of
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) (R-O7SP-1--R-O7SP-10); and the
first audit [x10-o7-w-506-review.md](x10-o7-w-506-review.md). Only the
repaired forms are used.

Companion verifier of this re-audit:
[verify_506_x10_o7_wfix_audit.py](verify_506_x10_o7_wfix_audit.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; no code shared with the packet verifier or any other
506 verifier; `OK (233604 exact checks)` in about 40 s, peak RSS about 44 MB;
`--long` extends the exact `n_L T_L` sweep, `--mutate` adds the mutation
testing of the packet verifier).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **computed exact**, **computed certified interval**,
**evidence**, **conjectured**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<overall **PASS with repairs** (R-O7WF-1--R-O7WF-3; O7 remains OPEN, E27 keeps its label): item 1 **PASS with repairs** (the endpoint certificate `(L+721)(1121L+342)-(361L+721)(L+342) = 760L^2+684400L` is exact and the false estimate is gone; R-O7WF-2: the intermediate constant chain of the (2.1) derivation was arithmetically wrong and is corrected, (2.1) itself unchanged); item 2 **PASS with repairs** (R-O7WF-3: the five evidence values are the `j = L` endpoint rounded to three decimals, not exactly equal to it; the sparse review's `j` attribution is inconsistent, confirmed); item 3 **PASS** (the integer smoothing specialization `(E|Z-Z'|+1) sup_z` is derived correctly and is not applied to the lattice pair); item 4 **PASS** (`d <= 3` is the audited (JATOM) scope and covers every window of the pair's truths); item 5 **PASS with repairs** (R-O7WF-1: the exact `K_L` ratio is `nT(73000)/nT(72999) = 1.24965...`; the two-scale argument is complete, but the displayed block-start bound was not an upper bound - the exact ratio `0.9737245...` exceeds the displayed `0.9722920...` - and is replaced by the rigorous decreasing bound `U(q_0) = 0.9745584... < 1`; `n_L T_L <= 1e-11` and `(2L+12)^2 (105/100) nT_L <= 1/4` for every `L >= 73000` stand); item 6 **PASS** (Theorem P is conditional only, no negative decision for (6.1) is claimed, the added hypothesis is not assumed to hold at the pair, and the exact brackets `[1e-12,1e-11)` at `73000` and `[1e-24,1e-23)` at `100000` are verified); item 7 **PASS** (no symbol or zero-mode claim remains as a claim; `M_g` is PSD by a principal-submatrix argument; the `L = 4` covariance counterexample is reproduced exactly; `(H-cov)` stays the separate open hypothesis); item 8 **PASS** (scope); item 9 **PASS with caveats** (packet verifier reruns `OK (156869 exact checks)` at 15.5 MB; `L0 73000 -> 72999` is now killed and `721 -> 720` is killed at the certificate `[B2]`, but mutating only the loose `[B]` bound check still survives; 18 mutations in total, including statement-level ones, are all killed under `--mutate`; comparisons are exact, no substring matching, every check is fatal; `[E2]`'s block-start check does not compare its formula with the exact ratio, which is why it did not catch R-O7WF-1); item 10 **PASS** (the O7 pointer is accurate as of its packet, labelled unaudited, and upgrades no label; the earlier refuted Theorem P/Toeplitz sentences survive only as historical text corrected by the following paragraphs)>>

| # | Item | Verdict |
|---|---|---|
| 1 | R-O7W-1: the endpoint certificate and the repaired Lemma 2.2.1 proof | **PASS with repairs** (R-O7WF-2) |
| 2 | R-O7W-3: the evidence attribution to `j = L` | **PASS with repairs** (R-O7WF-3) |
| 3 | R-O7W-5: the integer smoothing specialization | **PASS** |
| 4 | R-O7W-7: the (JATOM) window scope `d <= 3` | **PASS** |
| 5 | Lemma 4.1: the two-scale argument around the `K_L` sawtooth | **PASS with repairs** (R-O7WF-1) |
| 6 | Theorem P: conditional form, no decision claimed | **PASS** |
| 7 | Theorem T: the Toeplitz claim withdrawn in full | **PASS** |
| 8 | Scope | **PASS** |
| 9 | The verifier | **PASS with caveats** |
| 10 | The gap-map update | **PASS** |

The target has no verdict table of its own (it is a research note); the rows
checked are the theorem displays of Section 0, every lemma and theorem
statement of Sections 2--5, the block list of Section 6, the ledger of
Section 7 and the repair records of Sections 8--9.

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 and E27 entries of
the gap map, the target note, its verifier, the first audit and the earlier
notes it cites with their repairs in force, and I re-derived every statement
by hand.

I wrote an independent exact verifier with a different internal route from
the packet: Poisson-binomial coefficients by integer polynomial convolution;
windows, reads and profiles by direct enumeration of the circular truths;
`n_L T_L` by cross-multiplied integer comparisons; the two-scale bound by
explicit rational upper bounds; Theorem T by the exact covariance over all
`4^L` reads with `LDL^T` pivots. No line of the packet verifier is imported or
copied.

## 2. Item 1: R-O7W-1, the endpoint certificate, and Lemma 2.2.1 (PASS with repairs)

**The certificate.** `(L+721)(1121L+342) - (361L+721)(L+342)` is checked as
an exact polynomial identity to be `760L^2 + 684400L` (coefficient vector
`[0, 684400, 760]`), at `L = 1, 2, 3, 342, 1000, 73000, 100000`, and the
old estimate `721*1121L/(L+342) <= 361L+721` is confirmed false at
`L = 73000`. The repaired proof uses only the exact certificate:
`Phi` is concave in `y` (leading coefficient `-20`), `Phi(L) = 0` exactly,
and `Phi(-19L) = 20L[(L+721)R_1 - 361L - 721]` with
`(L+721)R_1 - 361L - 721 = (760L^2+684400L)/(L+342) > 0`. I re-derived
`H_j = (y^2+360u-361L)/u`, `G_j = (u+R_1(L-u))/u`,
`u+R_1(L-u) = (L(R_1+19)-(R_1-1)y)/20` and `R_1 in [1121/343, 1121]`
exactly. Lemma 2.2.1 itself is checked by exact cross multiplication for
every `j` at `L = 2..300` and at `L = 465, 1000, 5000, 73000, 100000`.

- **R-O7WF-2.** The constant chain of the (2.1) derivation was wrong: the
  displayed `(3136/9)(20/19)60/(2(L+342)) = (3136/57)/(L+342)` misses the
  factor `1/(2(L-1))` and its first equality is off by `19`. The correct
  constant, from
  `p_g - p_S = 20^{-L}(56^2/9) 19^{L-2-j} C(L-1,j) H_j/((L-1)2(L+6))` and
  `p_S = (L+342)/(60(L+6)20^{L-1}) 19^{L-1-j} C(L-1,j) G_j`, is
  `(56^2/9) 60/(20*19*2(L-1)(L+342)) = (3136/57)/(2(L-1)(L+342))`. (2.1)
  itself is unchanged; I verified it exactly for every `L = 2..60` and
  every `j < L` against the direct profile mixture, and the generating
  function `P_S(z) = c 19^{L-1}(1+rz)(1+z/19)^{L-1}` is correct as displayed.

The endpoint (2.2) is checked for `L = 2..100`, and
`1568L/(177L+54) <= 120` for all `L >= 2`. The `120/L` constant is certified
for all `L >= 2` by the exact quadratic
`13680(L+342)(L-1) - 3136L(L+721) = 10544L^2 + 2403824L - 4678560 > 0`
(positive at `L = 2`, increasing).

## 3. Item 2: R-O7W-3, the evidence attribution (PASS with repairs)

The five values `8.596, 8.752, 8.814, 8.832, 8.845` at
`L = 10, 25, 60, 100, 200` are the endpoint `L*1568/(177L+54)` to three
decimals (checked exactly by rounding). The sparse review's attribution to
`j = 9, 23, 57, 95, 191` is not consistent with them (at `L = 200`,
`j = 191` gives `8.402...`, not `8.845`), and `j = 0` lies in the sparse
range `j <= min(L-K-1,4L)` and gives `10.150838...` at `L = 200`; the exact
maximum over `0 <= j <= L` at `L = 200` is `156800/15447` at `j = 0`.
Confirmed: the values are right, the attribution was wrong.

- **R-O7WF-3.** The note said the values are "exactly" the endpoint values;
  they are that endpoint rounded to three decimals. Narrowed. Evidence only,
  no theorem changes.

## 4. Item 3: R-O7W-5, the integer smoothing specialization (PASS)

For integer-valued `Z` and `delta = |Z-Z'|`, `[t,t+delta]` contains at most
`floor(delta)+1` integers, so
`Psi_Z(delta) <= (floor(delta)+1) sup_z Pr[Z=z]`, giving
`(E|Z-Z'|+1) sup_z`. The counterexample `Z` uniform on `{0,1}`,
`Z' = Z+1/2`, `t = 1` is exact: the distribution-function difference is
`1/2`, while `E|Z-Z'| sup_z = 1/4` and `(E|Z-Z'|+1) sup_z = 3/4`; the
window mass `Psi(3/2) = 1 = 2 sup_z` shows the mechanism. The specialization
is not used to overclaim: the pair's `Z` is lattice with span
`59^{-(L-K-1)}`, and the note says so and leaves the window mass **open**.
The transport lemma is checked on an exact instance (optimal cost below the
bound), and the smoothing bound on a second exact instance.

## 5. Item 4: R-O7W-7, the (JATOM) window scope (PASS)

The audited import (Lemma 2.3 of the sparse note as repaired R-O7SP-3) is
for profiles supported on `d <= 3` at `L >= 5000`, which is exactly the
narrowed scope in the note ("every window of the pair's truths"). The
support claim is verified by enumeration for every window of both truths at
`L = 2..40` (`d <= 2` for `S`, `d <= 3` for `g`), and it holds for all `L`
because a length-`L` window of the pair has at most two `C`s and at most one
window of `g` contains both. The atom-sum bound `sum_j 59^{-j} P_d(K+1+j)
<= (103/100) P_d(K+1)` is reproduced exactly at `L = 5000` for `d = 0..3`
(partial sum plus a geometric tail with the audited ratio `27/20`).

## 6. Item 5: Lemma 4.1 and the two-scale argument (PASS with repairs)

**The exact sawtooth.** `nT(73000)/nT(72999) = 1.2496576...` (certified
between `1.2496` and `1.2497` by integer cross multiplication), so
`n_L T_L` is not step-wise monotone; the same jump occurs at every multiple
of 25.

**The exact brackets.** `nT(73000) in [1e-12,1e-11)` and
`nT(100000) in [1e-24,1e-23)`, both by exact integer comparison.

**The two-scale argument.** Within a block (`25q <= L < 25(q+1)`, `K_L = q`):
`T_{L+1}/T_L = ((L+1)/(L-q))(19/20) <= ((25q+25)/(24q))(19/20)` and
`n_{L+1}/n_L = (1+2/B)^4(1+2/(B+3)) <= (1+2/B)^5` with `B = 2L+12`
(exactly, `n_L = 4B^4(B+3)` is an integer, so the ceiling is the identity),
and the product is `0.98999003... < 0.989991` at `q = 2920`, decreasing in
`q`. At a block start the exact ratio is
`R(q) = nT(25q+25)/nT(25q) = [n part] ((25q+25)/(q+2))
prod_{i=1}^{24}(25q+i)/(24q+i-1) (19/20)^24/20`.

- **R-O7WF-1.** The note's block-start display paired `(25q+i)` with
  `(24q+i)` instead of `(24q+i-1)` and so understated the ratio: exactly,
  `R(2920) = 0.9737245...` while the displayed formula is `0.9722920...`.
  The display is therefore not an upper bound, and the packet verifier's
  `block < 1` check does not compare it with the ratio. Corrected bound:
  `n part <= (1+2/(50q+12))^125`, `(25q+25)/(q+2) <= 25`,
  `prod_{i=1}^{24}(25q+i)/(24q+i-1) = (25/24)^24
  prod_{i=1}^{24}(1+(25-i)/(24(24q+i-1))) <= (25/24)^24 e^{25/(48q)}
  <= (25/24)^24 (1+2/q)` (using `e^x <= 1+2x` on `[0,1]`), hence
  `R(q) <= U(q) = (1+2/(50q+12))^125 (1+2/q) 25 (25/24)^24 (19/20)^24/20`,
  `U` is decreasing and `U(2920) = 0.9745584... < 1`. I checked exactly
  `R(q) <= U(q)` and `R(q) <= 1` at `q = 2920, 2921, 3000`, and
  `U(q) > U(q+1)` at several `q`.

**Is the argument complete, or monotonicity in disguise?** It is complete:
the induction over `L >= L_0` uses exactly two cases, and both ratios are
bounded by constants `< 1` uniformly for `q >= q0` (the within-block factor
and `U` both decrease in `q`), so `nT_L <= nT_{L_0}` for every `L >= L_0`.
The exact sweep `nT(L) < nT(73000)` for `L = 73001..73080` (400 with
`--long`) is consistent. For the `B^2` version the extra factor is
`((2L+14)/(2L+12))^2 <= (1+2/B)^2`, giving `0.99001715... < 0.99002` within a
block and `0.9745851... < 0.9746` at a block start; the exact base
`B_0^2 (105/100) nT_0 = 0.107607... <= 1/4` is checked. The `D` logarithm
certificate `D(1/25+1/73000 || 1/20) >= 0.00112` is the packet's (rational
atanh brackets, block [E]); I did not re-implement it and use it as an
imported computed interval.

## 7. Item 6: Theorem P (PASS)

The conditional statement is correct: if a box has `Pr_g[I] >= 7/8` and
`s_w >= b_w + t` for every `w`, then `[-t,t]` is contained in each side
(`c-s <= -t`, `c+s >= t`), so `Pr_S[I] >= 1 - |T(g)| t >= 1/2` with
`m^2 A <= 1/4`. The containment counterexample `c = 10`, `s = 19/2`,
`t = 1` is exact, and containment under `s >= |c|+t` is verified for both
signs. No negative decision for (6.1) is claimed anywhere: the note says
"(6.1) is not decided at the pair for any `L >= 601`", and the anti7
conjecture is stated as not settled at the pair. The added hypothesis is
explicitly not derived, and the note says so; a two-point instance where
`Pr[|Z| <= t] = 1` under both truths but the box has no `S`-mass shows that
Markov alone cannot give the box mass. The threshold `L_0 = 73000` is valid
but not sharp (already at `L = 72999`, `m^2 A = 0.0844...`); the note only
claims `L >= 73000`.

## 8. Item 7: Theorem T (PASS)

`M_g` is symmetric PSD as a principal submatrix of the covariance matrix
`C`, which is a correct proof. The `L = 4` counterexample `g = A^16 C A^2 C`
is reproduced independently over all `4^4` reads: the read law normalises,
the per-window means vary, and
`Cov(Z)(1,0) = 20411101865638313412719/2073600000000` differs from
`Cov(Z)(0,19) = -89928334299920398824757/10368000000000` although both
separations are `-1 mod 20`; `C` and `M_g` are PSD by exact `LDL^T` pivots.
No symbol, circulant or zero-mode claim remains as a claim: every occurrence
in the note is a withdrawal statement ("no ... is available", "withdrawn"),
the verifier contains no such claim, and the gap map keeps the refuted
sentence only as historical text in the `o7w` pointer, corrected by the two
following paragraphs. `(H-cov)` stays the separate open hypothesis
(R-AUD4).

## 9. Item 8: Scope (PASS)

- O7 stays **OPEN** and E27 keeps its label (`LABEL: OPEN` in the gap map).
- No leaf is upgraded; milestone 2 is not claimed complete; no general lower
  bound is claimed.
- (6.1) at the pair is undecided for `L >= 601`; the exact positive range
  `[4,464] u [466,600]` and the failure at `465` are untouched.
- The fix packet only narrowed claims (I read its diff against `bd287e17`):
  the negative decision at `L >= 73000`, the unconditional Theorem P and
  the Toeplitz/circulant reduction are gone; no claim removed by an earlier
  audit is reintroduced.
- No new axiom, `sorry` or `admit`: no Lean file is touched, and the note
  contains none of those words.
- Exactly `epsilon = 1/20` (checked in the note text).

## 10. Item 9: The verifier (PASS with caveats)

`python3 docs/research/verify_506_x10_o7_w.py` reruns `OK (156869 exact
checks)` in 12.8 s at 15.5 MB peak RSS on this shared machine (the note says
about 5 s; the load varies). Every block uses `check()`, which raises `SystemExit` on
failure, so no block can fail non-fatally; all comparisons are exact integer
or `Fraction` comparisons; the verifier never parses the note, so there is no
substring matching to exploit; no randomness and no floating point in any
decision.

**Mutations.** `--mutate` of the re-audit verifier runs 18 mutations of the
packet verifier, each killed:

- the two the first audit found surviving: `L0 73000 -> 72999` is now killed
  by `[E2]` (block-start check, exact pin `nT(73000) >= 4e-12 > nT(72999)`);
  `721 -> 720` is killed at the certificate `[B2]/[G8]`. Caveat: mutating
  only the loose `[B]` bound check `(L+721) -> (L+720)` still survives,
  because the bound is slack on the tested range (at `j = 0`, `|H|/G = L-1`);
  the certificate identity, not that check, pins the constant.
- 16 further mutations, including statement-level ones: `3136/57`,
  the centre `20`, `-360j`, `19r`, `120`, `56^2`, `177L+54`,
  `T_L = P_0(K+1)`, the Markov constant, the `D` threshold,
  `profile_g(2)`, the `G3` direction, `[T]` `!=` to `==` and PSD to
  NSD pivots, the `[J]` containment, and the `[E2]` sawtooth direction.
  All are killed.

**Caveats.** `[E2]`'s block-start check only asserts that the displayed
formula is `< 1`; it never compares it with the exact ratio, which is why
it did not catch R-O7WF-1 (my re-audit verifier does). The exact numeric
displays of the within-block bound are not pinned, and Theorem P and
Theorem T are general proofs with no finite check.

## 11. Item 10: The gap-map update (PASS)

The `o7wfix` pointer paragraph is labelled **unaudited**, upgrades no label,
does not touch the E27 entry's `LABEL: OPEN`, and accurately describes the
repaired items, the exact brackets and the two decisions; the Theorem P and
anti-concentration sentences of the older `o7w` pointer are historical text
corrected by the audit paragraph and the fix paragraph. One inaccuracy
worth recording: the fix paragraph's "exact two-scale bound" is right only
after R-O7WF-1 (the displayed intermediate bound was not an upper bound).
An AUDIT-STATUS quote for this re-audit is added to the O7 entry.

## 12. Repairs R-O7WF-1--R-O7WF-3

All are applied inline in [x10-o7-w-506.md](x10-o7-w-506.md) with a dated
record in its new Section 9:

- **R-O7WF-1** (Lemma 4.1 proof): the block-start bound is corrected to
  `U(q) <= U(2920) = 0.9745584... < 1`; the earlier display was not an
  upper bound (exact ratio `0.9737245...`). The conclusion is unchanged.
- **R-O7WF-2** (Section 2.1): the constant chain of the (2.1) derivation is
  corrected to `(3136/57)/(2(L-1)(L+342))`; (2.1) is unchanged.
- **R-O7WF-3** (Section 2.3): "exactly the endpoint values" is narrowed to
  "the endpoint values rounded to three decimals". Evidence only.

## 13. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, does
the repaired [x10-o7-w-506.md](x10-o7-w-506.md) at `ee60ca59` correctly
apply R-O7W-1--R-O7W-7: is the endpoint certificate exact, is Lemma 4.1's
two-scale monotonicity argument complete and rigorous, is Theorem P only
conditional with no decision for (6.1), is Theorem T fully withdrawn, and is
the scope honest?

**Result.** Items 1--4, 6, 7, 8 and 10 pass (items 1 and 2 after small
repairs); item 5 passes after R-O7WF-1, the one substantive repair: the
block-start bound displayed in Lemma 4.1's proof was not an upper bound of
the exact ratio (`0.9722920... < 0.9737245...`), and is replaced by a
rigorous decreasing bound `U(q) <= 0.9746 < 1`. The two-scale argument is
complete and proves `n_L T_L <= nT(73000) <= 1e-11` and
`(2L+12)^2 (105/100) nT_L <= 1/4` for every `L >= 73000`. The packet
verifier reruns `OK (156869 exact checks)`; the two previously surviving
mutations are killed at their intended places, with the caveat that the
loose `[B]` bound check alone still survives `721 -> 720`.

**Epistemic class.** Verdicts: items 1 and 2 PASS with repairs, item 3 PASS,
item 4 PASS, item 5 PASS with repairs, item 6 PASS, item 7 PASS, item 8
PASS, item 9 PASS with caveats, item 10 PASS. Proved in this audit: the
endpoint certificate, the `120/L` certificate, the `K_L` ratio, the
corrected block bound, the exact brackets, the `L = 4` covariance instance.
Imported audited: the (JATOM), (JNEAR), (JLLT) inputs at their scopes.
Imported computed interval: the `D` logarithm bracket. Evidence only: the
ratio maxima.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run pair;
`B_L`, `n_L` with `C0 = 1`; the audited imports at their scopes.

**Evidence.** Sections 2--10; `verify_506_x10_o7_wfix_audit.py` blocks
[A], [B], [C], [D], [E], [F], [H], [K], [T], [S] and (with `--mutate`) [M];
the packet verifier and its 18 mutations.

**Failed approaches.**
- *Step-wise monotonicity of `n_L T_L`*: false at the `K_L` jumps; the
  two-scale argument is needed.
- *The displayed block-start pairing `(25q+i)/(24q+i)`*: not an upper bound;
  replaced.
- *Markov-only box argument*: still obstructed by the containment step; the
  missing input is a quantile/anti-concentration bound for `Z`.
- *Circulant symbol reduction*: refuted at `L = 4`.

**Recommended next packet.** (i) Prove an anti-concentration or quantile
lemma for `Z` at the pair and redo Theorem P; (ii) decide `(H-cov)`
directly, without a symbol route; (iii) close the pair window `L >= 601` for
`(6.1)` in either direction.

**Branch and commit.** `research/506-s50-o7wfixaudit-20261218`, based on
`origin/research/506-s50-o7wfix-20261218` (`ee60ca59`) with
`origin/optimal-noisy` (`9e35e05b`) merged; this review, the re-audit
verifier and the repaired note are committed on it (signed). Not merged into
`optimal-noisy` or `main`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7WF-1--R-O7WF-3**
