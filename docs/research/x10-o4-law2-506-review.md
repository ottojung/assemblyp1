# Independent audit of `x10-o4-law2-506.md`: the two exact-power lemmas, the certified `e = L/4` family to `L = 65536`, the `L = 8192` values, the `e = 1` curve and the second-order obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-A1-R-A4 (applied on
this audit branch; the repaired note is not re-audited); no general
lower bound; no milestone completion; `(Info-Upper)` stays a
conjecture and O4 stays OPEN.** Session 50, 2026-12-17, branch
`research/506-s50-o4law2audit-20261217`, based on
`origin/research/506-s50-o4law2-20261217` (`0b2b679d`) with
`origin/optimal-noisy` (`c6578c1d`) merged first. I did not write the
audited note and I did not reuse its verifier code. Exactly
`eps = 1/20` symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-law2-506.md](x10-o4-law2-506.md), author verifier
[`verify_506_x10_o4_law2.py`](verify_506_x10_o4_law2.py) (`47` recorded
checks, all passing on rerun in 3 min 11 s; left unchanged).

Companion finite verifier of this audit:
[`verify_506_x10_o4_law2_audit.py`](verify_506_x10_o4_law2_audit.py)
(written from the definitions, sharing no code with the author's
verifier: an own dense 2-state chain DP with exhaustive validation
against every noisy chain, an own streaming generator for the power of
the bulk polynomial cross-checked against direct convolution, an own
first-letter-conditioned circular transfer DP for `e = 1` instead of the
author's cycle DP, and own 140-digit `Decimal` logarithms with an
explicit margin and exact integer accumulation instead of the author's
512-bit fixed point; `76` checks over eight blocks, about 8 minutes of
CPU and at most about 50 MB of memory in any single process).

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (exact computation with a rigorous error interval;
evidence for the displayed instances only), **computed float**
(floating-point computation; evidence only, not exact), **heuristic**
(labelled; never a premise), **conjecture** (labelled; never a
premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The two lemmas labelled proved: the polynomial-power recurrence (P1) and the error bound for the 512-bit fixed-point logarithms (P2); check each proof line by line and that the certified intervals follow | **PASS** (P1 is re-derived: `p q' = n p' q` gives `k p_0 q_k = sum_j ((n+1)j - k) p_j q_{k-j}`, the `j = 0` terms cancel, `q_0 = p_0^n`, and the division is exact because `q` has integer coefficients; my own generator agrees with direct convolution at five `(p, n)` and, through the pooled window DP, at ten `(L,e,d)` cases. P2 is re-derived: `|r/2^S - a/2^s| < 2^-S` gives relative error `<= 2^-S`, `z <= 1/3` gives `|d ln r| <= 4.5` ulp, the positive decreasing `atanh` series is dominated by its geometric tail, and `3 k_max + 16` covers the divisions; on the actual weights at `L = 256, e = 64` the measured worst relative error is `1.6*10^-152` against the claimed `4.3*10^-149`, and for `ln 2` `1.1*10^-152` against `4.8*10^-152`, so the bound is conservative. One wording slip: the `atanh` series is not "alternating", it is positive and decreasing; the domination argument itself is correct. The certified intervals do follow: all twelve `e = L/4` rows and three further `L = 8192` lags reproduce with my own rigorous margin, item 2) |
| 2 | Exact certified values: the `e = L/4` family at `L = 256..65536` (including `L = 20000` and `lambda = 4, 6`), the four `L = 8192` values at `e = L/32, L/16, L/8, L/4` (`913.09, 844.37, 732.85, 564.86`), and `e = 1` exact to `L = 4096` with maximum `1109.8428627876212` | **PASS with repair R-A1** (all twelve rows reproduce exactly as certified intervals with my own margin `<= 5.8*10^-34` in `L*KL`: `95.0622683203187, 187.8041052754311, 313.2362041191416, 447.1822696305277, 541.8513372019565, 564.8591463703361, 547.9530823661215, 543.4186188413826, 542.3048813575261, 533.6192717595522, 531.1120933662134, 521.8313945016136`; five of these 13-decimal roundings differ from the note by one unit in the last digit (`256, 19200, 28800, 32768, 65536`) because the note prints the binary-float rounding of the certified midpoint - R-A1. The four `L = 8192` values reproduce: `913.0888258589, 844.3722484650, 732.8482950688` at ten decimals and `564.8591463703361` in the family block. `e = 1` reproduces exactly at `L = 1024` (`689.3274350342168`) and `L = 2048` (`974.8862504942775`), and at `L = 4096` as `1109.8428627876213` (the note prints `...212`, again one unit in the last digit - R-A1) computed in three saved pieces with my own DP; `L = 8192, e = 1` is not reproduced, it is the row the note itself labels resource-limited) |
| 3 | The claim that the `e = L/4` family does not grow: peak at `L = 8192` (`564.86`), decline `547.95, 531.11, 521.83`; the earlier "still rising" statement corrected consistently; "does not grow" only for the computed range | **PASS with repair R-A4** (the peak at `8192` and the decline at `16384, 32768, 65536` are reproduced exactly (`547.9530823661215, 531.1120933662134, 521.8313945016136`), and `564.859` is the maximum of the twelve reproduced rows, below `565`. The note scopes the claim to the range ("on this range", "on the whole computed range"), and the gap-map paragraph says "on that range"; no limit is claimed. The superseded earlier reading is acknowledged in the new note and in the new gap-map paragraph, but the earlier note [x10-o4-law-506.md](x10-o4-law-506.md) (Section 5 and the Ledger) still says "still rising" with no dated note - R-A4 adds one; its review's Section 4 sentence is superseded by the same note) |
| 4 | The Taylor / chi-square analysis: `T_2 = chi^2/2`, `KL/T_2` in `[0.76, 0.85]`, `-T_3/6` about `-0.5 T_2`, `max \|p/q - 1\| = 2.025 > 1`, `chi^2 = 0.724, 0.553, 0.348, 0.175` at `L = 1024..8192`, consistent with `~1430/L`, and the `O(1/L)` bound labelled not proved | **PASS with repairs R-A1, R-A2** (the Taylor identity and `T_2 = chi^2/2` are re-derived; the exact `chi^2` values reproduce (`0.724162, 0.552957, 0.347554, 0.174513`), so `L*chi^2 = 742, 1133, 1424, 1430` and the `~1430/L` reading is right; `KL/T_2 = 0.8448, 0.7898, 0.7613, 0.7902` lies in `[0.76, 0.85]`; `max \|p/q - 1\| = 2.0252` at all four computed `L` (the note prints it for three; at `L = 1024` it is the same value). The `O(1/L)` bound is explicitly labelled not proved. Two repairs: the third-order column and its reading call the printed numbers `-T_3/6`, but under the note's own `T_n` definition they are `-T_3` (my exact values `0.133903, 0.089337, 0.038692` at `L = 2048, 4096, 8192`; `-T_3/6` would be `0.0223, 0.0149, 0.0064`) - R-A2; the positive chi-square part at `L = 1024` is `0.5349`, not `0.5350` - R-A1) |
| 5 | `e = 1` at `L = 8192`: labelled resource-limited, float `996.0` only; not used as exact; the decline after the `4096` peak float-only | **PASS** (`~996.0` occurs only in the `e = 1` table with source "computed float only (exact run killed)", and Section 5 says "The decline of the `e = 1` curve from `4096` to `8192` therefore stays float-only". The exact maximum is stated as `1109.8428627876` at `L = 4096`, reproduced here, and no exact claim uses `996.0`. The peak wording "the largest exact `L*KL` known" is honest; the maximum being *at* 4096 rests on the float `8192` value and the note says so) |
| 6 | Scope: (Info-Upper) not refuted; O4 stays OPEN; no leaf upgraded; no claim removed by earlier audits reintroduced; no merged theorem contradicted | **PASS** (`(Info-Upper)` is kept a conjecture throughout, `O4 stays **OPEN**` appears in Sections 1 and 7 and the Ledger, no leaf is upgraded. I checked the repaired claims of the earlier audits - `R-L1` (interval width), `R-L2` (bulk mean `(L-e)/3600`), `R-L3` (`O(m)` marker support), `R-L4` (`k_t <= 3`), `R-L5` (dominance, not the split), `F-A1`-`F-A5`, `U-A2`, `S-A1`-`S-A5` - and none is reintroduced: the note uses `(L-e)/3600`, quotes the SEQ-TC steps as conjectures only, keeps Corollary 6.2 conditional, and imports Lemma L1, Lemma INFO and the `H_d` family at their audited scopes. No merged theorem is contradicted: the note supersedes only a computed-float reading, not a theorem) |
| 7 | The verifier: rerun (default); its checks test the stated claims and are not vacuous (mutations) | **PASS with recorded limits** (`python3 verify_506_x10_o4_law2.py` prints `OK: 47 exact checks passed` in 3 min 11 s. Targeted mutations: changing a table digit in `M4` (block C), in `M_DIV` (C2) or in `E1` (D) is caught; a broken power recurrence, a broken chain weight, a logarithm missing the `s ln 2` term, a window DP off by one and a marker law off by one are each caught (8 of 10). Survivors: a one-ulp change of `LN2`, and `+1` added to one coefficient of the `e = 1` linear law - both invisible because every check is at 6-10 decimal resolution while the law coefficients are astronomically larger, a precision slack, not a logical gap. Recorded limits: the default run checks 3 of the 12 `e = L/4` rows and 2 of the 4 `L = 8192` lags (`--full` covers the rest); block G is text presence only; no float claim of the note is checked beyond the float engine validated at two small `L`) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-A1-R-A4 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the audited note in full, its author verifier, the scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)), the
O4 entry of [m2-gap-map-506.md](m2-gap-map-506.md), and every earlier
`x10-o4-*` note it cites with its review: [x10-o4-seq-506.md](x10-o4-seq-506.md)
with [x10-o4-seq-506-review.md](x10-o4-seq-506-review.md) (repairs
S-A1-S-A5), [x10-o4-info-506.md](x10-o4-info-506.md) with
[x10-o4-info-506-review.md](x10-o4-info-506-review.md),
[x10-o4-upper-506.md](x10-o4-upper-506.md) with
[x10-o4-upper-506-review.md](x10-o4-upper-506-review.md) (U1-A1, U2-A1,
U-A2), [x10-o4-fisher-506.md](x10-o4-fisher-506.md) with
[x10-o4-fisher-506-review.md](x10-o4-fisher-506-review.md) (F-A1-F-A5),
and [x10-o4-law-506.md](x10-o4-law-506.md) with
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (R-L1-R-L5). Those
repairs stay in force and are used as stated.

I then re-derived the claims from the definitions and recomputed them
with my own code
([`verify_506_x10_o4_law2_audit.py`](verify_506_x10_o4_law2_audit.py)):

* the exact chain laws by an own dense 2-state DP, validated against
  brute-force enumeration of every noisy chain at `L = 3..6`;
* the marker laws and Lemma L1 against the full pooled window DP;
* the bulk power by an own streaming generator for the log-derivative
  recurrence, cross-checked against direct convolution;
* `e = 1` by an own first-letter-conditioned circular transfer DP,
  validated against the full window law at `e = 1`;
* logarithms as 140-digit `Decimal` values with an explicit error term,
  accumulated at a 128-bit fixed scale in exact integer arithmetic, so
  every interval is rigorous for the exact rational laws.

Exact computations are bounded by `L = 65536` (the family block) and
`L = 4096` (`e = 1`, computed in saved pieces). Memory stayed far below
the `2 GB` budget (at most about `50 MB` in one process). On this shared,
heavily loaded host, long single runs were repeatedly killed by the
environment with `SIGKILL` (the same failure mode the audited note
records for its `L = 8192, e = 1` run; the exact mechanism is outside the
process and not identified here), so the evidence is logged per block:
`A-C,H` `35` checks in 1.3 s, `D` `12` checks, `E` `3`, `F` `6`, `G`
`20` (1 min 38 s), `76` in total; a complete single run later passed:
`OK: 76 exact checks passed in 378.5 s`.

## 2. Item 1: the two lemmas (PASS)

**Lemma P1.** Re-derived: with `q = p^n`, `q' = n p' p^{n-1}` and
`p q' = n p' q`; the coefficient of `x^{k-1}` gives
`sum_j p_j (k-j) q_{k-j} = n sum_j j p_j q_{k-j}`; the `j = 0` terms
cancel and `k p_0 q_k = sum_{j>=1} ((n+1) j - k) p_j q_{k-j}`. The base
case `q_0 = p_0^n` and the exactness of the division (the `q_k` are the
integer coefficients of `q`) are both used. My generator agrees with
direct convolution at `([3,5,7],4)`, `([2,1,4,6],5)`, `([5,3],7)`,
`([4,1,1,2],3)`, `([6,2,3,1,4],2)`.

**Lemma P2.** Re-derived line by line: `r = floor(a 2^{S-s})` gives
`|r/2^S - a/2^s| < 2^-S` and hence relative error `<= 2^-S`;
`z = floor(2^S (r-2^S)/(r+2^S))` and `r < 2^{S+1}` give `z <= 1/3`
(plus `< 1` ulp for the floor, so `2` ulp is conservative);
`|d ln r| = 2 dz/(1-z^2) <= 4.5` ulp; the series terms are positive and
decreasing, so the tail is dominated by `2 z^{2k+1}/((2k+1)(1-z^2))`;
each division loses at most one ulp, and `s * LN2_ERR` covers the `s`
copies of `ln 2`. The final `(s LN2_ERR + 3 k_max + 16)/2^S` is
conservative: on the actual weights at `L = 256, e = 64` the worst
measured relative error of the logarithm is `1.6*10^-152` against the
claimed `4.3*10^-149`, and `ln 2` is good to `1.1*10^-152` against
`4.8*10^-152` (measured against 300-digit `Decimal`, evidence only; the
proof is the argument above). One wording slip: the `atanh` series is
not "alternating", it is positive and decreasing; the domination
argument is correct as used.

**The certified intervals follow.** All twelve family rows and three
further `L = 8192` lags are reproduced from the exact laws with my own
independent margin, which is the check of the whole pipeline (P1 + P2 +
weighted summation).

## 3. Item 2: the certified values (PASS with R-A1)

My exact 13-decimal roundings of `L*KL` at `e = L/4` are

```
L        exact 13 decimals      note                  margin bound
256      95.0622683203187       95.0622683203188      2.3e-36
512      187.8041052754311      187.8041052754311     4.5e-36
1024     313.2362041191416      313.2362041191416     9.0e-36
2048     447.1822696305277      447.1822696305277     1.8e-35
4096     541.8513372019565      541.8513372019565     3.6e-35
8192     564.8591463703361      564.8591463703361     7.2e-35
16384    547.9530823661215      547.9530823661215     1.4e-34
19200    543.4186188413826      543.4186188413827     1.7e-34
20000    542.3048813575261      542.3048813575261     1.8e-34
28800    533.6192717595522      533.6192717595521     2.5e-34
32768    531.1120933662134      531.1120933662135     2.9e-34
65536    521.8313945016136      521.8313945016137     5.8e-34
```

The five one-unit differences are the float rounding of the certified
midpoint (`'%.13f' % float(mid)`), not the exact rounding; the interval
itself pins the first 12 decimals. The `lambda` column of the note
checks out as `(L-e)/3600` (`0.053, 0.107, 0.213, 0.427, 0.853, 1.707,
3.413, 4.000, 4.167, 6.000, 6.827, 13.653`).

At `L = 8192` the four lags reproduce as `913.0888258589, 844.3722484650,
732.8482950688, 564.8591463703361`, decreasing in `e`, so the worst
scanned lag on this range is the smallest, as the note says.

For `e = 1` I reproduce `689.3274350342168` at `L = 1024` and
`974.8862504942775` at `L = 2048` exactly, and `1109.8428627876213`
(20 digits `1109.84286278762130948`) at `L = 4096` from three saved
pieces of my own circular DP; the note prints `1109.8428627876212`. The
`L = 8192` value is not reproduced: the note itself records it as
resource-limited, and my own timings (2.4 s, 14.7 s per circular law at
`L = 1024, 2048`, about 90-190 s at `L = 4096`) put it far outside this
packet's budget.

## 4. Item 3: no growth, and the superseded reading (PASS with R-A4)

The peak at `L = 8192` (`564.8591463703361`) and the decline
(`547.9530823661215, 531.1120933662134, 521.8313945016136`) are exact
here, and they supersede the earlier float reading "still rising" of
[x10-o4-law-506.md](x10-o4-law-506.md) Section 5, which was limited to
`L <= 8192`. The new note scopes "does not grow" to the computed range
in the Status and in Section 3, and the new gap-map paragraph says "on
that range"; no limit statement is made. The earlier note's text has not
been annotated, though, so R-A4 adds a dated note there; the earlier
review's Section 4 sentence is superseded by the same note (I do not edit
the historical review files).

## 5. Item 4: the second-order analysis (PASS with R-A1, R-A2)

Re-derived: `KL(p||q) = sum_k q_k phi(r_k)` with
`phi(r) = (1+r) ln(1+r) - r = sum_{n>=2} (-1)^n r^n/(n(n-1))` for
`|r| <= 1`, using `sum q_k r_k = 0`; hence `T_2 = chi^2/2`. Exact values
from my computation:

```
L      chi^2       T_2        KL         KL/T_2    -T_3       max|p/q-1|
1024   0.724162    0.362081   0.305895   0.8448    -          2.0252
2048   0.552957    0.276479   0.218351   0.7898    0.133903   2.0252
4096   0.347554    0.173777   0.132288   0.7613    0.089337   2.0252
8192   0.174513    0.087256   0.068953   0.7902    0.038692   2.0252
```

`L*chi^2 = 742, 1133, 1424, 1430` and the reading `~1430/L` is right;
the note explicitly says the `O(1/L)` bound is **not proved**, so the
route is unproved in order, not refuted. `max |p/q - 1| = 2.0252 > 1` at
all four computed `L`, so the termwise geometric hypothesis fails, as
the note says. The positive/negative split at `L = 1024` reproduces as
`KL_pos = 0.4368`, `KL_neg = -0.1309`, `chi^2_pos = 0.5349` (the note
prints `0.5350`), `chi^2_neg = 0.1892`.

The third-order numbers need R-A2: the printed column is `-T_3`, not
`-T_3/6` under the note's own `T_n = (1/(n(n-1))) sum (p-q)^n/q^{n-1}`.
The ratio reading `-0.48, -0.51, -0.44` is `-T_3/T_2` and stays correct
once the column is relabelled.

One minor float inconsistency, recorded only: the note's `e = 1`
chi-square row `0.51` / `L*chi^2 = 4176` at `L = 8192` differs slightly
from the Fisher note's `0.508` / `4162`; both are computed float.

## 6. Item 5: `e = 1` at `L = 8192` (PASS)

`~996.0` appears only as "computed float only (exact run killed)"; the
decline from the exact `4096` value is explicitly labelled float-only,
and no exact claim anywhere uses `996.0`. The exact maximum
`1109.8428627876213` at `L = 4096` is reproduced here (Section 3).

## 7. Item 6: scope (PASS)

`(Info-Upper)` stays a conjecture (Status, Section 1, Section 6, Section
7, Ledger), it is neither proved nor refuted, `O4 stays **OPEN**` and no
leaf is upgraded. The repaired claims of the earlier audits are not
reintroduced (checked phrase by phrase against R-L1-R-L5, F-A1-F-A5,
U-A2, S-A1-S-A5), and no merged theorem is contradicted - the only
superseded statement is a computed-float reading of the earlier law
note, which is not a theorem.

## 8. Item 7: the author's verifier (PASS with recorded limits)

`python3 verify_506_x10_o4_law2.py` prints `OK: 47 exact checks passed`
in 3 min 11 s. Blocks: `[A]` chain law against brute force at `L = 4, 6`;
`[B]` Lemma L1 against the full window DP at six `(L,e)` for `d = D'`
and `d = e`; `[C]` the `e = L/4` values at `L = 256, 1024, 8192`
(6 decimals); `[C2]` `L = 8192` at `e = L/8, L/16` (10 decimals); `[D]`
`e = 1` at `L = 1024, 2048`; `[E]` the chi-square at `L = 256, 512, 1024`
(whose recorded values `0.8347956, 0.8273536, 0.7241620` I reproduce
exactly); `[F]` the float engine against exact values at `L = 64, 256`;
`[G]` text presence.

Mutations I tried: `M4[8192]` last digit, `M_DIV[8]` last digit,
`E1[1024]` last digit, a power recurrence with the `j = 1` term dropped,
a chain law off by one, a logarithm missing the `s ln 2` term, the window
DP off by one and a marker law off by one: all caught. Survivors: a
one-ulp change of `LN2` and `+1` added to one coefficient of the `e = 1`
linear law, both below the resolution of the 6-10 decimal checks. The
checks are not vacuous, but their resolution is much coarser than the
certified intervals, and the default run covers only a subset of the
note's table (the `--full` flag covers the rest; no float claim of the
note is checked beyond the engine validation).

## 9. Repairs applied to the note

* **R-A1** (Section 3 table sentence; Section 5 `e = 1` row; Section 6
  split at `L = 1024`). The 13th printed decimal is the binary-float
  rounding of the certified midpoint, not always the exact rounding:
  the table pins 12 decimals. The differing values are listed in Section
  3 above and in the note.
* **R-A2** (Section 6 table header and reading). The printed third-order
  values are `-T_3`, not `-T_3/6`, under the note's own definition; the
  column is relabelled and the reading `-T_3/T_2` is unchanged.
* **R-A3** (Section 2). The committed verifier checks the power
  recurrence against the full window DP (block `[B]`), not against
  direct convolution; the direct-convolution check is in this audit's
  verifier.
* **R-A4** (Section 5 and Ledger of
  [x10-o4-law-506.md](x10-o4-law-506.md), plus a parenthetical in the
  old O4 gap-map paragraph). The float reading "still rising" is
  superseded by the exact peak and decline; a dated note records it.

No theorem, no certified value, no conclusion and no label changes.

## 10. Ledger

- **Question.** Is the O4 count-law second packet correct: the two
  exact-power lemmas, the certified `e = L/4` family to `L = 65536`,
  the four `L = 8192` values, the `e = 1` curve to `L = 4096`, the
  second-order obstruction, and the scope?
- **Result.** Yes after repairs R-A1-R-A4. Independently confirmed: all
  twelve family rows (13-decimal values, five last digits differ by one
  unit), the three further `L = 8192` lags, `e = 1` at `1024, 2048` and
  `4096` (one unit in the last digit), the Taylor identity and all
  second-order numbers, the peak and the decline, and the scope. The
  `L = 8192, e = 1` value remains resource-limited, as the note says.
- **Epistemic class.** Finite exact computation with rigorous log
  intervals; the lemmas are proofs re-derived by hand and checked
  exactly on finitely many instances; not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `B = L`
  slice; `1 <= e <= D <= L/4`, `D' = L//4+1`; the `H_d` family; the
  accepted notes at their audited scopes.
- **Evidence.** [`verify_506_x10_o4_law2_audit.py`](verify_506_x10_o4_law2_audit.py)
  (`76` checks: `A-C,H` 35 in 1.3 s, `D` 12, `E` 3, `F` 6, `G` 20);
  the author's verifier (`47` checks) rerun.
- **Failed approaches.** None new. The exact `L = 8192, e = 1` KL is out
  of reach here too: my circular DP needs about 90-190 s per law at
  `L = 4096`, eight times more at `L = 8192`.
- **Recommended next packet.** The note's recommendation stands: a
  uniform local limit theorem with Edgeworth corrections for the bulk
  convolution, or a proof that `e = 1` is the worst scanned lag. A
  cheap additional repair would be to print the exact 13-decimal
  roundings in the table.
- **Branch and commit.** `research/506-s50-o4law2audit-20261217`, based
  on `0b2b679d` with `origin/optimal-noisy` (`c6578c1d`) merged; signed
  commit per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs R-A1-R-A4**
