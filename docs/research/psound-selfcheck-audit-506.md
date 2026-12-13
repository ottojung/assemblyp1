# Independent audit of the shared `(P-sound)` self-check at 5% noise (#506, milestone 2, leaf O7)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-psoundaudit-20261213`, based on
`origin/research/506-s50-psound-20261213` at `fbb4e31c` (which is based on
`origin/research/506-s50-gapmap-20261213` at `902f9003`; the gap map is now
merged into `origin/optimal-noisy` as `afe84e14`). The audited object is
[psound-selfcheck-506.md](psound-selfcheck-506.md) together with
[verify_506_psound_selfcheck.py](verify_506_psound_selfcheck.py) at that
commit. The auditor wrote neither note nor verifier and did not edit the
audited branch. This is an audit of a research note: it settles no milestone,
makes no Lean claim, supplies no estimator, and proves no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
No other noise rate is considered.

Companion verifier:
[`verify_506_psound_selfcheck_audit.py`](verify_506_psound_selfcheck_audit.py)
(standard library only; integers and `Fraction`s only; no floating point in
any decision; no code shared with the shipped verifier; about 33 s). Recorded
output is in Section 10.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited
note's claims; **proved here** means re-derived in this note; **imported
audited** means a named note with an independent audit at that scope;
**verified finite** means exact bounded computation, evidence for the listed
instances only; **open** is unchanged from the source notes.

## 0. Verdicts per packet item

| # | Packet item | Verdict |
|---|---|---|
| 1 | The `(P-sound)` statement proved is exactly the one the gap map and the consuming notes need: quantifiers over `h`, `B`, `delta`, truth `S`, candidate `g`; the estimator knows neither `h` nor `B` | **PASS** (Section 2) |
| 2 | Soundness for every truth `\|S\| <= B`, including truths that are not length `L`, for all `B >= L` and `0 < delta <= 1/8` | **PASS** (Section 3) |
| 3 | Read count and time: input-linear, `O(nL)` worst case including preprocessing and output | **PASS** (Section 4) |
| 4 | The constants `C = 2^203` (integer `u`) / `2^206` (general `delta`) are what the verifier computes | **PASS** (Section 5) |
| 5 | "`(O3)` bypassed" is honest, and which leaves of the gap map actually change status | **PASS with repair R-3** (Section 6): `(O3)` is genuinely bypassed, not resolved; no gap-map leaf is fully closed; O7 gains a partial result; the note's O5/E23 sentence needs the wrapper qualifier |
| 6 | Imports are used at their audited scopes | **PASS** (Section 7) |
| 7 | Per-branch consequences and status honesty | **PASS with repairs R-1, R-3** (Section 6.4) |
| 8 | The shipped verifier's coverage: exact integer arithmetic; does it test the stated lemma including edge cases | **PASS with repair R-4** (Section 9): all arithmetic is exact, but it tests no part of Theorem 1 and misses several edge cases; no false claim is made about it |
| 9 | Attempt to break the note by small exhaustive search | **PASS**: no counterexample found (Section 8) |
| 10 | Merging into `origin/optimal-noisy` is clean; all touched verifiers and `check-research-docs.py` pass | **PASS** (Section 10) |

No item is FAIL. The theorem of the audited note survives; the repairs are
wording and verifier coverage, not mathematics.

## 1. The audited object

The note [psound-selfcheck-506.md](psound-selfcheck-506.md) addresses leaf O7
of [m2-gap-map-506.md](m2-gap-map-506.md): a shared `(P-sound)` certificate
self-check. Its check is

```
Psi^sharp_u := (header: |g| = L) AND V_{u+2} AND Psi_long_{u+2},
```

where `V` is the spectrum-rigidity verifier of
[alignment-promise-check-506.md](alignment-promise-check-506.md) §2 and
`Psi_long` is the whole-read length guard of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §3. Its
Theorem 1 claims:

* completeness on the rigid slice: `h = L`, `S` primitive and 9-mer-R1 at
  width `k_s = min(9,L)`, `g` a rotation of `S`, `n >= 2^203 N*(L,L,2^-u)`;
* soundness: for every `B >= L`, every `S in C_506` with `|S| <= B`, every
  candidate `g` (possibly read-dependent) that is not a rotation of `S`, and
  `n >= 2^203 N*(B,L,2^-u)`, the probability that `Psi^sharp_u` accepts `g` is
  at most `2^-u`;

and, for general `0 < delta <= 1/8`, both bounds with `delta` in place of
`2^-u` at `n >= 2^206 N*(B,L,delta)` by running at
`ti = ceil(max(3,t))`, `t = log2(1/delta)`.

The note is explicit that this is not O7 in general: the check is
length-selective (`|g| = L`), so it cannot be complete for branches whose
home truths have length `> L`, and it does not supply cross-length
separation or a Chernoff conversion. It also states that `(O3)` is bypassed,
that `|g| <= B` is automatic only for this check, and that `X5(5)` is unused.
Those statements are the ones audited below.

## 2. Interface and quantifiers (item 1): PASS

**The needed statement.** Definition P of
[composition3-promise-506.md](composition3-promise-506.md) §3.2 says a branch
`q` is promise-certified with `C_0 >= 1` if

> **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506` with
> `|S| <= B`, every integer `u >= 3`, and every `n >= C_0 N*(B,L,2^-u)`,
> `Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u`.

The audited Theorem 1 has the same quantifier order over `L, B, S, u, n`
(with `C_0 = 2^203`), the same truth class, the same `N*(B,L,2^-u)` scale,
and it is uniform over every candidate `g`, including read-dependent ones.
The two differences are harmless and are stated by the note:

* it bounds `Psi^sharp_u accepts g` rather than `out_q returns a verified
  (g,C)`. For the wrapped branch `out^sharp` of Corollary 1 the wrong-verified
  event is contained in `{Psi^sharp_u accepts g}` pointwise (a verified pair
  must pass both `VERIFY_u` and the wrapper), and `g` is a function of the
  reads and coins, which is the read-dependent form the theorem covers;
* the read-dependent form is exactly what the alignment `(P-sound)` import
  proves (`g` may be a function of the reads and of the verifier's coins), and
  the `h > L` half uses the `exists length-L g` form of
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md), which
  covers every selection rule.

**Length-blindness.** `Psi^sharp` receives `n, L, u`, the reads and `g`; the
header reads only `g`'s encoded length. Neither `h` nor `B` is an input to
`V` or `Psi_long`. This matches the scope lock's "estimator gets neither `h`
nor `B`".

**One qualification, not a defect.** The note proves `(P-sound)` for the
*wrapped* branch. It does not prove `(P-sound)` for any unwrapped branch
`out_q`, and it says so. For `X7'`-`X9'` the wrapper is useless for
`(P-complete)` because their correct outputs have length `> L`.

Verdict: **PASS**.

## 3. Soundness for every truth and every `B` (item 2): PASS

I re-derived the proof independently; the split is on `h = |S|` and it is
exhaustive because `C_506` has `h >= L`.

**Case `h > L`.** Acceptance by `Psi^sharp_u` forces the header `|g| = L` and
acceptance by `Psi_long_v` with `v = u+2`. By Corollary SG-ALL of
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (audited),
for every `S in C_506` with `|S| <= B` and `h > L`,

```
Pr[ exists length-L g : Psi_long_v accepts g ] <= 2^-v
      at n >= 2^200 N*(B,L,2^-v).
```

The `N*` stability `N*(B,L,2^-v) <= 5 N*(B,L,2^-u)` is
`X2'(c)` of composition3 with `s' = 2` (audited: five runs and a
majority vote give `N*(t+2) <= 5N*(t)`, then iterate). Since
`5 * 2^200 <= 2^203`, `n >= 2^203 N*(B,L,2^-u)` implies the required
scale, and `2^-v = 2^{-(u+2)} <= 2^-u`.

**Case `h = L`.** Acceptance forces `V_v` acceptance (the header rejects
`|g| != L`). Theorem 4.1 of
[alignment-promise-check-506.md](alignment-promise-check-506.md) (audited
PASS with repairs on the `B = L` slice) gives, for every primitive length-`L`
`S` and every `g notin [S]` (read-dependent included),

```
Pr[ V_v accepts g ] <= 2^-v     at n >= 2 x 10^12 N*(L,L,2^-v).
```

By `X2'(c)` and `X5(1)`, `N*(L,L,2^-v) <= 5 N*(L,L,2^-u) <= 5 N*(B,L,2^-u)`,
so `n >= 10^13 N*(B,L,2^-u)` suffices, and
`10^13 <= 2^44 <= 2^203`. This case covers every `B >= L` because
`N*` is nondecreasing in `B` (`X5(1)`), and it covers `h = L` truths both
inside and outside `H_10`.

**Edge cases.** `h = L` and `h > L` exhaust `h >= L`; `B = L` forces
`h = L`; `B > L` allows both. At `delta = 1/8` we have `t = 3`, `ti = 3`,
`u = 3`, `v = 5`, all within the imported exponents (`u >= 3`). For
`0 < delta <= 1/8`, `ti = ceil(max(3,t))` satisfies `2^-ti <= delta` and
`ti - t < 1`, so `X2'(c)` costs at most `5`, and `5 * 2^203 <= 2^206`. The
same `delta` shift is applied to the `h > L` case, where the two shifts
(`v = u+2` and `ti-t`) compose to `25 * 2^200 <= 2^205 <= 2^206`; the note's
`2^206` covers this.

I found no gap in the case split, in the scale conversions or in the
exponent bookkeeping. Verdict: **PASS**.

## 4. Read count and worst-case time (item 3): PASS

`Psi^sharp` is deterministic and runs:

* a header test in `O(1)` if `|g| != L`, else `O(L)` to read `g`;
* `V_v`: counting all `k_s`-mers of the reads is one `O(nL)` pass, the tensor
  inversion is `O(k_s 4^{k_s}) = O(1)` because `k_s <= 9`, rounding is
  `O(4^{k_s}) = O(1)`, and the `D(g)` and R1 scans are `O(L)`;
* `Psi_long_v`: one `O(nL)` pass of letter counts and sums of squares,
  `(S)` only for `L <= 17` (hence `O(nL)` with an absolute constant),
  `(BND)` preprocessing `O(L^2)` absorbed by its gate
  `n >= 10^7 L(v + ceil(log2 L) + 3) >= L`, and per-read `16(L-1)` products.

The sum is `O(nL)` with an absolute constant for every `n >= 1`, including
undersampled inputs (both components reject or abstain below their gates,
and the work is still `O(nL)`). The read count is `2^203 N*` (or `2^206 N*`
for general `delta`), which is a constant multiple of `N*` as required.
Verdict: **PASS**.

## 5. Constants (item 4): PASS

The note's constant is the maximum of the factors needed in the three
arguments. My verifier recomputes, exactly:

| Use | Required factor | Dominated by |
|---|---|---|
| `h > L` soundness, `v = u+2` | `5 * 2^200` | `2^203` |
| `h = L` soundness, `v = u+2` | `2 x 10^12 * 5 = 10^13 <= 2^44` | `2^203` |
| completeness, `Psi_long` | `2^29 * 10^8 * 5/3` | `2^57` |
| completeness, `V` | `14000 * 10^8 * 2` | `2^57` |
| completeness dominated | `2^57` | `2^203` |
| general `delta` | `5` on top of `2^203` | `2^206` |

and `max(5*2^200, 2^57, 10^13) <= 2^203`. The two `x`-monotonicities used
(`(x+2)/x <= 5/3`, `(x+3)/x <= 2` for `x = u + ln L >= 3`) are the exact
linear identities `5x - 3(x+2) = 2(x-3) >= 0` and `2x - (x+3) = x-3 >= 0`.

The constants are therefore exactly what the verifier computes and what the
note states. One observation for the map, not a defect: `2^203` is very weak
at `B = L`, where the audited alignment `(P-sound)` already gives
`C_0 = 2 x 10^12`; the value of the audited theorem is its uniformity in `B`,
not its constant. Verdict: **PASS**.

## 6. `(O3)`, `|g| <= B`, `X5(5)`, `(US)`, the Chernoff conversion, and the gap map (item 5): PASS with repair R-3

### 6.1 `(O3)` is bypassed, not resolved

`(O3)` is the interface recorded open in
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md) §6.5:
exact `O(L)`-per-read evaluation of `q_g(y) = 60^{-L} |g|^{-1} sum_x
57^{m_x(y)}`, including finite precision for `log q_g`. `Psi^sharp` evaluates
no `q_g`: `V` uses order-`k_s <= 9` counts and `Psi_long` uses letter counts,
letter variances, and the `16(L-1)` lag products. The note's claim that
Theorem 1 is unconditional on `(O3)` is correct, and "bypassed" is honest: the
interface is neither proved nor assumed. The displayed naive evaluation of
`q_g` indeed costs `|g| L` match tests per read, and the note explicitly
labels that as cost accounting of one algorithm, not a lower bound. I agree
with that label (no `O(L)`-per-read method is supplied by the audited notes).

### 6.2 `|g| <= B`

For `Psi^sharp`, an accepted `g` has `|g| = L`, and `B >= L`, so `|g| <= B`
holds without testing `B`. This is correct and is the only sense in which the
item is discharged. For general candidates the item remains open, as the note
says; the saturated envelope `|g| <= n+L+1` of
[shared-verify-composition-506.md](shared-verify-composition-506.md) §2.2
keeps `O(|g| L) = O(nL)` when `n >= L`, but it does not supply separation at
`max(B,|g|)`.

### 6.3 `X5(5)`, cross-length `(US)`, Chernoff

The proof uses only `X5(1)` (monotonicity in `B`), `X5(3)` (the `B = L`
lower bound) and `X2'(c)`; `X5(5)` (the uniform `B > L` upper bound) is not
used or assumed. For the separation inventory, the same-length KL bound does
give an absolute `kappa = 2 lambda^2` (the `k* = 1` case; `8 lambda^4` from
`k* >= 2`), while every cross-length case gives `kappa = O(1/L)` or worse;
uniform cross-length `(US)` is open, and a KL lower bound does not lower-bound
Chernoff information. The balanced-second-moment conversion hypothesis is not
established (on the exact pair `q_01, q_0011` the value `a = 4` fails, with
ratio about `5.27`). All of this matches the audited sources.

### 6.4 Which gap-map leaves change status, and the repairs

* **O7/E27** (`shared (P-sound) certificate self-check`): remains **OPEN** in
  general, but now has a proved and audited partial result: an `O(nL)`,
  `(O3)`-free, length-blind sound check at `C_0 = 2^203`/`2^206` for every
  truth `|S| <= B`, complete only on the rigid slice. This is the update
  recorded in the map.
* **O5/E23** (`X10'` slice `(P-sound)` at `B = L`): the note says it is
  "discharged for length-L candidates". As written this is **too strong for
  the unwrapped branch**: it is discharged for the `Psi^sharp`-wrapped
  `X10'`, and for that wrapped reading the `V` half alone already gives
  `(P-sound)` at `C_0 = 2 x 10^12` (alignment Theorem 4.1), better than
  `2^203`. E23's entry for `X10'` as written should stay OPEN unless the
  wrapper is adopted. **Repair R-3:** qualify the sentence by the wrapper and
  point to the stronger existing constant.
* **O1-O4, O6, O8**: unchanged. `Psi^sharp` gives no usable completeness for
  `X7'`-`X9'`, and `X5(5)` remains open and unused.

**Repair R-1 (wording).** Section 7 of the note says the wrapped `X7'`-`X9'`
composites are "(P-sound) vacuously". The `(P-sound)` is not vacuous: for
`h > L` every length-`L` candidate is wrong, and Theorem 1 is exactly what
bounds its acceptance probability by `2^-u`. What is vacuous is their
`(P-complete)`. The mathematical conclusion (the wrapper does not advance
those branches) is correct.

**Repair R-2 (wording).** In Section 5, "Any `(P-sound)` branch at scale `n`
forces `KL >= 2(1-2^{1-u})^2/n` (Pinsker)" should read "any branch whose two
error probabilities are both `<= 2^-u`" (e.g. a promise-certified branch).
`(P-sound)` alone is one-sided and is satisfied by reject-all; the Pinsker
step in [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) §2.3
correctly assumes both errors. This does not affect the note's use, which
only says the necessary condition is weaker than `(US)`.

## 7. Imports at their audited scopes (item 6): PASS

I checked each import against the merged note and its audit:

| Import | Audited status |
|---|---|
| (I-C) order-`<= 9` exact recovery, `h = L` | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §4.1: audited PASS with a stated repair in [full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md) |
| (I-R1) `R1 =>` unique rotation class | dispatch Theorem A: audited PASS with a proof repair in [full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) §2.1 |
| (I-Va) `V` accepts exactly `[S]` on the exact event | [alignment-promise-check-506.md](alignment-promise-check-506.md) Lemma 3.1 (deterministic) |
| (I-Vs) `V` `(P-sound)`, `h = L` | alignment Theorem 4.1: audited PASS with repairs on the `B = L` slice only; not used for `h > L` |
| (I-PL) `Psi_long` completeness and strong soundness for all `h > L` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Theorem COMP and Corollary SG-ALL: audited PASS with repairs R-1..R-3 and verifier items V-1, V-2 |
| (I-STAB), (I-MON) | [composition3-promise-506.md](composition3-promise-506.md) `X2'(c)`, `X5(1)`, `X5(3)`: audited |

No import is used outside the scope its audit states. In particular `(I-Vs)`
is used only at `h = L`, `(I-C)` only at `h = L`, and the refuted `Psi_U`
guard route is not used. Verdict: **PASS**.

## 8. Independent finite searches (item 9): PASS, no counterexample

My verifier is written independently of the shipped one (no shared code) and
uses only integers and `Fraction`s. It checks 47 exact items. The new content
beyond the note's own verifier is:

* **[B] `R1` at `h = L`.** For every primitive DNA word of length `L <= 9`
  (exhaustive over all DNA words up to `L = 9`) and every binary word of
  length `L <= 13`, the length-`L` spectrum graph is `R1`. This is the
  note's parenthetical "every primitive truth is `R1` when `L <= 9`" in the
  completeness proof (`h = L`), and it holds.
* **[C] Rigidity instances.** For DNA `L <= 5` and binary `L <= 9`, every
  primitive `R1` `S` with a length-`L` word `g` having the same `L`-mer
  spectrum satisfies `g in [S]`. This is a finite instance check of the
  imported rigidity theorem, not a proof of it.
* **[D] Score pair and census.** The exact `T_g` law under `q_g` equals the
  law under `q_S` for the shipped pair `S = 01`, `g = 0011`; the law has three
  support points (`4, 116, 3364`), so the blindness is not an artifact of a
  constant statistic; `q_g != q_S` with exact `TV > 0`; `alpha + beta = 1` at
  every threshold; and an exhaustive `L = 2` census over all primitive `S` and
  all `g` of length 3 or 4 that are not rotations of `S` finds exactly 264
  blind pairs, one of them the shipped pair. So the phenomenon is not unique
  to the shipped example (nor, at this size, rare).
* **[E] Block pair.** Independent code confirms that
  `A^9 C A^9 G A^9 T` and `A^9 C A^9 T A^9 G` are primitive, are not
  rotations, have identical cyclic 9-mer multisets, and are both non-`R1` at
  width 9. This is the finite content of Proposition 3.
* **[F]-[H].** Exact-window mass `(19/20)^L`, the envelope, the `ti`
  conversion at `delta = 1/8`, the `B = L` vs `B > L` split, the `R0`-only
  length gate, and the all-`L` form of the `kappa` normalisation and of
  `L/kappa > L^2` for every `L` in `2..200` (the shipped verifier checks only
  `L = 20, 100` and does not check that the ratio is increasing).

These are finite computations and exact arithmetic: they are evidence for the
listed instances, not proofs. No counterexample to any claim of the audited
note was found.

## 9. The shipped verifier's coverage (item 8): PASS with repair R-4

`verify_506_psound_selfcheck.py` uses only the standard library and
`Fraction`; there is no floating point in any decision; I reran it and it
passes with 86 checks. It does not test Theorem 1 (it cannot: the theorem is
analytic), and the note says so.

Its coverage is nevertheless thinner than the packet's "edge cases" item:

* blocks `[F]` (naive `q_g` cost), `[G]` (`|g| = L <= B`) and `[H]`
  (`L == L` "length-L candidate is in R0 only") are tautological or pure
  accounting;
* `[B]` checks the quoted `k* = L` form only at `L = 20, 100` and does not
  check that `L/kappa` is increasing, so the all-`L >= 20` claim is not
  certified;
* it does not check the `ti = ceil(max(3,t))` conversion or the `delta = 1/8`
  boundary, the `h = L` vs `h > L` case split, or the `L <= 9` `R1` fact.

**Repair R-4:** add those checks (my verifier does: `[A]`, `[B]`, `[G]`,
`[H]`), or label the corresponding note sentences as analytic rather than
verified. Since the note already states that its verifier checks no
analytical proof, this is a coverage repair, not a false claim.

## 10. Repository checks (item 10)

* `git merge-tree --write-tree origin/optimal-noisy HEAD` is clean (exit 0,
  no conflicts).
* `python3 docs/research/verify_506_m2_gap_map.py` passes (412 checks) after
  the O7 update.
* `python3 docs/research/verify_506_psound_selfcheck.py` passes (86 checks,
  unchanged).
* `python3 docs/research/verify_506_psound_selfcheck_audit.py` passes
  (47 checks).
* `python3 scripts/check-research-docs.py` passes.

Recorded output of my verifier (2026-12-13):

```
== [A] Theorem 1 constant chain (exact integers) ==
[ok] [A] 5*2^200 <= 2^203 (h>L soundness: N* stability shift 2)
[ok] [A] 5*2^203 <= 2^206 (general-delta shift <= 1)
[ok] [A] 2^57 <= 2^203 (completeness dominated by soundness)
[ok] [A] 10^13 <= 2^44 <= 2^203 (h=L soundness: 2e12 * 5)
[ok] [A] 2^29*10^8*5/3 <= 2^57 (Psi_long completeness ratio)
[ok] [A] 14000*10^8*2 <= 2^57 (V scale ratio)
[ok] [A] 14000*10^8*4/3 <= 2*10^12 (audited V C0, for comparison)
[ok] [A] 25*2^200 <= 2^205 <= 2^206 (guard-long general delta)
[ok] [A] max of all required factors <= 2^203
[ok] [A] 3(x+2) <= 5x for x >= 3 (identity 5x-3(x+2) = 2(x-3))
[ok] [A] x+3 <= 2x for x >= 3 (identity 2x-(x+3) = x-3)
== [B] primitive length-L truths are R1 at width L (L <= 9) ==
[ok] [B] DNA: every primitive word L<=9 is R1 at width L (exhaustive; first failure None)
[ok] [B] binary: every primitive word L<=13 is R1 at width L (exhaustive; first failure None)
== [C] finite rigidity instances: R1 + same spectrum => same class ==
[ok] [C] DNA: R1 primitive S L<=5, same L-spectrum implies rotation (exhaustive; first failure None)
[ok] [C] binary: R1 primitive S L<=9, same L-spectrum implies rotation (exhaustive; first failure None)
== [D] Proposition 2 and the L=2 blind-score census ==
[ok] [D] T_g law under q_g equals the T_g law under q_S (exact)
[ok] [D] the T_g law is not constant (three support points)
[ok] [D] both read laws sum to 1
[ok] [D] q_g != q_S (exact TV > 0)
[ok] [D] g and S are not rotations (different lengths)
[ok] [D] S=01 has singleton own-length 2-spectrum fibre (DNA enum)
[ok] [D] g=0011 has singleton own-length 2-spectrum fibre (DNA enum)
[ok] [D] both words primitive
[ok] [D] alpha + beta = 1 at every threshold (equal laws)
[ok] [D] L=2 census: exactly 264 blind pairs (g length 3 or 4)
[ok] [D] the shipped pair (01, 0011) is one of the census pairs
== [E] Proposition 3: block pair with identical 9-mer spectra ==
[ok] [E] both block words have length 30
[ok] [E] both primitive
[ok] [E] neither is a rotation of the other
[ok] [E] cyclic 9-mer multisets are identical (sorted lists)
[ok] [E] neither is R1 at width 9 (rigidity is load-bearing)
[ok] [E] the shared 9-mer spectrum has 28 distinct entries
== [F] exact-window mass and saturated envelope ==
[ok] [F] (19/20)^100 < 1/100
[ok] [F] (19/20)^L decreasing for L = 2..200
[ok] [F] q_g(y) <= (19/20)^L on exhaustive small instances (T <= h*57^L, integer form)
[ok] [F] saturated envelope (n+L+1)L <= 3nL for n >= L >= 2 (reduces to L+1 <= 2n)
== [G] quantifier edge cases ==
[ok] [G] delta=1/8: t=3, ti=ceil(max(3,t))=3, 2^-ti = 1/8
[ok] [G] t in [3,20]: ti = ceil(t) satisfies ti >= t and ti - t < 1
[ok] [G] the shift ti-t < 1 costs 5^ceil((ti-t)/2) = 5
[ok] [G] for every B >= L: h in [L,B] splits into h=L and h>L; L <= B
[ok] [G] a length-L candidate is in R0 only (K >= 6L/5 > L, K4 >= 64K)
[ok] [G] rotation classes of different lengths are disjoint
[ok] [G] u >= 3 gives v = u+2 >= 5 and completeness allocation 1/4 + 1/8 = 3/8 <= 1
== [H] separation table and the all-L kappa form ==
[ok] [H] lambda = 14/15, 2 lambda^2 = 392/225, 8 lambda^4 = 307328/50625
[ok] [H] same length (1/2)(4 lambda^2)^m >= 2 lambda^2 for m >= 1 (4 lambda^2 > 1)
[ok] [H] for every L in 2..200: kappa_prop = 32 lambda^4 (28/31)^(2L-4)/L, L/kappa increasing, and L/kappa > L^2 for L >= 20
[ok] [H] 1/h^2 >= L/B^4 for L <= h <= B (L h^2 <= B^4)
OK: all psound-selfcheck audit checks passed
```

## 11. What remains

The audited note does not close O7 and does not change any other leaf. The
missing inputs for a general self-check are exactly the ones its Section 8
lists: (i) exact order-`<= 9` recovery for truths of length `h <= B` with the
`1/(h|g|)` cross-length gap (the imported `(I-C)` is only at `h = L`);
(ii) a KEY-L analogue at general `|g|`; (iii) cross-length separation and the
Chernoff conversion. For `X10'`, the remaining obstruction is `(P-complete)`
on all of `H_10`, including non-`R1` truths (gap map O4/E22). For
`X7'`-`X9'`, the wrapper supplies no completeness at all.

Recommended next packet: attack (i) first (a Bernstein/union-bound
strengthening of `(I-C)` to `h <= B`), as the note itself suggests; the
`(O3)` item remains a separate open interface and is not on this path.

## 12. Ledger

**Question.** Is the unmerged milestone-2 result at `fbb4e31c` correct and
honest: does it prove exactly the `(P-sound)` statement the gap map and the
consuming notes need, for every truth `|S| <= B`, all `B >= L` and
`0 < delta <= 1/8`, at `O(nL)` worst-case work and the stated constants, with
`(O3)` bypassed rather than assumed, and with a verifier that covers what it
claims?

**Result.** Yes, for the restricted check it proves: `Psi^sharp` is a
length-blind, `(O3)`-free, `O(nL)` check that is sound for every truth
`|S| <= B` and every candidate at `C_0 = 2^203` (`2^206` for general
`delta`), and complete only on the rigid slice `h = L`, `S` R1. It is the
`(P-sound)` clause of Definition P for any `Psi^sharp`-wrapped branch, not a
proof of O7 in general; no gap-map leaf is fully closed. Repairs: R-1 and R-2
(wording), R-3 (O5/E23 wrapper qualifier), R-4 (verifier coverage). No FAIL.

**Epistemic class.** Independent audit of a research note: the all-parameter
statements are re-derived by reading; the finite claims are rechecked by an
independent exact verifier. Not Lean, no new theorem of the benchmark, no
lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length reads;
`N*` with a `B`-knowing comparator; Definition P with Definition V; the
imports of the audited note at their audited scopes.

**Evidence.** The re-derivations of Sections 2-5; the import table of
Section 7; `verify_506_psound_selfcheck_audit.py` (47 exact checks) and the
searches of Section 8; `verify_506_m2_gap_map.py`, `check-research-docs.py`.

**Failed approaches.** Trying to find a counterexample to the `h = L` or
`h > L` case split (none: they exhaust `h >= L`); trying to find a gap in the
`2^203` chain (none: the maximum of the required factors is below it);
treating the wrapper as useful for `X7'`-`X9'` (correct outputs are length
`> L`); treating O5/E23 as closed for the unwrapped `X10'` (it is not);
treating the shipped verifier's tautological checks as evidence (they are
not).

**Recommended next packet.** Exact order-`<= 9` recovery for `h <= B` at the
`N*` scale with cross-length gap, then a KEY-L analogue for `|g| > L`, then
cross-length separation/Chernoff. In parallel, `X10'` `(P-complete)` on the
non-`R1` remainder.

**Branch and commit.** `research/506-s50-psoundaudit-20261213`, based on
`origin/research/506-s50-psound-20261213` at `fbb4e31c`; this note and
`verify_506_psound_selfcheck_audit.py` are committed on it (signed; see
branch history).
