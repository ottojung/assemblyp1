# Repair note for the `B = L` decoder: Theorem U step 2, the `U2` remainder, Theorem C's test union bound, the title, and the `X10'` coverage map (#506)

Status: **research repair note, re-audited (full-read-bl-decoder-fix-audit-506.md, 615cf5d): Theorem U, Theorem C, the title and the X10' map PASS; the U2 values FAIL because the census R1 test is wrong (true U2 is 12, 156, 324, 2460, 8712 at L = 10..14, nonempty from L = 10)**, session 49,
2026-12-12, branch `research/506-s49-bldfix-20261212`. It is based on
`origin/optimal-noisy` at `e18cebb` and merges
`origin/research/506-s49-bldec-20261212` at `9bcdedd` with a plain
`git merge` (`--no-ff`, no conflicts; merge commit `499b354`). It repairs
exactly the findings of the independent audit
`full-read-bl-decoder-audit-506.md` at `94b42a5` on
`origin/research/506-s49-bldaudit-20261212`; that branch is **read but not
merged**, and the audited branch `research/506-s49-bldec-20261212` is **not
rewritten**. This note supersedes only the statements listed in §0.2.
Exactly `eps = 1/20`; no other noise rate is considered. No Lean, no
manuscript or slide change. It does **not** complete milestone 2, does not
discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Companion bounded verifier:
[`verify_506_full_read_bl_decoder_fix.py`](verify_506_full_read_bl_decoder_fix.py)
(standard library only; exact `Fraction`/integer arithmetic; bounded
exhaustive computations are evidence for the finite instances only).
Recorded output is in §6. The exhaustive DNA census to `L = 14` quoted
in §3 was run with a separate exact C program (Duval necklace
enumeration, minimal-period filter, de Bruijn `R1` check, singleton
check, integer counts); the shipped Python verifier reproduces it
exhaustively to `L = 9` and cross-checks the recorded census against
closed-form counts for every `L <= 14`.

Labels: **proved** (argument here), **imported** (proved in an audited
note named), **verified finite** (exact bounded computation, evidence
only), **MC** (Monte Carlo corroboration), **open**, **conjecture**
(labelled, unproved).

## 0. What this note repairs

### 0.1 The audit's verdicts, quoted by finding

The audit of `full-read-bl-decoder-506.md` at `9bcdedd` found two false
claims (F1 and its consequence F2), a title overclaim (F3), a proof gap
(F4) and a framing mismatch (F10) among the repaired items:

- **F1 (major).** Theorem U step (2) required **exactly one** singleton
  letter while the theorem and coverage map claimed **every** word with a
  letter of multiplicity 1. Counterexamples: `AC` at `L = 2` and every
  balanced excursion. One-line repair: "at least one".
- **F2 (major, consequence).** `U2(L)` was not the exact remainder
  because it excluded multi-singleton words the written decoder did not
  decode (`L = 27` excursion). Exact after F1's repair.
- **F3 (moderate).** The title asserted an `O(nL)` decoder for every
  primitive truth, contradicting the body.
- **F4 (moderate, proof gap).** Theorem C's union bound treated adaptive
  separator tests as a fixed family of `M` tests. Repair: take `N` = all
  possible tests; the displayed threshold changes.
- **F10 (framing).** "(P-complete) half of `X10'`" overstated the
  interface: Definition P also asks for `O(nL)` work and a fixed
  `VERIFY_u`-accepted certificate, while the note proves `h`-correctness
  on a proper subclass union (and an exponential-time estimator for all
  truths); `U2` is nonempty and no verified certificate is supplied.

The audit also passed Theorem R in full, the constants of Theorem U, the
assembly of Theorem C given a simultaneous moment bound, the body of §8,
and merge safety. Those statements are not changed here.

The remaining findings are dispositioned as follows. F5 is fixed by the
new verifier: it tests the **written** rule (which fails on `AC` and the
`L = 27` excursion) as well as the repaired one. F6-F7 are reflected in
the coverage map of §5: the vacuous `L = 1600` `NP1` check is not used as
evidence, and the near-periodic row carries `C = 350` and the
`(P-sound)`-outside caveat. F8 is a wording point recorded in §5.2. F9 is
not changed, since the audit found the `L != 38` exclusion conservative
rather than an error.

### 0.2 Superseded statements (the audited note is not edited)

| Audited note (at `9bcdedd`) | Superseded by |
|---|---|
| Title (line 1) and the summary paragraph (lines 3-16), insofar as they claim `O(nL)` for every primitive truth or "all balanced excursions" under the written theorem | §1 of this note |
| §0 Result, Theorem U bullet (lines 121-132) and coverage-map bullets (lines 110-120) | §§2-3, §5 |
| §2.2, the `U2(L)` display (lines 229-252) | §3 (same formula, now exact) |
| §3, Theorem U statement, step (2), proof, corollary (lines 254-309) | §2 |
| §5.1, Theorem C statement (lines 398-405) and its proof's union bound (lines 418-421) | §4 |
| §5.3, the sharpness instantiation and constant `C0` (lines 450-457) | §4.4 |
| §8(b) and §10, `O(nL log L)` vs `O(nL)` wording; §0 fastest-method bullet | §1, §5 |
| The `X10'` coverage framing (status line and §2.1 table) | §5 |

Everything else in the audited note stands as audited, in particular
Theorem R (§4 there), the turnpike lemma, the finite `L = 15` collision,
and the coverage-map rows other than the unique-letter row.

## 1. Repaired title and summary (repair 3)

**Title.**

> The `B = L` decoder at 5%: exact coverage, `O(nL log L)`
> singleton-letter decoding, a spectrum+pair refutation, and a conditional
> pair-list decoder (#506)

**Summary (proved statements only).** At `B = L` and exactly
`eps = 1/20`, with `n` iid uniform-start oriented reads of common length
`L`:

- **Unconditional, `O(nL)` time:** decoders on the classes of the
  coverage map of §5: all primitive truths for `L <= 9`; `R1`; `(H)` for
  `L >= 100` (alignment work guard under the sum hypothesis); the balanced
  four-block class `H_ACAG^bal` for `L >= 1600`; and the near-periodic
  total-1 home class for `L >= 2000` at its audited restricted range.
- **Unconditional, `O(nL log L)` time:** every primitive length-`L` truth
  having a letter of multiplicity 1 (Theorem U, repaired in §2), at
  `n >= 160 L(u + 1 + log2(2L))` reads and error `<= 2^-u`, or in packet
  form `C0 = 10^13`, `n >= C0 N*(L,L,delta)`, success `>= 1 - delta/C0`.
- **Unconditional, all primitive truths, exponential time:** estimate all
  order-`<= 9` counts at sharp samples and search all words; time
  `O(nL Q_L + 4^L Q_L L)` with `Q_L <= 9 * 4^9 L^8` (§8(a) of the audited
  note; unchanged). This is the fastest unconditional method proved in
  this note for the whole class.
- **Conditional on `(H-List)`:** the pair-list decoder of Theorem C
  (repaired in §4), `O(nL log L + T_A + O(M 4^9 L^9) + M nL)` time; with a
  polynomial lister and `M = L^{O(1)}` it is polynomial time.
- **`O(nL)` for every primitive truth is open**, and no general lower
  bound is claimed. `U2(L)` (the exact proved remainder, §3) is nonempty.

## 2. Theorem U: step (2) repaired (repair 1)

### 2.1 The defect is exactly the "exactly one" test (proved)

The written estimator's step (2) is: "if exactly one letter `X` has
rounded count `1` ... continue, else abstain". On the pair front-end good
event the rounded counts are the true counts.

- At `L = 2`, `S = AC` is primitive and both letters have multiplicity 1.
  Step (2) abstains, so the claimed success probability `>= 1 - 2^-u`
  fails. This is a proof, not a finite coincidence.
- Every balanced excursion `A^{a1} C A^{a2} G A^{a3} T` has the three
  distinct marker letters `C`, `G`, `T`, each occurring exactly once (the
  `A`-count `a1+a2+a3` may also be 1). Hence it has at least three
  singleton letters and the written rule abstains.

The audit's exhaustive DNA census `L = 2..8` finds `8944` primitive
classes with a singleton but only `5208` with exactly one (per `L`:
`6/0, 20/12, 54/12, 180/84, 572/252, 1884/972, 6228/3876`). The written
theorem covers at most the second column. These counts are verified
finite; the two counterexamples above are proofs.

### 2.2 Repaired theorem (supersedes Theorem U of the audited note)

**Theorem U (repaired).** *Let `S` be a primitive circular DNA word of
length `L >= 2` with some letter `X` of multiplicity exactly `1`. Let
`u >= 3` and `n >= 160 L(u + 1 + log2(2L))`. The estimator is:*

1. *estimate all labelled pair counts by the imported FFT front end and
   round;*
2. *if at least one letter `X` has rounded count `1` (from rounded
   `Q_0`), choose any such `X` and continue; otherwise abstain;*
3. *for each `d`, if exactly one letter `a` has rounded `Q_d(X,a) = 1`
   with the other three `0`, set `W_d = a`; otherwise abstain;*
4. *output the rotation class of `(W_0,...,W_{L-1})`.*

*Then:*

- *(completeness) if `S` has a letter of multiplicity 1, the output is
  `[S]` with probability `>= 1 - 2^-u`;*
- *(slice-soundness) for every primitive length-`L` truth, a wrong output
  (not `[S]`) occurs with probability `<= 2^-u`;*
- *(worst-case time) `O(nL log L)` word operations for every `n >= 1`.*

*Proof.* On the pair front-end good event (probability `>= 1 - 2^-u`,
imported) every rounded count equals `Q_d(a,b)`. Let `X` be any singleton
letter, at position `p`. Then `Q_d(X,a) = 1[S_{p+d} = a]`: for each `d`
exactly one `a` has value `1`, namely `S_{p+d}`, and all other letters
have value `0`. Steps (2)-(3) therefore pass and the read-off word is the
rotation of `S` starting at `p`, i.e. `[S]`. The choice among several
singleton letters is immaterial: each reads off the same class.

If `S` has no singleton, step (2) abstains on the good event (rounded
`Q_0` shows no count `1`). If `S` has a singleton but the rounded `X`-row
fails the pattern of step (3), that is also contained in the bad event.
Hence any wrong output, and any output at all when the truth has no
singleton, requires failure of the good event: probability `<= 2^-u`.
This is slice-soundness on `|S| = L`; the argument uses `h = L` through the
front end's expectations, and no claim is made for `|S| > L`. Time:
front end `O(nL log L)` (imported); steps (2)-(3) are `O(L)` table scans,
absorbed for `n >= 1`. For `n = 0` the estimator abstains after the
`O(L)` header check. `[]`

*Packet form (unchanged constants).* Take `u = t + 44`
(`2^-u <= delta/10^13` since `2^44 >= 10^13`, exact check §6). The threshold
satisfies `160 L(t + 45 + log2(2L)) <= 2720 L(t + ln L)` (using
`log2(2L) <= 1 + (100/69) ln L` from `ln 2 >= 0.69`), and
`2720 * 10^8 <= 10^13 = C0`, so `n >= C0 N*(L,L,delta)` implies the
front-end threshold because `N* >= 10^-8 L(t + ln L)`. With `C0 = 10^13`
the estimator succeeds with probability `>= 1 - delta/C0`.

*Corollary (excursions, restored).* Every balanced excursion
`A^{a1} C A^{a2} G A^{a3} T` (either marker orientation) has at least three
singleton letters when at least one marker is present, hence is decoded by
Theorem U in `O(nL log L)` time at the sharp scale. This does not
contradict the blocks note's `o(L)`-lag obstruction: Theorem U estimates
all lags by FFT. Whether excursions admit an `O(nL)` decoder is open.

### 2.3 What is superseded

The statement at lines 256-269 of the audited note, its proof at
270-287, the packet form at 289-294 and the corollary at 296-302 are
superseded by §2.2. The constants `160`, `10^13`, `2^44`, `2720` are
unchanged and re-verified. The slice-soundness scope (only `|S| = L`) is
unchanged; full `(P-sound)` against `|S| > L` is open and not claimed.

## 3. The exact remainder `U2(L)` (repair 1, continued)

### 3.1 Re-derivation (proved)

Let the **proved coverage** at `B = L` be the union of the audited classes
`L <= 9` (spectrum), `R1` (Euler), `(H)` for `L >= 100` (alignment,
modulo its work guard), `H_ACAG^bal` for `L >= 1600` (blocks), the
near-periodic total-1 home class `NP1-home` for `L >= 2000` (final note,
restricted range), and, after §2, `{has a letter of multiplicity 1}`.

**Proposition (exact remainder).** *For `L >= 10`, the complement of the
proved coverage is exactly*

```
U2(L) = { not R1 } cap ( {L < 100} union {not (H)} )
        cap { no letter of multiplicity 1 }
        \ ( H_ACAG^bal union NP1-home ).
```

*For `2 <= L <= 9` both sides are empty.* Proof: the complement is
`{not R1} cap {not L<=9} cap {not ((H) and L>=100)} cap {not H_ACAG} cap
{not NP1} cap {no singleton}`. For `L >= 10`, `{not L<=9}` is automatic and
`{not ((H) and L>=100)}` is `{L<100} or {not (H)}`. For `L <= 9`, every
primitive truth is `R1` (verified finite, exhaustive DNA `L <= 9`; the
audit also checked this), so the formula is empty, and the spectrum row
covers all truths. `[]`

This is the display of the audited note §2.2, which was wrong only because
the written theorem did not cover `{>= 2 singletons}`; the audit's F2
verified the mismatch at the `L = 27` excursion. With §2 it is exact. The
same caveats as the audited note apply: alignment work guard; `NP1-home` at
its audited restricted range.

### 3.2 Exact census to `L = 14` (verified finite)

The separate exact C census enumerates primitive DNA necklaces for
`L = 2..14` (Duval Lyndon-word generation, minimal-period filter, `R1` on
the `min(9,L)`-de Bruijn multigraph, singleton check; integer counts) and
classifies each class by `(R1, has singleton)`. At `L <= 14` the classes
`(H)`, `H_ACAG^bal` and `NP1-home` are vacuous (`L < 100`, `< 1600`,
`< 2000`), so `U2 = {not R1 and no singleton}` exactly.

| `L` | primitive classes | `R1` | has singleton | no singleton | exactly one singleton | not `R1`, singleton | `U2` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 6 | 6 | 0 | 0 | 0 | 0 |
| 3 | 20 | 20 | 20 | 0 | 12 | 0 | 0 |
| 4 | 60 | 60 | 54 | 6 | 12 | 0 | 0 |
| 5 | 204 | 204 | 180 | 24 | 84 | 0 | 0 |
| 6 | 670 | 670 | 572 | 98 | 252 | 0 | 0 |
| 7 | 2340 | 2340 | 1884 | 456 | 972 | 0 | 0 |
| 8 | 8160 | 8160 | 6228 | 1932 | 3876 | 0 | 0 |
| 9 | 29120 | 29120 | 20324 | 8796 | 14628 | 0 | 0 |
| 10 | 104754 | 104754 | 65196 | 39558 | 51948 | 0 | 0 |
| 11 | 381300 | 381300 | 205836 | 175464 | 175836 | 0 | 0 |
| 12 | 1397740 | 1397536 | 641444 | 756296 | 574740 | 72 | 132 |
| 13 | 5162220 | 5161764 | 1978836 | 3183384 | 1832436 | 264 | 192 |
| 14 | 19172790 | 19169130 | 6058428 | 13114362 | 5740188 | 1680 | 1980 |

Consequences (verified finite):

- `U2(L) = 0` for `2 <= L <= 11`, and `U2(12) = 132`, `U2(13) = 192`,
  `U2(14) = 1980`: the exact remainder first becomes nonempty at `L = 12`.
  The audited note only asserted emptiness for `L <= 9`.
- Every class is in exactly one of `R1`, `{not R1, singleton}` (covered by
  the repaired Theorem U) and `U2`: the three columns sum to the total for
  every `L <= 14`. This is the exact partition checked by the verifier.
- The `L <= 8` singleton columns agree with the audit's independent census
  (`8944` any, `5208` exactly one in total), and the totals agree with the
  Möbius primitive-class formula (`1,397,740` at `L = 12`, `19,172,790` at
  `L = 14`, matching the pair-class census in the audited note §6).

The closed forms used by the verifier (proved here): for `q` letters and
`t >= 0` let `h_q(t)` count words of length `t` in which no letter occurs
exactly once (`h_q(t) = t! [x^t] (sum_{c != 1} x^c/c!)^q`, computed by an
exact binomial DP). Then

- primitive classes `= (1/L) sum_{d|L} mu(d) 4^{L/d}`;
- no-singleton primitive classes `= (h_4(L) - 4^L + sum_{d|L} mu(d) 4^{L/d}) / L`
  (every non-primitive word is a repetition `k >= 2` and hence has no
  singleton);
- singleton primitive classes `= (4^L - h_4(L)) / L` (the difference of
  the two);
- exactly-one-singleton primitive classes `= 4 h_3(L-1)` (a word with
  exactly one singleton is never a repetition, and after fixing the
  singleton letter and position the rest uses the other three letters with
  no count `1`).

For `L = 2` the "exactly one" formula gives `0` and the no-singleton count
`0`; both match the table. These are finite counts, evidence only: they
do not prove `U2` nonempty for all large `L`. That is shown by explicit
families: the reflection mates of Theorem R (`L >= 30`, no singleton, not
`R1`, not `(H)`) and the doubled-marker excursions (`Theta(L^2)` classes,
no singleton, not `R1`, not `(H)`, not in the other covered classes), both
verified for instances in §6 and argued in the audited note §§2.2, 4.

## 4. Theorem C: the adaptive-test union bound (repair 2)

### 4.1 The defect (proved)

The assembly chooses the next separator **after** seeing earlier estimates.
The set of tests actually performed is therefore data-dependent. The
imported moment bound is for a **fixed** family of `N` tests: at exponent
`u+1` it reads

```
n >= C(r) L( (u+1) + 1 + log2(2N) ) = C(r) L( u + 2 + log2(2N) )
```

and gives exactness for all `N` tests simultaneously with probability
`>= 1 - 2^{-(u+1)}`. Charging only the `<= M` performed tests with
`N = M` is not justified, because that family was not fixed in advance.
This is the audit's F4. The qualitative argument (truth survives, each test
eliminates a candidate, at most `M-1` tests) is correct; only the union
bound and the displayed threshold change.

### 4.2 The fixed family containing every possible test (proved)

Let `Q_L = sum_{r=1}^{9} 4^r L^{r-1}` be the number of order-`<= 9` one-hot
queries at distinct offsets (the yardstick query count). A separator test
is a query of this form, together with the pair of candidates it was chosen
to separate. Hence every test that can ever be performed lies in the fixed
family

```
T_all = { (query, unordered pair of candidates) },
|T_all| = N_all <= C(M,2) Q_L.
```

(Using `N = Q_L` alone is also valid and gives an `M`-free bound; the
pair-based `N_all` is the tighter count and is used in the theorem.)

### 4.3 Repaired theorem (supersedes Theorem C of the audited note)

**Hypothesis `(H-List)` (unchanged).** There is a deterministic lister
which, from the exact labelled pair counts `Q`, outputs representatives of
all `M` rotation classes of the pair class in `T_A` word operations. The
statement that it holds with `M = L^{O(1)}` remains a **labelled
conjecture** (audited note §6), not a theorem; `(H-List)` itself is a
hypothesis.

**Theorem C (repaired).** *Conditionally on `(H-List)`, for every
primitive `S` there is a decoder at exponent `u >= 3` and*

```
n >= max{ 160 L(u + 2 + log2(2L)),
          C(R) L(u + 2 + log2(2N_all)) },      N_all = C(M,2) Q_L,
```

*with `R <= 9` the largest separator order used and `C(r)` as imported
(`C(2) = 42.3881..., C(3) = 101.5914..., C(4) = 197.6076...,
C(9) = 1662.0446...`, exact in §6), that returns `[S]` with probability
`>= 1 - 2^-u`, in worst-case time*

```
O(nL log L + T_A + T_sep + M nL),
T_sep <= M sum_{r=3}^{9} 4^r L^r = O(M 4^9 L^9).
```

*Proof (assembly).* Run the pair front end at exponent `u+1` (error
`<= 2^{-(u+1)}`) and list the `M` pair-class candidates by `(H-List)`; the
truth is among them. While more than one candidate remains, pick two
distinct remaining candidates and find a separating moment of order
`r <= 9` by comparing their exact count vectors (existence by yardstick
Theorem 4.3). Estimate that count from the reads. Every test performed
belongs to the fixed family `T_all` of §4.2, so the imported Bernstein
bound at `N = N_all` and exponent `u+1` applies to **all possible** tests
simultaneously: with probability `>= 1 - 2^{-(u+1)}` every performed test
is exact. The truth survives every test on that event; each test eliminates
at least one candidate, so at most `M-1` tests occur. The union bound over
the front end (`2^{-(u+1)}`) and the whole test family (`2^{-(u+1)}`) is
`2^-u` at the displayed threshold (the `+2` absorbs the two-stage split).
Costs: front end `O(nL log L)`; lister `T_A`; vector computation per
candidate at order `r`: at most `L^{r-1}` offset tuples times `4^r` patterns
times `O(L)` positions `= O(4^r L^r)`, summed over `r <= 9` and `M`
candidates; tests `(M-1) O(nL)`. `[]`

The only change from the audited Theorem C is `log2(2M)` replaced by
`log2(2N_all)`; the theorem's conclusion, time and `(H-List)` dependence
are unchanged. The audited threshold with `log2(2M)` is superseded.

### 4.4 Restated constant (proved arithmetic)

Let `M <= L^k`. Since `N_all <= (L^{2k}/2) Q_L` and
`Q_L <= 9 * 4^9 L^8`,

```
2 N_all <= 9 * 4^9 L^{2k+8} = 9 * 2^18 L^{2k+8} < 2^23 L^{2k+8},
log2(2N_all) < 23 + (2k+8) log2 L.
```

With `log2 L <= (100/69) ln L` (from `ln 2 >= 0.69`, exact check §6) set

```
D(k) = 1 + (2k+8)(100/69),
C0(k,R) = 10^8 * max{ 320, C(R) D(k) }.
```

Then `u + 2 + log2(2N_all) <= D(k)(u + ln L)` for `u >= 3`: the constant
term needs `u + 25 <= D(k) u`, i.e. `25 <= (2k+8)(100/69) u`, which holds
at `u = 3`, `k = 0` (`25 <= 2400/69 = 34.78...`) and hence for all
`k >= 0`, `u >= 3`. Also
`u + 2 + log2(2L) <= u + 3 + (100/69) ln L <= 2(u + ln L)` for `u >= 3`.
Therefore both threshold terms are at most
`max{320, C(R)D(k)} L(u + ln L)`, and using
`N*(L,L,2^-u) >= 10^-8 L(u + ln L)`:

```
n >= C0(k,R) N*(L,L,2^-u)  implies the Theorem C threshold.
```

Exact values (verified in §6): `D(1) = 1069/69 = 15.49...,`
`D(2) = 423/23 = 18.39...`, `D(3) = 1469/69 = 21.29...`, and
`C0(1,9) = 2.5749... x 10^12`, `C0(2,9) = 3.0567... x 10^12`,
`C0(3,9) = 3.5385... x 10^12`. These are larger than the audited
`C0(1,9) = 6.648 x 10^11`, `C0(2,9) = 9.972 x 10^11`,
`C0(3,9) = 1.330 x 10^12` because `N_all` is a larger fixed family.

## 5. Coverage map of `X10'` `(P-complete)` at `B = L` (repair 4)

### 5.1 What the interface requires (source fact)

`X10'` is Definition P (in [composition3-promise-506.md](composition3-promise-506.md)
§3.2) with `H_10 = {S in C_506 : |S| = L}`. `(P-complete)` asks, for one
branch `out_10`:

```
for every S in H_10, every B >= |S|, every integer u >= 3,
every n >= N_10(B,L,u) with N_10 <= c_10 N*(B,L,2^-u):
out_10 returns a VERIFY_u-accepted certificate for a rotation of S
with probability >= 1 - 2^-u, in worst-case O(nL) word-RAM work.
```

At `B = L` (where `B >= |S|` forces `|S| = L`), the exact map of what is
proved is below. "`h`-correct" means the estimator returns `[S]` with the
stated probability but does **not** supply a `VERIFY_u` certificate; it is
not `(P-complete)` as defined.

### 5.2 The map (each row at its cited status)

| Class | Method / source | Time | Reads | Verified certificate? | Status |
|---|---|---|---|---|---|
| `H_V union H_ACAG^bal` | shared-verifier selector, `V` + ACAG branches ([shared-verify-composition-506.md](shared-verify-composition-506.md) Cor. 4.5, audited) | `O(nL)` | `C_BL N*(L,L,delta)`, `C_BL = 3 x 10^14` | **yes** (one fixed `VERIFY_u`) | imported audited; proper subclass |
| all primitive, `L <= 9` | `L`-mer spectrum | `O(nL)` | `14000 L(t+ln L)` | no | imported audited (`h`-correct) |
| `R1` | Euler | `O(nL)` | `14000 L(u+ln L)` | no | imported audited (`h`-correct) |
| `(H)`, `L >= 100` | alignment | `O(nL)`* | `500(t+ln L)` | no | imported audited; *work guard needs sum hypothesis; not `(P-sound)` as used |
| `H_ACAG^bal`, `L >= 1600` | blocks | `O(nL)` | `24000 L(t+ln L)` | yes in the shared composition | imported audited |
| `NP1-home`, `L >= 2000` | folding | `O(nL)` | `350 L(u+ln L)`, `C0 = 7000`, `c_q = 3.5 x 10^10` | no | imported audited at `s <= 16L-3`; `(P-sound)` outside open |
| **letter of multiplicity 1, any `L`** | **pair read-off (Theorem U, repaired §2)** | **`O(nL log L)`** | **`160 L(u+1+log2(2L))`; `C0 = 10^13`** | **no** | **proved here; not `O(nL)`** |
| full-support words and others with a lister | Theorem C (§4), conditional | `O(nL log L + T_A + T_sep + M nL)` | `C0(k,R) N*` under `M <= L^k` | no | conditional on `(H-List)` |
| **all of `H_10`** | — | **`O(nL)` not known** | `c_10 N*` not known | **not supplied** | **open** |

Notes, each at its stated epistemic level:

- **`H_V` containment.** `H_V = ((H) cap R1 cap {L >= 100}) union {L <= 9}`.
  `H_V subset R1` is true **in fact** for DNA, because every primitive
  truth at `L <= 9` is `R1` (verified finite); it does not follow from the
  displayed definition alone, which contains `{L <= 9}` separately. The
  audit's F8 is thus a wording point, not a false claim.
- **Verified vs `h`-correct.** Only the first row supplies a
  `VERIFY_u`-accepted certificate. The other unconditional rows are
  `h`-correct decoders; the audited note's table conflated these with
  `(P-complete)`. The exponential all-truth method of §8(a) also supplies
  no certificate.
- **`O(nL)` vs `O(nL log L)`.** The unique-letter row is
  `O(nL log L)`, not `O(nL)`; the all-lag FFT front end is the reason
  (audited note §7, blocker 1). The only `O(nL)` verified class is the
  first row.
- **`U2` is nonempty**, so the `h`-correct union is proper: `U2(12) = 132`,
  `U2(13) = 192`, `U2(14) = 1980` (census §3), and explicit `U2` families
  exist for all large `L` (reflection mates `L >= 30`, doubled excursions).
- **`(P-sound)`.** It is a separate clause. The dense branch `G*` satisfies
  it at `B = L` with absolute `C0 = 2^42` ([full-read-bl-certificate-506.md](full-read-bl-certificate-506.md)
  Theorem 3.3, audited). `G*` is not `(P-complete)` at the `B = L` scale
  (same note, Proposition 3.4: it abstains below `4^{L+1}` reads while
  `(P-complete)` would need at most `c_q 15000 L(3+ln L) + 1`). Hence
  soundness is available while completeness is not.

### 5.3 Exact reading (source facts and proved remainder)

**Unconditional:** `h`-correct at sharp scale on the union of the
unconditional rows above (unique-letter at `O(nL log L)`), and in `O(nL)`
on the subclass
union `{L<=9} union R1 union {(H), L>=100} union H_ACAG^bal union NP1-home`.
**Conditional on `(H-List)`:** Theorem C on the pair-class of every
primitive truth, with the threshold and constant of §4.
**Fastest unconditional method for all truths:** the exponential yardstick
decoder `O(nL Q_L + 4^L Q_L L)` at `n >= 14000 L(t + ln L)`.
**Open:** `(P-complete)` of `X10'` on all of `H_10` (equivalently an
`O(nL)` verified decoder for every primitive length-`L` truth at
`c_10 N*`), and `(P-sound)` of any all-truth branch other than the
`G*` soundness clause.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_bl_decoder_fix.py` (standard
library only; exact `Fraction`/integer arithmetic; the exhaustive blocks
are evidence for the finite instances only). It checks, among others: the
written Theorem U abstains on `AC` and on the `L = 27` excursion while the
repaired rule reads them off; the DNA singleton census `L <= 9` against
the audit's `L <= 8` numbers and against the closed forms; the recorded
`L <= 14` census against independent closed-form counts and the exact
partition `total = R1 + (not R1, singleton) + U2`; the `U2` instances and
emptiness claims; the repaired Theorem C arithmetic (`N_all`, `D(k)`,
`C0(k,R)`); and the coverage-map constants.

Recorded output 2026-12-12:

```
[ok] L=2, S=AC is primitive with two letters of multiplicity 1 (exact)
[ok] written step (2) ("exactly one") abstains on AC
[ok] repaired step (2) (pick any singleton) reads AC off correctly
[ok] balanced excursion L=27 has three singleton markers (exact)
[ok] written step (2) abstains on the balanced excursion L=27
[ok] repaired step (2) reads the L=27 excursion off correctly
[ok] DNA L=2: primitive 6, singleton 6, exactly one 0 matches the closed forms (exact exhaustive)
[ok] DNA L=3: primitive 20, singleton 20, exactly one 12 matches the closed forms (exact exhaustive)
[ok] DNA L=4: primitive 60, singleton 54, exactly one 12 matches the closed forms (exact exhaustive)
[ok] DNA L=5: primitive 204, singleton 180, exactly one 84 matches the closed forms (exact exhaustive)
[ok] DNA L=6: primitive 670, singleton 572, exactly one 252 matches the closed forms (exact exhaustive)
[ok] DNA L=7: primitive 2340, singleton 1884, exactly one 972 matches the closed forms (exact exhaustive)
[ok] DNA L=8: primitive 8160, singleton 6228, exactly one 3876 matches the closed forms (exact exhaustive)
[ok] DNA L=9: primitive 29120, singleton 20324, exactly one 14628 matches the closed forms (exact exhaustive)
[ok] repaired rule reads off every singleton DNA class L<=9 (exact exhaustive)
[ok] written rule abstains on every multi-singleton DNA class L<=9 (so it covers at most the exactly-one column)
[ok] DNA L=2..9: singleton classes outnumber exactly-one classes (L=2:6/0, L=3:20/12, L=4:54/12, L=5:180/84, L=6:572/252, L=7:1884/972, L=8:6228/3876, L=9:20324/14628)
[ok] L=2..8 singleton/exactly-one counts equal the audit census (6/0, 20/12, 54/12, 180/84, 572/252, 1884/972, 6228/3876)
[ok] L<=14 census: totals, no-singleton, singleton and exactly-one columns equal the closed forms (recorded exact C run)
[ok] L<=14 census: exact partition total = R1 + (not R1, singleton) + U2, and U2 = total - R1 - (not R1, singleton); exhaustive Python agrees at L<=9
[ok] U2 is empty for L<=11 and equals 132, 192, 1980 at L=12,13,14 (exact census)
[ok] L=27 excursion: not R1, not (H), has a singleton, so it is NOT in U2 under the repaired theorem (exact)
[ok] reflection mate L=30: not R1, not (H), no singleton (exact)
[ok] reflection mate L=30 lies in U2 (other classes vacuous at L<100) (exact)
[ok] doubled excursion L=1600: not R1, no singleton, W_1 > L/10 so not (H) (exact Fraction)
[ok] C(2)=42.3881 in (42,43) and < 160 (exact)
[ok] C(3)=101.5914 in (101,102) (exact)
[ok] C(4)=197.6076 in (197,198) (exact)
[ok] C(9)=1662.0446 in (1662,1663) and < 1e5 (exact)
[ok] C(r) increasing for 2 <= r <= 9 (exact)
[ok] ln 2 >= 0.693135 > 0.69 via the atanh(1/3) series (exact rationals)
[ok] Q_L <= 9*4^9*L^8 at L=2 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=3 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=5 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=17 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=100 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=1600 (exact)
[ok] 2^44 >= 1e13 (exact)
[ok] 160(t+45+log2(2L)) <= 2720(t+lnL) for t>=3: 160*46 <= 2720*3 and 160*100/69 <= 2720 (exact rationals)
[ok] 2720/1e-8 = 2.72e11 <= 1e13 = C0 (exact integers)
[ok] 2 N_all <= 9*4^9 L^{2k+8} < 2^23 L^{2k+8} for k=0..3 at sample L (hence log2(2N_all) < 23+(2k+8)log2 L) (exact integers)
[ok] u+25 <= D(k)u at u=3: 25 <= (2k+8)(100/69)*3 for k=0..3 (exact rationals)
[ok] C0(k=1,R=9) = 2.574965e+12 dominates both repaired Theorem C thresholds (exact)
[ok] C0(k=1,R=9) = 2.574965e+12 matches the note (1% bracket, exact)
[ok] C0(k=2,R=9) = 3.056717e+12 dominates both repaired Theorem C thresholds (exact)
[ok] C0(k=2,R=9) = 3.056717e+12 matches the note (1% bracket, exact)
[ok] C0(k=3,R=9) = 3.538469e+12 dominates both repaired Theorem C thresholds (exact)
[ok] C0(k=3,R=9) = 3.538469e+12 matches the note (1% bracket, exact)
[ok] near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)
[ok] shared verifier B=L: 4 G_=/c_ = 4e13 and 125*2.4e12 = 3e14 are <= C_BL = 3e14 (exact)
[ok] every primitive DNA class L<=9 is R1 (exact exhaustive), so H_V subset R1 holds in fact although the displayed H_V has a {L<=9} term
OK: all B=L decoder repair checks passed
```

## 7. Limitations

- `O(nL)` for every primitive truth is **not proved**; the repaired
  Theorem U is `O(nL log L)`, Theorem C is conditional on `(H-List)`, and
  the unconditional all-truth method is exponential in time. `U2` is
  nonempty.
- `(H-List)` (polynomial pair-class listing with non-integral phases) is
  open; the polynomial pair-class bound is a labelled conjecture, not a
  result.
- Theorem U's slice-soundness is proved only on `|S| = L`; full
  `(P-sound)` for the unique-letter branch against `|S| > L` is open.
- The alignment work guard, `NP1-home`'s restricted range, and
  `(P-sound)` outside its home class are at their audited scopes.
- The census is finite evidence; it is not a proof of any all-`L`
  statement. No Lean, no manuscript change, no milestone completion, no
  general lower bound. Exactly `eps = 1/20`.

## Ledger

- **Question.** The audit of the `B = L` decoder at `9bcdedd` found
  Theorem U's step (2) too narrow, `U2` consequently inexact, a
  title overclaim, and an unjustified adaptive-test union bound in
  Theorem C. Do the four named repairs, with exact finite checks, and
  restate the `X10'` `(P-complete)` coverage map at `B = L`.
- **Result.** Repaired: (1) Theorem U step (2) now reads "at least one
  singleton, choose any"; its proof goes through verbatim and the
  excursion corollary is restored; `U2` is exact as displayed, with
  `U2 = 0` for `L <= 11` and `132, 192, 1980` at `L = 12,13,14` (exact
  census). (2) Theorem C now union-bounds the fixed family
  `N_all = C(M,2) Q_L` of all possible tests; the threshold uses
  `log2(2N_all)` and `C0(k,R) = 10^8 max{320, C(R)(1+(2k+8)100/69)}`
  (e.g. `3.5385 x 10^12` at `k = 3`, `R = 9`). (3) The title/summary no
  longer claim `O(nL)` for every primitive truth; unconditional
  `O(nL)` is on subclasses, unconditional `O(nL log L)` covers every
  singleton-letter truth, the general unconditional method is
  exponential, and a polynomial decoder is conditional on `(H-List)`.
  (4) The `X10'` `(P-complete)` map at `B = L` now separates verified
  certificates (`H_V union H_ACAG^bal`, `C_BL = 3 x 10^14`, `O(nL)`)
  from `h`-correct decoders, records `O(nL log L)` for the singleton
  class, and marks the full `H_10` interface open; `(P-sound)` is
  available from `G*` at `C0 = 2^42`.
- **Epistemic class.** Analytical research repair note. The Theorem U
  repair, the `U2` exactness proposition, the `N_all` union bound and the
  `C0` arithmetic are proofs; the `L <= 14` census and the instance checks
  are verified finite computations (evidence only); `(H-List)` is a
  hypothesis and its polynomial bound a labelled conjecture; the
  `O(nL)` all-lag question and full `(P-sound)` are open. Not an
  independent audit, no Lean, no milestone claim.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented single-strand reads; imported audited statements
  at their audited scope; the audit branch read from the object store
  without merging.
- **Evidence.** §§2-5 proofs; the exact C census of §3 (method and table);
  the companion verifier output in §6; the audited note and its audit.
- **Failed approaches.** The written "exactly one singleton" rule (fails
  on `AC` and all balanced excursions); charging the adaptive tests as
  `N = M` (not a fixed family); claiming `O(nL)` for every primitive truth
  (the title's overclaim); treating `h`-correct decoders as
  `(P-complete)` without a `VERIFY_u` certificate. None of these is an
  impossibility proof.
- **Recommended next packet.** Attack `(H-List)` (polynomial pair-class
  listing, especially non-integral phases), decide `O(nL)` all-lag pair
  correlation, extend Theorem U to count-2 letters, and seek a `VERIFY_u`
  certificate interface for the `B = L` decoders. An audit of this repair
  note should re-check only the changed statements.
- **Branch and commit.** `research/506-s49-bldfix-20261212`, based on
  `origin/optimal-noisy` at `e18cebb`, merged with
  `origin/research/506-s49-bldec-20261212` at `9bcdedd` by a plain
  `git merge` (merge commit `499b354`); this note and its verifier are
  committed on top (signed). The audit branch
  `research/506-s49-bldaudit-20261212` at `94b42a5` was not merged.
