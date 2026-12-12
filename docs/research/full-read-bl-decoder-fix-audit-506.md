# Independent re-audit of the `B = L` decoder repairs (#506, milestone 2, `X10'` `(P-complete)` at `B = L`)

Status: **independent audit**, not the author's note. Session 49, 2026-12-12,
branch `research/506-s49-bldfaudit-20261212`, based on `origin/optimal-noisy`
at `e18cebb`. Audited: `full-read-bl-decoder-fix-506.md` and
`verify_506_full_read_bl_decoder_fix.py` at `7358c6a` on
`origin/research/506-s49-bldfix-20261212` (that branch merges
`origin/research/506-s49-bldec-20261212` at `9bcdedd` with the plain merge
`499b354`). Prior audit read at `94b42a5` on
`origin/research/506-s49-bldaudit-20261212`. Neither audited branch was
edited. No Lean, no manuscript or slide change, no merge, no GitHub post.
Exactly `eps = 1/20`; no other noise rate is considered and no milestone
completion is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy`:
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (`R1`),
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(`H_V`, `C_BL`, Corollary 4.5),
[near-periodic-final-506.md](near-periodic-final-506.md) (`C = 350`,
`c_q = 3.5 x 10^10`), [full-read-blocks-506.md](full-read-blocks-506.md),
[alignment-promise-check-506.md](alignment-promise-check-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (Definition P),
and the accepted `506` notes on the branch.

Companion bounded verifier:
[verify_506_full_read_bl_decoder_fix_audit.py](verify_506_full_read_bl_decoder_fix_audit.py)
(standard library only; exact `Fraction`/integer arithmetic). Recorded output
is in §7.

Labels: **proved** (argument written here), **imported** (proved in an audited
note named), **verified finite** (exact bounded computation, evidence only),
**open**, **conjecture** (labelled, unproved).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. Theorem U step (2) accepts any singleton; proof, AC at `L = 2`, excursions, `C0` | **PASS** |
| 2. `U2` re-derived as the exact remainder; census values | **FAIL on the values** (the census uses a different `R1`); the formula, the partition identity and the closed-form columns **PASS** |
| 3. Theorem C: `N_all = C(M,2) Q_L`, `log2(2N_all)`, `C0(k,R)`, `k = 3, R = 9` | **PASS** (two minor exposition remarks) |
| 4. Title and summary: no `O(nL)` claim for every primitive truth; the three-way split | **PASS** on the `O(nL)` claim and the split; the phrase "exact coverage" inherits item 2 |
| 5. `X10'` `(P-complete)` map at `B = L`: verified certificates vs `h`-correct; `H_10` open | **PASS** |
| 6. Verifier runs and is exact; merge safety | Verifier **runs with exact arithmetic but encodes the wrong `R1`** (item 2); **merge PASS** |

Overall: the Theorem U repair, the Theorem C union bound and constant, the
title/summary split and the `X10'` map are correct as repaired. The `U2`
census is not: its `R1` predicate is not the `R1` of the coverage map, so the
displayed `U2` values are wrong from `L = 10` on. The corrected values are in
§2.3.

## 1. Theorem U (item 1): PASS

**Re-derived proof (proved).** On the pair front-end good event (imported,
probability `>= 1 - 2^-u`) every rounded count is the true `Q_d(a,b)`. If `X`
is a singleton at position `p`, then `Q_d(X,a) = 1[S_{p+d} = a]`: for each `d`
exactly one `a` has value `1`, namely `S_{p+d}`, and the other three are `0`.
Hence step (2) (any singleton) and step (3) (the pattern) pass, and
`W_d = S_{p+d}`, so the output is the rotation class `[S]`. Different
singleton choices read the same class. Completeness follows. For
slice-soundness: if the truth has no singleton, step (2) abstains on the good
event; if it has one, step (3) cannot fail on the good event. So any wrong
output, and any output at all when there is no singleton, needs the bad
event: probability `<= 2^-u`. Time is the imported `O(nL log L)` front end
plus `O(L)` scans, for `n >= 1`; for `n = 0` it abstains after the `O(L)`
header check.

**The two counterexamples (proved).** `AC` at `L = 2` has two singleton
letters, so the written "exactly one" rule abstains; the repaired rule reads
it off. A balanced excursion `A^{a1} C A^{a2} G A^{a3} T` (either marker
orientation) has the three singleton markers `C`, `G`, `T`, so the written
rule abstains. Both words are primitive: a word that is a repetition `k >= 2`
has every letter count divisible by `k`, hence no count `1`. The `L = 27`
instance `A^8 C A^8 G A^8 T` is checked exactly in the verifier.

**Constant `C0` (unchanged, correctly restated).** `2^44 >= 10^13`, so
`u = t + 44` gives `2^-u <= delta/10^13`. Using
`log2(2L) <= 1 + (100/69) ln L` and `ln 2 >= 0.69`,
`160(t + 45 + log2(2L)) <= 2720(t + ln L)` follows from
`160 * 46 <= 2720 * 3` and `160 * 100/69 <= 2720`; and
`2720 * 10^8 <= 10^13 = C0`. With the imported
`N* >= 10^-8 L(t + ln L)`, `n >= C0 N*` implies the front-end threshold and
success `>= 1 - delta/C0`. All four inequalities are checked exactly.

**Minor remark.** The comparison uses `t >= 3`, i.e. `delta <= 1/8`, which is
exactly the packet's range; the note text does not say this while its
verifier does. Not a mathematical error in scope.

## 2. The exact remainder `U2` (item 2): FAIL on the values

### 2.1 The proposition is correct (proved)

For `L >= 10` the complement of the proved coverage is
`{not R1} cap ({L < 100} union {not (H)}) cap {no singleton} \ (H_ACAG^bal union NP1-home)`,
because `{not L <= 9}` is automatic and
`not ((H) and L >= 100)` is `{L < 100} or {not (H)}`. For `L <= 9` every
primitive truth is `R1` (verified finite, and independently again here), so
the formula is empty and the spectrum row covers all truths. This is the
audited note's display, now exact after the Theorem U repair. I agree with it,
modulo the alignment work guard and the near-periodic restricted range already
stated.

### 2.2 The census does not use the `R1` of the coverage map

The `R1` row of the coverage map is the `R1` of
[full-read-dispatch-506.md](full-read-dispatch-506.md) §2: every vertex of the
`k_s`-de Bruijn multigraph has at most one **non-loop** out-edge counted with
multiplicity, where a loop is an edge whose source and target vertices
coincide (the dispatch note's Lemma 3.1: the loop at `v = a^{k-1}` is `a^k`).

The shipped verifier's `R1` helper instead discards an exit `a` whenever
`a == v[0]`. At a non-constant vertex `v`, the edge with `a == v[0]` is not a
loop (its target is `v[1:] + a != v`), but it is discarded. Hence the helper
accepts a strict superset of `R1`.

**Explicit instance (proved, finite).** `AAACAACAAC` at `L = 10` is primitive
and has no singleton (`A` seven times, `C` three times). The vertex
`AACAACAA` has two non-loop exits, so the word is **not** `R1`; yet the
shipped predicate accepts it. Since `L < 100` and `H_ACAG^bal`, `NP1-home`
are vacuous there, it lies in the true `U2(10)`. Therefore `U2(10) >= 1` and
the claim "`U2` is empty for `L <= 11`" is false.

The shipped `R1` column matches the first-symbol predicate exactly at every
`L` (the verifier reproduces it exhaustively for `L <= 11`), which identifies
the source of the discrepancy.

### 2.3 Corrected census (verified finite)

Primitive DNA necklaces, computed twice with independent exact C programs
(FKM necklace enumeration; exhaustive word enumeration with a KMP period
test), agreeing at every `L <= 14`; the Python FKM enumeration in the
companion verifier reproduces every column for `L <= 11`. `R1` here is the
mathematical one.

| `L` | total | `R1` | singleton | no singleton | exactly one | not `R1`, singleton | `U2` | shipped `R1` | shipped `U2` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 6 | 6 | 0 | 0 | 0 | 0 | 6 | 0 |
| 3 | 20 | 20 | 20 | 0 | 12 | 0 | 0 | 20 | 0 |
| 4 | 60 | 60 | 54 | 6 | 12 | 0 | 0 | 60 | 0 |
| 5 | 204 | 204 | 180 | 24 | 84 | 0 | 0 | 204 | 0 |
| 6 | 670 | 670 | 572 | 98 | 252 | 0 | 0 | 670 | 0 |
| 7 | 2340 | 2340 | 1884 | 456 | 972 | 0 | 0 | 2340 | 0 |
| 8 | 8160 | 8160 | 6228 | 1932 | 3876 | 0 | 0 | 8160 | 0 |
| 9 | 29120 | 29120 | 20324 | 8796 | 14628 | 0 | 0 | 29120 | 0 |
| 10 | 104754 | 104742 | 65196 | 39558 | 51948 | 0 | **12** | 104754 | 0 |
| 11 | 381300 | 381120 | 205836 | 175464 | 175836 | 24 | **156** | 381300 | 0 |
| 12 | 1397740 | 1397224 | 641444 | 756296 | 574740 | 192 | **324** | 1397536 | 132 |
| 13 | 5162220 | 5158680 | 1978836 | 3183384 | 1832436 | 1080 | **2460** | 5161764 | 192 |
| 14 | 19172790 | 19158654 | 6058428 | 13114362 | 5740188 | 5424 | **8712** | 19169130 | 1980 |

The partition `total = R1 + (not R1, singleton) + U2` holds in every row of
both tables (it holds for any `R1` predicate, which is why it did not catch
the error). The columns `total`, `singleton`, `no singleton` and `exactly one`
agree exactly with the shipped table and with the independent closed forms
`(1/L) sum_{d|L} mu(d) 4^{L/d}`, `(h_4(L) - 4^L + sum mu(d) 4^{L/d})/L`,
`(4^L - h_4(L))/L`, `4 h_3(L-1)` (the verifier computes `h_q` by direct
count-vector enumeration, not by the shipped binomial DP).

Consequences: `U2 = 0` for `2 <= L <= 9`, and
`U2 = 12, 156, 324, 2460, 8712` at `L = 10, 11, 12, 13, 14`. The exact
remainder first becomes nonempty at `L = 10`, not `L = 12`; the displayed
`132, 192, 1980` are the values for the first-symbol predicate.

### 2.4 What survives

The formula of §2.1, the partition, `U2 != empty` (now stronger), the
reflection-mate and doubled-excursion membership arguments, and the
finite-instance checks of the reflection mate at `L = 30` and the `L = 27`
excursion. Only the `R1`-dependent numbers are wrong.

## 3. Theorem C (item 3): PASS

**Union bound (proved).** A separator test is a one-hot query at distinct
offsets together with the unordered pair of candidates it separates. Every
test that can be performed lies in the fixed family
`T_all = {(query, pair)}` with `|T_all| <= C(M,2) Q_L`, where
`Q_L = sum_{r=1}^{9} 4^r L^{r-1}` (one offset is normalised to `0`, so
`L^{r-1}` bounds the remaining offset tuples; this is an upper bound, not an
exact count). The imported Bernstein bound at exponent `u+1` applies
simultaneously to all `N_all = C(M,2) Q_L` fixed tests, so the displayed
threshold `C(R) L(u + 2 + log2(2N_all))` is justified; the two stages
(front end and tests) give `2 * 2^{-(u+1)} = 2^-u`. The assembly (truth
survives, each test eliminates one candidate, at most `M-1` tests) and the
time `O(nL log L + T_A + T_sep + M nL)` with
`T_sep = O(M 4^9 L^9)` are unchanged and correct.

**Constant (proved arithmetic).** `2N_all <= 9 * 4^9 L^{2k+8} < 2^23 L^{2k+8}`
for `M <= L^k`, hence `log2(2N_all) < 23 + (2k+8) log2 L`. With
`log2 L <= (100/69) ln L` and
`D(k) = 1 + (2k+8)100/69`,
`u + 2 + log2(2N_all) <= D(k)(u + ln L)`; and
`u + 2 + log2(2L) <= 2(u + ln L)` for `u >= 3`. Thus
`C0(k,R) = 10^8 max{320, C(R) D(k)}` dominates both threshold terms. I
recomputed `C(2) = 42.3881...`, `C(3) = 101.5914...`, `C(4) = 197.6076...`,
`C(9) = 1662.0446...`, `D(1) = 1069/69`, `D(2) = 423/23`, `D(3) = 1469/69`,
and `C0(3,9) = C(9) D(3) 10^8 = 3.538468898... x 10^12` exactly.

**Minor remarks.** (i) The sentence "the constant term needs `u + 25 <= D(k)u`"
uses only the `u` part of `D(k)(u + ln L)`; the `ln L` part is what absorbs
`(2k+8) log2 L`. The conclusion is correct; the sentence is compressed.
(ii) If `M = 1` then `N_all = 0` and `log2(2N_all)` is undefined; no test is
needed in that case, so the threshold term should be read as `0` (or the
theorem restricted to `M >= 2`). Not material.

## 4. Title and summary (item 4): PASS

The title is "The `B = L` decoder at 5%: exact coverage, `O(nL log L)`
singleton-letter decoding, a spectrum+pair refutation, and a conditional
pair-list decoder": it no longer claims `O(nL)` for every primitive truth.
The summary's split is correct: unconditional `O(nL)` on the listed
subclasses (a union of decoders, not one decoder), unconditional
`O(nL log L)` for every singleton-letter truth, unconditional exponential time
for all truths, and polynomial time conditional on `(H-List)`. It also states
`O(nL)` for every primitive truth is open and claims no general lower bound.
The one sentence that inherits item 2 is the pointer to `U2` as "the exact
proved remainder": the remainder formula is exact, the quoted values are not.
"Exact coverage" in the title is therefore overstated by the `R1` census error.

## 5. `X10'` `(P-complete)` map at `B = L` (item 5): PASS

The interface quote matches Definition P in
[composition3-promise-506.md](composition3-promise-506.md) §3.2 with
`H_10 = {S in C_506 : |S| = L}`: at `B = L`, `B >= |S|` forces `|S| = L`, and
`(P-complete)` asks for one branch returning a `VERIFY_u`-accepted certificate
for a rotation of `S`, with probability `>= 1 - 2^-u`, at `O(nL)` work and
`N_10 <= c_10 N*`.

- **Verified certificates.** [shared-verify-composition-506.md](shared-verify-composition-506.md)
  Corollary 4.5 gives `H_V union H_ACAG^bal`, `C_BL = 3 x 10^14`, `O(nL)`,
  with the one shared fixed `VERIFY_u`. Its arithmetic checks:
  `4 G_=/c_ = 4 x 10^13 <= 3 x 10^14` and `125 * 2.4 x 10^12 = 3 x 10^14`.
- **`h`-correct only.** The `L <= 9` spectrum, `R1` Euler, `(H)` alignment
  (work guard), `NP1-home` and the repaired Theorem U rows return `[S]` but
  supply no `VERIFY_u` certificate; Theorem C is conditional on `(H-List)`.
  They are correctly separated from the first row.
- **Open.** The "all of `H_10`" row is marked open, including `O(nL)` and
  `c_10 N*`, and no certificate is claimed. This matches the `X10'` status in
  the composition note ("`h`-correct on subclasses; verified form OPEN").
- **`H_V` containment.** `H_V = ((H) cap R1 cap {L >= 100}) union {L <= 9}`.
  Every primitive DNA truth at `L <= 9` is `R1` (exhaustively checked here
  with the true predicate), so `H_V subset R1` holds in fact even though the
  display has the `{L <= 9}` term. This is the audit's F8 wording point, and
  the repair note states it correctly.
- **Near-periodic row.** `C = 350`, `C_0 = 7000`, `c_q = 3.5 x 10^10` are the
  values of [near-periodic-final-506.md](near-periodic-final-506.md) at its
  audited restricted range; the older values in the shared-verifier table are
  not used.
- **Proper subclass.** `H_V union H_ACAG^bal` is proper, and the corrected
  `U2` is even larger than the repair note says.

## 6. Verifier and merge safety (item 6)

**Verifier runs, arithmetic exact, but it encodes the wrong `R1`.** I ran
`verify_506_full_read_bl_decoder_fix.py` at `7358c6a`: it exits `0` with all
checks ok. Every non-trivial check uses integers or `Fraction`; the only
floating use is `math.log(L)` to choose `k_a = max(1, ceil(ln L))`, and at the
tested `L = 27, 30, 1600` the ceiling is far from a boundary, so no conclusion
depends on rounding. Its `R1` helper is the first-symbol predicate of §2.2, so
its census and its `U2` assertion validate the shipped values rather than the
`R1` of the coverage map. Its closed-form census checks are correct and do
pass. The `L = 27`, `L = 30` and `L = 1600` instance checks are also correct
under the true `R1` (I repeated the first two).

**Merge safety: PASS.** After `git fetch origin --prune`,
`origin/optimal-noisy` is `e18cebb`; `git merge-base origin/optimal-noisy
7358c6a` is `e18cebb`. `git log --merges origin/optimal-noisy..7358c6a`
contains exactly one commit, `499b354`, whose parents are `e18cebb` and
`9bcdedd` (a plain two-parent merge, no conflicts). `git merge-tree
--write-tree origin/optimal-noisy 7358c6a` and the same with `94b42a5` both
exit `0`; merging `7358c6a` and then `94b42a5` into `e18cebb` also exits `0`
with no conflicts. Both branches only add files under `docs/research/`.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_decoder_fix_audit.py`
(standard library only; exact `Fraction`/integer arithmetic; bounded
computations are evidence for the finite instances only). It checks: the
Theorem U repair on `AC`, the `L = 27` excursion and every singleton DNA class
`L <= 9`; the packet-form inequalities; the auditor census against the closed
forms and the partition; FKM agreement for `L <= 11`; the `R1` counterexample
`AAACAACAAC` and the shipped first-symbol column; the corrected `U2`; the
Theorem C log bound, `D(k)` and `C0(k,9)` including `C0(3,9)` exactly; and the
coverage constants.

Recorded output 2026-12-12, exit 0:

```
[ok] L=2, S=AC is primitive with two letters of multiplicity 1 (exact)
[ok] written step (2) ("exactly one") abstains on AC
[ok] repaired step (2) (pick any singleton) reads AC off correctly
[ok] balanced excursion L=27 is primitive with three singleton markers (exact)
[ok] written step (2) abstains on the balanced excursion L=27
[ok] repaired step (2) reads the L=27 excursion off correctly
[ok] DNA L=2: primitive 6, singleton 6, exactly one 0 match the closed forms (exact exhaustive)
[ok] DNA L=3: primitive 20, singleton 20, exactly one 12 match the closed forms (exact exhaustive)
[ok] DNA L=4: primitive 60, singleton 54, exactly one 12 match the closed forms (exact exhaustive)
[ok] DNA L=5: primitive 204, singleton 180, exactly one 84 match the closed forms (exact exhaustive)
[ok] DNA L=6: primitive 670, singleton 572, exactly one 252 match the closed forms (exact exhaustive)
[ok] DNA L=7: primitive 2340, singleton 1884, exactly one 972 match the closed forms (exact exhaustive)
[ok] DNA L=8: primitive 8160, singleton 6228, exactly one 3876 match the closed forms (exact exhaustive)
[ok] DNA L=9: primitive 29120, singleton 20324, exactly one 14628 match the closed forms (exact exhaustive)
[ok] repaired rule reads off every singleton DNA class L<=9 (exact exhaustive)
[ok] written rule abstains on every multi-singleton DNA class L<=9
[ok] singleton/exactly-one counts L=2..9: 6/0, 20/12, 54/12, 180/84, 572/252, 1884/972, 6228/3876, 20324/14628 (exact)
[ok] 2^44 >= 1e13 (exact)
[ok] 160(t+45+log2(2L)) <= 2720(t+lnL) for t>=3 (delta<=1/8): 160*46 <= 2720*3 and 160*100/69 <= 2720 (exact)
[ok] 2720/1e-8 = 2.72e11 <= 1e13 = C0 (exact integers)
[ok] auditor census L<=14: total, singleton, no-singleton and exactly-one columns equal the closed forms (exact)
[ok] auditor census L<=14: total = R1 + (not R1, singleton) + U2 and total = singleton + no-singleton (exact)
[ok] FKM enumeration in Python reproduces the auditor census exactly for every L <= 11 (true R1)
[ok] L=10 word AAACAACAAC is primitive with no singleton (exact)
[ok] AAACAACAAC is NOT R1 (source != target at a vertex with two non-loop exits) but passes the shipped first-symbol predicate
[ok] AAACAACAAC lies in the true U2 at L=10 (H, H_ACAG, NP1 vacuous)
[ok] the shipped U2(10) = 0 is refuted: the true U2(10) = 12
[ok] the shipped R1 column for L <= 11 equals the first-symbol predicate count (exact exhaustive)
[ok] the shipped R1 column for L=12,13,14 is 1397536, 5161764, 19169130 (recorded; first-symbol predicate)
[ok] true U2 is 0 for L<=9 and 12, 156, 324, 2460, 8712 at L=10..14 (not 0,0,132,192,1980)
[ok] reflection mate L=30 is not R1, has no singleton, so lies in U2 at L<100 (exact)
[ok] L=27 excursion is not R1 but has a singleton, so it is not in U2 after the Theorem U repair (exact)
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
[ok] 2 N_all <= 9*4^9 L^{2k+8} < 2^23 L^{2k+8} for k=0..3 at sample L, so log2(2N_all) < 23+(2k+8)log2 L (exact integers)
[ok] 25 <= (2k+8)(100/69)u at u=3 for k=0..3 (exact rationals)
[ok] u+2+log2(2L) <= 2(u+ln L) at u>=3 via log2 L <= (100/69)ln L (exact rationals)
[ok] C0(k=1,R=9) = 2.574965e+12 dominates both Theorem C thresholds (exact)
[ok] C0(k=1,R=9) = 2.574965e+12 matches the repair note (1% bracket, exact)
[ok] C0(k=2,R=9) = 3.056717e+12 dominates both Theorem C thresholds (exact)
[ok] C0(k=2,R=9) = 3.056717e+12 matches the repair note (1% bracket, exact)
[ok] C0(k=3,R=9) = 3.538469e+12 dominates both Theorem C thresholds (exact)
[ok] C0(k=3,R=9) = 3.538469e+12 matches the repair note (1% bracket, exact)
[ok] C0(3,9) = C(9) D(3) 1e8 = 3.538468898...e12 exactly (D(3)=1469/69)
[ok] near-periodic: 350/1e-8 = 3.5e10 = c_q (exact)
[ok] shared verifier B=L: 4 G_=/c_ = 4e13 and 125*2.4e12 = 3e14 <= C_BL = 3e14 (exact)
[ok] every primitive DNA class L<=9 is R1 (exact exhaustive), so H_V subset R1 holds in fact although H_V displays {L<=9}
OK: all B=L decoder repair re-audit checks passed
```

## 8. Limitations

- The `R1` census at `L = 12, 13, 14` is from the recorded exact C runs (two
  independent algorithms); the Python in the verifier is exhaustive only to
  `L = 11`. This is finite evidence, not an all-`L` statement.
- `U2` at `L >= 100` involves `(H)`, `H_ACAG^bal` and `NP1-home`; only the
  formula is re-derived here, not new membership counts.
- The alignment work guard, the near-periodic restricted range and
  `(P-sound)` outside its home class are at their audited scopes.
- `(H-List)` remains a hypothesis and its polynomial bound a labelled
  conjecture; `O(nL)` for every primitive truth and full `(P-sound)` are open.
- No Lean, no manuscript change, no milestone completion, no general lower
  bound. Exactly `eps = 1/20`.

## Ledger

- **Question.** Do the repairs of `full-read-bl-decoder-fix-506.md` at
  `7358c6a` correctly fix Theorem U step (2), the `U2` remainder, Theorem C's
  adaptive-test union bound, the title, and the `X10'` map, and do the branch
  and the prior audit merge cleanly into the current `optimal-noisy` tip?
- **Result.** Theorem U: **PASS** (proof re-derived; `AC` and balanced
  excursions decoded; `C0 = 10^13` unchanged and correctly restated). `U2`:
  **FAIL on the values** - the census's `R1` is the first-symbol predicate,
  not the `R1` of the coverage map; the true `U2` is `12, 156, 324, 2460,
  8712` at `L = 10..14`, so it is nonempty from `L = 10`, not `L = 12`. The
  formula, the partition and the closed-form columns pass. Theorem C:
  **PASS** (`N_all = C(M,2) Q_L`, `log2(2N_all)`, `C0(3,9) = 3.5385 x 10^12`
  exact). Title/summary: **PASS** on the `O(nL)` claim and the split. `X10'`
  map: **PASS** (verified certificates on `H_V union H_ACAG^bal` at
  `C_BL = 3 x 10^14` separated from `h`-correct decoders; all of `H_10`
  open). Verifier: runs, exact arithmetic, but encodes the wrong `R1`.
  Merge: **PASS** (only merge commit `499b354`; clean against `e18cebb` with
  both branches).
- **Epistemic class.** Independent audit of an analytical research note.
  The `R1` discrepancy and the `AAACAACAAC` counterexample are proofs; the
  `L <= 14` census is an exact finite computation (evidence only); the
  corrected `U2` values at `L = 12..14` come from two independent C runs; the
  Theorem C and Theorem U re-derivations are proofs. No Lean, no
  kernel-checked result, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton-fibre truths; `n` iid uniform-start
  oriented reads; imported audited facts at their audited statements; both
  audited branches read out of the object store without editing.
- **Evidence.** §§1-6 arguments; the corrected census (two C algorithms
  agreeing, Python FKM to `L = 11`); the passing run of the repair verifier;
  my verifier output in §7; the git merge checks in §6.
- **Failed approaches.** Trusting the shipped census because the partition
  identity held (it holds for any `R1` predicate); checking `U2` only at
  `L <= 9` where both predicates agree; treating the verifier's `R1` helper as
  the dispatch `R1`; trying to justify the adaptive-test union bound with
  `N = M` (only the fixed family of all possible tests works).
- **Recommended next packet.** Replace the census `R1` predicate by the
  source==target definition, update the `U2` values and the `U2` status line,
  and re-audit only those numbers. Then continue on `(H-List)` and on `O(nL)`
  all-lag pair correlation; the `VERIFY_u` certificate interface for the
  `B = L` decoders remains open.
- **Branch and commit.** `research/506-s49-bldfaudit-20261212`, based on
  `origin/optimal-noisy` at `e18cebb`; this note and
  `verify_506_full_read_bl_decoder_fix_audit.py` are committed on it
  (signed) and pushed to origin. The audited branches were not modified.
