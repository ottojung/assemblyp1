# Independent audit of the `B = L` full-read decoder packet (#506, milestone 2, `(P-complete)` half of `X10'`)

Status: **independent audit**, not the author's note. Session 49, 2026-12-12,
branch `research/506-s49-bldaudit-20261212`, based on `origin/optimal-noisy`
at `4bd54f3` (the tip when the audit started; the tip advanced to `e18cebb`
while the audit ran, and the merge check is repeated against it in §7).
Audited: `full-read-bl-decoder-506.md`
at `9bcdedd` and `verify_506_full_read_bl_decoder.py` at `0703917` on
`origin/research/506-s49-bldec-20261212`. The audited branch was not edited.
No Lean, no manuscript or slide change, no merge, no GitHub post. Exactly
`eps = 1/20`; no other noise rate is considered and no milestone completion
is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at its audited statements:
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md);
[alignability-split-full-read-506.md](alignability-split-full-read-506.md)
with [alignability-split-audit-506.md](alignability-split-audit-506.md);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) and
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md);
[near-periodic-final-506.md](near-periodic-final-506.md) with
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md);
[session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md);
[pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md);
[pair-class-decoder-506.md](pair-class-decoder-506.md);
[full-read-degeneracy-sharp-rate-506.md](full-read-degeneracy-sharp-rate-506.md);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md);
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md).
`shared-verify-composition-506.md` was not on `origin/optimal-noisy` at
`4bd54f3`; I fetched `origin/research/506-s49-vshared-20261212` read-only and
checked its `H_V`, `C_BL` and `B = L` claims at the cited lines. It and its
audit are integrated at the newer tip `e18cebb`. The blcert note and its audit
are also at the newer tip; I did not use them beyond the audited note's own
citation of the certificate note as unaudited context.

Companion bounded verifier:
[verify_506_full_read_bl_decoder_audit.py](verify_506_full_read_bl_decoder_audit.py)
(standard library only; exact `Fraction`/integer arithmetic; bounded
exhaustive computations, evidence for the finite instances only). Recorded
output in §9. The exhaustive DNA census to `L = 14` was additionally re-run
with a separate exact C program (FKM necklace enumeration, 64-bit signature
hashes, every hash group resolved by exact comparison); see §3 and §6.

Labels: **proved** (argument written here), **imported** (proved in an audited
note named), **verified finite** (exact bounded computation, evidence only),
**MC** (Monte Carlo corroboration), **open**, **conjecture** (labelled,
unproved).

## 0. Verdict summary

| Packet item | Verdict |
|---|---|
| 1. Coverage map and `U2(L)` exactly stated | **FAIL** on the unique-letter row and on `U2`; the other five rows **PASS** with the caveats of §1 |
| 2. Theorem U | **FAIL as written** (completeness for words with two or more singleton letters); **PASS after a one-line repair**; constants, time and slice-soundness **PASS**; `|S| > L` soundness **OPEN** and correctly not claimed |
| 3. Theorem R | **PASS** |
| 4. Theorem C | **PASS with one proof caveat** (adaptive separator tests) and a minor labelling caveat; constants **PASS** |
| 5. Fastest unconditional general method | **PASS in the body**; the note's **title overclaims** `O(nL)` for every primitive truth |
| 6. Verifier | **PASS** to run, exact where claimed, MC labelled; it verifies the repaired Theorem U, not the written one |
| 7. Merge safety | **PASS** |

Overall: the note is **not ready to integrate unchanged**. Two claims are
false as written (Theorem U's class, and consequently the exactness of `U2`),
the title asserts an `O(nL)` decoder for every primitive truth, and one proof
step in Theorem C (adaptive tests) is unjustified. The new positive results
(Theorem R, the conditional pair-list assembly, the coverage-map rows other
than the unique-letter one, and all checked constants) survive.

## 1. Coverage map (Sec. 2)

The map is a union of imported audited classes plus Theorem U. Row by row:

- **`L <= 9`: PASS.** At `L <= 9`, `k_s = L`, so the order-`<=9` one-hot
  counts are the `L`-mer counts; the yardstick event `(C)` at
  `n >= 14000 L(t + ln L)` (imported) gives them exactly, and the `L`-mer
  spectrum of a primitive word is its rotation class. The emptiness of the
  old remainder at `L <= 9` also needs every primitive DNA truth to be R1;
  that holds (verified here exhaustively for DNA `L <= 9`, consistent with
  [alignment-promise-check-506.md](alignment-promise-check-506.md)).
- **R1: PASS.** Dispatch Theorem B at `14000 L(u + ln L)` reads, `O(nL)`,
  audited (with the dispatch audit's repairs).
- **`(H)` at `L >= 100`: PASS with caveat.** Alignment Theorem A at
  `n = 500(t + ln L)` reads (`O(nL)` work). The `O(nL)` worst case for the
  alignment work guard needs the sum hypothesis; without it the guard abort
  probability is not bounded (the table's `*` says this). The table does not
  say that this branch is **not `(P-sound)`** as used (dispatch note §1.3,
  dispatch audit); for the `(P-complete)` reading of the coverage map that
  is not a coverage gap, but it matters for `X10'`.
- **`H_ACAG^bal` at `L >= 1600`: PASS.** Blocks Theorem 2/3 at
  `24000 L(t + ln L)` reads, `O(nL)`, audited; `(P-complete)` on the class,
  `(P-sound)` on the `|S| = L` slice.
- **Near-periodic total-1 home at `L >= 2000`: PASS at the audited scope.**
  [near-periodic-final-506.md](near-periodic-final-506.md) Theorem C on
  `H_q` (period divides `L`, `2p <= L`, `p <= H_max`, `r <= M/4`, selected
  total defect count `1`) at `N_q = C L(u + ln L)` with `C = 350` and
  `c_q = 3.5 x 10^10`. The table writes only `C L(u + ln L)` and omits
  `C = 350`; a small incompleteness for a map called exact. `(P-sound)`
  outside `H_q` is open and not claimed by the final note; the table does
  not repeat that caveat.
- **Unique letter (any `L`): FAIL.** Theorem U as written decodes only
  words with **exactly one** singleton letter, not every word with a letter
  of multiplicity exactly 1. See §2.
- **`U2(L)`: FAIL as a consequence.** The displayed set intersects with
  `{ no letter of multiplicity 1 }`, which excludes words the written
  decoder does not decode. Explicit instance: the balanced excursion
  `A^8 C A^8 G A^8 T` at `L = 27` is primitive, not R1, fails `(H)`
  (`max_d W_d = 4181/271 > 27/10`), is not in `H_ACAG^bal` (`L < 1600`),
  not in the near-periodic home (`L < 2000`), and has three singleton
  letters. It is in the true uncovered set but not in `U2`. With the
  repaired Theorem U (step 2 reading "at least one"), `U2` becomes exact
  as displayed.
- **Minor exactness point.** The formula's emptiness at `L <= 9` follows
  from the spectrum row, not from the formula itself (the formula also
  happens to be empty there; verified). Harmless, but it is a finite fact,
  not a displayed consequence.
- **`H_V` containment.** `H_V = ((H) cap R1 cap {L >= 100}) u {L <= 9}`
  (shared-verify note). `H_V subset R1` is true **in fact** for DNA because
  every primitive truth at `L <= 9` is R1 (verified here), although the
  displayed definition contains `{L <= 9}` separately. The union
  containment claimed for `H_V u H_ACAG^bal` holds.

## 2. Theorem U (unique-letter words including balanced excursions)

### 2.1 Constants and resources: PASS

- Pair front end at `160 L(u + 1 + log2(2L))`: the audited `h = L`
  front-end constant is `160`, and `C(2) = 42.3881... < 160` (exact); since
  `C(2)(x + 4) <= 160 x` for `x = u + 1 + log2(2L) >= 6` (at `x = 6`:
  `42.39 * 10 = 423.9 <= 960`), the order-`2` Bernstein form with `N = 16L`
  tests is dominated.
- Packet form `C0 = 10^13`: `2^44 = 1.759... x 10^13 >= 10^13`, so
  `2^{-(t+44)} <= delta/10^13`. The threshold comparison is exact:
  `160(t + 45 + log2(2L)) <= 2720(t + ln L)` follows from
  `160 * 46 = 7360 <= 2720 * 3` and `160 * 100/69 = 231.88... <= 2720`
  (using `log2(2L) <= 1 + (100/69) ln L` from `ln 2 >= 0.69`), and
  `2720/10^-8 = 2.72 x 10^11 <= 10^13`. So
  `n >= C0 N*(L,L,delta)` implies the front-end threshold.
- Time `O(nL log L)`: FFT front end plus `O(L)` table scans; PASS for
  `n >= 1`.

### 2.2 Completeness: FAIL

The hypothesis says "some letter `X` occurring exactly once", and the
headline class is "every word with a letter of multiplicity exactly 1"
(also "all balanced excursions"). Step (2) of the estimator says: "if
**exactly one** letter `X` has rounded count `1` ... continue, else
abstain".

- `S = AC` (`L = 2`) is primitive and both letters occur once. Step (2)
  sees two letters of count `1` and **always abstains**, while the theorem
  claims success probability `>= 1 - 2^-u`. This is a counterexample at the
  smallest admissible length.
- Every balanced excursion `A^{a1} C A^{a2} G A^{a3} T` has three singleton
  markers, so the corollary "every balanced excursion ... is decoded by
  Theorem U" is false as written. Finite instance `L = 27` checked exactly.
- Extent (verified finite, DNA `L = 2..8`, exhaustive): `8944` primitive
  classes have a singleton, but only `5208` have exactly one
  (`L=2: 6/0, 3: 20/12, 4: 54/12, 5: 180/84, 6: 572/252, 7: 1884/972,
  8: 6228/3876`). The written estimator covers at most the second column.

**Repair (one line).** Replace "exactly one letter" by "at least one letter;
choose any". The proof then goes through verbatim: for a singleton `X` at
position `p`, `Q_d(X,a) = 1[S_{p+d} = a]`, so step (3) reads off the rotation
starting at `p`, and the corollary is restored. The abstention stays sound.
The note's verifier block B already tests this repaired rule (it takes
`uniq[0]` without requiring `len(uniq) == 1`), which is why the defect
escaped the verifier.

### 2.3 Slice-soundness and longer truths

On `|S| = L`, any wrong output requires failure of the pair front-end good
event, so the bound `2^-u` (and `delta/C0` in packet form) is **PASS**. For
`|S| > L` the window-law expectations differ; the note says no claim is
made, and none is. That is honest, and it means this branch supplies no
`(P-sound)` clause for `X10'`. The abstention is not claimed sound against
longer truths; whether it is remains **OPEN** and outside this packet's
proved scope.

## 3. Theorem R (reflection mates)

**PASS.** All five parts independently rechecked.

- **Turnpike lemma.** Flipping a subset of complementary choices changes the
  triple sum by `sum (L - 2g_i)`, with values `L-18`, `L-20`, `38-L`.
  Singletons are nonzero for `L >= 30` except `L = 38`; pairs are
  `2L-38`, `20`, `18`; the full set is `L`. The proof is correct, and the
  `L != 38` exclusion is exactly what the singleton check needs.
- **(i)-(iii).** For every `L = 30..120` and `L = 160, 200`: `S` and `S'`
  are primitive, distinct, reflection mates, spectrum+pair identical, and
  the pair class (enumerated by ordered-difference multisets) is exactly
  `2`; the enumeration also gives `2` at the theorem-excluded `L = 38`
  and up to `L = 400` (spot values).
- **(iv).** Not R1 (`A^8` has three non-loop exits `A^8C`), not `(H)`
  (`W_1 >= L - 6k_a > L/10`), no singleton, not `H_ACAG^bal` (`G` count `0`),
  and not in the near-periodic home: at `L = 2000` and `L = 2048` every fold
  `h | L` with `h <= H_max` has majority `A^h` and total defect `3`
  (verified finite here). The note's "`> 6` positions" is sufficient here:
  with `3` markers, a residue class of size `M >= sqrt(L ln L) >= 123` has
  `M - 3 > 3` non-marker positions, so `A` is the strict majority.
- **(v).** Triple moment at `(0,9,19)/CCC` is `1` in `S` and `0` in `S'`
  (direct count for every checked `L`).
- **`L = 38`.** The theorem excludes it, but its conclusion actually holds
  there (pair class `2`, separator `1` vs `0`, reversal). The exclusion is
  conservative, not an error.
- **First collision.** No spectrum+pair collision for `L <= 14` (my
  independent census, §6), and the explicit pair at `L = 15`
  (`C@{0,4,9}` vs `{0,4,10}`) collides, is primitive, distinct and
  triple-separated. Hence the first is `L = 15`.

## 4. Theorem C (conditional pair-list decoder)

**PASS with one proof caveat.**

- **Constants: PASS.** `C(2) = 42.3881...`, `C(3) = 101.5914...`,
  `C(4) = 197.6076...`, `C(9) = 1662.0446...`, `C(r)` increasing for
  `r <= 9`, `C(9) < 10^5` (all exact). The exponent shift is exact:
  the imported form at exponent `u+1` is
  `C(R) L((u+1) + 1 + log2(2N)) = C(R) L(u + 2 + log2(2N))`, matching the
  theorem. The two-stage error budget `2 * 2^{-(u+1)} = 2^{-u}` is right,
  and `C0(k,R) = 10^8 max(320, C(R)(2+2k))` dominates both threshold terms
  (verified exactly for `k = 1,2,3`).
- **Assembly: PASS given a simultaneous moment bound.** The truth survives,
  every test separates two distinct remaining candidates and eliminates at
  least one, and at most `M-1` tests occur.
- **`(H-List)`: PASS on substance.** It is the only new unproved input of
  the theorem; all other inputs are imported audited results. Labelling
  caveat: §6 labels the polynomial pair-class bound a **Conjecture**, while
  `(H-List)` itself is labelled "Hypothesis". The packet's wording
  "labelled a conjecture" is satisfied only indirectly.
- **Caveat (adaptive tests).** The next separator is chosen after seeing
  earlier estimates, so the family of tests actually performed is
  data-dependent. The imported Bernstein statement bounds a **fixed**
  family of `N` tests; union-bounding only the at most `M` performed tests is
  not justified as written. Repair: take `N` as the number of all possible
  tests (at most `C(M,2) * sum_{r<=9} 4^r L^r` for the candidate family, or
  `Q_L` for all queries), which adds `O(log M + log Q_L)` to `log2(2N)` and
  keeps `O(L(u + ln L))` for `M = L^{O(1)}` with a larger constant. The
  qualitative theorem survives; the displayed explicit threshold does not.
- **Order 3 under full support (§5.2): PASS.** The character argument
  `eps_{a+b} = eps_a eps_b`, `eps_k = eps_1^k`, `eps_1^L = 1` is correct, and
  the binary `L = 12` order-4 example is re-verified by the shipped
  verifier.

## 5. Fastest unconditional general method

**PASS in the body; the title overclaims.**

- `Q_L = sum_{r<=9} 4^r L^{r-1} <= 9 * 4^9 L^8` is exactly the yardstick
  query count (checked at sample `L`, and the proof `(4/3) 4^9 L^8` is
  elementary).
- Time `O(nL Q_L + 4^L Q_L L)` at `n >= 14000 L(t + ln L)` (sharp scale) is
  correct: `O(nL)` per query per read, `O(Q_L L)` per enumerated word, and
  the yardstick event `(C)` plus Theorem 4.3 identifies `[S]` among matches.
- No `O(nL)` claim for all truths and no impossibility claim: §7 says the
  converse reduction from convolution is **not proved** and labels it a
  one-way conjecture; §10 repeats it. `O(nL)` is asserted only for the
  subclasses of §2. **PASS.**
- **Title: FAIL.** "An `O(nL)` decoder at `B = L` for every primitive truth"
  asserts exactly what §0 and §10 deny. It should be phrased as a question
  or "towards".

## 6. Verifier

**PASS** to run and on exactness; coverage caveat.

- `python3 verify_506_full_read_bl_decoder.py` exits `0` with all checks ok;
  I reproduced the recorded output. Every non-MC line uses integers or
  `Fraction`; the single random block is labelled MC; the `math.log` use in
  block F only chooses an integer `k_a` that is then asserted (`k_a = 8` at
  `L = 1600`), and all `W_d` arithmetic is exact `Fraction`.
- **Coverage caveat.** Block B takes `uniq[0]` without requiring
  `len(uniq) == 1`, so it validates the repaired estimator, not the written
  one. Block G's "not NP1" check at `L = 1600` is vacuous for NP1
  membership because the near-periodic note defines `NP1(L) = empty` for
  `L < 2000`; the fold/total-defect computation there is still meaningful.
  My audit verifier adds real `L = 2000` and `L = 2048` folds.
- The separate C census to `L = 14` quoted in the note is independently
  reproduced here (see §3): primitive counts `1397740`, `5162220`,
  `19172790`; pair-class maxima `2,4,2,4,4,4` for `L = 9..14`;
  `0` spectrum+pair collisions. These are **verified finite** facts, not
  proofs of the `(H-List)` conjecture.

## 7. Merge safety

**PASS.** At audit start `origin/optimal-noisy` was `4bd54f3`, a direct
ancestor of `9bcdedd`; the tip then advanced to `e18cebb`, which still
descends from `4bd54f3`. `git merge-base --is-ancestor 4bd54f3
origin/optimal-noisy` holds; `git log --merges origin/optimal-noisy..9bcdedd`
is empty against both tips (the range is `0703917`, `9bcdedd`, linear);
`git merge-tree --write-tree origin/optimal-noisy 9bcdedd` exits `0` with a
clean merged tree against `e18cebb`; and `git diff --stat 4bd54f3 9bcdedd`
adds only the note and its verifier. The merge is trivially clean. Merge
safety is not correctness: see §0.

## 8. Findings, ranked

1. **F1 (major, false claim).** Theorem U step (2) requires exactly one
   singleton letter, while the theorem and the coverage map claim every
   word with a letter of multiplicity 1. `AC` at `L = 2` and every balanced
   excursion are counterexamples. One-line repair: "at least one".
2. **F2 (major, consequence).** `U2(L)` is not the exact remainder: it
   excludes multi-singleton words the written decoder does not decode
   (`L = 27` excursion). Exact after F1's repair.
3. **F3 (moderate).** The title asserts an `O(nL)` decoder for every
   primitive truth, contradicting the body.
4. **F4 (moderate, proof gap).** Theorem C's union bound treats adaptive
   separator tests as if they were a fixed family of `M` tests. Repairable
   with `N` = all possible tests; the displayed threshold changes.
5. **F5 (minor).** The verifier's unique-letter block tests the repaired
   rule, not the written one.
6. **F6 (minor).** The verifier's `L = 1600` "not NP1" check is vacuous
   (`NP1` is empty below `L = 2000`); replaced here by `L = 2000, 2048`.
7. **F7 (minor).** The coverage table omits `C = 350` for the near-periodic
   row and the `(P-sound)`-outside caveat.
8. **F8 (minor).** `H_V subset R1` is true in fact (all DNA `L <= 9` truths
   are R1) but not from the displayed `H_V`, which contains `{L <= 9}`.
9. **F9 (minor).** The `L != 38` exclusion in Theorem R is unnecessary for
   the stated conclusion (the conclusion holds at `L = 38`); it is needed
   only for the proof's distinctness sentence.
10. **F10 (framing).** "(P-complete) half of `X10'`" is partial: Definition P's
    `(P-complete)` also asks for `O(nL)` work and a fixed `VERIFY_u`-accepted
    certificate, while the note proves correctness at sharp samples only on
    a proper subclass union (and an exponential-time estimator for all
    truths), `U2` is nonempty, and no verified certificate is supplied. The
    body says it does not discharge `X10'`, so this is a framing mismatch,
    not a body overclaim.

## 9. Verifier output

`python3 docs/research/verify_506_full_read_bl_decoder_audit.py` (recorded
2026-12-12, exit 0):

```
[ok] L=2, S=AC is primitive with two letters of multiplicity 1 (exact)
[ok] Theorem U step (2) as written abstains on AC (two singleton letters)
[ok] repaired step (2) (pick any singleton) reads AC off correctly
[ok] balanced excursion L=27 has three singleton markers (exact)
[ok] Theorem U step (2) as written abstains on the balanced excursion L=27
[ok] repaired step (2) reads the L=27 excursion off correctly
[ok] DNA L=2..8: primitive classes with a singleton vs exactly one singleton (L=2:6/0, L=3:20/12, L=4:54/12, L=5:180/84, L=6:572/252, L=7:1884/972, L=8:6228/3876; written Theorem U covers at most the second count)
[ok] L=27 excursion: not R1, not (H), has a singleton (exact)
[ok] L=27 excursion is excluded from the displayed U2 formula ({no letter of multiplicity 1})
[ok] L=27 excursion is not decoded by the written Theorem U (so U2 understates the written uncovered set)
[ok] Theorem R family: pair class exactly 2, spectrum+pair equal, reversal, triple separator 1 vs 0, not R1, not (H), no singleton (L = 30..120 and 160, 200, incl. the theorem-excluded L=38: [])
[ok] L=15 spectrum+pair collision exists, primitive, distinct, triple-separated
[ok] every primitive DNA class L<=9 is R1 (exact exhaustive; this also justifies H_V subset R1 in fact)
[ok] DNA (spectrum,pair) injective on primitive classes for L<=9 (exact exhaustive; the C census in the audit note extends this to L=14): L=8:8160, L=9:29120
[ok] C(3)=101.5914 in (101,102) (exact)
[ok] C(4)=197.6076 in (197,198) (exact)
[ok] C(9)=1662.0446 in (1662,1663) and < 1e5 (exact)
[ok] C(r) increasing for r <= 9 (exact)
[ok] pair-front-end constant 160 dominates C(2)=42.3881 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=2 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=3 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=5 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=17 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=100 (exact)
[ok] Q_L <= 9*4^9*L^8 at L=1600 (exact)
[ok] 2^44 >= 1e13 (exact)
[ok] 160(t+45+log2(2L)) <= 2720(t+lnL) for t>=3, L>=2 (exact rationals)
[ok] 2720/1e-8 = 2.72e11 <= 1e13 = C0 (exact integers)
[ok] error budget: 2*2^{-(u+1)} = 2^{-u} (exact)
[ok] log-coefficient 100/69 <= 2 (exact)
[ok] C0(k=1,R=9) = 6.648e+11 dominates both Theorem C thresholds (exact)
[ok] C0(k=2,R=9) = 9.972e+11 dominates both Theorem C thresholds (exact)
[ok] C0(k=3,R=9) = 1.330e+12 dominates both Theorem C thresholds (exact)
[ok] ln L < 7.7 for L <= 2048 (exact integer powers, e >= 27183/10000)
[ok] L=2000 reflection word: every fold h|L with h <= H_max (7 folds checked) has majority A^h and total defect 3 (not NP1 home, exact finite)
[ok] L=2000 doubled excursion word: every fold h|L with h <= H_max (7 folds checked) has majority A^h and total defect 6 (not NP1 home, exact finite)
[ok] L=2048 reflection word: every fold h|L with h <= H_max (5 folds checked) has majority A^h and total defect 3 (not NP1 home, exact finite)
[ok] L=2048 doubled excursion word: every fold h|L with h <= H_max (5 folds checked) has majority A^h and total defect 6 (not NP1 home, exact finite)
OK: all B=L decoder audit checks passed
```

## Ledger

- **Question.** At `B = L`, `eps = 1/20`, milestone 2: is the audited packet's
  coverage map exact, are Theorems U, R and C correct at their stated
  constants and hypotheses, is the fastest general method as stated, does
  the verifier support it, and does the branch merge cleanly?
- **Result.** Theorem R: **PASS** (fully rechecked, including a finite range
  beyond the note's instances and a full DNA census to `L = 14`).
  Theorem U: **FAIL as written** for words with two or more singleton
  letters (`AC` at `L = 2`, all balanced excursions), **PASS after replacing
  "exactly one" by "at least one"**; constants, time and slice-soundness
  pass; longer-truth soundness is open and not claimed. Coverage map:
  five rows pass with caveats, the unique-letter row fails, and `U2` is not
  exact as a consequence. Theorem C: constants and assembly pass; the only
  new hypothesis is `(H-List)` (its polynomial bound is labelled a
  conjecture), with the adaptive-test union bound needing repair. Fastest
  general method: correct in the body; the title overclaims `O(nL)`. The
  verifier runs and is exact, but verifies the repaired Theorem U. Merge is
  clean.
- **Epistemic class.** Independent audit of an analytical research note.
  Counterexamples and the `U2` mismatch are proofs; the `L <= 14` census,
  the reflection-family instances, and the NP1 fold checks are verified
  finite computations (evidence only); the `(H-List)` polynomial bound
  remains a labelled conjecture; the `O(nL)` all-lag and excursion questions
  remain open. No Lean, no kernel-checked result, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; the `B = L` slice with the slice
  promise; primitive circular singleton-fibre truths; `n` iid uniform-start
  oriented reads; imported audited facts at their audited statements; the
  audited branch read out of the object store without editing it.
- **Evidence.** This note's per-item arguments; the independent C census
  (`L = 12,13,14` counts and `0` collisions, pair maxima matching §6); the
  shipped verifier's passing run; the audit verifier in §9.
- **Failed approaches.** Assuming step (2) of Theorem U was a typo while
  checking the other constants (it is the only false step, but it is in the
  written algorithm); trying to validate `U2` from the formula alone at
  `L <= 9` (needed the finite R1 fact); trying to justify the adaptive
  moment union bound with `N = M` (only `N` = all possible tests works);
  a pure-Python `L = 14` census (too slow, replaced by exact C with exact
  collision resolution).
- **Recommended next packet.** (i) Repair Theorem U step (2) and re-derive
  `U2`; (ii) repair Theorem C's test-union bound and restate its explicit
  threshold; (iii) retitle the note; (iv) then re-audit only the changed
  claims. The `(H-List)` attack remains the main open front (`O(nL)` for
  `U2` is not proved and not refuted).
- **Branch and commit.** `research/506-s49-bldaudit-20261212`, based on
  `origin/optimal-noisy` at `4bd54f3` (the tip later advanced to `e18cebb`;
  the merge is checked against it in §7); this note and
  `verify_506_full_read_bl_decoder_audit.py` are committed there (signed),
  pushed to origin, not merged into `main` or `optimal-noisy`, and the
  audited branch was not modified.
