# Independent audit of the `B = L` `(H-List)` gaps note (#506 milestone 2)

Status: **research audit note.** Session 49, 2026-12-12, branch
`research/506-s49-hgaudit-20261212`, based on `origin/optimal-noisy` at
`5e477498`. Audited object: commit `8247e0e` on
`origin/research/506-s49-hlist2-20261212` (one commit on merge-base
`d9308494`, adding `docs/research/hlist-gaps-506.md`,
`docs/research/verify_506_hlist_gaps.py` and
`docs/research/verify_506_hlist_gaps_census.c`; those three files are not
on `optimal-noisy` and are cited here by path only). Exactly `eps = 1/20`
symmetric substitution, `B = L` slice; scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No Lean, no
manuscript change, no milestone completion. Companion verifier:
[verify_506_hlist_gaps_audit.py](verify_506_hlist_gaps_audit.py).

Sources read at their audited statements on `optimal-noisy`:
[full-read-bl-pairlist-506.md](full-read-bl-pairlist-506.md) with
[full-read-bl-pairlist-audit-506.md](full-read-bl-pairlist-audit-506.md),
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md),
[full-read-bl-repairs2-506.md](full-read-bl-repairs2-506.md) with
[full-read-bl-repairs2-audit-506.md](full-read-bl-repairs2-audit-506.md),
[pair-class-decoder-506.md](pair-class-decoder-506.md),
[composition3-promise-506.md](composition3-promise-506.md) and
[shared-verify-composition-506.md](shared-verify-composition-506.md).

## Verdicts

| Item | Verdict |
|---|---|
| 1. Homometric reduction `H(L)/L <= M(L) <= H(L)^4`, factor-`L` loss, Theorem C meaning | **PASS-WITH-REPAIR.** Inequalities and polynomial size-equivalence PASS; the slogan identifying this with `(H-List)` itself needs repair (a size bound is not a polynomial-time lister). |
| 2. Equilateral count-3 reduction `A'_X = A_X`, per-orbit multisets | **PASS.** |
| 3. Swap description of count-2 at `Delta = L/2` | **FAIL as equality, PASS as inclusion/bound.** Every pair-class member is a swap, but not every swap is a pair-class member (explicit counterexample); the exact-`Q` filter is missing from the statement. |
| 4. Corrected `U2(15) = 43932`, `U2(16) = 168156`; agreement `12, 156, 324, 2460, 8712` at `L = 10..14` | **PASS** by independent enumeration (two C programs and a Python exhaustive run at `L = 10`). |
| 5. Nothing open called proved | **PASS-WITH-REPAIRS.** `(H-List)` unproved, no counterexample, Theorem C conditional everywhere it matters; the two wording repairs are items 1 and 3 above. |
| 6. Verifier/census exact; merge safety | **PASS** (one minor fragility remark on the audited verifier's 4-bit packing, §6). Clean merge-tree into `5e477498`; zero merge commits in `origin/optimal-noisy..8247e0e`. |

Headline unchanged: **`(H-List)` is open, no counterexample is known, and
Theorem C remains conditional.** Repairs below are to two statements, not to
the headline status.

## 1. The homometric reduction

Notation as in the audited note: `P(S)` the pair class (rotation classes
with the same labelled pair counts `Q`), `Hom(A)` the sets with the same
difference multiset `D_A`, `M(L) = max_S |P(S)|`, `H(L) = max_A |Hom(A)|`
(maxima over all length-`L` words/sets; see the primitive caveat below).

**Propositions 2.1–2.2: PASS.** `Q_S(b,b)(d) = D_{A_b}(d)`, so each letter
indicator of a pair-class member lies in `Hom(A_b)`; choosing one
representative per rotation class injects classes into
`prod_b Hom(A_b)`, giving `|P(S)| <= prod_b |Hom(A_b)| <= H(L)^4`. (The
note's one-line injectivity is compressed but valid via representatives.)

**Binary case (imported pair-list Proposition 2.3): PASS.** For binary
words all four `Q(a,b)` are affine functions of `D_A`, so the pair class is
exactly the translation orbits of `Hom(A)`. Recomputed exhaustively at
`L = 6, 7, 8` in the audit verifier.

**Corollary 2.3 inequalities: PASS for all-word maxima.** Upper bound as
above. Lower bound: a binary word with `1`-set attaining `H(L)` has
`|P(S)|` = number of translation orbits in `Hom(A)`, each orbit of size at
most `L`, hence `>= H(L)/L`. The losses are exactly: factor `L` in this
direction (orbit size), fourth power in the other. Polynomial equivalence
of the *size* statements follows: `M(L) <= L^k` for all `L` iff
`H(L) <= L^{k'}` for all `L`, with `k = 4k'` and `k' = k+1` respectively.
Proposition 2.4 (CRT product, `H(L_1 L_2) >= H(L_1) H(L_2)`) is also correct
as proved; distinct mate pairs give distinct product sets.

**Primitive caveat (repair to the proof sentence, not the result).** If
`M(L)` were restricted to primitive words, the lower-bound sentence
"choose a binary word whose `1`-set attains `H(L)`" is insufficient when
the maximiser is imprimitive. The polynomial equivalence nevertheless
survives: a `p`-periodic maximiser has all mates `p`-periodic (imported
Fourier-support fact, pair-list audit §5), its class is a class in `Z_p`,
and a superpolynomial `H` along a sequence forces unbounded primitive
periods `p`, i.e. large primitive binary pair classes. The audited note
defines `M(L)` over all words, so the stated inequality is correct as
written; only the imprimitive sentence is terse.

**What this does not imply for Theorem C (repair).** `(H-List)` as defined
in [full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) §5.1 is a
deterministic *lister* outputting the pair class in `T_A` word operations;
Theorem C's runtime is `O(nL log L + T_A + T_sep + M nL)` with
`T_sep = O(M 4^9 L^9)`. A polynomial bound on `H(L)` (hence on `M(L)`)
supplies neither a polynomial-time lister for `Hom(A)` nor any control of
`T_sep`. The audited note's §6 says exactly this (missing lister, `T_sep`
obstruction, no `O(nL)` restoration), and its conditional arithmetic
(`H <= L^2` would give `M <= L^8`; `T_sep = O(L^17)`; the `C0 = 10^13`
display spot-checked: `160*17 + 1663*35 = 60925 <= 10^5`) is consistent.
But the §0/§2.3 slogan "a polynomial bound for `(H-List)` is equivalent to
a polynomial bound for homometric classes" conflates class size with
listing time. Repaired sentence: *polynomiality of `M(L)` is equivalent to
polynomiality of `H(L)`; `(H-List)` additionally requires a
polynomial-time lister, which neither bound supplies.* Verdict for item 1:
inequalities PASS, slogan REPAIR.

Finite `H(L)` table: the prior pair-list census program on `optimal-noisy`
was re-run here for `L = 14, 16, 18, 20, 24`, giving maximum rotation-class
counts `4, 8, 8, 12, 24`, i.e. `56, 128, 144, 240, 576` as sets, agreeing
with the audited table including `H(24) = 576` (primitive-only enumeration
with the imported imprimitive re-run, pair-list audit §5). The audit
verifier recomputes `L = 6, 8, 10, 12` directly (`12, 16, 40, 48`).

## 2. Equilateral count-3 reduction: PASS

Let `3 | L`, `d = L/3`, `X` occurring exactly at `{p, p+d, p+2d}`, and `S'`
in the pair class. By Proposition 2.1 `A'_X in Hom(A_X)`; for three points
the difference multiset determines the gap multiset `{d,d,d}` (imported
Lemma 4.1, audited), whose only rotation class is the equilateral triple,
reflection coinciding with rotation. Rotating `S'` so `A'_X = A_X` is
therefore possible, and the aligning rotation is by a multiple of `d`, so
the orbit family `O_x = {x, x+d, x+2d}` is invariant. For `b != X`,
Lemma 1.1 gives `A^- * A'_b = Q(X,b) = A^- * A_b`; with
`A = 1_{{p,p+d,p+2d}}` the convolution at each shift is the sum of
`f_b = A'_b - A_b` over one `3`-orbit, hence every orbit sum of `f_b` is
`0`, i.e. per-orbit letter counts agree. The converse as stated (kernel
membership plus the exact pair-count/parallelism filter of Theorem 3.1) is
correct; per-orbit preservation alone is *not* sufficient for pair-class
membership, and the note's `<= 6^{L/3}` candidate count (`<= 2^{0.862L}`) is
explicitly still exponential. No gap is claimed closed. Finite evidence:
audit verifier checks the reduction exhaustively at `L = 6` (216 marked
`(S, X)` pairs) and brute-force at `L = 9` (max pair class 1); separate
reduction-filtered C spot checks written for this audit agree with the
note's `L = 12` DNA value 2 and the two-non-`X`-letter ("binary" fillings)
values 2 at `L = 15`, 4 at `L = 18` and 3 at `L = 21`.

## 3. Count-2 at `Delta = L/2`: inclusion PASS, equality FAIL

**What is proved.** With `X` at `p, p+m` (`L = 2m`), `P_b = A_b` is a
particular solution in Theorem 3.1, and on each antipodal orbit
`{r, r+m}` the word conditions `e_{a0} = e_a + c`, `e_{a1} = e_{a'} - c`
force `c = 0` or `c = e_{a'} - e_a` (if `a = a'`, only `c = 0`; if
`a != a'`, a third letter would give a non-unit vector). Hence every
pair-class member (representative with `A'_X = A_X`) is obtained from `S`
by swapping a subset of the `m-1` non-`X` antipodal pairs, and
`|P(S)| <= 2^{m-1}`. This inclusion and bound are correct, and the bound
matches the imported Theorem 4.2 bound `2^g` at `g = m`.

**What is false as stated.** The audited Theorem 3.4 and §0 say the pair
class *is* ("exactly", "is the set of rotation classes of") these swap
words. That omits the parallelism/exact-`Q` filter of Theorem 3.1 and
Theorem 4.2's lister. Counterexample (audit verifier): at `L = 6`,
`S = ACCAGG` (`X = A` at `0, 3`) has a singleton pair class, but swapping
the orbit `{1, 4}` gives `AGCACG`, a different rotation class with
`Q_1(C,C) = 0` versus `1` for `S`. Exhaustively at `L = 6`, 36 of the 81
count-2 words have a strictly larger unfiltered swap family than pair
class. Repaired statement:

> **Theorem 3.4'.** The pair class (with `X` fixed) is the subset of the
> `2^{m-1}` swap words whose labelled pair counts equal `Q` exactly;
> hence `|P(S)| <= 2^{m-1}`.

The witnesses `3, 4, 6` at `L = 12, 16, 18` were recomputed by swap
enumeration with the exact filter and agree. No polynomial bound follows;
`2^{m-1}` remains exponential. Verdict for item 3: FAIL as equality,
PASS-WITH-REPAIR as the filtered inclusion above.

## 4. Corrected `U2` at `L = 15, 16`: PASS

`U2(L) = {not R1, no singleton}` for `L < 100` (the classes `(H)`,
`H_ACAG^bal`, `NP1-home` are vacuous there; imported exact-remainder
formula), with true `R1`: at most one non-loop out-edge per vertex of the
`k_s`-de Bruijn multigraph, `k_s = min(9, L)`, loop iff source `==` target.

Independent evidence assembled for this audit:

- The packet C census was re-run: `L = 10..14` reproduce the second repair
  note's rows exactly, and
  `15 71582716 71513968 18444476 53138240 17757804 24816 43932` (17.6 s),
  `16 268431360 268156188 55921908 212509452 54449028 107016 168156`
  (73.0 s) match the audited note.
- A separate C program written for this audit (Duval Lyndon generation,
  forward de Bruijn source/target with source `==` target as the loop
  test) reproduces every row `L = 10..16` identically (19.0 s at 15,
  76.5 s at 16).
- The audit verifier's direct forward Python predicate agrees with the
  packet census encoding on 2100 seeded words, certifies the explicit
  `L = 10` word `AAACAACAAC` (primitive, no singleton, not `R1`), and
  enumerates `L = 10` exhaustively (`U2 = 120` words `= 12` necklaces).
- Closed forms (`total`, `sing`, `nosing`, `one`) and both partitions
  check for all rows `L = 10..16` in the audit verifier.

Values `12, 156, 324, 2460, 8712, 43932, 168156` at `L = 10..16` are
therefore confirmed; `43932` and `168156` at `15, 16` are correct.
Code inspection: the census source encoding reads each `(k_s-1)`-mer
backwards, which merely relabels vertices — loop edges (all-equal windows)
and per-source out-edge counts are preserved, so the predicate is exact;
`MAXL = 16` is an intentional guard, and the stamp counter
(`268,431,360` at `L = 16`) stays below `2^31`. `L = 17..29` remains
unenumerated; the stated `~4x` per-length growth (necklace counts) makes
the note's cost remark plausible, and no exact counter at those lengths
is claimed. Verdict for item 4: PASS.

## 5. Epistemic labelling: PASS-WITH-REPAIRS

The status line, §6 ("what remains") and the ledger correctly state:
`(H-List)` unproved, no counterexample constructed, Theorem C conditional,
Conjecture `H(L) <= L^2` labelled and unproved, conditional `C0`/runtime
consequences labelled conditional, finite tables labelled finite. No open
case is called proved. The two defects are local overstatements that do
not promote any open case: (i) the §0/§2.3 equivalence slogan (repair in
§1 above); (ii) Theorem 3.4's unfiltered equality (repair in §3 above).
Provenance note: `H(24) = 576` and the equilateral C-census rows depend on
census programs outside the packet (prior pair-list census; equilateral
runs not shipped); spot checks above agree, and neither is load-bearing
for the verdicts.

## 6. Verifier, census, merge safety: PASS

The audited Python verifier was re-run (exit 0, 13.6 s) and prints exactly
the output recorded in its §7. Inspection remarks, none affecting the
recorded checks: its equilateral block stops after 65 marked words
(honestly labelled; the audit verifier is exhaustive at `L = 6`); its
4-bit nibble packing of pair counts is safe only when every count is
`<= 15` — this holds for all its recorded tests (exhaustive blocks
`L <= 12`; witnesses have maximum letter frequency 10; the seeded
random block's maximum letter frequency is 9) but would be a fragile
design for general `L >= 16` use; its `count2_class` assumes the doubled
letter is at `w[0]`, true in its tests. The audit verifier uses byte
counts throughout. The C census compiles cleanly with `cc -O2` and its
counts are exact integers (reruns in §4).

Merge safety at `8247e0e`: parent is the merge-base `d9308494`
(1 commit ahead); `origin/optimal-noisy` is 47 commits ahead of that base
at `5e477498`; `git log --merges origin/optimal-noisy..8247e0e` is empty;
the diff adds exactly the three audited files (821 insertions, no existing
file modified); `git merge-tree --write-tree origin/optimal-noisy 8247e0e`
exits 0 (clean merge into the newest tip). Verdict for item 6: PASS.

## 7. Audit verifier output

`python3 docs/research/verify_506_hlist_gaps_audit.py` (12 s, exit 0):

```
[ok] pair class inside product of homometric classes, all DNA words L=5 (max rotation classes 1)
[ok] pair class inside product of homometric classes, all DNA words L=6 (max rotation classes 2)
[ok] binary pair class == translation orbits of homometric class, all binary words L=6
[ok] binary pair class == translation orbits of homometric class, all binary words L=7
[ok] binary pair class == translation orbits of homometric class, all binary words L=8
[ok] equilateral reduction exhaustive L=6 (216 marked pairs)
[ok] equilateral census L=9: max pair class is 1 rotation class
[ok] count-2 swaps filtered by exact Q equal brute-force pair classes at L=6 (36 words with strict unfiltered swap family)
[ok] unfiltered swap equality fails: L=6 ACCAGG has singleton pair class but swap AGCACG (Q_1(C,C): 1 vs 0) is a different class
[ok] count-2 witness L=12: 3 rotation classes by swap filter
[ok] count-2 witness L=16: 4 rotation classes by swap filter
[ok] count-2 witness L=18: 6 rotation classes by swap filter
[ok] homometric census: max class (as sets) at L=6 is 12
[ok] homometric census: max class (as sets) at L=8 is 16
[ok] homometric census: max class (as sets) at L=10 is 40
[ok] homometric census: max class (as sets) at L=12 is 48
[ok] packet census R1 encoding == forward R1 on 2100 seeded words
[ok] explicit L=10 word AAACAACAAC is primitive, no singleton, not R1
[ok] exhaustive L=10: U2 = 120 words = 12 necklaces
[ok] U2 rows L=10..16 satisfy partitions and closed forms (U2(15)=43932, U2(16)=168156)
OK: all hlist-gaps audit finite checks passed
```

## Ledger

- **Question.** Is the `8247e0e` `(H-List)` gaps note correct on: the
  homometric reduction and its Theorem C meaning; the equilateral
  reduction; the count-2 swap description; `U2(15), U2(16)`; epistemic
  labelling; verifier/census exactness and merge safety?
- **Result.** Item 1 PASS-WITH-REPAIR (inequalities `H/L <= M <= H^4` and
  polynomial size-equivalence correct; `(H-List)` also needs a lister, so
  the equivalence slogan must be repaired). Item 2 PASS. Item 3 FAIL as
  equality / PASS as filtered inclusion (`ACCAGG` counterexample;
  Theorem 3.4' above). Item 4 PASS (`U2(15) = 43932`, `U2(16) = 168156` by
  three enumerations; `12, 156, 324, 2460, 8712` at `10..14` confirmed).
  Item 5 PASS-WITH-REPAIRS (headline labelling correct). Item 6 PASS
  (verifier rerun exact in 13.6 s; census rerun exact; clean merge-tree,
  no merge commits). `(H-List)` remains open; Theorem C remains
  conditional.
- **Epistemic class.** Independent audit: proof re-derivations here
  (items 1–3 repairs), exact finite recomputation (audit verifier,
  censuses), imported audited statements named where used. No new claim
  about `(H-List)` itself.
- **Assumptions.** Exactly `eps = 1/20`; `B = L` slice; primitive circular
  singleton own-length `L`-spectrum fibre truths; scope lock as in
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  sources at audited statements.
- **Evidence.** This note §§1–6; `verify_506_hlist_gaps_audit.py`;
  reruns of the audited verifier, the packet C census, the prior
  pair-list census (`L = 14..24`), and a separate forward-`R1` C census
  (`L = 10..16`).
- **Failed approaches.** None of the audited note's routes close
  `(H-List)` (as it states). Reading Theorem 3.4 as an unfiltered equality
  is refuted by the `L = 6` counterexample in §3.
- **Recommended next packet.** Integrate the two repaired sentences
  (homometric-size vs lister; Theorem 3.4') into the gaps note; then
  (i) polynomial `Hom(A)` lister or a superpolynomial homometric family,
  (ii) filtered per-orbit/swap bounds in the two gaps, (iii) `O(L log L)`
  separator search to remove `T_sep`.
- **Branch and commit.** `research/506-s49-hgaudit-20261212`, based on
  `origin/optimal-noisy` at `5e477498`; this note and the audit verifier
  committed here (signed), pushed to origin, not merged.
