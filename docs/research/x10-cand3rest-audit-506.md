# Independent audit of the three-`C` remaining-cases note (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, FAIL as stated** (two load-bearing gaps, F1 and
F2/F3 below; exact repairs R1-R3 in Section 3 restore the main statements).
Session 50, 2026-12-13, branch `research/506-s50-cand3restaudit-20261213`,
based on `origin/research/506-s50-cand3rest-20261213` at `b7820265` (itself on
`origin/optimal-noisy` at `fb7ca8f7`). The audited files are
[x10-cand3rest-506.md](x10-cand3rest-506.md) and
[verify_506_x10_cand3rest.py](verify_506_x10_cand3rest.py). **This auditor
wrote none of them.** Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered. No Lean, no manuscript change, no milestone
completion, no general lower bound.

Companion verifier of this audit:
[verify_506_x10_cand3rest_audit.py](verify_506_x10_cand3rest_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; string equality only on literal words; **no floating point
anywhere**; one seeded block labelled evidence only; about 3 s). It shares
no code with the note's verifier: model sums use integer channel weights
`57/60, 1/60` in law-first order, the `ln` brackets are independently coded,
and the exponent inequalities are checked in the exact forms the theorems
need, for all `u >= 3` by value-at-`u=3` plus positive slope. Recorded
output is in Section 5.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Definitions (`C_506`, `H_10`, `N*`, Definition P, Definition V) are from
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2, audited in [composition3-audit-506.md](composition3-audit-506.md). The
base note builds on [x10-cand3-506.md](x10-cand3-506.md) as merged and
repaired on `origin/optimal-noisy` (audit `aad74892`, re-audit `1c980bce`).

**Base check.** `fb7ca8f7` is an ancestor of `b7820265`. Between `fb7ca8f7`
and current `origin/optimal-noisy` (`214a96ce`) the imported files
(`composition3-promise-506.md`, `x10-asym-decoder-506.md`,
`linear-time-full-read-decoder-506.md`, `x10-cand3-506.md`) are unchanged
(only `x10-r11-*` files were added). Commit `b7820265` carries a valid Otto
Jung signature under the configured key. I read the accepted
`docs/research/*-506.md` notes on `origin/optimal-noisy` (in this branch's
tree) before auditing, in particular `x10-cand3-506.md` with repairs
A-1..A-6/O-1..O-3 applied, `x10-asym-decoder-506.md` Lemmas 4.1, 4.2, 5.1,
5.2, and [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
Theorem A1.

## 1. Verdicts per item

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma 2.1 (`Pk` identity, disjointness, at most one huge gap) | **PASS with repair** (statement true; disjointness proof step incomplete, R4) |
| 2 | Lemmas 2.2, 2.3, 2.5 (middle counting; `A x A` exhaustive; `<=144` multisets, `<=288` classes) | **PASS** |
| 3 | Lemma 2.6 + Remark 2.7 (what `|Pk| <= 1` forces; collapse split) | **FAIL as stated; PASS with repair R1** (counterexample in Section 2.3) |
| 4 | Remainder identity `H_S u H_A u R` = all three-`C` truths, disjoint | **PASS** (set identity, both readings; theorem content needs R1) |
| 5 | Lemma 3.1 (full-lag multiplicity recovery) | **PASS** (one-line (I-LAG) scope remark, R4) |
| 6 | Lemma 3.2 (general-`k` rounding event) | **PASS** |
| 7 | Lemma 3.3 + Remark 3.4 (gap multiset from `M`; `<=36/72`; mirror) | **PASS** |
| 8 | Lemma 4.1 (mean formula, arbitrary gaps) | **PASS** |
| 9 | Corollary 4.2 (`P(g) <= 6`) | **FAIL as stated; PASS with repair R1** (`P=9` counterexample, Section 2.3) |
| 10 | Lemma 4.3 (anchoring `N_3 <= 1` iff rotation) | **FAIL as stated; PASS with repair R1** (`N_3=3` counterexample; orbit wording R4) |
| 11 | Lemma 4.4 (tournament concentration, every `L >= 2`) | **PASS** (proof sound; note-verifier coefficient mismatch harmless, item 24) |
| 12 | Lemma 4.5.1 (tournament soundness) | **FAIL** (singleton-list vacuity; needs truth-in-`G` or `m>=2`; F1) |
| 13 | Lemma 4.5.2 (tournament completeness) + Corollary 4.6 margins | **PASS** exact |
| 14 | Branch specification `out_c3`/`check_c3`; knows neither `h` nor `B`; uniformity in `B >= L`, `0<delta<=1/8` | **PASS with repairs R5** (n=0 guard, enumeration caps, payload encoding) |
| 15 | Lemma 5.1 (worst-case `O(nL)`, absolute constants; `L<=5000` claim) | **PASS with repairs R5** (Section 4) |
| 16 | Theorem 6.1 (`(P-complete)` on `H_A`) | **FAIL as stated; PASS with repair R1** (F2: ACGT-letter truth in literal `H_A`) |
| 17 | Theorem 6.2 (`(P-complete)` on `H_S`) | **FAIL as stated; PASS with repair R1** (same letter issue) |
| 18 | Theorem 6.3 (slice `(P-sound)` at `B=L`, every `S in C_506`) | **FAIL as stated; PASS with repairs R1+R2+R3** (F1 and F3 counterexamples; repaired proof in Section 3) |
| 19 | Corollary 6.4 (combined) | **FAIL as stated; PASS with repairs R1-R3** |
| 20 | Corollary 7.1 cases (i)-(iv), `R_ii`, `R_iii = R` | **PASS with repairs R1** for completeness content (Section 2.5); "closed" must not be read as full Definition-P soundness until R2/R3 are applied |
| 21 | Remark 7.2 (`R` infinite; families; collapse words) | **PASS** (counts exact; collapse "resolves" is completeness-only, see F1 caveat) |
| 22 | Remark 7.3 (`H_bnd subseteq H_S u H_A`) | **PASS** |
| 23 | Section 8 method obstructions (no general lower bound) | **PASS** |
| 24 | Constants and union bounds, analytic for-all-`u,L` | **PASS** (all forms re-derived, item 24 in Section 2.6; two verifier-form repairs) |
| 25 | Literal notation | **PASS** (no `A`-power words anywhere; `A(S)` is a defined set name; candidates are literal length-`L` words) |
| 26 | Status honesty | **FAIL in part** (Goal A / lower-bound / milestone disclaimers correct; Theorems 6.1-6.3 labels "proved here" false as stated) |
| 27 | Note's finite verifier (67 checks) | **PASS with repairs** (rerun clean; coefficient and exponent-form items) |

Specific constants named in the packet:

| Claim | Verdict |
|---|---|
| `N_A = ceil(2*10^5 L(u + ln_hi L)) + 1 <= 4*10^13 N*`, uniform in `B >= L` | **PASS** exact (given `(I-X5)`) |
| Theorem 6.1 failure budget `3 * 2^{-(u+2)} <= 2^-u` | **PASS** (after R1) |
| Theorem 6.2 budget `2^-u/2 + 2^{-(u+1)} = 2^-u` | **PASS** (after R1) |
| Theorem 6.3 budget `<= 2^-u` at `C_0 = 4*10^13` | **FAIL as stated** (F1/F3); budget arithmetic itself passes and suffices after R2/R3 |
| Tournament margins `29/2250`, `7/270` | **PASS** exact |
| 2000 lags / 288 scans fit `O(nL)` | **PASS** (absolute constants 2000, 288) |
| `L <= 5000` mode `O(nL)` with absolute (not hidden) constant | **PASS** (constant `L1 = 5000` from branch design; Section 4) |

## 2. Findings

### 2.1 F1 (load-bearing): singleton candidate lists defeat mode-P soundness

Lemma 4.5.1 claims that if `g in W(G)` is not a rotation of `S`, the failure
probability is at most `m * 2 exp(-n/(44500 L))`, where `m = |G|`. The proof
argues that such a `g` beating *some* `h` forces a deviation. For `m = 1`
the winner condition in `W(G)` is vacuous (`forall h != g` over the empty
set), no pair is beaten, and the argument collapses. Concretely (audit
verifier [X/F1], exact):

- `L = 10000`, truth `S` with gaps `(1500, 2500, 6000)` (all other letters
  `A`). `S` is primitive, hence in `C_506` at `h = L`. Its directed
  distances are `1500, 2500, 6000, 8500, 7500, 4000`, so `Pk(S) = {1500}`:
  `S in R`.
- `A = {1500, 8500}`; the only pair giving a positive third gap with peak
  set `{1500}` is `(1500,1500,7000)`. So `E(Pk) = {(1500,1500,7000)}` and
  `G = {g}` is a singleton **not containing `[S]`**.
- All six gaps of `S` and `g` are `>= 9`, so both words have the same
  cyclic `9`-mer spectrum `D_3(L)` (verified by exact count). On the
  front-end and peak good events (probability `>= 1 - 2^{-(u+1)}` at the
  stated scale), `Dhat = D(S) = D(g)`, computed `Pk = {1500}`, `W(G) = {g}`
  vacuously, `out_c3` emits `g`, and `check_c3` accepts (`g in G`,
  `D(g) = Dhat`, `g in W(G)`).

Hence `Pr[out_c3 returns a verified wrong word] >= 1 - 2^{-(u+1)} > 2^-u`
(e.g. `15/16 > 1/8` at `u = 3`), refuting Theorem 6.3 in mode `P` and
Lemma 4.5.1 as stated. The same singleton mechanism is what Remark 7.2
praises for resolving collapse words `(x,x,L-2x)` — true for completeness
when the singleton *is* the truth, fatal for soundness when it is not.
**Repair R2:** abstain/reject in mode `P` unless `|Pk| >= 2` (in both
`out_c3` and `check_c3`). Completeness on (repaired) `H_A` is unaffected.
Lemma 4.5.1 should be restated with hypothesis `[S] in G` (then the proof
works, comparing against the truth) or `m >= 2`.

### 2.2 F2/F3 (load-bearing): three-`C` truths with non-`A` letters

The note defines `H_A`, `H_S`, `R` inside `C_506` by "`S` has exactly three
`C`'s" (Section 2.1 even says words over `{A,C,G,T}`), but every candidate
`g` has all non-`C` letters `A`, and Lemmas 2.6, Corollary 4.2 and Lemma 4.3
silently use that a rotation fixing the `C`-set fixes the word — true only
when all other letters are `A`. In the imported x10-cand3 note the
corresponding words are explicitly over `{A,C}`; the rest note dropped the
restriction. Counterexamples (audit verifier [X/F2], [X/F3], exact):

- **F2 against Theorems 6.1/6.2 as stated.** `L = 6001`, gaps
  `(9,10,5982)` with one `G` replacing an `A`. `S` is primitive (in
  `C_506`), `Pk(S) = {9,10,19}`, so `S` lies in literal `H_A`. Every
  candidate `g` is `A`-else, so `D(g)` contains no `G`-mers while `D(S)`
  does; `check_c3` mode `P` therefore rejects every emission on the good
  events, and the emitted words are not rotations of `S`. The completeness
  probability is at most `2^{-(u+1)}`, not `>= 1 - 2^-u`. The same letter
  issue defeats Theorem 6.2 in mode `S` (emitted `g` has the right `C`
  pattern but is not a rotation).
- **F3 against Lemma 4.3, Corollary 4.2, Lemma 2.6 and Theorem 6.3 mode
  `S`.** `L = 3000`, `C` at `{0,1000,2000}`, one `G` at position `1`. The
  letter breaks the `L/3` symmetry, so `S` is primitive and in `C_506`,
  but `N_pair(1000) = 3`, `P(g) = 9 > 6` for the equilateral candidate
  `g`, and `N_3(g) = 3` although `g` is not a rotation of `S` (letters
  differ). Mode `S` enumerates `E_S(M) = {(1000,1000,1000)}` (singleton),
  the tournament is vacuous, and `check_c3` accepts the wrong word with
  probability `>= 1 - 2^-u/2`. At `L = 6000` the same construction
  (gaps `(2000,2000,2000)`, `Pk = {2000}`, no middle gap, primitive) refutes
  Lemma 2.6's first claim without the `A`-else restriction.

**Repair R1:** redefine `H_A`, `H_S`, `R` within
`C_506 ∩ {A,C}^L` ("exactly three `C`'s, all other letters `A`"). Every
other proof step then goes through unchanged (Section 3). Claims of the
form "every three-`C` word with ..." in Corollary 6.4 must be read inside
this restricted class.

### 2.3 The peak-set lemmas (Section 2 of the note)

Lemma 2.1's displayed identity for `Pk` is correct. Its disjointness proof
("`g' = L-g >= L-B0 > B0`, contradiction") does not follow as written: the
overlap `g = L-g'` for *different* gaps `g, g'` is excluded because
`g + g' = L` would leave the third gap `<= 0` (**repair R4**, one line).
At most one huge gap for `L > 4000` is correct (`2(L-B0)+1 > L` iff
`L <= 2B0-1 = 3999`).

Lemma 2.2 (`m >= 2 => |Pk| <= 1`) and Lemma 2.3 (exhaustiveness of the
`A x A` list when `|Pk| >= 2`; `|A| <= 12`, `<=144` multisets, `<=288`
classes) are pure gap combinatorics and correct, including the
"two gaps in `A`" step (a non-middle gap lies in `Pk` if small, and
`L - (L-g) = g in A` if huge). Audit verifier [S] re-checks these on
boundary-exhaustive and full-range sweeps at `L = 5000, 5001, 6000, 10000`
(over 150k triples) plus a labelled seeded block; the note's [S] block
(`L = 2..120` exhaustive) tests a regime where the middle interval is
empty, so it is weak evidence for the `L > 4000` statements — the analytic
proofs are what carry them, and they are correct.

Lemma 2.6: under R1 the proof is correct (all-small/nonprimitive case uses
`A`-else invariance; the `x = L-y => t = 0` step; the collapse conclusion
`p = q = x <= B0`, `2x > B0`). Without R1 it fails by F3 (`L=6000`
instance). The exact remainder used in the theorems is `R` as defined
(`L > L1`, `|Pk| <= 1`), and Lemma 2.5 + Remark 2.7 correctly note `R`
strictly contains the two-middle-gap core (collapse words). The set
identity in item 4 holds: `H_S` (`L <= L1`), `H_A` (`L > L1`, `|Pk|>=2`),
`R` (`L > L1`, `|Pk|<=1`) are pairwise disjoint and cover every three-`C`
truth (in either reading of "three-`C`").

### 2.4 The statistics (Sections 3-4 of the note)

Lemma 3.1 (rounding recovers `N_pair(d)` on `|Pbar_d - E P_d| < 2/5`,
error `< 90/196 < 1/2`) and Lemma 3.2 (general-`k` event: for `k=3` exact
recovery; otherwise some `Nhat` outside `{0,1,2,3}` or `sum != 6`) are
correct. In Lemma 3.2 the only load-bearing variance input is the trivial
`Var(P_d) <= L^2` (since `0 <= P_d <= L`); the displayed general-`k`
second-moment bound is not needed (R4 remark). The Bernstein coefficient
`(4/25)/(2(L1+2/15)) = 3/187505` at `L=L1` is exact (decreasing in `L`, so
worst at `L1`); the rounding margins `-83/196 > -1/2` and `83/196 < 1/2`
are exact. One scope remark: Lemma 3.1 uses the (I-LAG) exponent
`(6/235)(n/L)` at small `L` (mode `S`), while the audited source states
`L >= 5000`. The bound re-derives verbatim for every `L` from
`Var <= 3L`, `M = L`, `0 <= E P_d <= L` (R4, one line); no gap remains.

Lemma 3.3 is correct: every gap lies in `supp(M)`, ordered pairs cover
them, `|supp| <= 6` gives `<=36` multisets / `<=72` classes. Remark 3.4
(mirror orders share `M`; tournament necessary, mean difference
`d0^3 (N_3(g)-N_3(g'))`) is correct.

Lemma 4.1 (mean formula for arbitrary gaps, equal gaps included) is
correct; audit verifier [F] recomputes it from the read law with integer
weights at `L=5,6` for all candidate pairs. Corollary 4.2 (`P(g)<=6`) and
Lemma 4.3 (anchoring) are correct **under R1** (primitive `A`-else truths):
`N_pair(t)=3` for `t != 0` then forces a word period; two anchors force
`ord(tau)=3` and `C_S` a coset. Wording repair: all translation orbits have
size `ord(tau)`, so `ord(tau) | 3` directly (R4). Without R1 both fail by
F3. Audit [F] confirms `N_3 in {0,1}` iff rotation and `P <= 6` on
`A`-else primitive truths at `L=6,8,10` (max `P = 6`).

Lemma 4.4 (concentration for every `L >= 2`) is correct as proved in the
note text: `|E phi| <= 9 y0 d0^2 + 3 d0^3 = 2891/1125 <= 3` (using
diff-bounds `9` and `3`, valid for `|C_S| <= 3` with any letters), bound
`4L` (`2L+3 <= 4L` iff `L >= 2`), exponent `(9/100)/(4000.8) = 3/133360 >=
1/44500` since `0.09 * 44500 = 4005 >= 4000.8`. The note's *verifier* [A]
instead computes `3/133340` (it divides by `2*(2000 + (3/10)/3)`, i.e.
bound `L` not `4L`); that stronger constant also passes but is not the one
the stated proof justifies. Harmless mismatch; repair the verifier line to
`3/133360` (audit [A] checks both).

Lemma 4.5.2 (completeness: truth in `G` wins except with probability
`(m-1)*2exp(-n/(44500L))`) is correct, margins exact:
`E[Fbar_{g*} - Fbar_h] >= 98/135`, deviation needed `>= 44/135 > 3/10`.
Lemma 4.5.1 fails by F1 (item 12). Corollary 4.6 constants
(`98/1125`, `352/1125 < 2/5`, margin `7/270`) are exact.

### 2.5 Theorems 6.1-6.3, Corollary 6.4 and Corollary 7.1

**Theorem 6.1.** Under R1 the proof is correct: scale
`n >= N_A >= 2*10^5 L(u+ln L)`; front end at `u+2` (inequality exact,
item 24); peak union over 2000 lags; Lemma 2.3 puts `[S]` in `G`;
Lemma 4.5.2 + budget `3 * 2^{-(u+2)} <= 2^-u`; scale
`N_A <= 4*10^5 L(u+ln L) <= 4*10^13 N*(B,L,2^-u)` via `(I-X5)` monotonicity
in `B` and `N*(L,L,2^-u) >= 10^-8 L(u+ln L)`. Uniformity in `B >= L` is
genuine (the branch never reads `B`; `B` enters only through `N*`).
As literally stated (ACGT `H_A`) it is refuted by F2.

**Theorem 6.2.** Under R1 correct, same budget split
(`2^-u/2` histogram + `2^{-(u+1)}` tournament). As stated, refuted by the
mode-`S` form of F2.

**Theorem 6.3.** Refuted as stated by F1 (mode `P`, already inside the
`A`-else class) and F3 (mode `S`, letters). Note the mode-`P` proof's
`9`-mer count identity step (`|C_S| = 3`) is true but insufficient: two
distinct `A`-else words with all gaps `>= 9` share the spectrum `D_3(L)`
(F1). Repairs R2+R3 restore the theorem for **all** slice truths at the
same `C_0 = 4*10^13`: mode `P` adds the `|Pk| >= 2` gate plus the
spectrum-support observation (`D(g)=D(S)` with `g` `A`-else forces `S`
`A`-else, since every position lies in a 9-window and `D(g)` is supported
on `{A,C}`-mers); mode `S` adds an (I-FE) spectrum check `D(g)=Dhat` to
`check_c3` (for `L<9` the front end has width `L`, so spectrum equality
already forces rotation). Budgets: mode `P`
`2^{-(u+2)} + 2^{-(u+2)} + 2^{-(u+1)}` front-end/peak/tournament
(`1/4+1/4+1/2`); mode `S`
`2^{-(u+2)} + 2^{-(u+2)} + 2^{-(u+2)} = (3/4)2^-u` (audit [B] verifies
each form; at the `4*10^5` scale the margins are large).
Restricted-class slice soundness (truths in `H_S u H_A` only) already
follows under R1+R2 without R3, but Definition P soundness quantifies over
all of `C_506`, so R3 is needed for the theorem as titled.

**Corollary 7.1** (completeness content, under R1): (i) equal bounded gaps
`a=b<=1000` give peaks `a, 2a` distinct (audit [E] checks all
`a=1..1000` at `L=5001,10000`), so in `H_A`/`H_S`, remainder empty —
correct for every `L`. (ii) A gap `<=8` lies in `Pk`; for `L>5000` with
`|Pk|=1` the other two gaps are middle: the note's parenthetical is terse
but the claim is true (a second small gap `x != g`, or `x = g` contributing
`2g`, or a huge gap, each force a second peak; a huge gap beside a
`<=8` gap already overflows `L`). Audit [E] verifies exhaustively over all
`a` at `L=6001`. `R_ii = {S in R : some gap <= 8}` exact. (iii) Every
`S in R` has a middle gap `>2000` and the other two sum to `>2000`, so one
exceeds `1000`; hence `R subseteq (iii)` and `R_iii = R` — correct.
(iv) `L<5000` (indeed `L<=5000`) closed by mode `S`, remainder empty —
correct. Remark 7.2's family count `L-x-4001` and `Pk={x}` for all members
are exact (audit [X]); its collapse sentence should carry the F1 caveat:
the branch resolves collapse truths (completeness) via the same singleton
list that mis-decodes their `R`-neighbours. Remark 7.3
(`H_bnd subseteq H_S u H_A`: peaks `a,b,a+b` distinct) is correct.

Section 8's peak-determined-generator obstruction is exact and correctly
labelled as a method-class obstruction only (no general lower bound). The
block-aggregation and all-lag bullets are labelled heuristic/context and
make no false claim.

### 2.6 Constants and union bounds (analytic, for all `u, L`)

All exponent inequalities were re-derived independently (audit [B]) in
the exact forms needed, each by value at `u=3` with worst-case certified
`ln` bounds plus a positive exact slope in `u` (no finite-`u` loop):

- front end: `186000(u+lnL) >= 28000`, base `186000*3 >= 28000` (even
  `lnL >= 0` suffices);
- peak union (mode `P`, `lnL > 8` from certified `e^8 < 5000`):
  `(6/235)2*10^5 (u+8) >= (u+2)ln2 + ln4000`, slope `1200000/235 > ln2`;
- mode-`S` histogram: `(6/235)2*10^5 (u+lnL) >= u ln2 + ln(4(L-1))`,
  worst case `L=L1` on the right, `lnL >= ln2` on the left;
- tournaments at `2*10^5` (`m<=288`: `>= (u+2)ln2 + ln574`; `m<=72`:
  `>= (u+1)ln2 + ln142`) and at `4*10^5` (soundness `m<=288`:
  `>= (u+1)ln2 + ln576`);
- general-`k` rounding at `4*10^5`: coefficient `1200000/187505`, base
  `6.398*(3+ln2) ≈ 23.6` vs `(3)ln2 + ln(19996) ≈ 12.1` in the certified
  brackets (audit checks the exact Fraction inequality);
- gate precision `2*10^5 L < 2^k`, `k = 2 bit_length(L)+40`: analytic,
  `2^k > 2^40 L^2 >= 2*10^5 L` since `2^40 * 2 >= 2*10^5`.

The note's verifier [B] checks several of these in stronger combined
forms (e.g. tournament via `ln(2*288^2)`), which do imply the needed forms
(the conversions are one-line `289 >= 2`-type comparisons) but are not
spelled out; and its [B] item (5) loops over `L=2..5000` with brackets where the
analytic worst-case argument above suffices. Both are verifier-form
repairs, not gaps: every needed inequality holds with large margin except
the tournament/general-`k` forms, which still pass exactly. Certified
`e`/`ln` brackets in both verifiers are valid (atanh tail geometric bound;
`e^8<5000`, `e^9>6000`, `e^10>9998`). The note verifier prints
`float(lo)`/`float(hi)` in [B] display lines only (all decisions are
Fraction comparisons, labelled "display only"); cosmetic.

### 2.7 Work, uniformity, blindness, notation, imports

Item 15/Section 4 of the audit: mode `S` step (a) costs `O(nL^2)` naive,
and `L^2 <= L1 * L` with `L1 = 5000` an absolute design constant of the
branch, so worst-case `O(nL)` holds with an absolute constant (5000, times
small per-position factors) — the constant is not "hidden in `L <= 5000`"
because the cap itself is a fixed number chosen by the algorithm, exactly
as the fixed 2000 lags and 288 tournament scans. Mode `P`: 2000 lag scans
(constant 2000), `<=288` tournament scans, (I-FE) `O(nL)`; gate
`O(log^3 L)` bit operations `<= O(L)` for `n>=1` (and at `n=0` the gate
abstains first, `O(L)`). `check_c3` mirrors these costs. Repairs R5:
(i) `check_c3` at `n=0` must reject before the rounding division
(`3600 T_d - n(L+336)` over `3136 n` is `0/0` as written); (ii) mode-`S`
enumeration over adversarial `Mhat` (support up to `L-1`) is `O(L^2) =
O(L)` only via the `L<=L1` cap — the proof should say "cap the count at 73
during formation" to make the `<=72` canonicalisation claim worst-case;
(iii) payload formats (sparse `Dhat` support, word-size convention for
counts) should be stated. None affects the `O(nL)` conclusion.

Blindness/uniformity (item 14): `out_c3` inputs are `(n, L, u, reads)`;
mode selected by `L` alone; neither `h` nor `B` is read. `(P-complete)`
uniformity in `B >= L` comes from `N*` monotonicity; `delta = 2^-u`,
`u >= 3` integer, is exactly `0 < delta <= 1/8` at branch level (general
`delta` rounding is the composition's job). Slice-only soundness is
labelled honestly in the note.

Literal notation (item 25): grep finds no `A`-power or `C`-power words in
either file; `A(S)` is a defined set, candidates are constructed as literal
length-`L` words, and spectra in the verifier are literal window strings.
PASS.

Imports (item 10 analogue): (I-P), (I-X5), (I-FE), (I-ZM), (I-VAR),
(I-LAG) are each used at or within their audited scopes except the small-`L`
(I-LAG) remark in Section 2.4. `(I-SPEC)` from x10-cand3 is **not** imported
by the rest note — correctly, since its mode-`P` soundness proof instead
(attempts to) argue from the count identity alone; that attempt is exactly
where F1 enters. `ln_hi` is imported from the repaired x10-cand3 Section
4.1/Lemma 4.1 (O-3 applied there; coefficient `(2e+2)`), not re-audited
here beyond the gate-precision check.

## 3. Exact repairs restoring the statements

- **R1 (class restriction; fixes items 3, 9, 10, 16, 17).** Redefine
  `H_A`, `H_S`, `R` as three-`C` words over `{A,C}` (all non-`C` letters
  `A`) inside `C_506`. Then Lemma 2.6, Corollary 4.2, Lemma 4.3 hold as
  proved (with R4 wording), and Theorems 6.1/6.2 hold with the same
  `N_A` and budgets.
- **R2 (mode-P peak gate; fixes F1).** In `out_c3` mode `P` and
  `check_c3` mode `P`, abstain/reject unless `|Pk| >= 2`. On the
  peak-good event this rejects exactly the `R`-truths (which the branch
  does not claim) and never fires on `H_A`.
- **R3 (spectrum forcing; fixes Theorem 6.3 for all slice truths).**
  Mode `P`: add the support argument — acceptance gives `D(g)=D(S)` with
  `g` `A`-else, so `S` is `A`-else; with R2 and peak-good, `[S] in G` by
  Lemma 2.3, and Lemma 4.5.1 (restated with `[S] in G`) bounds the wrong
  winner. Mode `S`: add `(I-FE)` at exponent `u+2` to `out_c3`/`check_c3`
  and require `D(g)=Dhat` (payload extended accordingly); acceptance then
  forces `S` `A`-else for `L>=9` by support, and forces `g` a rotation of
  `S` directly for `L<9` (front-end width `L`). Budgets at
  `n >= 4*10^5 L(u+lnL)`: mode `P` front-end `2^{-(u+2)}` + peak
  `2^{-(u+2)}` + tournament (`m<=288`) `2^{-(u+1)}` (`1/4+1/4+1/2`);
  mode `S` front-end `2^{-(u+2)}` + Lemma-3.2 event `2^{-(u+2)}` +
  tournament (`m<=72`) `2^{-(u+2)}` (`3/4`); each form verified in
  audit [B]. `C_0 = 4*10^13`
  unchanged. Work stays `O(nL)` (one extra (I-FE) run in mode `S`).
- **R4 (proof wording).** Lemma 2.1 disjointness via the third gap;
  Lemma 4.3 orbit sizes; Lemma 3.2 trivial variance cite; (I-LAG) small-`L`
  one-liner; Lemma 4.5.1 hypothesis.
- **R5 (specification).** `n=0` reject guard in `check_c3`; mode-`S`
  count-capping during enumeration; payload encodings/word convention;
  (I-FE) "if it fails" -> deterministic `Dhat`.

With R1-R3 applied, Corollary 6.4 reads: `(P-complete)` on
`H_S u H_A` (restricted classes) and slice `(P-sound)` at `B=L` for every
`S in C_506`, `|S|=L`, with `c_q = C_0 = 4*10^13`, `N_A` as stated,
`O(nL)` worst-case. Goal A and full `(P-sound)` at `B>L` remain open, as
the note already disclaims.

## 4. The `L <= 5000` claim and worst-case time (detail for item 15)

The packet asks specifically whether mode `S`'s `O(nL)` hides a constant
in `L <= 5000`. It does not hide it in a problematic sense: the branch
*chooses* the absolute threshold `L1 = 5000`; every `L`-dependent factor
in mode `S` is at most polynomial in `L <= L1`, hence bounded by an
absolute constant (`L1` for the lag scans, `L1` again for adversarial
enumeration, 72 for tournament scans, `4^9` counters for the repaired
front end). Formally: for each fixed operation type there is a constant
`kappa` (independent of `n, L, u`, reads) with work `<= kappa * nL` for
`n>=1`, and work `<= kappa' * L` at `n=0` (gate-first abstention in
`out_c3`; R5 guard in `check_c3`). That is exactly the scope lock's
`O(nL)` (`O(nL+L)` including empty inputs). The sample-scale constant
`4*10^13` is independent of this runtime constant (it comes from
`2*10^5 / 10^-8`), as in the audited x10-cand3 accounting.

## 5. Finite verifiers

Mine: `python3 docs/research/verify_506_x10_cand3rest_audit.py` — 54
checks, about 3 s, all passing. Blocks: [A] constants/margins/Bernstein
(including the correct `3/133360`); [B] certified brackets and every
exponent form for all `u>=3` (base+slope, analytic worst cases); [S]
boundary/full-range structural sweeps at `L=5000,5001,6000,10000` plus
seeded evidence; [E] case (i) all `a<=1000` and case (ii) exhaustive at
`L=6001`; [F] integer-weight brute-force mean/anchoring at `L=5,6` and
`P<=6` census `L=6,8,10`; [G] 9-mer identity; [H] histogram
reconstruction/mirror at `L=4..12`; [X] counterexamples F1, F2, F3,
Lemma-2.6 instance, remainder family counts.

Recorded output 2026-12-13:

```
[ok] [A] 6*y0*d0^2 = 98/1125
[ok] [A] d0^3 = 2744/3375
[ok] [A] soundness margin 29/2250 > 0
[ok] [A] completeness margin 7/270 > 0
[ok] [A] Lemma 4.4 Bernstein coefficient (M=4L) = 3/133360
[ok] [A] 3/133360 >= 1/44500 (4005 >= 4000.8)
[ok] [A] note-verifier coefficient 3/133340 >= correct 3/133360 (verifier/proof mismatch, harmless)
[ok] [A] lag Bernstein coefficient = 6/235 for every L (Var<=3L, M=L)
[ok] [A] general-k coefficient = 3/187505
[ok] [A] rounding error bound 90/196 < 1/2
[ok] [A] k>=4 lower margin -83/196 > -1/2
[ok] [A] k<=2 upper margin 83/196 < 1/2
[ok] [A] 3600*bg = L+336 and 3600*(bg+2/5) = L+1776
[ok] [A] rounding denominator 3136 n
[ok] [A] |E phi| <= 2891/1125 <= 3 with P<=9, N3<=3
[ok] [A] 4e13 * 1e-8 = 4e5 (C0 and c_q)
[ok] [A] 2e5*L*(u+lnL) >= 3 at L=2,u=3 (absorbs constants)
[ok] [B] 69/100 < ln2 bracket < 7/10 (40-term atanh(1/3))
[ok] [B] e^8 < 5000 (certified upper)
[ok] [B] e^9 > 6000 (partial sum lower)
[ok] [B] e^10 > 9998
[ok] [B] ln brackets positive and ordered at sampled N (exact Fractions)
[ok] [B] front end 2e5(u+lnL) >= 14000(u+2+lnL) for all u>=3 (186000*3>=28000, slope)
[ok] [B] peak union exponent at 2e5 for all u>=3 (base u=3, lnL>=8, slope)
[ok] [B] mode-S histogram exponent at 2e5 for all u>=3, L<=5000 (base+slope)
[ok] [B] mode-P tournament completeness exponent at 2e5, all u>=3 (base+slope)
[ok] [B] mode-S tournament completeness exponent at 2e5, all u>=3 (base+slope)
[ok] [B] general-k rounding exponent at 4e5 for all u>=3, L<=5000 (analytic worst case)
[ok] [B] soundness histogram/tournament exponents at 4e5, all u>=3 (base+slope)
[ok] [B] repaired mode-P soundness budget 1/4+1/4+1/2 = 1 (times 2^-u)
[ok] [B] repaired mode-S rounding exponent <= 2^-(u+2) at 4e5, all u>=3 (base+slope)
[ok] [B] repaired mode-S tournament exponent <= 2^-(u+2) (m<=72) at 4e5, all u>=3 (base+slope)
[ok] [B] repaired mode-S soundness budget FE+rounding+tournament = 3/4 (times 2^-u)
[ok] [B] gate precision 2e5*L < 2^k for all L (2^40*2>=2e5, monotone; instances exact)
[ok] [S] L=5000: boundary+full-range sweeps (30078 triples) Lemma 2.2/2.3/partition
[ok] [S] L=5001: boundary+full-range sweeps (30084 triples) Lemma 2.2/2.3/partition
[ok] [S] L=6000: boundary+full-range sweeps (36078 triples) Lemma 2.2/2.3/partition
[ok] [S] L=10000: boundary+full-range sweeps (60078 triples) Lemma 2.2/2.3/partition
[ok] [S] collapse (1813,6374,1813) at L=10000: Pk={1813}, m=1, enumerated by A x A
[ok] [S] seeded random triples at L=10000,10^6 (evidence only, seed 50620261213)
[ok] [E] (i) a=b<=1000 at L=5001,10000: Pk={a,2a}, truth enumerated (all a)
[ok] [E] (a,2a,L-3a) enumerated iff 3a>2000 at sampled a
[ok] [E] (ii) L=6001 exhaustive over all a: gap<=8 with |Pk|<=1 => two middle gaps
[ok] [F] L=5: integer-weight brute force mean formula + anchoring (equal gaps incl.)
[ok] [F] L=6: integer-weight brute force mean formula + anchoring (equal gaps incl.)
[ok] [F] P(g) <= 6 census on A-else primitive truths L=6,8,10 (max 6)
[ok] [G] 9-mer identity sum count*#C = 9|C_S| on instances
[ok] [H] L=4..12 primitive A-else: M determines gap multiset (max 1<=36), mirror shares M
[ok] [X/F1] L=10000 S=(1500,2500,6000): Pk={1500}, E singleton {(1500,1500,7000)}, same 9-mer spectrum, distinct primitive classes => mode-P verified wrong word (W vacuous)
[ok] [X/F2] L=6001 gaps (9,10,5982) with one G: |Pk|=3 (in H_A as literally defined) but D(S)!=D(A-else g) => check_c3 rejects every emitted certificate
[ok] [X/F3] L=3000 equilateral C-set + G at 1: primitive, P(g)=9>6, N3(g)=3, E_S singleton => Lemma 4.3/Cor 4.2 false without A-else restriction
[ok] [X] Lemma 2.6 unrestricted counterexample: L=6000 gaps (2000,2000,2000) + G letter: primitive, |Pk|=1, no middle gap
[ok] [X] families F_x at L=10000: sizes L-x-4001, all members Pk={x} (peak-determined obstruction exact)
[ok] [X] F1 lower bound 1-2^{-(u+1)} > 2^-u already at u=3 (1-2^-4=15/16 > 1/8)
OK: all x10-cand3rest audit checks passed (54 checks)
```

The note's own verifier was rerun in a fresh process:
`python3 docs/research/verify_506_x10_cand3rest.py` passes all 67 checks
with output matching its recorded block (including the `3/133340` line
discussed in item 11). `python3 scripts/check-research-docs.py` passes.

## 6. What remains open (not claimed by the note, not claimed here)

The exact remainder `R` (restricted class: `L>5000`, `|Pk|<=1` — the
two-middle-gap core plus collapse words), full `(P-sound)` at `B>L`,
Goal A, and any general lower bound. This audit repairs the statement;
it does not close `R` and does not promote anything to a milestone.

## Ledger

- **Question.** Independent audit of `x10-cand3rest-506.md` (#506 milestone
  2, exactly `eps=1/20`, Goal B): every theorem/lemma, the `Pk`
  definition and exact remainder identity, tournament correctness and
  failure bound, all constants with analytic for-all-`u,L` arguments,
  uniformity in `B>=L` and `0<delta<=1/8`, blindness to `h` and `B`, the
  `L<=5000` absolute-constant claim, worst-case `O(nL)`, literal notation,
  status honesty; own exact verifier; PASS / PASS-with-repairs / FAIL
  per item.
- **Result.** **FAIL as stated overall.** The peak-set case analysis
  (Lemmas 2.1-2.3, 2.5), histogram lemmas (3.1-3.3), mean formula (4.1),
  tournament completeness (4.5.2), all constants/exponents, uniformity,
  blindness, work bounds, remainder set identity, cases (i) and (iv)
  closures and the Section-8 obstruction all pass (several with wording
  repairs). Two load-bearing gaps: **F1** singleton candidate lists make
  mode-`P` slice soundness false (`S=(1500,2500,6000)` at `L=10000` is
  mis-decoded to `(1500,1500,7000)` with probability `>=1-2^{-(u+1)}`);
  **F2/F3** literal `H_A`/`H_S` include truths with non-`A` letters, for
  which completeness fails and Lemmas 2.6/4.2-cor/4.3 are false. Repairs
  R1 (restrict to `{A,C}` three-`C` words), R2 (`|Pk|>=2` gate in mode
  `P`), R3 (spectrum-support forcing; mode-`S` spectrum check) restore
  Theorems 6.1-6.3 and Corollary 6.4 at the same `N_A` and
  `C_0 = 4*10^13`, as detailed in Section 3.
- **Epistemic class.** Independent analytical audit with exact finite
  verification. Counterexamples F1/F2/F3 are exact finite instances
  (literal words, spectra, gap arithmetic recomputed); the probability
  lower bounds combine them with the note's own (verified) good-event
  bounds. Judgements that repaired statements hold are analytical, not
  kernel checks. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps=1/20`; the `B=L`
  slice for soundness; primitive singleton-fibre truths; `n` iid
  uniform-start oriented reads; Definition P/V and `N*` from
  composition3; audited imports at their audited scopes (with the
  small-`L` (I-LAG) remark).
- **Evidence.** Re-derivations in Section 2; audit verifier (54 exact
  checks, Section 5); note verifier rerun (67 checks, clean); base,
  signature and literal-notation checks (Sections 0, 2.7).
- **Failed approaches.** Searching for a gap in the peak-statistic
  concentration and exponent arithmetic (none: margins re-derive
  exactly, including the corrected `3/133360`); treating the
  `<=288`-candidate tournament as sound without a truth-in-list
  hypothesis (that missing hypothesis is F1); reading "three-`C` word"
  as implicitly `{A,C}`-only (the note's literal `C_506` definitions
  include `G`/`T` letters, F2/F3); trusting the note verifier's
  `3/133340` coefficient line without recomputing `M=4L`.
- **Recommended next packet.** The author applies R1-R5 on the candidate
  branch (class restriction, `|Pk|>=2` gate, spectrum forcing in both
  modes, wording/spec fixes), then re-audit the repaired Theorems
  6.1-6.3. Scientifically: the remainder `R` (anchored sparse
  convolution vs variance lower bound for block aggregation), full
  `(P-sound)` at `B>L` via a length guard.
- **Branch and commit.** Branch `research/506-s50-cand3restaudit-20261213`,
  based on `origin/research/506-s50-cand3rest-20261213` at `b7820265`;
  this note and `verify_506_x10_cand3rest_audit.py` are the only files
  added; commits signed per AGENTS.md; pushed to origin; no merge into
  `main`; no GitHub post.
