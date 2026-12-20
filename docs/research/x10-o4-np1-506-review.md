# Independent audit of `x10-o4-np1-506.md`: the `NP1-home \ VC` folding-profile tag, the `RIG` reduction and its refutation at `L = 2000` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **independent audit; PASS with repairs R-O4NP-1--R-O4NP-9**
(applied on this audit branch; the repaired note is unaudited). O4 stays
**OPEN**, E22 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf
is upgraded and milestone 2 is not complete. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Session 50, 2026-12-20, branch `research/506-s50-o4np1audit-20261220`, based
on `origin/research/506-s50-o4np1-20261220` at `25143e50` (signed target
commit `5c58a85d`) with `origin/optimal-noisy` merged first on this branch. I
did not write the audited note and I did not reuse its verifier code: my
verifier is

[verify_506_x10_o4_np1_audit.py](verify_506_x10_o4_np1_audit.py)

(standard library only, exact integers and `Fraction`s, written from the
definitions; `--long` adds the heavier exhaustive blocks and runs every mode
of the author's verifier, `--mutations` adds statement-level mutations).

Audit target: [x10-o4-np1-506.md](x10-o4-np1-506.md) at
`origin/research/506-s50-o4np1-20261220` (`25143e50`, signed commits
`5c58a85d` and the merge `25143e50`), companion verifier
[verify_506_x10_o4_np1.py](verify_506_x10_o4_np1.py), and the O4/E22 entries
of [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506;
milestone 2; exactly `epsilon = 1/20`; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Tag `23` `NPD`: built as described, exact `O(nL)` recomputation, composition with `VERIFY_u` | **PASS with repairs R-O4NP-3, R-O4NP-5, R-O4NP-9**. The payload and the six check steps are exactly those of Definitions 2.1/2.2; I reimplemented `check_23` from the definition and exercised the caps, the `H_max` step, the structural pin, the spectrum step, the break count/rate and the counts centre. `O(nL)` is correct (step 3 is `O(L^2) <= nL` at `n >= L`; the front end is `(I-FE)`; the rest is one pass). The merged `VERIFY_u` registers tags `0`-`9`, so tag `23` is a registry extension, not a change a branch can make at run time (R-O4NP-5). The `M >= 123` parenthetical was wrong (R-O4NP-3), the bound itself is true. |
| 2 | The imported branch-level `(P-sound)` at `C_0 = 1.575 x 10^12` and `(P-complete)` at `c_q = 3.15 x 10^11`; `out_23`'s `(P-complete)` at `C_0` | **PASS with repair R-O4NP-2**. `x10-pe16` Theorem A has exactly `C_0 = 5 * 3.15 x 10^11 = 1.575 x 10^12`, `L >= 2000`, all truths at `B = L`; `near-periodic-align` Theorem 2.1 has `N_q = 3150 L(u+ln L)` and `c_q = 3.15 x 10^11`. The gates `14000(u+1+ln L) <= 15750(u+ln L)`, `3150(u+2+ln L) <= 15750(u+ln L)` and the concentration exponents reproduce exactly on a grid with rigorous rational `ln` brackets. The error budget of Corollary 4.3 is correct but was not the one stated in Lemma 5.1 (R-O4NP-2). |
| 3 | Theorem 5.1: tag-level soundness is equivalent to `RIG` | **PASS with repair R-O4NP-1**. The equivalence proof for the selector interface's soundness clause is correct: on the Lemma 5.1 event an accepted certificate gives `D_9(g) = D_9(S)`, `counts(g) = counts(S)` and `D_p(S) = 2`, and conversely a failure of `RIG` yields an accepted certificate for the wrong word on an event of probability `>= 1 - 2^-u`. The statement said `(P-sound)`, which is Definition P's branch property: the converse exhibits an accepted certificate, not a branch output, so it does not refute the branch's `(P-sound)` (that clause is Corollary 4.2). Narrowed to the interface clause. |
| 4 | Theorem 5.2: `(ALIGN)`/`(NOBIAS)` do not imply `RIG` | **PASS with repair R-O4NP-4**. The statements are indeed different in form (`RIG` has no reads, reference or selection event), and both interfaces are refuted by the audited note, so neither refutation bears on `RIG`. But "neither implies it" is not a formal implication claim: all three statements are refuted, so material implication is vacuous. Relabelled as an argument and narrowed to non-equivalence plus "neither supplies a proof". |
| 5 | `RIG` is REFUTED at `L = 2000` (Section 6.3) | **PASS**. My independent enumeration reproduces it exactly: `4` background collision pairs at `p = 16` (canonical primitive binary words with equal cyclic `9`-window multiset and equal letter counts); `24` one-defect child pairs up to swapping (`48` directed), each with equal `9`-mer spectra, equal counts, `D_16 = 2`, one-defect profile with majority of minimal period `16` and distinct rotation classes; and every one of the `48` has distinct `10`-mer multisets. The pinned pair (`C16^125` with position `3` changed to `C`, `V16^125` with position `2` changed to `C`) is checked directly. Hence the tag is not certified at the selector interface, and a sound tag needs a statistic beyond the profile, `9`-mer spectrum, break rate and counts; the exact classification of the `10`-mer counts is open (R-O4SL-3). |
| 6 | The exact finite verification | **PASS with repairs R-O4NP-7, R-O4NP-8**. The author verifier reproduces all four pinned counts at the target commit (`58946/58965/259277/259296`, `2.6`-`7.5` s, about `25` MB) and is non-vacuous in `[A]`-`[E]`. Two defects: the exponential upper tail omitted its first tail term, and the census `D`-run contiguity check ended in `or True`. Both repaired (counts re-pinned `59512/59531/260422/260441`). Its `[G]` text pins are substring tests; my verifier parses the statements exactly, and all `20` statement-level note mutations I tried are caught by my parser. |
| 7 | Failed approaches recorded, not used | **PASS**. `(ALIGN)`/`(NOBIAS)` are not used as a certificate residual; the break-rate plus counts checks are used only with the spectrum pin, and the `L = 4000` pair shows the pin is needed; the `9`-window multiplicity argument is not used as a rigidity proof (the `p = 16` background collision shows why); tag `23` is not used as a certified interface (the `L = 2000` child pair refutes it). |
| 8 | Scope | **PASS**. O4 and E22 stay **OPEN**, `(Info-Upper)` stays a conjecture, no leaf is upgraded, milestone 2 is not claimed complete, no merged theorem is contradicted, exactly `eps = 1/20`, no axiom/`sorry`/`admit`, and no claim removed by an earlier audit reappears (in particular the `M = O(1)` claim, the general `10`-mer clause, the `Psi_U` guard route and the `(MI)`/`(D1)` constants are absent). |
| 9 | The gap-map update | **PASS with repair R-O4NP-6**. The paragraph is under O4, labelled **unaudited**, cites the note, keeps O4 and E22 **OPEN** and upgrades no label. Its `(P-sound)`/`(P-complete)` summary is correct. One sentence overstated what the refutation establishes ("needs a higher-order statistic"): narrowed to "needs a statistic beyond these; the `10`-mer multiset separates the pinned pair but its exact classification is not proved". The `24` is now "up to swapping". |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4NP-1-R-O4NP-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the merged sources it cites:
[x10-o4-slice-506.md](x10-o4-slice-506.md) with its
[review](x10-o4-slice-506-review.md) (R-O4SL-1--R-O4SL-7 in force),
[x10-o4-dec-506.md](x10-o4-dec-506.md) with its
[review](x10-o4-dec-506-review.md) (R-O4D-1--R-O4D-7 in force),
[x10-decoder-506.md](x10-decoder-506.md) Sections 6.2 and 7 with its
[audit](x10-decoder-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) Sections 1-3.2,
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) with its
[audit](full-read-bl-anchor-audit-506.md) and
[reaudit](full-read-bl-anchor-reaudit-506.md),
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) Section 2
with its [audit](shared-verify-composition-audit-506.md),
[x10-anchor-506.md](x10-anchor-506.md) with its
[audit](x10-anchor-audit-506.md),
[x10-np1-506.md](x10-np1-506.md) with its
[audit](x10-np1-audit-506.md),
[x10-pe16-506.md](x10-pe16-506.md) with its
[audit](x10-pe16-audit-506.md) and
[reaudit](x10-pe16-reaudit-506.md),
[near-periodic-align-506.md](near-periodic-align-506.md) with its
[audit](near-periodic-align-audit-506.md), and
[near-periodic-final-506.md](near-periodic-final-506.md) for the amplification
base. I re-derived every new statement of the target from the read law and
the quoted imports; no unaudited statement is used as a premise in my
checking. My verifier is a fresh implementation (string-coded words,
dict-based multisets, my own rational `ln`/`e` brackets, a regex statement
parser); it shares no code with the target's.

## 2. The Result section, claim by claim

| Result bullet | Verdict | Detail |
|---|---|---|
| The piece (imported) | PASS | `NP1-home` is the one-defect `p`-periodic class with `V` minimal, `p \| L`, `2p <= L`, `p <= H_max = sqrt(L/ln L)`, `L >= 2000` (x10-np1 Section 2, audited). `NP1-home` is empty below `L = 2000` by the definition, as the anchor note also records. The remainder identity is the audited x10-decoder Section 6.2 identity; my verifier checks it as a Boolean identity on all `32` membership patterns of the five classes with `H_10` fixed. |
| The tag | PASS with R-O4NP-3, R-O4NP-5, R-O4NP-9 | Payload and check steps are exactly Definitions 2.1/2.2; the caps are checked first; every displayed count is recomputed. The `M >= 123` justification is repaired; the tag-set extension is made explicit. |
| Work | PASS | `O(nL)` at `n >= L`: folding `O(nL)` `(I-NP)`, tag `O(nL)`; the shared core is `O(L^2) <= O(nL)`. |
| Profile exactness | PASS | Theorem 3.1 is the conjunction of the recomputed steps plus Lemma 3.1's majority argument (`M-1 > 1`). |
| Branch-level slice `(P-sound)` | PASS | `x10-pe16` Theorem A at exactly `C_0`, `L >= 2000`, all truths at `B = L`, alignment-free. Corollary 4.2's event inclusion is correct: `check_23` acceptance implies the pe16 verifier's acceptance of the same `(g,C)` from the same folding decoder. |
| Tag-level soundness is exactly `RIG` | PASS with R-O4NP-1 | Correct for the selector interface's soundness clause; the `(P-sound)` wording is repaired. |
| `RIG` is not `(ALIGN)`/`(NOBIAS)` | PASS with R-O4NP-4 | Non-equivalence is correct; the implication claim is not formal and is narrowed. |
| Why the background argument is not enough | PASS | Lemma 6.1's multiplicity decomposition is correct (`|M(m_C-m_V)(w)| <= 18 < M`); the `p = 16` background collision is exact; `RIG` is refuted. |
| What remains | PASS | The four items are the honest remainder: a sound tag, the selector composition, `B > L`, the other two pieces. |

## 3. The Ledger, row by row

| Ledger row | Verdict | Detail |
|---|---|---|
| Question | PASS | The O4/E22 question at exactly `eps = 1/20`, with the scope lock, the slice and the `O(nL)` target. |
| Result | PASS with R-O4NP-1 | It summarizes the actual content; the equivalence sentence is the interface clause after the repair. |
| Epistemic class | PASS | "Analytical research note ... not Lean-checked; unaudited" was accurate at the target commit; this audit does not change the note's class (the repaired note is still unaudited). |
| Assumptions | PASS | Exactly `eps = 1/20`; the #506 scope lock; the slice `B = L`; `L >= 2000`; `u >= 3`; Definition P/V; the imports at their audited scopes with the reviews' repairs in force. |
| Evidence | PASS with R-O4NP-7, R-O4NP-8 | Sections 2-6 are the proofs; the verifier's computed blocks are exact after the two verifier repairs. |
| Failed approaches | PASS | The four recorded refutations are real and none is used. |
| Recommended next packet | PASS | It names the right next steps. |
| Branch and commit | PASS | The branch is correct; `e99f3fd2` is a historical `optimal-noisy` base and the target branch has since merged a later `optimal-noisy` tip (the merge `25143e50`). |

## 4. The mathematical audit

### 4.1 Tag `23` and its exact recomputation (item 1)

`check_23` is fixed and deterministic (no coins, no `B`, no `h`; the only
inputs are `(C23, reads, L)`), and length-blind. The payload is
`(p, V, c_0, a, br, (C_b))` with `p <= L/2`, `p | L`, `V` canonical,
`0 <= c_0 < p`, `a != V_{c_0}`, `0 <= br <= nL` and `sum C_b = nL`. The
check recomputes, in order: the caps; the certified `H_max` test
`p^2 lnhi(L) <= L`; the one-defect profile of `g` at `p` with `V` minimal and
the canonical pin; the exact `9`-mer spectrum against `Dhat`; the break count
against the reads and the mean `mu_1 = 29/300 + 392/(225L)`; and the noisy
letter counts against `(14/15) m_b(g) + L/60`.

What I checked independently. My `check_23` reimplementation accepts the
structural chain exactly when the payload is the canonical profile: on the
valid one-defect word it proceeds to the break-rate step (the next step),
while a wrong `c_0` is rejected at the defect pin, a rotated representation
at the canonical pin, a non-minimal `V` at the minimality step, `p = 25` at
`H_max`, and under-length inputs at the caps. I also checked that the pin is
rotation invariant on small words. The spectrum step rejects the `L = 4000`
verifier-limitation candidate of the target's `[F]` when the reads are the
truth's rotations, and the counts step accepts at the exact channel image
of a balanced word. The break-rate step is the one that rejects clean reads
of a one-defect word: their break rate is `2/L`, far from `mu_1`.

The `O(nL)` claim is correct: step 3 is `O(L p) = O(L^2) <= nL` because
`n >= L`; step 4 is `O(L)` for `D(g)` plus `O(nL)` for the front end; steps
5-6 are one pass over `nL` coordinates; the shared core is `O(L^2)`.

The composition. The merged `VERIFY_u` of shared-verify Section 2.2
dispatches tags `0`-`9`. Tags `10`-`20` are the `X10'` line's extension tags
(x10-o4-reg, audited with repair R1) and `21`, `22` are registered by
audited notes (R-O4D, R-O4SL). Tag `23` is therefore a registry extension
and the only unaudited registration of that line: `check_23` can only be a
`VERIFY_u` tag after the registry is extended, and the branch cannot change
the verifier at run time. The note's statement that the envelope and core
are shared (apart from the tag set) is correct (R-O4NP-5).

### 4.2 The imported constants (item 2)

* `x10-pe16` Theorem A: `C_0 = 5 * 3.15 x 10^11 = 1.575 x 10^12`, `B = L >= 2000`,
  every `S in C_506` with `|S| <= L`, `u >= 3`, `n >= C_0 N*(L,L,2^-u)`; the
  branch returns a verified wrong `(g,C)` with probability at most `2^-u`.
  This is audited in x10-pe16-audit (R-A1--R-A6) and re-audited
  (R-B1--R-B2).
* `near-periodic-align` Theorem 2.1: on `H_q`, every `B >= L`, `u >= 3`,
  `n >= 3150 L(u+lnL)` gives a verified rotation with probability
  `>= 1-2^-u`, `N_q <= 3.15 x 10^11 N*`, `O(nL)`; the audit passes with the
  repairs `u_0 = min(u,15L-2)`, the `m` convention and `49/450` for the
  Bernstein exponent.
* The front end `(I-FE)` has `14000 L(v+ln L)` at exponent `v`
  (linear-time-full-read-decoder Theorem A1, audited).

The arithmetic. With `C_0 = 5 c_q = 15750/10^-8`, on a grid of `L` and
`u = 3..80` I checked exactly `14000(u+1+ln L) <= 15750(u+ln L)` and
`3150(u+2+ln L) <= 15750(u+ln L)`, and the concentration exponents
`n/(32L) >= (u+3) ln 2`, `n/(8L) >= (u+5) ln 2` (and the sharper
`(u+4)`, `(u+6)` forms), with `n = 15750 L(u+ln L)`. So `out_23`'s
`(P-complete)` sits at `C_0`: the folding is `(I-NP)` at `u+2` and
`N*(2^-(u+2)) <= 5 N*(2^-u)` `(I-STAB)`, and the front end at `u+1` fits in
`C_0 N*`. The factor `5` is sufficient; it is not claimed to be sharp.

The error budget. `2^-(u+2)` (folding) + `2^-(u+1)` (front end) +
`2^-(u+3)` (break) + `2^-(u+3)` (counts) `= 2^-u`. The last two exponents are
what the McDiarmid/Hoeffding estimates give at `n >= C_0 N*`, but Lemma 5.1
stated `2^-(u+2)` for them (and (iii) displayed the false rounding
`1969(u+ln L)` where `15750/8 = 1968.75`). Repaired (R-O4NP-2).

### 4.3 Theorem 5.1 (item 3)

The proof is correct for the selector interface's soundness clause. On the
Lemma 5.1 event: acceptance gives `D(g) = Dhat = D(S)`; the counts give
`|mhat_b(g)-mhat_b(S)| <= 1/2`, hence `|m_b(g)-m_b(S)| <= 15/28 < 1` and the
integer counts equal; the break rate gives
`|E[br_p]-mu_1| <= 3/(4L)`, hence `|D_p(S)-2| <= 675/784 < 1`. Then `RIG`
with `S` primitive, `D_p(S) = 2`, `g` one-defect with `V` minimal and
`p <= H_max` gives `[g] = [S]`. Conversely a `RIG` failure gives `D_p(S) = 2`
and the certificate with the canonical profile, `br = br_p` and the exact
counts is accepted on the same event.

The only defect is the name: `(P-sound)` is Definition P's clause about
`out_q`'s outputs, and the converse produces an accepted certificate, which
`out_q` need not emit (the branch declines). The branch's clause is
Corollary 4.2. Narrowed (R-O4NP-1).

### 4.4 Theorem 5.2 (item 4)

`RIG` is a closed statement about word pairs; `(ALIGN*)` is about selected
alignment classes of the near-periodic branch and `(NOBIAS*)` about a
conditional expectation given a selection event. They are not equivalent
statements, and a proof of an estimator statement would not prove `RIG`.
Both interfaces are refuted (near-periodic-align Theorems 3.1 and 4.1,
audited PASS on those items). The "neither implies it" sentence is not a
formal implication claim, and since all three statements are refuted the
material implication is vacuous; I narrowed it to non-equivalence and "no
proof route" (R-O4NP-4).

### 4.5 `RIG` is refuted at `L = 2000` (item 5)

My own enumeration (direct window multisets, no shared code):

* canonical primitive binary `16`-words grouped by (cyclic `9`-window
  multiset, letter multiset): `4` collision pairs;
* the displayed pair `C = AAAAAACAAAAACAAC`,
  `V = AAAAAACAACAAAAAC` is one of them, with equal `W9` and equal counts,
  both primitive and in distinct classes;
* the exhaustive child search (necessary anagram condition, then direct
  full `9`-window multiset equality) gives `48` directed hits, i.e. `24`
  pairs up to swapping, over the `4` background pairs;
* every hit has `D_16 = 2`, a one-defect profile whose majority has minimal
  period `16`, equal letter counts, distinct rotation classes and distinct
  `10`-mer multisets;
* the pinned child (`C16^125` with `S_3 = C`, `V16^125` with `g_2 = C`) has
  equal `9`-spectra, `D_16 = 2`, one defect each, distinct classes, and
  different `10`-mer multisets.

Hence `RIG(2000)` is false: `p = 16 | 2000`, `2p <= 2000`,
`16 <= H_max(2000)` (`256 ln 2000 < 2000` exact), `S` primitive,
`D_16(S) = 2`, `g` one-defect with `V` minimal, equal `9`-spectrum and
counts, `[g] != [S]`. The consequences "tag `23` is not certified at the
selector interface" and "a sound tag needs a statistic beyond these" are
correct; the `10`-mer classification for general truths is open
(R-O4SL-3), and the note does not claim otherwise.

### 4.6 The exact verification (item 6)

At the target commit the author verifier reproduces `58946` (default),
`58965` (`--mutations`), `259277` (`--long`) and `259296`
(`--long --mutations`), in `2.6`-`7.5` s at about `25` MB. Its computed
blocks are not vacuous: `[A]` is exact channel/acceptance arithmetic, `[B]`
the rational `ln` brackets, `[C]` the `H_max`/`M` facts, `[D]` an exhaustive
structural census, `[E]` the `p = 16` collision and the child search, `[F]`
the `L = 4000` pair. Two defects are repaired (R-O4NP-7, R-O4NP-8): the
`e` upper tail in `[B]` omitted its first tail term, and the `[D]`
`D`-run contiguity check was `... or True`. After the repairs the counts are
`59512/59531/260422/260441`.

What the author verifier does not do is parse the note's statements: its
`[G]` pins substrings. I mutated the note at `20` statement-level anchors
(constants, fractions, the `mu_1` formula, the child-pair count, the `A^9`
pair, the `RIG` verdict, the `O4` status, the noise rate, `p`, `D_16`,
`H_max`, `M >= 123`, `K(a,b)`, a check count, the front-end coefficient,
`5 c_q`, an `A^9` pin) and at `6` anchors of the gap-map paragraph; my exact
parser catches all `26`. My verifier's own modes: `42537` checks default,
`42601` with `--mutations`, `432527` with `--long`, `432591` with both, at
about `41`-`44` MB peak and `26`-`62` s.

### 4.7 Failed approaches (item 7)

* `(ALIGN)`/`(NOBIAS)` as the certificate residual: the note does not use
  them; both are refuted as universal interfaces (audited) and are not
  equivalent to `RIG` (Section 4.4). Not used.
* Break rate plus counts without the spectrum pin: the `L = 4000` pair has
  the same period `20`, the same counts and `D_20 = 2` in distinct classes,
  so those tests accept the wrong candidate while the `9`-mer spectra
  differ. Used only as a limitation.
* The `9`-window multiplicity argument alone: the `p = 16` background
  collision has equal `W9` and counts in distinct classes. Used only as a
  limitation.
* Tag `23` itself as a certified interface: refuted by the `L = 2000`
  child pair. Not used as certified.

### 4.8 Scope (item 8)

O4 stays **OPEN** (the gap-map O4 tree line is `[OPEN]`), E22 stays
**OPEN** (`ENTRY E22`, `LABEL: OPEN`, status quote from x10-decoder Section
7), `(Info-Upper)` stays a **conjecture**, no leaf is upgraded, milestone 2
is not claimed complete. The note works only at `eps = 1/20` (`K(a,a) =
19/20`, `K(a,b) = 1/60`). There is no `axiom`, `sorry` or `admit` in the
note or either verifier. No merged theorem is contradicted: the note agrees
with x10-np1's obstruction, with the `H_R1` closure, with the `NP1-home`
empty-below-2000 convention, with the pe16 branch, and with the `R-O4SL`/
`R-O4D` repaired statements; the claims those audits removed (the `M =
O(1)` claim, the general `10`-mer clause, the `Psi_U` route, the `(MI)`/
`(D1)` constants) do not reappear.

### 4.9 The gap-map update (item 9)

The target's paragraph is under O4, before "Closes M2 if proved?", labelled
**unaudited**, cites the note and keeps O4 **OPEN**. It upgrades no label
and adds no `AUDIT-STATUS`. Its factual summary reproduces (the tag, the
check, `C_0`, `c_q`, the branch-level clauses, the `RIG` refutation); one
sentence overstated the consequence of the refutation and is narrowed
(R-O4NP-6), and "`24` such pairs" is now "`24` child pairs up to swapping".
This audit adds its own paragraph and `AUDIT-STATUS`; the O4 and E22 labels
are unchanged.

## 5. Repairs applied

* **R-O4NP-1.** Theorem 5.1 and its ledger entries: the equivalence is for
  the soundness clause of the selector interface (Definition 2.3), not for
  Definition P's branch `(P-sound)`; the branch clause is Corollary 4.2.
  Dated repair note; proof unchanged.
* **R-O4NP-2.** Lemma 5.1: (ii) and (iii) are stated at failure `2^-(u+3)`
  each (the same estimates at the stated `n`), and the false rounding
  `n/(8L) >= 1969(u+ln L)` is corrected to `1968` (`15750/8 = 1968.75`).
  The total is `(3/4) 2^-u <= 2^-u`, matching Corollary 4.3's budget. Dated
  repair note.
* **R-O4NP-3.** Lemma 3.1: the parenthetical proof of
  `sqrt(L ln L) >= 123` (`ln 2000 < 8`, `sqrt(2000/8) > 15`) does not imply
  `123`; replaced by the exact `[C]` bracket `123^2 < 2000 ln 2000` and
  monotonicity. Dated repair note.
* **R-O4NP-4.** Theorem 5.2: relabelled an argument; "neither implies it"
  retracted as a proved implication claim (all three statements are
  refuted, so material implication is vacuous); narrowed to
  non-equivalence and "neither interface supplies a proof". Dated repair
  note.
* **R-O4NP-5.** The `(I-ENV)` row and Sections 2/7: the merged `VERIFY_u`
  registers tags `0`-`9`; extension tags are the `X10'` line's registry
  convention (x10-o4-reg, unaudited), so tag `23` is a registry extension
  and the composition is with the extended verifier. Dated repair note.
* **R-O4NP-6.** The gap-map paragraph: "a higher-order statistic whose
  exact classification is not proved" narrowed to "a statistic beyond
  these; the `10`-mer multiset separates the pinned pair, but its exact
  classification is not proved"; `24` clarified as child pairs up to
  swapping.
* **R-O4NP-7.** Author verifier `[B]`: `e_pow_bounds` upper tail is
  `s + term/(1-ratio)` (the first tail term was missing).
* **R-O4NP-8.** Author verifier `[D]`: the `D`-run contiguity check is real
  (the vacuous `or True` is removed); the four pinned counts are updated to
  `59512/59531/260422/260441` and the note's Section 9 counts with them.
* **R-O4NP-9.** The `(I-REG)` row and Section 2: tags `21`, `22` are
  registered by audited notes (R-O4D-1--R-O4D-7, R-O4SL-1--R-O4SL-7), not
  unaudited ones; tag `23` is the only unaudited registration. Dated repair
  note.

## 6. Limits of this audit

I did not Lean-check anything (the note is not Lean-checked). The
probabilistic statements are checked as proofs plus exact finite instances;
the general statements rest on the audited imports at their scopes. The
`RIG` refutation is an exact finite instance at `L = 2000` (the child census
is exact only within the four binary background pairs; it is not a census of
all `RIG` counterexamples). The `10`-mer classification is open, as the note
says. The tag `23` is not part of any merged verifier, and this audit does
not register it. No general lower bound and no milestone completion is
established.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4NP-1-R-O4NP-9 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.
