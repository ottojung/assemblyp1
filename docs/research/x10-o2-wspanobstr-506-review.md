# Independent audit of the O2 `WSpan(E)` boundary note (#506 milestone 2, O2/X8'/E13, exactly epsilon = 1/20)

Status: **independent audit note.** Session 51, 2026-12-23, branch
`research/506-s50-o2wspanobstraudit-20261223`, based on
`origin/research/506-s50-o2wspanobstr-20261223` at
`5e0d26ae0c18838ea063866e6001a0f82994f726` with `origin/optimal-noisy` merged
in (tip `f82ae2ab`; the audited note's own base line records `2be85fcb`).
Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise
rate is considered. No Lean, no manuscript change, no milestone completion.
**O2 stays OPEN; no leaf is upgraded; milestone 2 is not claimed complete.**

This audit was performed from scratch (the auditor did not write the target).
Concrete finite claims were independently recomputed by
[verify_506_x10_o2_wspanobstr_audit.py](verify_506_x10_o2_wspanobstr_audit.py)
(standard library only, no shared code with
[verify_506_x10_o2_wspanobstr.py](verify_506_x10_o2_wspanobstr.py), exact
integer/`Fraction` arithmetic, rigorous `atanh` logarithm brackets, no
randomness beyond the fixed-seed word of the pair construction; `83098`
checks, about `65` s and `50` MB peak). Mathematical claims were checked
against the repaired/audited sources in this worktree:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` section of [m2-gap-map-506.md](m2-gap-map-506.md),
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) /
[x10-o2-llrsuper-506-review.md](x10-o2-llrsuper-506-review.md) (R-O2LS-1..5),
[x10-o2-fullspan-506.md](x10-o2-fullspan-506.md) /
[x10-o2-fullspan-506-review.md](x10-o2-fullspan-506-review.md) (R-O2FS-1..2),
[x10-o2-eval-506.md](x10-o2-eval-506.md) /
[x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) (R-O2EV-1),
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md)
(R1-R4), [r2-full-506.md](r2-full-506.md) /
[r2-full-audit-506.md](r2-full-audit-506.md) (R1-R10) and
[r2-mass-506.md](r2-mass-506.md). Agreement does not promote a claim to a
stronger epistemic class.

## 0. Verdicts

AUDIT-STATUS (this audit, for O2/E13 `WSpan` boundary): **PASS with repairs R-O2WO-1..7** (endpoint-`KL` injectivity, LLR-surrogate variational argument, boundary-lemma taxonomy, obstruction-direction wording, sub-read mean justification, `E13` entry precision, false rolling update; repairs applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | The obstruction/boundary for `WSpan(E)` is correctly proved and explicitly handles the `lse` aggregator and span-`L` windows | **PASS with repairs** (no main theorem false; proof gaps and one false remark repaired) | R-O2WO-1, R-O2WO-2, R-O2WO-5, R-O2WO-7 |
| 2 | No O2 closure; no general lower bound for all `O(nL)` algorithms; no retry of refuted classes at old scope | **PASS** | -- |
| 3 | Proved vs imported-audited vs open distinctions honest; exactly `epsilon = 1/20`; no new axiom/`sorry`/`admit` | **PASS with repairs** | R-O2WO-3, R-O2WO-4, R-O2WO-6 |
| 4 | Verifier: target verifier passes; pinned/non-vacuous checks; independent audit verifier for the concrete finite claims | **PASS** | -- |

No item FAILs. No repair changes a main theorem: R-O2WO-1/R-O2WO-2/R-O2WO-5
add missing justifications for true statements, R-O2WO-3/R-O2WO-4/R-O2WO-6
narrow epistemic labels or fix factual/wording errors, and R-O2WO-7 corrects
a false formula in a remark.

## 1. Item 1: the boundary for `WSpan(E)`, `lse` and span `L`

**Normal form (Theorem 2.1, Corollary 2.2).** Correct. For a symmetric
`Agg` the multiset of its arguments on candidate `S` is the image of
`M_L(S) = Common + P`, i.e. `C(Y)+A(Y)`, and multiset addition is
cancellative, which gives item 2 and (with injectivity of `Agg` on
multisets) the converse. The audit verifier checks the normal form at both
lengths for three factor tables and `sum`/`max`/`min`/`sorted`, the
implication "equal six-multisets implies equal symmetric score", the
multiset identity `A(Y) = B(Y)` for faithful span-`r` factors
(`r in {1,2,5,L-1}` at both lengths, all `r <= L-1` on the small instance,
where the imported fact is `M_r(S) = M_r(T)`), and the arrangement escape
(equal value multisets, position aggregator separates). Corollary 2.2(1)
is exactly the audited collapse re-derived through the six-window
criterion; 2.2(2) is the correct span-`L` statement.

**The `lse` aggregator (Theorem 3.1).** Correct, and this is the feature the
collapse cannot handle. `ell(g,Y) = log q_g(Y)` by definition, the
connector identity is imported audited, `P_v > 0` and `q_T > 0`, so
`ell(S,Y) = ell(T,Y)` iff `R(Y_0,Y_{L-1}) = 0`. `R` has exactly six nonzero
entries (`R(A,A) = -R(A,G) = -R(T,A) = R(T,C) = 196/225`,
`R(C,C) = -R(C,G) = -196/225`), hence ten blind endpoint pairs and six
separating ones; the witness `A v A` has `q_S > q_T` and six-window value
multisets `{1,1,57^2}` vs `{1,57,57}`, the null `G v G` has `q_S = q_T`
exactly and both `{1,1,57}`. The audit verifier recomputes the exact
integer identity `(q_S-q_T) h 60^L = R(60^2) P_v(60^{L-2})` at **all 16**
endpoint pairs at `L = 400` (the target checks the full identity only at
the witness and null and the zero pattern at the 16 pairs) and at the
witness/null at `L = 1000`, and the two value multisets at both lengths.
The conclusion "the collapse fails only because `M_L(S) != M_L(T)`" is
correct: `lse` is symmetric.

**Span-`L` windows (Theorem 3.2).** Correct after the R-O2WO-5 wording
repair. `M_{L-1}(S) = M_{L-1}(T)` does not determine `M_L` (the pair is a
counterexample), the six differing windows are full `L`-windows, the
sub-read blindness argument is the audited r2-open Theorem 3.1 (repaired
R1), and the endpoint member `F(w,Y) = (w_0,w_{L-1},Y_0,Y_{L-1})` is
full-span (`r = L` is needed to see both endpoints), with `O(h)`
preprocessing and `O(1)` per read.

**Boundary lemma (Lemma 3.3).** The three mechanisms (A)/(B)/(C) are each
valid sufficient obstruction shapes, but the lemma's "must be proved" is a
taxonomy, not a proved exhaustion, and its clause "none of them follows
from `M_{L-1}` equality" contradicts (A)'s own line "This holds for span
`<= L-1` (Corollary 2.2(1))". Repaired as R-O2WO-3. Mechanism (B)'s `lse`
half was asserted without proof: §4 covers the endpoint member only. It is
true for the LLR surrogate, by the variational inequality
`KL(f#P||f#Q) >= E_P f - log E_Q e^f` at `f = log(P/Q)`, which gives
`KL(Z#q_S||Z#q_T) >= KL(q_S||q_T) >= 2TV^2`. Repaired as R-O2WO-2.

**No information obstruction (Theorem 4.1).** The conclusion is correct
and it is the right kind of no-go: a class-level information obstruction
must apply to every member, and this explicit member is span-`L`,
evaluable with `O(h)` preprocessing and `O(1)` per read, separates the
pair and clears the threshold by eleven to twelve orders of magnitude. The
endpoint member's score law under `S`/`T` is `f#p_S`/`f#p_T` with
`f = log p_S`; the note identifies its KL with `KL(p_S||p_T)`, which needs
`f` to be injective on the support (data processing gives only `<=`
otherwise). The audit verifier checks exactly that the 16 values of `p_S`
and of `p_T` are pairwise distinct, and rigorously brackets
`KL(p_S||p_T) = 2.954437591... x 10^-5 > 2 TV^2 = 9.485432098... x 10^-6`
(R-O2WO-1). The threshold arithmetic (`N_ub(1200,3) = 9978163200000000`,
`N_ub(3000,3) = 972972000000000000`, `4802/506250000`, escape factors
`> 1.1 x 10^11` and `> 1.7 x 10^12`, forced constant `< 1/10^10`) is
checked exactly; the `Lambda_3` bracket `4133/10^4 < Lambda_3 <
4134/10^4` is proved independently by an `atanh` series with a geometric
tail bound.

**Window-oracle obstruction (Theorem 5.1).** Correct: if fewer than `h`
oracle answers are seen, one unqueried coordinate can be changed without
changing the transcript, and a strictly increasing `Agg` changes value;
randomized exact algorithms are handled by the positive-probability coin
sequence. It is honestly scoped as an oracle-interface statement and not a
word-RAM lower bound. The audit verifier checks at `h = 6` that every query
set of size `< h` is defeated for four strictly increasing aggregators.

**Sub-read boundary (Theorem 5.2).** Correct with the R-O2WO-5 mean
justification. The parenthetical reasons given for `lse` ("`q_S != q_T`")
and for the endpoint member ("`p_S != p_T`") are not by themselves enough:
a statistic can have the same law under two different read laws. The mean
argument repairs it: for candidate `T`,
`E_{q_T} log q_T - E_{q_S} log q_T = KL(q_S||q_T) > 0`, and
`E_{p_T} log p_T - E_{p_S} log p_T = KL(p_S||p_T) > 0`.

**Rolling update (Remark 5.3, §6 item 1).** The displayed formula
`p_{x+1}/p_x = K(g_{x+L},Y_{L-1})/K(g_x,Y_0)` is false (R-O2WO-7): for
`L = 2`, `g = ACGT`, `Y = AC` the truth is
`p_1/p_0 = (K(C,A)K(G,C))/(K(A,A)K(C,C)) = (1/57)^2` while the formula gives
`K(G,C)/K(A,A) = 1/57`. The exact ratio is a product of `L` factors
(equivalently `57^{Delta(x)}`), so an `O(1)` rolling update is not
established; the remark's conclusion (the word-RAM accounting is open)
survives.

## 2. Item 2: no closure, no general lower bound, no retried class

PASS. The note is a boundary note throughout: the §0 table marks "O2
closed" as **NO**, §6 and §7 repeat that no branch, no certificate and no
`O(nL)` package is constructed, and §9 upgrades no leaf. No general lower
bound for `O(nL)` algorithms is claimed: Theorem 5.1 is explicitly an
opaque-oracle statement, Remark 5.3 and the §7 "Not claimed" paragraph
disclaim a word-RAM lower bound, and the sub-read and profile-factorizing
obstructions are class-scoped. No refuted class is retried at the old
scope: the exact-window kind (r2-full, R1-R10), the sub-read interface
(r2-open, R1-R4), the profile-factorizing span-`<= L-1` class
(x10-o2-fullspan, R-O2FS-1..2) and the span-`<= L-1` symmetric collapse
(x10-o2-llrsuper, R-O2LS-1..5) are used only as imported obstructions or
definitions; the new objects (six-window normal form, `lse` identity,
no-information theorem, window-oracle bound) are new. Exactly
`epsilon = 1/20` is used.

## 3. Item 3: epistemic honesty, epsilon, axioms

PASS with repairs. Exactly `epsilon = 1/20` is fixed (`K(a,a) = 19/20`,
`K(a,b) = 1/60`, `k(a,b) = 57/1` over `60`); no other noise rate appears.
The note is a research note with no Lean and no manuscript change (the
packet commit touches only the note and its verifier), and neither file
contains `axiom`, `sorry` or `admit` (checked). `O2` is OPEN in the status
block, §0, §6, §7, §9 and the ledger.

Proved/imported/open distinctions: mostly honest. Imported facts are listed
as imported (pair membership, profile equality, connector law, `TV`,
necessary condition, `(Upoly)`, `X5(2)`, sub-read blindness), finite
computations as finite, and the open list is explicit. The defects are the
taxonomy labelled as a proved lemma (R-O2WO-3), the obstruction-direction
wording of §6 item 3 (R-O2WO-4) and the §9 statement that the gap map has no
`O2`/`E13` entry (R-O2WO-6) -- `E13` exists with label `OPEN` at the note's
own recorded base `2be85fcb` and at the merged tip. The note's own §7
classification of Theorem 3.2(2)/5.2 as proved from audited imports is
correct after R-O2WO-5.

## 4. Item 4: verifiers

**Target verifier.** `python3 docs/research/verify_506_x10_o2_wspanobstr.py`
prints `ALL CHECKS PASSED (86905 checks)` in about `8.2` s, matching the
note's `86905` and "about 8.3 s". It is stdlib-only with exact integer and
`Fraction` arithmetic and no floating point in any assertion. Pinned
constants are checked (the `TV` values `49/22500`, `49/56250`, the `R`
entries `+-196/225`, `||R||_1 = 392/75`, `Lambda_3` bracket, the `N_ub`
values and the `4802/506250000` constant), and the checks are non-vacuous:
the null witness is exactly zero while the witness is positive, the
exhaustive `L = 6, h = 18` instance covers all `4096` reads, and Block H
contains semantic mutations (a one-letter change breaks the `(L-1)`
profile equality, a connector change moves `R` and breaks a margin, the
`S`/`T` swap flips the sign). The `L = 1000` profile sweep is a pinned set
and the note says so. The script has no `--slow` mode and no pinned total
inside the file; the count is reported, not asserted.

**Independent audit verifier.**
[verify_506_x10_o2_wspanobstr_audit.py](verify_506_x10_o2_wspanobstr_audit.py)
(no shared code, written for this audit) passes `83098` checks in about
`65` s at `50` MB peak. It independently checks:

- the pair at both lengths (`h = 3L`, `h-3` common windows, the exact six
  `S`-only/`T`-only windows `CvG, TvC, AvA` / `TvA, CvC, AvG`, profile
  equality, `(L-1)`-profile simplicity, primitivity, `h in R2` as exact
  integers, the distance-2 window pairs);
- the matrix `R` (six signed entries, `||R||_1 = 392/75`, rank-2 minor, zero
  margins, `TV`), the endpoint profiles (`p_S - p_T = R/h`, endpoint `TV`
  equal to the full-read one, full support, 16 distinct values each);
- the exact read identity at all 16 endpoint pairs at `L = 400` and at
  witness/null at `L = 1000`, the blind/separating split, and the
  six-window value multisets;
- the normal form at both lengths and exhaustively on an independent small
  instance (`L = 6`, `h = 18`, `v = TGCA`, all `4096` reads) including the
  injective criterion and the pointwise identity on every read, plus the
  brute-force `TV = 98/675`;
- the threshold arithmetic with a rigorous `Lambda_3` bracket and a
  rigorous `KL(p_S||p_T)` bracket exceeding `2 TV^2`;
- at the small instance, the exact ratio-group identity `P = r Q` (LLR
  sufficiency, the finite content of `KL(Z_S||Z_T) = KL(q_S||q_T)`);
- the window-oracle adversary at `h = 6` for four strictly increasing
  aggregators, and the mutation controls.

## 5. Repairs made

- **R-O2WO-1** (proof gap, Theorem 4.1 item 2 and proof): the per-read
  `KL` of the endpoint-profile member equals `KL(p_S || p_T)` only because
  the score maps `u -> log p_S(u)`, `u -> log p_T(u)` are injective on the
  support; the note now states this and cites the exact finite check (16
  pairwise distinct values each) in the audit verifier. Without it data
  processing gives only `<=`.
- **R-O2WO-2** (proof gap, Lemma 3.3(B)): "fails for `lse`" is narrowed to
  the LLR surrogate `ell(S,Y)-ell(T,Y)`, with the one-line proof
  `KL(f#P||f#Q) >= E_P f - log E_Q e^f` at `f = log(P/Q)`, giving
  `KL(Z#q_S||Z#q_T) >= KL(q_S||q_T) >= 2 TV^2`; §4 covers only the endpoint
  member.
- **R-O2WO-3** (label/wording, Lemma 3.3 and §7): the list (A)/(B)/(C) is
  the taxonomy of certifiable mechanisms, not a proved exhaustion, and the
  false clause "none of them follows from `M_{L-1}` equality" is qualified
  to span `L` (at span `<= L-1`, (A) does follow, Corollary 2.2(1)).
- **R-O2WO-4** (direction, §6 item 3): an information obstruction needs an
  **upper** bound on `KL`, not a lower bound; the sentence now reads that
  the upper bound is unavailable because `KL >= 2 TV^2`.
- **R-O2WO-5** (wording/justification, §3.2(2) and Theorem 5.2): the
  heading is narrowed to "cannot evaluate a span-`L` member that separates
  the pair", and the `lse`/endpoint mean computations
  (`KL(q_S||q_T)`, `KL(p_S||p_T)`) justify the "score law differs"
  hypothesis.
- **R-O2WO-6** (factual precision, §9): `m2-gap-map-506.md` does contain an
  `E13` entry (label `OPEN`); the parenthetical now says it stays `OPEN`
  and is not upgraded.
- **R-O2WO-7** (false formula, Remark 5.3 and §6 item 1): the endpoint-only
  rolling ratio is replaced by the exact `L`-factor ratio
  `[K(g_{x+L},Y_{L-1})/K(g_x,Y_0)] prod_{j=1}^{L-1} K(g_{x+j},Y_{j-1})/K(g_{x+j},Y_j)
  = 57^{Delta(x)}`, so no `O(1)` rolling update is established.

## 6. Remaining scope

This audit does not close O2. After the repairs the note is a correct
boundary: the pair normal form and the `lse`/span-`L` escapes are proved,
the information route is ruled out for the class, and the only evaluation
obstruction is the opaque-window-oracle one. The missing object remains an
explicit full-span non-collapsing soft score with a proved `O(L)`-amortized
evaluator and a separation/coverage lemma at `C N*` on a named `R2_open`
subclass, together with the full P-complete + P-sound + certificate +
`O(nL)` package; or a coverage/realizability obstruction for `WSpan(E)` at
span `L` that does not rely on the information route. `O2`/`E13` stays
OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2WO-1..7 (endpoint-`KL` injectivity, LLR-surrogate variational argument, boundary-lemma taxonomy, obstruction-direction wording, sub-read mean justification, `E13` entry precision, false rolling update; repairs applied on this audit branch); every packet item passes after the repairs, and O2/E13 stays OPEN.**
