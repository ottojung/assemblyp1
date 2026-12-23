# Independent audit of the O2 `WSpan` superclass / collapse-boundary note (#506 milestone 2, E13, X8', exactly epsilon = 1/20)

Status: **independent audit note.** Session 50, 2026-12-23, branch
`research/506-s50-o2llrsuperaudit-20261223`, based on
`origin/research/506-s50-o2llrsuper-20261223` at
`24b1d5a8978ea7a4b20297d227a007e2446bfe44` with `origin/optimal-noisy` merged
in. Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise
rate is considered. No Lean, no manuscript change, no milestone completion.
**O2 stays OPEN; no leaf is upgraded; milestone 2 is not claimed complete.**

This audit was performed from scratch (the auditor did not write the target).
Concrete finite claims were independently recomputed by
[verify_506_x10_o2_llrsuper_audit.py](verify_506_x10_o2_llrsuper_audit.py)
(standard library only, no shared code with
[verify_506_x10_o2_llrsuper.py](verify_506_x10_o2_llrsuper.py),
integer-scaled exact arithmetic over the common denominator `60^L`, no
floating point, no randomness beyond the fixed-seed word; `1628` checks,
about `2.4` s and `24` MB peak). Mathematical claims were checked against the
repaired/audited sources in this worktree:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock),
[x10-o2-fullspan-506.md](x10-o2-fullspan-506.md) /
[x10-o2-fullspan-506-review.md](x10-o2-fullspan-506-review.md)
(R-O2FS-1/R-O2FS-2),
[x10-o2-eval-506.md](x10-o2-eval-506.md) /
[x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) (R-O2EV-1),
[x10-o2-cert-506.md](x10-o2-cert-506.md) /
[x10-o2-cert-506-review.md](x10-o2-cert-506-review.md) (R-O2CT-1),
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md),
[r2-mass-506.md](r2-mass-506.md) / [r2-mass-audit-506.md](r2-mass-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (§1.1, §1.2,
§3.2, §4 `X5(2)`), [psound-wide-506.md](psound-wide-506.md) §4.1 (`(Upoly)`)
and [m2-gap-map-506.md](m2-gap-map-506.md). Agreement does not promote a
claim to a stronger epistemic class.

## 0. Verdicts

AUDIT-STATUS (this audit, for O2 / E13 boundary of the `WSpan` superclass): **PASS with repairs R-O2LS-1..5** (span indexing, one false affine clause narrowed, inclusion precision, verifier labels, yardstick justification; repairs applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | Superclass precisely defined, provably containing the previously ruled-out class and the true full LLR (inclusions explicit and correct) | **PASS with repairs** | R-O2LS-3 |
| 2 | Obstruction/boundary correctly proved for the stated superclass; the claim that the collapse cannot handle `WSpan(E)` (`lse` aggregator, span-`L` windows) is correctly justified | **PASS with repairs** (clause (3) FAILs as delivered) | R-O2LS-1, R-O2LS-2 |
| 3 | No general lower bound for all `O(nL)` algorithms; no O2 closure; no retry of refuted classes at the old scope | **PASS** | -- |
| 4 | O2 remains OPEN; exactly `epsilon = 1/20`; no new axiom/`sorry`/`admit` | **PASS** | -- |
| 5 | Verifier: target verifier passes; pinned/non-vacuous checks; independent audit verifier checks the concrete finite claims | **PASS with repairs** | R-O2LS-4 |

No packet item FAILs after the repairs. In item 2, Theorem 3.1(3) is false as
delivered and is narrowed by R-O2LS-2; the span labels are corrected by
R-O2LS-1.

## 1. Item 1: the superclass and the inclusions

**Definition.** Definition 2.1 fixes a window-local factor
`s_x = F_local(g[x..x+L), Y)` and an arbitrary fixed aggregator `Agg` of the
cyclic sequence; Definition 2.3 names `WSpan(E)` over the explicit pair
family and `WSpan_full(E)` as its span-`L` sub-class. This is precise enough to
state inclusions and obstructions. One reading caveat: "soft" is not a
restriction of the class -- `F_local` is allowed to be any fixed function,
including exact-match indicators -- so `WSpan` also contains hard-hit members.
That is consistent with its role as a superclass, but the word should not be
read as a constraint.

**Theorem 2.6 (window-sum / overlap inclusions).** The term-by-term check for
the `W_{phi,Op}` class is correct (`phi` a position score, `b` a boundary
term, `Op` the aggregator), and the multiplicity-aware overlap identity
`sum_x F_local = sum_j N_k(g)(Y[j..j+k])` is correct by the marginal tower
(r2-mass Lemma 2.3, audited).

**R-O2LS-3 (inclusion precision).** Two statements were contrary to
Definition 2.1: (i) "the support version `F_k` is not literally a `WSpan`
member (it reads the global profile `M_k(g)`)"; (ii) the profile-factorizing
class of x10-o2-fullspan Def 2.4 "is *not* a sub-chain of these". Since `Agg`
is an arbitrary fixed aggregator, the identity factor
`s_x = (Y, g[x..x+L))` together with a symmetric aggregator that reads
`(M_k(g), Y)` off the window multiset is a `WSpan` member, for every `k <= L`.
So the support overlap score and every profile-factorizing score are in
`WSpan(E)`. The repaired Theorem 2.6/proof states this explicitly; the
strict-containment claim (needed because the note says `WSpan` "strictly
contains" the ruled-out class) now has both halves: the inclusion above and
the strictness `ell in WSpan \ Pf` (Theorem 2.7 plus imported `M_{L-1}`
blindness). No mathematical claim is strengthened; an incorrect exclusion is
removed.

**Theorem 2.7 (true LLR).** `ell` is a `WSpan` member (`lse`, full span), and
it is information-bearing on the pair because `q_S != q_T` at both lengths
(`TV = 49/22500` at `L = 400`, `49/56250` at `L = 1000`), so
`ell(S,Y) - ell(T,Y) = log(q_S/q_T)` is nonzero for some read. Correct.

**Family membership (imported, supporting checks).** `S_L, T_L in C_506 cap
R2_open` is imported audited (r2-mass Thm 4.2 + r2-open Thm 2.1 at `L = 400`;
the second instance of r2-full Thm 4.1 at `L = 1000`, whose `L=1000`
membership checks the r2-full audit rechecks). The audit verifier independently
checks supporting facts at both lengths: `h = 3L`; `h >= 6L/5`; `h < K` as the
exact integer inequality `h^2 3136^L < L^2 3307^L`; `dmin <= 2` (the windows at
`0` and `L` differ in exactly the two connector letters -- at `L = 1000` this
is below both tier thresholds `29L/100 - 1 = 289` and `2L/5 - 1 = 399`, so
`W_band` and `H_gamma3` are excluded); primitivity; and a simple
`(L-1)`-profile (each `(L-1)`-mer once), which makes the de Bruijn graph a
single cycle and hence the own-length `L`-spectrum fibre a singleton
(`C_506`). These are supporting checks, not a re-audit of the imported
membership theorem.

## 2. Item 2: the obstruction, its boundary, and `WSpan(E)`

**Symmetric aggregation (Theorem 3.1(2)).** The multiset argument is correct:
as `x` ranges over `Z_h` the window multiset is `M_r(g)`, the value multiset is
its image, and a symmetric aggregator depends only on that. On the pair
`M_k(S) = M_k(T)` for every `k <= L-1` (imported audited), so every symmetric
member of span `<= L-1` is candidate-index blind: identical score on both
candidates for every read sample, hence zero separation information.

**R-O2LS-1 (span indexing).** `g[x..x+r)` is an `r`-mer (Definition 2.1 says
positions `x..x+r-1`), so the relevant multiset is `M_r`, not `M_{r+1}`, and
the collapse covers `r <= L-1`, not `r <= L-2`. The theorem was true as stated
because `M_{r+1}` equality implies `M_r` equality (marginal tower), but the
labels were wrong, and the sharpness statement of Theorem 4.1(3) was wrong:
at span `L-1` the hypothesis `M_{L-1}(S) = M_{L-1}(T)` still holds and every
symmetric member is still blind. The audit verifier checks the truncated
span-`(L-1)` product sum is equal for `S` and `T` at both lengths (so the
span-`(L-1)` `lse` member is blind), while the span-`L` member separates at
the witness. The repair extends the obstruction to span `L-1`; it does not
weaken any conclusion.

**R-O2LS-2 (Theorem 3.1(3) is false as stated).** Clause (3) claimed blindness
for affine weights `a_x` "a function of `x` only through `g[x..x+L-1)`",
"in particular uniform". This is false for weights that depend on the full
window, and also for fixed non-uniform weights. Explicit counterexample
(checked in the audit verifier): `S = AAAACCCC`, `T = AACCAACC` have
`M_1(S) = M_1(T)`; with `s_x = 1[g_x = A]` and `a_x = 1[g[x..x+3) = AAA]` the
weighted sums are `2` and `0`, and with the fixed weight `a_4 = 1` (others
`0`) they are `0` and `1`. The proof step "the coefficient of the entry at `x`
is a function of the window at `x`, hence of that entry" is invalid: an
`L`-window is not determined by its `r`-mer when `r <= L-1`. Repaired clause:
weights must be functions of the `r`-mer only (in particular uniform). The
same repair is propagated to Theorem 3.2 ("entry-dependent" instead of
"window-function") and to the boundary lemma. The note's own Theorem
4.1(1)/Block D1 (position weighting separates) is a second witness that the
original clause could not be right.

**Does the collapse handle `WSpan(E)`? No, and the justification is correct.**
At span `L` the hypothesis `M_L(S) = M_L(T)` fails (three `S`-only and three
`T`-only windows, both lengths), so the multiset reduction has no input;
`lse` is symmetric (clause (2) would apply if the multiset matched) but at
span `L` it does not, and the true LLR separates the pair. Position-dependent
aggregators escape even at span `L-1` (Theorem 4.1(1): the `(L-1)`-mer at
`x_0 = L-1` differs between `S` and `T`). One scope remark: the note's Block
D3 also exhibits a full-span symmetric `WSpan` member (the endpoint-pair
score) with `O(1)` per-read evaluation after `O(h)` preprocessing that
separates the pair; the note's escape discussion is specifically about the
true LLR, and the missing object is the branch/coverage at `C N*`, not
separation alone. The note states this, but the §0 row "Does it reach the
true LLR" should be read narrowly.

## 3. Item 3: no general lower bound, no O2 closure, no retried refuted class

The note is explicit that it proves no general lower bound for `O(nL)`
algorithms and no O2 closure: the §0 table marks "O2 closed" as **NO**, §6
"Not claimed" repeats it, and the ledger recommends the full
P-complete + P-sound + certificate + O(nL) package before any upgrade. The
obstructions are class-scoped (a named sub-family of a superclass). It retries
no refuted class at the old scope: the exact-window kind is imported as an
obstruction (its constant is reproduced, not proposed as a solution); the
pair is used as a known witness; the sub-read interface of r2-open is not
revived; the affine/symmetric collapse is a new class. Exactly
`epsilon = 1/20` is used throughout (`K(a,a) = 19/20`, `K(a,b) = 1/60`) and
no other noise rate is considered.

## 4. Item 4: O2 OPEN, epsilon fixed, no new axiom

`O2` is OPEN everywhere in the note (§0, §6, §9, §10, ledger) and no NOTE line
or gap-map entry is added by the note (the target commit touches only the note
and its verifier; the gap map on the branch differs from `optimal-noisy` only
by the merged upstream content). Exactly `epsilon = 1/20` is fixed. No Lean
file, no manuscript file and no `axiom`/`sorry`/`admit` occurs in either
target file (checked); the three `r2-*` notes and the `x10-o2-*` notes it cites
are present in this worktree, and `scripts/check-research-docs.py` passes.

## 5. Item 5: verifier

**Target verifier.** `python3 docs/research/verify_506_x10_o2_llrsuper.py`
passes: `ALL CHECKS PASSED (57958 checks)`, `3m08s`, matching the note's count
and "about three minutes". It is stdlib-only with exact `Fraction`
arithmetic; the `L = 1000` block word is the same fixed-seed deterministic word
as r2-full (`random.Random(506).choices("ACGT", k = 998)`, identical to
`verify_506_r2_full.py`). Pinned/non-vacuous checks are present: the null
witness `G v G` gives exactly zero (so the witness separation is not vacuous),
the exhaustive `L = 6, h = 18` instance checks the pointwise decomposition on
all `4096` reads and `TV = 98/675`, and Blocks F1/F2/F6 are semantic mutations
that break the profiles/`R` when the data is changed. The `L = 1000` profile
sweep is a pinned set (honest, and the note says so). Two cosmetic remarks: the
placeholder loop and the identical `if/else` in Block B are dead code, and C4
is a trivial closure check; neither affects an assertion.

**R-O2LS-4 (verifier labels).** `window_score` reads the full `L`-window (the
`phi` loop runs over `range(ell)`), so it is a span-`L` member, not a span-`r`
factor: the C1 collapse checks instantiate a profile-sum family (a valid blind
family, but not Theorem 3.1's hypothesis) and D1's weighted escape witnesses a
span-`L` factor. The misleading comments are corrected; the faithful span-`r`
instances are checked in the audit verifier below. No check was added, removed
or changed.

**Independent audit verifier.**
[verify_506_x10_o2_llrsuper_audit.py](verify_506_x10_o2_llrsuper_audit.py)
(no code reuse, integer-scaled exact arithmetic) passes
`ALL CHECKS PASSED (1628 checks)` in `2.4` s at `23.6` MB peak. It
independently checks:

- the family support facts of §1 (length, `h < K`, `dmin <= 2`,
  simple `(L-1)`-profile, primitivity), the full `k`-sweep at `L = 400` and a
  pinned set at `L = 1000`, and the 3/3 window structure;
- the connector matrix `R`: six nonzero entries `+-196/225`
  (`+-3136/3600`), `||R||_1 = 392/75`, rank `2`, zero row/column sums,
  `TV = 49/22500` and `49/56250`;
- the read-law decomposition `N_S - N_T = r_int * 57^(L-2)` at the witness,
  the exact null witness, the endpoint identity `C_S - C_T = r_int`
  (kernel-weighted), equal single-position marginals, and an exhaustive
  `L = 5, h = 15` instance (`v = GCA`, all `1024` reads) with the pointwise
  decomposition and `TV = ||R||_1/(2h)`;
- the collapse for **faithful** span-`r` factors (r letters) for
  `r in {1,2,5,10,L-1}` at both lengths and all `r <= L-1` on the small
  instance, for symmetric `sum`/`max` and entry-dependent affine weights;
  the span-`(L-1)` blindness and span-`L` escape; position weighting at
  span `L-2` and `L-1`; and the R-O2LS-2 counterexample;
- the threshold arithmetic: `Lambda_3 in (4133/10^4, 4134/10^4)` and
  `ln 2` brackets proved with rigorous `exp` Taylor bounds (a different method
  from the target's `atanh` series), `N_ub(1200,3) = 9978163200000000`,
  `N_ub(3000,3) = 972972000000000000`, Pinsker escape ratios
  `> 1.1 x 10^11` and `> 1.7 x 10^12`, exact-window forced constant
  `> 6.7 x 10^6` at `L = 1000` and `< 1/1000` at `L = 400`, the `X5(2)`
  yardstick at `L = 400` (`2.96... x 10^5`) and at `L = 1000`
  (`4.63... x 10^6 > 880000`), the two-point sufficiency bounds
  (`880000` at `L = 400`, `5.5 x 10^6` at `L = 1000`) and the naive `h`-fold
  cost identity;
- mutation controls: a changed letter breaks the profile equality, a changed
  connector leaves row sums zero but breaks a column sum and `||R||_1`, and
  the null witness is non-vacuous.

**R-O2LS-5 (yardstick justification).** §5 said "`880000` is provably not
sufficient" at `L = 1000`, justified only by `880000 * TV^2/2 < 3 ln 2`; that
inequality only shows the Bhattacharyya sufficient bound does not certify
`880000`. The claim is true for a different reason: `X5(2)` at
`B = h = 3000 > L = 1000` gives `N* >= 3000^4 * 3/(52500 * 1000) =
4.63... x 10^6 > 880000`. The sentence is repaired to say exactly this (and the
audit verifier checks both the failed sufficient bound and the `X5(2)`
lower bound).

## 6. Repairs made

- **R-O2LS-1** (span indexing, extends the obstruction): in
  [x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) Theorem 3.1, Theorem 3.2,
  Theorem 4.1(3), the boundary lemma, the §0 table and the ledger, the
  `(r+1)`-mer/`M_{r+1}` labels are replaced by the `r`-mer/`M_r` (Definition
  2.1's convention), the range is `r <= L-1`, and the symmetric boundary is
  stated at span `L-1` (blind) / span `L` (escape).
- **R-O2LS-2** (narrowing, no strengthening): Theorem 3.1(3) is restricted to
  entry-dependent (in particular uniform) affine weights, with the explicit
  counterexample recorded in the statement and proved in the audit verifier;
  Theorem 3.2 and the boundary lemma are aligned.
- **R-O2LS-3** (inclusion precision): Theorem 2.6 and the inclusion-picture
  paragraph now prove that every function of `(M_k(g), Y)`, `k <= L`
  (including the support overlap score and the profile-factorizing class), is
  a `WSpan` member, and the incorrect "not literally"/"not a sub-chain"
  statements are removed. No mathematical claim is strengthened.
- **R-O2LS-4** (verifier labels): comment-only correction in
  [verify_506_x10_o2_llrsuper.py](verify_506_x10_o2_llrsuper.py) to say what
  `window_score` actually spans (`L`); the faithful span-`r` checks live in
  [verify_506_x10_o2_llrsuper_audit.py](verify_506_x10_o2_llrsuper_audit.py).
  The check count is unchanged.
- **R-O2LS-5** (yardstick justification): §5's `L = 1000` sentence now derives
  the insufficiency of `880000` reads from `X5(2)` instead of from the failed
  Bhattacharyya bound.

## 7. Remaining scope

This audit does not close O2. After R-O2LS-1 the collapse obstruction covers
every symmetric (or entry-dependent-affine) `WSpan` member of span `<= L-1`
on the explicit pair, and the escape at span `L` is exactly the `lse` window
structure of the true LLR. The missing object remains an explicit full-span
non-collapsing soft score with a proved `O(L)`-amortized evaluator and a
separation/coverage lemma at `C N*` on a named `R2_open` subclass, together
with the full P-complete + P-sound + certificate + O(nL) package; or a
realizability obstruction for `WSpan(E)` at span `L` that explains how it
handles the `lse` aggregator, since the collapse argument provably cannot.
O2/E13 stays OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2LS-1..5 (span indexing, one false affine clause narrowed, inclusion precision, verifier labels, yardstick justification; repairs applied on this audit branch); every packet item passes after the repairs, and O2/E13 stays OPEN.**
