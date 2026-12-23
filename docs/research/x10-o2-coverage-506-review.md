# Independent audit of the O2 coverage-obstruction note (#506 milestone 2, O2/X8'/E13, exactly epsilon = 1/20)

Status: **independent audit note.** Session 51, 2026-12-23, branch
`research/506-s50-o2coverageaudit-20261223`, based on
`origin/research/506-s50-o2coverage-20261223` at
`a9dbfbd4d6546a74b668de118338cf62eea9e425` with `origin/optimal-noisy`
(`b19e4b6b`) merged in. Exactly `epsilon = 1/20` symmetric substitution
throughout; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion. **O2 stays OPEN; no leaf is upgraded;
milestone 2 is not claimed complete.**

This audit was performed from scratch (the auditor did not write the
target). Concrete finite claims were independently recomputed by
[verify_506_x10_o2_coverage_audit.py](verify_506_x10_o2_coverage_audit.py)
(standard library only, no shared code with
[verify_506_x10_o2_coverage.py](verify_506_x10_o2_coverage.py), exact
integer/`Fraction` arithmetic, no floating point in any assertion, no
randomness beyond the fixed-seed words; `1607` checks, about `4` s and
`30` MB peak). Mathematical claims were checked against the
repaired/audited sources in this worktree:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` section of [m2-gap-map-506.md](m2-gap-map-506.md),
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) /
[x10-o2-llrsuper-506-review.md](x10-o2-llrsuper-506-review.md)
(R-O2LS-1..5),
[x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) /
[x10-o2-wspanobstr-506-review.md](x10-o2-wspanobstr-506-review.md)
(R-O2WO-1..7), [r2-open-506.md](r2-open-506.md) /
[r2-open-audit-506.md](r2-open-audit-506.md) (R1-R4),
[r2-full-506.md](r2-full-506.md) /
[r2-full-audit-506.md](r2-full-audit-506.md) (R1-R10),
[r2-mass-506.md](r2-mass-506.md) /
[r2-mass-audit-506.md](r2-mass-audit-506.md) and
[composition3-promise-506.md](composition3-promise-506.md) (§1, §3.2).
Agreement does not promote a claim to a stronger epistemic class.

## 0. Verdicts

AUDIT-STATUS (this audit, for O2/E13 coverage boundary): **PASS with repairs R-O2CV-1..4** (a queried-word precision in the transfer lemma, an `n` quantifier, the true-LLR escape proof, one wording; repairs applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | Home class precisely defined, contains two distinct truths with identical observables-law for the given full-span `WSpan` statistic, identical-laws claim correctly proved (no contradiction with `wspanobstr` Theorem 4.1) | **PASS with repairs** | R-O2CV-1 |
| 2 | Coverage obstruction correctly scoped, no overclaim; no O2 closure; no general lower bound for all `O(nL)` algorithms | **PASS with repairs** (the boundary's escape proof was false as delivered) | R-O2CV-2, R-O2CV-3, R-O2CV-4 |
| 3 | Imports at audited scope; exactly `epsilon = 1/20`; no new axiom/`sorry`/`admit` | **PASS** | -- |
| 4 | `O2` remains OPEN; no label/milestone upgrade | **PASS** | -- |
| 5 | Verifier: target verifier passes, pinned/non-vacuous checks; independent audit verifier for the concrete finite claims | **PASS** | -- |

No packet item FAILs. R-O2CV-1 and R-O2CV-2 are precision repairs of true
statements, R-O2CV-3 replaces a false proof step of a true theorem, and
R-O2CV-4 is a wording repair. No main theorem changes.

## 1. Item 1: the home class and the identical-laws mechanism

**The schema.** Definition 2.1 (`Z`-observing branch) restricts what the
whole interface may see: the output is a deterministic function of the
coins and of the adaptive sequence `(C_j, Z(C_j,Y_j))`. Definition 2.2
(`Z`-law blindness up to `B`) requires the per-candidate law identity for
every word `C` with `|C| <= B`. Lemma 2.3 transfers blindness through
adaptive queries and iid reads by induction on the query index, conditioning
on the coins: the next candidate is a function of the past, and the
conditional law of its `Z`-value is the law of `Z(C_{j+1},.)` under the
truth, which Definition 2.2 makes equal. The induction is correct.
**R-O2CV-1:** the lemma's hypothesis only bounded the *output* words, while
the proof uses Definition 2.2 at the *queried* candidates; the hypothesis is
now "every queried or output word of length at most `B`". This is a
statement precision, not a change of the conclusion.

**Theorem 2.4 (coverage obstruction).** The proof is correct. Item 1 uses
only `(P-complete)` at both truths: `D(E_1) + D(E_2) >= 2 - 2^{1-u} > 1` for
`u >= 2` contradicts `E_1 cap E_2 = empty`. Item 2 uses `(P-complete)` at
one truth and `(P-sound)` at the other, exactly as the audited sub-read
obstruction of [r2-open-506.md](r2-open-506.md) Theorem 3.2. One observation
supports the definition of `E_i`: by Definition V every returned pair is
`VERIFY_u`-verified, so "the output is a rotation of `g_i`" and "the output
is a verified certificate for a rotation of `g_i`" are the same event, and
`D(E_i)` is a probability of the common output law of Lemma 2.3. Without that
equivalence the acceptance bit would be raw-read dependent and the two
error bounds would live on different read laws. **R-O2CV-2:** the theorem
now fixes `u >= 3` and `n >= max(N_q(B,L,u), C_0 N*(B,L,2^-u))` (the
conditions of Definition P are `n`-indexed; the arithmetic itself only
needs `u >= 2`).

**The three mechanisms.** Theorem 3.1 (read-symmetry blindness) is the
pushforward identity `law(Z(C,Y') : Y' ~ q_{rho g}) = law(Z(C,rho Y) : Y ~ q_g)`
with `Z(C,rho Y) = Z(C,Y)`. Lemma 3.1 (reversal) is correct:
`prod_i K((rev g)_{x+i}, (rev y)_i) = prod_j K(g_{h-L-x+j}, y_j)` and
`x -> h-L-x` is a bijection of `Z_h`. Lemma 3.2 (letter permutation) is
correct because `K` depends only on equality. Theorem 3.2 (sub-read
mechanism) is the imported per-read blindness of
[r2-open-506.md](r2-open-506.md) Lemma 3.1 at `k0 = L-1` for one interval of
extent `<= L-1`, applied to a fixed function `Z_0(C,.)`. Theorem 3.3
(deterministic mechanism) is trivial.

**The instances.** `Z_eq` is read-independent; `Z_mix` has read dependence
on `Y_1..Y_{L-1}` (extent `L-1`) and `Z_mix(S,Y) = Z_mix(T,Y)` pointwise
because `E(S) = E(T)`; `Z_or(C, rev Y) = Z_or(C,Y)` term by term; `Z_pat` is
invariant under letter permutations of the read. The four members are
full-span `WSpan` members and the pairs are distinct rotation classes
(`M_L(S) != M_L(T)`; `rev S` and `pi S` are not rotations of `S`, exact
checks). The independent verifier recomputes the finite instances, and at
an exhaustive small instance (`L = 5`, `h = 15`, `v = TGC`, all `1024`
reads) it checks directly that every joint letter law on any position set
inside an interval of extent `<= L-1` is the same under `S` and `T`, and
that the `Z_or`/`Z_mix` per-candidate laws coincide.

**No contradiction with `wspanobstr` Theorem 4.1.** The audited
no-information theorem is existential over `WSpan` members: one explicit
span-`L`, `O(L)`-evaluable member has per-read `KL >= 2 TV^2` between `S`
and `T`. The coverage note is a universal statement about rules observing a
*fixed* member, and for `Z_eq` that member has law a point mass under both
truths. Different members, no contradiction; the note says so in §6.

## 2. Item 2: scope of the obstruction and the boundary

**Scope.** The obstruction is stated for `Z`-observing interfaces only, an
interface restriction in the same sense as the sub-read class; the note
proves no lower bound for general `O(nL)` algorithms and constructs no
branch, certificate or `O(nL)` package. §0 marks "O2 closed" as **NO**, §7
"Not claimed" repeats it, and the ledger recommends the full
`(P-complete)` + `(P-sound)` + certificate + `O(nL)` package before any
upgrade. It retries no refuted class at an old scope: the sub-read
interface, the profile-factorizing span-`<= L-1` class and the symmetric
collapse are imported as audited boundaries, not revived.

**The escapes (Theorem 5.2).** Items 1 and 3 are correct: `Z_rd(C,Y) = Y`
has the read law itself under each truth, and `Z_eq` is never separating.
**R-O2CV-3:** item 2 (the true LLR) was false as delivered. The note wrote
that at `C = g1` the means `-H(q_{g1})` and `-H(q_{g2}) - KL(q_{g2}||q_{g1})`
"differ by `KL(q_{g1}||q_{g2}) > 0`". The two displayed means are correct,
but their difference is `H(q_{g2}) - H(q_{g1}) + KL(q_{g2}||q_{g1})`, which is
not `KL(q_{g1}||q_{g2})` in general and can vanish: for `q1` uniform and
`q2 = (1/4,3/4)` the law of `log q1` is the point mass `log(1/2)` under both
truths, so the means coincide while `KL(q1||q2) > 0` (the audit verifier
checks the exact cross values `exp(2 E_{q1} log q2) = 3/16` and
`exp(2 E_{q2} log q1) = 1/4`, which differ). The conclusion is true and is now
proved by a two-candidate argument: if both `C = g1` and `C = g2` were blind,
equal means would force `KL(q_{g1}||q_{g2}) = -KL(q_{g2}||q_{g1})`, impossible
since both are `>= 0` and the first is `> 0`. The theorem also now fixes the
`B >= max(|g1|,|g2|)` at which separation is read.

**Wording.** **R-O2CV-4:** §6 item 2 called the cross-truth law identity
"stronger than candidate-index blindness". The two are not comparable
(one is across truths at a fixed candidate, the other across candidates at a
fixed read); the sentence now says exactly that. No mathematical claim is
touched.

**Corollary 5.3.** "No class-level coverage obstruction" is correct for its
stated reading: `Z_rd` escapes every pair and `Z_eq` is blind at every pair,
so no pair blinds all full-span members. The note is honest about the
strength: this is a member-level boundary, not an obstruction of
`WSpan(E)` as a class.

## 3. Item 3: imports, epsilon, axioms

Every import is used at its repaired/audited scope: `C_506`, `q_S`, `N*`,
Definitions V/P ([composition3-promise-506.md](composition3-promise-506.md),
audited); the pair membership and `(L-1)`-profile equality
([r2-mass-506.md](r2-mass-506.md) Theorem 4.2 +
[r2-open-506.md](r2-open-506.md) Theorem 2.1, audited); the six differing
windows and the connector matrix ([r2-full-506.md](r2-full-506.md)
Theorem 2.1, audited PASS with the prose repair R9, statement true); the
sub-read blindness ([r2-open-506.md](r2-open-506.md) Lemma 3.1, repaired,
audited); the `WSpan` definitions
([x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) Definition 2.1/2.3,
audited R-O2LS-1..5). Exactly `epsilon = 1/20` is used
(`K(a,a) = 19/20`, `K(a,b) = 1/60`) and no other noise rate appears. The
packet commit touches only the note and its verifier; neither file contains
`axiom`, `sorry` or `admit`, and no Lean file is changed.

## 4. Item 4: O2 OPEN

`O2` is **OPEN** in the status block, §0, §6, §7, §9 and the ledger; the
`E13` entry stays `OPEN`; the note adds no NOTE line and no gap-map entry
and proposes no label change. The audit adds an `AUDIT-STATUS` paragraph to
the `O2` section of [m2-gap-map-506.md](m2-gap-map-506.md) without touching
the `E13` label or any other label.

## 5. Item 5: verifiers

**Target verifier.** `python3 docs/research/verify_506_x10_o2_coverage.py`
prints `TOTAL CHECKS: 187` and `ALL CHECKS PASSED` in about `0.9` s at
`30` MB peak, matching the note's `187` and "about `1` s". It is stdlib-only
with exact integer/`Fraction` arithmetic. The total is pinned inside the
script (`PINNED = 187`), so a content change fails the pin. Pinned constants
are checked (`TV = 49/22500` and `49/56250`, the six `R` entries, the `E`
counts `260/780`, `Lambda`-free two-point arithmetic), and the checks are
non-vacuous: the exhaustive `L = 6`, `h = 18`, `v = AGTC` instance covers
all `4096` reads and reproduces `TV = 98/675 = ||R||_1/(2h)`, and Block E
contains semantic mutations (a one-letter change of `v` breaks the
`(L-1)`-profile equality, the `S`/`T` swap flips `R`, an injective factor
table separates). Block B's first "read" is a genome-length word, which is
harmless because `Z_eq` ignores the read, and Block D's `eq`-table checks
are conditioned on equal six-multisets; neither affects an assertion.

**Independent audit verifier.**
[verify_506_x10_o2_coverage_audit.py](verify_506_x10_o2_coverage_audit.py)
(no shared code, written for this audit) prints `TOTAL CHECKS: 1607` and
`ALL AUDIT CHECKS PASSED` in about `4` s at `30` MB peak. It independently
checks:

- Block A, at `L = 400` and `L = 1000`: lengths, `h-3` common windows, the
  six differing windows with middle `v` and endpoint pairs `CG, TC, AA` /
  `TA, CC, AG`, `(L-1)`-profile equality, distinct `L`-spectra,
  `E(S) = E(T) = 260/780`, the `F_eq` six-multisets, the integer matrix
  `3600 R` (six entries `+-3136`), `||R||_1 = 392/75`, zero margins,
  rank `2`, the pinned `TV`, and the pointwise connector decomposition
  `W_S(y) - W_T(y) = 3600 R(y_0,y_{L-1}) 57^{#matches}` at length-`L`
  witness, second-endpoint, null, random and mutated reads (the witness is
  nonzero and the null endpoint is exactly zero);
- Block B, an independent exhaustive instance (`L = 5`, `h = 15`,
  `v = TGC`, all `1024` reads): normalisation, reversal and
  letter-permutation identities, `M_4` equality / `M_5` difference,
  direct sub-read blindness over every position set in every interval of
  extent `<= L-1`, the `Z_or` and `Z_mix` per-candidate law identities, the
  endpoint-profile and exact-hit non-vacuity, the point-mass dichotomy,
  the pointwise `Z_mix` identity, the connector decomposition on every read
  and `TV = ||R||_1/(2h)` by brute force;
- Block C: `F_eq` is not a function of the `(L-1)`-prefix, `F_or` reads
  every window position, and the window sum of `F_eq` is `E(C)` at both
  truths of the pair;
- Block D: at the small instance at least one of `C = S`, `C = T` separates
  the true LLR, and the exact counterexample to the target's mean identity;
- Block E: mutations and supporting membership facts (`h < K` as exact
  integers, `dmin <= 2` from the connector pairs, simple `(L-1)`-profile,
  primitivity, the reversal of the `L`-spectrum, `rev S`/`pi S` not
  rotations);
- Block F: the coverage arithmetic `2^{1-u} < 1` and `2(1-2^{-u}) > 1`.

Mutation runs of the audit verifier were used to confirm it is not vacuous
(a changed `TV` pin and a perturbed weight table are caught); they are not
part of the committed script.

## 6. Repairs made

- **R-O2CV-1** (statement precision, Lemma 2.3): the hypothesis now bounds
  every queried word as well as the output, matching the use of
  Definition 2.2 in the induction.
- **R-O2CV-2** (statement precision, Theorem 2.4): the theorem fixes
  `u >= 3` and `n >= max(N_q(B,L,u), C_0 N*(B,L,2^-u))`; the `E_i` are the
  output-word events, which coincide with the verified-certificate events
  by Definition V.
- **R-O2CV-3** (false proof step, true conclusion, Theorem 5.2(2)): the
  claimed mean difference `KL(q_{g1}||q_{g2})` is wrong and can vanish; the
  proof is replaced by the two-candidate sign argument, and `B` is fixed.
- **R-O2CV-4** (wording, §6 item 2): "stronger than candidate-index
  blindness" is replaced by "a different, distribution-level statement ...
  not a strengthening".

## 7. Remaining scope

This audit does not close O2. The note is a correct boundary after the
repairs: `Z`-observing rules are obstructed exactly when the home class is
not `Z`-separating, and explicit full-span members are obstructed on
explicit `R2_open` pairs while the raw read and the true LLR escape. What
remains is the positive object: an `O(L)`-amortized evaluator for a
separating `WSpan` member on a named `R2_open` subclass with a
`(P-complete)`/`(P-sound)` branch, a certificate and the `O(nL)` package;
or a coverage/realizability obstruction for `WSpan(E)` at span `L` that is
not the ruled-out information route. `O2`/`E13` stays OPEN.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2CV-1..4 (a queried-word precision in the transfer lemma, an `n` quantifier, the true-LLR escape proof, one wording; repairs applied on this audit branch); every packet item passes after the repairs, and O2/E13 stays OPEN.**
