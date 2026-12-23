# O2 qeval audit: exact `O(L)` homopolymer evaluator and the `C N*` separation boundary (#506, O2/E13, exactly `epsilon = 1/20`)

Status: **independent audit of the O2 qeval packet.** It audits
[x10-o2-qeval-506.md](x10-o2-qeval-506.md) and
[verify_506_x10_o2_qeval.py](verify_506_x10_o2_qeval.py) (packet commit
`b1810d89`, branch `research/506-s50-o2qeval-20261223`, audited at its merged
tip `99f0e874` after `origin/optimal-noisy`). Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered, no Lean
or manuscript file is touched, and no gap-map label is changed: `O2`/`E13`
stays **OPEN**. Repairs `R-O2QE-1..7` are applied on this audit branch.

The note was read against its statements, and the statements were re-derived
from the definition `q_S(y) = (1/h) sum_r prod_i K(S_{r+i},y_i)`; every finite
value was recomputed with independent code
([verify_506_x10_o2_qeval_audit.py](verify_506_x10_o2_qeval_audit.py), `101`
exact checks, no shared code with the packet verifier, standard library only).
Agreement among notes does not promote a claim to a stronger epistemic class;
the imported audited facts are used only in their repaired forms
([r2-open-506.md](r2-open-506.md) R1-R4,
[r2-mass-506.md](r2-mass-506.md) with its audit,
[x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) R-O2WO-1..7,
[x10-o2-coverage-506.md](x10-o2-coverage-506.md) R-O2CV-1..4,
[composition3-promise-506.md](composition3-promise-506.md) Definitions V/P).

## 0. Verdicts

AUDIT-STATUS (this audit, for `E13`/`O2` qeval): <<AUDIT-STATUS (2026-12-23, O2 qeval audit). Independent audit [x10-o2-qeval-506-review.md](x10-o2-qeval-506-review.md) §0. Verdicts (verifier written for the audit, [verify_506_x10_o2_qeval_audit.py](verify_506_x10_o2_qeval_audit.py), `101` exact integer/Fraction checks, no shared code with the packet verifier, about `38` s and `73` MB peak): Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2QE-1..7 (applied on this audit branch); the `H_A` evaluator, full separation and the uniform `C <= 1.23 x 10^8` chain hold, coverage `(P-sound)` is not proved, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.>>

| Item | Verdict | Repairs |
|---|---|---|
| 1. `O(L)`-amortized exact (or certified bounded-precision) evaluator for `q_g(Y)`: amortization, preprocessing, per-read cost, total `O(nL)` | **PASS with repairs** (the `H_A` theorem is exact with the right cost; the periodic extension needed a hypothesis) | R-O2QE-2, R-O2QE-6, R-O2QE-7 |
| 2. Separation/coverage lemma at `C N*` for the named `R2_open` subclass (Definition P/V), or an honest boundary | **PASS with repairs** (coverage is honestly not claimed; the injectivity proof and one pinned constant were not correct) | R-O2QE-1, R-O2QE-3, R-O2QE-4, R-O2QE-5 |
| 3. No `O2` closure without the full `(P-complete)` + `(P-sound)` + certificate + `O(nL)` package; no general lower bound overclaimed | **PASS** | -- |
| 4. Exactly `epsilon = 1/20`; no numpy; no new axiom/sorry/admit | **PASS** (no Lean file is touched) | -- |
| 5. Packet verifier runs, pinned and non-vacuous; independent audit verifier supplied | **PASS with repairs** (the verifier passed while one pinned value was wrong) | R-O2QE-3 |

No item is FAIL after the repairs. As delivered, item 2's Theorem 2.2(3) is
false as a general statement, and item 5's `L = 400` chi-square is off by a
factor `h'`; both are repaired, and the second is the only wrong *pinned*
number.

## 1. Item 1: the evaluator and the amortization

**Theorem 3.2 (`H_A`, `p = 1`) is correct.** For `g = A^{h-1}C` the spectrum
is `(h-L) A^L` plus the `L` words `A^{L-1-k} C A^k` (Lemma 3.1), and
`P_{A^{L-1-k}CA^k}(Y) = P_{A^L}(Y) K(C,Y_k)/K(A,Y_k)`, the ratio being `57`,
`1/57`, `1` for `Y_k = C`, `A`, else. Hence
`q_g(Y) = (1/h) (19/20)^{n_A} (1/60)^{L-n_A} [(h-L) + n_A/57 + 57 n_C + n_G + n_T]`.
My verifier checks this exhaustively against the definition at
`(L,h) = (2,4), (3,4), (4,7), (5,7), (2,5)` and at one `L = 60` instance.
The cost is one `L`-scan of `Y`, `O(1)` arithmetic and `O(1)` preprocessing,
so `O(nL)` over `n` reads.

**Normal-form output (R-O2QE-7).** The `O(1)`-word output is the normal form
`(n_A,n_C,n_G,n_T; h)`. The exact rational has denominator
`h 20^{n_A} 60^{L-n_A}`, i.e. `Theta(L)` words, and its materialization is
`O(M(L) log L)` bit operations, not `O(L)`; the theorem's caveat says so, and
the `§0` table now repeats it. Comparisons of scores from normal forms are not
covered by the `O(L)` claim. No `O(L)` algorithm for the exact `lse`/LLR on
the pair is claimed: Theorem 4.3 is explicitly OPEN and Remark 4.4 explicitly
says the defect method is not a lower bound.

**Theorem 3.4 needed `p | h` (R-O2QE-2).** The sweep identity
`P(w_x,Y) = Phi_{x mod p}(Y) prod_{d in D(x)} rho_d(Y_{(d-x) mod h})` uses
`g[(x+i) mod h] = u[(x+i) mod p]` for the base letter at relative position
`i`. Reducing `x+i` modulo `h` preserves its residue modulo `p` only when
`p | h`. Exact witness: `p = 2`, `h = 9`, `L = 4`, `u = AC`,
`g = ACACACACA` with changes at `1,4,7`; the window at `x = 8` is `AACA`,
while the proof uses `Phi_0(Y) = P_{ACAC}(Y)`, and the grouped formula
disagrees with the definition on some reads. The `tL` count
`sum_x |D(x)| = tL` is unaffected (each defect lies in `L` windows), and all
instances with `p | h` (`p = 1, 2, 3`) agree with the definition. The note now
states `p | h`; the `H_A` application (`p = 1`) is unchanged. The statement's
`u_{t mod p}` typo is fixed to `r -> u_{r mod p}`.

**Lemma 4.1 (R-O2QE-6).** The shift-ratio identity and the exact middle-factor
count `c(Y) = #{j in [1,L-1] : Y_{j-1} != Y_j}` are correct (checked at every
shift on fresh reads). The sentence "a rolling scheme performs exactly
`h c(Y)` non-trivial multiplications" counted only the middle factors: the
endpoint factor `K(g_{x+L},Y_{L-1})/K(g_x,Y_0)` is separate and can be
non-unit when `c(Y) = 0` (e.g. `Y = A^L` with exactly one of `g_{x+L}`, `g_x`
equal to `A`). The conclusion (no `O(1)` rolling update) is unaffected; the
sentence is repaired.

**Theorem 4.2 is correct.** I built the actual prefix tree of the `1200`
windows: `319746` nodes, depth profile `D_1..D_4 = 4,16,64,204`, `D_400 =
1200`, `max LCP = 398`, `h(L+1) = 481200`, and the sort/LCP identity
`1 + hL - sum LCP = 319746` agrees. **Theorem 4.3** is open and honest.

## 2. Item 2: separation and coverage

**Theorem 2.2(3) is false as stated (R-O2QE-1).** `q_g = q_S` is equivalent
to `theta_g = theta_S`, i.e. `N_L(g)/|g| = N_L(S)/|S|`. The delivered proof
then says "the total multiplicity of the spectrum is the length, so
`h = |S|`" -- a non-sequitur, since proportional multisets can have different
totals. Exact counterexample: at `L = 2`, `S = ACA` (`h' = 3`) and
`g = ACAACA` (`h = 6`) have `N_2(g) = 2 N_2(S)` and equal read laws on all
`16` reads, with both lengths `>= L`. Item 3 is corrected to the
proportionality statement.

**Theorem 2.2(4) is true, but the delivered proof was invalid (R-O2QE-1).**
It used item 3's false "in particular". A correct argument (now in the note):
with `d = gcd(h,h')`, `h = dm`, `h' = dm'`, `gcd(m,m') = 1`, the vector
`X = d theta` is integer (Bezout) of total `d`, balanced, with connected
support; an Eulerian circuit `W` of length `d` has `N_L(W) = X`; `W^m` has
length `h` and spectrum `N_L(g)`, so the singleton fibre gives
`[g] = [W^m]`, and primitivity forces `m = 1`; symmetrically `m' = 1`, so
`h = h'`, `N_L(g) = N_L(S)`, and `[g] = [S]`. The conclusion is checked on
the full range `L = 2`, `h = 2..7` and `L = 3`, `h = 3..6`: no
proportional-spectrum class among primitive singleton-fibre words spans two
lengths, while the `ACA`/`ACAACA` class does span two lengths and contains an
imprimitive word. **Theorem 5.1** (the true LLR separates all of `C_506`) is
then correct.

**Theorem 5.2 is correct, with one decimal repair (R-O2QE-4).** I re-derived
`q_h = P(h+delta)/h` with `delta = 56 n_C - (56/57) n_A`, `E_P[delta] = 0`,
`E_P[delta^2] = vL`, the `TV` and `chi^2` formulas (also against exhaustive
enumeration at small `L` by an independent convolution of the position law),
and the support bounds. `v = 863968/16245 = 53.18363...`, not `53.1837...`.

**The pinned separation constant was wrong (R-O2QE-3).** Theorem 5.2(3) gives
`chi^2 = (h'-h)^2/(h h'^2) E_P[delta^2/(h+delta)]`, and the packet verifier's
own small-`L` check uses `h1*h2^2`; its `L = 400` block instead computed
`Echi/(hh*hh2)`, i.e. `h' = 481` times too large. Hence the pinned `C = 9.44`
is `481` times too small: with the exact `chi^2 = 4.8155038... x 10^{-7}` the
exact value is `C = 4538.859...` (`< 4539`). The uniform chain
`C <= (u/t) ln2 4(2+M) h(h+56L)/(v c_B h'^2) <= 1.23 x 10^8` is **not**
affected (it keeps `h'^2`): `u/t <= 3` gives `1.1037 x 10^8` and the
verifier's `10/3` gives `1.2263 x 10^8`. The packet verifier is repaired to
`Echi/(hh*hh2*hh2)` with the brackets `(4.81,4.82) x 10^{-7}` and
`4538 < C < 4539`, and still passes `387` checks.

**The `u/t` factor (R-O2QE-5).** The boundary paragraph said only
`u/t = O(1)`; the uniform constant needs a number. `X2'(b)` of
[composition3-promise-506.md](composition3-promise-506.md) proves `u/t <= 3`
for `t >= 3` and `k <= 16`; the note now states it.

**Coverage is honestly not claimed.** There is no `(P-complete)` on a full
home class and no `(P-sound)`; Theorem 5.3 is pairwise (LR test between two
A-family truths), and §6 says exactly that the union over `h'` is not finite
and `B` is unbounded. The `N* >= c_B B^4 t/L` use (`B = max(h,h') > L`,
`t = log2(1/delta)`) is consistent with Definition P and `X5(2)`. No branch,
certificate or `(P-sound)` is constructed.

## 3. Item 3: no closure, no general lower bound

PASS. `§0` marks "`O2` closed" **NO**; §6 lists `(P-complete)`, `(P-sound)`,
`(SUP')`, `X8'`, `O2`, milestone 2 as open; §7 and the Ledger repeat "not
claimed". Theorem 4.3 is labelled OPEN and Remark 4.4 says the defect method
is not a lower bound. The window-oracle obstruction
([x10-o2-wspanobstr-506.md](x10-o2-wspanobstr-506.md) Theorem 5.1, audited)
is quoted in the oracle model, not as a word-RAM lower bound.

## 4. Item 4: scope and hygiene

PASS. Exactly `epsilon = 1/20` (`K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`) and no other noise rate. The packet verifier imports only
`fractions`, `itertools`, `math`, `random`; no numpy. Every assertion uses
integers or `Fraction`s; randomness is fixed-seed. The packet adds only the
note and its verifier (no Lean file), so there is no new `axiom`, `sorry` or
`admit`; this audit adds no Lean file either.

## 5. Item 5: the verifiers

`python3 docs/research/verify_506_x10_o2_qeval.py` prints
`OK: 387 exact checks passed` (about `12` s, `26` MB) after R-O2QE-3; before
the repair it printed the same OK while one pinned bracket certified the
`h'`-inflated chi-square. The total is pinned (`PINNED = 387`), and the checks
are non-vacuous (exhaustive small instances, "not vacuous" checks in Block B,
pinned trie profile, semantic mutations in Block I). Two coverage gaps: Block
D tests only `p = 1`, and Block H did not cross-check its `L = 400` chi-square
against its own small-`L` formula.

The audit verifier
[verify_506_x10_o2_qeval_audit.py](verify_506_x10_o2_qeval_audit.py) passes
`101` exact checks (standard library only, no code shared with the packet
verifier; the pair's `V_BLOCK` is mathematical data and is necessarily the
same string). About `38` s and `73` MB peak RSS (the trie is the large object).
Blocks: (A) the `H_A` form against the definition; (B) the kernel eigenvalues,
the `ACA`/`ACAACA` counterexample and the finite-range cross-length check; (C)
relabelling; (D) the defect sweep on `p | h` instances and the `p = 2`,
`h = 9` witness, with the exact `tL` count; (E) the shift ratio, `h c(Y)`
middle count and endpoint witness; (F) the actual trie at the pair; (G) the
`TV`/`chi^2` formulas at small `L`, and at `L = 400` the exact quantities,
the corrected `chi^2` and `C`, the `h'` factor between the two chi-square
values, and the uniform constant; (H) formula mutations; (I) three black-box
mutations of the packet verifier (pinned count, trie constant, a `D_d`
value), all caught.

## 6. Repairs applied on this branch

- **R-O2QE-1** ([x10-o2-qeval-506.md](x10-o2-qeval-506.md) Theorem 2.2(3)-(4) and proof, `§0` table): the false "`q_g = q_S` forces `|g| = |S|`" is replaced by the proportionality statement with the `ACA`/`ACAACA` counterexample, and the proof of (4) is replaced by the Eulerian-realization + primitivity argument. Theorem 5.1 is unchanged.
- **R-O2QE-2** (Theorem 3.4): hypothesis `p | h` added, the `u_{t mod p}` typo fixed, and the wrap identity explained in the proof. `H_A` (`p = 1`) is unchanged.
- **R-O2QE-3** ([verify_506_x10_o2_qeval.py](verify_506_x10_o2_qeval.py) Block H; note `§0`, `§5.2`, `§5.3`, `§7`, Ledger): `chi2 = Echi/(hh*hh2*hh2)` and the brackets/`C` checks updated; the note's `chi^2 = 2.31626 x 10^{-4}` and `C = 9.44` corrected to `4.81550... x 10^{-7}` and `4538.85...`.
- **R-O2QE-4** (Theorem 5.2 discussion): `v = 53.1836...`, not `53.1837...`.
- **R-O2QE-5** (`§5.3` boundary): `u/t <= 3` stated from `X2'(b)`.
- **R-O2QE-6** (Lemma 4.1): the `h c(Y)` count is for the middle factors; the endpoint factor is separate.
- **R-O2QE-7** (`§0` table, evaluator row): the `O(1)`-word output is the normal form; materializing the exact rational is not `O(L)`.

## Ledger

- **Question.** Which parts of the O2 qeval packet are correct, and does it
  upgrade `O2`? (Exactly `epsilon = 1/20`, `X8'` on `R2_open`.)
- **Result.** The `H_A` evaluator is exact, `O(L)` per read with `O(1)`
  preprocessing (total `O(nL)`); the defect extension needs `p | h`; the
  channel algebra, the `TV`/`chi^2` formulas and the uniform `1.23 x 10^8`
  chain hold; the pinned `C` is `4538.85...`, not `9.44`; `q`-injectivity on
  `C_506` is true with a repaired proof; coverage `(P-sound)`/`(P-complete)`
  on a full class is not proved and no branch is constructed. Nothing
  upgrades `O2`.
- **Epistemic class.** Independent audit of a research note with repairs
  applied. The audit's finite claims are exact computations; the evaluator and
  separation statements remain the packet note's research results.
- **Assumptions.** Scope lock
  ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)); exactly
  `epsilon = 1/20`; `L >= 400` only where `R2_open` membership is imported;
  Definitions V/P; word-RAM for every cost statement.
- **Evidence.** [x10-o2-qeval-506.md](x10-o2-qeval-506.md) (repaired);
  [verify_506_x10_o2_qeval.py](verify_506_x10_o2_qeval.py) (`387` checks);
  [verify_506_x10_o2_qeval_audit.py](verify_506_x10_o2_qeval_audit.py) (`101`
  checks, about `38` s, `73` MB peak); the imported audited notes cited in the
  packet note §1.
- **Failed approaches.** The general "`q_g = q_S` forces `|g| = |S|`"
  (counterexample `ACA`/`ACAACA`); the defect formula at `p` not dividing `h`
  (`p = 2`, `h = 9`, `L = 4`); the `L = 400` chi-square with denominator
  `h h'`; the decimal `53.1837` for `v`.
- **Recommended next packet.** Either (a) an `O(L)`-per-read exact or
  certified-bounded-precision evaluator for a general truth at the pair (the
  correlation barrier), or (b) a uniform-in-`h'` analysis of the A-line
  likelihood process plus a `(P-sound)` argument, to turn pairwise separation
  into a promise-certified branch. Do not upgrade `O2` without the full
  `(P-complete)` + `(P-sound)` + certificate + `O(nL)` package.
- **Branch/commit.** `research/506-s50-o2qevalaudit-20261223`, based on
  `origin/research/506-s50-o2qeval-20261223` with `origin/optimal-noisy`
  merged; the audit commit(s) contain this review, the audit verifier, the
  repaired packet note/verifier, and the `AUDIT-STATUS` paragraph in the `O2`
  section of [m2-gap-map-506.md](m2-gap-map-506.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2QE-1..7** (applied on this audit branch); the `H_A` evaluator, full separation and the uniform `C <= 1.23 x 10^8` chain hold, coverage `(P-sound)` is not proved, `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
