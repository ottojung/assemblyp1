# Independent audit of `x10-pu-remainder-506.md`: the exact `D_16` collisions in `P \ E_16` and `U \ E_16`, the blindness lemma and the pair-correlation consequences (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **independent audit; PASS with repairs R-A1--R-A7, applied to the
audited note on this branch; not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-13, branch
`research/506-s50-x10puaudit-20261213`, based on
`origin/research/506-s50-x10pu-20261213` at `aaf90791` with
`origin/optimal-noisy` at `4270fb6f` merged first (signed merge `7e2f1fb9`).
The audited note is [x10-pu-remainder-506.md](x10-pu-remainder-506.md)
(branch `research/506-s50-x10pu-20261213` at `aaf90791`, signed commits
`aa239803` and `aaf90791`): I did not write it and I did not reuse its
verifier code. Exactly `eps = 1/20` symmetric substitution; the slice is
`B = L`; no other noise rate is considered.

Companion finite verifier:
[`verify_506_x10_pu_audit.py`](verify_506_x10_pu_audit.py) (standard
library and `fractions.Fraction`; exact integer/`Fraction` arithmetic; no
randomness; no floating point in any decision or printed value; about six
seconds; 211 recorded checks). Recorded output is in Section 8.

Labels as in the audited note: **proved** (argument from imported
statements), **imported audited**, **verified finite** (exact bounded
computation; evidence only), **repair** (a correction applied to the
audited note), **open**.

## 0. Verdicts

| Item | Verdict |
|---|---|
| `S_0`, `S_18` in `P \ E_16` at `L = 4000` and `L = 4020` | **PASS** |
| `S_0`, `S_18` are distinct classes (rotation equivalence only) | **PASS** |
| `D_16(S_0) = D_16(S_18)` literally | **PASS** |
| Lemma 3.1 (`P`-membership) proof | **PASS with repairs R-A1--R-A4** |
| Lemma 3.2 and Theorem A | **PASS** |
| Lemma 2.1 (blindness) and its scope | **PASS with repair R-A6** |
| Lemma 4.1, Proposition 4.2, Theorem B (`U` pair) | **PASS** |
| Lemma 5.1 and the pair-correlation paragraph | **PASS with repair R-A5** |
| Census `L = 8..13` | **PASS** (all rows reproduced) |
| Exact-estimate branch description (Section 2 sentence) | **repair R-A7** |
| Contradiction with a merged `optimal-noisy` statement | **none found** |
| Gap-map leaves changing status | **none**: O4 and O5 stay **OPEN** (Section 7) |

## 1. Method and scope

I recomputed every membership, spectrum, rotation class, fold defect, anchor
weight, swap failure and census row of the audited note from the definitions
with my own code ([`verify_506_x10_pu_audit.py`](verify_506_x10_pu_audit.py)),
using exact integers and `Fraction`s only. I read the merged definitions in
[x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2,
[x10-t16-506.md](x10-t16-506.md) Section 2,
[x10-remainder-506.md](x10-remainder-506.md) Section 6 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1.1-1.3
before comparing, and I checked that the merge `e10489f6..4270fb6f` changed
none of those files (only the gap map's O1 entry and unrelated Lean/x7
notes).

Taken as imported (not re-verified here): the audited definitions (I-DEF),
(I-P), (I-SPEC), (I-EUL), (I-T16), (I-REM) and (I-NP1). The `E_16` branch's
own correctness and slice soundness are the audited t16 result, not
re-proved here. The `D_16`-blindness conclusion does not depend on them.

The audited note's claims are at the slice `h = L`, in the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2). Nothing here is a general lower bound.

## 2. The `P` pair (Theorem A)

**Membership and class.** `P = {k* >= 16} cap (NP1-home \ A)` with
`A = (H_V u H_ACAG^bal) u A_dag u H_R1`, `Y = {19 + 20j : 0 <= j < M}`,
`M = L/20`, `S_a = C` on `Y u {a}` and `A` elsewhere. I checked at
`L = 4000` and `L = 4020`, for `a = 0, 9, 18`, that:

* `S_a` is primitive with minimal period `L`; `V = A^19 C` has minimal
  period `20`; `p = 20` divides `L`, `2p <= L`, and `20^2 ln L <= L`
  (exact rational bracket for `ln L`, not floating point);
* `k*(S_a) >= 16`; the `20`-fold has exactly one defect;
* `R1mult` fails at `A^8` (multiplicity at least `199`), so
  `S_a notin H_R1` and, under the merged named multiplicity reading
  `R1 = R1mult`, `S_a notin H_V`;
* `S_a notin H_ACAG^bal`; and every unique `9`-mer has `W > 1/20`
  (for `a = 9` there is no unique `9`-mer at all, which also excludes
  `A_dag`).

A one-off run extended this to all `a = 0..18` at `L = 4000`: all lie in
`P`. This confirms the finite instances of Lemma 3.1.

**Distinct classes.** The scope lock's objects are oriented circular words
with uniform-start reads, so the equivalence is rotation, not reflection
(the note's `[S]` is the rotation class, and its verifier's `canon` is also
rotation-only). A rotation maps `S_a` to `S_b` iff it preserves the
`20`-periodic `C`-set `Y`, i.e. shifts by a multiple of `20`, and then
`a ≡ b (mod 20)`; so `S_0` and `S_18` are distinct for every `L`. I checked
this by substring test (not by canonical form) at
`L = 4000, 4020, 4400, 8000, 262140` and on the sweep `4000..4480`.

**`D_16` equality (Lemma 3.2).** The proof is correct: `rho(x) = 18 - x`
preserves `Y` and sends the `C`-set of `S_0` to that of `S_18`, so
`D_16(S_18)` is the multiset of reversals of `D_16(S_0)`; the `C`-gap
multiplicity count `(M-2) + 1 + 1[j=0] + 1[j=15]` is symmetric under
`j <-> 15-j`, so `D_16(S_0)` is reversal-closed. I recomputed `D_16`
independently (cyclic window `Counter`, then sorted multiset) at
`L = 4000, 4020, 4400, 8000, 262140` (the last is the largest multiple of
`20` not exceeding `4^9`): equal in every case, and the one-`C` window
multiplicities match the formula. I also checked the marginal `D_k`
equalities for `k = 2, 9, 15`. At `L = 4000` the other reflected pairs
`(S_a, S_{18-a})`, `a = 1..8`, also have equal `D_16` and distinct classes,
reproducing the note's finite claim.

**`E_16`.** `E_16` is "at most one Eulerian circuit up to rotation" of
`G_16(D_16(S))`. I verified directly that `S_18` is a *literal* Eulerian
circuit of `G_16(D_16(S_0))` (equal `16`-mer multiset, consecutive edges
overlapping by `15`) at all five lengths, and the classes differ; hence
`S_0, S_18 notin E_16`. This is a stronger check than the implication used
in the note. So `S_0, S_18 in P \ E_16`.

**The range `L <= 4^9`.** It comes from `A_dag`'s definition domain. The
proof is parametric; the verifier checks `L = 4000` and `L = 4020`
completely and the collision at the endpoint `262140`. The upper endpoint's
`A_dag`-weight instance is not separately recomputed (it would be a finite
check only); the range statement is the note's general proof.

## 3. The `U` pair (Theorem B)

`U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])`,
`SUPERLIN = SING u C2odd u C3neq u REFL`. For
`S_U = T, C, G at 0, 100, 300` and `S_U' = T, C, G at 0, 100, 500` I checked
at `L = 2000` and `L = 2400`: both are primitive with three singleton
letters (`SING`), `k* >= 16`, every divisor fold has at least two defects
(so not `NP1-home`), `R1mult` fails, the distinct-edge `R1` test fails,
`H_ACAG^bal` fails, and every unique `9`-mer has `W > 1/20` (so not
`A_dag`). Both are therefore in `U`.

Lemma 4.1's formula `(L - 16r) A^16 + sum_x sum_j A^j S_x A^{15-j}` is
literally equal to the computed `D_16` for both words (checked directly,
not through the general proof), and the two classes differ. Hence
`S_U, S_U' in U \ E_16` with equal `D_16`. The general proof of Lemma 4.1
is correct: a `16`-window holds at most one marker, each marker occupies
exactly `16` windows, and each offset `j` occurs once. The proof of
Proposition 4.2's divisor-fold bound `sum_c (q - max(...)) >= 2` is also
correct case by case.

## 4. Lemma 2.1 (blindness) and its scope

**Proof.** Correct. The coupling uses the same coins for the two truths and
sets `Dhat_k = D_k(S) = D_k(S')` on the good event; the output is then the
same `F(D_k, omega)` with law `pi`, so
`Pr[G = [S] | S] <= pi([S]) + 2^-v` and similarly for `S'`, and
`pi([S]) + pi([S']) <= 1` because the classes differ. Constants: exactly
`1/2 + 2^-v <= 3/4 < 7/8 <= 1 - 2^-u` for `v >= 2`, `u >= 3`
(`Fraction`-checked for `v, u <= 7`; the branches have `v = u+1`).

**What it covers.** Only branches of *exact-estimate form*: the output is a
function of the estimated `k`-mer vector `Dhat_k` and coins independent of
the reads and truth. It does not cover branches that use the reads
directly (alignment, anchors, pair or whole-read statistics), and it is a
statement about one method family, not a lower bound against all decoders.
The audited note says this in Section 6 and Remark 4.3. The two truths do
have distinct read laws - `K` is invertible (`det K = 2744/3375`) and the
classes differ, so `q_S != q_S'` - and the truth class at `B = L` is
finite, so `N*` is finite and a decoder using more than `D_16` is not
excluded. The note did not state the `N*` finiteness explicitly; repair
R-A6 adds it. Repair R-A7 restricts the "audited branches of the `X10'`
series" sentence to the spectrum branches.

## 5. Lemma 5.1 and the pair-correlation paragraph

The proof is correct (`M_{C,C} = D_X`, `M_{C,A} = |X| - D_X`,
`M_{A,C} = |X| - D_X(-t) = |X| - D_X`, remainder `M_{A,A}`). I checked the
formula exhaustively against direct pair counts on all binary words of
length `4..11`, and reproduced the census groups `L = 8..13`
(`7, 14, 29, 62, 124, 250`) and the `L = 8` instance `AAACCAAC` vs
`AAACAACC` with an independent pair-matrix implementation.

One overstatement: the parenthetical "`D_16` equality already implies this
by taking marginals" is true only for lags `t <= 15`. It is false for
larger lags: `C A^18 C A^20` and `C A^21 C A^17` have equal `D_16` at
`L = 40` but `C`-`C` pair counts `1` vs `0` at lag `19` (both primitive,
distinct classes). The all-lag conclusion for Theorem A's pair is still
true, via Lemma 5.1 (their `C`-sets are homometric), which is what the note
uses; repair R-A5 rewrites the parenthetical.

## 6. Repairs

The repairs are applied in [x10-pu-remainder-506.md](x10-pu-remainder-506.md)
Section 9 with the exact replacement text:

* **R-A1** Lemma 3.1 primitivity: the `gcd` sentence is not a proof
  (`a = 9` gives `gcd(10, 20) = 10`); replaced by the `C`-set coset
  argument. The conclusion (period `L`) is correct and verified.
* **R-A2** Lemma 3.1 `k*`: the equal `15`-windows are chosen away from the
  defect.
* **R-A3** `R1mult`: the multiplicity is `M` for `a in {0,18}` and `M+1`
  for `a = 9` at `L = 4000`, not "`M+1` at each `C`"; at least `M-1`
  suffices.
* **R-A4** distinct-edge `R1`: it fails for `a = 0, 18` but not `a = 9`
  (value `1`); only the merged named multiplicity reading is used.
* **R-A5** Section 5 parenthetical, with the explicit counterexample.
* **R-A6** Remark 4.3: add the distinct read laws and finiteness of `N*`.
* **R-A7** Section 2: the exact-estimate description covers the spectrum
  branches (`out12` order `9`, `out_inv16`/`out_eu16` order `16`), not
  the alignment, `ACAG` or anchor branches.

## 7. Merged statements searched; no contradiction

I searched every merged `*-506.md` note in `optimal-noisy` for `D_16`,
`P \ E_16`, `U \ E_16`, `E_16` and exact-spectrum obstructions. Nothing
contradicts the audited note:

* [m2-gap-map-506.md](m2-gap-map-506.md) O4/O5 keep both pieces open, with
  no slice `(P-sound)`; the audited note proves no decoder and adds no
  certificate, so no status changes.
* [x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) proves
  `P \ E_16` and `U \ E_16` nonempty by `S_P` (`L = 8800`) and `S_U`
  (`L = 2002`); its `S_U` is a different word from this note's
  (`L = 2000`) and both membership claims can hold.
* [x10-wholeread-decoder-506.md](x10-wholeread-decoder-506.md)
  Corollary B3 rules out exact-`k`-spectrum branches for `k <= L/2` on
  `H_10`; the audited note's statement is at `k <= 16` on the subclasses
  `P \ E_16`, `U \ E_16` and is consistent with it.
* [x10-np1-506.md](x10-np1-506.md) rules out a single spectrum decoder on
  both pieces jointly; the audited note rules out exact-spectrum branches
  on each piece separately at `k <= 16`. Consistent.
* The order-16 determination step (equal exact `D_16` and `S in H^(15)`
  give `T ~ S`, [lean-506-x10-k16-review.md](lean-506-x10-k16-review.md))
  does not apply here: the pair has `k* >= 16`.
* [x10-remainder-506.md](x10-remainder-506.md) Theorem A1/A2 give members
  of `E_16`; the audited pair is outside `E_16`. Consistent.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_pu_audit.py` (standard library and
`fractions.Fraction`; exact arithmetic; no randomness; about six seconds;
`211` recorded checks):

* [1] `D_16(S_0) = D_16(S_18)` literally at `L = 4000, 4020, 4400, 8000,
  262140`, distinct rotation classes, `S_18` a literal Eulerian circuit of
  `G_16(D_16(S_0))`, reversal-closure of `D_16(S_0)`, marginal `D_k`
  equality for `k = 2, 9, 15`, and Lemma 3.2's one-`C` multiplicity
  formula.
* [2] `P`-membership components at `L = 4000` and `L = 4020` for
  `a = 0, 9, 18`, with exact `ln` brackets and minimal periods.
* [3] the reflected pairs `(S_a, S_{18-a})`, `a = 0..8`, at `L = 4000`:
  equal `D_16`, distinct classes, homometric `C`-sets.
* [4] `U`-membership at `L = 2000` and `L = 2400`, Lemma 4.1's formula
  literally, distinct classes with equal `D_16`.
* [5] Lemma 5.1's formula on all binary words `L = 4..11`.
* [6] Lemma 2.1's constants for `v, u <= 7` and `det K = 2744/3375`.
* [7] break attempts: the explicit counterexample to the all-lag
  parenthetical, the sweep `L = 4000..4480`, the census `L = 8..13`, the
  `L = 8` instance, and a small BEST-count sanity check (equal `D_2` and
  distinct primitive classes give `Phi_2 = 4 > 1`).

```
all checks passed (211 recorded checks)
```

## 9. Break attempts

* **Sweep.** `L = 4000..4480` step `20` and the endpoint `262140`: no
  failure of `D_16` equality or distinctness.
* **All defects.** All `S_a`, `a = 0..18`, at `L = 4000` are in `P`; no
  counterexample to Lemma 3.1.
* **Generalised claim.** I broke the "`D_16` gives all-lag pair data"
  parenthetical with an explicit pair (R-A5); this does not touch Theorems
  A or B, which use Lemma 5.1.
* **Readings.** Under the named multiplicity reading `R1 = R1mult` every
  `S_a` fails `R1`; under the distinct-edge reading `a = 9` does not,
  which is why R-A4 exists.
* **Census.** My independent pair matrix reproduces all six rows.

## 10. Limitations

* The finite instances (`L = 4000`, `4020` for `P`; `2000`, `2400` for
  `U`) are evidence for the note's general proofs, not proofs themselves.
* `A_dag`-weight and `H_V`-reading determinations are imported definitions;
  I use the merged named readings.
* No decoder is proved for either piece, no `(P-sound)` certificate is
  added, and no general lower bound is claimed.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map leaves
  O4/O5: do the `D_16` collisions of `x10-pu-remainder-506.md` really sit in
  `P \ E_16` and `U \ E_16` under the merged definitions, are they distinct
  classes with literally equal `D_16`, and do Lemma 2.1, Theorem B and
  Lemma 5.1 hold at exactly the stated scope without contradicting a merged
  statement?
- **Result.** Yes, PASS with repairs R-A1--R-A7. `S_0, S_18` are distinct
  classes in `P \ E_16` with equal `D_16` (recomputed at
  `L = 4000, 4020, 4400, 8000, 262140`); `S_U, S_U'` are distinct classes
  in `U \ E_16` with equal `D_16` (recomputed at `L = 2000, 2400`);
  Lemma 2.1 is correct and covers only exact-estimate branches; Lemma 5.1 is
  correct. The repairs fix two proof gaps (primitivity, `k*`), two counting
  overstatements (`R1mult`, distinct-edge `R1`), one false parenthetical
  about all-lag pair data, and one missing scope sentence (`N*` finite,
  exact-estimate family only). No theorem statement changes.
- **Epistemic class.** Independent audit note with exact finite verification:
  the verdicts on the finite instances are verified finite; the proof checks
  are mathematical review, not Lean. Not a lower bound, no milestone
  completion.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `h = L`;
  the audited imports of the audited note; merged named readings of `R1`.
- **Evidence.** [`verify_506_x10_pu_audit.py`](verify_506_x10_pu_audit.py)
  (211 exact checks) and Sections 2-7 above.
- **Failed approaches.** Searching for a counterexample to the `D_16`
  equality by sweep (none); trying the distinct-edge reading on `S_9` (it
  fails only for the named multiplicity reading, hence R-A4); exhaustive
  `L = 18` search for the all-lag parenthetical (none exists there because
  long lags mirror short ones below `2 * 16`; the explicit `L = 40` pair is
  the counterexample).
- **Recommended next packet.** (a) `P \ E_16`: a slice `(P-sound)`
  certificate for a decoder using information beyond the order-16 spectrum.
  (b) `U \ E_16`: an oriented or anchor-based `O(nL)` decoder. (c)
  `T_16 \ E_16`: implicit circuit scoring. (d) Re-audit the repaired note.
- **Branch and commit.** `research/506-s50-x10puaudit-20261213`, based on
  `origin/research/506-s50-x10pu-20261213` (`aaf90791`) with
  `origin/optimal-noisy` (`4270fb6f`) merged; commit hashes are in
  `git log` on the branch.
