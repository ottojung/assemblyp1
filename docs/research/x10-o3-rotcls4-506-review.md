# Independent audit of `x10-o3-rotcls4-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-17, PASS with repairs R-O3R4-1 to
R-O3R4-7.** The audited packet is [x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md)
(branch `research/506-s50-o3rotcls4-20261217`, tip `03b2746e`), with its
verifier [verify_506_x10_o3_rotcls4.py](verify_506_x10_o3_rotcls4.py) and the
O3 gap-map entry. This review was written on branch
`research/506-s50-o3rotcls4audit-20261217`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_rotcls4_audit.py](verify_506_x10_o3_rotcls4_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: circular words are Python integers with bit `t` = letter `t`, the
defect is the *definitional* `n_11(S,s) - n_11(T,s)` of the two length-`2m`
circular words (the packet uses the `C2-DEFECT` formula), quadratic
coefficients are extracted by a subset Mobius inversion over `{0,1}^q` (the
packet uses polarization evaluations and a recursive edge extraction), and
the residue counts of the `rho = 0` proof are evaluated term by term.
Standard library only, exact integers (`Fraction` only for weights), no
randomness, no floating point in any decision. Default run: `611795` checks
in about `13` s; `--extended` (adds `q = 13` to Block F): `612659` checks in
about `18` s. Peak memory `15` MB (measured), far below `2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | Theorem SLIP-ZERO (`rho = G mod q = 0`): `D = -(T-D0) sum_c (p_c-p_{c+k})^2`, kernel the shift-invariant words | **PASS**: proof re-derived line by line (the five zone sums are correct, including `R5` over its `2d` terms) and reproduced exactly for `q in [2,8]` |
| 2 | The corrected leading coefficient `(s-rho)/q = T-D0` and the independence of `C` from `T` (from `D0` for `k < d`) | **PASS with repairs** R-O3R4-1, R-O3R4-2, R-O3R4-3: the coefficient and the `T`-independence reproduce; the `D0`-independence is scanned for `k < q` only (it fails at `k >= q`), Block C scans `3 <= q <= 6` (not `q = 2`), and the "propagation to every `T`" is not supported by the scan; correctly labelled COMPUTED |
| 3 | The `G`-difference identity `D(G+q)-D(G) = -cut_A` and the reduction to the base family `G = 5d+rho` | **PASS with repair** R-O3R4-4: reproduced for the stated ranges, labelled COMPUTED exact; the reduction's consequences are narrowed to the scanned identity range |
| 4 | The REFUTED quadratic-form reading at `m = 25`, `L = 21`, `d = 4`, `k = 2` | **PASS**: `v^T M v = 1008` and the binary maximum `0` at `{0,5,10,15}` recomputed exactly; it refutes only the semidefinite reading |
| 5 | The narrowed kernel claims and the all-`p` scan to `q = 13` | **PASS with repair** R-O3R4-5: both counterexamples and the scan reproduce; the "`p = 100100`" is clarified (mask `36` = the word `001001` in position order; the literal `100100` has `D = -17`) |
| 6 | Scope: `ROT-CLS-(1)` for `q ∤ m` OPEN, O3 OPEN, no leaf, no earlier claim reintroduced, no merged theorem contradicted, dated repair note for the corrected earlier statement | **PASS with repair** R-O3R4-6: everything holds except the missing dated repair note, added to [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) |
| 7 | The verifier: rerun (default and `--extended`), checks test the stated claims, not vacuous | **PASS with caveats** R-O3R4-7: `129531` / `130683` checks, `OK`; `11` of `14` mutations caught, the three misses are semantically equivalent on the checked data |

AUDIT-STATUS: <<item 1 **PASS** (Theorem SLIP-ZERO re-derived line by line: with `rho = 0`, `Delta = 0` and `e = f_k`; the five zone sums are `R1 = 0`, `R2 = 2(d/q)(S_k-|p|)`, `R3 = (d/q)(2|p|-2S_k)`, `R4 = 2((G-3d)/q)(S_k-|p|)`, `R5 = 4(d/q)(S_k-|p|)` (over `2d` terms), whose sum is `2(G-d)/q (S_k-|p|) = -((G-d)/q) cut_A`; independently checked for `q in [2,8]`, `D0 in {1,2}`, `T in {5D0+1,5D0+2}`, every `k in [0,G)` and every `p`: `D = -(T-D0) cut_A`, `D <= 0`, `D = 0` iff `p` invariant under `k` iff `minperiod(p) | gcd(q,k)`; `1260` forms); item 2 **PASS with repairs** R-O3R4-1..3 (the coefficient `(s-rho)/q = T-D0` and the `T`-slope `A_k` of `w` are reproduced, `C = w-(T-D0)A_k` is independent of `T` for every scanned `(q,rho,D0,k)` with `q in [2,7]`; the `D0`-independence holds for `k < q` and fails at `k >= q`, e.g. `q = 3`, `rho = 1`, `k = 5` has `C(D0=1) != C(D0=2)`, so the summary "`k < d`" is narrowed to "`k < q`"; Block C scans `3 <= q <= 6`, not every `q <= 6`, so `q = 2` is moved to the audit verifier, where it holds; "propagates to every `T >= 5D0`" is not supported by the scanned `T in {5D0,...,5D0+3}`); item 3 **PASS with repair** R-O3R4-4 (the identity `D(G+q)-D(G) = -cut_A` is reproduced for `q in [2,7]`, `D0 in {1,2}`, every `rho`, `T in {5D0,5D0+1}` (`rho > 0` at `T = 5D0`), every `k in [1,3q)` and every `p`, and it is labelled COMPUTED exact; the telescoping to `G = 5d+rho` is rechecked at `T0+1..T0+3` for samples, but the consequences "for every `T >= 5D0`" and for every `k` are narrowed to the scanned range); item 4 **PASS** (the weights `w = {01:0, 02:17/2, 03:1/2, 12:-1/2, 13:15/2, 23:0}`, `v^T M v = 1008` for `v = (119,-9,126,0)`, and `max_{binary p} D = 0` at `{0,5,10,15}` are recomputed exactly; the certificate refutes only the negative-semidefinite reading, the binary statement survives); item 5 **PASS with repair** R-O3R4-5 (the two kernel counterexamples reproduce: `q = 6`, `m = 37`, `k = 2` has kernel `{0,21,42,63}` and `D(mask 36) = -16` at period `3`; `q = 4`, `m = 25`, `k = 19` has kernel `{0,5,10,15}` with `gcd(4,19) = 1`; the note's "`p = 100100`" is mask `36` = the word `001001` in position order, the literal word `100100` (mask `9`) has `D = -17`, also period `3`; the all-`p` scan at `q = 11,12,13`, `T = 5` is reproduced independently: `730` forms, no positive value, no zero at minimal period `q`); item 6 **PASS with repair** R-O3R4-6 (`ROT-CLS-(1)` for `q ∤ m` stays OPEN, O3 stays OPEN, no leaf upgraded, no earlier audited claim is reintroduced, `ROT-CLS-ZERO` is not contradicted; the missing dated repair note for the corrected `D = -T A_k - C` and the "negative semidefinite" summary is added to [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md)); item 7 **PASS with caveats** (packet verifier rerun: `129531` checks default, `130683` with `--extended`, `OK`; `11` of `14` mutations caught, the `3` uncaught ones are semantically equivalent on the checked data: dropping the kernel equality (`val <= 0` still holds), `minperiod <= q` (always true) and strictness `val < 0 -> <= 0` (no zero with minimal period `q` exists)); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the scope lock, the O3 entry of the gap
  map, and the `c = 2` chain at its repaired scope:
  [x10-o3-lagfib-506.md](x10-o3-lagfib-506.md) and its review (R-LF1..2),
  [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) and its review
  (R-O3RC2-1..5), [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) and its
  review (R-O3RC3-1..6), and the rotcls/rotcls1 audits through their
  gap-map AUDIT-STATUS entries.
- Re-derived every proof step of Theorem SLIP-ZERO by hand, including the
  five residue counts, and the `G`-difference/correction statements.
- Wrote the independent verifier with different representations and a
  different defect definition, then ran it at both bounds.
- Reran the packet verifier unchanged at both bounds and mutation-tested
  copies in `/tmp` (the committed file was never modified).
- Checked every row of the packet's 8-row verdict table against my own
  computations, and the scope statements against the earlier audits.

## 2. Item 1: Theorem SLIP-ZERO (PASS)

**The proof, line by line.** For `rho = 0` (`q | G`, hence `q | m` since
`q | d`) one has `Delta = 0` and `e_t = f_k(t)` for every `t`, so the zone
identity of the rotcls3 note (audited, R-O3RC3-3) has the following terms;
`r ≡ 0 mod q` and every range is a union of whole `q`-periods:

- `R1 = sum_{j<d} Delta_j e(...) = 0`;
- `R2 = sum_{t<d} e_t (p_t + p_{t+r}) = sum_{t<d} f_k(t) 2 p_t
  = 2(d/q)(S_k - |p|)`;
- `R3 = sum_{t<d} e_t e_{G-d+t} = sum_{t<d} f_k(t)^2 = (d/q)(2|p| - 2S_k)`;
- `R4 = 2 sum_{t=d}^{G-2d-1} e_t p_{t+d} = 2((G-3d)/q)(S_k - |p|)`;
- `R5 = sum_{t=G-2d}^{G-1} e_t (p_{t-r} + p_t)` over `2d` terms
  `= 4(d/q)(S_k - |p|)`.

The sum is `(2 - 2 + 2(G-3d)/q + 4d/q)(S_k-|p|) = 2(G-d)/q (S_k-|p|)`, and
`S_k - |p| = -cut_A/2` because `cut_A = 2(|p| - S_k)`. So
`D = -((G-d)/q) cut_A = -(T-D0) cut_A`. The kernel statement follows since
`T-D0 > 0` in the regime `m > 6d`: `D = 0` iff `p_c = p_{c+k}` for all `c`
iff the period divides `gcd(q,k)`.

I initially expected `R5` to have coefficient `2(d/q)` and the identity to
fail; an exact term-by-term evaluation showed the range `[G-2d, G)` has `2d`
terms, so the note's `4(d/q)` is right and my expectation was wrong. No
defect in the note.

**Exact scans (audit verifier Blocks A, A0, H).** Block A reproduces the
closed form, the sign and the exact kernel for `q in [2,8]` (one beyond the
packet), `D0 in {1,2}`, `T in {5D0+1, 5D0+2}`, every `k in [0,G)` and every
binary `q`-periodic `p` (`1260` forms). Block A0 checks the definitional
`n_11` difference against the `C2-DEFECT` formula (`20336` instances). Block
H evaluates the five displayed residue counts separately and confirms each
one and their total at `504` forms.

## 3. Item 2: the leading coefficient and the correction (PASS with repairs)

**Reproduced.** For `q in [2,7]`, `D0 in {1,2}`, every `rho`, `k in [1,3q)`
and `T in {5D0, ..., 5D0+3}` (with `G > 5d`), the weight vector `w` extracted
from the form satisfies `w(T+1) - w(T) = A_k` (the cycle Laplacian), so
`C = w - (T-D0) A_k` is independent of `T`. The note labels this COMPUTED
exact and explicitly says no proof is completed; I agree.

**R-O3R4-1 (`k < d` vs `k < q`).** `d = q D0` depends on `D0`, and the
`D0`-independence of `C` already fails for some `k >= q`: at `q = 3`,
`rho = 1`, `k = 5`, `C` differs between `D0 = 1` and `D0 = 2` (also
`q = 3`, `rho = 2`, `k = 4`; `q = 4`, `rho = 1`, `k = 6, 7`). The exact
statement checked is `k < q`; the verdict row, the section heading, the
summary and the ledger said `k < d` and are narrowed.

**R-O3R4-2 (propagation).** "By the `T`-independence of the first statement,
the second propagates to every `T >= 5D0`" assumes a `T`-independence that
is scanned only at four values; the `D0` comparison at `T = 5D0+5` is a
direct check. The sentence is narrowed to that.

**R-O3R4-3 (`q = 2`).** Block C loops over `q in [3,6]`, not `q <= 6`. I
checked `q = 2` in the audit verifier: `C` is `T`-independent there too, so
the claim is true, but it was not covered by the packet's own scan; the note
now says so.

## 4. Item 3: the `G`-difference identity and the reduction (PASS with repair)

**Reproduced.** Block C checks `D(G+q) - D(G) = -cut_A` for `q in [2,7]`,
`D0 in {1,2}`, every `rho`, `T in {5D0, 5D0+1}` (`rho > 0` at the lower
`T`), `k in [1,3q)` and every `p`, exactly as stated; the note labels it
COMPUTED exact, not proved, and explains why (the slip pattern inside the
added `R4` period is not transcribed). The telescoped form
`D_G = D_{G_0} - (T-5D0) cut_A` also holds at `T_0+1..T_0+3` samples in my
scan.

**R-O3R4-4 (scope of the reduction).** The identity is scanned only at
`T in {5D0, 5D0+1}` and `k in [1,3q)`, so the bullets "for every `T >= 5D0`"
and the reduction for every `k` are narrowed to that range (the note's final
sentence already said "in the scanned range"; the bullets did not).

## 5. Item 4: the semidefinite reading is refuted (PASS)

At `m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2` (`q = 4`, `G = 21`,
`T = 5`, `D0 = 1`, `rho = 1`, `s = 17`) the exact form has
`w = {01:0, 02:17/2, 03:1/2, 12:-1/2, 13:15/2, 23:0}`, agreeing with the
rotcls3 packet. For `v = (119,-9,126,0)`, `M v = (0,0,8,-8)` and
`v^T M v = 126*8 = 1008 > 0`, so `M` has a positive eigenvalue. On the
binary cube the maximum is `0`, at exactly `{0,5,10,15} = {0000,0101,1010,
1111}`, all of period `< 4`. So only the negative-semidefinite reading is
refuted; the binary statement is untouched (and is the one the conjecture
needs). The note's repair of the rotcls3 summary is fair.

## 6. Item 5: the kernel claims (PASS with repair)

- `q = 6`, `m = 37`, `d = 6`, `k = 2` (`G = 31`, `T = 5`, `rho = 1`): the
  binary kernel is exactly `{0,21,42,63}`, i.e. `{000000, 010101, 101010,
  111111}`, and a period-`3` word has `D != 0`.
- `q = 4`, `m = 25`, `d = 4`, `k = 19`: the kernel is `{0,5,10,15}` while
  `gcd(4,19) = 1` and the shift-`k` invariant words are only `{0,15}`, so
  the kernel is not the invariant space.
- `rho = 0`: the kernel is exactly the invariant space (`K0`).
- The all-`p` scan at `T = 5` for `q = 11, 12, 13` (`d = q`, every `rho`,
  every non-orbit `k in [1,2q]`) reproduces: no positive value, and every
  zero has a period `< q` (`730` forms with `--extended`).

**R-O3R4-5 (the word/mask convention).** The note writes
"`p = 100100` (mask `100100`, period `3 < 6`) has `D(p) = -16`". The packet's
mask `36` is `100100` only when the mask is written MSB first: as a word in
position order it is `p_2 = p_5 = 1`, i.e. `001001`. The literal word
`100100` is mask `9` and has `D = -17`. Both have period `3` and both are
nonzero, so the conclusion (the kernel is not all period-`<q` words) is
unaffected; the note now states which word is meant.

## 7. Item 6: scope (PASS with repair)

- `ROT-CLS-(1)` for `q ∤ m` is stated OPEN in the verdict table, the ledger
  and the gap map; O3 stays OPEN; no leaf is upgraded; milestone 2 is not
  claimed.
- The repaired statements of earlier audits are used as repaired:
  `E-SYSTEM` is unconditional, `E-ID` computed only (the note does not use
  `Q-BLOCK`, the no-kernel elimination, or the cone search); `ROT-PER` is
  quoted only through the `e` formula, whose repaired range is respected;
  `w = u^{floor(m/d)} u[:r]` is the R-RC1-1 form. No claim removed by an
  earlier audit is reintroduced.
- `ROT-CLS-ZERO` is not contradicted: SLIP-ZERO is a different lag with the
  same `q | m` conclusion.
- **R-O3R4-6 (the dated repair note).** The note corrects the earlier
  merged split `D = -T A_k - C` (rotcls3 Sec. 4.3) and the rotcls3 summary
  "negative semidefinite", but rotcls3 had no dated repair note. One is now
  added there (labelled R-O3R4-6), stating that `C` is a definition, that
  the exact leading coefficient is `(T-D0) A_k`, and that only the binary
  reading is supported.

## 8. Item 7: the packet verifier (PASS with caveats)

- Rerun unchanged: `129531` checks, `OK`, `33.0` s (default); `130683`
  checks, `OK`, `82.2` s (`--extended`). Per-block default:
  `A=972 B=890 C=548 D=1 E=3 F=442 G=3212`. The counts are asserted against
  `EXPECTED`, unlike the rotcls3 verifier's.
- Peak memory `14` MB (measured), far below `2 GB`.
- **R-O3R4-7 (timings).** The note recorded about `17` s / `51` s; the audit
  run measured `33` s / `82` s. Timings are load-dependent; the note now
  records the measured ones.
- Mutation tests (copies of single blocks in `/tmp`, never the committed
  file):

| Mutation | Caught? |
|---|---|
| A: weight coefficient `T-D0` to `T` | yes |
| A: kernel equality dropped (`ck(val <= 0)`) | **no** (the equality is true on the data; a weaker check also passes) |
| A: `k` range `G` to `G-1` | yes (count `948 != 972`) |
| B: sign of the difference flipped | yes |
| B: `k` range `3q` to `q` | yes (count `250 != 890`) |
| C: one `T` value dropped | yes (the `len(cs)` assertion) |
| C: `D0`-independence `k` range `q` to `q-1` | yes (count `530 != 548`) |
| D: certificate value `1008` to `1007` | yes |
| D: pinned weight `15/2` to `7` | yes |
| E: kernel list loses a word | yes |
| F: orbit skip removed | yes |
| F: period check `< q` to `<= q` | **no** (always true; the check is a one-sided guard) |
| G: strictness `< 0` to `<= 0` | **no** (no zero with minimal period `q` exists on the data) |
| main: `EXPECTED['A']` `972` to `971` | yes |

`11` of `14` caught. The three misses do not indicate a wrong claim: in each
case the mutated check is still true on the data, so no observation could
distinguish it. The checks are otherwise non-vacuous.

## 9. Repairs applied

- **R-O3R4-1** (verdict row 2, Sec. 2.3 heading and text, summary, ledger):
  "`k < d`" narrowed to "`k < q`"; witness `q = 3`, `rho = 1`, `k = 5`.
- **R-O3R4-2** (Sec. 2.3): the "propagates to every `T >= 5D0`" sentence is
  narrowed to the scanned `T` range and the direct `T = 5D0+5` comparison.
- **R-O3R4-3** (Sec. 2.3): "every `q <= 6`" narrowed to the scanned
  `3 <= q <= 6` (`q = 2` checked in this audit's verifier, holds).
- **R-O3R4-4** (Sec. 2.4): the reduction's consequences are narrowed to the
  scanned identity range `T in {5D0, 5D0+1}`, `k in [1,3q)`.
- **R-O3R4-5** (Sec. 4.1): the "`p = 100100`" is clarified as mask `36`
  (the word `001001` in position order); the literal `100100` is mask `9`
  with `D = -17`.
- **R-O3R4-6** ([x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md)): a dated
  repair note for the corrected leading coefficient and the "negative
  semidefinite" summary.
- **R-O3R4-7** (Sec. 7): the timings are the measured `33` s / `82` s.
- The O3 gap-map entry gains this audit's paragraph and AUDIT-STATUS.

No theorem, proof step or finite count changes otherwise.

## 10. Ledger

**Question.** Is the O3-rotcls4 packet (`x10-o3-rotcls4-506.md`, verifier,
O3 gap-map entry) correct at its stated scope: Theorem SLIP-ZERO for
`rho = 0`; the corrected leading coefficient `(s-rho)/q = T-D0` and the
`T`/`D0`-independence of `C`; the `G`-difference identity and the reduction
to the base family; the refutation of the semidefinite reading; the narrowed
kernel claims and the extended scan; and the scope?

**Result.** All seven items pass; five need wording repairs (R-O3R4-1 to
R-O3R4-7). Theorem SLIP-ZERO is correct with a complete proof. The
`T`-independence of `C`, the `G`-difference identity, the `1008`
certificate and both kernel counterexamples reproduce exactly; the `D0`
statement holds for `k < q`, not `k < d`; the extended scan to `q = 13`
reproduces. No mathematical claim is weakened except where the note's wording
was broader than its scans.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation for Theorem SLIP-ZERO
and the `rho = 0` kernel statement; exact finite computation for the other
statements (complete for the stated ranges, not proof beyond them).
Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `5m < 6L`; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word.

**Evidence.** [verify_506_x10_o3_rotcls4_audit.py](verify_506_x10_o3_rotcls4_audit.py)
(`611795` checks default, `612659` with `--extended`, `OK`), the packet
verifier rerun (`129531` / `130683` checks, `OK`), the mutation table of
Sec. 8, and the repaired notes of the `c = 2` chain.

**Failed approaches.** (i) Negative semidefiniteness of `D_{G-d}` as a
quadratic form (refuted). (ii) The exact kernel as all words of period
`< q` (false), or as the shift-`k` invariant words (false for `rho != 0`).
(iii) The leading term `-T A_k` with the natural correction (the coefficient
is `T-D0`). (iv) `C` being independent of `D0` for all `k < d` (false).

**Recommended next packet.** Prove the `G`-difference identity and the
`T`/`D0`-independence of `C` by transcribing the slip correction, so the
binary conjecture reduces to the base `T = 5D0` case; or prove `E-ID` for
binary anagrams and that the E-system forces the `q`-orbit. Only then
`c = 3`.

**Branch and commit.** `research/506-s50-o3rotcls4audit-20261217`, based on
`research/506-s50-o3rotcls4-20261217` (`03b2746e`) with `origin/optimal-noisy`
merged; this review, the audit verifier, the repaired notes and the O3
gap-map audit update are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3R4-1 to R-O3R4-7 (applied on this review branch); O3 stays OPEN.**
