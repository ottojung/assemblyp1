# Independent audit of `x10-pe16-506.md`: the break-rate slice `(P-sound)` certificate for `P \ E_16` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent research audit note; exact finite checks plus a
proof review. PASS with repairs R-A1--R-A6** (applied to
[x10-pe16-506.md](x10-pe16-506.md) on this branch; the repaired note is not
re-audited). No general lower bound is claimed, no milestone completion is
claimed, and nothing here is Lean-checked. Session 50, 2026-12-14, branch
`research/506-s50-x10pe16audit-20261214`, based on
`origin/research/506-s50-x10pe16-20261214` at `9e1b022b` with
`origin/optimal-noisy` (`780d3273`) merged in (already an ancestor).

The audited note
([x10-pe16-506.md](x10-pe16-506.md), branch
`research/506-s50-x10pe16-20261214` at `9e1b022b`) claims a slice
`(P-sound)` certificate for `P \ E_16` at `B = L`, `L >= 2000`, using a
period break-rate test and a letter-count test around the imported amplified
folding decoder, with `C_0 = c_q' = 1.575 x 10^12` and worst-case `O(nL)`.
I wrote none of it. This audit re-derives the statistics, searches
exhaustively at small `L` for counterexamples to the deterministic step,
checks the instance `S_0` at `L = 4000` by its own code (including the BEST
count `Phi_16`), and compares the note against the merged notes.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion exact verifier:
[`verify_506_x10_pe16_audit.py`](verify_506_x10_pe16_audit.py) (standard
library and `fractions.Fraction` only; no randomness; no floating point in
any decision or printed value; about 14 seconds). Recorded output is in
Section 12.

Labels: **proved** (written argument), **imported audited** (proved in a
named note with an independent audit PASS at that scope), **verified finite**
(exact bounded computation; evidence only), **open**, **refuted**.

## 0. Verdict per item

| Item (packet) | Verdict | Exact repair |
|---|---|---|
| Break-rate exact mean under the 5% channel and read model, `29/300 + 392/(225L)`, gap `196/225` | **PASS** | none |
| Break-rate concentration at the budget (Lemma 4.1) | **PASS** | none |
| Letter-count concentration (Lemma 4.2) | **FAIL as stated; PASS with repair** | **R-A1**: centre at `mhat_b(S) = (14/15)m_b(S) + L/60`, not `m_b(S)` |
| Recorded concentration budget in Section 8 [B] | **PASS with repair** | **R-A3**: the factor `8` of the four-letter union needs `(u+5) ln 2`, not `(u+3) ln 2` |
| Acceptance forces `D_p(S) = 2` | **PASS** | none |
| `D_p(S) = 2` plus the count test forces one defect | **PASS with repair** | **R-A2**: the `V != C` case with `counts(V) = counts(C)` is missing |
| Exhaustive small-`p` search for a non-one-defect truth passing both tests | **PASS** (no counterexample) | binary `L = 6..16`, ternary `L = 6..9` |
| Decoder's output (not the truth) fixes `p`; wrong candidate rejected outside `NP1-home` | **PASS with repairs** | follows from R-A1, R-A2 |
| Imported `(P-complete)` at its audited scope (`L >= 2000`, exponent, `c_q`) | **PASS** | tag wording only (R-A4) |
| Wrap at `u+2` keeps total error `<= 2^-u` | **PASS** | none |
| Lemma 0.1 (`k*` argument) | **PASS** | wording R-A6 (zero-defect case) |
| `O(nL)` work | **PASS** | none |
| Instance `S_0 in P \ E_16` (`Phi_16`, `A`, singleton fibre) | **PASS** | none |
| Theorem B `(P-complete)` | **FAIL as stated; PASS with R-A1** | the letter-count step rejects the correct candidate for `S_0` |
| Shared `VERIFY_u` interface | **PASS with repair** | **R-A4**: steps 2-3 belong to `out_q`, not to the shared verifier |
| `L = 400` witness | **PASS with wording** | R-A6: not an `NP1-home` member (`L < 2000`) |
| Contradiction with a merged statement | **one found** | (I-VAR) of [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) contradicts the old step 3; R-A1 resolves it |

Overall: the result survives, with one false theorem as stated (Theorem B),
one false lemma as stated (Lemma 4.2), one incomplete case split, and two
interface/budget defects. All are local and repaired; none refutes the final
`(P-sound)`/`(P-complete)` claims after the repairs.

## 1. Scope and sources read

The audited note imports (I-PV), (I-SPEC), (I-YARD), (I-STAB), (I-NP),
(I-DEF), (I-PU) from
[composition3-promise-506.md](composition3-promise-506.md),
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md),
[x10-decoder-half-506.md](x10-decoder-half-506.md),
[x10-remainder-506.md](x10-remainder-506.md),
[x10-pu-remainder-506.md](x10-pu-remainder-506.md), each with an audit. I
read the definitions and the imported statements at their scopes:
`NP1-home` (one defect from `V` of minimal period `p`, `p | L`,
`2p <= L`, `p <= H_max`, `L >= 2000`), `P`, `E_16`, `A`, `k*`, and
Theorem 2.1 of the near-periodic note (`(P-complete)` on `H_q = NP1-home`,
every integer `u >= 3`, `N_q = 3150 L(u+ln L)`, `c_q = 3.15 x 10^11`,
`O(nL)`).

For the merged-notes check I read
[x10-remainder-506.md](x10-remainder-506.md),
[x10-pu-remainder-506.md](x10-pu-remainder-506.md),
[x10-decoder-half-506.md](x10-decoder-half-506.md),
[near-periodic-final-audit-506.md](near-periodic-final-audit-506.md),
[x10-anchor-506.md](x10-anchor-506.md),
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) and
[m2-gap-map-506.md](m2-gap-map-506.md) Sections O4/O5.

## 2. The break-rate statistic and its exact mean (PASS)

Lemma 3.1's four per-pair probabilities are correct and I re-enumerated them
from the channel: `Pr[break | same] = 29/300`,
`Pr[break | diff] = 871/900`, `Pr[same | diff] = 29/900`,
`Pr[same | same] = 271/300`; the gap is `871/900 - 29/300 = 196/225`.
Corollary 3.2's population mean
`E[br_p] = 29/300 + (196/225) D_p(S)/L` is correct: each read is a full
noisy rotation, so each ordered pair `(i, i+p)` of the truth is seen exactly
once per read on average. My verifier re-derives the mean from the literal
read law `q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)` (exact `Fraction`
enumeration) for all truths at `L = 2, 3` and five truths at `L = 4`: 90
cases, all equal. A one-defect `p`-periodic truth has `D_p = 2` (the two
ordered broken pairs at the defect, distinct even at `p = L/2`), so
`mu_1 = 29/300 + 392/(225L)`.

Acceptance arithmetic (PASS): acceptance plus the `1/(4L)` deviation gives
`|D_p - 2| <= (1/2 + 1/4)/(196/225) = 675/784 < 1`, hence `D_p = 2`; if
`D_p != 2` then `196/225 - 1/4 = 559/900 > 1/2` and step 2 rejects.

## 3. Concentration (Lemma 4.1 PASS; Lemma 4.2 FAIL as stated, R-A1)

**Lemma 4.1 (PASS).** The break count is a function of the `nL` independent
substitution coordinates; one coordinate meets exactly two indicators
`(i, i+p)` and `(i-p, i)`, so McDiarmid's constant is `2` per coordinate and
`Pr[|br_p - E br_p| > 1/(4L)] <= 2 exp(-n/(32L))`. Correct.

**Lemma 4.2 (FAIL as stated).** The note states
`Pr[|C_b/n - m_b(S)| > 1/4] <= ...`, but `C_b` is the *noisy* letter count.
Its mean is not `m_b(S)`:
`E[C_b/n] = sum_a m_a(S) K(a,b) = (14/15) m_b(S) + L/60`
(rotation-invariance makes the per-read mean constant). The merged note
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
(I-VAR) states exactly `E[X_a|C_a] = L/60 + (14/15) C_a`, so the audited
record contradicts the centre used here. The proof's variance and Bernstein
exponent `3n/(8L)` are correct for the correct centre; only the stated mean
is wrong. The verifier's `[D]` letter-count line was also vacuous
(`abs(counts0[b] - counts0[b])`), so the defect was not caught by the
companion script.

The consequence is not cosmetic. For `S_0` (`L = 4000`,
`A = 3799, C = 201`) the exact mean deviations `|E[C_b/n] - m_b|` are
`933/5, 799/15, 200/3, 200/3`, all far above `1/4`. With `n` at the claimed
scale the concentration is exponentially tight, so the letter-count step
rejects the *correct* candidate `g = S_0` with overwhelming probability.
Hence **Theorem B is false as stated** (its completeness claim), and the
inference `counts(S) = counts(g)` in Theorem A is invalid.

**R-A1 (repair).** Compare with the channel image:
`mhat_b(g) = (14/15) m_b(g) + L/60`, i.e. accept iff
`|C_b/n - mhat_b(g)| <= 1/4`. The same Bernstein bound applies with centre
`mhat_b(S)`. Acceptance plus concentration gives
`|mhat_b(S) - mhat_b(g)| <= 1/2`, hence
`|m_b(S) - m_b(g)| <= (15/14)(1/2) = 15/28 < 1` and equality of the integer
count vectors. For `g` a rotation of `S` the test passes (`mhat_b(g) =
mhat_b(S)`), so Theorem B's completeness is recovered. The repair is
applied in the note (step 3, Lemma 4.2, Theorem A's counts step, Theorem B),
and in the companion script.

## 4. The deterministic step (PASS with R-A2)

Given `D_p(S) = 2`, every residue class mod `p` is constant except one, which
has exactly two changes, i.e. is a block of one letter of length `s`,
`1 <= s <= M-1`, `M = L/p`; this gives `S = C^{M-s} D^s` with
`Hamming(C,D) = 1`. With `counts(S) = counts(g)` (from R-A1) and
`counts(g) = M counts(V) + e_{a'} - e_{V_{c0}}`, the note solves
`s(e_a - e_b) = M(counts(V) - counts(C)) + (e_{a'} - e_{V_{c0}})`.

**R-A2 (repair).** The note's line "if `V != C`, the `M(counts(V) -
counts(C))` term has norm `>= 2M`" is false: distinct anagrams have equal
count vectors. Explicit case: `V = AC`, `C = CA`, `M = 3`, `D = CG`,
`S = CACACG` and `g = GCACAC` (a one-defect `AC`-periodic word); the term is
`0`, yet `D_2(S) = 2` and `S` is one defect from `(CA)^3`. The missing case
is harmless: if `counts(V) = counts(C)` the right side is `e_{a'} -
e_{V_{c0}}` of norm `2`, so `s = 1` and `S = C^{M-1}D` is one defect from
`C^M`; otherwise the original bound gives `s = M-1` and `S` is one defect
from `D^M`. (If `C` has minimal period `p' < p`, then `p' | p | L`,
`2p' <= L`, `p' <= H_max`, so the word is still in `NP1-home`.) The repair
is applied in the note.

**Exhaustive search (PASS, finite evidence).** My verifier exhausts all
binary words `L = 6..16` (5008 matching cases) and all ternary words
`L = 6..9` (1590 matching cases) with `D_p(S) = 2` and `counts(S)` equal to
the counts of a one-defect `p`-periodic `g` (primitive `V`, `2p <= L`): every
such `S` is one defect. This extends the note's binary `L = 6..12` (1124
cases) and finds no counterexample. It validates the conclusion, not the
note's proof line (which needed R-A2).

`p` is fixed by the certificate (step 1), not by the truth: the concentration
lemmas hold uniformly in `p`, so the argument applies at whatever period the
decoder emits. It shows that if steps 2-3 accept, the truth lies in
`NP1-home`; for a truth outside `NP1-home`, returning therefore needs a
concentration failure.

## 5. Imported `(P-complete)` and the `u+2` wrap (PASS; R-A4 wording)

The near-periodic Theorem 2.1 is used at `L >= 2000`, `u' = u+2 >= 5 >= 3`,
with `N_q(u') = 3150 L(u+2+ln L)` and `c_q = 3.15 x 10^11`. By (I-STAB) with
`s' = 2`, `N*(L,L,2^{-(u+2)}) <= 5 N*(L,L,2^-u)`, so
`N_q(u') <= 1.575 x 10^12 N*(L,L,2^-u)`; conversely
`N*(L,L,2^-u) >= 10^-8 L(u+ln L)` and `3150(u+2) <= 15750u` for `u >= 3`
give the same constant. The wrap error is `3 * 2^{-(u+2)} = (3/4) 2^-u
<= 2^-u`. All correct.

**R-A4 (interface).** Definition V fixes one `VERIFY_u` shared by every
branch of the selector; at this branch it is the structural tag-6 verifier
(the near-periodic note's verifier, registered tag 6). The break-rate and
letter-count tests cannot be a *new* shared `VERIFY_u`: a branch may not
change the shared verifier, and if the shared verifier were made stricter
every other branch would have to pass it too. They are correctly read as
part of `out_q`'s deterministic ABSTAIN filter before emitting the tag-6
certificate. The note's phrase "Verifier `VERIFY_pe16_u`" should say this;
the repair is applied.

## 6. Lemma 0.1 (PASS; R-A6 wording)

For a one-defect `p`-periodic word and `k <= 15`, the defect-adjacent start
set `I` has `|I| <= k`, so some `i` has both windows avoiding the defect
(`|I u (I-p)| <= 2k <= 30 < L`); then the two `k`-windows are equal and
`S notin H^(k)`, so `k* >= 16`. Correct. My verifier checks the actual
repeat for every `k = 9..15` on 2730 one-defect words (`L = 31..80`) and on
`S_0`.

**R-A6 (wording).** `NP1-home` is imported as "off at most one position".
A zero-defect word `V^{L/p}` is a proper power (`L/p >= 2`), hence not
primitive, hence not in `H_10`, so on the domain "at most one" is "exactly
one". The note now says this. Likewise the `L = 400` witness is a structural
witness only: `NP1-home` is defined for `L >= 2000`, so it is not an
`NP1-home` member.

## 7. Work (PASS)

Structural `O(L)`, break-rate one pass `O(nL)`, letter counts one pass
`O(nL)`, decoder `O(nL)` (imported). Total `O(nL)` worst case for `n >= 1`,
with exact rational comparisons on `O(log(nL))`-bit words. Length-blind
(uses `L`, `n`, `u` and the certificate, not `h` or `B`).

## 8. The instance `S_0` (PASS)

By my own code at `L = 4000`, `S_0 = (A^19 C)^200` with an extra `C` at `0`
(`V = A^19 C` has minimal period `20`):

* primitive, hence singleton own-length fibre (I-SPEC);
* `D_20(S_0) = 2`, `2p = 40 <= L`, and `p = 20 <= H_max`: `ln 4000 < 9`
  (from `e^9 > 4000`, exact rational series) and `20^2 * 9 = 3600 <= 4000`;
* `D_16(S_0) = D_16(S_18)` literally, and the rotation classes differ;
* `Phi_16(S_0) = Phi_16(S_18) != 1` by the exact BEST count
  `T_w prod_v (outdeg(v)-1)! / prod_e mult(e)!` on the 30-vertex de Bruijn
  graph (a 216-digit integer), so neither is in `E_16`; this does not even
  need the imported collision theorem;
* `R1mult` fails at the vertex `A^8` (`A^8 C` has multiplicity `200`), so
  `S_0 notin H_R1`, and under the named multiplicity reading
  `R1 = R1mult` also `S_0 notin H_V` (`L >= 100`);
* `S_0` has no `G`, so it is not `H_ACAG^bal` (whose `G` block would be at
  least `ceil(L/8) = 500`);
* not `A_dag`: the 8 unique 9-mers all have multiplicity-summed false-match
  weight `> 1/20` (minimum `18795061/2592000`). Reading caveat: the
  distinct-window sum would be `73271/2160000 <= 1/20`, so the named
  multiplicity reading of `A_dag` (anchor note Section 2,
  `W(a) = sum_j 60^{-d(w_j,a)}` over the `L` windows) is essential here;
  under that audited reading `S_0 notin A_dag`;
* `k* >= 16` (Section 6), letter counts `A = 3799`, `C = 201`.

So `S_0 in P \ E_16`, and the imported Theorem A of
[x10-pu-remainder-506.md](x10-pu-remainder-506.md) (repaired, audited
R-A1--R-A7) is used at its scope (`L` multiple of `20`,
`4000 <= L <= 4^9`). The note's `[D]` line "two-cycle block ... so no
one-defect g matches" only compares with `S_0`'s counts, not with all
one-defect `g`; the conclusion is true by the norm argument, but the script
line is not a proof of it.

## 9. Relation to merged notes

* No contradiction with [x10-remainder-506.md](x10-remainder-506.md),
  [x10-pu-remainder-506.md](x10-pu-remainder-506.md) or
  [x10-decoder-half-506.md](x10-decoder-half-506.md): the definitions of
  `P`, `U`, `T_16`, `NP1-home`, `E_16`, `k*` match, and `P = NP1-home \ A`
  (Lemma 0.1) is compatible with the merged remainder display.
* [near-periodic-final-audit-506.md](near-periodic-final-audit-506.md)
  Section 5.2 defines `H_q` with exactly one defect; the note's `NP1-home`
  agrees on `H_10` (R-A6).
* [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md)
  (I-VAR) **contradicts** the old step 3 and Lemma 4.2; this is the basis of
  R-A1, not an open conflict after the repair.
* The `CHI_u` family gate remark of the note ([x10-r1-fast-506.md](x10-r1-fast-506.md))
  is not a proof premise; the gate is `A`-else with exactly three `C`'s,
  which a one-defect `p`-periodic word with `L/p >= 2` does not satisfy.

## 10. What remains open

`T_16 \ E_16` and `U \ E_16` have no slice `(P-sound)` from this method;
`B > L` is untouched; `L < 2000` is outside the imported folding scope;
and the branch is not composed into the `X10'` selector here. The `P \ E_16`
piece gains both halves at `B = L` (Theorem A and Theorem B after R-A1), so
O5's `(P-sound)` half is closed for that piece only.

## 11. Repairs applied to the note

* **R-A1** step 3 centre `mhat_b(g) = (14/15)m_b(g) + L/60`; Lemma 4.2
  restated at `mhat_b(S)`; Theorem A's counts step and Theorem B's
  completeness adjusted.
* **R-A2** norm argument case split on `counts(V) = counts(C)`.
* **R-A3** concentration budget: letter-count union needs `(u+5) ln 2`.
* **R-A4** steps 2-3 are `out_q`'s filter; `VERIFY_u` stays the shared
  structural verifier.
* **R-A5** companion script: `[B]` checks `(u+5)`; `[D]` replaces the
  vacuous letter-count line by the exact noisy-mean computation. Recorded
  output updated.
* **R-A6** wording: zero-defect words are not primitive, so `NP1-home` is
  exactly one defect on `H_10`; the `L = 400` witness is structural only.

## 12. Exact verifier and recorded output

`python3 docs/research/verify_506_x10_pe16_audit.py`:

```
[A] per-pair break probs re-enumerated: same 29/300, diff 871/900; gap 196/225
[A] exact mean E[br_p] = 29/300 + (196/225) D_p/L by direct read-law enumeration (90 cases)
[A] one-defect D_p=2 gives mu_1 = 29/300 + 392/(225L) exactly
[B] acceptance + 1/(4L) concentration => |D_p-2| <= 675/784 < 1
[B] D_p != 2: gap - 1/4 = 559/900 > 1/2, so step 2 rejects w.h.p.
[C] u=3..59: n/32 >= (u+3)ln2 and 3n/8 >= (u+5)ln2 at n=3150(u+2) (ln2<=7/10)
[C] note [B] checks only the (u+3) form for the letter counts; the factor 8 needs (u+5)
[C] n/32 >= 98(u+2) and 3n/8 >= 1181(u+2) exactly
[D] exhaustive 'AC' L=6..16: no counterexample (5008 matching cases)
[D] exhaustive 'ACG' L=6..9: no counterexample (1590 matching cases)
[E] anagram V=AC, C=CA (V!=C, equal counts): the 2M norm bound is 0, but s=1 still gives one defect
[F] Lemma 0.1 instance check on 2730 one-defect words (L=31..80): every k=9..15 repeats
[F] S_0: every k=9..15 has a repeated window, so k* >= 16
[G] S_0, S_18 primitive => singleton own-length fibre (I-SPEC)
[G] S_0 = (A^19 C)^200 with a C defect at 0; V=A^19 C minimal period 20, 2p <= L, D_20 = 2
[G] 20^2 ln 4000 < 400*9 = 3600 <= 4000, so p=20 <= H_max
[G] D_16(S_0) = D_16(S_18) literally; classes differ
[G] Phi_16(S_0) = Phi_16(S_18) != 1 (exact BEST count, 216 digits), so not E_16
[G] R1mult fails at A^8 C (multiplicity 200), so not H_R1 and not H_V
[G] no G letter, so not H_ACAG^bal (G block would be >= 500)
[G] 8 unique 9-mers; min W = 18795061/2592000 > 1/20 (multiplicity reading) => not A_dag
[G] reading note: the distinct-window sum would be 73271/2160000 <= 1/20, so the named multiplicity reading matters
[G] letter counts A=3799, C=201, G=T=0
[G] step 3 as written rejects g=S_0: |E[C_b/n]-m_b| = 933/5, 799/15, 200/3, 200/3 > 1/4
[G] with the channel-image centre mhat_b(g) = (14/15)m_b + L/60, g=S_0 passes exactly
[H] 3*2^-(u+2) = (3/4)2^-u <= 2^-u
[H] 3150(u+2) <= 15750u (u>=3); c_q = 3.15e11, C_0 = 5c_q = 1.575e12
[H] L=400 witness: primitive one-defect 2-periodic (a structural witness only; NP1-home needs L>=2000)
all checks passed (28 recorded checks)
```

The repaired companion script of the note
(`verify_506_x10_pe16.py`) also passes and its recorded output in the note
matches it line for line (21 lines).

## Ledger

- **Question.** Independent audit of the unmerged `x10-pe16-506.md` result:
  the break-rate slice `(P-sound)` certificate for `P \ E_16` (and
  `(P-complete)` on `NP1-home`) at `B = L`, `L >= 2000`, `C_0 = c_q' =
  1.575 x 10^12`, `O(nL)`, before it is merged.
- **Result.** PASS with repairs R-A1--R-A6. The break-rate mean, gap,
  concentration, acceptance arithmetic, Lemma 0.1, the `u+2` wrap, the
  `O(nL)` accounting and the `S_0` instance all check. Lemma 4.2 and
  Theorem B are false as stated because the noisy letter count is centred at
  `(14/15)m_b + L/60`, not `m_b`; the norm argument misses the distinct-
  anagram case; the recorded `[B]` budget omits a `2^3` factor; and the extra
  tests must live in `out_q`, not in the shared `VERIFY_u`. After the
  repairs, Theorem A (`(P-sound)` for all `h = L` truths) and Theorem B
  (`(P-complete)` on `NP1-home`) stand, so `P \ E_16` gains both halves at
  `B = L`.
- **Epistemic class.** Audit note: proof review plus exact finite checks.
  The general statements remain research proofs, not Lean-checked; the
  exhaustive searches are evidence only.
- **Assumptions.** Exactly `eps = 1/20`; `B = L`, `L >= 2000`; imported
  audited notes at their scopes; four-letter alphabet; the named
  multiplicity readings of `R1` and `A_dag`.
- **Evidence.** My exact verifier (28 checks) and the repaired note verifier;
  the exhaustive searches; the merged-note cross-checks.
- **Failed approaches.** The note's original letter-count centring and its
  `V != C => 2M` norm line; a strict reading of `VERIFY_u` as branch-local.
- **Recommended next packet.** Re-audit the repaired note; extend the
  break-rate method to `U \ E_16` (isolated markers) and try it on
  `T_16 \ E_16`; compose the branch into the `X10'` selector; `B > L`.
- **Branch and commit.** `research/506-s50-x10pe16audit-20261214`, based on
  `origin/research/506-s50-x10pe16-20261214` (`9e1b022b`) with
  `origin/optimal-noisy` (`780d3273`) merged; audit note and verifier as
  above (signed commits).
