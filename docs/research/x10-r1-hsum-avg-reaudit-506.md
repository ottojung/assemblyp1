# Focused re-audit of the R-HA1-R-HA9 repairs (hsumavg note, #506 milestone 2, exactly `eps = 1/20`)

Status: **independent re-audit; the author of this re-audit wrote none
of the audited note or its audit.** Re-audited note:
[x10-r1-hsum-avg-506.md](x10-r1-hsum-avg-506.md) with the nine repairs
R-HA1-R-HA9 applied by
[x10-r1-hsum-avg-audit-506.md](x10-r1-hsum-avg-audit-506.md) (branch
`origin/research/506-s50-hsumavgaudit-20261215`, `59e150a9`; the audit
branch is a descendant of `origin/optimal-noisy` at `54e7d6ee`, and
`origin/optimal-noisy` has advanced since). Re-audit branch
`research/506-s50-hsumavgreaudit-20261215`, based on
`origin/research/506-s50-hsumavgaudit-20261215`. Independent checker:
[verify_506_x10_r1_hsum_avg_reaudit.py](verify_506_x10_r1_hsum_avg_reaudit.py)
(standard library only; exact integers/`Fraction`s; no floating point in
any decision; no randomness; **109,840 exact checks**; written from the
definitions, sharing no code with either earlier verifier).

Scope lock honored: exactly `eps = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start
oriented reads of common length `L`, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. This re-audit works only at the slice
`h = L = B`, `R1 (3C)`. No other noise rate is considered; no general
lower bound and no milestone completion is claimed.

## 0. Verdicts

| # | Repair (as applied by the audit) | Verdict | Short reason |
|---|---|---|---|
| R-HA1 | LOCAL-FAIL hypothesis uses the gaps condition `a, L-1-a >= R`, covering `R = B0 = 2000`, `L = 12000` | **PASS with later-use repairs R-HA1'** | The theorem is true and proved with the weaker condition; two later sentences and the gap map still used the old `R <= L/7` reading and are repaired here. |
| R-HA2 | `S2 >= 1475/18` gives `Var(Y) >= 0.84 S2^2`; `S2 >= 81` does not | **PASS** | Exact: `13/S2 <= 234/1475 <= 4/25`, but `1 - 13/81 = 68/81 < 21/25`. |
| R-HA3 | RES-FAIL case 2 displays the event actually proved, `max_r Dbar_r > 0` | **PASS** (one remark) | `Dbar_r/sigma_r = X_r - tau_r` exactly; strict `max X > sup tau` gives a positive competitor. |
| R-HA4 | RES-FAIL failure stated along a subsequence | **PASS** | The theorem and the ledger both say it; the case split is a genuine disjunction. |
| R-HA5 | SPECTRUM-FAIL count `L - 2 - 2 B0` | **PASS** | `7998` at `L = 12000`, `B0 = 2000`; the old display gave `7999`. |
| R-HA6 | Spectrum consequence: statistics "identically distributed, not merely equal in mean" | **FAIL** | Not proved; the stated reason is invalid, and the claim is false at a scaled instance. Repaired here as R-HA6' to a conditional statement. |
| R-HA7 | §6 says the argmax screen fails, not that the spike residue cannot be identified | **PASS** | Matches what Theorem RES-FAIL proves. |
| R-HA8 | Sudakov separation constant renamed `alpha_0` | **PASS** | No collision with the spike lag `a0` remains. |
| R-HA9 | Ledger qualifies the residue gap `Theta(1/ell)` by `ell_min/ell_max >= 1/2` | **PASS in the note; gap map repaired** | The lower bound is not derivable without the ratio condition; the gap map still said it unqualified. |

Summary: eight of the nine repairs are correct as applied; R-HA6 is not
and is withdrawn here. Four later uses of the pre-R-HA1 reading survived
(three in the note's own summary sentences, one in the gap map), and one
each of the pre-R-HA4 and pre-R-HA9 readings (both in the gap map); they
are repaired on this branch. No theorem of the note is refuted.

## 1. Method

- Every one of the nine repaired statements was redone from the
  definitions in my own words before the applied text was compared with
  it; the author's verifier and the audit's checker were not used as
  evidence for any statement.
- Exact checks use `Fraction`/integers only. Floats appear nowhere in a
  decision. Finite instances are labelled evidence for those instances;
  the universal statements are argued in prose.
- "Later use" means every other sentence of the note (verdict table,
  sections 2-7, ledger) and the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md) that cites the note. No
  document other than this re-audit and the gap map cites it
  (`grep -r hsum-avg docs/`).
- Only the repairs are re-audited. The audit's re-proofs of LOCAL-FAIL,
  RES-ID, RES-GAP, RES-VARLO, RES-VARUP, SPECTRUM-FAIL and its import
  table are not re-repeated here; where a repair touches an import
  (`(S-CCK)`, `(S-BT)`, `(S-SUD)`, `(I-R1)`) I checked the use against
  the statement in [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §1 and
  §3.3.

## 2. R-HA1: LOCAL-FAIL scope (PASS, later uses repaired)

**Repaired statement (note §2.1).** Lemma SUBSTR: for `L >= 14`, `R >= 1`,
`x = 1`, `a = floor(L/3)`, `a' = floor(L/2)` adjusted so that
`a, a', L-1-a, L-1-a' >= R` (in particular when `R <= L/7`),
`W_R(S) = W_R(S')`. Theorem LOCAL-FAIL is restated with the same
alternative hypothesis.

**My proof.** Let the `C`-set be `{0,1,1+a}`. A length-`R` window meeting
the adjacent pair `{0,1}` starts in `[1-R, 1]`; one meeting the third
`C` at `p = 1+a` starts in `[p-R+1, p]`. These ranges are disjoint
cyclically exactly when `p > R` and `p < L-R+1`, i.e. `a >= R` and
`L-1-a >= R`. Inside the pair range the patterns are: one single `1` at
offset `0`, one at offset `R-1`, and one double `{d,d+1}` for each
`d = 0..R-2` (`R+1` windows); the isolated `C` gives one single `1` at
each offset `0..R-1` (`R` windows); the remaining `L-2R-1` windows are
all zero, and the condition itself gives `L-2R-1 >= 1`. Hence the window
multiset depends only on `(L,R)` and on the cluster types (one adjacent
pair, one isolated `C`), which `S` and `S'` share. `R <= L/7` with these
specific `a, a'` indeed implies the condition (`floor(L/3) >= L/7` and
`L-1-floor(L/3) >= L/7` for `L >= 14`).

**Exact checks** (checker [A]). At `L = 12000`, `x = 1`, `R = 2000`
(where `7R > L`) the window multisets of `a = 4000` and `a' = 6000`
agree, as they do at `R = 9`; the weight profile is
`{0: 7999, 1: 2002, 2: 1999}` for both, matching
`L-2R-1`, `R+2`, `R-1`. For every `L = 14..32` and every `R` with valid
splits, all splits `a` with `a, L-1-a >= R` give the same window multiset
(2,439 split instances, 1,323 of them with `R > L/7`). With `a < R` the
multisets can differ (`L = 30`, `R = 5`, `a = 3` against `a = 10`), so
the condition is not decorative. `R <= L/7` implies it for the lemma's
`a, a'` for every `L = 14..499`.

**Later uses.** §2.2 and §5 use the instance at `R = 2000` or a window
radius `<= 2000`; verifier [A] checks it. Three sentences did not match:
- §2.1 scope paragraph said the lemma does not address `R > L/7`; the
  repaired lemma covers `R` up to the large gaps (`~L/3`). Repaired to
  `R > L/3`.
- §2.2 said pair counts at lags `d <= R` are radius-`R` features; a pair
  at lag `d` is a window feature of length `d+1`. Repaired (the instance
  is still covered: `4000 >= 2001`).
- The ledger still said "`R <= L/7`, including peak lags"; the gap map
  still said "`R <= L/7`, including peak lags `<= 2000`". Both repaired.
No sentence now claims the `R = B0` instance is covered by `R <= L/7`.

## 3. R-HA2: the Fourier constant chain (PASS)

**Repaired statement (note §2.3).** From `Var(Y) >= S2^2 - 13 S2` and
`S2 >= 59L/3600 >= 1475/18` (`L >= 5000`) follows
`Var(Y) >= (21/25) S2^2 = 0.84 S2^2`; `S2 >= 81` alone gives only
`68/81 < 0.84`.

**My proof.** `13/S2 <= 13*18/1475 = 234/1475`, and
`234/1475 <= 4/25` iff `234*25 <= 4*1475` iff `5850 <= 5900`. Hence
`Var(Y) >= S2^2(1 - 4/25) = (21/25) S2^2`. At `S2 = 81`:
`1 - 13/81 = 68/81`, and `68/81 < 21/25` iff `1700 < 1701`. The function
`S2 |-> 1 - 13/S2` is increasing for `S2 > 0`, so the bound holds for
every `S2 >= 1475/18`, not only at the endpoint. Also
`S2 = sum_t sigma_t^2` with `sigma_t^2 in {59/3600, 19/400}` is at least
`59L/3600` (the three `C` positions only increase it), so the input
inequality is right.

**Exact checks** (checker [B]): `59*5000/3600 = 1475/18`,
`13/(1475/18) = 234/1475 <= 4/25`, `1 - 234/1475 = 1241/1475 >= 21/25`,
`68/81 < 21/25`, and `S2^2 - 13S2 >= (21/25)S2^2` at sampled
`S2 = 1475/18 + k`.

**Later uses.** The ledger and §2.3 quote only the repaired chain; no
sentence uses `S2 >= 81`.

## 4. R-HA3: RES-FAIL case 2 event display (PASS)

**Repaired statement (note §4.3).** Case 2 concludes
`Pr[max_r Dbar_r > 0] -> 1`, with the comparison from
`X_r = (Dbar_r - E Dbar_r)/sigma_r` and `tau_r = (E Z_{r*} - E Z_r)/sigma_r`.

**My proof.** `E Dbar_r = E Z_r - E Z_{r*} = -tau_r sigma_r`, hence
`Dbar_r/sigma_r = X_r - tau_r` exactly. If `max_r X_r > sup_r tau_r`
then for a maximiser `r1`,
`Dbar_{r1}/sigma_{r1} = X_{r1} - tau_{r1} > sup_r tau_r - tau_{r1} >= 0`.
The Gaussian comparison gives `max X > sup tau` with probability
`-> 1`: Sudakov gives `E max G -> infinity`, Borell-TIS gives
`max G >= (1/2) E max G` except with probability
`2 exp(-(E max)^2/8) -> 0`, and `(1/2) E max G > sup tau` eventually
because `sup tau = O(1)`. The CCK transfer is inside its audited scope
(`Q = s-1 <= L`, `m_reads >= L ln L`, `(I-R1)` moments, exactly as in
[x10-r1-bounded-506.md](x10-r1-bounded-506.md) §3.3). Since
`Dbar_{r*} = Z_{r*} - Z_{r*} = 0`, a positive competitor makes `r*`
non-maximal, so `argmax != r*`.

**Remark (not part of R-HA3).** The sentence "the transfer error is
`<= 1/8`" is true but by itself gives only probability `>= 7/8`, not
`-> 1`. The error bound of the bounded note §3.3 is
`C_CCK{n^{-1/8} 12 log^{7/8}(Qn/gamma_e) + n^{-1/2} log^{3/2}(...) u + gamma_e}`
with `n = m_reads = ceil(C0 L(3+ln L))` and `gamma_e = e^{-6}/(2C_CCK)`
fixed: the first two terms tend to `0` for fixed `C0, C_CCK`, but the
third is the constant `C_CCK gamma_e = e^{-6}/2`. So the quoted bound
yields `Pr[max X > sup tau] >= 1 - e^{-6}/2 - o(1)`, and the literal
`-> 1` needs the CCK error to vanish, e.g. a length-dependent
`gamma_e = L^{-1/2}` (the `gamma_e^{-1/4}` factor then contributes
only `L^{1/8}`). This does not affect the theorem's use - a constant
exceeding the stage allocation `1/128` suffices - but the displayed
`-> 1` is stronger than the constant-`gamma_e` bound.

**Exact checks** (checker [C]): the identity on exact rational samples
(with `E Dbar = -tau sigma`), the implication `max X > sup tau` over a
grid of `X, tau` values, and the counterexample to the old display:
`tau = (1,1)`, `Dbar/sigma = (1,-1)` satisfies `max_r Dbar_r/sigma_r >= tau_r`
for every `r` yet no competitor is positive. Strictness is needed:
`max X = max tau` with `Dbar/sigma = (1,0)` gives `Dbar_2 = 0`.

**Later uses.** The theorem's statement (`argmax != r*`) and the ledger
agree; the old display survives only inside the explanatory annotation
that marks it as not the event proved.

## 5. R-HA4: subsequence quantifier (PASS)

**Repaired statement.** Theorem RES-FAIL: "for all sufficiently large
`m` in a subsequence (depending on the step choice)"; ledger: "fails at
branch scale on a subsequence of the family `L = m2^m`".

**My proof.** Along any subsequence of `m` with `ell -> infinity`,
either `ell/ln L -> infinity` along a further subsequence (case 1) or
`limsup ell/ln L < infinity`, in which case `ell <= K ln L` on an
infinite subsequence for a fixed `K` (case 2). A subsequence suffices to
refute uniform success: if the failure probability is `>= 1/4` (or
`-> 1`) along infinitely many `L`, no single algorithm succeeds on all
`L` with the claimed probability. The proof of each case is only used on
that subsequence.

**Exact checks** (checker [D]): the note contains the subsequence
qualifiers in the theorem and the ledger; on rational sequences, the
disjunction "`r_m > K` infinitely often or `r_m <= K` infinitely often"
is exhibited for `r_m = m` (case 1 only), `r_m = 1+1/m` (case 2 only)
and an alternating sequence (both).

**Later uses.** The summary table, §4.3 and the ledger all say
"subsequence". The gap map said "on `L = m 2^m`" without the
qualifier; repaired.

## 6. R-HA5: SPECTRUM-FAIL candidate count (PASS)

**Repaired statement (note §3).** There are `L-2-2B0 = Theta(L)`
candidates `g_a` with `a, L-1-a > B0`.

**My proof.** The admissible integer `a` are `B0+1 <= a <= L-2-B0`,
i.e. `(L-2-B0) - (B0+1) + 1 = L-2-2B0` values. Each has all gaps
`>= B0+1 > 9`, so Lemma SUBSTR at `R = 9` applies to all of them, and
each is the spike configuration of an `R1 (3C)` truth.

**Exact checks** (checker [E]): at `L = 12000`, `B0 = 2000` the count is
`7998 = L-2-2B0`, and `7999 = L-2B0-1`; the formula is checked at
several other `(L,B0)`; at `L = 40`, `B0 = 10` all admissible splits have
the same 9-window multiset.

**Later uses.** The proof and the gap map ("`Theta(L)` splits") agree.

## 7. R-HA6: identical distributions (FAIL, repaired as R-HA6')

**Repaired statement (note §3 consequence).** "Any generation rule whose
candidate set is determined by radius-`<=2000` features and the 9-mer
spectrum has the same output distribution under every truth of the split
family", justified by "these statistics are identically distributed, not
merely equal in mean: the true local window multisets agree at every
radius used, and the channel acts positionwise".

**Why the stated reason is invalid.** Equal true window multisets give
equal means of window functions (Theorem LOCAL-FAIL (i)), not equal
laws. The channel is applied once to the whole read; overlapping windows
share observed bits, so the joint law of the observed window multiset is
not a function of the multiset of true windows.

**Exact counterexample** (checker [F]). At `L = 12`, `R = 2`,
`x = 1`, `S` with gaps `(1,4,7)` and `S'` with `(1,5,6)`
(`min gap = 4 = 2R`), the true 2-window multisets agree and the expected
observed counts agree for every pattern, but the laws of the observed
2-window multiset differ: total variation
`10063571/328050000000 > 0` (exact; uniform-start read law, exact
`Fraction`s over all `2^12` reads and all rotations). The mechanism -
overlapping windows sharing channel bits - does not depend on the
scale; only `R = 2` at `L = 12` is in the checker.

**The matching regime.** At `L = 30`, `R = 5`, gaps `(1,10,19)` against
`(1,15,14)` (first minimum gap `10 = 2R`, second `>= 2R`), the first and
second moments of `N_{0^R}` agree and the third differs (checker [F];
the moment engine is validated against the exact brute-force law at
`L = 12`).

**What is true at the branch instance.** Since the union of two windows spans at
most `2R <= min(a,c) = 4000`, every second moment of every radius-`R`
window count agrees at the explicit pair (by the span argument; not
machine-checked at `L = 12000`); the first moment at which a
difference can appear is the third (`3R = 6000 > 4000`). Whether it does
at `L = 12000` is not settled here. What is settled: the claimed
distribution equality is unproved, and false as a general implication.

**Later uses and repair.** The note's own §2.1 scope paragraph says the
lemma does not prove the full distributions identical, contradicting the
R-HA6 annotation. In this branch the annotation is replaced by the true
mean statement and the consequence is made conditional (R-HA6').

## 8. R-HA7: section 6 wording (PASS)

**Repaired statement.** "§4 shows the argmax screen from them fails at
branch scale" instead of "the spike residue cannot be identified from
them".

**My proof.** The residue theorems prove: argmax failure for
`ell -> infinity` in the FFT-feasible regime (cases 1-2), and a cost
obstruction for `ell = O(1)`. Neither says the spike residue cannot be
identified by some other function of the residue sums. "Argmax screen
fails" is exactly the proved content.

**Exact checks** (checker [G]): the refuted phrase is gone, the repaired
phrase is present, and the theorem is about `argmax_r Zbar_r != r*`.

**Later uses.** No sentence re-asserts the refuted form.

## 9. R-HA8: Sudakov constant rename (PASS)

**Repaired statement.** The separation constant is `alpha_0^2 = c_*/C_V`;
`a0` remains the spike lag.

**My proof.** The rename is consistent: `Var(G_r - G_{r'}) >= c_*/C_V`
follows from RES-VARLO in the numerator
(`Var(Zbar_r - Zbar_{r'}) = Var(Z_r - Z_{r'})/m_reads`) and RES-VARUP in
the denominator, and Sudakov is applied with pairwise variance
`>= alpha_0^2`. `alpha_0 > 0`.

**Exact checks** (checker [H]): `alpha_0^2` and `c_S alpha_0` occur; no
`=: a0^2` and no `c_S a0` remains. All other `a0` occurrences are the
spike lag.

## 10. R-HA9: residue gap qualification (PASS in the note; gap map repaired)

**Repaired statement (note ledger).** The gap `Theta(1/ell)` holds "on
the family, where `ell_min/ell_max >= 1/2`".

**My proof.** On `L_m = m 2^m`, `s = 2^m`, the class sizes are `m-1` and
`m`, so `ell_min/ell_max = (m-1)/m >= 1/2` for `m >= 2`. RES-GAP's lower
bound is
`E Z_{r*} - E Z_r >= [d0^3 (ell_min/ell_max) - 10 y0 d0^2]/ell_min`;
with `ell_min/ell_max >= 1/2` the bracket is at least
`d0^3/2 - 10 y0 d0^2 = 98/375`, and the upper bound is
`Gamma/ell_min = (1078/1125)/ell_min`.

**Exact checks** (checker [I]): `Gamma = 1078/1125`, `98/375`,
`2(m-1) >= m` for the family, the bracket for every
`ell_max = ell_min..2 ell_min` and `ell_min = 4..199` (20,090 pairs), and
the failure without the condition: at `ell_min = 10`, `ell_max = 100`
the bracket is negative, so the displayed lower bound is not derivable
from the hypotheses alone.

**Later uses.** The note's ledger is qualified; the gap map still said
"with gap `Theta(1/ell)`" unqualified and is repaired.

## 11. Gap-map entry

The O3 entry citing the note was checked against all nine repairs. Three
phrasings still used the pre-repair forms and are repaired on this
branch: "`R <= L/7`, including peak lags `<= 2000`" (R-HA1), "fails at
branch scale on `L = m 2^m`" (R-HA4), "with gap `Theta(1/ell)`"
(R-HA9). The entry's conclusion ("No leaf changes status; O3 stays
OPEN") is unchanged and correct: nothing here closes O3 or settles
`H_SUM^eta`.

## 12. Ledger

- **Question.** At the slice `h = L = B`, `R1 (3C)`, exactly
  `eps = 1/20`: are the nine repairs R-HA1-R-HA9 that the audit applied
  to [x10-r1-hsum-avg-506.md](x10-r1-hsum-avg-506.md) and its gap-map
  entry true, proved, consistently used afterwards, and free of the
  refuted forms?
- **Result.** Eight of nine are PASS (R-HA1, R-HA2, R-HA3, R-HA4,
  R-HA5, R-HA7, R-HA8, R-HA9). **R-HA6 FAILs**: the claim that the
  radius-`<=2000` statistics are identically distributed under the split
  family is not proved, its stated reason is invalid, and it is false at
  a scaled instance (`L = 12`, `R = 2`, exact total variation
  `10063571/328050000000 > 0`); it is withdrawn here. Later uses of the
  pre-repair forms were found in the note (§2.1, §2.2, ledger) and in
  the gap map (R-HA1, R-HA4, R-HA9) and repaired. No theorem of the note
  is refuted; `H_SUM^eta` is unchanged; no leaf changes status; O3 stays
  OPEN. No general lower bound and no milestone completion is claimed.
- **Epistemic class.** Independent research re-audit, with exact finite
  checks (109,840) and re-proved mathematics. Not a Lean/kernel check;
  no lower bound. The counterexample to R-HA6 is an exact finite
  computation at a scaled instance; its extension to the branch
  instance is not claimed.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`; the note's imports at their audited scopes
  ((I-C3), (I-PEAK), (I-CHI), (I-VAR), (I-R1), (I-KINDS),
  (I-EQUIV-BLOCK), (S-BE), (S-CCK), (S-BT), (S-SUD)); standard word-RAM
  with kind (ii) FFT accounting.
- **Evidence.** The re-proofs of §§2-10; the exact checker
  [verify_506_x10_r1_hsum_avg_reaudit.py](verify_506_x10_r1_hsum_avg_reaudit.py)
  (109,840 checks); `python3 scripts/check-research-docs.py` passes;
  `git merge-tree --write-tree origin/optimal-noisy HEAD` exits 0 at the
  branch tip.
- **Failed approaches.** Treating equal true window multisets as equal
  distributions (refuted exactly); using `S2 >= 81` for the `0.84`
  bound (refuted exactly); using `R <= L/7` to cover the `R = B0`
  instance (refuted by the audit, still quoted in four later
  sentences); bounding the residue gap below without
  `ell_min/ell_max >= 1/2`.
- **Recommended next packet.** (a) Decide the in-scope distribution
  question for R-HA6: either prove the observed radius-`<=2000` window
  laws differ at `L = 12000` (the third-moment computation is the first
  possible witness) or find a correct argument for the consequence
  paragraph. (b) The `ell = O(1)` residue regime remains the only
  residue regime not closed: an `O(L)` exact algorithm for bounded-size
  grouping outside kinds (i)-(iv), or an EQUIV-strength proof for
  bounded-size residue/folded sums. (c) A length-`h` accepting
  certificate for `B > L` and `X9'` on `R1reg \ W_R1` remain the O3
  fronts.
- **Branch and commit.** `research/506-s50-hsumavgreaudit-20261215`,
  based on `origin/research/506-s50-hsumavgaudit-20261215`
  (`59e150a9`), whose merge-base with `origin/optimal-noisy` is
  `54e7d6ee`; signed commits (Otto Jung, GPG `-S`, co-authored by the
  managed agent identity); pushed to origin and verified with
  `git ls-remote`; no merge into `main` or any other branch; no GitHub
  post.
