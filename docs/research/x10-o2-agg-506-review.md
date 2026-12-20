# Independent audit of the O2 aggregation note (`x10-o2-agg-506.md`) (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit**, session 50, 2026-12-20, branch
`research/506-s50-o2aggaudit-20261220`, based on
`origin/research/506-s50-o2agg-20261220` at `136efa71` with
`origin/optimal-noisy` (`91d81ce6`) merged in. The auditor wrote neither the
audited note nor its verifier. The audited objects are
`docs/research/x10-o2-agg-506.md` and `docs/research/verify_506_x10_o2_agg.py`;
the audited branch was not edited. The documented repairs below are applied
to the note and to the `O2` entry of the gap map on this audit branch only;
the audited verifier is unchanged. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(P-complete)` and `(P-sound)` on `R2_open`, `(PSOUND)`, `X8'`,
`O2` and milestone 2 remain open; no leaf is upgraded.**

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2`, `E13` and `O7` entries of
[m2-gap-map-506.md](m2-gap-map-506.md), [x10-o2-sup-506.md](x10-o2-sup-506.md)
with [x10-o2-sup-506-review.md](x10-o2-sup-506-review.md) (`R-O2S-1..4` in
force), [r2-pos-506.md](r2-pos-506.md) with
[r2-pos-506-review.md](r2-pos-506-review.md) (`R-O2P-1..9`),
[x10-o2-win-506.md](x10-o2-win-506.md) with
[x10-o2-win-506-review.md](x10-o2-win-506-review.md) (`R-O2W-1..8`),
[r2-open-506.md](r2-open-506.md) with
[r2-open-audit-506.md](r2-open-audit-506.md) (`R1-R4`), [r2-full-506.md](r2-full-506.md)
with [r2-full-audit-506.md](r2-full-audit-506.md), [r2-mass-506.md](r2-mass-506.md),
[r2-budget-506.md](r2-budget-506.md), [r2-route2-506.md](r2-route2-506.md),
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md), and
[r2-sup3-506.md](r2-sup3-506.md) for the `(DET)`/`(MAR)` conditions. Where a
note and its audit disagree, the audited (repaired) statement is used.

Companion checker written for this audit:
[verify_506_x10_o2_agg_audit.py](verify_506_x10_o2_agg_audit.py) (standard
library only; exact `int`/`Fraction` arithmetic; no floating point in any
decision; no randomness; no code shared with the audited verifier; `3771`
independent exact checks by default in about `51` s and about `27` MB peak
memory; `--slow` adds a wider `VOTE` tail grid and the exhaustive `L = 5`
factorization cases, giving `5837` checks in about four minutes and about
`53` MB peak).

## 0. Verdicts

AUDIT-STATUS quote for the `O2` entry:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2A-1..8 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | Every claim of the note's Result section, line by line, with its labels | **PASS with repairs** | R-O2A-1, R-O2A-2, R-O2A-3, R-O2A-7 |
| 2 | The `O(L)`-per-read likelihood aggregation on `R2_small`: exactly what is proved and what is not; no aggregation claimed if not achieved | **PASS** (the note claims no general aggregation) | R-O2A-4 |
| 3 | The support-recovery half `(DET)`/`(MAR)` that supplies `VOTE`'s block data | **PASS with repair** | R-O2A-6 |
| 4 | Failed approaches recorded, not used; earlier recorded approaches not retried | **PASS with repair** | R-O2A-5 |
| 5 | Scope: `O2` open, no leaf upgraded, milestone 2 not complete, no merged statement contradicted, exactly `epsilon = 1/20`, no new axiom/sorry/admit, no withdrawn claim reintroduced | **PASS** | -- |
| 6 | The verifier: rerun, non-vacuity, exact parsing, further mutations including statement-level ones | **PASS with observations** | -- |
| 7 | The gap-map update: accurate, labelled unaudited, upgrading no label; add the `AUDIT-STATUS` | **PASS with repair** | R-O2A-8 |

No item FAILs. The repairs R-O2A-1..8 are listed in §8 and are applied in
[x10-o2-agg-506.md](x10-o2-agg-506.md) and in the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) with dated notes.

## 1. The claims of the note (packet item 1)

I re-derived every theorem from the definitions and recomputed the finite
instances with my own code. The label system of the note
(**proved** / **imported audited** / **computed exact** / **open**) is used
consistently: every theorem in §7's "Proved here" list is proved in the
text, the imported items are at their recorded repaired scopes, the finite
claims are evidenced by the companion verifier, and nothing open is called
proved.

**Theorem 2.1 (middle-block factorization).** Re-derived from
`K(a,b) = (19/20) 57^{-[a != b]}` and the three index ranges
`{0}, {1..L-2}, {L-1}`; correct for every circular `g` of length `h >= L`
and every read, with no relation between `h` and `L`. My Block A checks the
identity against the direct one-read law for **all** reads at `L = 2,3,4`
and several words (including `AAAA`, a middle of multiplicity `4`) and
`L = 5` with `--slow`, and checks `sum_y q_g(y) = 1`.

**Corollary 2.2.** (a) `c_z <= 4 m_max`: for a fixed first letter there is at
most one window, of multiplicity at most `m_max`. (b) On a **simple**
`(L-1)`-profile, two windows with one middle differ in at most two
positions, so they lie in one `G_tau` component (`2 < tau`), and
`R2_small` bounds a component by three windows. Correct. The simple-profile
hypothesis is essential and the note says so in Remark 2.2': `R2_small` is
`R2_tri^m` with **arbitrary multiplicities** ([r2-sup3-506.md](r2-sup3-506.md)
§1.1), so `m_max` is not bounded by the class and only `c_z <= 3 m_max`
follows without it. My Block B checks the pair's `c_z <= 3` and the `V_4`
negative control.

**Corollary 2.3 and Theorem 2.5.** The matching form is re-derived: with a
simple `(L-1)`-profile, two windows with the same middle and the same first
(resp. last) letter would repeat an `(L-1)`-mer. The `L`-spectra of `g` are
exactly the block-permutation tuples (imported structure of
[x10-o2-sup-506.md](x10-o2-sup-506.md) §3, at its recorded repaired scope
`R-O2S-1..4`). The argmax factorization is the elementary fact that the
maximum of a sum of independent summands over a product set is the product
of the maxima; the explicit pairing rule is correct, including
`X_z != Y_z` (`F_z = sum u_{a'} v_{sigma(a')}`: pairing gives
`1 + (c-1)/57^2` against at most `2/57 + (c-2)/57^2`). My Block D checks the
**exact argmax set equality** (not only that global maximizers are locally
maximal) for abstract profiles of block sizes `2,2` and `3,2,2`, all
endpoint letters and three weight vectors, the pairing rule for four
`(X,Y)` shapes, and the word `AAAACAC` at `ell = 5` for every read.

**Theorem 3.1 (normalizer reduction).** The identity and the strict
monotonicity in `C` are correct (`d/dC (C+wA)/(C+wA') = w(A'-A)/(C+wA')^2
< 0`), and injectivity follows. The consequence "an `O(L)` aggregation
outputting the exact ratio must compute `C_{z_0}`" is an information
statement (the ratio is injective in `C`), not a lower bound for every
algorithm; the note states it as an interface consequence and no lower bound
is claimed. My Block E checks the identity, strict monotonicity and
injectivity on exact rational data.

**Theorem 4.1 (filter isolation).** Re-derived: `d(y_mid, v) >= d(z,v) -
d(z,y_mid)` and `d(z,v) >= tau-2` from `(H_v)`; the two tail events have the
stated binomial laws. The exact values at `L = 400` are
`e_1 = 1.1274084821... x 10^{-9}` and `e_2 = 4.9720824441... x 10^{-23}`; my
Block F checks them against the note's displayed digit prefixes.

**Theorem 4.2 (`VOTE`).** The coupon-collector analysis is correct
(`P(E_a) = (1/h)(361/400)(1-e_1)`, the wrong-vote probability
`q <= 57/(1200 h) + e_2`, the union bound). Three defects are repaired:
R-O2A-1 (the displayed `q <= 1/(24000 h)` is false; the correct bound is
`q <= 57/(1200 h) + e_2`, i.e. `q <= 1/24000` at `h = 1200`), R-O2A-2 (the
read-count comparison is `h^3 u >= 420000000 L/361`, so the theorem's
`h^3 >= 420000000 L/1083` is the sufficient form; the proof's two displays
had the wrong factor), and R-O2A-3 (the exact binomial tails are checked at
`h = 1200` only; for general `h` the same conclusions follow from
`n_0 p >= 20(1-e_1)`, `n_0 q <= 1.0527` and elementary Chernoff/term-ratio
bounds, which my Block F checks). After R-O2A-1..3 the theorem stands: at
`h = 1200`, `3 P(clean <= 5) + 12 P(wrong >= 6) <= 1/16 <= 1/8`, and
`n_0 = 26593 <= 296228 = floor(h^4*3/(52500*400)) <= N*(h,L,2^{-u})`.

**Theorem 5.1 (exact-middle lookup).** Re-derived: given the source middle
`z*`, `P(m = z) = (19/20)^{L-2} 57^{-d(z*,z)}` (checked exhaustively at
`L = 3,4,5` in my Block G), and the union bound over `t` queries. The
`L = 400` pins are exact (`floor(10^{20}(19/20)^{398}) = 136142871041`,
`(1/8)(20/19)^{398} > 2^{20} > 1000 L`).

**Theorem 5.2 (distance-query normalizer).** The model and the
indistinguishability core are correct: two profiles differing at one block
`z_0` (replaced by `z_0'` at distance `d +- 1`) answer every query identically
and have normalizers differing by `57^{-d} F_{z_0}(1-1/57) > 0`. R-O2A-7
records that `z_0'` must also be chosen outside `Q`, and that the argument is
clean when queries are to arbitrary `(L-2)`-mers (the note's reading of
"blocks"); with queries restricted to profile blocks, adaptivity would need
that care explicitly. My Block H instantiates the core exhaustively on a
finite model (binary alphabet, `L = 4`, `h = 3`, every read, every query set
of size `1,2`): for every query set two legal profiles agree on it and have
different normalizers. Remark 5.3 correctly disclaims realizability by
`R2_small` truths.

**The Result section, line by line.** "The one-read likelihood has an exact
middle-block factorization" (Theorem 2.1) -- correct. "`c_z <= 3` on a
simple `R2_small` profile" -- correct with the simple-profile hypothesis
stated. "the per-read maximum-likelihood choice over the block-permutation
family factorizes into independent `O(c_z)` local choices" -- correct; note
that the total cost of the local choices is `O(h)` per read, not `O(L)`, and
the note does not claim otherwise. "On the one-repeated-block class (the
pair, `V_2`, `V_4`) the endpoint aggregation `VOTE` recovers the block
permutation with failure at most `1/8` in `n_0 = 26593` reads at `h = 1200`,
which is below the audited `X5(2)` lower bound `N* >= 296228`" -- correct
after R-O2A-1..3 (`X5(2)` with `c_B = 1/52500`, audited in
[b-gt-l-audit-506.md](b-gt-l-audit-506.md)). "and is `O(nL)` time" --
correct given the exact block data (one Hamming comparison per read). "The
exact likelihood ratio still needs the normalizer `C(y)` (Theorem 3.1)" --
correct as an information statement. "Two middle-index obstructions are
proved ... the capped trie is separately `Theta(L^2)` (imported)" -- correct
after R-O2A-4. "The general `R2_small` aggregation, the `O(L)` middle-index
structure, support recovery and `(SUP')` remain **OPEN**" -- correct.

**Every ledger row.** Question: matches the packet. Result: covered above.
Epistemic class: correct (with R-O2A-3 for the general-`h` binomial step).
Assumptions: correct (exactly `epsilon = 1/20`; the scope lock; Definitions
V/P; `L >= 400`; exact block data; the two stated interfaces). Evidence: the
companion verifier, at the coverage recorded in §6 below. Failed approaches:
correct with R-O2A-5. Recommended next packet: the `O(L)` middle-index
structure and the support-recovery half -- both are exactly the open items.
Branch and commit: `research/506-s50-o2agg-20261220`, single commit
`136efa71` on `91d81ce6`, as stated.

## 2. The `O(L)`-per-read aggregation (packet item 2)

Exactly what is proved:

* an **identity**: the exact middle-block factorization of the one-read
  likelihood (Theorem 2.1), so the likelihood is computable in `O(h)` per
  read from the block table (there are `h` window occurrences);
* an **exact argmax over the block-permutation family**: the per-read
  maximum-likelihood tuple factorizes into per-block choices, total `O(h)`
  per read given the block data, with each local choice `O(c_z)` from the
  endpoint letters only (Theorem 2.5);
* a **genuine `O(L)`-per-read procedure on a subclass**: `VOTE` does one
  length-`L-2` Hamming comparison per read plus `O(1)` table work, and it
  recovers the block permutation with failure `<= 1/8` at `n_0` reads
  (Theorem 4.2), *conditional on the exact block data*.

What is **not** proved: an `O(L)`-per-read evaluation of the likelihood or
of the exact likelihood ratio on `R2_small`; the `O(L)` middle-index
structure; the normalizer; support recovery. The note claims none of these:
its verdict table says "The general `R2_small` case is **not** solved", and
`O2` stays open. The only positive `O(L)` algorithm is `VOTE`, on the
one-repeated-block class with `(H_v)` and exact block data, and it is a
consistent decision procedure, not the likelihood ratio (Remark 4.3). This
is exactly the scope claimed. R-O2A-4 corrects only the trie attribution.

## 3. The support-recovery half (packet item 3)

The note claims exactly that `VOTE` is conditional on the exact block data
`(v, X_v, Y_v)` and that obtaining them from the reads is open. That is
correct. The pointer to `(DET)`/`(MAR)` is repaired by R-O2A-6: on
`R2_tri^m` support recovery is conditional on `(DET)`, `(MAR)`, the guard
and `(I)` ([r2-sup3-506.md](r2-sup3-506.md) Theorems 7.1 and 8.1), and no
fixed `C_0` makes `(DET)`/`(MAR)` hold on the whole subclass
([r2-sup3-506.md](r2-sup3-506.md) Remark 7.1a). No support-recovery algorithm
is claimed. The note does not claim `VOTE` is a branch.

## 4. Failed approaches (packet item 4)

Each record is accurate:

* **exact-lookup middle interface** -- Theorem 5.1: `t` exact equality
  queries hit the source with probability at most `t(19/20)^{L-2}`, so
  `t = O(L)` is `2^{-Omega(L)}`;
* **distance-query exact normalizer** -- Theorem 5.2: `h` queries per read
  in the stated model, `Omega(hL)` if a query is charged `Omega(L)`;
* **capped range-DFS trie** -- `Theta(L^2)` visits (`r2-budget` Theorem 3.4
  on every `R2_small` truth, Theorem 3.1 on `R2_d2`; audited with repairs
  `R-1..R-6`), quoted not re-derived;
* **exact global likelihood ratio without the normalizer** -- Theorem 3.1:
  the ratio between two candidates differing at one block determines and is
  determined by `C_{z_0}`.

The "not repeated" list names the earlier recorded approaches: the
fixed-point contraction (`r2-mass-fp`), the constant-cap mass interface
(`r2-budget`), the two non-search interfaces (`r2-route2`), the sub-read
branches (`r2-open`), the score self-check (composition3 §5.2), the
marginal-Eulerian exact-oracle interface (`r2-pos` Corollary 4.3), the
Eulerian-constrained support step (`x10-o2-sup` §4), and the A-family
exact-window search (`x10-o2-win`). None is retried in the note: the
Eulerian material is used as structure (block multiplicities), not as a
decision device, and the exact-window kind is not computed. R-O2A-5
corrects one description: the A-family exact-window search is
**inconclusive**, not a failed approach (no computed pair refutes the
exact-window kind).

## 5. Scope (packet item 5)

* **`O2` stays OPEN**: status block, verdicts, §6 item 4 and the ledger say so; the gap-map `E13` label is `OPEN` and unchanged.
* **No leaf upgraded**: no branch, no shrinkage of `R2_open`, no `(P-complete)`/`(P-sound)`/`(SUP')`/`(PSOUND)`/`X8'` claim.
* **Milestone 2 not claimed complete.**
* **No merged statement contradicted**: the frontier is the repaired `190/333/485` at the v-pair and `253/444/646` at `V_4` (`R-O2S-3`); the `V_4` truths are in `C_506 cap R2_open` (x10-o2-sup §5, audited); `TV = 49/22500` is the r2-full form; the sub-read statement is not reused; `Psi^sharp_u` is not mentioned (the `R-O2P-4` correction is not reopened).
* **Exactly `epsilon = 1/20`**: the only channel constants are `19/20` and `1/60`.
* **No new axiom, sorry or admit**: the target branch changes only the note, its verifier and the gap map; no Lean file is touched (`git diff --stat origin/optimal-noisy...136efa71`).
* **No withdrawn claim reintroduced**: not the `TV <= 1-A^n` step, not the per-query sub-read definition, not `636/954/1272`, not `r0 <= L-1`, not the `Psi^sharp` direction.

## 6. The verifier (packet item 6)

`python3 docs/research/verify_506_x10_o2_agg.py` reruns clean:
`OK: 3571 exact checks passed`, about `1.1` s, standard library only, exact
`int`/`Fraction`, no floating point in any decision, no randomness, every
block fatal, and a mutation block that requires real checks to fail on
changed inputs.

**Exact parsing.** The checks compare exact objects: strings, `Counter`s,
`Fraction`s and exact integer numerators against denominators. Block G's note
pins are exact substrings. There is no tolerance anywhere.

**Non-vacuity: further mutations.** I ran the verifier as a black box on
mutated copies (my own driver, no shared code). Code-level mutations:
`V_BLOCK` one letter, `S`'s connector `AC -> AG`, `L = 400 -> 401`, `tau`
formula without the `-1`, `D = L//8 -> L//8+2`, `n_0` denominator `361 ->
360`, `q_hi 1/24000 -> 1/240000`, wrong-vote threshold `t = 5 -> 2`,
`c_v = 3 -> 2`, `1198 -> 1197` blocks, `c_z <= 3 -> <= 2`, `S`'s middle
profile `==` -> `!=` that of `T`, `1200 -> 1199` distinct windows,
`128 < tau`, and `n_0 <= nstar_lb -> n_0 <= 1`. Twelve of fifteen are
caught. The three survivors:

* a one-letter change of `V_BLOCK`: every structural property is invariant
  under a consistent change of `v` (I verified that even `TV = 49/22500`
  is invariant); the verifier never compares `v` with an external copy. My
  verifier pins it against the literal in the audited
  `verify_506_r2_mass.py`;
* `tau` without `-1` (`127 -> 128`): no pair is at distance `127` or `128`,
  so nothing changes. My verifier pins `tau == 127` explicitly;
* `D = L//8 -> L//8+2`: the filter-tail checks are inequalities with wide
  margins (`e_1 < 10^{-6}`, `e_2 < 10^{-20}`), so they do not pin `D`. My
  verifier pins the displayed digit prefixes of `e_1`, `e_2`.

Note-level mutations: the four pinned strings (`26593`, `1198`, `480001`,
`136142871041`) are all caught when changed everywhere; a prose change
`c_z <= 3 -> c_z <= 2` survives, which is the expected coverage limit of a
note that pins four values (it checks finite instances, not all prose).

**Coverage limits recorded** (none is a false claim):
`(H_v)` is checked for `S`, `V_2` and `V_4` but not for `T`, although the
note's §7 attributes it to "the pair" (my verifier checks `T` as well, and
it passes); Remark 2.4 says the simple `(L-1)`-profile of `V_c` is checked in
Block B, which is true for the pair but not for `V_c` (my verifier checks all
three rungs); Block C checks that every global maximizer is locally maximal,
not the exact argmax set equality; Block F checks only
`57^{-d} != 57^{-(d+1)}` and `1/(c!)^u <= 1/2^u`, not the model argument;
the wrong-vote binomial bound is checked as `12 P >= 1/4`
(`4*12*(den-num) <= den`), not as the note's `12 P >= 1/32` (the exact value
at `h = 1200` is `9.28 x 10^{-3}`, so the note's `1/32` is true; my verifier
checks it); the exact tails are checked at `h = 1200` only (my §1 R-O2A-3);
the Eulerian six matchings and two word spectra at the pair are not checked
at all (my Block C enumerates them and finds six distinct uniform spectra,
exactly two single-cycle words, equal to rotations of `S` and `T`); and
`TV = 49/22500` is not checked (my Block B2 recomputes `||R||_1 = 6272/1083`
and `(19/20)^2 ||R||_1/(2h) = 49/22500`, and validates the pointwise mixture
identity on sample reads).

## 7. The gap-map update (packet item 7)

The `O2` progress paragraph for this packet is accurate except for one
sentence (R-O2A-8): it says the note proves "`c_z <= 3` on `R2_small` at
`L >= 400`", but Corollary 2.2(b) also needs the simple `(L-1)`-profile
hypothesis (without it only `c_z <= 3 m_max` holds, and `R2_small` allows
arbitrary multiplicities). The rest matches the note: the factorization, the
argmax factorization, `VOTE` at `26593` reads below `X5(2) = 296228`, the two
middle-index obstructions, the imported capped trie, and the open items. The
paragraph is headed **UNAUDITED**, says "this is a progress note, not an
audit, and it upgrades no label", and does not change the `O2`/`E13` labels
(both remain `OPEN`). The `AUDIT-STATUS` quote of §0 is added to the `O2`
entry.

## 8. Repairs (R-O2A-1..8)

| Repair | Where | Change |
|---|---|---|
| R-O2A-1 | [x10-o2-agg-506.md](x10-o2-agg-506.md) Theorem 4.2 proof | `q <= ... <= 1/(24000 h)` corrected: `q <= 57/(1200 h) + e_2`, and `q <= 1/24000` at `h = 1200`. The old last bound is false by a factor `h`. |
| R-O2A-2 | Theorem 4.2 proof | The read-count comparison is `h^3 u >= 420000000 L/361`; the theorem's `h^3 >= 420000000 L/1083` is the sufficient form for `u >= 3`, and the arithmetic `L >= 474` is correct for it. |
| R-O2A-3 | Theorem 4.2 | The exact binomial tails are checked at `h = 1200`; the general-`h` conclusions are supplied by elementary Chernoff/term-ratio bounds and are checked in the audit verifier. |
| R-O2A-4 | §0 verdict 2, §5.3 | The `R2_small` trie obstruction is `r2-budget` Theorem 3.4 (Theorem 3.1 is `R2_d2`), and it holds on one constructed read per truth, not on every read. |
| R-O2A-5 | §1.3, ledger | The A-family exact-window search is inconclusive, not a failed approach. |
| R-O2A-6 | §6 item 3 | Support recovery on `R2_tri^m` is conditional on `(DET)`, `(MAR)`, the guard and `(I)`, not just `(DET)`/`(MAR)`. |
| R-O2A-7 | Theorem 5.2 proof | `z_0'` must also be outside `Q`; the model reads "block" as an arbitrary `(L-2)`-mer, for which the transcript argument is clean. |
| R-O2A-8 | `O2` entry of [m2-gap-map-506.md](m2-gap-map-506.md) | `c_z <= 3` is qualified by the simple-profile hypothesis. |

## 9. What this audit does not do

It does not re-audit the imported machinery (`X5(2)`, the pair and its
membership, `TV`, `R2_small`, the Eulerian block theorem, the capped trie,
`(SUP')` on `R2_pair`); it takes them at their recorded repaired status. It
constructs no branch, proves no lower bound for general `O(nL)` algorithms,
and does not touch `(PSOUND)`, `X8'`, `O2` or milestone 2.

## Ledger

**Question.** Is the O2 aggregation note `x10-o2-agg-506.md` (session 50,
branch `research/506-s50-o2agg-20261220`) correct at exactly
`epsilon = 1/20`, does it respect the scope lock, and does it claim only
what it achieves?

**Result.** PASS with repairs R-O2A-1..8, applied. The note's core results
hold: the exact middle-block factorization, the `c_z` bound on simple
`R2_small` profiles, the matching form, the per-read argmax factorization,
the normalizer reduction, the filter isolation, the `VOTE` sample bound on
the one-repeated-block class (conditional on exact block data), and the two
middle-index obstructions. The repairs correct two false displayed bounds
(`1/(24000 h)` and the `u` in the `h^3` condition), supply the general-`h`
binomial step, correct the trie attribution and statement, qualify the
support-recovery conditions, and record the A-family search as
inconclusive. The general `R2_small` aggregation, the `O(L)` middle-index
structure, support recovery and `(SUP')` remain **OPEN**; `O2` stays
**OPEN**; no leaf is upgraded.

**Epistemic class.** Independent audit of a research note: re-derivations
plus an independent exact finite verifier. Agreement is not a proof
promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; Definitions V
and P; `L >= 400` for the `R2_small` statements; the exact block data for
`VOTE`; the exact-lookup and distance-query interfaces as stated.

**Evidence.** [verify_506_x10_o2_agg_audit.py](verify_506_x10_o2_agg_audit.py)
(`3771` exact checks by default, about `51` s and `27` MB; `5837` with
`--slow`, about four minutes and `50` MB); the re-derived arguments of
§1-§5; the mutation matrix of §6.

**Failed approaches.** None of my own; the audited note's failed approaches
are covered in §4. I did not attempt a branch construction. My first clean
tail check was too weak (it used a valid but useless `p_lo` whose mean is
`1/60` instead of `20`) and was replaced by the sharp bound; this is recorded
for completeness.

**Recommended next packet.** As in the audited note: (a) an `O(L)`-query
Hamming near-neighbour structure at the `(L-2)` level on `R2_small` (which
would combine with Theorem 2.1 into the exact normalizer), or a lower bound
for a class wider than the two of §5; (b) the support-recovery half
`(DET)`/`(MAR)`/guard/`(I)` that supplies `VOTE`'s block data.

**Branch and commit.** `research/506-s50-o2aggaudit-20261220`, based on
`origin/research/506-s50-o2agg-20261220` (`136efa71`) with
`origin/optimal-noisy` (`91d81ce6`) merged; see the tip commit for this
review, the independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2A-1..8 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
