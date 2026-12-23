# Independent audit: x10-o7-variance-506 (variance-aware KL lower bound for the `B = L` reversal pair)

Status: **independent audit note.** Session 51, 2026-12-23. Branch
`research/506-s50-o7varianceaudit-20261223`, based on
`origin/research/506-s50-o7variance-20261223` at
`207fd25d078093af88cedc0b07ea625febebb40b`; `origin/optimal-noisy` at
`ec3aa7aa` is merged into it first (clean auto-merge; both sides of the
gap-map entry kept). Overall **PASS with repairs**.

Target (read from scratch; I did not write it):

- [x10-o7-variance-506.md](x10-o7-variance-506.md)
- [verify_506_x10_o7_variance.py](verify_506_x10_o7_variance.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, the estimator gets neither `h` nor
`B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the
O7/E27 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-klbound-506.md](x10-o7-klbound-506.md) and
[x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md)
(R-O7KL-1--R-O7KL-4); [x10-o7-combined-506.md](x10-o7-combined-506.md) and
[x10-o7-combined-506-review.md](x10-o7-combined-506-review.md)
(R-O7CO-1--R-O7CO-4); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, `C_BL = 3 x 10^14`, `c_= = 10^-8`); the interface
[composition3-promise-506.md](composition3-promise-506.md) §3.2 (Definition
P/V) and [x10-o7-interior-506.md](x10-o7-interior-506.md) (Theorem 1
antipodal membership, Theorem 4 ZC interior mean-blindness, as cited).

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_variance_audit.py](verify_506_x10_o7_variance_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision),
and takes different routes from the target: the read law in scaled integer
form `q_x(y) = mass_x(y)/(h 60^L)`, `mass_x(y) = sum_w D_w(x) 57^{d(y,w)}`;
block variances both by enumerating the block's exact letter law and by a
term-by-term covariance count; the partition rebuilt from its written
specification; the Donsker-Varadhan supremum checked in exact quadratic-surd
arithmetic (`D = sqrt(C^2 + 2aC beta)`). Run:
`OK (x10-o7-variance-506 audit, 5576 checks)`, about 20 s, also run under
`ulimit -v 1500000` (peak well under 1.5 GB).

Packet verifier:

- `python3 docs/research/verify_506_x10_o7_variance.py` ->
  `OK (x10-o7-variance-506, 6528 checks)` (about 4 s);
- `--mutate` -> `OK (x10-o7-variance-506, mutations included: 9 caught)`;
- per block: `[A] 16`, `[B] 69`, `[C] 5016`, `[D] 246`, `[E] 918`, `[F] 263`
  (matches §8 of the note);
- after the repairs R-O7VA-3--R-O7VA-7: the same counts (`6528` / `9`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The variance-aware refinement (Bernstein/Bennett per colour class with the exact conditional variance of the 16-state hidden chain, or local expansion of the pair-count law) is correct: every hypothesis, the martingale increments, the conditional variance bounds | **PASS with repairs** (R-O7VA-1; the named conditional-variance route is not attempted, see §1) |
| 2 | The explicit constant improvement (old vs new) is correctly derived; the antipodal-family `E_i[z]` fluctuation is correctly controlled or honestly left open | **PASS with repairs** (R-O7VA-1, R-O7VA-7) |
| 3 | Checked against ZC and Definition P/V at the benchmark budget; no retry of ruled-out classes; no O7 closure claimed | **PASS** |
| 4 | O7/E27 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier: reruns and is pinned/non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7VA-3--R-O7VA-6; audit verifier 5576 checks) |

AUDIT-STATUS: <<Independent audit `o7varianceaudit-20261223` ([x10-o7-variance-506-review.md](x10-o7-variance-506-review.md) §0): overall **PASS with repairs** (R-O7VA-1--R-O7VA-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`). Target verifier rerun `OK (x10-o7-variance-506, 6528 checks)` and `--mutate` `OK (x10-o7-variance-506, mutations included: 9 caught)` after the repairs (counts unchanged); independent verifier [verify_506_x10_o7_variance_audit.py](verify_506_x10_o7_variance_audit.py), `OK (x10-o7-variance-506 audit, 5576 checks)`, no shared code. Item 1 **PASS with repairs** (the exact variance `Var_x[z] = 2aL+c_0`, the Bennett-per-block mgf bound and the Donsker-Varadhan chain are correct; R-O7VA-1: the antipodal conditional proposition needs the block-variance sum, not `Var_i[z]`, as its hypothesis; the Freedman/conditional-variance route is recorded as not attempted); item 2 **PASS with repairs** (old `1/4` vs new `a/8`, `a/4`, `liminf a^2/kappa = 1388.169...` re-derived; R-O7VA-7: the verifier's `9/16` antipodal constants are replaced by the note's `a^2/(4kappa) = 347.04...` and by `a^2/(4R_0^2) < 1/4`); item 3 **PASS** (ZC means recomputed as zero, no Definition P/V label changes since no certificate is built, benchmark budget `C_BL N* > 6.9 x 10^11`, no ruled-out class retried); item 4 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 5 **PASS with repairs** (counts pinned and blocks substantive; R-O7VA-3: the block-variance helper counted zero covariances at distance two; R-O7VA-4: the sampled `t` was outside the mgf range; R-O7VA-5: the limit pin used `4R_0` instead of `beta`; R-O7VA-6: a tautological `c_0` check).>>

## 1. Item 1: the variance-aware refinement

**PASS with repairs (R-O7VA-1).** I re-derived the chain and recomputed the
finite claims with my own code.

- **Local decomposition (Lemma 2.1).** `z = sum_j f(Y_j,Y_{j+1})` and the
  terms are `2`-dependent under `P_i` (independent `Y`'s), so two terms are
  uncorrelated exactly when their index pairs are disjoint, i.e. at circular
  distance at least `2`; the covariance sum is `2 sum_j G_3(U_j,U_{j+1},U_{j+2})`
  (the second neighbour is the reindexed first). I re-derived this and
  checked it against the exact `P_i` law by brute force at `h = 6, 8, 10`
  (all `i`, all `4^L` reads).
- **Mean.** `E_i[z] = (14/15)^2 sum_pair f = a = 36264704/12825`, since
  `f(A,A) = 0` and the cyclic pair multiset of `x_L` is `(AA)^{L-3}` plus
  `AC, CG, GA`. I recomputed it from the definition, per rotation at
  `L = 4..10`, and against the full read law at `L = 4..6`.
- **Exact variance (Lemma 2.2).** `Var_x[z] = Var_i[z] = 2aL + c_0` with
  `c_0 = 195452779741184/164480625`. `E_i[z]` is constant in `i`, so
  `Var_x = E_i[Var_i]`. I checked `2aL+c_0` against the full read law at
  `L = 4..6` and against the local sum at `L = 4..12`; the multiset
  reduction at `L = 4..9`; and `c_0 = -3G_2(AA)+b_2-8G_3(AAA)+2b_3`
  independently (`c_0 = 1188302.75...`). The slope identity
  `G_2(AA)+2G_3(AAA) = 2a` is exact (`G_2(AA) = 75210688/12825`,
  `G_3(AAA) = -1568/15`). `S_f = (L-3)G_2(AA)+b_2` and
  `V' = (S_f+Var)/2 = kappa L + lambda`, and I checked
  `lambda = (sigma_0+c_0)/2` exactly.
- **Partition (Lemma 3.1).** I rebuilt the partition from the written
  specification and checked, at `L = 8..64`: covering of `Z_L`, block sizes
  `2..5`, even block count, and same-class disjointness of the exact
  `Y`-support `[s_k, e_k+1]` of every block (a stronger check than the
  conservative support `[s_k-1, e_k+1]` the target verifier uses).
- **Bennett per block and Hoelder (Lemma 3.3).** Every hypothesis holds:
  same-class blocks are independent, `|B_k - E_iB_k| <= 2m_kR_0 <= 10R_0`,
  Bennett at `s = 2t` requires `|2t| 10R_0 < 3`, i.e. `|t| < 1/beta`; the two
  factors are positive and generalized Hoelder with exponents `(2,2)` is
  Cauchy-Schwarz. The arithmetic
  `2 v_k t^2/(1-beta|t|)` per block and `sum_r 2C_r t^2/(1-beta|t|)`
  after the square root is exact. The `C_L = sum_k Var(B_k)` used in it is
  the true block-variance sum (see R-O7VA-3): I verified `C_L <= kappa L +
  lambda` at `L = 8..64`, the `4`-periodicity `C_{L+4}-C_L = 4 kappa`, and
  `C_L = V'(L)` exactly at `L = 0 mod 4` (so `lambda` is the maximum over a
  period, attained at `L = 8 mod 4`).
- **Donsker-Varadhan (Theorem 4.1).** `f = t(z+a)`, `E_x f = 2at`, and the
  reflection `E_g e^f = E_x e^{-t(z-a)}` are correct. In exact surd
  arithmetic I checked the derivative condition `D^2 = C(C+2a beta)`, that
  `t_L in (0,1/beta)`, and the value `(D-C)^2/(C beta^2)`.

The packet names two possible routes: "the exact conditional variance of
the 16-state hidden chain" (a Freedman/martingale argument) or "a local
expansion of the pair-count law". The note takes the second in the form of
the exact total variance plus a Bennett bound per block with exact block
variances; it does not claim the martingale route and Remark 2.3 and §7 say
explicitly that the a.s. predictable variation of the pair chain is not
controlled. No conditional-variance bound is used silently, so the
distinction does not weaken the result, but the named Freedman route stays
open.

## 2. Item 2: the explicit constants and the antipodal fluctuation

**PASS with repairs (R-O7VA-1, R-O7VA-7).**

- **Old vs new.** Old audited: `2a^2/(5*57^4) = 0.30298... >= 1/4`. New:
  `a/8 = 353.457...` for every `L >= 8000`, `a/4 = 706.914...` for every
  `L >= 12000`, and `liminf L g_L >= a^2/kappa = 1388.169...` (improvement
  `4a^2/kappa = 5552.68...` at the limit). I recomputed all of them from
  `a = 36264704/12825`, `kappa = 73870048/12825`.
- **The `t_0` bound.** `2at_0 - C t_0^2/(1-beta t_0) = (a^2/C)(3-u)/(4-u)`
  at `t_0 = a/(2C)`, `u = 2a beta/C`, is an exact rational identity; it is
  valid when `u < 3` (at `L = 8000`, `u = 2.5900... < 3`; `u` decreases in
  `L`). The threshold monotonicity is: `a^2 L/C_L = a^2 L/(kappa L+lambda)`
  increases because `lambda > 0`, and `(3-u)/(4-u)` increases as `u`
  decreases on `u in (0,3)`. Both are exact, and the endpoint values
  `L g(t_0) = 393.25... >= a/8` at `8000` and `760.12... >= a/4` at `12000`
  are exact rationals.
- **The second bound.** `sqrt(1+u)-1 = u/(sqrt(1+u)+1) >= u/(2+u/2)` gives
  `g_L >= 16a^2/(C_L(4+u)^2)`, whose `L`-multiple tends to `a^2/kappa`.
  I checked the exact inequality at `L = 8..64` and at the pinned lengths,
  in particular 587.88... at `L = 10000` (not 700; see R-O7VA-5).
- **Pins.** With certified rational square-root brackets,
  `L g_L >= 503.12, 919.21, 1097.22, 1255.25` at `L = 5000, 19362, 38722,
  100000`, which pins `500, 915, 1090, 1250`; all are below `a`.
- **Antipodal `E_i[z]` fluctuation.** It is honestly handled as a
  two-point mixture: `E_i[z]` is `a` or `0`, `E_x[z] = a/2`,
  `E_g[z] = -a/2`, and `(1/h) sum_i e^{t(E_iz-a/2)} = cosh(at/2)` needs
  exactly half of each value (H-mean; verified finite `h = 6..30`). The
  quantity `Var_i[z]` itself is two-valued: `min_i = 2aL`,
  `max_i = 2aL+c_0 = V(L)` (verified finite `h = 6..30`, also matched
  against the exact `P_i` law at `h = 6, 8, 10`).
- **The repair.** The Bennett/Hoelder step needs `C_i = sum_k Var_i(B_k) <= C`
  for every rotation, not `Var_i[z] <= C` (H-var). The two differ: at this
  family the cross-block covariances are negative for many rotations and
  `sum_k Var_i(B_k) > Var_i[z]` there (verified finite). I restated the
  hypothesis as (H-bvar) in the note; (H-bvar) with `C = kappa L + lambda`
  holds finite for `h = 6..30`, is tight at `h = 30`, and my verifier also
  checks it for `h = 32..80` as extra evidence. (H-bvar) and (H-mean) for
  all even `h` remain open; with them the conclusion
  `c_anti -> a^2/(4 kappa) = 347.04...` is correct (`a^2/(4C)` at
  `t = a/(2C)`, from `log cosh(w) <= w^2/2`).

## 3. Item 3: ZC, Definition P/V, benchmark budget, ruled-out classes

**PASS.** The note does not claim a certificate, so nothing here can change
a Definition P/V label, and it says so.

- **ZC.** For the ZC pair `S = A^{L+5}C` (`h = L+6`) and
  `g = A^{L+12} C A^{L-2} C` (`m = 2L+12`), I recomputed `E_S[z] = E_g[z] = 0`
  exactly at `L = 3, 4` with the scaled integer read law. This is consistent
  with the audited ZC interior mean-blindness (o7interior Theorem 4); the
  mean-difference route is empty there and the note makes no ZC claim.
- **Definition P/V.** No `VERIFY_u`, certificate, branch or selector is
  constructed: Theorem 4.1 is a pairwise information bound, not a
  `(P-sound)` or `(P-complete)` claim, and the estimator/h `B`-blindness
  setting is untouched. The O7 leaf is exactly a missing shared
  `(P-sound)` self-check, and this note does not supply one.
- **Benchmark budget.** With the audited `N* >= 10^{-8} L(t+ln L)` (X5(4))
  and `C_BL = 3 x 10^14` (the `B = L` constant of
  shared-verify-composition §4.5): `e^9 < 19362` (certified with a rational
  upper bound for `e`), so at `L = 19362`, `t = 3`,
  `N* >= 10^{-8} * 19362 * 12 = 2.32344 x 10^{-3}` and
  `C_BL N* > 6.9 x 10^{11}`, far above pair-level read counts such as
  `40L`; the pair result does not constrain the benchmark.
- **Ruled-out classes.** The `B = L` reversal pair is not one of the
  ruled-out families of the O7 entry (BTAG band, Lemma SEP, fixed-order /
  sub-`L/8`, `T(g)`- or `W_r(g)`-projections, endpoint-only
  reversal-invariant aggregates); the note retries none of them. O7 is not
  closed: the note keeps it OPEN and E27 keeps its label.

## 4. Item 4: O7/E27, `epsilon`, axioms

**PASS.** Exactly `epsilon = 1/20` is used throughout
(`K(a,a) = 19/20`, `K(a,b) = 1/60`), with no other noise rate. The note
states O7 **OPEN** and "E27 keeps its label" in the status line, Result item
8, §7 and the ledger; the gap-map ENTRY E27 still has `LABEL: OPEN`. No
milestone completion is claimed. No Lean file is touched by the target
commit, and the note contains no `axiom`, `sorry` or `admit` (the only
occurrence of those words is the sentence "no new axiom/sorry/admit").

## 5. Item 5: the verifier

**PASS with repairs (R-O7VA-3--R-O7VA-6).** The target verifier reruns as
pinned (`6528` checks; `9` mutations caught; per-block `16/69/5016/246/918/263`)
and most blocks are substantive: `[A]` checks the constants from the
channel, `[B]` brute-forces the read law at `L = 4..6` and pins `S_f`, `V'`,
`[C]` checks the partition and `C_L <= kappa L + lambda`, `[D]` checks the
surd optimum by rational brackets, `[F]` checks the antipodal instances.

Found:

- **R-O7VA-3 (`[C]`, `[D]`; `partition_variance`,
  `partition_block_variance`).** For `j - k = 2` inside a block the code
  added `2G_3(x_k,x_{k+1},x_{k+2})`, but terms two apart are functions of
  disjoint `Y`'s and have zero covariance; only `j - k = 1` contributes.
  Concrete: at `L = 9` the block `(0,1,2)` is computed as
  `72529408/4275`, while its exact letter law gives `73423168/4275` (the
  difference is `2|G_3(AAA)| = 3136/15 = 209.07`, and `G_3(AAA) < 0`). So the
  old `[C]` sum was *below* the true block-variance sum (at `L = 9`,
  `C_9-kappa*9-lambda = -313.6` old vs `-104.53` true) and the check
  `C_L <= kappa L + lambda` did not test the note's `C_L`; the true value
  still satisfies it with equality exactly at `L = 0 mod 4`. Repaired; all
  checks still pass.
- **R-O7VA-4 (`[D]`).** The sampled `t = 1/(100L)` is outside the mgf range
  `|t| < 1/beta` at `L = 8, 9, 30, 31` (`beta t = 27.07, 24.07, 7.22, 6.99`),
  where `1-beta t < 0` and both sides of the checked inequality can be
  negative; the check there is not an instance of Lemma 3.3. Repaired with
  `t = 1/40000`, where `beta t = 0.5415 < 1` and the size-5 block saturates
  the `beta` denominator.
- **R-O7VA-5 (`[E]`).** The limit-bound check used
  `u = 2a(4R_0)/C` instead of `u = 2a beta/C`. At `L = 10000` the note's
  displayed bound is `587.88...`, not `>= 700`; with the wrong `u` the
  verifier pinned 789. Repaired (`u = 2a beta/C`, pin `>= 587`).
- **R-O7VA-6 (`[A]`).** `c0 has denominator 12825^2` compared `C0` with
  itself (`164480625 = 12825^2`), a tautology. Replaced by the local
  identity `c_0 = -3G_2(AA)+b_2-8G_3(AAA)+2b_3`.
- **R-O7VA-7 (`[F]`).** `c_crude = 9a^2/(16R_0^2)` and
  `c_cond = 9a^2/(16kappa)` do not follow from the argument: optimizing
  `a t - log cosh(at/2) - C t^2` gives asymptotically `a^2/(4C)`, so the
  constants are `a^2/(4kappa) = 347.04...` (the note's own value) and, for
  `C = L R_0^2`, `a^2/(4R_0^2) = 0.1893...`. The old `[F]` even asserted
  `c_crude > 1/4`, the opposite of the note's "only gives a constant below
  `1/4`". Replaced by the correct constants and directions.

Recorded, not changed: the multiset checks start at `L = 5` (the note's
display is stated for `L >= 5`; `L = 4` is handled directly); the Bennett
coefficient checks run `m = 0..20` while the proof covers every `m` (the
ratio argument); `[A]`'s `kappa > 2a` and `[B]`'s `Var_x = Var_i` are inert
but true. Every check is fatal on failure and the arithmetic is exact; the
`9` mutations are semantic wrong variants, each rejected in the named block.

## 6. Repairs

- **R-O7VA-1 (note, §5 Proposition 5.2, §0 item 7, ledger).** The
  hypothesis `Var_i[z] <= C` (H-var) is replaced by the block-variance
  hypothesis `sum_k Var_i(B_k) <= C` (H-bvar), which is what the
  Bennett/Hoelder step uses and which is strictly stronger at this family.
  The conclusion `c_anti -> a^2/(4 kappa)` is unchanged under (H-bvar);
  (H-bvar) is verified finite for `h = 6..30` and open for all even `h`.
- **R-O7VA-2 (note, §3 Lemma 3.2).** The remainder proof is stated for
  `u >= 0`; for `u < 0` it goes through `e^u-1-u <= e^{|u|}-1-|u|`. The
  justification of `1/(m+2)! <= (1/2)3^{-m}` is the ratio
  `(m+3)/3 >= 1` from the equality at `m = 0` (the old
  `(2k)! = 2^k k! (2k-1)!!` remark did not prove it).
- **R-O7VA-3 (target verifier, `[C]`/`[D]`).** Count only adjacent
  covariances in a block (`j - k == 1`), as above.
- **R-O7VA-4 (target verifier, `[D]`).** Sample `t = 1/40000`, inside the
  mgf range.
- **R-O7VA-5 (target verifier, `[E]`).** `u = 2a beta/C`, pin `>= 587`.
- **R-O7VA-6 (target verifier, `[A]`).** Replace the tautological `c_0`
  check by the local-coefficient identity.
- **R-O7VA-7 (target verifier, `[F]`).** Correct the two antipodal
  constants and their directions.

All are applied on this audit branch; none changes a proved conclusion of the
note, and the target verifier's counts are unchanged (`6528` / `9`).

## 7. Gap-map / docs checks

After the AUDIT-STATUS paragraph was added to the O7/E27 entry:

- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1747 gap-map checks passed`;
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

The O7/E27 entry keeps its OPEN label; only an AUDIT-STATUS paragraph is
added after the `o7variance` NOTE paragraph.

## 8. Scope / epistemic boundary

The audited results are: the exact variance `Var_x[z] = 2aL+c_0` of the
`B = L` reversal pair for every `L >= 4`, a Bennett-per-block mgf bound with
the exact block variances, the KL lower bound
`KL >= g_L = (D_L-C_L)^2/(C_L beta^2)` with explicit constants
`a/8`, `a/4`, `liminf a^2/kappa`, and a conditional antipodal statement with
`c_anti -> a^2/(4kappa)`. They are not a shared `(P-sound)` certificate, not
a `B`-scaled separation lemma uniform over truths and candidates, not a
general lower bound on `N*`, and not a milestone completion. The exact limit
`lim L KL`, the all-`h` block-variance bound, `(O3)`, Lemma W in general,
`(H-cov)`, `(6.1)`, the pair form and O7/E27 remain **OPEN**. No statement is
made for another noise rate, and no Readme/manuscript/Lean change is
involved.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7VA-1--R-O7VA-7: the antipodal block-variance hypothesis, the Bennett remainder wording, the block-covariance count, the mgf-range sample, the limit pin, the tautological `c_0` check and the antipodal constants; the exact variance, the Bennett/Hoelder mgf bound, the Donsker-Varadhan constant `a^2/kappa` and the pair-level statements are correct. O7/E27 remain OPEN.)**
