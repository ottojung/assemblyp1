# X10 O7 anti audit: the `L = 4..80` boxes and the band reduction reproduce; A4's chain and A5's projection bound are corrected

Status: **independent audit; PASS with repairs R-A1--R-A5 and verifier
repairs R-V1--R-V4, 2026-12-17.** Session 50, 2026-12-17, branch
`research/506-s50-o7antiaudit-20261217`, based on
`origin/research/506-s50-o7anti-20261217` at `fa0262e4` with
`origin/optimal-noisy` merged in. It audits
[x10-o7-anti-506.md](x10-o7-anti-506.md) (packet verifier
[verify_506_x10_o7_anti.py](verify_506_x10_o7_anti.py), `3422` exact
checks) at the scale of its own claims. It does **not** settle `(6.1*)`,
does not prove Lemma W, does not close O7 (O7 stays **OPEN**, E27 keeps its
label), proves no general lower bound and claims no milestone completion.
Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); the
two-run pair and `(6.1*)` in [x10-o7-joint-506.md](x10-o7-joint-506.md)
(audited in [x10-o7-joint-506-review.md](x10-o7-joint-506-review.md)) and
[lemmaw-saddle-506.md](lemmaw-saddle-506.md); the box normal form LLT-1 in
[lemmaw-llt-506.md](lemmaw-llt-506.md); the envelope (JC) in
[lemmaw-chern-506.md](lemmaw-chern-506.md); M3 in
[lemmaw-multi-506.md](lemmaw-multi-506.md); `B_L`, `n_L` in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

Companion verifier of this audit:
[`verify_506_x10_o7_anti_audit.py`](verify_506_x10_o7_anti_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier;
`OK (688 exact checks)` in about 28 s, peak memory about 18 MB).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<item 1 **PASS with repairs** (the closed form is re-derived and reproduces for L = 2..24, every constant and the K_L = 0 range are correct; R-A1: the hypothetical L = 40 value is -0.00030, not -0.00033); item 2 **PASS with repairs** (the exact best-coordinate Delta, the Bernstein certificate and n_box <= 4 B^4 (B+3) reproduce for every L = 4..80, with n_box(4) = 3025 and n_box(10) = 20659; the box sides tau >= 0 and p_g + tau >= eta_L are checked exactly; R-A2: the displayed w_L = C A^(L-2) C is not a maximiser at L = 25 and fails the upper side at L = 18..24, and LLT-1(ii) is cited outside its audited scope L >= L_D(C0)); item 3 **PASS** (the band proof is correct, an exhaustive L = 4 check confirms the reduction, and the band-restricted box supremum equals the full one); item 4 **PASS with repairs** (the constants, the threshold 600000 and the M3 scope are correct; R-A3: the chain `< 21/10 < ln 8` is false since ln 8 < 21/10, and the true bound is < 2 < ln 8); item 5 **PASS with repairs** (the box supremum 931/12500, the single-coordinate supremum 931/12500 and the product supremum 3635989777/33750000000 reproduce; R-A4: the projection-plus-union supremum is 11137741/3600000, ratio 11137741/268128 = 41.53..., not 6 and 80.55...); item 6 **PASS** (O7 stays OPEN, E27 keeps its label, no leaf upgraded, (6.1*) outside [4,80], (H-cov) and (6.1) in general are not claimed; the failed approaches are correctly scoped after R-A5); item 7 **PASS with repairs** (the 3422 checks rerun OK and six real mutations are killed, but R-V1--R-V4: block [G]'s mutation tests are constant-level tautologies, one check was literally vacuous, projection_sup implemented the wrong formula, and [F] checks 50 corners, not every corner; the independent audit verifier has 688 exact checks, no shared code)>>

| item | verdict |
|---|---|
| 1. A1 lower bound and closed form | PASS with repairs (R-A1) |
| 2. A2 boxes for `L = 4..80` | PASS with repairs (R-A2) |
| 3. A3 band reduction | PASS |
| 4. A4 obstruction at the top | PASS with repairs (R-A3) |
| 5. A5 exact `n = 1` table | PASS with repairs (R-A4) |
| 6. Scope | PASS (R-A5) |
| 7. Packet verifier | PASS with repairs (R-V1--R-V4) |

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 entry of the gap
map, the target note and its verifier, and the audited inputs it cites:
(JLLT) LLT-1/2/3 of [lemmaw-llt-506.md](lemmaw-llt-506.md) (audited with
repairs in [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md)), (JC)
Lemma 2.1 and CHERN-1 of [lemmaw-chern-506.md](lemmaw-chern-506.md), (JMULTI)
M3 of [lemmaw-multi-506.md](lemmaw-multi-506.md), (JSAD) Theorem S3 and
Corollary S4 of [lemmaw-saddle-506.md](lemmaw-saddle-506.md), (JJ) of
[x10-o7-joint-506.md](x10-o7-joint-506.md), and (JNEAR) Section 1.2 of
[lemmaw-near-506.md](lemmaw-near-506.md).

I re-derived every theorem statement by hand and wrote an independent exact
verifier with a different internal route from the packet: the per-`d` law is
kept as the integer polynomial `(19+z)^{L-d}(1+59z)^d`, the far mean is
evaluated through the alternating sums `H_d = sum_{k>K_L} (-1/59)^k P_d(k)`
combined with the exact start-window distance profile, and the atom sets of
the band reduction are handled as bitmasks. The audit verifier checks A1 on
`L = 2..24` (the packet tests only `4..24`), A2 on every `L = 4..80`, A3
exhaustively at `L = 4`, A4's arithmetic, A5's table, and real mutations.

## 2. Item 1: Theorem A1 (PASS with repairs)

A start window is a length-`L` circular window of the truth, uniform over
its `h` windows. Direct window counting gives, for `w = A^L`,
`p_S = (6, L)/(L+6)` and `p_g = (13, 2L-2, 1)/(2L+12)` in `d`-classes
(`h - L = 6` and `m - (2L-1) = 13` all-`A` windows; one window contains both
`C`s of `g_L`), hence `p_g(A^L) - p_S(A^L) = 1/(2L+12)` and
`sum_d |p_g - p_S| = 2/(L+6)`. The margin identity
`Delta(A^L) = u_L - T_0 (P_0 - 2P_1 + P_2)(0)` with
`(P_0-2P_1+P_2)(0) = (19/20)^{L-2}(14/15)^2` and `T_0 = (59/56)^L` gives
`u_L [1 - (3136/3249)(1121/1120)^L]`; I re-derived this independently and
reproduced it exactly for every `L = 2..24`. The bracket is positive and
decreasing on `2..24` (larger than the note's displayed range, which starts
at `L = 4`). Repair R-A1: the hypothetical value at `L = 40` is
`-0.000299...`, i.e. `-0.00030`, not `-0.00033`; it is only a parenthetical,
since `K_L = 1` there and the formula is claimed for `K_L = 0`.

## 3. Item 2: Theorem A2 (PASS with repairs)

For every `L = 4..80` I recomputed, exactly and independently, the full
vector `(Delta(w))_{w in T(g_L)}` and confirmed: `Delta(w_L) > 0`; the
Bernstein certificate
`n t^2 >= (21/10)(2 eta_L^2 + (40/59) eta_L t)` at `t = Delta(w_L)/2` and
`n = 4 B_L^4 (B_L+3)`; `n_box(L) <= 4 B_L^4 (B_L+3)` (the worst ratio is
about `8.0*10^-4` at `L = 74`); and the four pinned values
`n_box(4) = 3025`, `n_box(5) = 4287`, `n_box(10) = 20659`,
`n_box(25) = 1732501` with their exact `Delta/eta_L` rationals (including
the 71-digit value at `L = 25`). The Bernstein one-sided tails at
`t = Delta/2` are the standard CHERN-1 form with the audited range
`(60/59) eta_L`; `21/10 > ln 8` (`e^{21/10} > 8`) makes the certificate
sufficient.

Two defects are repaired (R-A2). First, the note's construction needs
`tau_{w_L} = p_g(w_L) - ell_{w_L} >= 0` and `p_g(w_L) + tau_{w_L} >= eta_L`
(the box must have its upper side above `max A <= eta_L`). I checked both
exactly for the lexicographically first maximiser at every `L = 4..80`:
they hold. They are not automatic for an arbitrary maximiser: at
`L = 18..24` the displayed `C A^{L-2} C` is a maximiser but fails the
second inequality, and at `L = 25` it is not a maximiser at all (`Delta` is
negative; `C A^{24}` and `A^{24} C` are the maximisers). The table's
`L = 25` row was therefore wrong and is corrected to `A^24 C`.

Second, the note concludes `(6.1)` from LLT-1(ii) "as audited", but LLT-1 is
stated at `L >= L_D(C0) = 163872*5040*1250^7 max(C0,1)`, far above 80, and
its (ii) proof uses `eta_L <= p_g(w)` on the support, which is false at
`L = 11..24` for the smallest support atom (`p_g = 1/(2L+12)` there and
`eta_L > 1/(2L+12)`). Since both box sides are now checked directly, the
conversion `Pr_x[A in box] = Pr_x[A >= ell]` is valid at `L = 4..80`
without LLT-1, and the `(6.1)` conclusion stands; the repair replaces the
out-of-scope citation.

## 4. Item 3: Theorem A3 (PASS)

If `ell_{w'} > ell_w + 2 eta_L` then `A(w) >= A(w') - 2 eta_L > ell_w`
whenever `A(w') >= ell_{w'}`, because `|F_w - F_{w'}| <= 2 eta_L` pointwise
(JC) and the same holds for averages. So the constraint at `w` is implied
by the one at `w'` and can be dropped; iterating leaves either one
coordinate or a spread `<= 2 eta_L`. The proof is correct. A
single-coordinate orthant at `t` equals the band orthant
`(t, t-2 eta_L, ..., t-2 eta_L)`, so the band-only form of `(6.1*)` in
Section 5 loses nothing. My verifier confirms the pointwise band on every
atom at `L = 4`, and checks all `8^6 = 262144` threshold corners (of which
`102022` have spread `> 2 eta_L`): the atom set of each corner equals that
of its clipped form. It also confirms that the band-restricted box
supremum equals the full one (`931/12500`).

## 5. Item 4: Theorem A4 (PASS with repairs)

With `t = Delta/2` the Bernstein exponent is at most
`n Delta^2/(8 eta_L^2)`. Using audited M3
(`Delta^2/Var_g <= 256 L e^{-L/5500}` at `L >= 10^5`, for every pair with
`m' <= 2L+12` and every tested `w`; the two-run pair has `m' = 2L+12`) and
`Var_g <= eta_L^2` (JC), and `n <= 5121 C0 L^5` (JNEAR at `L >= 10`), this
is at most `163872 C0 L^6 e^{-L/5500}`. The constants, the threshold
`L >= 600000` and M3's scope are correct; the `C0 >= 1` scaling is the
explicit multiplication of the audited `C0 = 1` slice, and the note says so.

Repair R-A3: the displayed chain `... < 21/10 < ln 8` is false, because
`ln 8 = 2.0794... < 2.1 = 21/10` (the note's own `e^{21/10} > 8` proves the
opposite order). The verifier's check `163872*10*L^6 < 21 e^{L/5500}` only
establishes `< 21/10`. The exact bound is in fact `< 2`: at `L = 600000`,
`163872 L^6 e^{-L/5500}` is about `3.2*10^-8` (exact rational certificate
from the degree-120 Taylor lower bound of `e^{1200/11}`), and
`2 < ln 8` since `e^2 < 8`. My verifier checks the `< 2` form, the
monotonicity step `6/600000 < 1/5500`, and that the same arithmetic fails
at `L = 10^5` (so the range matters).

## 6. Item 5: Proposition A5 (PASS with repairs)

At `L = 4`, `n = 1` I recomputed the exact per-read laws by brute force over
all `4^4` reads (both truths, support `81 = 3^4`) and enumerated the
threshold grid. Reproduced exactly: the joint box supremum `931/12500`, the
best single-coordinate gap `931/12500` (the box argmax has two distinct
thresholds), and the product-of-marginals supremum
`3635989777/33750000000` (overstating the box by more than `1/50`). These
two numbers agree with the audited block [J] of the joint note.

Repair R-A4: the projection-plus-union bound has supremum
`11137741/3600000 = 3.0938...` over the atom-value grid, not `6`. The
correct bound is
`Gap <= min_w Pr_g[A(w) >= ell_w] - 1 + sum_w Pr_S[A(w) < ell_w]`, and the
packet summed `Pr_S[A(w) >= ell_w]` (the survival functions) instead of the
lower tails. The loss ratio is `11137741/268128 = 41.53...`, not
`75000/931 = 80.55...`. Allowing thresholds above the support gives `5`
(mass zero under both truths), so the meaningful comparison is the atom
grid. At the maximiser one coordinate has `Pr_g = 133519/1440000` while the
six lower tails sum to `9602629/2400000`, which is why the bound is loose.

## 7. Item 6: scope (PASS)

The note keeps `(6.1*)` outside `[4,80]` open, `(H-cov)` in general open and
`(6.1)` in general unproved; it says O7 stays **OPEN**, E27 keeps its label
and no leaf is upgraded. I checked the gap map: E27 is still `[OPEN]`, and
the note's O7 entry is a partial result only. The failed approaches are
correctly labelled as failures after R-A5 (Corollary S4 holds for
`L >= 10^5`) and the corrected ratio; the product-of-marginals bullet
respects R-J2 (`Q_x` only), the single-coordinate bullet matches A4, and
the Laplace bullet claims nothing. Nothing removed by an earlier audit is
reintroduced: the note does not claim `H^2 <= TV`, does not treat
`sup Gap >= 3/4` as sufficient, and does not claim any product law beyond
`Q_x`. No merged theorem is contradicted; in particular `(6.1)` for the
pair at `L = 4..80` is a new finite statement, not a refutation of the
saddle note's evidence remarks.

## 8. Item 7: the packet verifier (PASS with repairs)

Rerun: `python3 docs/research/verify_506_x10_o7_anti.py` gives
`OK (3422 exact checks)` in about 71 s (about 85 s before the repairs
below). Block counts: `[A] 179`, `[B] 3`, `[C] 9`, `[D] 239`, `[E] 4`,
`[F] 2967`, `[G] 21`. It is not vacuous overall: six real mutations are
killed (`eta` exponent, `n_box(4)` pin, box supremum, closed form
`1121/1120 -> 1122/1120`, witness `Delta/2 -> Delta/3`, support `3^L`).
The defects are R-V1--R-V4:

- R-V1: `projection_sup` summed `Pr_S[A(w) >= ell_w]`; with the correct
  lower tails the value is `11137741/3600000`, and the packet's own `[C]`
  check then fails on the old `6`. Repaired in the packet verifier (the
  expected value and the ratio check are updated; the count is unchanged).
- R-V2: `check(pr == Fr(80,1)*bs + Fr(195,1000) or True, ...)` is
  literally vacuous; replaced by `pr > bs`.
- R-V3: `[G]`'s "mutation tests" call `pinned(value, pin, mutant, ...)` with
  literal constants, so 20 of its 21 checks assert `pin == pin` and
  `pin != mutant`; they do not test the pipeline. The Section 7 description
  is narrowed; my verifier performs real mutations instead.
- R-V4: `[F]` stops after 50 out-of-band corners although Section 7 says
  "for every corner"; my verifier checks all of them.

## 9. Summary of repairs

Applied to the note: R-A1 (A1 parenthetical), R-A2 (A2 maximiser choice,
`L = 25` table row, box sides, LLT-1(ii) scope), R-A3 (A4 chain), R-A4 (A5
projection value and ratio), R-A5 (S4 range). Applied to the packet
verifier: R-V1--R-V2 (it still reports `OK (3422 exact checks)`).
Documented but not rewritten: R-V3--R-V4.

## 10. Ledger

**Question.** Does the `o7anti` packet's note hold at its stated scope:
A1's exact margin, A2's explicit boxes for `L = 4..80`, A3's band
reduction, A4's obstruction at `L >= 600000`, A5's exact `n = 1` table, and
its scope claims, with a verifier that tests them?

**Result.** Yes with the repairs above. A1, A2 (with the corrected
maximiser choice), A3 and A4 (with the corrected chain) are correct; A5's
projection entry is corrected to `11137741/3600000` (ratio
`11137741/268128`); the scope claims hold. O7 remains OPEN; E27 keeps its
label; `(6.1*)` outside `[4,80]`, `(H-cov)` in general and `(6.1)` in
general are not settled.

**Epistemic class.** Independent audit of a research note: exact finite
recomputations plus re-derived proofs. Proved: A1, A3 and A4 at the
repaired scope; verified finite, exact: A2 on `L = 4..80` and A5 on
`L = 4`. The audit does not promote any label of the target.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run
pair; `B_L`, `n_L` of (JNEAR); `C0 >= 1`; the audited imports at their
scopes.

**Evidence.** [verify_506_x10_o7_anti_audit.py](verify_506_x10_o7_anti_audit.py)
(`OK (688 exact checks)`, 28 s, 18 MB; no shared code), the packet verifier
rerun, and the mutation runs recorded in Sections 3 and 8.

**Failed approaches.** Trusting the packet's `[C]` projection value (the
formula was wrong); trusting the displayed `w_L` column (wrong at
`L = 25`, ambiguous elsewhere); quoting LLT-1(ii) at `L = 4..80` (outside
its scope); treating `21/10 < ln 8` as true (it is reversed).

**Recommended next packet.** As the note's: a joint lower-orthant
comparison inside the `2 eta_L` band for `L` outside `[4,80]`, and
`(H-cov)` in general.

**Branch and commit.** `research/506-s50-o7antiaudit-20261217`, based on
`origin/research/506-s50-o7anti-20261217` with `origin/optimal-noisy`
merged in; this review, the audit verifier, the note repairs and the O7
gap-map AUDIT-STATUS are committed on it (signed). Not merged into
`optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-A1--R-A5 and R-V1--R-V2 applied, R-V3--R-V4 documented; O7 remains OPEN).
