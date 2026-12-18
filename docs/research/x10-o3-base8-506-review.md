# Independent audit of `x10-o3-base8-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3B8-1 to
R-O3B8-3.** The audited packet is [x10-o3-base8-506.md](x10-o3-base8-506.md)
(branch `research/506-s50-o3base8-20261218`, tip `8417594e`, packet commit
`48f42c2b`), with its verifier [verify_506_x10_o3_base8.py](verify_506_x10_o3_base8.py)
and the O3 gap-map update. This review was written on branch
`research/506-s50-o3base8audit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged. Issue #506, milestone 2, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_base8_audit.py](verify_506_x10_o3_base8_audit.py), written
from scratch for this audit with no code shared with the packet verifier: a
`q`-periodic binary word is a Python tuple of `q` letters, and the defect is
the *definitional* pair count `n_11(S,s) - n_11(T,s)` on the two length-`2m`
circular words `S = w v z`, `T = w w`; no algebraic normal form is used to
evaluate it (the packet verifier evaluates the `C2-DEFECT` formula, extracts
the quadratic form by polarization and sums subsets recursively). Standard
library only, exact integers and `Fraction`s, no randomness, no floating
point in any decision. Default run: `455856` checks in about `13` s; `8/8`
mutations caught with `--mutate`. Peak memory `15` MB (measured), far below
`2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | WINDOW-BASE: endpoint window dominated by `T = 5D0+1`; that window is `base - cut_A` | **PASS with repairs** R-O3B8-1, R-O3B8-2: both monotonicities have the right direction, scope and import, and the identity and domination reproduce on every mask; (iii)'s single step at `rho = 0` is at `m = 6d`, outside G-DIFF-POS, and is SLIP-ZERO; `T*` is floored at `5D0` |
| 2 | MID-CLOSED: `4d+rho < k <= G-d` closed for `T > 5D0` given the base, unconditionally at `rho = 0` | **PASS**: the proof uses exactly the base statement (value and kernel); `rho = 0` reproduced exhaustively (`24804` SLIP-ZERO forms, `7680` middle-range forms at `rho = 0`, `3024` off-orbit zeros all at `minperiod < q`) |
| 3 | CORNER-G from G-DIFF-POS | **PASS**: proof correct line by line (with the `rho = 0` boundary via SLIP-ZERO); reproduced by a different method, the definitional defect, `10344` mask checks at `q <= 6`, every `rho`, `k < q`, `T in {5,6,7}`, identity exact and `2544` equalities each iff `k`-invariant |
| 4 | COMP-INV, zero row sums, cut criterion | **PASS**: proof correct (`n_00-n_11 = N-2|X|_1`, `|S|_1 = 2|w|_1 = |T|_1`); each part reproduced (`4128` complement checks, `1188` zero row sums, `4128` cut identities and cut weights) |
| 5 | D-INV, band MONO-ALL, BASE-1 stay COMPUTED; the narrowed reduction claim | **PASS**: the labels and ranges are correct; the reduction reaches the base only for `k <= d` at `T = 5D0`, and RED is vacuous there while FIX-K gives no upper bound on `D(G0,k)` |
| 6 | Failed approaches (band zone comparison, b-form at E-ID) | **PASS**: the R-O3B7-6 band witness reproduces exactly (`D = -8,-8`, `K = 21`, not `K`-invariant); the b-form attempt records no explicit counterexample |
| 7 | E-ID at `q <= 4`, `m <= 18` (`42936` forms), labelled computed | **PASS with repair** R-O3B8-3: reproduced over the full range by a different method (definitional lag defect, direct `e`, `Delta`), `42936` forms, no failure; the scan is `7 <= m <= 18`, the lower bound was unstated |
| 8 | Scope: `ROT-CLS-(1)` for `q ∤ m` OPEN, O3 OPEN, no leaf upgraded | **PASS** |
| 9 | The verifier: rerun, non-vacuity, ranges | **PASS with caveats**: `494759` checks, `OK`, `11/11` built-in mutations; some assertions are not backed by others (details in Sec. 10) |

AUDIT-STATUS: <<item 1 **PASS with repairs** R-O3B8-1, R-O3B8-2 (WINDOW-BASE re-derived: (i) is FIX-K-GEN at fixed `K` with the right direction and scope, (ii) is G-DIFF-POS summed with `k <= G-d`, (iv) uses (ii) at fixed `k*`; reproduced on every mask for `q <= 5` ((iii)), `q <= 4` ((i), (ii), (iv)): `2288`/`4576`/`31656`/`1128` checks, `10056` equal steps all with `minperiod | gcd(q,K)`, strict domination exercised; but (iii)'s single step at `rho = 0` has `m = 6d`, outside G-DIFF-POS, and is SLIP-ZERO; and `T* = max(5D0, ...)` lies in `[5D0, max(5D0,T-2D0)]`, not `[3D0,T-2D0]`); item 2 **PASS** (MID-CLOSED re-derived: the only hypothesis is the base statement at `T = 5D0` (value and kernel), the two cases `T* = 5D0` and `T* > 5D0` are correct, the kernel propagates because every inequality is an equality, and the orbit condition is preserved since `k* = k (mod q)`; at `rho = 0` the base is SLIP-ZERO, reproduced exhaustively for `q <= 5`, `D0 <= 3`, `T in [5D0,5D0+2]`, every `k`, every `p`: `24804` forms, `7578` zeros, kernel exact; the middle range at `rho = 0` reproduced for `q <= 6`, `D0 <= 2`, `T in [5D0,5D0+3]`: `7680` middle forms, `3024` off-orbit zeros all at `minperiod < q`); item 3 **PASS** (CORNER-G proof re-derived line by line; reproduced by a different method, the definitional defect: `q <= 6`, every `rho`, `k < q`, `T in {5,6,7}`, `10344` mask checks, identity exact, `2544` equalities each iff `k`-invariant); item 4 **PASS** (COMP-INV proof re-derived (`N-2|X|_1`, `|S|_1 = 2|w|_1 = |T|_1`), CUT-CRIT re-derived; reproduced for `q <= 4`, `D0 <= 2`: `4128` complement checks, `1188` row sums zero, `4128` cut identities, and `D <= 0` exactly when the cut weight is `>= 0` on every mask); item 5 **PASS** (D-INV, band MONO-ALL and BASE-1 are labelled COMPUTED only and their ranges match the packet verifier; the narrowed claim is the base7 proposition's range `k <= d` at `T = 5D0`, and RED is vacuous there while FIX-K gives no upper bound on `D(G0,k)`, so no listed result covers `d < k < G0-d`); item 6 **PASS** (the R-O3B7-6 witness reproduces exactly: `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`, `p = 1100`, `D = -8,-8`, `K = 21`, not `K`-invariant; the b-form attempt at E-ID records no explicit counterexample); item 7 **PASS with repair** R-O3B8-3 (E-ID reproduced over the full packet range by a different method, the definitional lag defect and direct `e`, `Delta`: `42936` forms, no failure; the form count is reproduced from the loops; labelled COMPUTED, not proved; the scan is `7 <= m <= 18`, the lower bound was unstated); item 8 **PASS** (`ROT-CLS-(1)` for `q ∤ m` and O3 stay OPEN, no leaf upgraded, no earlier-audited claim reintroduced, no merged theorem contradicted); item 9 **PASS with caveats** (packet verifier rerun `494759` checks, `OK`, `128` s, `15` MB; `11/11` built-in mutations caught; my extra mutations: reduced ranges in B/C/E/F/H/J and the E step `k -> k+1` are caught, while a reduced `T` range in block D and removal of the COMP-INV, C-equality, G/H-kernel or window/base-nonpositivity assertions survive, the kernel branches being exercised with `17792`/`11772` off-orbit zeros); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the `c = 2` chain at its repaired scope:
  [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) (R-O3RC2-1..5),
  [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) (R-O3RC3-1..6),
  [x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) (R-O3R4-1..7),
  [x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md) (R-O3R5-1..6),
  [x10-o3-base6-506.md](x10-o3-base6-506.md) (R-O3B6-1..5) and
  [x10-o3-base7-506.md](x10-o3-base7-506.md) (R-O3B7-1..6), with their
  reviews, and the imported statements at their audited scope
  (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the zone identity (R-O3RC3-3),
  `SLIP-ZERO`, `ROT-CLS-ZERO`, `E-SYSTEM`, E-FIX, FIX-K, FIX-K-GEN,
  FIX-MONO-GEN, C-K-STEP-GEN, G-DIFF-POS, RED).
- Re-derived WINDOW-BASE, MID-CLOSED, CORNER-G, COMP-INV and CUT-CRIT by
  hand, checking for each step which audited import it uses and at which
  exact hypothesis.
- Wrote the independent verifier with a different representation (tuples of
  letters), a different defect definition (the definitional `n_11` count,
  never the `C2-DEFECT` formula) and no shared code, then ran it.
- Reran the packet verifier unchanged (default and `--mutate`), and
  mutation-tested copies in `/tmp/opencode/b8mut` (the committed file was
  never modified).
- Checked every row of the packet's 11-row verdict table against my own
  computations and the scope statements against the earlier audits.

## 2. Item 1: WINDOW-BASE (PASS with repairs R-O3B8-1, R-O3B8-2)

**The two monotonicities, as checked.**

- (i) [fixed-`K` family] `D(qT'+rho, qT'+rho-K) <= D(qT*+rho, k*)` for
  `T' >= T*`. Direction: FIX-K-GEN gives
  `D(G+q,k+q) - D(G,k) = -2 #{a : p_a = 1, p_{a-K} = 0} <= 0`, so `D`
  decreases as `T` grows at fixed `K`; the chain from `T` down to `T*` is
  monotone in this sense. Scope: every step needs `K <= G_t-2d`, which holds
  for every `T_t >= T*` by the definition of `T*`. Import: Theorem
  FIX-K-GEN ([x10-o3-base7-506.md](x10-o3-base7-506.md) Sec. 3, audited
  R-O3B7-1). Correct.
- (ii) [fixed-`k` difference]
  `D(qT+rho,k) = D(5d+q+rho,k) - (T-5D0-1) cut_A(p)` for
  `k in [2d,2d+q)`, `T >= 5D0+1`, hence the window at `5D0+1` dominates.
  Direction: `cut_A >= 0`. Scope: G-DIFF-POS holds at every intermediate
  `G >= G0+q` because `k < 2d+q <= 4d+q+rho = (G0+q)-d`; every such
  instance has `m > 6d`. Import: Theorem G-DIFF-POS
  ([x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md) Sec. 2.3, audited
  R-O3R5-1..6). Correct.
- (iii) [window at `5D0+1`] `D(G0+q,k) = D(G0,k) - cut_A` for
  `k in [2d,2d+q)`. `k <= G0-d = 4d+rho` is right. But at `rho = 0` the
  first instance is `G0 = 5d`, `m = 6d` exactly, outside the audited scope
  `m > 6d` of G-DIFF-POS (and of the zone identity). There the step is
  Theorem SLIP-ZERO: `D = -(T-D0) cut_A` at `T = 5D0` and at `T = 5D0+1`,
  whose difference is `-cut_A`. R-O3B8-1 records the case split; the
  identity is unchanged. (CORNER-G already treats the same boundary.)
- (iv) [dominance] `D(qT*+rho,k*) <= D(q(5D0+1)+rho,k*)` for `T* > 5D0`.
  The proof's "(i) at `T' = T*`" is an equality and contributes nothing;
  the content is (ii) at the fixed `k*`, valid since `T* >= 5D0+1`. The
  note's final remark ("(iv) uses only the first" monotonicity) is
  consistent. Correct.

**The `T*` range (R-O3B8-2).** `T* = max(5D0, ceil((K+2d-rho)/q))` is
`>= 5D0` by definition, so the attained values lie in
`[5D0, max(5D0, T-2D0)]`, not in `[3D0, T-2D0]`: the lower endpoint `3D0` is
never attained, and when `T < 7D0` the top `T-2D0` is below `5D0`, so the
whole interval `[3D0,T-2D0]` can miss every window point (e.g. `D0 = 1`,
`T = 6`). The packet's phrasing `[3D0,T-2D0]` is the unclamped ceil; the
note now states the attained range. This does not affect the reduction:
(iv) is only used for `T* > 5D0`, and `T* = 5D0` ends at the base.

**Independent reproduction** (Block W of the audit verifier, every mask):
(iii) `2288` checks for `q <= 5`, `D0 <= 2`, every `rho`, every window `k`;
(ii) `4576` checks for `q <= 4`, `D0 <= 2`, `T in {5D0+1, 5D0+2}`; (i)
`31656` checks for `q <= 4`, `D0 <= 2`, `T in {5D0,5D0+1,5D0+2}`, every
`K in [d, qT-2d]`, with `10056` equal steps, every one satisfying
`minperiod(p) | gcd(q,K)`; (iv) `1128` checks for `q <= 4`, `D0 <= 2`,
`Tmax = 5D0+5`, every `K`, with strict domination exercised and the attained
`T*` covering `[5D0, Tmax-2D0-1]`. No violation.

## 3. Item 2: MID-CLOSED (PASS)

**The proof.** Assume the base statement: for every binary `q`-periodic `p`
and every `k in [1,G0)`, `D(G0,k) <= 0`, and `D(G0,k) = 0` at a non-orbit
`k` implies `minperiod(p) < q`. Let `T > 5D0`, `4d+rho < k <= G-d`,
`K = G-k in [d, G-4d-rho)`.

- `T* = 5D0` iff `K <= 3d+rho` (exactly: `K+2d-rho <= 5d`). Then the chain
  (i) reaches `(G0,k0)`, `k0 = G0-K in [2d, G0)` (since `K >= d`), and the
  base gives `D(G0,k0) <= 0`.
- `T* > 5D0`: `D(G,k) <= D(G*,k*)` by (i), `<= D(G0+q,k*)` by (ii),
  `= D(G0,k*) - cut_A <= D(G0,k*) <= 0` by (iii) and the base at
  `k* in [2d,2d+q) < G0`.
- Kernel: if `D(G,k) = 0` every inequality is an equality, so
  `D(G0,k*) = cut_A = 0`; hence `p` is `k*`-invariant and
  `minperiod(p) | gcd(q,k*)`, which is `< q` at non-orbit `k*`; and
  `k* ≡ k (mod q)` with `G0 ≡ G ≡ rho (mod q)` preserves the orbit
  condition. In the first case `D(G0,k0) = 0` and the base kernel applies.

The exact hypothesis used is the base statement at `T = 5D0` on `[2d, G0)`
and on `k0 >= 2d`, i.e. a subset of `k < G0`; nothing else is assumed. The
proof is correct.

**`rho = 0`.** Then the base is Theorem SLIP-ZERO
([x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) Sec. 2.1): `D = -(T-D0) cut_A`
for every `k`, so `D <= 0` and `D = 0` iff `cut_A = 0` iff `p` is
`k`-invariant iff `minperiod(p) | gcd(q,k)`, which is `< q` at non-orbit `k`.
The note's claim that the middle range is unconditional at `rho = 0` is
therefore correct.

**Independent reproduction.** Block S: SLIP-ZERO for `q <= 5`, `D0 <= 3`,
`T in [5D0,5D0+2]`, every `k in [1,G)`, every `p` (including the boundary
`m = 6d` at `T = 5D0`): `24804` forms, `7578` zeros, every zero with
`minperiod | gcd(q,k)`. Block M: `rho = 0`, `q <= 6`, `D0 <= 2`,
`T in [5D0,5D0+3]`, every `k`, every `p`: `45088` forms, `7680` of them in
the middle range, `3024` off-orbit zeros all at `minperiod < q`. Block M+:
the middle range at `rho > 0`, `T in {5D0+1, 5D0+2}`, `q <= 6`, `D0 <= 2`
(where the base itself is scanned in Block B): `16848` mask checks, no
violation. This is evidence for the conclusion in range; the implication
itself is the hand proof above, which I re-derived step by step.

## 4. Item 3: CORNER-G (PASS)

**The proof.** At `d = q`: for `rho > 0` or `G > 5q`, `m = G+q > 6q = 6d`
(at the second instance `m = G+2q`, even larger), and
`k < q = d <= G-d` (as `G >= 5q`), so G-DIFF-POS applies with its exact
range `k <= G-d`. For `rho = 0`, SLIP-ZERO gives `D = -(T-1) cut_A` at `T`
and `T+1`, difference `-cut_A`. `cut_A = 0` iff `p_c = p_{c+k}` for every
`c`. Both directions of the equality case are correct. The statement is
`G >= 5q`, `rho in [0,q)`, `k in [0,q)`; at `k = 0` both sides are `0`
trivially.

**Independent reproduction by a different method** (Block C: the
definitional defect, no form matrix, no zone identity): `q <= 6`, every
`rho`, every `k < q`, `T in {5,6,7}`, every `p`: `10344` mask checks, the
identity `D(G+q)-D(G) = -cut_A` exact, and `2544` equalities, each exactly
when `p` is `k`-invariant. This includes the boundary `T = 5`, `rho = 0`
(`m = 6d`), where the statement is SLIP-ZERO's.

## 5. Item 4: COMP-INV, CUT-CRIT (PASS)

**The proof, line by line.** For a binary circular word `X` of length `N`,
`n_00(X) - n_11(X) = sum_j [(1-X_j)(1-X_{j+s}) - X_j X_{j+s}] = N - 2|X|_1`
(the cross terms cancel). Complementing `p` complements `u, w, P, v, z`, so
`S` and `T` are complemented and `n_11` becomes `n_00`. `z` is an anagram of
`P` and `w = P ++ v`, so `|S|_1 = |w|_1 + |v|_1 + |P|_1 = 2|w|_1 = |T|_1`,
and both words have length `2m`; hence `n_00(S)-n_11(S) = n_00(T)-n_11(T)`,
i.e. `n_00(S)-n_00(T) = n_11(S)-n_11(T)`, which is `D(1-p) = D(p)`. The
argument uses only the normal form (no `m > 6d`, no `k` range), so the
verdict's "for every `G`, `d`, `k`" is right.

**CUT-CRIT.** `D(p) = p^T M p` with `M` symmetric and no constant term.
`D(1-p) = D(p)` gives `p^T M 1 = 0` for every `p` (using
`1^T M 1 = D(1) = 0`), i.e. `M 1 = 0`. For binary `p`,
`sum_{a<b} M_ab (p_a-p_b)^2 = -p^T M p` (the diagonal is `-sum_b M_ab`
per row), so `D(p) = -sum_{a<b} M_ab (p_a-p_b)^2`; and `p^T M p` equals
`sum_{a in A, b notin A} M_ab` negated for `A = supp(p)` because
`(M p)_a = -sum_{b notin A} M_ab` for `a in A`. Every subset `A` is a
support, so `D <= 0` on the cube iff every cut has nonnegative weight, and
`D(p) = 0` iff that cut has zero weight. Correct.

**Independent reproduction** (Block K, `q <= 4`, `D0 <= 2`, every `rho`,
`T in {5D0,5D0+1}`, `k <= min(G,3q)`): `4128` complement checks
`D(1-p) = D(p)`; `1188` row sums, all zero, with `M` symmetric and the
constant term zero; `4128` checks `D(p) = p^T M p = -sum_{a<b} M_ab (p_a-p_b)^2`;
`4128` cut weights, all equal to `-D(p)`, and `D(p) <= 0` exactly when the
cut weight is `>= 0` (all `4128` cut weights are nonnegative in range).

## 6. Item 5: the labels and the narrowed claim (PASS)

- **D-INV** is labelled COMPUTED exact only (verdict row 7, Sec. 5 table),
  for `q <= 6`, `D0 <= 2`, every `rho`, `T in [5D0,5D0+3]`, `k <= d`. The
  label is correct and the range matches Block F of the packet verifier
  (`1240` forms).
- **Band MONO-ALL** is labelled COMPUTED exact only (verdict row 6), for
  `q <= 6`, `D0 <= 2`, `T in {5D0,5D0+1,5D0+2}`, `k < 2d`, with the step
  `k -> k+q` at `T -> T+1`; the equality-case warning is correct (the
  R-O3B7-6 witness, Sec. 7 below). The label is correct.
- **BASE-1** is labelled COMPUTED exact only (verdict row 8), `q <= 14`,
  every `rho`, every `k in [1,G0)`. Correct; its `5421` forms reproduce the
  base7 audit's extended count.
- **The narrowed claim.** The base7 proposition (R-O3B7-5) gives the base
  statement for `T > 5D0` and `k <= d + (T-5D0) q`, so at `T = 5D0` only
  `k <= d`. For `d < k < G0-d` nothing listed covers the base: Corollary RED
  at `T = 5D0` is the identity `D_G0 = D_G0` (vacuous), and Theorem FIX-K at
  `T = 5D0` gives only `D(G0+q,k+q) <= D(G0,k)`, which is a lower, not an
  upper, bound for `D(G0,k)`; WINDOW-BASE and MID-CLOSED reduce to the base
  rather than prove it, and CORNER-G is at `D0 = 1`, inside BASE-1's range.
  So "even with all four the reduction reaches the base only for `k <= d`"
  is correct. (The note's parenthetical says only that FIX-K needs
  `k > G0-d`; the stronger point is that even there it does not prove the
  base. This is an observation, not a repair.)
- The base statement itself is labelled OPEN (verdict row 9) with the scan
  `q <= 8`, `D0 <= 3`; that range is a subset of base6's extended range
  (`q <= 12`, `D0 <= 3`), as the note says.

## 7. Item 6: the failed approaches (PASS)

- **Band MONO-ALL zone comparison, equality case false.** The witness
  `q = 4`, `D0 = 1`, `rho = 2`, `T = 5`, `k = 1`, `p = 1100` reproduces
  exactly (audit verifier Block R1): `G = 22`, `m = 26`,
  `D(G) = D(G+q) = -8` at the step `(k, T) -> (k+q, T+1)`, `K = G-k = 21`,
  `K mod q = 1`, `p` is not invariant under the shift `1` (minimal period
  `4`). The reason recorded is right: the FIX-K-GEN zone comparison needs
  every `e`-argument `>= K`, exactly `K <= G-2d`; here `K = 21 > G-2d = 14`,
  so the boundary terms appear.
- **b-form at E-ID.** The note records only "not completed"; there is no
  explicit counterexample to check. (The rotcls2 audit's recorded fact that
  E-ID is not a polynomial identity in the gap difference `e` is its own,
  and is not claimed here.)

## 8. Item 7: E-ID (PASS with repair R-O3B8-3)

The formula stated in Sec. 7 is exactly Lemma E-ID of
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) Sec. 2.1, for
`0 <= s <= G-q`. The note labels it COMPUTED exact, not proved (verdict row
10, Sec. 7 text, ledger), which is correct.

**What the packet verifier checks.** Block J loops `m in [7,18]`,
`q in [2,4]`, `D0 < m/q`, `k in [0,G)`, `s in [0,G-q]`, every mask. The
count `42936` is reproduced exactly from these loops (summing
`2^q G (G-q+1)` over the range, with the `G-q+1` clamped at `0`). The note
writes only `m <= 18`; the lower bound `m >= 7` is the loop's, hence
R-O3B8-3.

**Independent reproduction by a different method** (Block J of the audit
verifier: `D_s` is the definitional `n_11(S,s)-n_11(T,s)` at lags `s` and
`s+q`, and `e_t = z_t - P_t`, `Delta_j = p_{j+rho} - p_j` are computed
directly): the full range `7 <= m <= 18`, `q <= 4`, every `d`, `k`, `s`,
mask: `42936` forms, no failure. So the whole scanned range, not a part of
it, is reproduced by the different method.

## 9. Item 8: scope (PASS)

- `ROT-CLS-(1)` for `q ∤ m` is stated OPEN (verdict row 11, Sec. 8, ledger);
  O3 stays OPEN; no leaf is upgraded; milestone 2 is not claimed.
- The repaired statements of the earlier audits are used as repaired: the
  zone identity at its audited scope with R-O3RC3-3 (the false termwise
  step is not re-derived), the kernel lag `G-d` (R-O3RC3-6), `C`'s
  `D0`-independence only for `k < q` (not claimed here), the narrowed
  `T`-propagation (R-O3R4-2, R-O3R4-4), R-O3R5-1..6 (G-DIFF-POS only for
  `k <= G-d`, which is all the note uses), R-O3B6-1..5 and R-O3B7-1..6.
- No merged theorem is contradicted: `ROT-CLS-ZERO` (`q | m`) is untouched,
  `SLIP-ZERO` is used consistently (also as the base at `rho = 0`), the
  G-DIFF-POS range is respected (with the `m = 6d` boundary of
  R-O3B8-1), and the base7 statement that the FIX-MONO-GEN equality case
  fails in the band `k < 2d` is repeated, not contradicted.
- `E-ID` is not used as proved; `h >= 2d` and `c = 3` are not started.

## 10. Item 9: the verifier (PASS with caveats)

- **Rerun.** `python3 docs/research/verify_506_x10_o3_base8.py`: `494759`
  checks, `OK`, `128` s, peak memory `15` MB (measured; the note records
  about `2.5` min and `15` MB). `--mutate`: `11/11` caught, `OK`.
- **Do the checks test the stated claims?** Yes in content: A the
  `C2-DEFECT`/definitional/zone regression; B COMP-INV and zero row sums;
  C CORNER-G identity and both equality directions; D the window identity,
  fixed-`K` monotonicity, `T*`-dominance and scanned nonpositivity;
  E band MONO-ALL; F D-INV; G BASE-1; H the base at `T = 5D0`; J E-ID; I
  the pinned witnesses. The kernel branches are exercised (`17792`
  off-orbit zeros in G, `11772` in H, counted with an instrumented copy).
- **Do the ranges match the note's claims?** Every block matches the note's
  table, with one exception: J starts at `m = 7` (R-O3B8-3). Block D's
  `T`-step count inside the fixed-`K` monotonicity is not pinned by a form
  count (see the mutation table).
- **Mutations** (copies in `/tmp/opencode/b8mut`, the committed file never
  modified). Built in: all eleven caught. Additional mutations I tried:

  | mutation | caught? |
  |---|---|
  | Block B `k` range `[1,G)` -> `[1,G-1)` | yes (form count) |
  | Block E step `(T+1,k+q)` -> `(T+1,k+1)` | yes (the MONO check itself) |
  | Block F `k <= d` -> `k < d` | yes (form count) |
  | Block J `s <= G-q` -> `s < G-q` | yes (form count) |
  | Block H `k` range reduced by 2 | yes (form count) |
  | Block E `k < 2d` range reduced by 1 | yes (form count) |
  | Block B COMP-INV mask assertion -> `True` | **no** (COMP-INV follows from the checked zero row sums) |
  | Block C equality assertion -> `lhs <= 0` | **no** (it follows from the identity check and `cut_A = 0` iff `k`-invariant) |
  | Block G kernel assertion -> `True` | **no** (no other check tests the kernel; the branch is exercised) |
  | Block D window nonpositivity -> `True` | **no** (it follows from base nonpositivity and (iii)) |
  | Block D base nonpositivity -> `True` | **no** (no other check tests it) |
  | Block D fixed-`K` steps `range(Ts,Ts+4)` -> `range(Ts,Ts+3)` | **no** (block D's form count does not depend on the `T` steps) |

  The surviving mutations are either implied by other checked assertions or
  are the known weakness that a claim checked in exactly one place survives
  its own removal; no surviving mutation makes a checked claim false.

## 11. The note's 11-row verdict table

| row | claim | audit |
|---|---|---|
| 1 | COMP-INV PROVED, `2940` forms | correct (proof re-derived; reproduced on a reduced range) |
| 2 | CUT-CRIT PROVED | correct (re-derived) |
| 3 | CORNER-G PROVED HERE, `609` forms | correct (proof and a different-method reproduction) |
| 4 | WINDOW-BASE PROVED, `108` forms | correct (R-O3B8-1, R-O3B8-2) |
| 5 | MID-CLOSED PROVED from the base | correct |
| 6 | MONO-ALL band COMPUTED, equality not FIX-MONO-GEN | correct (witness exact) |
| 7 | D-INV COMPUTED | correct |
| 8 | BASE-1 COMPUTED | correct |
| 9 | base at `T = 5D0` OPEN, computed `q <= 8`, `D0 <= 3` | correct |
| 10 | E-ID COMPUTED, `q <= 4`, `7 <= m <= 18` | correct (R-O3B8-3 for the range) |
| 11 | `ROT-CLS-(1)` OPEN, O3 OPEN | correct |

## 12. Repairs applied

- **R-O3B8-1** (Sec. 4.1(iii); repair note; ledger): the single `G`-step at
  `G0` has `m = 6d` when `rho = 0`, outside G-DIFF-POS's `m > 6d`; there the
  step is Theorem SLIP-ZERO. The identity is unchanged.
- **R-O3B8-2** (Sec. 4.1(i); the packet-question line; summary bullet 1;
  ledger): `T* = max(5D0, ...)` attains only values in
  `[5D0, max(5D0,T-2D0)]`, not `[3D0,T-2D0]`; (iv) covers only `T* > 5D0`,
  and `T* = 5D0` ends at the base.
- **R-O3B8-3** (Sec. 7; Sec. 9 block J; verdict row 10; summary; ledger):
  the E-ID scan is `7 <= m <= 18`, not every `m <= 18`.
- The O3 gap-map entry gains this audit's paragraph and AUDIT-STATUS.

No proved theorem or finite count changes. The packet's computed statements
are reproduced by the independent verifier at the ranges it states.

## 13. Ledger

**Question.** Is the O3-base8 packet
([x10-o3-base8-506.md](x10-o3-base8-506.md), its verifier, the O3 gap-map
update) correct at its stated scope: the endpoint-window reduction
WINDOW-BASE for every `T*`, MID-CLOSED, CORNER-G, COMP-INV/CUT-CRIT, the
labels of D-INV, band MONO-ALL and BASE-1, the narrowed reduction claim, the
failed approaches, the E-ID computation, the scope, and the verifier?

**Result.** All nine items pass; three repairs (R-O3B8-1 to R-O3B8-3).
CORNER-G is correct and is a genuine instance of the audited G-DIFF-POS
(with SLIP-ZERO at the `rho = 0` boundary). COMP-INV and CUT-CRIT are correct
and hold for every `G`, `d`, `k`. WINDOW-BASE is correct as a reduction: the
two monotonicities have the right direction, scope and import, the window at
`5D0+1` is the base minus `cut_A`, and the domination over the full `T*`
range reproduces on every mask; the only defects are the `m = 6d` boundary
in (iii)'s proof (R-O3B8-1) and the overstated `T*` range (R-O3B8-2).
MID-CLOSED is correct, conditionally on the base and unconditionally at
`rho = 0`, and the `rho = 0` case is reproduced exhaustively. D-INV, band
MONO-ALL and BASE-1 stay COMPUTED, and even with all four the reduction
reaches the base only for `k <= d` at `T = 5D0`. The R-O3B7-6 witness is
exact. E-ID is reproduced over the full packet range by a different method
and stays computed (R-O3B8-3 for the unstated `m >= 7`). `ROT-CLS-(1)` for
`q ∤ m` and O3 stay OPEN.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of WINDOW-BASE,
MID-CLOSED, CORNER-G, COMP-INV and CUT-CRIT; exact finite computation for
the scanned statements (complete for the stated ranges, not proof beyond
them). Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `5m < 6L`; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word.

**Evidence.** [verify_506_x10_o3_base8_audit.py](verify_506_x10_o3_base8_audit.py)
(`455856` checks, `OK`, about `13` s, `15` MB peak, `8/8` mutations; no code
shared with the packet verifier), the packet verifier rerun (`494759`
checks, `OK`, `128` s, `11/11` built-in mutations), and the mutation table of
Sec. 10.

**Failed approaches.** (i) Proving the window at `T = 5D0+1` unconditionally:
the only route found is the base at `k in [2d,2d+q)`, which is open. (ii)
Closing the middle range without the base: the chain always ends at a window
point or at the base. (iii) Proving band MONO-ALL by the FIX-K-GEN zone
comparison: the equality case is false in the band (R-O3B7-6 witness). (iv)
`E-ID` by the b-form: not completed. (v) The exact `T*` range as
`[3D0,T-2D0]`: false, the `max` floors it at `5D0` (R-O3B8-2).

**Recommended next packet.** (i) Prove the base statement on `k < G0`, or at
least on `[2d,2d+q)`; any one of MONO-ALL in the band (with its exact
equality case), D-INV or BASE-1 shrinks the corner. (ii) Prove `E-ID` and
then that the E-system forces the `q`-orbit. (iii) Only then `h >= 2d` and
`c = 3`.

**Branch and commit.** `research/506-s50-o3base8audit-20261218`, based on
`research/506-s50-o3base8-20261218` (`8417594e`) with `origin/optimal-noisy`
merged; this review, the audit verifier, the repaired note and the O3
gap-map audit update are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3B8-1 to R-O3B8-3 (applied on this audit branch); O3 stays OPEN.**
