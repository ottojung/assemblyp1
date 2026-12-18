# Independent audit of `x10-o3-base9-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3B9-1 to
R-O3B9-5.** The audited packet is [x10-o3-base9-506.md](x10-o3-base9-506.md)
(branch `research/506-s50-o3base9-20261218`, tip `9afca3ff`, packet commit
`0fc0a793`), with its verifier
[verify_506_x10_o3_base9.py](verify_506_x10_o3_base9.py) and the O3 gap-map
update. This review was written on branch
`research/506-s50-o3base9audit-20261218`, based on the packet branch with
`origin/optimal-noisy` (`5f749be8`) merged. Issue #506, milestone 2, under
the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
**O3 stays OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_base9_audit.py](verify_506_x10_o3_base9_audit.py),
written from scratch for this audit with no code shared with the packet
verifier: a `q`-periodic binary word is a tuple of `q` letters, and the
defect is the *definitional* ordered pair count `n_11(S,s) - n_11(T,s)` on
the two length-`2m` circular words `S = w v z`, `T = w w`; quadratic forms
are recovered by polarisation and enumerated on the whole cube by a
Gray-code walk, never by the `C2-DEFECT` formula. Standard library only,
exact integers and `Fraction`s, no randomness, no floating point in any
decision. Default run: `6,260,798` checks in about `38` s; peak memory
`16` MB (measured), far below `2 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | WIN-AFF, TRIG, X-NSD, D0-MONO, WIN-RED, WIN-KERN, Lemma AP: every proof line, scope and import | **PASS with repair** R-O3B9-1: all seven statements re-derived line by line and reproduced on every mask; the `rho = 0` line of WIN-AFF derives its value from the zone identity at `m = 6d`, the boundary outside that identity's audited scope, and is SLIP-ZERO's |
| 2 | The window base for every `D0` is equivalent to `D0 = 1`; the kernel for `D0 >= 2` follows from the `D0 = 1` value bound | **PASS with repair** R-O3B9-3: both directions correct for the family statement; the computed statement is exactly BASE-1 at the window (`D(1)(p) <= 0` for every binary `p`, `q <= 14`); the WIN-KERN sentence `minperiod \| gcd(q,rho,j) < q` is narrowed because `rho = j = 0` is the excluded orbit point, and WIN-RED's quantifier is stated over the family |
| 3 | Window base at `rho = 0` (SLIP-ZERO), `j = 0` and `j = rho`: `-D0 Q(rho)`, `-2 D0 Q(rho)` | **PASS**: both closed forms and the `rho = 0` family reproduced exactly, including the kernels |
| 4 | Same-`T` step `D(G,k+q) - D(G,k) = Q(j) - Q(rho-j)` from FIX-K-GEN and G-DIFF-POS | **PASS with repair** R-O3B9-4: the proof is exact and both import steps are reproduced separately; the lemma statement needs `rho in [0,q)` |
| 5 | BASE-1 at the window scanned for `q <= 14`: reproduce by a different method, state the range, check the label | **PASS**: reproduced at the full `q <= 14` range (`1014` forms, `35950` zeros, `2174` non-orbit zeros all at `minperiod < q`); labelled COMPUTED exact, not proved |
| 6 | Failed approaches: the `q = 2`, `rho = 1`, `j = 1`, `p = 10` counterexample; the off-window `D0`-affinity | **PASS with repair** R-O3B9-2: `-4 > -8` reproduces exactly; the off-window non-affinity is now pinned (`q = 3`, `rho = 1`, `k = 5`, `p = 100`: `-9,-16,-24`) |
| 7 | Scope: `ROT-CLS-(1)` for `q ∤ m` OPEN, O3 OPEN, no leaf upgraded, no removed claim reintroduced, no merged theorem contradicted | **PASS** |
| 8 | The verifier: rerun, non-vacuity, ranges against the note | **PASS with repair** R-O3B9-5: `555947` checks, `OK`, `8/8` built-in mutations, every range matches; the note's "every block asserts its exact form count" holds only for the scan blocks A-F; several mask-level assertions are checked in exactly one place (details in Sec. 10) |

AUDIT-STATUS: <<item 1 **PASS with repair** R-O3B9-1 (WIN-AFF, TRIG, X-NSD, D0-MONO, WIN-RED, WIN-KERN and Lemma AP re-derived line by line at their exact scope and imports; the rho = 0 line of WIN-AFF is SLIP-ZERO's, since G0 = 5d has m = 6d, the boundary outside the zone identity; reproduced with a from-scratch definitional n_11 verifier on every mask: WIN-AFF/D0-MONO 609 forms, X-NSD cube and kernel 384, closed forms 189, Lemma AP with both imports 975, window D(1) <= 0 at q <= 14 (1014 forms, 35950 zeros, 2174 non-orbit zeros all at minperiod < q), window kernel 609 forms with 978 non-orbit zeros, WIN-RED 695); item 2 **PASS with repair** R-O3B9-3 (both directions of the equivalence: value is WIN-RED from the proved X-NSD, kernel for D0 >= 2 is WIN-KERN from the computed D(1) <= 0; the computed statement is exactly BASE-1 at the window, D(1)(p) <= 0 for every binary q-periodic p at q <= 14; WIN-RED's quantifier is the family one, D(D0) <= 0 for every D0, the per-D0 reverse direction not being proved; the WIN-KERN sentence minperiod | gcd(q,rho,j) < q is narrowed, the case rho = j = 0 being the excluded orbit point k = 2d); item 3 **PASS** (j = 0 gives -D0 Q(rho), j = rho gives -2 D0 Q(rho), rho = 0 is SLIP-ZERO's -4D0 Q(j), all reproduced exactly with their kernels); item 4 **PASS with repair** R-O3B9-4 (Lemma AP re-derived from FIX-K-GEN at (G,k) and G-DIFF-POS at (G,k+q), the m = 6d boundary by SLIP-ZERO, both import steps checked separately; the statement needs rho in [0,q)); item 5 **PASS** (BASE-1 at the window reproduced independently at the full q <= 14 by a different method, polarization plus Gray-code cube enumeration of the definitional defect; labelled COMPUTED, not proved); item 6 **PASS with repair** R-O3B9-2 (the q = 2, rho = 1, j = 1, p = 10 witness -4 > -8 reproduces exactly; the off-window non-affinity is pinned at q = 3, rho = 1, k = 5, p = 100 with D = -9,-16,-24, and q = 2, rho = 1, k = 1, p = 10 has slope -8 where X = -4); item 7 **PASS** (ROT-CLS-(1) for q not dividing m and O3 stay OPEN, no leaf upgraded, no earlier-audited claim reintroduced, no merged theorem contradicted); item 8 **PASS with repair** R-O3B9-5 (packet verifier rerun 555947 checks, OK, 131 s, 13 MB, 8/8 built-in mutations; ranges match the note; extra mutations: the step sign flip and the defect/Q/X mutations are caught, while dropping the affine, X-kernel, closed-form mask-level or E-bound assertions survives, a reduced mask loop in A/C/D survives, and the F kernel assertion becomes a tautology under minperiod <= q; kernel branches exercised with 2174/978 non-orbit zeros)>>

## 1. Method

- Read the packet note and verifier, the O3 entry of the gap map, the scope
  lock, and the `c = 2` chain at its repaired scope:
  [x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) (R-O3RC2-1..5),
  [x10-o3-rotcls3-506.md](x10-o3-rotcls3-506.md) (R-O3RC3-1..6),
  [x10-o3-rotcls4-506.md](x10-o3-rotcls4-506.md) (R-O3R4-1..7),
  [x10-o3-rotcls5-506.md](x10-o3-rotcls5-506.md) (R-O3R5-1..6),
  [x10-o3-base6-506.md](x10-o3-base6-506.md) (R-O3B6-1..5),
  [x10-o3-base7-506.md](x10-o3-base7-506.md) (R-O3B7-1..6) and
  [x10-o3-base8-506.md](x10-o3-base8-506.md) (R-O3B8-1..3), with their
  reviews, and the imported statements at their audited scope
  (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the zone identity (R-O3RC3-3),
  `SLIP-ZERO`, `ROT-CLS-ZERO`, `E-SYSTEM`, E-FIX, FIX-K, FIX-K-GEN,
  FIX-MONO-GEN, C-K-STEP-GEN, G-DIFF-POS, CORNER-G, COMP-INV,
  WINDOW-BASE, MID-CLOSED, RED).
- Re-derived WIN-AFF, TRIG, X-NSD, D0-MONO, WIN-RED, WIN-KERN and Lemma AP
  by hand, checking for each step which audited import it uses and at which
  exact hypothesis.
- Wrote the independent verifier with a different representation (tuples of
  letters), a different defect definition (the definitional `n_11` count,
  never the `C2-DEFECT` formula) and no shared code, then ran it.
- Cross-checked the packet verifier's `C2-DEFECT` primitive against the
  definitional defect on `q <= 6`, `D0 <= 3`, `T in {5D0,5D0+1}`, every
  `k`, every `p`: no mismatch.
- Reran the packet verifier unchanged (default and `--mutate`), and
  mutation-tested copies in `/tmp/opencode/b9mut` (the committed file was
  never modified).
- Checked every row of the packet's 12-row verdict table against my own
  computations and the scope statements against the earlier audits.

## 2. Item 1: the analytical statements (PASS with repair R-O3B9-1)

**Lemma WIN-AFF.** Re-derived from the five zone sums at
`(G0,k) = (5d+rho, 2d+j)`, `K = 3d+rho-j`, using `F(a) = p_{a+j}-p_a` and
`H(a) = p_{a+j-rho}-p_a` modulo `q` (E-FIX) and `r ≡ rho (mod q)`:

- `R1 = D0 (S(j-rho) - W - S(j) + S(rho))`,
- `R2 = D0 (S(j) - W + S(j-rho) - S(rho))`,
- `R3 = D0 (W - S(j-rho) - S(j) + S(rho))`,
- `R5 = 2D0 (S(j) - S(rho) + S(j-rho) - W)`,
- `R4 = 4D0 (S(j) - W) + 2 sum_{a<rho} F(a) p_a
  + 2 sum_{i<j} (p_i - p_{rho+i}) p_{rho-j+i}`.

Summing gives `X = 5S(j) + 3S(j-rho) - S(rho) - 7W` and the displayed `Y`;
the rewrite `X = -(5/2)Q(j) - (3/2)Q(j-rho) + (1/2)Q(rho)` is exact because
`Q(l) = 2(W - S(l))`. Every hypothesis used is `x >= K` for the paired
`e`-arguments, which holds at the window (`K >= 3d-q`, `d >= q >= 2`); the
one exception is `rho = 0`, where `G0 = 5d` gives `m = 6d` exactly, the
boundary of the zone identity's `m > 6d` scope. The value there is
Theorem SLIP-ZERO's, which the lemma and repair R-O3B9-1 now state. The
`R4` line is correct but compressed: the `F`-part of `[K,3d+rho)` is absorbed
into the `2D0` periods plus the arc `[0,rho)`, and the displayed second sum
is only the `(H-F)` correction at `x = rho-j+i`.

**Lemma TRIG.** The identity
`14 - 10 cos beta - 6 cos(beta-gamma) + 2 cos gamma
= 5|1-y|^2 + 3|1-y/x|^2 - |1-x|^2` is checked exactly as a Laurent
polynomial identity in `x = e^{i gamma}`, `y = e^{i beta}`. The proof's
Cauchy-Schwarz step
`10cos beta + 6cos(beta-gamma) <= sqrt(136+120c)`, `c = cos gamma`, is
correct, and `(14+2c)^2 - (136+120c) = 4(c-1)(c-15) >= 0` for `c <= 1`
(exactly checked: the quadratic has roots `1, 15` and is `>= 0` outside
`[1,15]`; on `[-1,1]` it is decreasing with minimum `0` at `c = 1`).
Equality forces `c = 1` and Cauchy-Schwarz equality, hence
`x = y = 1`. No gap.

**Lemma X-NSD.** `X` is circulant; on the character `m`,
`x = zeta^{m rho}`, `y = zeta^{m j}` and the eigenvalue is
`-(1/2) E(beta,gamma)` with `beta = 2 pi m j/q`, `gamma = 2 pi m rho/q`,
because the symbol of `Q(l)` is `|1 - zeta^{ml}|^2`. TRIG gives
`lambda(m) <= 0`, with equality iff `m rho ≡ m j ≡ 0 (mod q)`, so the kernel
is the space of functions constant on the cosets of `<rho,j>`; for binary
`p` that is `minperiod(p) | gcd(q,rho,j)`. Reproduced on the cube for
`q <= 10`, every `rho`, `j`, every `p` (`384` forms): `X <= 0` and the kernel
both hold. (The cube check is not a proof for all of `R^q`; the symbol proof
is.)

**Corollary D0-MONO.** `D(D0+1) - D(D0) = X` by WIN-AFF's linearity, and
`X <= 0`. Reproduced on every mask for `q <= 8`, `D0 <= 3` (`609` forms,
part of Block A).

**Corollary WIN-RED.** One direction is `D0 = 1`; the other is
`D(D0) <= D(1)` by iterating D0-MONO. Both directions are correct; the
value statement only.

**Corollary WIN-KERN.** From `D(D0) = 0`,
`D(1) = -(D0-1)X`; `X <= 0` and the computed `D(1) <= 0` force `X = 0` and
`D(1) = 0`; X-NSD gives `q | rho`, `q | j`, i.e. `rho = j = 0`, which is the
orbit point `k = 2d`. Repair R-O3B9-3 narrows the final sentence, which
wrote `minperiod | gcd(q,rho,j) < q` without excluding that case: for
non-orbit `k` the kernel clause is vacuous.

**Lemma AP.** Re-derived from FIX-K-GEN at `(G,k)` (`K = G-k <= G-2d` since
`k >= 2d`, `K mod q = rho-j`, so the step is
`-2#{p_a = 1, p_{a-K} = 0} = -Q(rho-j)`) and G-DIFF-POS at `(G,k+q)`
(`k+q <= G-d`, `m = G+d > 6d`; step `-cut_A = -Q(j)`). Subtracting gives `Q(j) - Q(rho-j)`. At `G = 5d`,
`rho = 0` (`m = 6d`) both steps are SLIP-ZERO and the identity is
`0 = Q(j) - Q(j)`. Reproduced on every mask for `q <= 6`, `D0 <= 3`, every
`rho`, every admissible `k` (`975` forms), and in the same instances both
imported steps are checked separately (`m > 6d`) or SLIP-ZERO at
`m = 6d`: `FIX-K-GEN` and `G-DIFF-POS` each reproduce exactly. The statement
should say `rho in [0,q)`; the proof uses `K mod q = rho-j` (R-O3B9-4).

## 3. Item 2: the equivalence with the corner and the computed input (PASS with repair R-O3B9-3)

Both directions of the equivalence are checked:

- If the base statement holds at `D0 = 1` (value and kernel), then for
  every `D0 >= 2` the value holds by WIN-RED (`D(D0) <= D(1) <= 0`) and the
  kernel by WIN-KERN (which uses only `D(1) <= 0`).
- If it holds for every `D0 >= 1`, it holds at `D0 = 1`.

The equivalence is the family statement: `[forall D0 >= 1, forall p,
D(D0)(p) <= 0]` iff `[forall p, D(1)(p) <= 0]`. The per-`D0` reading
(`forall D0: [forall p D(D0)(p) <= 0 iff forall p D(1)(p) <= 0]`) is not
proved in the reverse direction and is not what is used; R-O3B9-3 states the
family quantifier.

The computed statement is exactly: **BASE-1 at the window**, i.e.
`D(1)(p) <= 0` for every binary `q`-periodic `p` at `k = 2q+j`, every
`q <= 14`, `rho`, `j` (base8 Block G, `5421` BASE-1 forms of which `1014`
are window forms; `203` window forms at `q <= 8` in base9 Block E). It is
COMPUTED exact, not proved, and WIN-KERN is conditional on it. WIN-RED
does not depend on any computation: it uses the proved X-NSD. The window
maxima are monotone in `D0` and nonpositive for `q <= 7`, `D0 <= 5`
(`695` forms), with no positive corner in range; so the equivalence is
exercised only in its true case, and the logical proof covers the other.

## 4. Item 3: the three proved families (PASS)

At the window:

- `j = 0`: `X = 5W + 3S(rho) - S(rho) - 7W = -Q(rho)`, `Y = 0`, so
  `D = -D0 Q(rho)`.
- `j = rho`: `X = 5S(rho) + 3W - S(rho) - 7W = -2Q(rho)`, and the two sums
  of `Y` cancel term by term, so `D = -2D0 Q(rho)`.
- `rho = 0`: SLIP-ZERO gives `D = -(T-D0) cut_A = -4D0 Q(j)` at `T = 5D0`,
  kernel `p` invariant under `k ≡ j`.

Both closed forms are reproduced on every mask for `q <= 8`, `D0 <= 3`,
every `rho` (`189` forms), with `D = 0` implying `p` is `rho`-invariant. The
`rho = 0` family is reproduced at `T = 5D0` and `5D0+1` for `q <= 4`,
`D0 <= 3`, every `k`, every `p` (`549` forms, `2478` zeros, all with
`minperiod | gcd(q,k)`). At `j = 0` and `j = rho` the point `k` is an orbit
point (`q | 2d`, `q | 3d`), so the base kernel clause is vacuous; the note
says so.

## 5. Item 4: the same-`T` step (PASS with repair R-O3B9-4)

The proof is exact (Sec. 2 above). Reproduced on every mask for `q <= 6`,
`D0 <= 3`, every `rho`, every `k in [2d, G-d-q]` (`975` forms), with the two
imported steps checked separately in every instance where `m > 6d`, and
SLIP-ZERO at both `T` at the boundary. `Q(j) - Q(rho-j)` has either sign
(`rho = 0` gives `0`; `rho = j` gives `Q(j) >= 0`; `rho = 1`, `j = 0` gives
`-Q(1) <= 0`), so the lemma is an identity, not a monotonicity; the note
does not claim otherwise. The only defect is the unstated `rho in [0,q)`
(R-O3B9-4).

## 6. Item 5: BASE-1 at the window (PASS)

The note's verdict row 9 says COMPUTED exact for `q <= 14` (BASE-1's
range), `203` forms rechecked at `q <= 8`, not proved. My verifier reproduces
the **full** `q <= 14` window scan by a different method (polarisation of the
definitional defect, Gray-code cube enumeration): `1014` forms, `35950`
zeros, `2174` zeros at non-orbit `k`, every one with `minperiod < q`. The
label is correct: this is a finite computation for the stated range, not a
proof, and the note says OPEN for the statement (row 10). The parenthetical
"also inside BASE-1, `q <= 14`" in Sec. 6 refers to base8's scan, not to the
base9 verifier; the verdict row states this correctly.

## 7. Item 6: the failed approaches (PASS with repair R-O3B9-2)

- **`rho`-monotonicity.** `q = 2`, `rho = 1`, `j = 1`, `p = 10`:
  `D(rho = 1) = -4`, `D(rho = 0) = -8` at `D0 = 1`, so `-4 > -8`. Both
  values reproduce exactly by the definitional defect (`D = X + Y` with
  `X = -4`, `Y = 0`; `-4D0 Q(1) = -8` at `rho = 0`). The claim is exact.
- **Off-window `D0`-affinity.** The note says "false ... checked" without a
  witness. Pinned here (R-O3B9-2): `q = 3`, `rho = 1`, `k = 5`, `p = 100`
  has `D = -9, -16, -24` at `D0 = 1,2,3`, so the second difference is `-1`
  and the law fails. Also `q = 2`, `rho = 1`, `k = 1`, `p = 10` has
  `D = -8,-16,-24` (affine with slope `-8`) while the window formula gives
  `X = -4`, so the `D0`-difference is not `X`. `k = 5 < 2d` for every
  `D0 <= 3` here, so it is off the window.

## 8. Item 7: scope (PASS)

- `ROT-CLS-(1)` for `q ∤ m` is stated OPEN (verdict row 12, Sec. 8, ledger);
  O3 stays OPEN; no leaf is upgraded; milestone 2 is not claimed.
- The repaired statements of the earlier audits are used as repaired: the
  zone identity at its scope with R-O3RC3-3, the kernel lag `G-d`
  (R-O3RC3-6), `C`'s `D0`-independence only for `k < q` (not claimed here),
  the narrowed `T`-propagation (R-O3R4-2, R-O3R4-4), R-O3R5-1..6 (G-DIFF-POS
  only for `k <= G-d`), R-O3B6-1..5, R-O3B7-1..6 and R-O3B8-1..3.
- No merged theorem is contradicted: `ROT-CLS-ZERO` (`q | m`) is untouched,
  SLIP-ZERO is used consistently, G-DIFF-POS is respected with the `m = 6d`
  boundary, and CORNER-G, COMP-INV, WINDOW-BASE, MID-CLOSED and RED are cited
  at their audited scope.
- The base6/7 refutations at fixed `k` (C1, C2, C3) are not reintroduced:
  the new affinity and monotonicity are stated only at the window, where `k`
  moves with `D0`. `E-ID` is not used as proved; `h >= 2d` and `c = 3` are
  not started.

## 9. The note's 12-row verdict table

| row | claim | audit |
|---|---|---|
| 1 | WIN-AFF PROVED, `609` forms | correct (proof re-derived; reproduced; R-O3B9-1 on the `rho = 0` line) |
| 2 | TRIG PROVED | correct (exact Laurent and polynomial identities; equality case) |
| 3 | X-NSD PROVED, cube `q <= 10` | correct (symbol proof; `384` forms reproduced) |
| 4 | D0-MONO PROVED | correct (from WIN-AFF; checked on every mask) |
| 5 | WIN-RED PROVED (value) | correct (both directions) |
| 6 | WIN-KERN PROVED from the computed `D(1) <= 0` | correct after R-O3B9-3 |
| 7 | `j = 0`, `j = rho`, `rho = 0` | correct (closed forms and SLIP-ZERO reproduced with kernels) |
| 8 | Lemma AP PROVED, `975` forms | correct (R-O3B9-4 for `rho in [0,q)`) |
| 9 | BASE-1 at the window COMPUTED, `q <= 14`, `203` at `q <= 8` | correct (full `q <= 14` reproduced independently; not proved) |
| 10 | base at the window for every `D0` OPEN, equivalent to 9 | correct (the kernel half of the equivalence is WIN-KERN, row 6) |
| 11 | D-INV, band MONO-ALL, BASE-1 COMPUTED only | correct (unchanged; equality case in the band still unknown) |
| 12 | `E-ID`, `ROT-CLS-(1)` for `q ∤ m`, O3: OPEN / UNCHANGED | correct |

## 10. Item 8: the verifier (PASS with repair R-O3B9-5)

- **Rerun.** `python3 docs/research/verify_506_x10_o3_base9.py`: `555947`
  checks, `OK`, `131` s, peak memory `13` MB (the note records about `3.9`
  min and `13` MB). `--mutate`: `8/8` caught, `OK`.
- **The defect primitive.** The packet verifier's `defect_c2` agrees with my
  definitional `n_11` count on `q <= 6`, `D0 <= 3`, `T in {5D0,5D0+1}`,
  every `k`, every `p` (no mismatch), so its checks are about the same
  defect.
- **Do the checks test the stated claims?** Yes in content: A the affine
  identity and the rewriting of `X`, plus D0-MONO; B `X <= 0` and the kernel;
  C the closed forms; D the AP step; E the window value; F the window
  kernel; G pinned regressions. The kernel branches are exercised (`2174`
  non-orbit zeros in E, `978` in F, counted by my verifier).
- **Do the ranges match the note's claims?** Yes: A `q <= 8`, `D0 <= 3`
  (`609`); B `q <= 10` (`384`); C `q <= 8`, `D0 <= 3` (`189`); D `q <= 6`,
  `D0 <= 3` (`975`); E `q <= 8` (`203`); F `q <= 8`, `D0 in [2,4]` (`609`).
  Sec. 9's "every block asserts its exact form count" is true for A-F only
  (R-O3B9-5).
- **Mutations** (copies in `/tmp/opencode/b9mut`, the committed file never
  modified). Built in: all eight caught. Additional mutations I tried, at
  reduced ranges with the expected counts adjusted:

  | mutation | caught? |
  |---|---|
  | Block A affine assertion -> `True` | **no** (checked nowhere else) |
  | Block A mask loop reduced by one | **no** (form count does not pin masks) |
  | Block B kernel assertion -> `True` | **no** |
  | Block B bound `X <= 0` -> `X <= 1` | **no** (no positive value exists) |
  | Block D step sign `-` -> `+` | yes (the step check) |
  | Block D mask loop reduced by one | **no** |
  | Block E bound `<= 0` -> `<= 1` | **no** |
  | Block F kernel `< q` -> `<= q` | **no** (tautology) |
  | Block F orbit guard removed | yes (orbit zeros with `minperiod = q` exist) |
  | `defect_c2` lag `k -> k+1` | yes (Block A) |
  | `Q` using `l+1` | yes (Block C) |
  | `X` coefficient `7 -> 6` | yes (Block A) |
  | Block G all assertions -> `True` | **no** (regressions are one-off) |
  | Block A constant-term assertion -> `True` | **no** (`D(0) = 0` anyway) |
  | Block C mask loop reduced by one | **no** |

  The surviving mutations are either implied by other checked assertions or
  the known weakness that a claim checked in exactly one place survives its
  own removal; none makes a checked claim false. The form counts pin the
  outer ranges, not the mask loops.

## 11. Repairs applied

- **R-O3B9-1** (Sec. 2, WIN-AFF proof, last sentence; repair note): the
  `rho = 0` value is Theorem SLIP-ZERO's; the zone identity is not used at
  `m = 6d`.
- **R-O3B9-2** (Sec. 2 last paragraph; Sec. 10 failed approach (ii); repair
  note): the off-window refutations are pinned: `q = 2`, `rho = 1`, `k = 1`,
  `p = 10` has `D = -8,-16,-24` while `X = -4`; `q = 3`, `rho = 1`, `k = 5`,
  `p = 100` has `D = -9,-16,-24` (not affine).
- **R-O3B9-3** (Sec. 4.1, WIN-KERN proof, last sentence, and WIN-RED
  statement; repair note): the `rho = j = 0` case is the excluded orbit
  point `k = 2d`; the kernel clause is vacuous for `D0 >= 2`; and WIN-RED is
  quantified over the family, not per `D0`.
- **R-O3B9-4** (Sec. 5, Lemma AP statement; repair note): `rho in [0,q)`.
- **R-O3B9-5** (Sec. 9, verifier description; repair note): "every block
  asserts its exact form count" narrowed to the scan blocks A-F.
- The O3 gap-map entry gains this audit's paragraph and AUDIT-STATUS.

No proved theorem or finite count changes. Every scanned statement is
reproduced by the independent verifier at the ranges it states, and the
window `D(1) <= 0` scan at `q <= 14`.

## 12. Ledger

**Question.** Is the O3-base9 packet ([x10-o3-base9-506.md](x10-o3-base9-506.md),
its verifier, the O3 gap-map update) correct at its stated scope: WIN-AFF,
TRIG, X-NSD, D0-MONO, WIN-RED, WIN-KERN and Lemma AP; the reduction of the window base to the corner `D0 = 1` and the dependence on the computed `D(1) <= 0`; the closed forms `j = 0`, `j = rho`, `rho = 0`; the same-`T` step; the BASE-1 window scan and its label; the failed approaches; the scope; the verifier?

**Result.** All eight items pass, with five repairs (R-O3B9-1 to
R-O3B9-5). The seven analytical statements are correct line by line at
their scope and imports; the window base for every `D0` is equivalent to
BASE-1 at the window (value by WIN-RED from the proved X-NSD, kernel for
`D0 >= 2` by WIN-KERN from the computed `D(1) <= 0`), and the three families
`rho = 0`, `j = 0`, `j = rho` are proved with their kernels. The same-`T`
step is correct from FIX-K-GEN and G-DIFF-POS. BASE-1 at the window is
reproduced at `q <= 14` and stays COMPUTED, not proved; hence the base at
the window for every `D0` stays OPEN. `ROT-CLS-(1)` for `q ∤ m` and O3 stay
OPEN.

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of the seven
statements; exact finite computation for the scanned statements (complete
for the stated ranges, not proof beyond them). Not Lean-checked.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet in
the defect and finite sections; `5m < 6L`; `G >= L` (`h >= d`, `m > 6d`) in
the two-arc sections; exact arithmetic; `p` ranges over every binary
`q`-periodic word.

**Evidence.** [verify_506_x10_o3_base9_audit.py](verify_506_x10_o3_base9_audit.py)
(`6,260,798` checks, `OK`, about `38` s, `16` MB peak, no code shared with
the packet verifier; definitional `n_11` defect; Gray-code cube
enumeration), the packet verifier rerun (`555947` checks, `OK`, `131` s,
`13` MB, `8/8` built-in mutations), the cross-check of the packet's
`C2-DEFECT` against the definitional defect, and the mutation table of
Sec. 10.

**Failed approaches.** (i) Proving BASE-1 at the window: not done; it is
the exact missing input. (ii) Deriving the `rho = 0` case of WIN-AFF from
the zone identity at `G0 = 5d`: the boundary `m = 6d` is outside its scope
(R-O3B9-1); SLIP-ZERO is the right source. (iii) Reading WIN-KERN's kernel
sentence as `minperiod | gcd(q,rho,j) < q` in the `rho = j = 0` case: that
case is the excluded orbit point (R-O3B9-3). (iv) Pinning the off-window
affinity failure without a witness: now pinned (R-O3B9-2).

**Recommended next packet.** (i) Prove BASE-1 at the window, i.e.
`D(1) <= 0` for every `q`, `rho`, `j`; by WIN-RED/WIN-KERN that proves the
window base for every `D0`, and by WINDOW-BASE the endpoint window for every
`T*`. (ii) Extend the base beyond the window `[2d+q, G0)` at `T = 5D0`.
(iii) `E-ID` and the E-system forcing the `q`-orbit. (iv) Only then
`h >= 2d` and `c = 3`.

**Branch and commit.** `research/506-s50-o3base9audit-20261218`, based on
`research/506-s50-o3base9-20261218` (`9afca3ff`) with `origin/optimal-noisy`
(`5f749be8`) merged; this review, the audit verifier, the repaired note and
the O3 gap-map audit update are committed there (signed commit,
`Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3B9-1 to R-O3B9-5 (applied on this audit branch); O3 stays OPEN.**
