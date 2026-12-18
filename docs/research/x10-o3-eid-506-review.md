# Independent audit of `x10-o3-eid-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-18, PASS with repairs R-O3E-1 to
R-O3E-3.** The audited packet is [x10-o3-eid-506.md](x10-o3-eid-506.md)
(branch `research/506-s50-o3eid-20261218`, tip `a0e7b24c`), with its verifier
[verify_506_x10_o3_eid.py](verify_506_x10_o3_eid.py) and the O3 gap-map
update. This review was written on branch
`research/506-s50-o3eidaudit-20261218`, based on the packet branch with
`origin/optimal-noisy` merged (it was already an ancestor). Issue #506,
milestone 2, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). **O3 stays
OPEN; no leaf is upgraded; milestone 2 is not complete.**

The independent verifier is
[verify_506_x10_o3_eid_audit.py](verify_506_x10_o3_eid_audit.py), written from
scratch for this audit with no code shared with the packet verifier: words are
plain integer lists, the defect is the *definitional* circular ordered-pair
count `n_11(S,s) - n_11(T,s)` on `S = w + v + rot_k(P)`, `T = w + w`, the
`b`-form, the literal pair-set autocorrelations and the bitmask/popcount form
are each implemented separately, and the Laurent polynomials of the ring form
use an independent dictionary representation. Standard library only, exact
integers, no randomness, no floating point in any decision. Default run:
`104507` checks, `OK`, about `4` s; `--mutate`: `7/7` mutations caught;
`--wide --deep`: `1,686,787` checks, `OK`, about `57` s; peak memory `15.5` MB
(measured), far below `1.5 GB`.

## 0. Verdicts

| # | Item (packet) | Verdict |
|---|---|---|
| 1 | The exact statement of E-ID: what the O3 chain needs, where it is used, and the pinned witness that E-ID is not an identity in the gap word alone | **PASS**: the statement is exactly the `q`-shift expansion the chain uses through `E-SYSTEM`, its range contains the E-system's, and the pinned witness reproduces exactly |
| 2 | Lemma POS-CORR: the defect as a one-position autocorrelation difference, proof line by line, every hypothesis | **PASS**: the proof is correct (all four `T` terms and all four `S` terms re-derived); independently checked for every `u`, `k`, `s` at `m <= 12` |
| 3 | Lemma E-RHO0: `D_{s+q} - D_s = -sum_c e_c e_{c+s}` at `rho = 0`, proof, index ranges, boundary terms | **PASS**: the proof is correct at every boundary; independently checked over the full stated range `0 <= s <= L-q` at `m <= 24` (`m <= 28` with `--wide`) |
| 4 | Theorem E-FORCE-0: the E-system forces the `q`-orbit at `rho = 0`, every nonzero eigenvalue, shared factors, equality case; own exhaustive counterexample search | **PASS with repair** R-O3E-1: the proof is correct; the finite flat-word check is redundant, and an own exhaustive search to `m <= 80` (`30,208` instances, `72,401,688` forms) finds no counterexample |
| 5 | The `rho != 0` case: ring form exactly equivalent to E-ID, slip boundary the only surviving term, reproduce the all-`u` scan for `m <= 50` | **PASS with repair** R-O3E-2: the ring form is exactly equivalent to E-ID and its RHS is `Delta`-only; the all-`u` scan is reproduced exactly (`7600` instances, `4,917,996` forms), but those counts include `rho = 0` and are narrowed |
| 6 | Scope: E-ID and E-FORCE open for `rho != 0`; ROT-CLS-(1) open for `h >= 2d`; `c = 3` untouched; O3 OPEN; no leaf upgraded; milestone 2 not complete; no repaired claim reintroduced; no merged theorem contradicted | **PASS with repair** R-O3E-3: every scope statement is correct; the route-necessity sentences of Sec. 5 are narrowed to a route observation |
| 7 | The verifier: rerun (default, `--mutate`, `--wide`); checks at the stated strength and non-vacuous (statement-level mutations) | **PASS with caveats**: all runs `OK`, counts match the note; the range counts and value assertions are tight, but removing the E-system assertion or the `m <= 20` fast-defect cross-check survives, and Block F's range is unchanged when shortened because `R` is even |

The note's own 11-row verdict table, row by row:

| # | Note's row | Audit |
|---|---|---|
| 1 | Lemma POS-CORR, `D_s = C_V(s) - C_W(s) + C_WV(s-m) + C_WV(m-s) - 2 C_W(s-m)` | **confirmed** (proof re-derived; independent exact check) |
| 2 | Lemma E-RHO0 (= E-ID at `rho = 0`), `E_s = -sum_c e_c e_{c+s}` | **confirmed** (proof re-derived; full stated range checked) |
| 3 | E-ID for `rho != 0` | **confirmed OPEN**; the statement is the right one; independently checked `m <= 18` and `m <= 22` with `--wide` |
| 4 | E-ID as a polynomial identity in the gap word `e` alone | **confirmed FALSE** (the pinned witness reproduces exactly) |
| 5 | The ring form | **confirmed** exact equivalent form of E-ID (term-by-term equivalence checked, not only at the pins) |
| 6 | Theorem E-FORCE-0 | **confirmed** (proof re-derived; the finite check is redundant, R-O3E-1) |
| 7 | E-FORCE for `rho != 0` | **confirmed OPEN**; no counterexample in an independent exact scan (counts narrowed, R-O3E-2) |
| 8 | `ROT-CLS-(1)` for `q ∤ m`, `h < 2d` | **confirmed** at the audited Corollary ROT-CLS-11 scope |
| 9 | `ROT-CLS-(1)` for `q ∤ m`, `h >= 2d` | **confirmed OPEN** |
| 10 | `c = 3` | **confirmed NOT STARTED** |
| 11 | O3 / leaves | **confirmed UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

AUDIT-STATUS: <<item 1 **PASS** (E-ID is exactly the q-shift expansion the O3 chain needs through E-SYSTEM: its range [0,G-q] contains [1,L-q-1] since G >= L, and E-RHO0 is its rho = 0 case; the pinned e-only witness reproduces exactly -- at m = 13, L = 11, d = 2, u = 10, q = 2, G = 11, rho = 1, k = 3, s = 0 the true shift D_q - D_0 is 0 while the e-only RHS is -2, and e' = (-1,0,1,0,...) sums to 0 but is not a difference of binary anagrams; E-ID independently reproduced for m <= 18 and extended to m <= 22); item 2 **PASS** (POS-CORR proof re-derived line by line: T contributes 2 C_W(s) + 2 C_W(s-m), S contributes C_W(s) + C_V(s) + C_WV(s-m) + C_VW(s-m), and C_VW(s-m) = C_WV(m-s); |V| = |W| holds because v z is a permutation of w; independently checked every u, k, s in [0,2m) at m <= 12); item 3 **PASS** (E-RHO0 proof re-derived: at rho = 0, q | m, w and e are q-periodic and Delta = 0, so the linear part vanishes termwise and the truncated quadratic window [G-s-q,G-s) is exactly one q-period; the boundary cases s = 0 and s = L-q are valid, and the full stated range 0 <= s <= L-q is independently checked at m <= 24, m <= 28 with --wide); item 4 **PASS with repair** R-O3E-1 (E-FORCE-0 proof correct: all E_s = 0 gives R(s) = 0 for 1 <= s <= q-1, the circulant is R(0) I, its eigenvalue at omega = 1 is |hat e(1)|^2 = (sum e)^2 = 0, hence R(0) = sum e^2 = 0 and e = 0, so minperiod(p) | gcd(q,k) < q because q does not divide k; no other eigenvalue is needed and there is no equality case; the flat-word check is redundant since the Fourier argument proves the lemma for every q and every real e; own exhaustive rho = 0 E-system search over every normal-form instance to m <= 80, 30208 instances and 72401688 forms, finds no non-orbit solution); item 5 **PASS with repair** R-O3E-2 (the ring form is exactly equivalent to E-ID: [x^t] (x^q-1)A = D_{t-q} - D_t, [x^t] (x^q-1)EE^- = B(t) - B(t-q), [x^t]x^G E^- Delta = sum_c Delta_c e_{G-t+c} and [x^t]x^q E Delta^- = sum_c Delta_c e_{t-q+c}, so ring LHS minus RHS = -(E-ID LHS minus RHS) term by term; checked for every instance m <= 13 and the three pins, every k and t, together with [x^s]A = D_s for 1 <= s < m; the RHS is Delta-only, i.e. the slip boundary, and it vanishes at rho = 0; the all-u scan is reproduced exactly at m <= 50: 7600 instances and 4917996 forms, no non-orbit k with all E_s = 0; the counts include rho = 0 -- the rho != 0 split is 1158/426744 at m <= 40 and 5090/3634590 at m <= 50, the rho = 0 split 990/222436 and 2510/1283406 -- so the rho != 0 attribution in Sec. 4.3 is narrowed); item 6 **PASS with repair** R-O3E-3 (E-ID and E-FORCE stay OPEN for rho != 0, ROT-CLS-(1) stays OPEN for h >= 2d, c = 3 is untouched, O3 stays OPEN, no leaf is upgraded and milestone 2 is not complete; no claim removed by an earlier audit is reintroduced -- E-SYSTEM is unconditional, R3-RANGE and BAND-BOUND are not restated, the fixed-k monotonicity of R-O3B11-3 is not used -- and no merged theorem is contradicted; the "only available bridge" / "a proof ... needs either" sentences of Sec. 5 are narrowed to a route observation, since no necessity is proved); item 7 **PASS with caveats** (packet verifier rerun unchanged: default 80988 checks OK, --mutate 6/6 caught, --wide 208652 checks OK, 15 MB peak; statement-level mutations in copies: removing the E-system assertion in Block E survives, removing the m <= 20 fast-defect cross-check survives, shortening Block F's autocorrelation range survives because R is even, while reducing the E-ID, E-RHO0 or ring t ranges and changing the pinned witness are caught by the asserted counts and pins; the value assertions and the built-in mutations are tight); `O3` stays **OPEN**>>

## 1. Method

- Read the packet note and verifier, the O3 entry of
  [m2-gap-map-506.md](m2-gap-map-506.md), the scope lock, and the `c = 2`
  chain at its repaired scope: base11 with its
  [review](x10-o3-base11-506-review.md), the `ROT-CLS-(1)` packets
  rotcls..rotcls5 with their reviews, and the imported statements at their
  audited scope (`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, `E-SYSTEM`
  (R-O3RC2-1), `SLIP-ZERO`, `ROT-CLS-ZERO`, Lemma E-FIX, `G-DIFF-POS`,
  `RED`, `MID-CLOSED`, `BASE-11`, `MID-CLOSED-U`, `ROT-CLS-11`).
- Re-derived every proof line of the note by hand: POS-CORR, E-RHO0,
  E-FORCE-0, the ring-form equivalence and the E-ID statement.
- Wrote the independent verifier from scratch (different primitives and a
  different structure than the packet verifier) and ran it at the default,
  `--wide --deep` and `--mutate` bounds.
- Reran the packet verifier unchanged (default, `--mutate`, `--wide`) and
  mutation-tested modified copies in `/tmp/opencode/eidmut` (the committed
  file was never modified).
- Checked every row of the note's verdict table and the scope statements
  against the earlier audits.

## 2. Item 1: the exact statement of E-ID

**Statement.** The note's Sec. 3.1 is exactly Lemma E-ID of
[x10-o3-rotcls2-506.md](x10-o3-rotcls2-506.md) Sec. 2.1:

```
D_{s+q} - D_s = sum_{t<G-s-q} e_t e_{t+s+q} - sum_{t<G-s} e_t e_{t+s}
              + sum_{j<q} Delta_j (e_{s+j} - e_{G-s-q+j}),   0 <= s <= G-q.
```

**What the chain needs.** The O3 chain uses `E_s := D_{s+q} - D_s = 0` for
`1 <= s <= L-q-1` (Corollary E-SYSTEM, unconditional, R-O3RC2-1), and
E-FORCE is the assertion that these equations force the `q`-orbit. Since
`G >= L`, `[1,L-q-1]` is contained in `[0,G-q]`, so the stated identity
covers exactly the range the chain uses; at `rho = 0` it is Lemma E-RHO0,
which is the input of E-FORCE-0. The band sums are over `t < G-s-q <= G`,
and the `Delta` indices `s+j` and `G-s-q+j` stay in `[0,G)` for `j < q`, so
no term is out of range. Correct as the needed form.

**The pinned witness (row 4).** At `m = 13`, `L = 11`, `d = 2`, `u = 10`
(`q = 2`, `G = 11`, `rho = 1`), `k = 3`, with `e' = (-1,0,1,0,...,0)`:
`sum e' = 0`, `e'` is not binary (so not a difference of two binary
anagrams), and at `s = 0` the true shift is `D_q - D_0 = 0` while the
`e`-only right-hand side (Delta kept) is `-2`. I reproduced all four facts
independently; the real gap word `e` of that rotation satisfies the identity
at `s = 0`. So E-ID is not a consequence of `sum e_t = 0` alone, which is
exactly the recorded obstruction.

**Independent range.** My Block C checks the identity with the definitional
defect for every `u`, every `k`, every `0 <= s <= G-q`: `10300` forms at
`m <= 18` (the note's range), `39152` at `m <= 22` with `--wide`. No failure.
The note's imported ranges (`m <= 16` from rotcls2; `q <= 4`, `7 <= m <= 18`
from base8, R-O3B8-3) are used at their audited scope.

## 3. Item 2: Lemma POS-CORR

With `W` the one-positions of `w` and `V` those of `v z` (both in `[0,m)`,
`|V| = |W|`), the claim is

```
D_s = C_V(s) - C_W(s) + C_WV(s-m) + C_WV(m-s) - 2 C_W(s-m).
```

I re-derived every term. `D_s` is the difference of ordered pair counts on
`A = W u (m+V)` and `A0 = W u (m+W)` with `b - a ≡ s (mod 2m)`. For `T`:
`W x W` and `(m+W) x (m+W)` give `C_W(s)` each; `W x (m+W)` needs
`b - a = s - m`; `(m+W) x W` needs `(b-a) - m ≡ s`, i.e. `b - a = s - m`
(because `b-a-m in (-2m,0)`), so both give `C_W(s-m)`. For `S`:
`W x W` gives `C_W(s)`, `(m+V) x (m+V)` gives `C_V(s)`, `W x (m+V)` gives
`C_WV(s-m)`, and `(m+V) x W` gives `C_VW(s-m) = C_WV(m-s)` by swapping the
pair. Subtraction gives the formula. The conventions `C_X(x) = 0` for
`|x| >= m` and `C_X(-x) = C_X(x)` are exactly what make the negative
arguments well defined; at `s = 0` both sides are `0`.

My Block B checks the formula with literal pair sets for every `u`, `k`,
`s in [0,2m)` at `m <= 12` (`2008` forms), and Block B2 checks the
bitmask/popcount version used by the E-scan against the definitional defect
at `m <= 18` (`10288` forms). No failure.

## 4. Item 3: Lemma E-RHO0

The proof at `rho = 0`: `q | G` and `q | d`, hence `q | m`; `w` is
`q`-periodic and `e_t = f_k(t) = p_{t+k} - p_t` is `q`-periodic on `[0,G)`;
`Delta = 0`, so `b_j = 0` for `j < d` and `b_j = e_{j-d}` for `j >= d`.
The linear part of `D_{s+q}-D_s` is
`sum_j b_j (p_{j-s-q} - p_{j-s} + p_{j+s+q} - p_{j+s}) = 0` termwise. The
quadratic part is `Q_s = sum_{a<G-s} e_a e_{a+s}`, so

```
Q_{s+q} - Q_s = - sum_{G-s-q <= a < G-s} e_a e_{a+s} = - sum_c e_c e_{c+s},
```

the window having length `q` and `e` being `q`-periodic. Every boundary is
legitimate: `a + s < G` in the window, and `G - s - q >= 0` for `s <= G-q`;
the stated range `s <= L-q` is inside `G-q` since `G >= L`. At `s = 0` the
identity is `D_q - D_0 = -sum e_c^2`, also true. The note checks
`1 <= s <= L-q-1` (`m <= 24`); my Block C2 checks the full stated range
`0 <= s <= L-q` for every `u`, `k`: `45368` forms at `m <= 24` and
`112748` at `m <= 28` with `--wide`, no failure. So the stated range is
correct, and the packet verifier's shorter range is a coverage gap only.

## 5. Item 4: Theorem E-FORCE-0

**Proof.** Assume `rho = 0`, `minperiod(p) = q`, `k` non-orbit, and all
`E_s = 0` for `1 <= s <= L-q-1`. In the regime `q <= d <= h = m-L` and
`5m < 6L` give `q < m/6`, `L > 5m/6`, hence
`L - q - 1 > 2m/3 - 1 >= q - 1`; so the E-system contains `s = 1..q-1`.
E-RHO0 gives `R(s) := sum_c e_c e_{c+s} = 0` for those `s`. The `q x q`
circulant `C_{i,j} = R((j-i) mod q)` is then `R(0) I`. Its eigenvalues are
`|hat e(omega)|^2` for the `q`-th roots of unity `omega`; at `omega = 1`
this is `(sum_c e_c)^2`, and `sum_c e_c = sum_c (p_{c+k} - p_c) = 0` at
`rho = 0`. So `R(0) = 0`; but `R(0) = sum_c e_c^2`, hence `e = 0`, i.e.
`p_{c+k} = p_c` for all `c`. Then `k` is a period of `p`, so the minimal
period divides `gcd(q,k)`, which is `< q` because `q ∤ k` -- a
contradiction. The only eigenvalue used is the one at `omega = 1`; it must
be zero, and it is, because `sum e = 0`. There is no equality case to
examine: the assumption leads to a contradiction. The `gcd` step covers
the case where `q` and `k` share factors: the conclusion `minperiod(p) |
gcd(q,k)` then forces `minperiod(p) < q`, as required. Correct.

**The finite check.** Block F checks for binary `e` with `sum e = 0` and
`R(s) = 0` (`s = 1..q-1`) that `e = 0`, for `q <= 12` (`11` words, all
zero). This is a consistency check only: the Fourier step proves the same
for every `q` and every real `e`. The note's "only finite ingredient"
wording is repaired (R-O3E-1).

**Counterexample search.** My `--deep` run scans every normal-form instance
at `rho = 0` (`q | G`, `q | m`) with every `u`, every non-orbit `k`, and
checks the E-system: `m <= 80` gives `30,208` instances and `72,401,688`
`(k,s)` forms, no non-orbit `k` with all `E_s = 0`. (The same scan at
`m <= 50` is part of the packet's `7600`/`4917996` count.) This is finite
evidence only, but it is far beyond the note's `m <= 50`.

## 6. Item 5: `rho != 0`, the ring form and the all-`u` scan

**Ring form.** With `A(x) = (1+x^m)(b w^- + b^- w) + b b^-`, `E(x) =
sum_{t<G} e_t x^t`, `Delta(x) = sum_{c<q} Delta_c x^c`, the claimed identity is

```
[x^t] (x^q - 1)(A - E E^-) = [x^t] (x^G E^- Delta - x^q E Delta^-),  t in [q,G].
```

I checked the algebra independently. For `1 <= s < m`, `[x^s]A = D_s`:
`b w^- + b^- w` gives `sum_j b_j (w_{j-s} + w_{j+s})` with `w` read
`m`-periodically (the `x^m` factor supplies the wrap), and `b b^-` gives the
truncated `sum_{j<m-s} b_j b_{j+s}`. For `t = s+q`:
`[x^t] (x^q-1)A = D_{t-q} - D_t`; `[x^t] (x^q-1)EE^- = B(t) - B(t-q)` with
`B(u) = sum_{i<G-u} e_i e_{i+u}`; `[x^t] x^G E^- Delta = sum_c Delta_c
e_{G-t+c}` and `[x^t] x^q E Delta^- = sum_c Delta_c e_{t-q+c}`. E-ID says
`D_t - D_{t-q} = B(t) - B(t-q) + sum_c Delta_c (e_{t-q+c} - e_{G-t+c})`.
Therefore, term by term,

```
(ring LHS) - (ring RHS) = -(E-ID LHS - E-ID RHS).
```

So the two identities are exactly equivalent, and the equivalence does not
depend on E-ID being true. My Block R checks this for every instance
`m <= 13`, every `k`, every `t in [q,G]` (`2656` coefficient identities),
plus the three pinned instances `(19,16,3,100,2)`, `(23,20,3,011,19)`,
`(14,12,2,01,1)` and `[x^s]A = D_s` for `1 <= s < m`. No failure.

**The slip boundary.** The right-hand side is `x^G E^- Delta - x^q E
Delta^-`, i.e. only `Delta` terms; `Delta` is the slip (`Delta_j =
p_{j+rho} - p_j`), and at `rho = 0` it vanishes, leaving the pure `e`-band
identity of E-RHO0. So "the slip boundary is the only surviving term" is
correct in the exact sense that no non-`Delta` term appears on the right of
the ring identity. The prose about `x^q - 1` cancelling the `q`-periodic
parts is a heuristic reading of that algebra, not a separate claim.

**All-`u` scan.** My independent scan (bitmask POS-CORR, cross-checked
against the definitional defect at `m <= 18`) reproduces the packet's counts
exactly: `m <= 40` gives `2148` instances and `649180` forms, `m <= 50`
gives `7600` and `4917996`, with no non-orbit `k` having all `E_s = 0` for
`1 <= s <= L-q-1`. The split by `rho` (R-O3E-2) is: `rho != 0`
`1158`/`426744` and `5090`/`3634590`; `rho = 0` `990`/`222436` and
`2510`/`1283406`. The note's totals are right, but they are not specific to
`rho != 0`, so the attribution is narrowed.

## 7. Item 6: scope

- E-ID and E-FORCE are stated OPEN for `rho != 0`; `ROT-CLS-(1)` is OPEN for
  `h >= 2d`; `c = 3` is untouched; O3 stays OPEN; no leaf is upgraded;
  milestone 2 is not claimed complete. Correct.
- No repaired claim is reintroduced: E-SYSTEM is used as unconditional
  (R-O3RC2-1); R3-RANGE and BAND-BOUND are not restated; the fixed-`k`
  monotonicity of R-O3B11-3 is not used; `T*` does not occur; the zone
  identity is cited only as an import; SLIP-ZERO and ROT-CLS-ZERO are used
  at their audited scope.
- No merged theorem is contradicted: E-FORCE-0 is a new proof of the
  `rho = 0` case of `ROT-CLS-(1)`, consistent with `ROT-CLS-ZERO`; the
  `h < 2d` statement is the audited Corollary ROT-CLS-11.
- The route discussion in Sec. 5 (`s0 >= L`, the E-system cannot step back
  into `[1,L)`) is correct as an observation about this route, but the
  sentence "a proof for `h >= 2d` needs either E-FORCE or a different
  witness lag" asserted necessity; it is narrowed to a route observation
  (R-O3E-3). No general lower bound is claimed.

## 8. Item 7: the verifier

Rerun of [verify_506_x10_o3_eid.py](verify_506_x10_o3_eid.py) unchanged:

| run | result |
|---|---|
| default | `80988` checks, `OK`, `5.5` s |
| `--mutate` | `6/6` mutations caught, `OK`, `80995` checks |
| `--wide` | `208652` checks, `OK`, `1` min `44` s, `15.3` MB peak |

The counts match the note's Sec. 7 (A `902`, B `1906`, C `10300`, C2
`40172`, E `2148`/`649180` (`7600`/`4917996` wide), F `11`, R `43`). The
`--wide` timing is slower here than the note's "about 1 min 5 s", a load
difference on the shared host, not a discrepancy of content. The checks do
what the note says: A/B/C/C2 use the definitional defect, D pins the witness,
E is the E-system scan with the fast correlation defect, F is the flat-word
lemma, R is the ring form at the pins, G is the mutation block.

Statement-level mutations (copies in `/tmp/opencode/eidmut`, committed file
untouched):

| mutation | result |
|---|---|
| remove the E-system assertion in Block E | **not caught** (no count covers it) |
| remove the `m <= 20` fast-defect cross-check | **not caught** |
| shorten Block F's autocorrelation range to `1..q-2` | **not caught** (`R` is even, so the range is the same for `q >= 3`) |
| reduce the E-ID `s` range by one | caught (C count) |
| reduce the E-RHO0 `s` range | caught (C2 count) |
| change the pinned witness `(0,0,-2)` | caught |

So the verifier is not vacuous -- the value assertions and the counts are
tight -- but two one-off assertions can be removed without failing the run,
and Block F's exhaustive range is not as sensitive as it looks. These are
coverage caveats, not wrong statements; my audit verifier covers the
E-system scan independently and at the same exact counts.

## 9. Repairs

- **R-O3E-1** (note Sec. 4.2). The flat-word lemma is not "the only finite
  ingredient": the circulant/Fourier argument proves it for every `q` and
  every real `e`. The sentence is narrowed; the proof and the statement are
  unchanged.
- **R-O3E-2** (note Sec. 4.3). The E-system scan counts `2148`/`649180` and
  `7600`/`4917996` are over all `rho`, including `rho = 0`; the note now
  records the split (`rho != 0`: `1158`/`426744` and `5090`/`3634590`;
  `rho = 0`: `990`/`222436` and `2510`/`1283406`). No claim about the scan's
  outcome changes.
- **R-O3E-3** (note Sec. 5). "The only available bridge" and "a proof ...
  needs either" are narrowed to a route observation; no necessity is
  proved.

No theorem, finite count or earlier repair is weakened.

## 10. Ledger

**Question.** Is `x10-o3-eid-506.md` correct: is E-ID the exact `q`-shift
statement the O3 chain needs, are POS-CORR, E-RHO0 and E-FORCE-0 proved, is
the ring form exactly equivalent to E-ID, and does the exact scan support
E-FORCE for `rho != 0`?

**Result.** Yes, with three repairs. POS-CORR, E-RHO0 and E-FORCE-0 are
correct proofs; E-ID is the right statement, open for `rho != 0`, and is
not an identity in `e` alone (pinned witness); the ring form is exactly
equivalent to E-ID; the all-`u` scan is reproduced exactly at `m <= 50` and
the `rho = 0` search extends to `m <= 80`. `ROT-CLS-(1)` for `h >= 2d`,
E-FORCE for `rho != 0` and `c = 3` remain OPEN. **O3 stays OPEN; no leaf
upgraded; milestone 2 not complete.**

**Epistemic class.** Independent audit by a different agent with a
from-scratch exact verifier; analytical re-derivation of every proof line;
exact finite computations complete only for the stated ranges.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; binary alphabet;
`5m < 6L` and `G >= L` in the two-arc sections; exact arithmetic; `p`
ranges over every binary `q`-periodic word.

**Evidence.**
[verify_506_x10_o3_eid_audit.py](verify_506_x10_o3_eid_audit.py)
(`104507` checks default, `1,686,787` with `--wide --deep`, `7/7`
mutations, `15.5` MB peak, no code shared with the packet verifier), the
packet verifier rerun (`80988` default, `208652` wide, `6/6` mutations),
the statement-level mutation table of Sec. 8, and the deep `rho = 0` search
(`30,208` instances, `72,401,688` forms at `m <= 80`).

**Failed approaches.** (i) Trying to catch a shortened Block F range: the
autocorrelation `R` is even, so `s = q-1` is the same equation as `s = 1`;
the mutation survives and the lemma's exhaustive check is not made
stronger by the range alone. (ii) A mutation of the E-system assertion by
range alone: the assertion is not count-protected, so only a semantic
mutation (the circular quadratic part, caught by the packet's Block G) is
detected.

**Recommended next packet.** (i) `E-ID` for `rho != 0` via the ring form.
(ii) E-FORCE for `rho != 0`. (iii) `ROT-CLS-(1)` for `h >= 2d`. Then
`c = 3`.

**Branch and commit.** `research/506-s50-o3eidaudit-20261218`, based on the
packet branch `a0e7b24c` with `origin/optimal-noisy` merged (already an
ancestor); this review, the audit verifier, the repaired note and the O3
gap-map `AUDIT-STATUS` are committed there (signed commit, `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3E-1 to R-O3E-3 (applied on this audit branch); O3 stays OPEN.**
