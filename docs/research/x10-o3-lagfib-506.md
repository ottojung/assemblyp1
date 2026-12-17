# O3 `c = 2`: the `m = 31` full-lag non-rotation is excluded by the fibre constraint, not by count-one; `q`-orbit necessity and the exact state of `LAG-FIBRE` at `c = 2` (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; independently audited
2026-12-17** ([x10-o3-lagfib-506-review.md](x10-o3-lagfib-506-review.md),
PASS with repairs R-LF1 to R-LF2 below). No Lean
formalization, no milestone completion, no leaf upgraded. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3lagfib-20261217`, based on `origin/optimal-noisy`
(`c0e570dd`, merged to `9841eaae` before pushing).

**Audit repair note (2026-12-17, R-LF1 to R-LF2).** Independently audited in
[x10-o3-lagfib-506-review.md](x10-o3-lagfib-506-review.md) with
[verify_506_x10_o3_lagfib_audit.py](verify_506_x10_o3_lagfib_audit.py)
(written from scratch, no code shared with the packet verifier).
R-LF1: Sec. 3.1 said the repairs R-A1 and R-A2 of the O3-rotcls packet "are
used"; this note quotes ROT-PER only for its defect shape and does not use
the `Q_s` identity of ROT-PER-RES, so the sentence is narrowed to say they
are respected. R-LF2: Sec. 4.1's "exactly a lag-valid gap word with a bad
spectrum and a singleton fibre" omits primitivity; a singleton fibre alone
does not put `S` in `C_506`, so it is narrowed to `S in C_506` (singleton
fibre and primitive `S`). No theorem or finite count changes.

This packet continues the `c = 2` chain after the classification packet
[x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) (audited,
[x10-o3-twoarc-506-review.md](x10-o3-twoarc-506-review.md)), the reduction
packet [x10-o3-c2-506.md](x10-o3-c2-506.md) (audited,
[x10-o3-c2-506-review.md](x10-o3-c2-506-review.md)), the rotation packet
[x10-o3-rot-506.md](x10-o3-rot-506.md) (audited,
[x10-o3-rot-506-review.md](x10-o3-rot-506-review.md), repairs
R-O3ROT-1..3), the general-gap packet [x10-o3-crot-506.md](x10-o3-crot-506.md)
(audited, [x10-o3-crot-506-review.md](x10-o3-crot-506-review.md), repairs
R-O3CROT-A1..A6), the reduction-steps packet
[x10-o3-step-506.md](x10-o3-step-506.md) (audited 2026-12-17,
[x10-o3-step-506-review.md](x10-o3-step-506-review.md)) and the rotation
classification packet [x10-o3-rotcls-506.md](x10-o3-rotcls-506.md) (merged
into `optimal-noisy`; audited in
[x10-o3-rotcls-506-review.md](x10-o3-rotcls-506-review.md) with repairs
R-A1..R-A4). It imports at their audited scope WORDS-INT/ARC/BAL
([x10-o3-words-506.md](x10-o3-words-506.md), repairs R-WORDS-1..3),
Theorem TWO-ARC-CLASS with R-TWOARC-1..5, Lemmas C2-FORM and C2-DEFECT with
R-O3C2-1..7, LAG-TILE and LAG-FIBRE ([x10-o3-lag-506.md](x10-o3-lag-506.md),
repairs R-LAG-1..4), ROT-BQ, LIN, ROT-SHIFT, SLOT, MATCH, END-LAG, END-SPEC
and C2-PREF-STRONG narrowed to `m >= 2d` (R-O3ROT-1), GEN-LOW with
R-O3CROT-A1..A6, and ZERO-LAG and HIGH-ID. **O3 stays OPEN.**

The packet asked four questions in order: (1) is the `m = 31` full-lag
non-rotation excluded by the count-one / fibre constraints of the actual
class; (2) does every lag-valid rotation in the actual class lie in the
`q`-orbit families; (3) `LAG-FIBRE` at `c = 2` directly, extending
`END-SPEC`; (4) only then the `K = 1` equation of HIGH-ID. What is obtained:
(1) is **settled**: the witness is excluded by the **singleton-fibre**
constraint (proved), while the **count-one** constraint is *satisfied* --
`74` legal markers obey both `(a)` and `(b)` (exact), so the count-one
reason printed in the O3-rotcls packet is not a constraint of the actual
class; no admissible variant exists in the census range `m <= 32`. (2) is
**not settled**: the corrected `q`-orbit condition is stated, the exact
classification is reproduced here for every `G >= L` instance with
`m <= 40`, the `r = 0` case is proved (ZERO-LAG), and the exact missing step
is isolated. (3) is **not settled**: the exact dichotomy that an admissible
instance must have a *bad* spectrum is proved from LAG-FIBRE, and the exact
downstream gap is recorded. (4) is **not started**, as the packet requires.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Q1, count-one constraint on the `m = 31` witness | **DOES NOT EXCLUDE IT** (PROVED + exact): `74` legal markers with `count_g = 1`, `count_S = 2` and condition `(b)`; the word `w[:G]` used in the printed argument has `G = 29` offsets and is not a legal marker (`r <= 3`) |
| 2 | Q1, fibre constraint on the `m = 31` witness | **EXCLUDES IT** (PROVED): `S` is primitive with period `62`, `spectrum_26(S) = spectrum_26(w^2)` and `w^2` is not a rotation of `S`, so the fibre is not a singleton and `S not in C_506` |
| 3 | Q1, admissible variant in the census range | **NONE for `m <= 32`** (imported audited census `m <= 30`; computed here `m = 31, 32` with the committed searcher: every lag-valid gap word has a proportional spectrum, hence is excluded by item 2) |
| 4 | Q2, `q`-orbit necessity | **OPEN**. Corrected condition stated (Sec. 3.1); exact scan here for every `G >= L` instance with `m <= 40` (`1024` instances, `18689` lag-valid rotations): all satisfy `q | k` or `q | (G-k)`, all satisfy `q | min(k,G-k)`, all have proportional spectra, the valid offsets are `{0, q, ..., t q}`; the `r = 0` case is PROVED (ZERO-LAG, imported) |
| 5 | Q2, single-lag route | **REFUTED** (exact): the lag `s = L-1` does not force the `q`-orbit condition; `m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2` has `D_{L-1} = 0`, is not in the `q`-orbit, and fails already at `s = 1` |
| 6 | Q3, `LAG-FIBRE` at `c = 2` | **OPEN**: an admissible `c = 2` instance must have a *bad* spectrum (PROVED from LAG-FIBRE); no lag-valid bad-spectrum word is known (`bad = 0` in the census to `m = 32`); `END-SPEC` covers only the end-swap orbit and `q`-orbit membership does not extend it (`m = 13` example) |
| 7 | Q3, downstream need of O3 | **ANALYSIS**: O3 needs the spectrum conclusion, not rotation membership; the exact missing statement is recorded in Sec. 4.3 |
| 8 | Q4, `K = 1` equation of HIGH-ID | **NOT STARTED** (items 4 and 6 are open) |
| 9 | O3 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

Use the `c = 2` normal form of Theorem TWO-ARC-CLASS with the reduction
`S = X A`, `T = X X` of Lemma C2-FORM: `m` with `5m < 6L`, `d in [1, m)`,
`G = m - d`, `r = m mod d`, `u = w[:d] in {0,1}^d`, `w = u^q u[:r]` the
length-`m` prefix of the `d`-periodic word `p = u^infty`, `P = w[:G]`,
`v = w[G:m]`, `z` a multiset permutation of `P` (the gap word),
`S = w + v + z`, `T = w + w`, and `h := m - L` (the overlap parameter; it is
not `|S| = 2m`).

The defect is `b := (v z) - w`, a length-`m` word, and

```
D_s := n_11(S,s) - n_11(T,s)
     = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s,   Q_s := sum_{j<m-s} b_j b_{j+s},
```

indices mod `m` (Lemma C2-DEFECT, binary). A gap word is **lag-valid** when
`D_s(z) = 0` for every `1 <= s < L`. In the regime `G >= L` one has
`h >= d` and `m > 6d`.

Write `q` for the minimal period of `u` (equivalently of `p`), so `q | d`,
and `Delta_t := p_{t+r} - p_t` for `t in [0, d)`.

**The actual class.** `C_506 = C_506(L)` is the class of the scope lock:
primitive circular DNA words `S` of length `h = |S| >= L` whose own-length
`L`-spectrum fibre is a singleton over **all** circular words (the all-words
convention of [x10-o3-words-506.md](x10-o3-words-506.md) Sec. 1). In the
`c = 2` normal form the lag hypotheses are `(lag)` for the marker pattern
`P_m` of `g = w`:

```
(a)  count_S(P_m) = 2 count_g(P_m),          (count_g(P_m) = 1)
(b)  count_S(Q_{x,a}) = 2 count_g(Q_{x,a})   for all x in Z_m, a in Sigma,
```

with `Q_{x,a} = P_m | {(x,a)}` and `P_m` a labelled pattern of `g` on
`r <= 3` offsets `0 = d_1 < ... < d_r`, span `d_r <= floor(19L/20)`.

**Imported at audited scope.** LAG-TILE and LAG-FIBRE
([x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 4.2): if `h = c m`,
`spectrum_L(S) = c spectrum_L(g)` and `S in C_506`, then `g^c` is a rotation
of `S`; for `c >= 2` and `S` primitive this is impossible. ZERO-LAG
([x10-o3-step-506.md](x10-o3-step-506.md) Sec. 4.1, audited): if `r = 0`,
`G >= d` and `z ~ P`, then `D_d(z) = 0` forces `z = P`.

## 2. Q1: admissibility of the `m = 31` full-lag non-rotation

### 2.1 The witness

`m = 31`, `L = 26`, `d = 2`, `u = 10` (word), so `G = 29`, `r = 1`,
`h = 5`, `5m = 155 < 156 = 6L`, `G >= L`, and

```
w = 1010101010101010101010101010101
P = w[:29] = 10101010101010101010101010101
v = w[29:] = 01
z = 01101010101010101010101010110
S = w + v + z,        T = w + w.
```

From the O3-rotcls packet (audited with repairs; Sec. 4.1 there): `z` is a
multiset permutation of `P`, `z` is not a rotation of `P`, and `D_s = 0` for
every `1 <= s < 26` (full lag set). The verifier Block A recomputes: `w` and
`S` are primitive (`S` has minimal period `62`), `spectrum_26(S) =
spectrum_26(T) = 2 spectrum_26(w)`, `S` is not a rotation of `T`, all lags
`s < 26` vanish, the first failing lag is `s = 26` with `D_26 = 1` (then
`D_27 = -2`, `D_28 = 3`, `D_29 = -4`, `D_30 = 5`), and `z - P` is
`-1, +1, +1, -1` at `t = 0, 1, 27, 28` (a double swap at both ends, Hamming
distance `4`).

### 2.2 The fibre constraint excludes it (proved)

**Proposition FIBRE-EXCL.** *The witness `S` is not in `C_506`.*

*Proof.* `S` is primitive (minimal period `2m = 62`, Block A). `T = w + w` is
a circular word of length `2m` with `spectrum_L(T) = 2 spectrum_L(w) =
spectrum_L(S)` (each length-`L` window of `w^2` is a window of `w`, twice,
because `m >= L`). `T` has period `m < 2m`, so `T` is not primitive, and no
rotation of `T` is primitive; hence `T` is not a rotation of the primitive
`S`. Thus `S`'s own-length `L`-spectrum fibre contains the word `T != S` (up
to rotation), and is not a singleton. `S in C_506` requires a singleton
fibre, so `S not in C_506`. `[]`

This is exactly LAG-FIBRE applied at `c = 2`: `spectrum_L(S) =
2 spectrum_L(w)` and `S in C_506` would force `w^2` to be a rotation of `S`,
contradicting primitivity. Equivalently, an **admissible** `c = 2` instance
must have `spectrum_L(S) != 2 spectrum_L(w)` (proved, see Sec. 4.1).

### 2.3 The count-one constraint does not exclude it

The printed argument in the O3-rotcls packet is: "`P` is not a count-1
pattern of the genome `g = w`; it occurs twice in the circular `w`". Here
`P` is the word `w[:G]`. That word does occur twice in circular `w` (Block A),
but it is **not a legal marker**: a marker has at most `r <= 3` offsets, and
`w[:G]` spans `G = 29` positions. The count-one constraint is about the
marker `P_m`, not about the gap-source word `w[:G]`.

**Proposition MARKER-PASS (exact).** *The witness admits a legal marker
satisfying `(a)` and `(b)`; in fact `74` of the `180` legal markers do.*

*Proof (finite, exact; Block B).* A marker is legal when it has `r <= 3`
offsets, span `<= floor(19L/20) = 24` and `count_g = 1`. Enumerating all of
them (`180`), the explicit marker `M` with offsets `(0, 6, 8)` and labels
`(0, 0, 1)` has `count_g(M) = 1`, `count_S(M) = 2`, and
`count_S(Q_{x,a}) = 2 count_g(Q_{x,a})` for all `x in Z_31`, `a in {0,1}`.
The census gives: every legal marker has `count_S = 2` (so `(a)` always
holds), and exactly `74` satisfy `(b)`. `[]`

Condition `(a)` alone is indeed not enough: the marker `11` (offsets
`(0,1)`) has `count_g = 1` and `count_S = 2`, but violates `(b)` at
`x = 26`, `a = 0` (`count_g(Q) = 1`, `count_S(Q) = 1`), because its two
occurrences in `S` do not have the same length-`m` context (Block B).

**Correction (recorded for the O3-rotcls packet).** Its conclusion "the
witness is not admissible" is correct, but the stated reason (count-one of
`w[:G]`) is not the constraint of the actual class. The correcting constraint
is the fibre one of Sec. 2.2. (Its repair R-A4 and audit do not touch this
sentence; the audit's item 5 accepts the admissibility argument as
"correct and complete" using the same `P`.)

### 2.4 No admissible variant in the census range

An admissible variant would be a lag-valid `z` with `S in C_506`. By
Sec. 2.2 (LAG-FIBRE) such an `S` must have a **bad** spectrum,
`spectrum_L(S) != 2 spectrum_L(w)`. The exact `G >= L` census enumerates
every gap word:

- `m <= 30` (committed audited census, [x10-o3-crot-506.md](x10-o3-crot-506.md)
  Sec. 5.2 and its review R-O3CROT-A5): `362` lag-valid gap words, `0`
  non-rotations, `0` bad spectra;
- `m = 31` and `m = 32` (computed here with the same committed searcher,
  `verify_506_x10_o3_crot_census.go -ge-l`): `m = 31` gives
  `valid=73 multi=8 nonrot=1 bad=0`, `m = 32` gives
  `valid=60 multi=3 nonrot=0 bad=0`.

Hence every lag-valid gap word in the range has a proportional spectrum and
is excluded by the fibre argument, the unique non-rotation (the witness)
included. **No admissible variant exists for `m <= 32`** (binary alphabet,
`G >= L`). The `m = 33` row of that searcher is invalid (`uint64` overflow at
`2m = 66`; audit of the O3-rotcls packet) and is not used; this note's
verifier works with Python integers and checks exact rotation at `2m > 64`
(Block G).

### 2.5 What the witness does and does not refute

It refutes CONJECTURE C2-ROT in the two-arc **normal form** (the statement
"in the regime `G >= L` a lag-valid gap word is a rotation of `P`"). It does
not refute `WORDS-LAG` or `LAG-FIBRE` for the actual class (it is not
admissible and its spectrum is proportional), and it does not refute
`C2-ROT` in the actual class (where no non-rotation is known).

## 3. Q2: `q`-orbit necessity for the lag-valid rotations

### 3.1 The corrected `q`-orbit condition

For `z = rot_k(P)`, `0 <= k < G`, the O3-rotcls packet proves Lemma ROT-GEN
(`b = Delta ++ f_{k mod d} ++ f_{(k-r) mod d}`, `f_s(t) = p_{t+s} - p_t`) and
Corollary ROT-PER for `0 < k <= G` with `q | k` (and the negative
representative `k = -j`, `j > 0`, `q | j`): `b = Delta ++ 0 ++ (-Delta)`
with tail length `k`. Repairs R-A1 (the `k = 0` parenthetical `b = 0` is
false; `b = Delta ++ 0^G`, zero iff `q | r`) and R-A2 (the `Q_s` identity of
ROT-PER-RES holds only for `1 <= s <= m-k`) are respected (R-LF1): this note
quotes ROT-PER only for its defect shape, and it does not use the `Q_s`
identity.

The `q`-orbit condition of ROT-PER membership is therefore

```
(q-orbit)   q | k    or    q | (G - k),
```

since the negative representative is `k - G = -j` with `j = G - k`. The
O3-rotcls scan records the **stronger** condition `q | min(k, G-k)`
(Sec. 3.1 item 1 there). The two differ: with `k < G-k` and `q | (G-k)` but
`q ∤ k`, ROT-PER applies through the negative representative while
`q | min(k, G-k)` fails. Both hold for every lag-valid rotation in the
computed range (Sec. 3.2), so the distinction is a wording issue there, but
the corrected condition is the one ROT-PER actually covers.

### 3.2 Exact scan (computed, finite range)

Block C of the verifier scans every `G >= L` instance with `m <= 40`
(`1024` instances, `u` one representative per rotation class, every `L`,
every `d <= h`, every rotation `k in [0,G)`) with exact Python-integer
bitmasks. Result: `18689` lag-valid rotations, and for each of them

1. `q | k` or `q | (G-k)` (corrected `q`-orbit condition);
2. `q | min(k, G-k)` (the stronger recorded form);
3. `spectrum_L(w + v + rot_k(P)) = 2 spectrum_L(w)` (proportional).

Moreover for every instance the set `{min(k,G-k) : k lag-valid}` is exactly
`{0, q, 2q, ..., t q}` for some `t >= 0` (balanced-interval form), and
`t = 0` occurs (e.g. `m = 13`, `L = 11`, `d = 2`, `u = 01`, where eleven
rotations of `P` share `P`'s circular spectrum but only `P` is lag-valid,
Block F). The corresponding classification assertions were computed in the O3-rotcls
packet over `2148` instances with `m <= 40`, `d <= 8`; the counts here differ because
this scan counts instances and rotations differently (all `u` classes,
`m <= 40`, `d <= h`). A separate Go implementation of this scan (written for
this packet, session only, not committed) agrees with Block C on `m <= 40`
at the level of the three assertions.

*Exploratory, not evidence:* the wider run of that Go implementation to
`m <= 56` found `4328` instances, `75556` lag-valid rotations, none outside
the `q`-orbit (either form) and none with a bad spectrum. This is recorded as
context only; the reproducible evidence is Block C at `m <= 40`.

### 3.3 The `r = 0` case is proved

If `r = 0` then `Delta = 0`, `P` is `d`-periodic and ZERO-LAG
([x10-o3-step-506.md](x10-o3-step-506.md) Sec. 4.1, imported audited) gives
`z = P` from the single lag `s = d`, i.e. `k = 0`, which is in the `q`-orbit.
So `q`-orbit necessity holds for `r = 0`, `G >= d`. (This is the only proved
case of the classification; the `r != 0` case is open.)

### 3.4 What a proof would need, and why the single-lag route fails

The natural proof would be: find one lag `s* < L` with
`D_{s*}(rot_k(P)) != 0` for every `k` outside the `q`-orbit. The lag
`s = L-1` is the best discriminator in the range, but it does **not** work:

**Proposition SINGLE-LAG-FAIL (exact).** *There are `m, L, d, u, k` with
`q ∤ k`, `q ∤ (G-k)`, `D_{L-1}(rot_k(P)) = 0`.* Explicitly `m = 25`,
`L = 21`, `d = 4`, `u = 1000` (`q = 4`), `G = 21`, `k = 2`: `D_20 = 0`, but
`D_1 = -1`, so the rotation is not lag-valid.

Hence no single fixed lag (in particular `s = L-1`) can prove the
classification; the full system is needed. The exact missing statement is

> **ROT-CLS-(1).** For every `G >= L` instance and every `k in [0,G)` with
> `q ∤ k` and `q ∤ (G-k)`, some lag `1 <= s < L` has `D_s(rot_k(P)) != 0`.

It is open. The naive residue-marginal argument for `s = L-1` is insufficient
by itself: the multiset of first-coordinate phases `{phi(i) mod q}` at the
endpoint pairs already coincides with `T`'s multiset in every non-`q`-orbit
instance of the scanned range. The reason it cannot separate is that a shift
of an interval by a multiple of `q` preserves its residue multiset, and the
phase-jump intervals of `S` combine to such lengths in the scanned
instances (e.g. `m = 14`, `d = 2`, `u = 10`, `k = 1`, where the shifts on
`I_2` and `I_3` compensate; this is a computed observation, not a proved
general fact). The letter-level joint counts `n_11` are strictly weaker than
the residue-pair multiset, which is why no algebraic factorisation of
`D_{L-1}` was found.

### 3.5 The actual-class reading

For every rotation with `k in [0,G)` the verifier finds a proportional
spectrum whenever it is lag-valid (item 3 of Sec. 3.2). By LAG-FIBRE (Sec. 2.2
argument, applied to `S = w + v + rot_k(P)`) such an `S` is in `C_506` only
if `S` is non-primitive or `w^2` is a rotation of `S`; in both cases it is
excluded. So **no lag-valid rotation is admissible** in the computed range,
and the `q`-orbit question for the actual class is answered there only
vacuously. If ROT-CLS-(1) and the spectrum conclusion for `q`-orbit rotations
were both proved, every lag-valid rotation would be excluded for all `m`;
non-rotations would remain, and neither part is proved today.

## 4. Q3: `LAG-FIBRE` at `c = 2`

### 4.1 The exact dichotomy (proved)

**Proposition DICHOTOMY.** *Let `S` be primitive and satisfy the `c = 2`
normal-form lag hypotheses with `S in C_506`. Then
`spectrum_L(S) != 2 spectrum_L(w)`.*

*Proof.* If `spectrum_L(S) = 2 spectrum_L(w) = spectrum_L(w^2)` then LAG-FIBRE
(imported audited) makes `w^2` a rotation of `S`, so `S` is non-primitive.
`[]`

Consequently a `c = 2` counterexample to WORDS-LAG (a lag-valid, admissible
instance) is exactly a lag-valid gap word with a **bad** spectrum and
`S in C_506` (a singleton fibre and primitive `S`, R-LF2). The census to
`m = 32` has `bad = 0`, so no such instance
exists there; whether one exists for larger `m` is open.

### 4.2 What `END-SPEC` covers, and why `q`-orbit membership does not extend it

Theorem END-SPEC ([x10-o3-rot-506.md](x10-o3-rot-506.md) Sec. 5.2, audited)
proves: in `G >= L`, `TOP` (all `TOP_g = 0`, `g in [g_0,d)`) implies
`spectrum_L(S_{+d}) = spectrum_L(T)`, and by ROT-SHIFT the same for `S_{-d}`.
Its window census is built for the end-swap defect `Delta ++ 0 ++ (-Delta)`
with tail length exactly `d`; it classifies the orbit
`{P, rot_{+d}(P), rot_{-d}(P)}` completely (lag `<=>` TOP `<=>` spectrum).

It does not extend to the other `q`-orbit rotations:

- at `m = 13`, `L = 11`, `d = 2`, `u = 01`, the eleven rotations of `P`
  share `P`'s circular `L`-spectrum, and ten of them produce a **bad**
  `S`-spectrum (Block F; the only good one is `P`). So `q`-orbit membership
  (here all `k`) does not give the spectrum, and the lag conditions do real
  work even inside the `q`-orbit.
- For the positive family ROT-PER gives the same shape with tail length `k`
  instead of `d`. The END-SPEC census depends on the tail length (`Zp`
  words, surviving `T` copies, the `p`-identity), so it cannot be quoted for
  `k != d`; no generalised census is proved here.

### 4.3 The exact missing step

Two sufficient forms of what is missing at `c = 2`:

> **(S-spectrum).** Every lag-valid gap word `z` (all `m`, `5m < 6L`) has
> `spectrum_L(w + v + z) = 2 spectrum_L(w)`.

or, in the fibre-first form,

> **(BAD-FIBRE).** Every lag-valid `z` with `spectrum_L(w + v + z) !=
> 2 spectrum_L(w)` has a non-singleton `L`-spectrum fibre at `S = w + v + z`.

`(S-spectrum)` implies the `c = 2` case by LAG-FIBRE; `(BAD-FIBRE)` implies it
by DICHOTOMY. Neither is proved. The strongest proved subcases are: tiling
`d = m` (LAG-TILE); `r = 0` (ZERO-LAG + prefix case); `z = P` with `G >= L`
(slip-count proof, [x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) Sec. 3.1(3),
audited R-TWOARC-2); end swaps through END-LAG/END-SPEC; and the `m = 19`,
`L = 16`, `d = 2` vacuous-TOP boundary (END-SPEC, `h = 2d-1`).

### 4.4 What O3 actually needs downstream

The O3 chain uses `C2-ROT` only as a route to the spectrum conclusion: in the
`c = 2` two-arc case the classification gives `spectrum_L(S) = spectrum_L(T)`
as the needed conclusion ([x10-o3-twoarc-506.md](x10-o3-twoarc-506.md) Sec. 1
and [x10-o3-crot-506.md](x10-o3-crot-506.md) Sec. 5). The chain
`lag-valid => rotation of P => end swap => TOP => spectrum` is broken at the
first arrow (the `m = 31` witness) and at the second (the `m = 31`, `d = 4`
rotation `rot_{+2}(P)` of [x10-o3-step-506.md](x10-o3-step-506.md) Sec. 3.1).
The last arrow is END-SPEC, which classifies only the end-swap orbit. So the
downstream step that needs more than what is proved is: **prove
`(S-spectrum)` for arbitrary lag-valid `z` (or `(BAD-FIBRE)` for bad-spectrum
ones)**. Rotation membership is not needed for that.

## 5. Q4 not started

The packet's item 4 (the `K = 1` equation of Lemma HIGH-ID,
[x10-o3-step-506.md](x10-o3-step-506.md) Sec. 5) is conditional on items 1-3
being settled. Items 2 and 3 (Q2 and Q3) are open, so it is not started, and
no `c = 3` work was done.

## 6. Verification

`python3 docs/research/verify_506_x10_o3_lagfib.py` (standard library only,
exact integer arithmetic, no randomness, no floating point in any decision;
default rotation scan `m <= 40`, under a minute on billy-dev; `--quick`
restricts it to `m <= 22`):

- **A** (`15`). The `m = 31` witness: parameters, anagram, primitivity of `w`
  and `S` (period `62`), spectra, `S` not a rotation of `w^2`, full lag set,
  first failure `(26, 1)`, double swap, the printed `w[:G]` occurrence count.
- **B** (`11`). Count-one: the explicit legal marker `(0,6,8)/(0,0,1)` with
  `(a)` and `(b)`; the marker `11` violating `(b)` at `(26,0)`; the census
  `180` legal markers, all with `count_S = 2`, `74` with `(b)`.
- **C** (`57095` at `m <= 40`). The rotation scan of Sec. 3.2: for every
  lag-valid rotation both `q`-orbit conditions and the proportional spectrum;
  the balanced-interval form; the single-lag counterexample of Sec. 3.4.
- **E** (`13`). ZERO-LAG regression: for `r = 0`, `m <= 12`, every anagram `z`
  with `D_d = 0` is `P`.
- **F** (`6`). The `m = 13` example: eleven rotations of `P`, ten bad
  spectra, only `P` lag-valid.
- **G** (`447`). Width guard: exact rotations of Python integers at
  `2m = 64, 65, 66, 100, 130`, i.e. no `uint64` truncation (the defect that
  invalidated the `m = 33` census row).

Peak memory is far below `2 GB` (words of at most a few hundred bits, no
stored tables beyond small counters).

## 7. Ledger

**Question.** Packet #506/O3, gap-map leaf O3, exactly `eps = 1/20`, case
`c = 2`, in order: (1) prove or refute that the `m = 31` full-lag
non-rotation is excluded by the count-one / fibre constraints of the actual
class; (2) prove or refute `q`-orbit necessity for the lag-valid rotations
(with the repaired ROT-PER-RES range); (3) `LAG-FIBRE` at `c = 2` directly,
extending END-SPEC, or show exactly which downstream step needs more;
(4) only then `HIGH-ID` at `K = 1`. Stop at the first well-documented
obstruction.

**Result.** (1) **Settled.** The `m = 31` witness (`m = 31`, `L = 26`,
`d = 2`, `u = 10`) is excluded by the **singleton-fibre** constraint: it is
primitive (period `62`) and `spectrum_26(S) = spectrum_26(w^2)`, so `w^2` is a
distinct rival (Proposition FIBRE-EXCL, proved). The **count-one** constraint
does not exclude it: `74` legal markers (e.g. offsets `(0,6,8)`, labels
`(0,0,1)`) satisfy `(a)` and `(b)` (Proposition MARKER-PASS, exact). The
printed reason in the O3-rotcls packet uses `P = w[:G]`, which has `G = 29`
offsets and is not a legal marker (`r <= 3`); this is a correction of the
reason, not of the conclusion. No admissible variant exists for `m <= 32`
(audited census `m <= 30`, computed `m = 31, 32`). (2) **Not settled.**
Corrected `q`-orbit condition `q | k or q | (G-k)`; exact scan here for every
`G >= L` instance with `m <= 40` (`1024` instances, `18689` lag-valid
rotations): all in the `q`-orbit (both forms), all spectrum-proportional, the
valid offsets always `{0,q,...,tq}`; `r = 0` is proved (ZERO-LAG); the
single-lag route is refuted (`m = 25`, `L = 21`, `d = 4`, `u = 1000`,
`k = 2`). The exact missing statement ROT-CLS-(1) is stated. (3) **Not
settled.** DICHOTOMY proved: an admissible instance must have a bad spectrum
(LAG-FIBRE). END-SPEC covers the end-swap orbit only and cannot be extended
by `q`-orbit membership (`m = 13`: ten bad rotations). The exact missing
steps `(S-spectrum)` / `(BAD-FIBRE)` are stated; the downstream step O3 needs
is the spectrum conclusion, not rotation membership. (4) **Not started.**
**O3 stays OPEN; no leaf upgraded; milestone 2 not complete.**

**Epistemic class.** Analytical proofs for FIBRE-EXCL and DICHOTOMY (short,
from imported audited LAG-FIBRE and primitivity), for the use of ZERO-LAG in
the `r = 0` case, and for the scope statements; exact finite computations for
MARKER-PASS (marker census), the rotation scan, the `m = 13` example, the
single-lag counterexample and the `2m > 64` width guard (complete for the
stated ranges, not proof beyond them); imported audited results at their
audited scope (LAG-FIBRE, LAG-TILE, ZERO-LAG, END-LAG, END-SPEC, ROT-BQ,
C2-FORM, C2-DEFECT, TWO-ARC-CLASS, WORDS-INT/ARC/BAL, the committed census);
the O3-rotcls packet statements (ROT-GEN, ROT-PER, ROT-PER-RES, the corrected
N10-ID) as repaired, unaudited here beyond reading the audit. No general
lower bound, no Lean, no milestone completion. The independent audit is
[x10-o3-lagfib-506-review.md](x10-o3-lagfib-506-review.md) (PASS with repairs
R-LF1 to R-LF2, 2026-12-17).

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; the all-words fibre
convention of `C_506`; exact arithmetic in `(a)`, `(b)`, `(lag)`; `5m < 6L`;
binary alphabet in the defect and finite sections (as in every imported
defect note); `G >= L` (`h >= d`, `m > 6d`) in the two-arc sections;
`m >= 2d` where C2-PREF-STRONG is quoted; no primitivity or unborderedness
assumed in the combinatorial statements (it is imposed only when passing to
`C_506`).

**Evidence.** Secs. 2-4 and
[verify_506_x10_o3_lagfib.py](verify_506_x10_o3_lagfib.py) (`57587` exact
checks at the default `m <= 40`, `OK`); the committed census
`verify_506_x10_o3_crot_census.go -ge-l` run here at `m = 31, 32`
(`73/8/1/0` and `60/3/0/0`, identical to the O3-rotcls rows); the audited
`m <= 30` census log; the exploratory Go run to `m <= 56` (session only, not
evidence).

**Failed approaches.** (i) Count-one as the exclusion of the `m = 31`
witness: refuted by the `74` legal markers; the argument conflated the
gap-source word `w[:G]` with the marker. (ii) The marker `11` as a witness of
count-one: `(a)` holds but `(b)` fails at `(26,0)`. (iii) A single lag as a
proof of the `q`-orbit condition, in particular `s = L-1`: refuted at
`m = 25`, `L = 21`, `d = 4`, `u = 1000`, `k = 2`. (iv) A residue-marginal
argument at `s = L-1`: the phase multiset already coincides with `T`'s, so it
cannot separate the `q`-orbit. (v) Extending END-SPEC to `q`-orbit rotations
by membership alone: refuted by the `m = 13` fibre example (ten bad
rotations). (vi) The `m = 33` census row of the committed searcher: `uint64`
overflow at `2m = 66` (not used here).

**Recommended next packet.** (i) Prove ROT-CLS-(1) (no lag-valid rotation
outside the `q`-orbit) or find a counterexample at `m >= 41` with `u` of
minimal period `q < d`; the exact object is the full lag system, since a
single lag cannot separate (Sec. 3.4). (ii) Attack `(S-spectrum)` at `c = 2`:
either a generalised END-SPEC census for the ROT-PER tail length `k`, or a
fibre-first proof of `(BAD-FIBRE)` (a lag-valid bad-spectrum word with a
singleton fibre would refute WORDS-LAG; none is known). (iii) Only then the
`K = 1` equation of HIGH-ID. (iv) `c = 3` not started.

**Branch and commit.**
`research/506-s50-o3lagfib-20261217`, based on `origin/optimal-noisy`
(`c0e570dd`, merged up to `9841eaae` before pushing); this note, its
verifier and the O3 gap-map update are committed on that branch (signed
commits; `Co-authored-by` per AGENTS.md).
