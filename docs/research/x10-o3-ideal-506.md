# O3 `c = 2` at `(q,rho,d,G,k) = (12,1,12,85,6)`: an exact degree-2 ideal certificate for `cut_1`, degree 2 is minimal, and `E => D` is proved at the instance (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with an exact certificate and exact finite checks;
independently audited 2026-12-21**
([x10-o3-ideal-506-review.md](x10-o3-ideal-506-review.md), PASS with repairs
R-O3ID-1 to R-O3ID-3 below). No Lean formalization, no milestone completion,
no leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`, under the
scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s50-o3ideal-20261221`, based on `origin/optimal-noisy`
(`8debeffc`; the audit branch has since merged `51f45589`). The exact
verifier is [verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py); the
independent audit verifier is
[verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py).

**Audit repair note (2026-12-21, R-O3ID-1 to R-O3ID-3).** Independently
audited in [x10-o3-ideal-506-review.md](x10-o3-ideal-506-review.md) with
[verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py)
(written from scratch, no code shared with the packet verifier; explicit
word-list engine, the certificate table read as data; `OK` default,
`--mutate` `17/17` caught, `--rank` `OK`, peak `53` MB). The certificate is
re-expanded exactly at all `4096` words, twice (engine and `C2-DEFECT`), and
every published statistic is reproduced. Three statements are narrowed or
corrected: R-O3ID-1 `ID-CUT` is a CONJECTURE for general `q`
(R-O3SB-6/R-O3IC-2), not a proved theorem, and is not proved at `q = 12`;
the instance identity `E_13 = -cut_6` is checked directly at all `4096`
words; R-O3ID-2 the constant term of `g_1` is `735815855/11710584`, not
`735815855/23421168`; R-O3ID-3 the independent recheck of the certificate
through `C2-DEFECT` is not in the packet verifier but in the audit verifier.
None of the repairs weakens a theorem or a finite count.

This packet continues the `c = 2` chain after the audited packets
[x10-o3-ed-506.md](x10-o3-ed-506.md) (R-O3ED-1..4, caveats R-O3ED-5..6),
[x10-o3-sym-506.md](x10-o3-sym-506.md) (R-O3SY-1..2),
[x10-o3-period-506.md](x10-o3-period-506.md) (R-O3PR-1..4),
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) (R-O3FS-1..6),
[x10-o3-idcut-506.md](x10-o3-idcut-506.md) (R-O3IC-1..3),
[x10-o3-short-506.md](x10-o3-short-506.md) (R-O3SH-1..3),
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) (R-O3SB-1..6),
[x10-o3-zglocus-506.md](x10-o3-zglocus-506.md) (R-O3ZG-1..4) and the earlier
O3 notes with their reviews. **All repairs stay in force.** The audited
statements are used only at their audited scope: `TWO-ARC-CLASS`,
`C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, the `ID-CUT` statement
(a CONJECTURE for general `q`, R-O3SB-6/R-O3IC-2),
Corollary `L-IND` (with the R-O3ED-4 dependency), Theorem D-ZERO,
Theorem LOCUS-ZERO, Theorem REFL (bijection only), Corollary SYM-RED and
Theorem IDEAL-EQUIV/Corollary EQUIV-ROUTE.

The packet asked, in order: (1) at the open leaf O3 instance
`(q,rho,d,G,k) = (12,1,12,85,6)`, produce a degree-2 certificate for the
nonlinear ideal, i.e. `cut_{g12}` in `(E_s)` with multilinear multipliers of
degree at most `2`, or prove that none exists; (2) if that succeeds, a direct
`K = G-k` slip argument for the central band; (3) state exactly what is
proved and what remains for O3.

What is obtained:

- (1a) **A degree-2 certificate exists, and is pinned exactly**
  (PROVED, Sec. 3): `cut_1 = sum_s g_s E_s` in
  `R_q = Q[p]/(p_i^2 - p_i)` with `666` nonzero terms, `13` values of `s`
  (`s in {1,2,3,4,5,6,7,9,68,69,70,71,72}`), each `g_s` multilinear of
  degree at most `2`, coefficient numerators and denominators of at most
  `12` decimal digits. The identity is checked exactly at every binary
  `p in {0,1}^12` by [verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py)
  and was independently rechecked through the definitional `C2-DEFECT`
  formula (not the bit engine) by
  [verify_506_x10_o3_ideal_audit.py](verify_506_x10_o3_ideal_audit.py), R-O3ID-3.
  Here `g_12 = gcd(12,6,79) = 1`.
- (1b) **Degree 2 is minimal** (PROVED, Sec. 4): no certificate exists with
  multipliers of degree at most `1`. Degree `0` is excluded by exact
  `Fraction` elimination (rank `13`, `cut_1` outside the span); degree `1`
  is excluded by an exact integer dual `y` with `y . (p^alpha E_s) = 0` for
  every `|alpha| <= 1` and every `s`, while `y . cut_1 = 2`.
- (1c) **`E => D` at the instance** (PROVED, Secs. 3 and 5): the certificate
  gives `cut_1 in (E_s)`, so every `E`-zero word is constant; independently,
  `E_13 = -cut_6` exactly (a finite identity), so an `E`-zero word is
  `6`-periodic, and the exhaustive check of the `64` six-periodic words
  leaves only the two constants.
- (2) **The `K = G-k` slip argument for the central band is NOT obtained**
  (OPEN, Sec. 6). What the certificate shows is that the boundary forms
  `s = 68..72` (near `K = G-k = 79`) are essential: dropping `s = 72`
  already breaks the identity. No general argument at `K` is proved.
- (3) O3 itself is unchanged: this is one instance. **O3 stays OPEN; E16
  stays OPEN; no leaf upgraded; milestone 2 not complete.**

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `cut_1 in (E_s)` with multipliers of degree `<= 2` at `(12,1,12,85,6)` | **PROVED** (exact certificate, Sec. 3) |
| 2 | The certificate | **COMPUTED exact and PINNED**: `666` terms, `13` values of `s`, heights `<= 12` digits |
| 3 | `cut_1 in (E_s)` with multipliers of degree `0` | **REFUTED** (exact `Fraction` elimination, rank `13`) |
| 4 | `cut_1 in (E_s)` with multipliers of degree `<= 1` | **REFUTED** (exact integer dual, Sec. 4) |
| 5 | `E => D` at the instance | **PROVED** (Secs. 3 and 5) |
| 6 | `E_13 = -cut_6` at the instance | **PROVED exact** (finite identity, Sec. 5) |
| 7 | Six-periodic `E`-zero words | **COMPUTED exact**: exactly the two constants among `64` |
| 8 | `K = G-k` slip argument for the central band | **OPEN** (Sec. 6) |
| 9 | `E => D` at `L = G` in general (`Z-G-LOCUS`) | **OPEN** (CONJECTURE; `Z_G = locus(g12)` proved in general only for `q = 2` and `rho = 0`) |
| 10 | `E-FORCE` for `rho != 0` / `ROT-CLS-(1)` for `h >= 2d` | **OPEN** (unchanged) |
| 11 | `c = 3` | **NOT STARTED** |
| 12 | O3 / E16 / leaves | **UNCHANGED, O3 OPEN**; no leaf upgraded, milestone 2 not complete |

## 1. Setting and notation

The `c = 2` normal form of Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`
(Lemma `C2-FORM`, imported audited): `m` with `5m < 6L`, `d in [1,m)`,
`G = m-d`, `u = w[:d] in {0,1}^d`, `w = u^{floor(m/d)} u[:r]` the length-`m`
prefix of the `d`-periodic word `p = u^infty` (R-RC1-1), `q` the minimal
period of `u` (so `q | d`), `P = w[:G]`, `v = w[G:m]`, `z = rot_k(P)`,
`S = w + v + z`, `T = w + w`, `h := m - L`.

The instance of this note is

```
(q, rho, d, G, k, L) = (12, 1, 12, 85, 6, 85),   m = G + d = 97,
rho = G mod q = 1,   D0 = d/q = 1,   K = G - k = 79,   g_12 = gcd(12,6,79) = 1.
```

Write `Delta_a := p_{a+rho} - p_a`, `b = Delta ++ e` with
`e_t = z_t - P_t` (Lemma E-FIX), and
`D_s := n_11(S,s) - n_11(T,s)`,
`D_s = sum_j b_j (w_{j-s} + w_{j+s}) + Q_s`,
`Q_s = sum_{j<m-s} b_j b_{j+s}` (Lemma `C2-DEFECT`, imported audited). The
`E`-system is `E_s := D_{s+q} - D_s` for `1 <= s <= L-q-1 = 72`, and

```
Z_L := {p in {0,1}^q : E_s(p) = 0 for every 1 <= s <= 72}.
```

`cut_g := sum_c (p_c - p_{c+g})^2` is the number of `c` with
`p_c != p_{c+g}` (indices mod `q`), so `cut_g(p) = 0` iff `minperiod(p) | g`.

In the Boolean quotient `R_q = Q[p_0,...,p_{q-1}]/(p_i^2 - p_i)`, Theorem
IDEAL-EQUIV (audited, R-O3ZG) states that the ideal generated by the `E_s`
is exactly the ideal of functions vanishing on `Z_L`, and that
`cut_g in (E_s)` iff `Z_L ⊆ locus(g)`. A *degree-2 certificate* means

```
cut_{g_12} = sum_{s=1}^{72} g_s E_s  in R_q,   g_s multilinear, deg g_s <= 2.
```

## 2. The instance and the shape of the computation

The certificate was found by exact linear algebra in the `794`-dimensional
space of multilinear polynomials of degree at most `4` (the products
`g_s E_s` have degree at most `4`; monomials of degree `> 4` cannot occur).
With the columns `p^alpha E_s`, `|alpha| <= 2`, `1 <= s <= 72`, the system
has `5688` columns and modular rank `698` (modulo each of `2^31-1`,
`2^31-19`, `32003`; the rank over `Q` is not computed directly and no rank
claim is used -- the final certificate is what is exact). The target `cut_1`
is not in the span at degree `0` (exact, Sec. 4.1) or degree `1` (exact,
Sec. 4.2), and a degree-`2` certificate is exhibited in Sec. 3.

The exact certificate was recovered as follows: a modular solution on the
`698` pivot columns was lifted `2`-adically (two lifts to modulus
`(2^31-1)^2`), rational reconstruction gave a candidate at each lift, and
the candidate was accepted only after the exact identity was checked at
every binary `p`. The unique solution on the pivot columns has heights
below `2^40` (heights at most `12` decimal digits); the first lift reconstructs all `698` coordinates but fails exact
verification at `4` words, the second lift (`93` bits) verifies at every
word.

## 3. The degree-2 certificate (PROVED)

### 3.1 The identity

With `E_s = D_{s+q} - D_s` and `g_s` as pinned in
[verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py) (the table `CERT`,
`666` entries `(monomial, numerator, denominator)` grouped by `s`),

```
cut_1(p) = sum_{s in S*} g_s(p) E_s(p)      for every p in {0,1}^12,
S* = {1,2,3,4,5,6,7,9,68,69,70,71,72}.
```

This is an identity of functions on `{0,1}^12`. Since the multilinear
representation in `R_q` is unique, it is an identity in `R_q`; the verifier
checks it pointwise at all `4096` words, which is a complete check.

Support facts (pinned): `666` nonzero terms; per `s` the counts are
`79,78,77,72,75,74,72` at `s = 1..7`, `31` at `s = 9`, and
`25,26,31,9,17` at `s = 68,69,70,71,72`; by multiplier degree
`13` at degree `0`, `133` at degree `1`, `520` at degree `2`; the largest
numerator or denominator has `12` decimal digits.

A representative entry (`s = 1`, constant multiplier):
`g_1` contains the constant term `735815855/11710584` (R-O3ID-2; the full
table is in the verifier). No uniform pattern was found, matching the
zglocus note's observation that pinned coefficients have no observed
formula.

### 3.2 Consequence

`cut_1 in (E_s)` in `R_q`. Since every `E`-zero word has `cut_1 = 0` and
`cut_1 = 0` iff the word is constant, `Z_L` is the two constant words. By
Theorem D-ZERO the full `D`-system zero set is `locus(g_12) = locus(1)`,
also the two constants. Hence `E => D` at the instance, and by Corollary
SYM-RED the `k <-> G-k` symmetry holds at the instance. This is a
certificate-based proof, independent of the argument in Sec. 5.

## 4. Degree 2 is minimal (PROVED)

### 4.1 No degree-0 certificate

Exact Gaussian elimination over `Q` (`Fraction`) of the `72` forms `E_s`
gives rank `13`; `cut_1` reduces to a nonzero vector. (`cut_6 = -E_13` lies
in the span, consistent with the ID-CUT statement, which is a CONJECTURE for
general `q`, R-O3SB-6.) `D_m = -sum b_t^2` is also outside the span.

### 4.2 No degree-1 certificate

The multilinear monomials of degree `<= 1` are `1, p_0, ..., p_{11}`
(`13` multipliers, `936` columns `p^alpha E_s`). The pinned integer vector

```
y = -2 p_9 + 2 p_11 - p_6 p_7 + 2 p_6 p_9 - p_6 p_11
    + p_7 p_8 - p_8 p_9 + p_9 p_10 - p_10 p_11
```

satisfies `y . (p^alpha E_s) = 0` exactly (integer arithmetic) for all
`936` columns, and `y . cut_1 = 2`. Hence for any rational multipliers
`x` of degree `<= 1`, `y . cut_1 = sum x y . (p^alpha E_s) = 0`, a
contradiction. So no degree-`<= 1` certificate exists, and the degree-2
certificate of Sec. 3 is minimal in degree.

## 5. An independent proof of `E => D` at the instance (PROVED)

This section does not use the certificate.

**Lemma 5.1 (`E_13 = -cut_6`).** At the instance, for every binary `p`,
`E_13(p) = -cut_6(p)`. This is the ID-CUT statement (audited, but a
**CONJECTURE** for general `q`, R-O3SB-6/R-O3IC-2; it is not proved at
`q = 12`) with `k = 6`, `s = 13`: `s >= k`, `s = 1 = rho (mod 12)`, together
with Corollary `L-IND` at `s = 13 <= G-q-k = 67` (the transfer audited in
R-O3ED-4). The verifier also checks the identity directly at all `4096`
words, so the conclusion does not depend on the transfer.

**Lemma 5.2 (six-periodic `E`-zero words).** Among the `64` binary words
with `p_{c+6} = p_c` for every `c`, exactly the two constant words are
`E`-zero. This is an exhaustive exact computation over `64` words.

**Proposition 5.3 (`E => D` at the instance).** Let `p` be `E`-zero. By
Lemma 5.1, `cut_6(p) = 0`, so `p_{c+6} = p_c` for all `c`. By Lemma 5.2,
`p` is constant. Hence `Z_L` is the two constants, equal to `locus(g_12)`
by Theorem D-ZERO. `[]`

The verifier pins `E`-zero `= {0, 4095}` over all `4096` words as well, so
the two proofs (certificate and Sec. 5) agree.

## 6. The `K = G-k` slip argument (OPEN)

The central band is the range where `min(k, G-k) >= q`: there no `ID-CUT`
lag is accessible for one of the two cuts (Lemma TWO-CUT-OBSTRUCTION). At
this instance `K = G-k = 79` and the certificate needs the boundary forms
`s = 68..72`, i.e. exactly the forms whose lag is close to `K`; dropping
`s = 72` already breaks the identity at `3262` words. So the `K`-side forms
carry real information, but no *general* argument at `K = G-k` is proved
here. The following is all that is proved for general parameters:

- At `L = G`, if a lag `s = rho (mod q)` with `k <= s <= G-k-q` exists, then
  `E`-zero implies `cut_k = 0` (Corollary CUT-LAG, conditional on the
  ID-CUT conjecture and on `L-IND`). If moreover
  `gcd(q,k) | gcd(q,G-k)`, then `E => D` (Corollary ONE-CUT).
- At this instance `gcd(12,6) = 6` does **not** divide `gcd(12,79) = 1`, so
  ONE-CUT does not apply; the finite check on `2^6` words is what closes it.
- A general argument would need: `cut_k = 0` on `Z_L`, then `E`-zero on the
  `g_1`-periodic stratum forces `b = 0` for every `g_1 | gcd(q,k)`. Neither
  step is proved in general (the second is a statement about `2^{g_1}`
  words for unbounded `g_1`).

## 7. What is proved and what remains

**Proved (or imported audited at the stated scope).**

- The degree-2 certificate `cut_1 = sum_s g_s E_s` at the instance, exactly
  checked (Sec. 3).
- Minimality of degree `2`: no degree-`0` or degree-`1` certificate
  (Sec. 4).
- `E => D` at the instance, twice (Secs. 3.2 and 5), hence
  `Z_G = locus(g_12)` and the `k <-> G-k` symmetry at the instance.
- Lemma 5.1 as an instance identity (ID-CUT is a CONJECTURE for general `q`;
  the instance identity is checked directly).

**Computed exact, complete only for the stated finite range.**

- The `64`-word six-periodic check; the `4096`-word `E`-zero set; the
  certificate table and its support/height statistics.

**Open.**

- `E => D` at `L = G` in general (`Z-G-LOCUS`): only `q = 2` and `rho = 0`
  are proved in general.
- A general `K = G-k` slip argument for the central band (Sec. 6).
- `Z-UNION` for `L < G`, the reverse restriction, `E-FORCE` for `rho != 0`,
  `ROT-CLS-(1)` for `h >= 2d`, and `c = 3`.
- Whether a certificate of degree `2` exists at other span-obstruction
  instances; only `(12,1,12,85,6)` is settled here.

## 8. Verification

[verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py) (standard library
only, exact integers and `Fraction`, no randomness, no floating point in any
decision; every count is asserted against a `PINS` table, every block
failure is fatal -- `check` raises `CheckError` and `main` returns nonzero --
and `--mutate` runs semantic mutations that must each be detected):

- **A** (`688128` checks). The bit engine `n11` against the definitional
  ordered pair counts on the `2m`-circle, for every `p` and every
  `s in [1,G)`.
- **A2** (`16384` checks). The `C2-DEFECT` `b`-formula
  `D_s = sum_j b_j (w_{j-s}+w_{j+s}) + Q_s` against the bit engine at
  `s in {1,13,40,72}` for every `p`.
- **B** (`4096` identity checks; `2` `E`-zero words; `64` six-periodic
  words, `2` of them `E`-zero). `E_13 = -cut_6`, the `E`-zero set, and the
  six-periodic stratum.
- **C** (`4096` evaluations, `0` failures; `666` terms; `13` values of `s`;
  height `12`). The degree-2 certificate.
- **D** (rank `13`; `cut_1` not in the span). Exact `Fraction` elimination
  at degree `0`.
- **E** (`936` columns; `9` dual terms; `936` annihilations; value `2`). The
  integer dual excluding degree `<= 1`.
- **M** (`7/7` caught). Semantic mutations: one certificate coefficient
  changed, target `cut_2` instead of `cut_1`, `s = 72` dropped, the `E`
  range truncated at `12` (the six-periodic witness `p = 010001000100` is
  then `E`-zero but not constant), one dual coefficient changed, `cut_7`
  for `cut_6`, and `cut_1` for `cut_6` in the `E_13` identity.

Default run `OK` in about `23` s; `--mutate` `OK` (`7/7`) in about `29` s.
Peak memory is far below `1.5` GB (measured well under `100` MB). `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 9. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on
the near-full band `R1`, gap-map entry E16), `c = 2`, at
`(q,rho,d,G,k) = (12,1,12,85,6)`: produce a degree-2 certificate for the
nonlinear ideal `cut_{g12} in (E_s)` or prove that none exists; if it
succeeds, a direct `K = G-k` slip argument for the central band; and state
exactly what is proved and what remains for O3.

**Result.** A degree-2 certificate **exists** and is pinned exactly: `666`
terms, `13` values of `s`, heights at most `12` digits, checked exactly at
all `4096` binary `p` (PROVED). It is **minimal**: no degree-`0` certificate
(exact elimination) and no degree-`1` certificate (exact integer dual
`y`, `y . cut_1 = 2`). Consequently `E => D` at the instance, which is also
proved independently by `E_13 = -cut_6` plus the exhaustive `64`-word check
on the six-periodic stratum. The general `K = G-k` slip argument for the
central band is **not** obtained; the certificate shows that the boundary
forms near `K` are essential, but no argument at `K` is proved for general
parameters. **O3 stays OPEN; E16 stays OPEN; no leaf upgraded; milestone 2
not complete.**

**Epistemic class.** Analytical/finite proofs: the certificate identity is
an exact finite verification over the whole Boolean cube (a complete check
of the polynomial identity); the non-existence of degree-`<=1` certificates
is an exact linear-algebra proof (integer dual); `E => D` at the instance is
PROVED. Exact finite computations, complete only for the stated range: the
`64`-word stratum, the `E`-zero set, the certificate table. Conjecture:
`Z-G-LOCUS` in general. Imported audited at their audited scope:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX,
the ID-CUT statement (a CONJECTURE for general `q`, R-O3SB-6/R-O3IC-2),
Corollary `L-IND` (R-O3ED-4), Theorem D-ZERO,
Theorem LOCUS-ZERO, Theorem REFL (bijection only), Corollary SYM-RED,
Theorem IDEAL-EQUIV/Corollary EQUIV-ROUTE, and the repairs listed in the
header. No Lean, no general lower bound, no milestone completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `c = 2` with
`5m < 6L`; `q | d`; `G >= L = G`; binary alphabet in the defect and finite
sections; exact arithmetic; `p` ranges over every binary `q`-periodic word;
`k` non-orbit (`q ∤ k`, `q ∤ (G-k)`) in the chain statements, here
`k = 6`, `G-k = 79`, `q = 12`. The `E_13 = -cut_6` transfer through
`L-IND` inherits the R-O3ED-4 dependency on `M-IND`, proved in
[x10-o3-dindfix-506.md](x10-o3-dindfix-506.md) (R-O3DF-1), and its `ID-CUT`
input is a CONJECTURE for general `q` (R-O3SB-6/R-O3IC-2), not proved at
`q = 12`; the verifier rechecks the instance identity directly, so the
conclusion does not depend on either.

**Evidence.** Secs. 3-5 and [verify_506_x10_o3_ideal.py](verify_506_x10_o3_ideal.py)
(`688128` engine checks, `4096` certificate evaluations with `0` failures,
`666` pinned terms, the `64`-word stratum, the degree-0 elimination and the
degree-1 dual, `7/7` semantic mutations caught; `OK` default and
`--mutate`), plus the audited statements of the `c = 2` chain. The
certificate was independently rechecked through the definitional
`C2-DEFECT` formula, outside the bit engine.

**Failed approaches.** (i) Recovering the certificate by CRT rational
reconstruction from a few 31-bit primes: the unique solution on a spanning
set of columns has coefficient height beyond the reconstruction range of a
few primes (the reconstruction produced non-certificates, rejected by exact
verification); this was resolved by `2`-adic lifting with exact verification,
not by more primes. (ii) The pure cone argument: insufficient (Lemma
CONE-INSUFFICIENT, [x10-o3-ed-506.md](x10-o3-ed-506.md)). (iii) Both cuts
from `ID-CUT`: impossible (Lemma TWO-CUT-OBSTRUCTION). (iv) Rotation
arguments: refuted at `q = 6` (R-O3SY-1). (v) Plain reversal and form
permutations: refuted (R-O3S0-3, R-O3S0). None is retried as stated.

**Recommended next packet.** (i) The same exact search at the other
span-obstruction instance `(q,rho,d,G,k) = (10,2,10,62,57)`, and at
instances where the accessible cut's gcd does not divide the other, to see
whether degree `2` always suffices. (ii) A general `K = G-k` slip argument
for the central band: prove that `E`-zero on the `g_1`-periodic stratum
forces `b = 0`, or find the first counterexample. (iii) An independent audit
of this note and verifier. (iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3ideal-20261221`, based on
`origin/optimal-noisy` (`8debeffc`); this note, its verifier and the O3
gap-map update are committed there (signed commit, `Co-authored-by` per
AGENTS.md).
