# Independent audit of the `r1pass` note: exact orthogonal `Var_0(B_S)`, `LOC'`, token thinning (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-r1passaudit-20261213`, based on
`origin/research/506-s50-r1pass-20261213` at `3776e135`, with
`origin/optimal-noisy` merged in first (current tip `e20fe384`; the
packet's `4270fb6f` is an ancestor of it, and `r1fastaudit`
`0020cdc5` is already in the base). The audited packet is
[x10-r1-pass-506.md](x10-r1-pass-506.md) with verifier
[verify_506_x10_r1_pass.py](verify_506_x10_r1_pass.py).
**This audit wrote none of it.**

Headline: the two hardest items survive independent recomputation,
one with repairs, but the obstruction theorem does not.

- **Lemma KLREF'** (exact orthogonal `Var_0(B_S)`): the formula is
  correct as a mathematical identity **for `x != a`** (in `R1`,
  `x <= 2000 < a`). The stated lemma omits that hypothesis and is
  false without it (exact counterexample below). Two prose steps in
  the proof are also wrong as written (a spurious term in the displayed
  per-pair moment, and a mislabelled coincidence case), although the
  final bound `2r+m <= 2` is true by a simpler argument. PASS with
  repairs R-P1-R-P4.
- **Theorem LOC'**: the Fano re-derivation from KLREF' is exact with
  the same quantifiers, the same predetermined `n1` and the same
  `STAGE1-BLOCK(n1)` class as the audited Theorem LOC; the arithmetic
  `2K/2^20 + 2 ln 2/ln L < 7/8` recomputes exactly. PASS.
- **Lemma THIN**: the triangular-system uniqueness, Rao-Blackwell step
  and exact variance `(1-p) S_J/(p n |J|^2)` are correct. PASS.
- **Theorem PSK**: **FAIL**. The proof's decisive step replaces the
  binomial errors by Gaussian ones (`Phi`); no central limit theorem,
  Berry-Esseen bound or sub-Gaussian bound is stated or available, and
  the replacement is false as a uniform tail bound (exact
  counterexample below). Lemma THIN is not affected, but the claimed
  obstruction of the token-thinning family is not proved.

Companion finite verifier (this audit's own, independent):
[verify_506_x10_r1_pass_audit.py](verify_506_x10_r1_pass_audit.py)
(standard library and `fractions.Fraction` only; exact
integer/Fraction arithmetic; no floating point in any decision; no
randomness; 46 checks; it reuses no code from the source verifier and
computes `E_0[B_S^2]` from the full six-fold expansion with the true
moment function, without assuming orthogonality).

Labels: **proved here** (in this audit), **imported audited** (from a
merged note with an independent audit), **standard** (named external
theorem), **checked** (exact finite computation in the companion
verifier), **gap** (claim not proved), **open**.

## 0. Verdict summary

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma KLREF': exact `Var_0(B_S)`, orthogonality, uniform bound, `m,r,k` definitions | PASS with repairs R-P1-R-P4 |
| 2 | Theorem LOC' from KLREF' + Fano, same quantifiers, predetermined `n1` | PASS |
| 3 | Lemma THIN and the token-thinning variance | PASS |
| 4 | Theorem PSK: class-selection coverage, constants `2^58`, `C_W`, not stated broader than proved | FAIL (proof gap); constant/quantifier repairs R-P5-R-P8; **repaired 2026-12-13 as PSK\* on a sub-range (§11)** |
| 5 | Runtime costs of the three failed approaches as method observations | PASS |
| 6 | Consistency with merged notes (in particular `x10-r1-fast-506.md` and its audit) | PASS (no contradiction) |
| 7 | `Q_r` token definition matches the anchored statistic of `(I-C3)` | FAIL as written; repair R-P6 |

## 1. Lemma KLREF' (item 1, hardest)

### 1.1 Independent recomputation

I did not use the source verifier. For a word `S` with `C`-set
`{0,x,x+a}` the density is
`B_S = (1/L) sum_r prod_{c in C} (1+Z_{c-r})`. With the exact channel
moments `E_0 Z = 0`, `E_0 Z^2 = v = 45472/855`, `E_0 Z^3 = 142600192/48735`,
`E_0 Z^4 = 455322413056/2777895`, I expanded the six-fold product
`E_0[B_S^2]` directly and summed all `64` subset terms for every
rotation, keeping every cross term (no orthogonality assumed). Result:

- for all `200` triples `(L,x,a)` with `4 <= L <= 10`, `x != a`,
  `{0,x,x+a}` distinct, the full expansion equals
  `(9v + (3+2r+m)v^2 + kv^3)/L` exactly (verifier [K1]);
- at `R1` scale, the exact instances `(L,x,a) = (40009,9,20000)` with
  `(m,r,k) = (0,1,1)` and `(40000,1000,19000)` with
  `(m,r,k) = (1,0,1)` also agree exactly (verifier [K3], ~16 s).

Orthogonality: `E[T1 T2] = E[T1 T3] = E[T2 T3] = 0` holds because in
each mixed monomial the total degree is odd (3, 4, 5), so some index
has odd multiplicity; this needs no distinctness of the offsets and
was also checked exactly at `L = 6,7,8,9` (verifier [K4]). The second
moments are `E T1^2 = Lv`, `E T2^2 = (3+m+2r)Lv^2`, `E T3^2 = kLv^3`.
The uniform bound `K = 9v+5v^2+v^3 = 103161180914848/625026375 < 2^18`
and `8K < 2^21` are exact (verifier [K5]).

### 1.2 Finding A-P1 (missing hypothesis, load-bearing for the lemma, not for `LOC'`)

The lemma is stated for any word with exactly three `C`'s,
`C_S = {0,x,x+a}`, `x,a,x+a != 0`. If `x = a` then
`D = {x,a,x+a}` is the multiset `{x,x,2x}` and the displayed formula
fails. Exact instance `L = 5, x = a = 2` (`C`-set `{0,2,4}`):

```
(m,r,k) = (0,0,1),  closed form = 99625409154208/3125131875,
full expansion  = 103161180914848/3125131875 = (9v+5v^2+v^3)/L.
```

The same mismatch occurred at every `x = a` instance tested during this
audit (the verifier [K2] records `L = 5, x = a = 2`), because the pair
sum `T2 = F_x+F_a+F_{x+a}` then contains `F_x` twice. **Repair R-P1:** in Lemma KLREF' assume `x != a` (equivalently,
the three pairwise differences are distinct). This costs nothing in
`R1`, where `x <= 2000 < a`, so Theorem LOC' is unaffected.

### 1.3 Finding A-P2 (displayed moment has a spurious term)

The note displays

```
E[F_d F_e] = L v^2 * ( 1[d=e] + 1[d=-e] + 1[d=e, 2d=0] ).
```

The last term double-counts: if `d = e` and `2d = 0`, then already
`1[d=e] = 1[d=-e] = 1`, and the number of representations
`{t,t+d} = {s,s+e}` is exactly `2` (`s = t`, `s = t+d`). The correct
identity is `E[F_d F_e] = Lv^2 (1[d=e] + 1[d=-e])`, whose sum over
ordered pairs is `3 + m + 2r` (diagonal `3`; `m` self-inverse elements
once; `2r` for the inverse pairs). **Repair R-P2:** delete the third
term (the summed value in the note is already the correct one).

### 1.4 Finding A-P3 (coincidence list incomplete / mislabelled)

The note argues `2r+m <= 2` from "only `2a = L` and `2x+a = L` can
occur". This omits the self-inverse case `2(x+a) = L` and the inverse
pair `x+2a = L` (i.e. `a + (x+a) = 0`). The `r = 1` instance used by the
[C2] check is exactly `x + 2a = L` at `(40009,9,20000)`, not
`2x+a = L`: `9 + 2*20000 = 40009`, while `2*9 + 20000 = 20018`
(verifier [L1]). **Repair R-P3:** the clean argument is
`m <= 1` and `r <= 1` always (only one element of order two, and a
3-element set has at most one complementary pair), and `m = r = 1` is
impossible when `L >= 40000`, `x <= 2000`: `m = 1` means `L/2` is one of
`{x,a,x+a}`; `x = L/2` is impossible, `a = L/2` forces `x = L/4`, and
`x+a = L/2` forces `x = L/2` or `a = L/2` - all `> 2000`. Hence
`2r+m <= 2`.

## 2. Theorem LOC' (item 2)

### 2.1 Re-derivation

Adopting verbatim the notation, the partition `A_9`, the class
`STAGE1-BLOCK(n1)` and the truths `S_J` of the fast note §§0.1 and 2:

- `A` uniform on `J` (the blocks meeting admissible lags), `S = S_A`,
  `Y^{n1}` the first `n1` reads, `A -> (Y^{n1}, coins) -> Jhat`.
  `I(A;Jhat) <= I(A;Y^{n1})` (data processing, coins independent).
- `I(A;Y^{n1}) <= n1 (1/R) sum_J KL(q_{S_J} || P0^{tensor n1})
  <= n1 max KL(q_S||P0)` by the standard reference-law identity and
  tensorization (the note's display is correct).
- Each `S_J` is in `R1` with small gap `9`: `9 <= 2000`, `a_J > 2000`,
  `9+a_J < L` (since `a_J < L-2009`), so every KLREF' hypothesis with
  the repaired `x != a` holds. `KL(q_S||P0) <= Var_0(B_S) <= K/L`.
- `n1 <= 2^-20 L ln L` gives `I <= K 2^-20 ln L`.
- Fano: average success `<= (I + ln 2)/ln R` with
  `ln R >= (ln L)/2` (`R >= (L-4010)/b >= sqrt(L)` at
  `L >= 40000 b^2`, recomputed exactly for `b = 1..8`, verifier [K7]).
  Hence average success `<= 2K/2^20 + 2 ln 2/ln L
  = 8002655229989/10240432128000 < 7/8` using `ln 2 <= 7/10`,
  `ln L >= 3` (verifier [K6]).
- Some `J` has success at most the average; blocks are disjoint, so
  success requires `Jhat = J`; stage 2 is confined to `Jhat`. This holds
  for every total read count `n >= n1`.

### 2.2 Quantifiers

The statement is exactly the `STAGE1-BLOCK(n1)` class: `n1` is a
predetermined read count (not a stopping time), the first-stage
computation is arbitrary (adaptive, randomized, unbounded time), and
stage 2 is unrestricted except for being confined to `Jhat`. This
matches the audited Theorem LOC's scope with `2^-27` replaced by
`2^-20`; no general word-RAM lower bound is claimed and none follows.
The note's Remark that `L >= 40000` gives `2^-19` also recomputes
(`2K/2^19 + 2*0.7/10.597 = 0.6296 + 0.1321 = 0.7617 < 7/8`).

**Verdict: PASS.**

## 3. Lemma THIN (item 3)

Given the read, `N_J = #{revealed tokens in J} ~ Bin(S_J,p)` and the
revealed subset is uniform among subsets of size `N_J`, so `N_J` is
sufficient. The triangular system
`sum_k f(k) C(s,k) p^k (1-p)^{s-k} = s` (all `s >= 0`) has the unique
solution `f(k) = k/p`: solved exactly for `p = 1/3, 1/10, 9/10` and
`s <= 6` (verifier [T1]). Rao-Blackwellization cannot increase
variance, so `Var(Xhat_J|Y) >= Var(N_J/p|Y) = (1-p)S_J/(p|J|^2)`, with
equality for Horvitz-Thompson. The argument uses only that the tokens
form a set thinned independently; it does not depend on how the token
set was defined. The `Tbar` identity `E|Q||C| = L^2 y0^3 + 2L(y0^2-y0^3)`
was also checked by exhaustive enumeration at `L = 2,3` (verifier [T2]).

**Verdict: PASS.**

## 4. Theorem PSK (item 4): FAIL

### 4.1 The gap

The proof conditions on `e_* <= 2 sigma_+` and then asserts

```
Pr[every competitor stays below the spike]
  <= prod_{J != J*} Phi((g+e_*)/sigma_J).
```

`Phi` is the Gaussian cdf. The errors `e_J` are binomial (sums of
independent Bernoulli thinning indicators), not Gaussian. No CLT,
Berry-Esseen or sub-Gaussian bound is stated in the note or imported.
The replacement is not a harmless idealization; it is **false as a
uniform tail bound**. Exact counterexample:

```
S = 1, p = 1/100:  Z ~ Bin(1,1/100),  sigma = sqrt(p(1-p)) = sqrt(99)/100,
5 sigma threshold:  p + 5 sigma in (0,1)   (exactly: 25p(1-p) < (1-p)^2),
Pr[Z >= p + 5 sigma] = Pr[Z = 1] = 1/100,
whereas Phi(-5) < 1/100  (certified by Phi(-x) <= phi(x)/x,
e > 68/25, sqrt(2 pi) > 2:  Phi(-5) < (25/68)^12/10 < 1/100).
```

So the per-class tail can be three thousand times the Gaussian value
(verifier [P3]; the largest exact tail found in a small search is
`29701/1000000` at `Bin(3,1/100)`). In the opposite regime the tail can
be far *smaller* than the Gaussian value: for `p -> 1` with
`lambda = S(1-p)` small the tail at `5 sigma` is `0`, so the verifier's
`Phi(-5) >= 1e-7` is not a valid uniform lower bound either. The
product step needs a lower bound on each tail; the Gaussian value is
neither an upper nor a lower bound uniformly. In addition, the
independence of the `e_J` holds only conditionally on the reads (the
`S_J` are random and correlated), so the product would have to be
bounded uniformly in the `S_J` vector; the note does not do this.

The conclusion is plausible - when `sigma_+ >> g` the maximum of
`M - 1` independent errors is of order `sigma sqrt(2 ln M) >> g`, so the
spike should lose - but it is not proved. **Exact repair (not applied:
not small):** prove the required binomial tail lower bounds
(e.g. `Pr[e_J >= 5 sigma_J] >= c min(mu_J,1)` with `mu_J = p S_J`) and
then the sum-over-classes argument
`sum_J tail_J > ln(32/27)`; or state Theorem PSK under an explicit
sub-Gaussian tail hypothesis. As written, Theorem PSK cannot be cited
as an obstruction of the token-thinning family.

### 4.2 Finding A-P5: the `2^58` "in particular" needs a bound on `C C_W/b`

From `n >= bL^2/(1.1943936*10^11 C_W) - O(L)` and
`N_A <= C N*(L,L,1/8) <= 15000 C L(3+ln L)` one gets
`L <= 1.7915904*10^15 C C_W (3+ln L)/b` (up to lower order). At
`L0 = 2^58 C C_W/b` the note checks the `C=C_W=b=1` case:
`2^58 >= 1.792*10^15 (3+58*(69/100))` (verifier [P2]). But for larger
`C C_W/b` the inequality `L0 <= 1.792*10^15(3+ln L0)` can hold, so
`L0` is not excluded. Exact instance `C C_W/b = 2^200` with
`ln 2 >= 69/100`: `3 + ln L0 >= 3 + 258*(69/100) = 181.02` and
`2^58 * 100 <= 17915904*10^8 * 18102` (verifier [P4]). The note itself
says "whenever `ln(C C_W/b) <= 117`"; the theorem's "in particular for
every `L >= 2^58 C C_W/b`" must carry that condition (or use a larger
constant). This does **not** affect the `2^64` claim for `ASM-COND`
when `ln(C C_W/b) <= 10246`, which holds for the constants of any
concrete algorithm; the `2^58` sentence
is the only overstatement.

### 4.3 Finding A-P6: `Q_r` is defined with the wrong shift

Section 4.1 defines `Q_r = {q : y_q = y_{q+x} = C}` and then says
`F_a` is the anchored statistic of `(I-C3)` "via `q = t+x, c = t+x+a`".
With that `Q`, `q = t+x` gives `y_{t+x} = y_{t+2x} = C`, not
`y_t = y_{t+x} = C`. The correct definition is
`Q_r = {q : y_{q-x} = y_q = C}`. Exhaustive check on five words with
`x in {1,2}`, several `a`: the `+x` convention disagrees with
`#{t: y_t = y_{t+x} = y_{t+x+a} = C}` in 18 instances, the `-x`
convention in none (verifier [Q1]). `E|Q|` and hence `Tbar` are
unchanged (both count `y_q = y_{q'} = C` for one offset), so Lemma THIN
and the `Tbar` constant are unaffected; but the `(I-C3)` identification,
the `Sbar_J` bound and the use of the `Lemma GAP` margin `g` all refer
to the anchored triple and need the corrected definition. **Repair
R-P6:** replace `y_{q+x}` by `y_{q-x}`.

### 4.4 Finding A-P7: the `t <= 3` wording

In the consequence the note writes `(I-NUP) at t = log2(1/delta) <= 3`.
For `delta <= 1/8` one has `t >= 3`. The valid statement is that the
uniform target includes `delta = 1/8` (where `N*` is smallest), so
`N_A <= C N*(L,L,1/8) <= 15000 C L(3+ln L)` is the strongest instance.
**Repair R-P7:** change `<=` to `>=` and say "at `delta = 1/8`".

### 4.5 Finding A-P8: constant truncation

`1.194*10^11` is a truncation of `552960*216000 = 119439360000 =
1.1943936*10^11`. Since it is a denominator in a lower bound on `n`,
`bL^2/(1.194*10^11) > bL^2/(1.1943936*10^11)`: the claimed lower bound is
slightly larger than what is proved.
**Repair R-P8:** write `1.19*10^11` (safe) or the exact
`1.1943936*10^11`, and adjust `1.792*10^15` to the corresponding
`1.79*10^15`/`1.7915904*10^15`.

## 5. Runtime costs of the failed approaches (item 5)

Section 5 explicitly labels the three cost displays "cost identities,
not lower bounds", and each is an exact count for the named method:
coarse convolution `nL log(L/b)` (b FFTs of length `L/b` per read);
word-packed block histogram `O(|Q|(L/w+M))` per read, i.e.
`Theta(L^2/(3600 min(w,b)))` at the `R1` truth average
`E|Q| = L/3600` and a separate worst case `Theta(L(L/w+M))`;
hierarchical exact `nL sqrt(L/w)` balanced at `s = sqrt(Lw)`. They are
method observations, not an impossibility claim, as required. One
sentence overreaches: "The token-thinning sketch is the only route
here whose exact variance is small at the margin, and it is obstructed
by Theorem PSK" - the obstruction is not proved (Section 4). **Repair
R-P9:** drop "and it is obstructed by Theorem PSK" or qualify it.

**Verdict: PASS** as method observations.

## 6. Consistency with merged statements (item 6)

I searched the merged notes for statements contradicted by this packet.

- [x10-r1-fast-506.md](x10-r1-fast-506.md) Lemma KLREF proves
  `Var_0(B_S) <= (27v+54v^2+9v^3)/L <= 2^21/L`. KLREF' gives
  `<= K/L` with `K < 2^18`; since `8K < 2^21` this is a strict
  sharpening, not a contradiction. The fast note's remark that this
  sharpening "would improve `2^{-27}` by a constant factor only" is
  consistent with `2^{-20}` (factor `128`).
- [x10-r1-fast-audit-506.md](x10-r1-fast-audit-506.md) §4 confirms the
  fast KL bound; §5 confirms the Fano scope. LOC' keeps the same class
  and only widens `n1`; the audit's R-F3 (predetermined `n1`, no
  stopping time) is respected.
- The fast note's `E_0[G^2] <= 3Lv^3` is consistent with the exact
  `kLv^3` (`k = 1` on `R1`).
- No merged note claims the Gaussian step or a token-thinning
  obstruction, so nothing merged is contradicted by the PSK failure.

**Verdict: PASS.**

## 7. Repairs applied (signed commits on this branch)

Applied to [x10-r1-pass-506.md](x10-r1-pass-506.md):

- **R-P1** Lemma KLREF': hypothesis `x != a` added (with the `R1`
  remark); header/ledger adjusted.
- **R-P2** displayed `E[F_d F_e]`: spurious `+ 1[d=e,2d=0]` deleted.
- **R-P3** coincidence paragraph rewritten: `m <= 1`, `r <= 1`,
  `m = r = 1` impossible; `x+2a = L` and `2(x+a) = L` included.
- **R-P4** Section 3's `[C2]` sentence: `x+2a = L`, not `2x+a = L`.
- **R-P5** Theorem PSK annotated as not proved: the Gaussian
  comparison is flagged with the exact counterexample, and the `2^58`
  sentence, `t <= 3` and `1.194e11` corrected as in Sections 4.2, 4.4,
  4.5.
- **R-P6** Section 4.1: `Q_r = {q : y_{q-x} = y_q = C}`.
- **R-P9** Section 5: PSK obstruction sentence qualified.

The note's status line records this audit. None of R-P1-R-P4 or R-P6
changes a `LOC'` constant. R-P5 changes the epistemic status of
Theorem PSK, not its statement.

## 8. Effect on the gap map

No leaf changes status. `O3` stays **OPEN**. The note's confirmed
content for the `h = L` word family `R1` (disjoint from `R1reg`, O3
proper) is: the exact orthogonal variance identity for `x != a` with the
uniform bound `K/L < 2^18/L`, and Theorem LOC' with first-stage budget
`2^-20 L ln L` (up from `2^-27`). Lemma THIN is exact but, without a
valid Theorem PSK, it does not obstruct the token-thinning family. The
map's O3 entry is updated with a dated progress paragraph citing this
audit; history is preserved.

## 9. Failed approaches in this audit

- I tried to repair Theorem PSK by replacing the Gaussian tail with
  Chebyshev, with the binomial median bound, and with a Chernoff lower
  bound. Chebyshev and the median bound give the wrong direction
  (they upper-bound the tail, while the product step needs a lower
  bound); Chernoff does give a lower bound in the large-deviation
  regime, but the small-`mu` and near-`p = 1` regimes need a
  case-dependent sum-over-classes argument, which I could not complete
  within this packet. The theorem is therefore left unproved, not
  refuted.
- I tried to break KLREF' beyond `x = a` by exhaustive full expansion
  at `L <= 10` and at `R1`-scale instances with `m = 1` and `r = 1`;
  no mismatch was found.
- I checked whether Theorem LOC' could be pushed to `2^-19` at
  `L >= 40000` (it can, as the note remarks) but not to `2^-18`
  (`2K/2^18 + 2 ln 2/ln L > 1`).

## 10. Ledger

- **Question.** Independent audit of the unmerged `r1pass` packet for
  #506 milestone 2 at exactly `eps = 1/20`: Lemma KLREF' (exact
  orthogonal `Var_0(B_S)`), Theorem LOC' (`n1 <= 2^-20 L ln L`), Lemma
  THIN and Theorem PSK (token-thinning obstruction), the constants and
  scope, and consistency with the merged `r1fast` note and audit.
- **Result.** KLREF' PASS with repairs (identity correct for `x != a`,
  which holds on `R1`; missing hypothesis and two prose errors
  repaired); LOC' PASS (exact Fano re-derivation, same quantifiers);
  THIN PASS; **PSK FAIL** (Gaussian tail comparison not proved and
  false as a uniform bound; exact counterexample `Bin(1,1/100)` at
  `5 sigma`, tail `1/100`); `Q_r` shift repaired; `2^58` sentence needs
  `ln(C C_W/b) <= 117`. No leaf closes; O3 stays OPEN.
- **Epistemic class.** Independent audit: proof checking against named
  merged imports plus this audit's own exact finite verifier (46
  checks, integers/Fractions only). The PSK gap is an exact
  counterexample to an intermediate inequality, not a refutation of
  the theorem's conclusion. No Lean, no milestone completion.
- **Assumptions.** #506 scope lock, exactly `eps = 1/20`; imported
  audited statements at their scopes (`(I-P)`, `(I-NUP)`, `(I-X5)`,
  `(I-C3)`, `(I-FAST)`, `(I-REM)`, Lemma GAP); (S-FANO) as stated;
  `h = L`, `B = L` in the sketch sections.
- **Evidence.** This note; [verify_506_x10_r1_pass_audit.py](verify_506_x10_r1_pass_audit.py)
  (46 exact checks, all passing); source verifier re-run (35 checks
  pass); `verify_506_m2_gap_map.py` after the map edit;
  `python3 scripts/check-research-docs.py`; `git merge-tree` against
  `origin/optimal-noisy`.
- **Failed approaches.** Section 9.
- **Recommended next packet.** (a) Repair Theorem PSK: prove the
  binomial tail lower bounds and the sum-over-classes argument (or
  state it under an explicit tail hypothesis), then re-check the
  `2^58`/`C_W` constants; (b) `B > L` completeness for bounded
  branches; (c) the general-`u` tail of bounded `GROW`; (d) `X9'` on
  `R1reg \ W_R1` (O3 proper).
- **Branch and commit.** `research/506-s50-r1passaudit-20261213`,
  based on `origin/research/506-s50-r1pass-20261213` at `3776e135`
  with `origin/optimal-noisy` (`e20fe384`) merged in; commits signed
  (Otto Jung, GPG `-S`); pushed to origin (verified with
  `git ls-remote`); no merge into `main`; no GitHub post.


## 11. Repair record (2026-12-13, packet `506-s50-r1pskfix`)

This section records the repair of the §4 FAIL. History above is
preserved unchanged; the original Theorem PSK proof (Gaussian tail
comparison) remains withdrawn. The replacement is Theorem PSK* in
[x10-r1-pass-506.md](x10-r1-pass-506.md) §4.3, with exact verifier
[verify_506_x10_r1_psk_fix.py](verify_506_x10_r1_psk_fix.py)
(231 checks, integers/Fractions only). PSK* is a single-pair
argument conditional on the reads: the spike/max-competitor pair
difference is a sum of independent centred Bernoulli terms given
the reads, its tail is lower-bounded by the named Berry-Esseen
theorem (`C_BE <= 3/5`, stated as a standard fact in the note §1)
at standardized threshold `Theta <= 1/2`, giving pair failure
probability `2603227/12000000 > 1/8` under the explicit sub-range
hypotheses (H-N) `n >= 22224 L b^2` (single-pair gap/scale events
by Chebyshev from (I-VARDIFF), probability `>= 187/250`) and
(H-MU) `p n b_min L >= 216000*10^4` (revealed pair mean
`>= 10^4`), for the Horvitz-Thompson sketch with strict argmax
selection. The complementary regimes (small `n`, tiny revealed
mean, non-HT unbiased members, tie-favourable selection) are
marked open in the note; nothing claims more.

Disposition of the repairs:

- **R-P5 (2^58 sentence).** Withdrawn and recomputed. At the
  repaired constants the threshold is `L >= 2^64 C C_W/b` with
  `ln(C C_W/b) <= 60` (verifier [H]: `2^64 > K0*(3 + 448/10 + 60)
  + 216000`, `K0 = 170313062400000000`); `2^58` is insufficient
  (verifier [H]). The unscaled `L >= 2^64` coverage sentence is
  likewise withdrawn: coverage above is at the scaled threshold
  `2^64 C C_W/b` in the (H-N)/(H-MU) sub-range.
- **R-P6 (`Q_r` shift).** Already applied on this branch
  (`Q_r = {q : y_{q-x} = y_q = C}`, note §4.1); retained and
  used by PSK*.
- **R-P7 (`t <= 3` wording).** Corrected in PSK*: for
  `delta <= 1/8`, `t >= 3`, and `delta = 1/8` is the strongest
  instance of the uniform target.
- **R-P8 (constant truncation).** Superseded by exact constants:
  `(1-p)/p <= 52565760 n/(bL)`,
  `n >= b L^2/(11354204160000 C_W) - b L/52565760` (verifier [G]).
- **R-P9 (§5 obstruction sentence).** Qualified in the note §5
  (HT obstruction on the PSK* sub-range only).

Two further defects found during the repair (not in §4's list),
now fixed in the note: the original proof applied the mean gap
`g` to realized class sums (PSK* conditions on the reads and
controls the single realized pair gap, with the upper bound
`gap_J <= (10/3)g` from `pairsum_J <= 12`); and §4.1's partition
is now stated as the balanced bounded partition (sizes differ
by at most one), which Lemma GAP and the comparability ratio
require.

Verdict update: row 4 remains FAIL for the original PSK as
written; PSK* as restated is **proved on its stated sub-range**
(named Berry-Esseen standard fact; hypotheses (H-N)/(H-MU)
explicit). KLREF'/LOC'/THIN verdicts are unchanged. O3 stays
OPEN; `ASM-COND` remains conditional.

## 12. Independent re-audit record (2026-12-13, packet `506-s50-r1pskfixaudit`)

This section was appended by the independent re-audit of the
repair above, on branch `research/506-s50-r1pskfixaudit-20261213`
(base `f1d4162b`, `origin/optimal-noisy` merged in first).
History above is preserved unchanged, including the original
FAIL verdict in §4 and row 4. Full details:
[x10-r1-psk-fix-audit-506.md](x10-r1-psk-fix-audit-506.md) with
its exact verifier
[verify_506_x10_r1_psk_fix_audit.py](verify_506_x10_r1_psk_fix_audit.py)
(232855 checks).

Findings: the PSK* first part (single-pair conditioning,
Berry-Esseen step with `C_BE <= 3/5`, pair probability
`2603227/12000000 > 1/8`, work algebra) PASSes; the original
counterexample is excluded by (H-MU) and the `Theta <= 1/2`
range. R-P6, R-P7, R-P9 PASS as specified; R-P5/R-P8 PASS with
the repaired constants. The consequence paragraph at
`f1d4162b` had an algebraic slip (the `216000 C_W` term factored
as `216000 C C_W/b`, valid only if `b <= C`); the stated
`2^64 C C_W/b` threshold is salvaged by a corrected proof
using (H-N) at `N_A` (bound `b/C <= (625/926)(3 + ln L)`),
applied in the source note on the re-audit branch, together
with explicit stage-2-confinement / `N_A`-in-sub-range wording
(also in the gap-map O3 paragraph). Two further display defects
were repaired with no constant changes: the `E X_J` upper bound
now includes the anchor terms in `common` (`413/9000`), and
`Tbar` in §4.2 is a lower bound on a truth, not an identity
(the all-A reference value). Verdict update: row 4 remains
FAIL for the original PSK; PSK* (first part and, as repaired,
the consequence) is **proved on its stated sub-range** modulo
the named Berry-Esseen standard fact. KLREF'/LOC'/THIN
verdicts unchanged. O3 stays OPEN; `ASM-COND` remains
conditional.

## Repair record (2026-12-14, packet r1gapfix; earlier verdicts kept above)

- **Earlier verdicts (unchanged):** the notes here flag that the `Lemma GAP`
  margin `g` and the `(10/3) g` upper gap depend on `pairsum` bounds; the
  upper gap uses the valid `pairsum_J <= 12`.
- **Follow-up:** the margin `g = (3/5)/b_max` is proved for every `b` and
  every `x` in [x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) (Lemma GAP-R);
  the merged proof's invalid `/b_J` step is not needed. PSK*'s gap input is
  restored on its stated sub-range.
- **Branch/commit:** `research/506-s50-r1gapfix-20261214`.
