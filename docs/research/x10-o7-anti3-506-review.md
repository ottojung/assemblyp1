# X10 O7 anti3 audit: the range `[4,464]` and the `465` dip reproduce exactly; E1's two exponents are the wrong tails and are restated

Status: **independent audit; PASS with repairs R-O7A3-1--R-O7A3-5,
2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7anti3audit-20261217`, based on
`origin/research/506-s50-o7anti3-20261217` at `9455a2c5` with
`origin/optimal-noisy` merged in (already contained). It audits
[x10-o7-anti3-506.md](x10-o7-anti3-506.md) (packet verifier
[verify_506_x10_o7_anti3.py](verify_506_x10_o7_anti3.py), `140` exact
checks) at the scale of its own claims. It does **not** settle `(6.1*)`,
does not prove Lemma W, does not close O7 (O7 stays **OPEN**, E27 keeps its
label), proves no general lower bound and claims no milestone completion.
Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); the
two-run pair and `(6.1*)` in [x10-o7-joint-506.md](x10-o7-joint-506.md)
(audited in [x10-o7-joint-506-review.md](x10-o7-joint-506-review.md)) and
[x10-o7-anti-506.md](x10-o7-anti-506.md) (audited in
[x10-o7-anti-506-review.md](x10-o7-anti-506-review.md), repairs
R-A1--R-A5 and R-V1--R-V4 in force) and
[x10-o7-anti2-506.md](x10-o7-anti2-506.md) (audited in
[x10-o7-anti2-506-review.md](x10-o7-anti2-506-review.md), repairs
R-O7A2-1--R-O7A2-9 in force); the box normal form LLT-1 and the Hellinger
criterion LLT-2 in [lemmaw-llt-506.md](lemmaw-llt-506.md); the envelope
(JC) in [lemmaw-chern-506.md](lemmaw-chern-506.md); `(H-cov)` and M5 in
[lemmaw-multi-506.md](lemmaw-multi-506.md); the saddle and `(6.1*)` in
[lemmaw-saddle-506.md](lemmaw-saddle-506.md); the ternary support in
[x10-o7-joint-506.md](x10-o7-joint-506.md); `B_L`, `n_L` in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

Companion verifier of this audit:
[verify_506_x10_o7_anti3_audit.py](verify_506_x10_o7_anti3_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
any other 506 verifier; `OK (11049 exact checks)` in 158 s, peak RSS
16 MB; `--long` adds the exact Chernoff pins at
`L = 466, 600`).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<item 1 **PASS with repairs** (R-O7A3-1: `E_g` and `E_S` as displayed are not the Chernoff exponents of the tails the witness needs - the note has `M_g(+u) e^{-u phi_g}` (upper-tail `g`, wrong phi sign) and `M_S(-u) e^{+u phi_S}` (lower-tail `S`, wrong phi sign); the correct forms are `E_g = sup[u t - log(M_g(-u) e^{u phi_g})]` and `E_S = sup[u t - log(M_S(u) e^{-u phi_S})]`; the corrected forms are exact at `L = 4,10,25,100` and (with `--long`) at `466,600`, and the `[C]` decisions are unchanged); item 2 **PASS with repairs** (the Bernstein half is correct with the audited centred range `(60/59) eta`; the Taylor half is numerically correct at `L = 4` for both truths, but the third-derivative bound `m3 e^{u b}` is asserted without proof and the `O(.)` constant is not explicit; R-O7A3-2: the squeeze gives `Ber <= E <= Gauss + O(.)`, so "the exact Chernoff exponent is bounded above by the Bernstein exponent" is the wrong direction, and the `L = 465` failure is true but proved by a tangent argument in the audit verifier, not by the Bernstein squeeze; the exact-variance Bernstein certificate holds again on `[466,600]`, so "fails beyond the range" is inaccurate); item 3 **PASS with repairs** (the sandwich is correct and cannot refute `(6.1)`; R-O7A3-3: the first inequality needs `w* = argmax ell` - the proof uses it - and the "second term is 0 at the `7/8` quantile" needs `t + 2 eta` above the `S`-support, not just `A <= eta`; checked exactly at `L = 4`); item 4 **PASS** (Lemma E5 is correct: the middle-block entry depends only on the cyclic separation; verified by brute force at `L = 4, 5` and by the independent DP at `L = 4..8`; R-O7A3-4 corrects Section 4's "constancy of `c_s` is verified finite, not proved", which contradicted E5); item 5 **PASS** (the sweep `L = 4..600` is independently reproduced: envelope failures exactly `(420,421),(464,466),(508,511),(552,555)`, variance range `[4,464]` with `465` the only failure and recovery at `466`, the split certificate the same range; `(H-cov)` for `M_g` at `L = 4..8` and `M_S` at `L = 4..6` reproduced by an independent 2-D DP with all `LDL^T` pivots positive, the middle block `d - c >= 1/(24L)` at `L = 4..8`, the diagonal consistency at `L = 4..8`; the `n = 1` joint box sup `931/12500` reproduced, also restricted to the band); item 6 **PASS with repairs** (the four failure reports are real as stated after R-O7A3-5: Corollary S4 and M3 are quoted with their `L >= 10^5` scope; the polynomial-recursion route is reported as open, not as an impossibility); item 7 **PASS** (O7 stays OPEN, E27 keeps its label, `(6.1*)` outside the range, `(H-cov)` in general and `(6.1)` in general stay open, no leaf upgraded, no claim removed by an earlier audit reintroduced); item 8 **PASS with repairs** (the packet verifier reruns `OK (140 exact checks)` in 2m04s; it is not vacuous - real mutations of `K_L`, the profile count and the sign of `f` are killed - but the `465` check only tests the Bernstein failure and does not test the exact Chernoff failure, the envelope interval list is pinned only in its first four entries, `[E]` checks the single-coordinate sup but not the joint box sup, and `[B]` is insensitive to the `(40/59)` constant because that term is negligible there)>>.

| # | Claim | Verdict |
|---|---|---|
| 1 | Theorem E1 (exact Chernoff reduction, MGF, certification) | **PASS with repairs** (R-O7A3-1) |
| 2 | Theorem E2 (squeeze Bernstein `<=` exact `<=` Gauss `+ O`) and the conclusion drawn | **PASS with repairs** (R-O7A3-2) |
| 3 | Theorem E3 (band sandwich, no refutation) | **PASS with repairs** (R-O7A3-3) |
| 4 | Lemma E5 (translation invariance) | **PASS** (R-O7A3-4 elsewhere) |
| 5 | Finite exact claims: `[4,464]`, `465`, `[C]` pins, `(H-cov)` | **PASS** |
| 6 | The four listed failed approaches | **PASS with repairs** (R-O7A3-5) |
| 7 | Scope, labels, consistency with merged notes | **PASS** |
| 8 | The packet verifier | **PASS with repairs** |

The note has no verdict table of its own (it is a research note); the rows
checked are the `[C]` table of Section 2 and the bullet lists of Sections 3
and 4.

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 and E27 entries of
the gap map, the target note and its verifier, the earlier `x10-o7-*` notes
and reviews it cites (with their repairs in force), and the audited imports
it uses: (JLLT) LLT-1--3 of [lemmaw-llt-506.md](lemmaw-llt-506.md), (JC) of
[lemmaw-chern-506.md](lemmaw-chern-506.md), (JMU) of
[lemmaw-mu-506.md](lemmaw-mu-506.md), (JMULTI) of
[lemmaw-multi-506.md](lemmaw-multi-506.md), (JSAD) of
[lemmaw-saddle-506.md](lemmaw-saddle-506.md), (JANTI) of
[x10-o7-anti-506.md](x10-o7-anti-506.md), (JA2) of
[x10-o7-anti2-506.md](x10-o7-anti2-506.md), (JJOINT) of
[x10-o7-joint-506.md](x10-o7-joint-506.md), (JNEAR) of
[lemmaw-near-506.md](lemmaw-near-506.md).

I re-derived every theorem by hand and wrote an independent exact verifier
with a different internal route from the packet: the moments are integer
sums of the binomial-form polynomial over `k > K_L` (no closed `e_L`
recurrence), the sweep is my own `O(L)` convolution, the joint second
moment is a two-dimensional polynomial DP over read positions (the packet
uses a closed product form), the covariance matrices are assembled from it,
the `(H-cov)` test is an exact `LDL^T`, `(H-cov)` at `L = 4, 5` is also
checked against a brute force over all `4^L` reads, the band sandwich is
exhaustive over band corners at `L = 4`, and the `L = 465` failure is a
tangent argument with exact rational brackets rather than a numerical
optimisation.

## 2. Item 1: Theorem E1 (PASS with repairs, R-O7A3-1)

**What is right.** The per-read MGF is `M_x(u) = sum_k P_x(k) e^{u f(k)}`
(finite sum), and Markov's inequality is stated correctly: for `u >= 0`,
`Pr_x[A >= ell] <= exp(-n[u ell - log M_x(u)])`, `A = (1/n) sum_i f(k_i)`.
The concavity of a supremum of affine functions and `M` log-convex are
correct.

**What is wrong.** The witness `ell = phi_g - t_g = phi_S + t_S` needs an
upper bound on `Pr_g[A < ell]` (the lower tail of the complement, `M_g(-u)`)
and on `Pr_S[A >= ell]` (the upper tail, `M_S(+u)`). The note defines

```
E_g(t) = sup [ u t - log( M_g( u) e^{-u phi_g} ) ] ,
E_S(t) = sup [ u t - log( M_S(-u) e^{ u phi_S} ) ] ,
```

i.e. `M_g` with the *upper*-tail argument and the opposite `phi_g` sign, and
`M_S` with the *lower*-tail argument and the opposite `phi_S` sign. Neither
is the exponent of the event it is paired with. The correct exponents are

```
E_g(t) = sup [ u t - log( M_g(-u) e^{ u phi_g} ) ] ,   Pr_g[A < ell] <= e^{-n E_g(t_g)} ,
E_S(t) = sup [ u t - log( M_S( u) e^{-u phi_S} ) ] ,   Pr_S[A >= ell] <= e^{-n E_S(t_S)} .
```

The error is not cosmetic: the note's `E_S` is the lower-tail expression
`u t - log M_S(-u) - u phi_S`; if it certified its tail, `n E_S >= ln 8`
would give `Pr_S[A >= ell] >= 7/8`, whereas the ordinary upper-tail Markov
bound at the note's own tilt `u = 50/95783`, `L = 100`, already gives
`Pr_S[A >= ell] <= e^{-21/10} < 1/8` exactly (both sides checked with exact
rational brackets in the audit verifier, block [C]). So the displayed
`E_S` cannot be an exponent for the event that `(7/8,1/8)` needs. The same
computation with the corrected exponents certifies the witness at the
tested lengths.

**Repair and re-verification.** R-O7A3-1 restates E1 with the corrected
exponents (the note's Section 9). The audit verifier certifies the corrected
rational Chernoff inequality exactly at `L = 4, 10, 25, 100`
(`OK`), and at `L = 466, 600` with `--long`; the `[C]` table's decisions
(holds at `4,10,25,100,466,600`, fails at `465`) are unchanged by the
repair. The displayed tilt column remains a float search rounded to a
rational; the decisions are exact.

## 3. Item 2: Theorem E2 (PASS with repairs, R-O7A3-2)

**The Bernstein half.** `log(M_x(u) e^{-u phi_x}) <= u^2 v_x/(2(1-c/3))`,
`c = (60/59) u`, is exactly Bernstein's inequality for `X = f - phi_x`
with `|X|` range at most `(60/59)` (the exact centred range of `F/eta` is
`60/59`, (JC) CHERN-1 repaired R-CH-1) and `Var = v_x`, in the form
`log E e^{sX} <= s^2 v/(2(1-sD/3))` for `sD < 3`. Correct.

**The Taylor half.**
`log(M_x(u) e^{-u phi_x}) >= u^2 v_x/2 - (u^3/6) m3_x e^{u b}` with
`b = max_k |f(k)-phi_x|`: this is Lagrange's remainder
`log M(u) = u phi + u^2 v/2 + u^3/6 (log M)'''(xi)` together with the
asserted bound `|(log M)'''(xi)| <= m3 e^{xi b}`. The bound is plausible but
**not proved in the note**, and it is not the elementary third-moment bound
of the tilted law (the tilted third cumulant is `E_xi[(f - m_xi)^3]`, whose
centre `m_xi` is not the centre of `E|f - phi|^3`; an extra factor is
needed in general). The inequality itself holds numerically at `L = 4` for
both truths on a grid of `u` (checked here, `u <= 1`), so it is not
refuted, but it is a conjecture as proved.

**The `O(.)` constant.** It is **not explicit**: the statement
`E_x(t) <= t^2/(2 v_x) + O(t^3 m3_x e^{u* b}/v_x^3)` carries no constant,
so it cannot be used to certify any specific numerical inequality, and in
particular not the failure at `L = 465`.

**The conclusion drawn.** The note writes "the exact Chernoff exponent is
bounded above by the Bernstein exponent", but E2 gives `Ber_x <= E_x` -
the Bernstein exponent is a *lower* bound. The `L = 465` failure is
nevertheless true: the audit verifier proves, for `w = argmax Delta` and
truth `g`, that `E(u) = u t - log(M(-u) e^{u phi}) < 21/(10 n_L)` for every
`u >= 0`, by the exact tangent argument `E(0) = 0`, `E'(0) = t`,
`E'(u) = t + M'(-u)/M(-u) - phi` decreasing: `E(u) <= u t < 21/(10n_L)` on
`[0,1e-8]`; exact rational brackets give `E(u) < 21/(10n_L)` at
`u = 1e-8` and `1e-7` and `E'(1e-7) < 0`, so `E` is below `21/(10n_L)`
everywhere. (Numerically `sup_u E ~ 1.6*10^{-16}` against
`21/(10n_L) ~ 7.1*10^{-16}`.)

**The range statement.** "The Bernstein exponent fails beyond the range"
is inaccurate: the exact-variance Bernstein certificate holds again on
`[466,600]` (Theorem E4). What E2 does give at large `L` is that the exact
exponent is at most the Gaussian exponent plus an error, and `M3`
(`L >= 10^5`) makes `n_L x_L^2` decay exponentially, so the exact Chernoff
certificate cannot extend the range qualitatively there; that asymptotic
reading is correct, the finite `465` statement is not proved by it.

**Repair.** R-O7A3-2 fixes the direction, narrows the "fails beyond the
range" sentence, marks the `O(.)` constant as non-explicit, quotes `M3` at
`L >= 10^5`, and moves the `465` proof to the audit verifier.

## 4. Item 3: Theorem E3 (PASS with repairs, R-O7A3-3)

**The sandwich.** `Gap(ell) <= Pr_g[A(w*) >= ell_{w*}] -
Pr_S[A(w*) >= ell_{w*} + 2 eta_L]` holds for `w*` with
`ell_{w*} = max_w ell_w`: `O(ell) subset {A(w*) >= ell_{w*}}` and
`{A(w*) >= ell_{w*} + 2 eta_L} subset O(ell)` because
`A(w) >= A(w*) - 2 eta_L` pointwise (JC). The second inequality is the
right side at `t = ell_{w*}`. The proof is correct for that `w*`.

**The "every coordinate" form.** The statement says "for every coordinate
`w*`", but the inclusion `{A(w*) >= ell_{w*} + 2 eta_L} subset O(ell)`
needs `ell_{w*}` maximal (if `ell_{w'} > ell_{w*}`, `A(w*) >= ell_{w*}+2eta`
does not force `A(w') >= ell_{w'}`). The audit verifier checks the sandwich
at every band corner at `L = 4, n = 1` for `w* = argmax ell` (it holds),
and finds no counterexample for the other coordinates either - but the
statement as written is not what is proved, so it is narrowed.

**The "second term is then 0" parenthetical.** At `t = q_g` (the `7/8`
quantile under `g`) the second term is `Pr_S[A(w*) >= q_g + 2 eta_L]`; it
vanishes if `q_g + 2 eta_L` exceeds the `S`-support. `A <= eta_L` alone
does not give that (it only gives `q_g + 2eta_L > eta_L` if `q_g > -eta_L`,
and `q_g = -eta_L` is not excluded). At `L = 4` it was checked exactly
(`q_g = -1`, largest atom under `S` is `1/59`). The conclusion "cannot
refute `(6.1)`" is correct: the right side is at least `7/8 > 1/2`.

## 5. Item 4: Lemma E5 (PASS)

For `w_a = A^a C A^{L-1-a}`, `k(Y,w_a) = D + t_a` with
`t_i = 1, -1, 0` for `Y_i = A, C`, other (J1), and given a start window `v`
the `t_i` are independent with laws depending only on `v_i in {A, C}`.
Hence the joint law of `(D, t_a, t_{a'})` depends on `a - s0`, `a' - s0`;
averaging over `s0` uniform leaves only `a' - a` (mod `h`), and the
profile is a special case. This is correct, and it is what makes the
middle-block entry a function `c_s` of the separation.

**Independent check.** Brute force over all `4^L` reads at `L = 4, 5` (both
truths): every middle-middle entry agrees within its separation class. The
DP route repeats it at `L = 4..8` in block [D].

**R-O7A3-4.** Section 4 said "the constancy of `c_s` is verified finite and
open in general", contradicting E5. What is verified finite (and open in
general) is the positivity of the full block, i.e. of the DFT
`c_0 + sum_s c_s cos(2 pi j s/L)`, and the coupling to the four extreme
coordinates. Corrected in the note.

## 6. Item 5: The finite exact claims (PASS)

All reproduced independently with my own code.

**The sweep (Theorem E4), `L = 4..600`, `n = n_L`, `B = B_L`.** My exact
sweep (block [B]) gives: envelope failures exactly
`(420,421)`, `(464,466)`, `(508,511)`, `(552,555)` and no others; the
exact-variance certificate holds on `[4,464]`, fails only at `465`, and
holds again on `[466,600]`; the optimised two-tail split has the same
range (`465` only). The first failure is `420`, and `419` holds. This
reproduces (JA2) Theorem D1 and its audit exactly (the earlier note and
review had the same intervals).

**The `[C]` pins.** With the note's displayed `E_x` the exact rational
checks hold at `L = 4,10,25,100` (my own `e^x` brackets: degree-`N` Taylor
with Lagrange remainder, `N` chosen by `|x|`) and are reproduced at
`466,600` by the packet verifier. With the corrected exponents (R-O7A3-1)
my verifier certifies them exactly at `L = 4,10,25,100` and, with
`--long`, at `466,600`. The `465` failure is proved for every tilt
(Section 3 above). The row's "fails for every tilt" is therefore true, for
both the displayed and the corrected forms.

**`(H-cov)`.** Block [D] with the independent DP: `M_g/eta_L^2 - I/(24L)`
positive definite (all `LDL^T` pivots positive) at `L = 4..8`
(`--long` to `9`), `M_S` at `L = 4..6` (`--long` to `7`); at `L = 4, 5`
this agrees with a brute force over all `4^L` reads. The middle block
`d - c >= 1/(24L)` holds at `L = 4..8` (e.g. `d - c = 0.036699` against
`1/96 = 0.010417` at `L = 4`). The assembled diagonal equals the exact
per-window variance at `L = 4..8`.

**The `n = 1` table.** Block [E] reproduces the joint box sup
`931/12500`, the band-restricted sup `931/12500` and the best
single-coordinate sup `931/12500` at `L = 4`, exactly.

**What is not reproduced.** The exact pins at `466,600` are in the
`--long` branch of my verifier. The packet's `--long` run was also rerun:
`OK (156 exact checks)` in 6m19s, so the sweep to `L = 1000` and the
extended `(H-cov)` ranges hold.

## 7. Item 6: The failed approaches (PASS with repairs, R-O7A3-5)

- *Product-of-marginals coupling.* Real: (JJOINT) Theorem J2 proves the
  obstruction for `Q_x`, the product of the marginals, and R-J2 explicitly
  excludes "any product law"; the note says "product of marginals". Correct.
- *Hellinger/TV certificate.* Real: (JSAD) Corollary S4 closes it - but S4
  is stated for `L >= 10^5` (R-A5 of the anti audit), and the note quoted it
  without the scope. R-O7A3-5 adds it.
- *Middle-block eigenvalue as `(H-cov)`.* Real: `d - c >= 1/(24L)` is
  necessary (the difference vector gives exactly `d - c` as a Rayleigh
  quotient), not sufficient. The sentence about `c_s` is corrected
  (R-O7A3-4).
- *Polynomial exact recursion.* Real as a report: the per-read support is
  `3^L` (J1) and no factorisation is exhibited; the note says "no
  polynomial-in-`L` recursion is known, and none is claimed. Open." - not
  overstated as an impossibility.

## 8. Item 7: Scope (PASS)

- `(6.1*)` outside the certified range: open (Status, Section 5, ledger).
- `(H-cov)` in general and `(6.1)` in general: open.
- O7 stays **OPEN**; E27 keeps its label (the gap map's E27 entry is
  unchanged, `[OPEN]`); no leaf is upgraded; no milestone completion is
  claimed.
- No claim removed by an earlier audit is reintroduced: `LLT-1(ii)` is
  cited "at its scope", `e^{21/10} > 8` is used in the right direction,
  the product law is `Q_x` only, the Hellinger product form is not used
  (the note does not restate `H_n^2`), and `Gap >= 3/4 => (6.1)` is not
  used. The `S4`/`M3` scopes are the only omissions (R-O7A3-5).
- No merged theorem is contradicted.

## 9. Item 8: The packet verifier (PASS with repairs)

Rerun: `python3 docs/research/verify_506_x10_o7_anti3.py` gives
`OK (140 exact checks)` in 2m04s (default) and `OK (156 exact checks)` in
6m19s with `--long`. It is
not vacuous: mutating `K_L` to `L//25+1`, the `13` profile count at `A^L`
under `g`, and the sign of `f` each kill a pinned check.

Observed weaknesses (documented, not all repaired):

- the `465` check `check(not var_ok(465), 'Bernstein fails at 465 (hence
  exact Chernoff fails: upper bound)')` tests only the Bernstein failure;
  the parenthetical is the wrong direction (R-O7A3-2) and the exact
  Chernoff failure is not tested (the audit verifier proves it);
- `[B]` pins `intervals(fe)[:4]` only: a fifth envelope interval would not
  be caught (my sweep finds none up to `600`); the box sides are not
  checked; the `(40/59)` term is negligible at the tested `L`, so a
  mutation of it survives;
- `[E]` checks the single-coordinate sup `931/12500` but not the joint box
  sup it mentions in the comment and in the note's Section 7; the sandwich
  check `sup >= 1/2` is weak;
- `[D]` caches the middle-block entries by separation (so it uses E5
  rather than testing it);
- mutations that survive: the `n` formula `B+3 -> B+2` (a slack bound), the
  `(40/59)` constant, and the `exp` bracket with 8 terms (the brackets are
  over-accurate; not a defect).

## 10. Repairs applied

In [x10-o7-anti3-506.md](x10-o7-anti3-506.md) (Section 9 records them):

- **R-O7A3-1** (E1): corrected exponents and certification, corrected
  `[C]` certificate display, corrected optimal-tilt equations.
- **R-O7A3-2** (E2 and its conclusion, Section 3): direction of the
  squeeze, non-explicit `O(.)` constant, `465` proved elsewhere, `[466,600]`
  recovery, `M3` scope.
- **R-O7A3-3** (E3): `w* = argmax ell`; the vanishing of the second term
  conditioned on the `S`-support.
- **R-O7A3-4** (Section 4, ledger): the `c_s` sentence after E5.
- **R-O7A3-5** (Section 5, ledger): `S4` and `M3` at `L >= 10^5`.

No O7 status, label or imported theorem changed. O7 stays **OPEN**; E27
keeps its label.

## 11. Ledger

**Question.** Does the `o7anti3` packet's note hold at its stated scope:
E1's exact Chernoff reduction, E2's squeeze, E3's band sandwich, E5's
translation invariance, the finite range `[4,464]` with the single failing
length `465` up to `L = 600`, the `[C]` pins, `(H-cov)` at `M_g` `L = 4..8`
and `M_S` `L = 4..6`, the failed-approach ledger, the scope claims, and a
verifier that tests them?

**Result.** Yes with the repairs above. The range, the failure intervals,
the recovery at `466`, the split range, `(H-cov)` (both matrices, by an
independent DP and by brute force), the middle block, the `n = 1` box
sup and the `465` failure are all reproduced exactly by an independent
method. E2's two inequalities are correct in substance (Bernstein exactly,
Taylor numerically at `L = 4` with an unproved remainder bound and no
explicit constant), E3 and E5 are correct with the stated restrictions,
and E1's two exponents are the wrong tails and are restated. `(6.1*)`
outside the range, `(H-cov)` in general and `(6.1)` in general remain
open; O7 remains OPEN; E27 keeps its label.

**Epistemic class.** Independent audit of a research note: exact finite
recomputations plus re-derived proofs. The audit promotes no label of the
target.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run
pair `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`; `B_L`, `n_L` of
(JNEAR); `C0 >= 1`; the audited imports at their scopes; `(H-cov)` only
where stated.

**Evidence.** [verify_506_x10_o7_anti3_audit.py](verify_506_x10_o7_anti3_audit.py)
(`OK (11049 exact checks)`, 158 s, 16 MB, no shared code), the packet
verifier rerun, and the mutation runs of Section 9.

**Failed approaches.** None of the audit's own computations failed; the
first versions of the audit verifier had a factor-`4` error in the
Bernstein exponent (`n x^2` instead of `n t^2`, `t = x/2`) and a
`59**(negative)` integer-to-float slip, both caught by comparing with the
audited pins before the final run. The packet's `465` check does not test
its claim; its `[B]` interval pin is partial.

**Recommended next packet.** As the note's: a non-Chernoff joint
lower-orthant comparison in the band (a multivariate Edgeworth/LLT with
explicit error, or a proof that `sup Gap < 1/2`), and `(H-cov)` in general
via the middle-block DFT and the extreme-coordinate coupling.

**Branch and commit.** `research/506-s50-o7anti3audit-20261217`, based on
`origin/research/506-s50-o7anti3-20261217` at `9455a2c5` with
`origin/optimal-noisy` merged; this review, the audit verifier, the note
repairs and the O7 gap-map AUDIT-STATUS are committed there (signed). Not
merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7A3-1--R-O7A3-5 applied to the note; O7 remains OPEN)
