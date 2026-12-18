# X10 O7 anti6 audit: the four-coordinate orthant bound and the `L = 465` refutation of `(6.1)` reproduce exactly; `sup Gap >= 1/2` is certified; verifier coverage and five scope/constant displays are repaired

Status: **independent audit; PASS with repairs R-O7A6-1--R-O7A6-6,
2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7anti6audit-20261218`, based on
`origin/research/506-s50-o7anti6-20261218` at `779e302b` with
`origin/optimal-noisy` merged in. It audits
[x10-o7-anti6-506.md](x10-o7-anti6-506.md) (packet verifier
[verify_506_x10_o7_anti6.py](verify_506_x10_o7_anti6.py), `138` exact
checks) at the scale of its own claims. It does **not** settle `(6.1)` for
other `L`, does not prove Lemma W, does not close O7 (O7 stays **OPEN**,
E27 keeps its label), proves no general lower bound and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); the box
normal form LLT-1, the Hellinger criterion LLT-2 and the per-read law LLT-3
in [lemmaw-llt-506.md](lemmaw-llt-506.md); the coefficient saddle and
`(6.1*)` in [lemmaw-saddle-506.md](lemmaw-saddle-506.md); the exact support
J1 and the product-law obstruction J2 in
[x10-o7-joint-506.md](x10-o7-joint-506.md); the band reduction A3 and the
marginal obstruction A4 in [x10-o7-anti-506.md](x10-o7-anti-506.md);
`(H-cov)` and M1--M5 in [lemmaw-multi-506.md](lemmaw-multi-506.md);
`B_L`, `n_L` in [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

Companion verifier of this audit:
[verify_506_x10_o7_anti6_audit.py](verify_506_x10_o7_anti6_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
with any other 506 verifier; `OK (159 exact checks)`, 244 s and 367 s on two runs, peak
RSS 192 MB; `--no-sweep` skips the `L = 4..600` sweep).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<item 1 **PASS with repairs** (Theorem A and Lemmas 4.1-4.2 re-derived line by line: the marginal bound, the reverse Berry-Esseen direction, Slepian for rho_S >= 0 and the union bound are correct; R-O7A6-1: the smoothing boundary term is 0.0055228... at w_1 and 0.006210... at w_3, not <= 0.00523 - display corrected, totals unaffected; R-O7A6-2: det Sigma > 0 is not checked by the packet verifier although §2 says it is - true exactly for all four pairs, checked in the audit); item 2 **PASS with repairs** (Theorem B reproduced independently by exact rational arithmetic: sup Gap >= 0.507530767121 > 1/2 at z = (-43/125, 181/500) with the other coordinates at -eta_L, which resolves (6.1*) as stated on the >= 1/2 side - the question is a disjunction and the certificate proves its first alternative, not a weaker form; the u = 2 bound 0.02216 < 1/4 and the u = 1 bound < 0 are correctly reported as non-exclusions); item 3 **PASS with repairs** (my own exact sweep over L = 4..600 reproduces [4,464], the single failure at 465 and [466,600], so the range claims are right; R-O7A6-3: the sentence "every merged note states it open outside [4,464]" is inaccurate for (6.1) at [466,600], where the sweep certifies it - only L > 600 is open; no merged theorem is contradicted: LLT-1 and saddle §5 use (6.1) only conditionally, and the positive ranges asserted are [4,80], [4,419], [4,464] and [466,600], none at 465); item 4 **PASS** (the L = 4 brute force over all 4^4 reads and all start windows reproduces the profiles and the joint second moment of the production function); item 5 **PASS with repairs** (the failed approaches are real, with R-O7A6-6 narrowing the Hellinger scope to L >= 10^5; the recommendation is sound: a uniform-in-L four-coordinate bound needs uniform brackets for d_i, s_i and E_i, a replacement pair family needs a uniform (7/8,1/8) witness or orthant bound, and the full 467-coordinate route needs the Toeplitz DFT and (H-cov)); item 6 **PASS** (O7 stays OPEN, E27 keeps its label, Lemma W untouched, no leaf upgraded, no claim removed by an earlier audit reintroduced); item 7 **PASS with repairs** (the packet verifier reruns OK (138 exact checks) in 177 s at 21 MB and is substantive, but R-O7A6-4: five of its ten "mutations" are already false unmutated, and R-O7A6-5: its L = 4 brute force validates a parallel joint_moment_at, not the production joint_moment, and it pins only the lower bracket end of d_i); independent audit verifier OK (159 exact checks), no shared code, under 7 minutes, 192 MB.>>

| # | Claim | Verdict |
|---|---|---|
| 1 | Theorem A and Lemmas 4.1--4.2, every constant | **PASS with repairs** (R-O7A6-1, R-O7A6-2) |
| 2 | Theorem B: `sup Gap >= 1/2`, `(6.1*)` at `465`, weaker pairs | **PASS** |
| 3 | Range claims `[4,464]`, `465`, `[466,600]` and their meaning | **PASS with repairs** (R-O7A6-3) |
| 4 | `L = 4` brute force (profiles and moments) | **PASS** |
| 5 | Failed approaches and recommended next packet | **PASS with repairs** (R-O7A6-6) |
| 6 | Scope, O7/E27, no reintroduced claim, no contradicted theorem | **PASS** |
| 7 | The packet verifier: rerun, strength, mutations | **PASS with repairs** (R-O7A6-4, R-O7A6-5) |

The note has no verdict table of its own (it is a research note); the rows
checked are its displayed tables (Section 3), its theorem statements
(Sections 0, 4, 5) and its block list (Section 7).

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 and E27 entries of
the gap map, the target note and its verifier, and the earlier `x10-o7-*`
notes and reviews it cites, with their repairs in force
(R-O7A5-1--6, R-O7A2-1--9, R-O7A3-1--5, R-J1--J4, R-A1--A5, R-V1--V4), and
the audited imports: LLT-1--3 of [lemmaw-llt-506.md](lemmaw-llt-506.md),
(JC) of [lemmaw-chern-506.md](lemmaw-chern-506.md), (JMU) of
[lemmaw-mu-506.md](lemmaw-mu-506.md), `(H-cov)` and M1--M5 of
[lemmaw-multi-506.md](lemmaw-multi-506.md), (JSAD) of
[lemmaw-saddle-506.md](lemmaw-saddle-506.md), (JANTI) of
[x10-o7-anti-506.md](x10-o7-anti-506.md), (JA2) of
[x10-o7-anti2-506.md](x10-o7-anti2-506.md), (JA3) of
[x10-o7-anti3-506.md](x10-o7-anti3-506.md), (JA4)/(JA5) of
[x10-o7-anti4-506.md](x10-o7-anti4-506.md) /
[x10-o7-anti5-506.md](x10-o7-anti5-506.md) as reviewed in
[x10-o7-anti5-506-review.md](x10-o7-anti5-506-review.md), and (JNEAR) of
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2.

I re-derived every theorem by hand and wrote an independent exact verifier
with a different internal route from the packet: the per-read atoms are
integer tail sums over the exact binomial coefficients of
`(19+x)^{L-d}(1+59x)^d` (the packet uses its own `a_coeff`/`power_moment`
series), the profiles are direct start-window scans, the joint second
moments use my own class decomposition validated by brute force at `L = 4`,
the square roots and `Phi` brackets are my own alternating-series code with a
15-digit pi bracket (the packet uses 6- and 7-digit pi brackets, so its
certified values are slightly weaker), and the `L = 4..600` sweep is my own
exact-variance certificate evaluation. No line of the packet verifier is
imported or copied.

## 2. Item 1: Theorem A and Lemmas 4.1--4.2 (PASS with repairs)

**Lemma 4.1 (re-derived).** With `Z_i = sqrt(n)(A_i - mu_{S,i})/sigma_{S,i}`,
under `g` the vector `Z` has mean `d_i = sqrt(n) Delta_i/sigma_{S,i}` and
standard deviation `s_i = sigma_{g,i}/sigma_{S,i}`; under `S` it has mean
`0` and correlation `rho_S`. If `Pr_g[Z >= z] >= c` then:

- `Pr_g[Z_1 >= z_1] >= c`, and the reverse Berry-Esseen bound (applied to
  `-Z`, whose summands have the same moments) gives
  `Pr_g[Z_1 >= z_1] <= Phi((d_1-z_1)/s_1) + E`; the Gaussian marginal
  inequality `Phi_2,g(z) <= Phi((d_1-z_1)/s_1)` is exact monotonicity. Hence
  `Phi((d_i-z_i)/s_i) >= c - E >= Phi(q)`, i.e. `z_i <= d_i - q s_i`.
- Under `S`, `Pr_S[Z >= z] = Phi_2,S(z) >= Phi(-z_1)Phi(-z_2)` for
  `rho_S >= 0` (positive quadrant dependence of the bivariate normal), then
  monotonicity gives `>= Phi(q s_1 - d_1)Phi(q s_2 - d_2)`, and the forward
  Berry-Esseen bound gives `Pr_S[Z >= z] >= Phi_2,S(z) - E`.

The proof is correct. It uses the reverse direction of the two-dimensional
Berry-Esseen bound, which is legitimate because the theorem is stated for
every iid centred family, including `-X_i`; the note does not spell this out
but the argument is valid. The bivariate comparison
`|Phi_2(a,b;rho) - Phi(a)Phi(b)| <= |rho|/5` for `|rho| <= 1/2` follows from
the mixed derivative being the density, at most `1/(2 pi) < 1/5`.

**Lemma 4.2.** `Pr[E_1 cap E_2] = Pr[E_1] + Pr[E_2] - Pr[E_1 cup E_2]
>= Pr[E_1] + Pr[E_2] - 1`. Correct.

**Proof of Theorem A.** From `Pr_g[all] >= 7/8`, both pair events have
`g`-probability `>= 7/8`; Lemma 4.1 gives
`Pr_S[w_1,w_2] >= 0.234524...` and `Pr_S[w_3,w_4] >= 0.968358...`; the union
bound gives `Pr_S[all] >= 0.202882... > 1/8`. With Lemma 2.1 of anti4
(box = lower-orthant witness, re-checked correct in the anti5 review) this
refutes `(6.1)` at the pair. Correct.

**The constants.** Independently recomputed: the profiles of all eight
window/truth types, `a_d` and `m_d` (`d = 0..4`), `x = 3.93941263693...e-9`,
`y = 8.93806122899e-7`, the four variances, the four covariances, the
correlation brackets, the four `d_i` brackets (both ends truncating to the
displayed values) and `s_g in [0.9999, 1.0001]`. My `E_12` and `E_34`
truncate to exactly `0.005522839275` and `0.006210578931`.

**R-O7A6-1.** Section 3 says the boundary term is
`3 eps (2/5)/sigma_1 <= 0.00523`. With `sigma_1 = sqrt(Var_S(A^L)) =
0.21728...` it is `0.0055228...` (and `0.006210...` at `w_3`), so the
displayed constant is wrong; it is corrected to `<= 0.00553`. Neither the
totals nor the chain are affected.

**R-O7A6-2.** Section 2 claims the verifier checks that `Sigma` is positive
definite via `det = Var_1 Var_2 - Cov^2 > 0`. The packet verifier checks the
diagonal and the correlation brackets but no determinant. The determinant is
positive for all four pairs (exact; my verifier checks
`VS1*VS2 - CS12^2 > 0`, `VG1*VG2 - CG12^2 > 0`, `VS3*VS3 - CS34^2 > 0`,
`VG3*VG3 - CG34^2 > 0`), so only the attribution was wrong.

## 3. Item 2: Theorem B and `(6.1*)` (PASS)

**What `(6.1*)` is.** [lemmaw-saddle-506.md](lemmaw-saddle-506.md) Section 5
(R-SAD-6) states it as the question
`sup_ell Gap(ell) >= 1/2 or < 1/2?` with
`Gap(ell) = Pr_g[A >= ell] - Pr_S[A >= ell]` over the full `467`-coordinate
`ell`, and proves `(6.1) => sup Gap >= 1/2` (a proof of `< 1/2` would refute
`(6.1)`; a `(7/8,1/8)` witness proves `(6.1)`). Theorem B proves the first
alternative, so it resolves `(6.1*)` on that side; it is not a counterexample
to a different or weaker statement: the `ell` is a full `467`-vector
(`ell_w = -eta_L` off the two coordinates, where `A(w) >= -eta_L` is certain
under both truths by (JC), so the full `Gap` equals the two-coordinate one
exactly).

**Independent reproduction.** At `z = (-43/125, 181/500)` in `S`-standard
units, my exact computation gives
`Gap >= 0.507530767121... > 1/2` (the displayed value is checked as a lower
bound; the exact bracket is slightly sharper than the packet's because of
the pi bracket). The ingredients are `a_i = (d_i - z_i)/s_i > 0`,
`Pr_g >= Phi(a_1)Phi(a_2) - |rho_g|/5 - E_12` and
`Pr_S <= Phi(-z_1)Phi(-z_2) + |rho_S|/5 + E_12`, all from the same two-
dimensional bound. Correct.

**Weaker pairs.** With `Pr_g >= 1-2^-u`: my values are `0.022163...` for
`u = 2` (needed `> 1/4`) and `-0.238876...` for `u = 1` (needed `> 1/2`), so
neither is excluded; the note's `0.02216` and `< 0` are correct. This agrees
with anti5 Section 6: the chain does not exclude `u <= 2`, and the
downstream interface is stated for `u >= 3` (lemmaw-near Section 1.2).

**Consistency with anti5.** anti5 Theorem 2 excludes the two-coordinate
`(7/8,1/8)` witness; a full witness would imply a two-coordinate one in the
`g` direction only, and the `S` direction gives no contradiction
(R-O7A5-1), so the two results are consistent. Theorem B's `Pr_g ~ 0.747`
point lies below the `7/8` witness threshold, which is why Theorem A and
Theorem B coexist.

## 4. Item 3: the range claims and their meaning (PASS with repairs)

**Independent sweep.** My own exact-variance certificate evaluation over
`L = 4..600` (block [K]) reproduces: holds on `[4,464]`, fails at `L = 465`
only, holds on `[466,600]`; at `465` both box sides hold and the Bernstein
(variance) inequality alone fails, for `g` and `S`. The certificate's three
box conditions are the exact ones of anti2 Section 3, and a holding certificate
is a `(7/8,1/8)` witness for `(6.1)` at the pair.

**Is the sweep audited?** Yes: it is Theorem D1 of
[x10-o7-anti2-506.md](x10-o7-anti2-506.md), independently audited in
[x10-o7-anti2-506-review.md](x10-o7-anti2-506-review.md) (PASS, R-O7A2-1--9),
and again reproduced by the anti3 audit. The audited sweep covers exactly
`L = 4..600` (not only the first failure points), so `[466,600]` is inside it,
and the anti2 audit records that `466` recovers and that no later `L` fails.

**What it means.** `(6.1)` at the two-run pair holds on `[4,464] u [466,600]`,
fails at `465`, and is open for `L > 600`. O7 stays **OPEN** (it asks for a
shared certificate for every candidate `g` and every `B >= L`, not for this
pair), E27 keeps its `OPEN` label, and no leaf is upgraded.

**Which merged statements use `(6.1)`.** `LLT-1` of
[lemmaw-llt-506.md](lemmaw-llt-506.md) (conditional box normal form at
`n_L, B_L`); Section 5 of [lemmaw-saddle-506.md](lemmaw-saddle-506.md)
(`(6.1) => sup Gap >= 1/2`, witness `=> (6.1)`); Theorem D1 and Section 3 of
anti2 (positive at `L = 4..419` envelope, `4..464` variance); Theorem E4 of
anti3 (the same); the status sections of anti4/anti5; the O7 entry of the gap
map. None asserts `(6.1)` at `L = 465`, and none of the positive statements
is at `465`. No merged theorem becomes wrong. What is superseded is the
status line: `(6.1)` at `465` was open and is now proved false, and the
Gaussian conjecture of anti4 is now a theorem at that one length.

**R-O7A6-3.** The note's "every merged note states it as open outside the
exact range `[4,464]`" is inaccurate for `(6.1)`: anti4 Section 6 says "all
`L` outside `[4,464]`", but the audited sweep certifies `(6.1)` on
`[466,600]`, so only `L > 600` is open at the pair. `(6.1*)` is open outside
`[4,464]` (in fact everywhere). Narrowed in the note.

## 5. Item 4: the `L = 4` brute force (PASS)

My verifier's block [J] enumerates every read `Y in {A,C,G,T}^4` and every
start window of both truths, and checks:

- the distance profile against the production profile function for
  `W in {empty, {3}, {0,3}, {2}}` and both truths;
- the joint second moment `E_x[F_w F_w']` against the production
  `joint_second` (with the read length and `K_L` passed as parameters) for
  the same windows and the partner `W' = {0}`.

All pass. This is the same content as the note's [H], with the difference of
R-O7A6-5 below.

## 6. Item 5: failed approaches and the recommended next packet (PASS with repairs)

- *The two-coordinate reduction.* Correct: it is sufficient, not necessary
  (R-O7A5-1).
- *One-coordinate Chernoff/Bernstein.* Correct: the exact-variance Bernstein
  fails at `465` (my sweep), and the exact Chernoff failure at `465` for every
  tilt is proved in the anti3 audit verifier.
- *Band / min-statistic.* Correct in substance: containment gives
  `Pr_S[min] <= Pr_S[all]`, the wrong direction (anti3 Theorem E3).
- *Exact enumeration.* Correct: `3^L` support (J1) at `n_L = 2.98e15`.
- *Hellinger/TV.* R-O7A6-6: Corollary S4 is stated for `L >= 10^5`, so
  "closed at every `L`" is narrowed to that scope.
- *Weaker constant pairs.* Correct.

**The recommendation is sound.** (i) A uniform-in-`L` four-coordinate bound
is the natural next step: the profiles and `Delta` have exact closed forms in
`L` (anti Section 2), but a uniform proof needs uniform-in-`L` brackets for
`d_i`, `s_i` and the Berry-Esseen errors `E_i`, and it would prove "no
k-coordinate witness for large `L`", which is a refutation of `(6.1)` at
large `L` - a stronger conclusion than anything here, and not contradicted by
the isolated `465` dip (or by the witness at `466`). (ii) A replacement pair
family with a uniform `(6.1)` proof needs a uniform `(7/8,1/8)` witness (or a
uniform orthant lower bound); the full `467`-coordinate route needs the
Toeplitz/DFT structure of the middle block (anti3 Lemma E5, audited) plus
`(H-cov)` in general, which is open. (iii) The general `delta` conversion is
indeed untouched.

## 7. Item 6: scope (PASS)

- O7 stays **OPEN**; the E27 registry entry keeps `LABEL: OPEN`; Lemma W is
  untouched; no leaf is upgraded or downgraded.
- No claim removed by an earlier audit is reintroduced: the note does not use
  LLT-1(ii) as a proof, does not use `Gap >= 3/4 => (6.1)` (R-SAD-6), does
  not use the wrong Hellinger product form (R-J5), does not use the
  two-coordinate equivalence (R-O7A5-1), and uses `e^{21/10} > 8`.
- No merged theorem is contradicted. The note is consistent with anti5
  Theorem 2 (Section 3 above) and with the saddle's `(6.1*)` interface. Its
  Theorem A supersedes only the anti4/anti5 status "`(6.1)` at 465 open".
- Exactly `epsilon = 1/20`, no other noise rate, no Lean, no `sorry`/`axiom`.

## 8. Item 7: the packet verifier (PASS with repairs)

`python3 docs/research/verify_506_x10_o7_anti6.py` reruns
`OK (138 exact checks)` in 177 s at 21.3 MB peak RSS, matching the note's
"about 3 minutes, about 22 MB".

**What it checks well.** The pins are real exact-rational identities: the
eight profiles, `a_d`/`m_d`, the `Delta` ledger, the variances and
covariances, the two chains, the union bound, the `Gap` bound and the
`u = 2, 1` non-exclusions. The `E_12`/`E_34` totals are pinned (not each
term of the bound) and reproduce exactly in my independent code.

**Weaknesses (repairs).**

- **R-O7A6-4** ([G]). Five of the ten "mutations" are not mutation tests:
  `a_coeff(0) == -0.059052360499`, `2*d12[0][0] <= 0.99`, `dd <= -1` with
  `dd > 0`, `-rho34 >= 0` with `rho34 > 0`, and the `eta` interval with the
  wrong exponent are all already false on the unmutated values, so they
  would "kill" any input. The `Gap` recomputations at `z_1+1` and `E = 1/2`,
  the `Var_S(w_3)+10^{-9}` truncation and the `s_g = 1/2` chain-34
  recomputation are genuine parameter changes.
- **R-O7A6-5** ([H], Section 3). The `L = 4` brute force compares against
  `joint_moment_at`, a parallel copy of the production `joint_moment` used at
  `L = 465`; a bug only in the production function would not be caught. The
  `d_i` pins check only the lower end of each bracket (the note's table
  displays the true value's truncation); my verifier checks both ends.
- Coverage notes: the `det Sigma > 0` claim of Section 2 is not checked
  (R-O7A6-2); the `(6.1*)` disjunction is not tested as such, only its
  `Gap` lower bound; and `gap_bound` uses `a_lo = (dlo - z)/shi`, which is a
  lower bound of `a` only while `dlo - z > 0` (true at the claimed point,
  but unguarded in the packet; my verifier checks it).

I also tested statement-level changes in my own verifier (block [M]): `K+1`,
`n -> 2n`, the `Delta` sign at `w_3`, `E -> 1/2`, `s_g -> 1/2`,
`Var_S(w_3)+10^{-9}`, the `eta` exponent and `L -> L-1`; each is a real
change of the value fed to a named check, and each is killed.

## 9. Repairs applied

In [x10-o7-anti6-506.md](x10-o7-anti6-506.md) (Section 9 records them):

- **R-O7A6-1** (§3): boundary term `<= 0.00553`, not `<= 0.00523`.
- **R-O7A6-2** (§2): `det Sigma > 0` is checked by the audit, not by the
  packet verifier.
- **R-O7A6-3** (§0): `(6.1)` is certified on `[466,600]`; only `L > 600` is
  open at the pair; `(6.1*)` is open outside `[4,464]`.
- **R-O7A6-4** (§7 [G]): only four of the listed mutation predicates are
  genuine.
- **R-O7A6-5** (§7 [H], §3): the brute force validates a parallel copy of
  the joint-moment function; the `d_i` pins check one bracket end.
- **R-O7A6-6** (§6, §8): the Hellinger/TV certification is closed at the
  stated scope `L >= 10^5` of Corollary S4.

No O7 status, label or imported theorem changed. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

## 10. Ledger

**Question.** Are the anti6 note's Theorem A (the four-coordinate refutation
of `(6.1)` at the two-run pair at `L = 465`), Theorem B
(`sup Gap >= 1/2`), its range claims `[4,464]`, `465`, `[466,600]`, its
`L = 4` brute force, its failed approaches and recommendation, and its
verifier correct and honestly scoped?

**Result.** Yes with the repairs above. Independently reproduced: the full
`L = 465` ledger and moments, the Berry-Esseen errors
`E_12 <= 0.005522839275`, `E_34 <= 0.006210578931`, the pair lower bounds
(`>= 0.234524...` and `>= 0.968358...`), the union bound
`>= 0.202882... > 1/8`, the `Gap` bound `>= 0.507530... > 1/2`, and the
non-exclusions `u = 2` (`0.02216 < 1/4`) and `u = 1` (`< 0 < 1/2`). My own
sweep over `L = 4..600` confirms `[4,464]`, the single failure at `465` and
`[466,600]`. So `(6.1)` at the pair is false at `L = 465`, and `(6.1*)` is
resolved on the `>= 1/2` side there; neither closes O7.

**Epistemic class.** Independent audit of a research note: exact finite
recomputation plus re-derived proofs. The audit promotes no label of the
target.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run pair
`S_L = A^{L+5}C`, `g_L = A^{L+12}C A^{L-2}C`; `B_L = 2L+12`, `n_L` with
`C0 = 1`; `L = 465` for the theorems and `L = 4..600` for the sweep; the
audited imports at their scopes.

**Evidence.** [verify_506_x10_o7_anti6_audit.py](verify_506_x10_o7_anti6_audit.py)
(`OK (159 exact checks)`, 244 s and 367 s on two runs, 192 MB, no shared code), the packet verifier
rerun (`OK (138 exact checks)`), and the repairs of Section 9.

**Failed approaches.** None of the audit's own computations failed. In the
target: the two-coordinate reduction is only sufficient; the one-coordinate
Chernoff/Bernstein certificate fails at `465`; the band/min-statistic
shortcut has the wrong `Pr_S` direction; exact enumeration is exponential in
`3^L`; the Hellinger/TV certificate is closed only at `L >= 10^5`; the weaker
pairs `u <= 2` are not excluded by the chain. The packet's [G] mutation
block is partly vacuous.

**Recommended next packet.** As the note's: (i) a uniform-in-`L`
four-coordinate bound, which needs uniform brackets for `d_i`, `s_i`, `E_i`
and would refute `(6.1)` for large `L`; (ii) a replacement pair family with a
uniform `(6.1)` proof, needing a uniform `(7/8,1/8)` witness or a uniform
orthant lower bound, or the full `467`-coordinate bound via the Toeplitz DFT
and `(H-cov)` in general; (iii) the general `delta` conversion is untouched.

**Branch and commit.** `research/506-s50-o7anti6audit-20261218`, based on
`origin/research/506-s50-o7anti6-20261218` at `779e302b` with
`origin/optimal-noisy` merged; this review, the audit verifier, the note
repairs and the O7 gap-map AUDIT-STATUS are committed there (signed). Not
merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7A6-1--R-O7A6-6; O7 remains OPEN)
