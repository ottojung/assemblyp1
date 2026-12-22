# Independent audit of `x10-o7-uniformorth-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7UO-1--R-O7UO-7

Status: **audit review; independent.** Session 50, 2026-12-22, branch
`research/506-s50-o7uniformorthaudit-20261222`, based on
`origin/research/506-s50-o7uniformorth-20261222` (`119a4db2`, the merge of
`origin/optimal-noisy` at `9e228c1a`) with `origin/optimal-noisy` merged in.
Exactly `epsilon = 1/20`; no Lean. It audits
[x10-o7-uniformorth-506.md](x10-o7-uniformorth-506.md) (packet
`o7uniformorth`, packet commit `6da43d93`) against its companion verifier
[verify_506_x10_o7_uniformorth.py](verify_506_x10_o7_uniformorth.py), and the
O7 pointer it added to [m2-gap-map-506.md](m2-gap-map-506.md). I wrote none of
the audited material: every claim below is re-derived or recomputed from
scratch.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
`#506`, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Read first on `origin/optimal-noisy`, only in repaired form: the scope lock;
the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md)
(all `AUDIT-STATUS` paragraphs);
[x10-o7-windows-506.md](x10-o7-windows-506.md) with its review
(R-O7WD-1--7); [x10-o7-berry-506.md](x10-o7-berry-506.md) with its review
(R-O7BE2-1--4); [x10-o7-orthant-506.md](x10-o7-orthant-506.md) with its
review (R-O7OR-1--6); [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with its
review (R-O7MP-1--7); [x10-o7-quant-506.md](x10-o7-quant-506.md) with its
review (R-O7Q-1--7); [x10-o7-m0-506.md](x10-o7-m0-506.md) with its review
(R-O7M0-1--8, Corollary M0-7 withdrawn); [x10-o7-be-506.md](x10-o7-be-506.md)
with its review (R-O7BE-1--4); [x10-o7-mw-506.md](x10-o7-mw-506.md) with its
review (R-O7MW-1--6); and the earlier O7 notes with their reviews.

Companion verifier of this audit:
[verify_506_x10_o7_uniformorth_audit.py](verify_506_x10_o7_uniformorth_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; own code, no code shared with the packet
verifier or any other 506 verifier; `OK (2240 exact checks)` in about 1.7 s at
a few MB; blocks `A=12 B=99 C=9 D=12 E=6 F=18 G=8 H=2074 I=2`, every block
count asserted, every block failure fatal).

Labels: **PASS**, **PASS with repairs**, **FAIL**; the repairs are
`R-O7UO-1--R-O7UO-7` in the packet note's §7.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o7uniformorthaudit-20261222` (2026-12-22), [x10-o7-uniformorth-506-review.md](x10-o7-uniformorth-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_uniformorth_audit.py](verify_506_x10_o7_uniformorth_audit.py), `OK (2240 exact checks)`, no shared code): overall **PASS with repairs** (R-O7UO-1--R-O7UO-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS** (the union bound is exact: `{A(w_1) >= t} \ {M >= t}` is contained in the union of the `L-3` events `{A(w_j) < t}`, `2 <= j <= L-2`, each of probability `Pr_S[A(w_2) < t]` by the audited middle-window exchangeability; no monotonicity of `A` in the window is used, only monotonicity in the threshold `t`); item 2 **PASS with repairs** (independent exact moments reproduce `phi_S(w_1)/eta_L = -0.0379218541`, `phi_g(w_1)/eta_L = -0.0379227479`, `sd_S/eta_L = 0.1932213587`, `sd_g/eta_L = 0.1932234930`, `phi_S - phi_g = 8.938061e-7 eta_L > 8.9e-7 eta_L`, `s in (253.568949, 253.568954) subset (253,254)`, `1/(1+s^2) < 1/60000` and `1-(L-1)/(1+s^2) > 99/100`; R-O7UO-1: the displayed equivalent of the last inequality was garbled; R-O7UO-5: the packet verifier's second `s` check tested `s_lo` twice, now a genuine upper bracket); item 3 **PASS** (`(MinL)` `Pr_S[M >= ell*_mid] >= 1/8` is the exact statement proved, in the stronger form `> 99/100`, from `t <= ell*_mid`; the Theorem QT hypothesis at `z = 6/5` holds with margin about `0.0099` and is checked by the audit verifier, R-O7UO-6); item 4 **PASS with repairs** (the `z_S` bracket `[-2223/1000,-2222/1000]` is the audited orthant value (R-O7OR-2) at the same `t`; `s = -z_S <= 2.223`, the criterion needs `s^2 >= 22855` and `151.2^2 > 22855`, so it fails; the union bound is vacuous since `(L-3)/(1+2.223^2) > 1/8`; R-O7UO-3: `151.2` is a sufficient rounded threshold; R-O7UO-4: the packet verifier's `need20` was mis-scaled to `4.78`); item 5 **PASS** (no uniform-in-`L` statement is claimed or proved: `465` and `20000` are two pinned lengths, and the note keeps `(MinL)` in general, `(Orth)`, `(M0)`/`(6.1)` at `20000`, Lemma W and O7 **OPEN**); item 6 **PASS with repairs** (the packet verifier reruns `OK (105 exact checks)`; the independent verifier recomputes the moments by a different route - start-window Hamming distances and direct binomial convolution - validated against exhaustive read enumeration at `L = 3, 4`, and brackets `s` from both sides; R-O7UO-4, R-O7UO-5); item 7 **PASS with repair** (every import is at its audited scope: windows Lemma E1 (R-O7WD-2), be Theorem QT (R-O7BE-1--4), orthant Theorem 3 (R-O7OR-2), m0pair ranges (R-O7MP-1--7), mw (R-O7MW-1); no withdrawn claim is reintroduced; the QT hypothesis is not checked by the packet verifier, R-O7UO-6); item 8 **PASS** (the five failed approaches are recorded and used in no proof; the lower-bound union bound is not the withdrawn upper-bound union bound); item 9 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 10 **PASS with repairs** (counts pinned, every failure fatal, no text parsing, non-vacuous; 20 further mutations, 15 killed and 5 survivors, all explained as weakened or one-sided pins; after the repairs the mis-scaled `need20` and the inverted `s` check are killed; R-O7UO-4, R-O7UO-5); item 11 **PASS with repair** (the O7 paragraph is accurate, labelled unaudited and upgrades no label; R-O7UO-7: the note's §6 block attributions are corrected; this AUDIT-STATUS is added)>>

| # | Claim | Verdict |
|---|---|---|
| 1 | The middle-window union bound (the `(L-3)` factor, the monotonicity use) | **PASS** |
| 2 | The exact moments at `L = 465` and `s in (253,254)`; the Cantelli step | **PASS with repairs** (R-O7UO-1, R-O7UO-5) |
| 3 | `(MinL)` at `L = 465` is the exact statement, not a weaker one | **PASS** (R-O7UO-6) |
| 4 | The obstruction at `L = 20000` (`z_S` bracket, `2.223` vs `151.2`) | **PASS with repairs** (R-O7UO-3, R-O7UO-4) |
| 5 | Uniform in `L`: proved, or only pointwise results plus obstruction | **PASS** (not claimed; the rest is labelled OPEN) |
| 6 | Every exact computation: verifier rerun and independent recomputation | **PASS with repairs** (R-O7UO-4, R-O7UO-5) |
| 7 | Imports at their audited scope, repaired form, nothing withdrawn reintroduced | **PASS with repair** (R-O7UO-6) |
| 8 | Failed approaches recorded, not used | **PASS** |
| 9 | Scope: O7 OPEN, E27 label, milestone 2 not claimed, `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 10 | The verifier: counts, fatality, exact parsing, non-vacuity, further mutations | **PASS with repairs** (R-O7UO-4, R-O7UO-5) |
| 11 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** (R-O7UO-7) |

## 1. Item 1: the middle-window union bound -- PASS

The exact statement is, for `L >= 4`, `n >= 1` and any real `t`,

```
Pr_S[ M >= t ] >= Pr_S[ A(w_1) >= t ] - (L-3) Pr_S[ A(w_2) < t ] ,  M = min_{1<=j<=L-2} A(w_j) .
```

Checked from the definitions:

- `{A(w_1) >= t} \ {M >= t} = {A(w_1) >= t, some 2 <= j <= L-2 : A(w_j) < t}`:
  since `M <= A(w_1)`, if `A(w_1) >= t` and `M < t` the minimiser cannot be
  `j = 1`, so it lies in `2..L-2`.
- That event is contained in `union_{j=2}^{L-2} {A(w_j) < t}`, which has
  exactly `L-3` terms (`j = 2,...,L-2`; for `L = 4` this is the single
  `j = 2`).
- By Lemma E1 of [x10-o7-windows-506.md](x10-o7-windows-506.md), repaired
  R-O7WD-2, the joint law of `(A(w))_w` under `S` is invariant under
  permutations of the middle positions, so `Pr_S[A(w_j) < t]` is the same for
  every middle `j`; hence the sum is `(L-3) Pr_S[A(w_2) < t]`.

The proof uses the containment, not an equality, and no monotonicity of `A`
in the window index. The only monotonicity used later is in the threshold:
`t <= ell*_mid` gives `Pr_S[M >= ell*_mid] >= Pr_S[M >= t]`. My verifier
checks the containment as a tautology over every sign pattern of
`(1[A(w_j) >= t])_j` for `L = 4..12` and the count `L-3` ([H]).

## 2. Item 2: the exact moments at `L = 465`, `s`, and Cantelli -- PASS with repairs

My independent engine takes each cyclic start `u` of the truth, counts the
Hamming distance `d(u,w_1)` to `w_1 = A C A^{L-2}`, forms
`(19+z)^{L-d}(1+59z)^d` by direct binomial convolution, and accumulates the
three weighted tails. It is validated against exhaustive read enumeration at
`L = 3, 4` ([G]). Exact values at `L = 465`, `K_L = 18`, `n_L =
2976428202914880`, `isqrt(n_L) = 54556651`:

```
phi_S(w_1)/eta_L = -0.0379218540738547     sd_S(F_{w_1})/eta_L = 0.1932213586930
phi_g(w_1)/eta_L = -0.0379227478799776     sd_g(F_{w_1})/eta_L = 0.1932234929969
phi_S - phi_g = 8.9380612289939e-7 eta_L > 8.9e-7 eta_L
t = phi_g - (6/5) sd_g / isqrt(n_L),  s = sqrt(n_L)(phi_S - t)/sd_S
s in (253.56894924788, 253.56895391769)  subset (253, 254)
1/(1+s^2) <= 1.5554e-5 < 1/60000,  1 - (L-1)/(1+s^2) > 0.99278 > 99/100 > 1/8
```

The `s` bracket is two-sided: `s_lo = isqrt(n)(mS-t_hi)/sdS_hi` and
`s_hi = (isqrt(n)+1)(mS-t_lo)/sdS_lo`. The Cantelli step is correct in both
directions (`Pr_S[A(w_1) >= t] >= 1-1/(1+s^2)` for `t < phi_S`, and
`Pr_S[A(w_2) < t] <= 1/(1+s^2)`), with `t < phi_S` checked exactly.

Repairs: the note's displayed equivalent of `1-(L-1)/(1+s^2) > 7/8` was
garbled (R-O7UO-1), and the packet verifier's second `s` check compared
`s_lo` with `254` instead of bounding `s` from above (R-O7UO-5; the claim is
true and is now certified).

## 3. Item 3: `(MinL)` at `L = 465` -- PASS

The exact statement is `(MinL) Pr_S[M >= ell*_mid] >= 1/8` with
`ell*_mid = u_g(w_1,7/8)` and `M = min_{1<=j<=L-2} A(w_j)`, matching the
definition in [x10-o7-windows-506.md](x10-o7-windows-506.md) §0. The note
proves the stronger `Pr_S[M >= ell*_mid] >= 1-(L-1)/(1+s^2) > 99/100`, so it
is not a weaker statement. The path is `t <= ell*_mid` (Theorem QT of
[x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4) then Theorem 1 plus
Cantelli. The QT hypothesis at `z = 6/5` is
`Phi(6/5) - rho_g/(sigma_g^3 sqrt n) >= 7/8`; with
`rho_g <= 2 eta_L sigma_g^2` it is implied by
`Phi_lower(6/5) - 2/(sd_g isqrt(n)) >= 7/8`, which my verifier checks exactly
(`Phi_lower(6/5) = 9706129/10981250 = 0.883882...`, error below `2e-7`,
margin about `0.0099`). The packet verifier does not check this hypothesis
(R-O7UO-6); its truth is what makes `t <= ell*_mid` an instance of QT and not
a restatement.

## 4. Item 4: the obstruction at `L = 20000` -- PASS with repairs

The quoted bracket `z_S in [-2223/1000, -2222/1000]` is exactly the audited
value of Theorem 3 of [x10-o7-orthant-506.md](x10-o7-orthant-506.md) in the
repaired form R-O7OR-2 (the orthant review records `z_S ~ -2.222609`), at the
same threshold `t = phi_g(w_1) - (6/5) sd_g(w_1)/isqrt(n_L)`. Hence
`s = sqrt(n)(phi_S-t)/sd_S = -z_S <= 2.223`. The criterion
`1-(L-1)/(1+s^2) >= 1/8` is equivalent to `s^2 >= 8(L-1)/7 - 1 = 22855`
(`sqrt = 151.178...`), and `151.2^2 > 22855`, so `s >= 151.2` is sufficient;
`s <= 2.223` fails it. Vacuity: `(L-3)/(1+s^2) >= 19997/(1+2.223^2) > 3365 >
1/8`. Nothing here says `(MinL)` is false at `20000`; the note says so
explicitly.

Repairs: `151.2` is a rounded sufficient threshold, not the exact one
(R-O7UO-3), and the packet verifier's `need20` was `isqrt(8(L-1)1000/7) =
4.78`, i.e. off by `10^3`, so its pinned check did not test the stated
threshold (R-O7UO-4; repaired and now also guarded by `need20 > 100`).

## 5. Item 5: uniform in `L` -- PASS

The note proves no uniform-in-`L` statement and says so in the Status, §0,
§5 and the ledger: the exact criterion is
`s_L >= sqrt((8/7)(L-1)-1)`, `s_465 > 253` and `s_20000 <= 2.223`, and no
uniform lower bound on `s_L` is proved. `(MinL)` for all `L`, `(Orth)`,
`(M0)`/`(6.1)` at `20000`, Lemma W and O7 are labelled **OPEN**. The two
lengths are single tested instances, not a range. The claim "the mean
difference changes sign with `L`" is the audited R-O7MW-1 record (the shift at
`w_1` is negative at seven of the fourteen exception lengths), so it is used
only as a reason why monotonicity in `L` is unavailable, not as a proof of
anything.

## 6. Item 6: every exact computation -- PASS with repairs

- Packet verifier rerun: `python3 docs/research/verify_506_x10_o7_uniformorth.py`
  prints `OK (105 exact checks)` in about 1 s at a few MB (after my repairs
  R-O7UO-4/R-O7UO-5; count unchanged).
- Independent recomputation: [verify_506_x10_o7_uniformorth_audit.py](verify_506_x10_o7_uniformorth_audit.py),
  `OK (2240 exact checks)` in 1.7 s. It reproduces the moments, the `s`
  bracket, the pins, the obstruction arithmetic, the window multisets at
  `L = 465` and the `P_d` law, by different code paths (see §0 and §2 above).
- The `L = 20000` value is imported, not recomputed here; its use is checked
  against the audited bracket and the arithmetic (item 4).

## 7. Item 7: imports -- PASS with repair

Each imported statement is used at its audited scope, in its repaired form:

- middle-window exchangeability and `ell*_mid` well-definedness:
  [x10-o7-windows-506.md](x10-o7-windows-506.md) Lemma E1, R-O7WD-2 (the
  proof from middle-permutation invariance; my verifier recomputes the exact
  window multisets for both truths at `L = 4, 5, 6, 8, 12, 465`);
- Theorem QT: [x10-o7-be-506.md](x10-o7-be-506.md), R-O7BE-1--4, with its
  hypothesis checked at this instance by the audit verifier (R-O7UO-6);
- the `z_S` bracket: [x10-o7-orthant-506.md](x10-o7-orthant-506.md)
  Theorem 3, R-O7OR-2;
- the recorded positive range, the failure at `465` and the pins:
  anti2/anti3/anti6 plus [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md),
  R-O7MP-1--7 (`(6.1)` at `n_L` on `[4,2000] \ {465}`, refuted at `465`,
  pinned at `5000, 10000, 15000`; `L in [11,24]` only concludes `(6.1)`);
- the sign flip of the mean difference: [x10-o7-mw-506.md](x10-o7-mw-506.md),
  R-O7MW-1.

No claim removed by an earlier audit is reintroduced: the withdrawn
`M`-step of the windows packet (R-O7WD-1), Theorem Q and Corollary M0-7 do
not appear as premises; `(H-cov)` appears only as a refuted route; the
`(Orth)` refutation stays withdrawn. The only import-level gap is the
unchecked QT hypothesis in the packet verifier (R-O7UO-6), not in the note's
logic.

## 8. Item 8: failed approaches -- PASS

§4 records five approaches and uses none of them in a proof: Bernstein on the
average of the per-read minima (withdrawn, R-O7WD-1), pointwise-domination
statistics (R-O7OR-1), the two-coordinate Berry-Esseen orthant
(R-O7BE2-1--4), the second-moment `(H-cov)` route (Theorem HC, R-O7Q-1--7),
and the single-coordinate witness route (Theorem D, R-O7MP-1--7).
The new Theorem 1 is a union bound in the opposite direction (a lower bound
on `Pr_S[M >= t]`), not a retry of the withdrawn upper-bound use; the
Hellinger/TV and product-of-marginals routes do not appear.

## 9. Item 9: scope -- PASS

The note's Status, §5 and ledger keep O7 **OPEN** and E27's label unchanged,
claim no milestone completion, use exactly `epsilon = 1/20` and the #506
benchmark (unknown `h`, estimator without `h` or `B`, target uniform in
`B >= L`, `0 < delta <= 1/8`), and state no general lower bound beyond what
is proved. There is no Lean change on the branch. An exact word search over
the note and the packet verifier finds no `axiom`, `sorry` or `admit`
([I] of the audit verifier).

## 10. Item 10: the verifier -- PASS with repairs

**What is good.** All block counts are asserted (`A=5 B=72 C=8 D=8 E=8 F=4`,
total `105`), every failed `check` raises `SystemExit`, there is no text
parsing (no substring test), the arithmetic is exact integers and
`Fraction`s, and the checks are substantive overall (`[B]` recurrence vs
direct expansion, `[C]` exact moments with pins, `[E]` exhaustive read
enumeration, `[F]` real mutations). The `sqrt_bracket` helper is rigorous
(`isqrt` of the floor of `p scale^2/q`).

**Defects repaired.** `[D]` computed `need20 = isqrt(8(L-1)1000/7) = 4.78`
instead of `151.2` (R-O7UO-4), and its second `s` check repeated the lower
bracket instead of proving `s < 254` (R-O7UO-5). Both are repaired; the count
stays `105`.

**Further mutations.** I applied 20 textual mutations to a copy of the packet
verifier and ran each one ([mutation log](#mutation-log)). 15 were killed,
5 survived, all statement-level weakenings or one-sided pins:
`eta` exponent `K+1 -> K` at `465` (the `eta` pin exists only at `20000`),
`sdS[1] -> sdS[0]` in `s_lo` (a larger but still valid lower bound),
`(L-2) -> (L-3)` in the union term, `total < 1/100 -> < 1/10`, and the upper
`sdS` bracket in the repaired `s_hi` check. After the repairs, the mutations
that revert `need20` to the old scaling or invert the `s` upper check are
killed, and a `sdS[1]` weakening of `s_hi` still survives (recorded, not
hidden).

### Mutation log

| id | mutation | outcome |
|---|---|---|
| m01 | `n = 4 B^4(B+3)` -> `B^4(B+3)` | KILLED `[A] n_L` |
| m02 | `K = L//25` -> `L//24` | KILLED `[A] K_L` |
| m03 | `B = 2L+12` -> `2L+11` | KILLED `[A] B_L` |
| m04 | `eta` exponent `K+1` -> `K` | SURVIVED (no `eta` pin at `465`) |
| m05 | sign of `f` flipped | KILLED `[E]` |
| m06 | `f` exponent `59^k` -> `59^{k+1}` | KILLED `[E]` |
| m07 | `d` for interior `A` letter `nonA+1` -> `nonA` | KILLED `[C] phi pin` |
| m08 | `isq` dropped in `s_lo` | KILLED `[D] s_lo > 253` |
| m09 | `sdS[1]` -> `sdS[0]` in `s_lo` | SURVIVED (weaker but valid) |
| m10 | `s_lo < 254` -> `s_lo > 254` | KILLED `[D]` |
| m11 | `q = 1/(1+s_lo^2)` -> `1/(1+s_lo)` | KILLED `[D]` |
| m12 | total `< 1/100` -> `< 1/10` | SURVIVED (weakened pin) |
| m13 | `(L-2) q` -> `(L-3) q` | SURVIVED (weaker) |
| m14 | `need20` re-scaled to the old `10^3` | SURVIVED before R-O7UO-4; KILLED after (`need20 > 100`) |
| m15 | vacuity check `>` -> `<` | KILLED `[D]` |
| m16 | recurrence `1122` -> `1121` | KILLED `[B]` |
| m17 | initial coefficient `19^{L-d}` -> `19^{L-d+1}` | KILLED `[B]` |
| m18 | `w_1` -> `A^L` in `[E]` | KILLED `[E]` |
| m19 | channel `19/20, 1/60` -> `18/20, 2/60` | KILLED `[E]` |
| m20 | `S` mean pin shifted | KILLED `[C] phi pin` |
| m10b | after R-O7UO-5: upper `s` check inverted | KILLED `[D]` |
| m21 | after R-O7UO-5: `sdS[0]` -> `sdS[1]` in `s_hi` | SURVIVED (weaker bracket) |

## 11. Item 11: the gap-map update -- PASS with repair

The added O7 paragraph is labelled "(2026-12-22, `o7uniformorth` packet;
unaudited)", states no proved O7 result, and upgrades no label: O7 stays
**OPEN**, E27 keeps its label, `(MinL)` in general, `(Orth)`,
`(M0)`/`(6.1)` at `20000`, Lemma W are all recorded OPEN. Its values are
accurate: `s in (253,254)`, the moment pins, `s <= 2.223` against `151.2`,
vacuity of the union bound, the criterion `s_L >= sqrt((8/7)(L-1)-1)`, and no
uniform lower bound. The one repair is to the note's §6 block attributions
(R-O7UO-7), and this AUDIT-STATUS is appended below the paragraph.

## Repairs (R-O7UO-n)

Applied in [x10-o7-uniformorth-506.md](x10-o7-uniformorth-506.md) §7 (and the
packet verifier):

- **R-O7UO-1 (2026-12-22).** The equivalent form of
  `1-(L-1)/(1+s^2) > 7/8` was garbled; corrected, and the sharp `L-2` count
  recorded (the `L-1` is a valid one-term overcount).
- **R-O7UO-2 (2026-12-22).** "about one standard deviation" at `L = 20000`
  corrected to about `2.22` (`s = -z_S in [2.222, 2.223]`).
- **R-O7UO-3 (2026-12-22).** `s >= 151.2` is a sufficient rounded threshold,
  not the exact requirement (`s^2 >= 22855`).
- **R-O7UO-4 (2026-12-22).** Packet verifier `[D]`: `need20` was mis-scaled
  by `10^3` (`4.78` instead of `151.2`); repaired and guarded by
  `need20 > 100`.
- **R-O7UO-5 (2026-12-22).** Packet verifier `[D]`: the upper `s` claim was
  not tested (`s_lo < 254`); replaced by the exact upper bracket `s_hi < 254`.
- **R-O7UO-6 (2026-12-22).** The QT hypothesis at `z = 6/5` is not checked by
  the packet verifier; it is checked in this audit's verifier with the
  conservative error bound `2/(sd_g isqrt(n))`.
- **R-O7UO-7 (2026-12-22).** Note §6: the block attributions are corrected
  (the `s` bracket is in `[D]`; the Cantelli product is `(L-2)/(1+s^2)`; `[D]`
  checks `t < phi_S`, not the QT hypothesis).

## Branch and commit

`research/506-s50-o7uniformorthaudit-20261222`, based on
`origin/research/506-s50-o7uniformorth-20261222` (`119a4db2`) with
`origin/optimal-noisy` (`9e228c1a`) merged in; commits recorded in the branch
history. Not merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7UO-1--R-O7UO-7 (theorems independently reproduced; the packet verifier's two `[D]` defects and the note's display/wording items are repaired; O7 stays OPEN, E27 keeps its label, no uniform-in-`L` statement is proved, milestone 2 is not claimed)**
