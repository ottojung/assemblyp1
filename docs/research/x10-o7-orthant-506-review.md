# Independent audit of `x10-o7-orthant-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7OR-1--R-O7OR-6

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27
keeps its label; milestone 2 is not claimed.** Session 50, 2026-12-21,
branch `research/506-s50-o7orthantaudit-20261221`, based on
`origin/research/506-s50-o7orthant-20261221` (`de88c9c9`) with
`origin/optimal-noisy` (`51f45589`) merged in. Exactly `epsilon = 1/20`; no
Lean. It audits [x10-o7-orthant-506.md](x10-o7-orthant-506.md) at the scale
of its own claims: the multi-coordinate lower-orthant bound for `(M0)` at
the two-run pair, the exact obstruction at `L = 20000`, and the companion
verifier [verify_506_x10_o7_orthant.py](verify_506_x10_o7_orthant.py).

It does **not** decide `(M0)` or `(6.1)` at `L = 20000`, does not prove
Lemma W in general, does not close O7 (O7 stays **OPEN**, E27 keeps its
label), proves no general lower bound and claims no milestone completion.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md);
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) with its review (R-O7MP-1--7;
Theorem D, Lemma 1); [x10-o7-qpair-506.md](x10-o7-qpair-506.md) with its
review (R-O7PQ-1--5; Lemma 3.1); [x10-o7-mw-506.md](x10-o7-mw-506.md) with
its review (R-O7MW-1--6; Lemmas 2.1, 3.3, 4.1--4.3); [x10-o7-be-506.md](x10-o7-be-506.md)
with its review (R-O7BE-1--4; Theorem QT); [x10-o7-quant-506.md](x10-o7-quant-506.md)
with its review (R-O7Q-1--7; Theorem HC); [x10-o7-sparse-506.md](x10-o7-sparse-506.md)
with its review (R-O7SP-1--10; Lemma 3); [x10-o7-agg2-506.md](x10-o7-agg2-506.md)
with its review (R-O7AG-1--4); [x10-o7-m0-506.md](x10-o7-m0-506.md) with its
review (R-O7M0-1--8); [x10-o7-anti5-506.md](x10-o7-anti5-506.md) with its
review (R-O7A5-1--6); [x10-o7-anti6-506.md](x10-o7-anti6-506.md) with its
review; [x10-o7-anti7-506.md](x10-o7-anti7-506.md) with its review.

Companion verifier of this audit:
[verify_506_x10_o7_orthant_audit.py](verify_506_x10_o7_orthant_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no substring tests; no code shared with the
packet verifier or with any other 506 verifier; `OK (5223 exact checks)` in
about 10 minutes, peak RSS observed 314 MB (well under 1.5 GB)).

Labels: **PASS**, **PASS with repairs**, **FAIL**; the repairs are
`R-O7OR-1--R-O7OR-6` in the packet note's §9.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o7orthantaudit-20261221` (2026-12-21), [x10-o7-orthant-506-review.md](x10-o7-orthant-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_orthant_audit.py](verify_506_x10_o7_orthant_audit.py), `OK (5223 exact checks)`, no shared code): overall **PASS with repairs** (R-O7OR-1--R-O7OR-6; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repairs** (Theorem 1 is exact and needs no independence; the lower-orthant bound is not bracketed and no uniform-in-`L` result is claimed; Theorem 2's exact inequality is correct but "no pointwise statistic can certify" is narrowed, R-O7OR-1); item 2 **PASS** (every exact value at `L = 20000` reproduces independently: `eta_L`, the eight window moments, `E[phi]`, `Var[phi]`, `c`, `z^2 ~ 4.001982e12`); item 3 **PASS with repairs** (the packet verifier reruns and is non-vacuous; R-O7OR-4/R-O7OR-5); item 4 **PASS with repairs** (every import at its audited repaired scope; Theorem QT was used in the wrong direction, R-O7OR-2); item 5 **PASS** (the five failed approaches are recorded and used in no proof); item 6 **PASS** (the recommendation follows: the 2-D Berry-Esseen pair bound of anti5 is audited and the 2-D moments are exactly computable; the min-over-`L` middle-window comparison is exactly the term that makes the union bound fail); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with repairs** (counts pinned, every block failure fatal, exact arithmetic, no substring parsing, non-vacuous; 17 further mutations tried, 10 killed, 7 survivors all explained, R-O7OR-1/R-O7OR-3/R-O7OR-6); item 9 **PASS with repair** (the entry is labelled unaudited and upgrades no label; its `z_S` value is corrected, R-O7OR-2, and this AUDIT-STATUS is added)>>.

| # | Claim | Verdict |
|---|---|---|
| 1 | The multi-coordinate lower-orthant bound: statement, coordinates, constants, proof | **PASS with repairs** (R-O7OR-1) |
| 2 | The exact obstruction at `L = 20000` | **PASS** |
| 3 | Every exact computation: verifier rerun and independent recomputation | **PASS with repairs** (R-O7OR-4, R-O7OR-5) |
| 4 | Imports at their audited scopes, in repaired form | **PASS with repairs** (R-O7OR-2) |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Recommended next packet follows from the proved facts | **PASS** |
| 7 | Scope: O7 OPEN, E27 label, no milestone claim, `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 8 | The verifier: counts, fatality, exact parsing, non-vacuity, mutations | **PASS with repairs** (R-O7OR-1, R-O7OR-3, R-O7OR-6) |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** (R-O7OR-2) |

## Repairs made (applied in the packet note §9 and its verifier)

- **R-O7OR-1.** Theorem 2's "no pointwise statistic can certify" is narrowed
  to what is proved (the Berry-Esseen upper-tail lower bound is useless for
  `z > 10^4`); an upper bound for every `psi` would prove the remaining open
  joint statement.
- **R-O7OR-2.** Theorem 3's threshold direction: `U_w` is an upper bound of
  `ell*_w`, so `Pr_S[A < U]` does not bound `Pr_S[A < ell*]`. Repaired with
  `t = phi_g(w_1) - (6/5) sd_g(w_1)/isqrt(n_L) <= ell*_{w_1}` from Theorem QT;
  `z_S in [-2223/1000, -2222/1000]`, `Phi(z_S) >= 118/10000` and
  `(L-2)(Phi - eps) > 7/8`. The old numbers (`z_S in [-2123/1000,
  -2122/1000]`, `155/10000`) are true at the old `U` and are kept only as a
  recorded superseded step.
- **R-O7OR-3.** `c >= u_g(w,7/8)` is certified at the correct argument
  `-z_U <= (11/10)(isqrt(n)+1)/isqrt(n)` (the verifier checked only
  `Phi_hi(11/10) < 7/8`); the `23/20` variant needs the sharper
  `399/1000` for `1/sqrt(2 pi)`.
- **R-O7OR-4.** The packet verifier's `phi` now includes the zero of a
  truncated shift (odd `K_L`, `k = K_L - 1`); no effect at `L = 20000`.
- **R-O7OR-5.** The packet verifier's docstring `z` bracket corrected to the
  pinned `[2000494, 2000498]`.
- **R-O7OR-6.** The packet verifier's blocks [E] and [I] updated to the
  repaired statements (QT threshold; `w_lo <= w` with `w_lo` built from
  `b_lo`), count `4420 -> 4432`.

## 1. Item 1: the multi-coordinate lower-orthant bound

**The exact statement attacked.** At the two-run pair
`S_L = A^{L+5}C` (`h = L+6`), `g_L = A^{L+12} C A^{L-2} C`
(`m = 2L+12 = 2h`), `L = 20000`, `n = n_L = 4 B_L^4 (B_L+3) =
410245525631200707804160`, the box criterion `(6.1)` and the quantile form
`(M0) u_g(7/8) < v_S(1/8)` ([x10-o7-sparse-506.md](x10-o7-sparse-506.md)
Lemma 3, R-O7SP-9/R-O7SP-10; [x10-o7-quant-506.md](x10-o7-quant-506.md)
§3.3). The `L+2 = 20002` coordinates are the windows of `T(g)`, in four
exchangeable types: `A^L`, the `L-2` middle `w_j`, the two ends `w_0`,
`w_{L-1}`, and `B = C A^{L-2} C`.

**Theorem 1 (pointwise domination).** Checked line by line: the shift
identities are mw Lemma 2.1 and Corollary 2.2 (imported audited,
R-O7MW-1--6), `delta_w in {-2,...,2}` covers `w_j` (`{-1,0,1}`) and `B`
(`{-2,...,2}`), `f` is monotone in the exponent on the untruncated part, and
`phi(k) = min_{|d|<=2} f(k+d) <= F_w(Y)` is per read and per window, so the
containment needs no independence and no moment hypothesis. The final
sentence is a criterion: if `c >= ell*_w` for all `w` and
`Pr_S[A_phi >= c] > 1/8`, then no box exists. Its chain
`Pr_S[I] <= Pr_S[A >= ell] = ... <= Pr_S[A_phi >= max ell*] <=
Pr_S[A_phi >= c]` is correct (`I` is a box with lower sides `ell_w`, so
`I subset {A >= ell}`; `ell_w <= ell*_w` is qpair Lemma 3.1, narrowed
R-O7PQ-1, applied per coordinate). Verified at `L = 2, 3, 4` exhaustively
over every read and every window.

**Theorem 2 (the exact obstruction).** The inequality is correct and
reproduced: `a = c - mu_S(A^L) > 0` with `a/eta_L` in
`[8.30361e-13, 8.303611e-13]`, so `a > 5.57e-978`; `h_min = [a s^2 +
(w-b)^2]/(s^2 w)` with `w = sqrt(b^2+s^2 a)` is the exact minimum of
`h(x) = (a+x)/(b+s sqrt x)` (the critical point `t = (w-b)/s` satisfies
`s t^2 + 2 b t - s a = 0` because `w^2 - b^2 = s^2 a`), and the exact check
`a_lo s^2 + (w_lo-b_hi)^2 > 10^4/isqrt(n) s^2 w_hi` holds with
`lhs/rhs` in `[29.8917, 29.8918]` (the note says about 30).

**The repair.** The note's inference "Hence no pointwise-domination
statistic can certify the orthant" is not proved (R-O7OR-1). What is proved
is `z > 10^4` for every such `psi`, which makes the Berry-Esseen lower bound
for the upper tail `Phi(-z) - eps` useless (`Phi(-10^4) < 10^{-4000}`). The
note's own criterion needs `Pr_S[A_phi >= c] > 1/8`; since `A_psi >= c`
implies `A >= c >= ell*`, a proof of `Pr_S[A_psi >= c] <= 1/8` for every
`psi` would prove `Pr_S[A >= ell*] <= 1/8`, which is exactly the joint
statement the note itself records as open. The note now says this.

**What the note does and does not give.** It does not bracket the joint
orthant mass `Pr_S[A >= ell*]` from either side, and it gives no
uniform-in-`L` result (every computation is at `L = 20000`, `n = n_L`). The
one imported uniform statement is m0pair's inert upper side (`L >= 25`) and
quant's Theorem HC (`L >= 20000`). Nothing beyond that is claimed, and the
`L = 20000` instance is explicitly labelled a single instance of the box
criterion, not O7.

## 2. Item 2: the exact obstruction at `L = 20000`

Independently recomputed with my own code (see §10 below): the exact
inequality of Theorem 2 holds with the factor `29.89`, and every displayed
value of the note's §3 table reproduces to the note's own bracket:
`eta_L in [6.71786e-966, 6.71787e-966]`;
`mu_x(w)/eta_L`, `sd_x(F_w)/eta_L` for the four window types under both
truths (the note's eight rows);
`E[phi]/eta_L in [-1.258910e-11, -1.258900e-11]`,
`sd_S(phi)/eta_L in [3.547670e-6, 3.547680e-6]`,
`c/eta_L in [-1.508600e-12, -1.508590e-12]` (`c = U_B` is the largest),
`z^2 = n(c-E[phi])^2/Var[phi]` in `[4.001981e12, 4.001982e12]`
(`z ~ 2.000496e6`), `D_A/eta_L in [-2.723960e-18, -2.723950e-18]`,
`D_M/eta_L in [-2.212530e-18, -2.212520e-18]`, both negative.
The `mw` cross-checks also reproduce: `D_A` signs at `L = 398, 420, 465,
576`, the negative `w_1` shift at `420` and `465`, and the best positive shift
at `465` in `[1.284, 1.285]`.

## 3. Item 3: exact computations

- The packet verifier was rerun: `OK (4432 exact checks)`, about 1m55s
  (the note's "about 2.3 minutes" is a different machine's figure; not a
  claim to repair), under a 1.5 GB address-space limit.
- Independent recomputation (`verify_506_x10_o7_orthant_audit.py`, no
  shared code): the pair data; `P_d` by the direct convolution and by the
  coefficient recurrence at `L = 2..12`; the per-read moments by a
  descending exact Horner accumulation in base 59 and 59^2, cross-checked
  by the closed full-sum identities (`1120^L` for `d = 0`, `0` otherwise;
  `66140^{L-d} 3540^d` for the second moment) and by a second decomposition
  of the base-59 tail; the window profiles by brute force at `L = 2..40` and
  by an independent overlap count at `L = 20000`; the eight window moments;
  `E[phi]` and `Var[phi]` with the exact minimum `phi` (zeros of truncated
  shifts included); `c`; the Theorem 2 inequality; and the repaired union
  bound. All pins passed.
- **Repairs.** The packet verifier's docstring gave `z in
  [1.985512e6, 1.985515e6]` where the pinned value is `z in [2000494,
  2000498]` (R-O7OR-5), and its `phi` missed the zero of a truncated shift
  for odd `K_L` at `k = K_L - 1` (R-O7OR-4); neither affects any value at
  `L = 20000` (`K_L = 800` is even).

## 4. Item 4: imports

Every import was checked against its audited scope, in repaired form:

- mw Lemma 2.1, Corollary 2.2, Lemma 3.3, Lemmas 4.1--4.3 and the profile
  table: used as repaired R-O7MW-1--6; the shift identities are used
  exhaustively at `L = 2, 3, 4` here.
- m0pair Lemma 1 (`eta_L < min_w p_g` for `L >= 25`, R-O7MP-7) and Theorem D
  (the single-coordinate obstruction at `L = 20000`): the inert side is
  used at `L = 20000` and the obstruction only as context.
- qpair Lemma 3.1 (R-O7PQ-1): used only in its two established
  conclusions, not the withdrawn joint one.
- sparse Lemma 3 (R-O7SP-9/R-O7SP-10): the box normal form and the quantile
  equivalence at the inert upper side; used for the `(6.1)`/`(M0)` relation.
- quant Theorem HC: used only as the closure of the second-moment route;
  R-O7Q-2's unproven middle-window step is part of its audited form and is
  now acknowledged in the note's §5 and §8.
- be Theorem QT (R-O7BE-1--4): **used in the wrong direction** in the
  original Theorem 3 - QT is a *lower* bound on `u_g(w,7/8)`
  (`u_x >= mu_x - z sigma_x/sqrt n`), not an upper bound. This is R-O7OR-2;
  the repaired Theorem 3 uses QT in its correct direction. The upper-bound
  direction used for `c` is the reverse Berry-Esseen inequality
  (R-O7OR-3), which is not QT.
- anti2/anti3/anti6 positive range and the `L = 465` failure: unchanged and
  used only as recorded state.

No claim removed by an earlier audit was reintroduced (Theorem Q and
Corollary M0-7 stay withdrawn; the joint `Pr_g[A >= ell*] >= 7/8` is not
used).

## 5. Item 5: failed approaches

The note's §8 records: the pointwise-dominating statistic (obstructed by
Theorem 2 as repaired), the union bound (obstructed by Theorem 3 as
repaired), the second-moment route via `(H-cov)` (closed by Theorem HC),
the single-coordinate witness route (m0pair Theorem D), and the marginal
lower bound at `u_g(w,7/8)`, the Hellinger/TV route and the
product-of-marginals comparison (recorded as invalid or closed at their
scopes in m0pair §8 / R-O7MP-2 / R-O7MP-3 and not retried). None is used in
a proof. The union bound appears as the object being obstructed, not as a
certificate.

## 6. Item 6: recommended next packet

The recommendation is (a) an exact two-coordinate Berry-Esseen bound for the
binding pair `(B, A^L)` with the exact 2-D moments, to bracket the joint
`Pr_S[A(B) >= ell*_B, A(A^L) >= ell*_{A^L}]`, or (b) a min-over-`L`
comparison for the `L-2` exchangeable middle windows, "which is the term
that makes the union bound fail". Both follow from the proved facts: a
multi-coordinate joint lower bound is exactly the remaining object, anti5
Theorem 1 (audited, repaired R-O7A5-1--6) supplies a 2-D Berry-Esseen
bound with explicit constants, and the exact 2-D moments are computable with
the same `G_d`/`G2_d` machinery plus the cross term `E[F_w F_{w'}]`. The
recommendation claims no result.

## 7. Item 7: scope

Exactly `epsilon = 1/20`; the two-run pair only; `n = n_L` for every finite
computation; O7 stays **OPEN**; E27 keeps its label; milestone 2 is not
claimed; no general lower bound is claimed. There is no `axiom`, `sorry` or
`admit` in the note or the verifier (checked by exact word search).

## 8. Item 8: the verifier

**What is good.** Every block count is asserted, every failed check raises
`SystemExit` (fatal), no text is parsed (no substring tests at all), the
arithmetic is exact integers and `Fraction`s, and the checks are
non-vacuous overall.

**What needed repair.** R-O7OR-4 (the `phi` zero), R-O7OR-5 (the docstring),
R-O7OR-6 (block [E] rewritten to the repaired Theorem 3, and the explicit
`w_lo <= w` monotonicity input in block [I]: the original `w_lo` was built
from `b_hi`, so `w_lo <= w` was not guaranteed and in fact fails with the
original code - the check is now built from `b_lo`).

**Mutation testing (17 mutations, 10 killed, 7 survivors).** Statement-level
mutations were applied textually and the affected block rerun.

```
m1  phi drops the negative-beats-positive rule     KILLED   [G] mixture mean L=4
m2  phi only over |d| <= 1 in the enumeration       KILLED   [G] domination L=3
m3  quantile check at 23/20 instead of 11/10        KILLED   [D] Phi(11/10) < 7/8
m4  error term dropped (eps = 0)                    SURVIVED slack in [D]: eps is not load-bearing there
m5  eta lower pin shifted                          KILLED   [A] eta lower pin
m6  window mean without 1/|x|                       KILLED   [C] mean pin AL_S
m7  union bound with L instead of L-2               SURVIVED L > L-2 still passes (slack)
m8  z_S with the upper sd bracket                   SURVIVED the [-2.123,-2.122] pin is 1e-3 wide
m9  h_min check weakened by 10^3                    SURVIVED the factor-10 check carries the claim
m10 s^2 = eta instead of 2 eta                      SURVIVED the exact constant 2 is not pinned
m11 phi Horner base 58                              KILLED   [B] phi Horner = direct
m11b phi Horner comparison made tautological        SURVIVED (a tautology is not a check; m11 is)
m12 D_A sign table flipped at 398                   KILLED   [F] D_A sign L=398
m13 domination check with the wrong inequality      KILLED   [G] domination L=3
m14 shift range widened to [-3,3]                   SURVIVED no read has |shift| = 3
m15 sqrt(n) dropped in z^2                          KILLED   [D] z pin
m16 block E one-window union bound                  KILLED   [E] union bound obstruction
```

The survivors are all weakened pins, not false claims; they are recorded
because they show which exact constants the verifier does not pin (`s^2 =
2 eta`, the `[-2,2]` shift range, the `L-2` factor, the width of the `z_S`
pin, the error term in [D]).

## 9. Item 9: the gap-map update

The O7 entry addition is labelled "(2026-12-21, `o7orthant` packet;
unaudited)", states no proved O7 result, and upgrades no label (O7 remains
OPEN, E27 keeps its label). One value was wrong: the entry recorded
`z_S(w_1) in [-2173/1000, -2172/1000]`, which is neither the note's literal
`[-2123/1000, -2122/1000]` nor the repaired `[-2223/1000, -2222/1000]`; it is
corrected in place (the stale values are quoted in the entry) by this audit,
and the AUDIT-STATUS is added. The entry's `(H-cov)` and `(M0)`/`(6.1)` OPEN
statements are accurate.

## 10. What this audit recomputed independently

`verify_506_x10_o7_orthant_audit.py` uses no code from the packet verifier.
Its methods differ:

- `N_k = [z^k] (19+z)^{L-d}(1+59z)^d` is built by scattering
  `C(L-d,i) 19^{L-d-i}` over `j = 0..d`, and the sums over `k` are exact
  Horner accumulations in base `59` and `59^2` over the tail `k > K_L`,
  with the full sums checked against the closed values `1120^L`,
  `66140^{L-d} 3540^d`, and the coefficient sum against `20^{L-d} 60^d`;
- the base-59 tail is recomputed by a second decomposition (the
  partial-binomial form over `i`);
- the Hamming profiles are verified against brute force at `L = 2..40` and
  recomputed at `L = 20000` from `d(r) = cX(r) + cW - 2 overlap(r)`;
- `phi(k)` is the exact minimum over the five shifts with the zeros of
  truncated shifts included;
- `c >= u_g(w,7/8)` is certified by the reverse Berry-Esseen inequality at
  the exact argument `(11/10)(isqrt(n)+1)/isqrt(n)`, not at `11/10`;
- Theorem 3 is verified in the repaired form: `t <= ell*_{w_1}` from
  Theorem QT at `z = 6/5`, `z_S in [-2223/1000, -2222/1000]`
  (`z_S ~ -2.222609`), `Phi_lo(z_S) = 0.01183` and
  `(L-2)(Phi_lo - eps_S) ~ 236.5 > 7/8` (the literal-threshold version gives
  `z_S ~ -2.122609` and is recorded as `z_S <= -2122/1000` as well).

Every check is exact, and every block count is asserted.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7OR-1--R-O7OR-6; O7 remains OPEN, E27 keeps its label)
