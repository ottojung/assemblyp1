# X10 O7 sparse audit: the lower-tail theorem, quantile form and width-`L` noisy certificate reproduce; the far-mass truth, the atom-sum scope, the zero-mass direction, the second-moment base and the (W) maxima are repaired

Status: **independent audit; PASS with repairs R-O7SP-1--R-O7SP-10,
2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7sparseaudit-20261218`, based on
`origin/research/506-s50-o7sparse-20261218` at `b7aa329f` with
`origin/optimal-noisy` merged in. It audits
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) (packet verifier
[verify_506_x10_o7_sparse.py](verify_506_x10_o7_sparse.py), `319` exact
checks) at the scale of its own claims. It does **not** settle `(6.1)` for
any `L`, does not prove Lemma W, does not close O7 (O7 stays **OPEN**, E27
keeps its label), proves no general lower bound and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md); the
box normal form LLT-1, the Hellinger criterion LLT-2 and the per-read law
LLT-3 in [lemmaw-llt-506.md](lemmaw-llt-506.md) (R-LLT-1--R-LLT-7, R-J5); the
coefficient saddle, `(6.1*)` and Corollary S4 in
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) (R-SAD-1--R-SAD-8); the exact
support J1 in [x10-o7-joint-506.md](x10-o7-joint-506.md) (R-J1--R-J4); the
band reduction and the marginal obstruction in
[x10-o7-anti-506.md](x10-o7-anti-506.md) (R-A1--R-A5, R-V1--R-V4);
`(H-cov)` and M1--M5 in [lemmaw-multi-506.md](lemmaw-multi-506.md)
(R-AUD1--R-AUD7); the exact sweep of [x10-o7-anti2-506.md](x10-o7-anti2-506.md)
(R-O7A2-1--R-O7A2-9) and [x10-o7-anti3-506.md](x10-o7-anti3-506.md)
(R-O7A3-1--R-O7A3-5); the box reduction of
[x10-o7-anti4-506.md](x10-o7-anti4-506.md) (re-checked in
[x10-o7-anti5-506-review.md](x10-o7-anti5-506-review.md)); the `L = 465`
refutation of [x10-o7-anti6-506.md](x10-o7-anti6-506.md) (R-O7A6-1--R-O7A6-6);
the uniform-in-`L` brackets and Theorem 2 of
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) (R-O7A7-1--R-O7A7-14); `B_L`,
`n_L` in [lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2
(R-NEAR-1--6).

Companion verifier of this audit:
[verify_506_x10_o7_sparse_audit.py](verify_506_x10_o7_sparse_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
with any other 506 verifier; `OK (1034 exact checks)` in about 283 s, peak
RSS 63 MB; `--only=BLOCKS` runs a subset, `--long` adds the `L = 5000`
atom-sum instance of block [E], about 6 min more).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<overall **PASS with repairs** R-O7SP-1--R-O7SP-10 (O7 remains OPEN, E27 keeps its label); the lower-tail theorem, the quantile form, the TV criterion and the width-`L` noisy certificate are correct; the repairs concern the proof of the binomial domination, the exact far-mass truth, the `L >= 5000` scope of the atom-sum bound, the direction of the zero-mass inequality, the second-moment base (and the 484 deconvolution certificate), the (W) evidence maxima, and two scope/convention details of the quantile lemma>>

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem 1 (Lemma 2.2) and Lemma 2.1, far mass at `L = 1000` | **PASS with repairs** (R-O7SP-1, R-O7SP-2) |
| 2 | Lemma 2.3, entrance pmf, atom-sum mean, `n_L T_L` thresholds | **PASS with repairs** (R-O7SP-3) |
| 3 | Lemma 3.1 (quantile form) and the toy checks | **PASS with repairs** (R-O7SP-9, R-O7SP-10) |
| 4 | Theorem 4.1, Propositions 4.2 and 4.3 | **PASS with repairs** (R-O7SP-4) |
| 5 | The missing lemma (W) and its evidence | **PASS with repairs** (R-O7SP-7) |
| 6 | Theorem 5.3 and the width-`L` spectrum | **PASS with repairs** (R-O7SP-5, R-O7SP-6) |
| 7 | Section 6, what changes | **PASS** |
| 8 | Scope | **PASS** |
| 9 | The packet verifier | **PASS with repairs** (R-O7SP-8) |
| 10 | The gap-map update | **PASS with repairs** (the O7 pointer's concentration sentence and maxima are corrected) |

The note has no verdict table of its own (it is a research note); the rows
checked are the theorem displays of Section 0, every lemma and theorem
statement of Sections 2--5, the block list of Section 7 and the ledger of
Section 8.

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 and E27 entries of
the gap map, the target note, its verifier, and the earlier notes it cites
with their repairs in force (R-O7A7-1--14, R-O7A6-1--6, R-O7A5-1--6,
R-O7A2-1--9, R-O7A3-1--5, R-J1--J4, R-A1--A5, R-V1--V4 for the `x10-o7-*`
family; R-LLT-1--7, R-CH-1--9, R-MU-1--9, R-SAD-1--8, R-AUD1--7, R-NEAR-1--6
for the audited imports), and the imports the note uses: (JLLT) LLT-1--3,
(JC) `|F| <= eta_L`, (JMU), (JSAD) S2--S3 and Corollary S4 at `L >= 10^5`,
(JA2/JA3) the sweep, (JA4) the box reduction, (JNEAR) `B_L`, `n_L`.

I re-derived every statement by hand and wrote an independent exact verifier
with a different internal route from the packet: the per-read law is a
four-letter enumeration of the true substitution kernel at `L = 4,5`
(the packet enumerates a `0/1` mismatch pattern), the polynomials
`(19+z)^{L-d}(1+59z)^d` are built once and cached (the packet builds them per
call), the atom sums are one exact `Fraction` per `d` with a factored
denominator, logarithms are rational atanh brackets, `e^{-v}` upper bounds are
`(1+v/m)^{-m}` for explicit `m`, and the threshold/minimum certificates are
integer or `Fraction` comparisons. No line of the packet verifier is imported
or copied.

## 2. Item 1: Theorem 1 (Lemma 2.2), Lemma 2.1 and the far mass (PASS with repairs)

**Lemma 2.1 (domination).** Correct. With `d` sites at `59/60` and `L-d` at
`1/20`, the coupling gives `Bin(L-d,1/20) <= k <= Bin(L-d,1/20) + d`. My block
[B] compares the exact CDFs at every threshold for `L = 4,5,6` and every
`d`, both directions.

**Lemma 2.2 (Theorem 1).** The statement is correct: every site of a read has
mismatch probability `1/20` (common) or `59/60` (`d`-site), so a sitewise
coupling gives `k >= Bin(L,1/20)` and `Pr_x[k <= K_L] <= Pr[Bin(L,1/20) <= K_L]
<= exp(-L D(K_L/L || 1/20))` by the imported lower-tail Chernoff
(`K_L <= L/20`).

- **R-O7SP-1.** The displayed proof says the inequality follows "by
  Lemma 2.1", but the lower bound of Lemma 2.1 does not give it:
  `Pr[Bin(L-d,1/20) <= K] >= Pr[Bin(L,1/20) <= K]` for `K <= L` (fewer trials,
  larger CDF), so the intermediate step goes the wrong way. The conclusion is
  true (sitewise coupling, or the upper bound `k <= Bin(L-d,1/20)+d` with
  `Pr[Bin(L-d) <= K-d] <= Pr[Bin(L) <= K]`). The proof is corrected in the
  note.

**The exact far mass at `L = 1000`, `w = A^L`.** My exact computation gives
`Pr_S[k > K] = 0.938884445899...` and `Pr_g[k > K] = 0.938882535724...`
(profiles `(6,1000)/1006` and `(13,1998,1)/2012`). The note's displayed
`0.938884...` is the `S`-side value.

- **R-O7SP-2.** Theorem 1's display did not name the truth; it now says
  `x = S_L` and records the `g_L` value. The packet verifier computes only
  the `S` side and asserts `> 9/10` only (R-O7SP-8).

The proof uses only Lemma 2.1 and the imported standard Chernoff bound, as
stated (after R-O7SP-1).

## 3. Item 2: Lemma 2.3 (entrance pmf, atom sum, thresholds) (PASS with repairs)

**`T_L = P_0(K_L+1)` and the point-mass Chernoff.** Verified exactly for
`L = 4, 100, 465, 600, 1000, 2000`; the point-mass Chernoff is valid on both
sides of the mean (imported standard).

**The atom-sum mean bound.** `E_x[sum_j 59^{-j} N_j] = n sum_j 59^{-j}
P_x(K+1+j)`. With the anti7 consecutive-ratio bound `r = 27/20`, the geometric
tail is `(r/59)/(1-r/59) = 1.02281... <= 1.023`; for `d = 0` the exact `P_0`
ratio at the entrance is `(L-K-1)/(19(K+2)) <= 25/19`, giving
`1121/1096 < 1.023`. For `d = 1,2,3` the `G_d <= 9/10` bracket of anti7
Lemma 3.3 (R-O7A7-5) gives `(9/10)(1180/1153) = 0.9209 < 1.023`. So
`<= (103/100) n_L T_L` holds **for `L >= 5000`** (the scopes of anti7
Lemmas 3.1 and 3.3).

- **R-O7SP-3.** The lemma was stated without an `L` scope. The scope is
  necessary: the exact per-`d` atom sums are `1.998...` at `L = 10` and
  `1.606...` at `L = 25`, above `103/100` (my block [E]; note also
  `G_1 = 1.982 > 9/10` at `L = 10`). At `L = 5000` the maximum is
  `1.021649... <= 1.023` (long run). The scope `L >= 5000` is added.

**The thresholds.** `n_L T_L <= 1` at `L = 67603`, `<= 1/5` at `70000`,
`<= 10^{-5}` at `80000` are exact integer comparisons
(`n_L C(L,K+1) 19^{L-K-1} <= bound * 20^L`), and all pass. The boundary
certificate plus monotonicity is valid: `n_L T_L <= 5121 L^5 e^{1-L/888}` by
`n_L <= 5121 L^5`, `D >= 1/888 - 1/L` (Lipschitz on `[1/30,1/20]`), and
`L^5 e^{-L/888}` is decreasing for `L >= 4440`, so the bound at `67603`
(`<= 1`, in fact `1.7e-5`) covers every `L >= 67603`. The claims are far from
tight: the exact `n_L T_L` at `50000` is `0.157293...`, matching anti7's
`0.157` import. The packet verifier's monotone step is weaker than this
argument (it does not cover `[67603,70000]` without the `L^5 e^{-L/888}`
monotonicity); the thresholds themselves are valid.

## 4. Item 3: Lemma 3.1, quantile form (PASS with repairs)

The proof is correct: for fixed `ell`, `{ell : Pr_g[A >= ell] >= 7/8}` is a
down-set with maximum `u_g`, `{ell : Pr_S[A >= ell] <= 1/8}` is an up-set with
minimum (or infimum) `v_S`, and an `ell` exists iff the two meet. Eight toy
laws (including ties, degenerate laws, gaps in the support and both signs)
agree between the witness search and the quantile test in my block [F].

- **R-O7SP-9.** (JA4), quoted for the upper-box-inert hypothesis, is
  anti4 Lemma 2.1 at `L = 465`; the general-`L` use is conditional on
  `min p_g > eta_L`, and the import parenthetical now records the scope.
- **R-O7SP-10.** `v_S(b) = min{ell : Pr_S[A >= ell] <= b}` need not exist: if
  the tail at the top atom exceeds `b`, the set is an open interval and its
  infimum is not usable. Counterexample checked exactly:
  `P_g = [(0,1/8),(1,7/8)]`, `P_S = [(0,1/4),(1,3/4)]` has no witness, yet
  `u_g = 1` equals the infimum. The lemma now defines `v_S` as the minimum
  when attained and `(max supp) + 1` otherwise, the convention the toy check
  already used.

## 5. Item 4: Theorem 4.1, Propositions 4.2 and 4.3 (PASS with repairs)

**Theorem 4.1.** Correct: for any box, `P_S[I] >= P_g[I] - TV > 7/8 - 3/4 =
1/8` contradicts `P_S[I] <= 1/8`.

**Proposition 4.2.**

- **R-O7SP-4.** The displayed inequality `Pr_x[A(w)=0] <= Pr_x[no read is
  far]` is false: `{no far read}` is contained in `{A(w) = 0}`, so the
  inequality goes the other way, and the claimed upper bound fails for
  `n >= 60` (one atom at `j = 0` and 59 at `j = 1` cancel exactly). What is
  true: `Pr[A = 0] >= (1-t_x)^n`, and the no-far probability tends to `0` for
  `n(1-e^{-LD}) -> infinity` (in particular at `n = n_L`, where both factors
  diverge). The concentration route `Pr[A_T = 0] -> 1` is therefore **not
  excluded**, and the note no longer says it is. Whether `Pr[A_T = 0] -> 0`
  (or `-> 1`) is not decided here.

**Proposition 4.3.** Correct as imported: Corollary S4 gives `n_L h^2 >= 27 L`
for `L >= 10^5` (R-O7A6-6 scope), so the Hellinger criterion of LLT-2 cannot
be met. The `L >= 10^5` scope is added in the proposition text; the vector
statement is inherited by monotonicity of Hellinger under pushforward.

## 6. Item 5: the missing lemma (W) and its evidence (PASS with repairs)

(W) is explicitly unproved, and the note says so; the evidence is labelled
evidence only. The `j = O(1)`, `L = 60000` input is labelled imported from
anti7 [H] (R-O7A7-13 for the conjectured comparison), not proved here.

- **R-O7SP-7.** The five exact maxima were computed over
  `j <= min(L-K-1, 4L) - 1` (off by one). Over the stated range they are
  `8.596` (`L = 10`, `j = 9`), `8.752` (`25`, `j = 23`), `8.814` (`60`,
  `j = 57`), `8.832` (`100`, `j = 95`), `8.845` (`200`, `j = 191`), checked
  exactly in my block [G]; the displayed values are exactly the maxima over
  the shorter range. The ledger's `<= 8.8` becomes `<= 8.85`. The companion
  verifier does not check these maxima at all; the audit verifier does.

## 7. Item 6: Theorem 5.3 and the width-`L` spectrum (PASS with repairs)

**The exact masses and gap.** `q_S = (19/20)^L 2(L+342)/(57m)`,
`q_g = (19/20)^L (114L+42124)/(3249m)`,
`q_g - q_S = (56/57)^2 (19/20)^L/m` are verified from the profiles at
`L = 4..12` and by full enumeration over all reads at `L = 4,5` (my block
[H]). The top-lag `CC` cell `q_S = (L+118)/(3600(L+6))`,
`q_g = (L+1686)/(3600(L+6))`, gap `98/(225(L+6))` is verified at
`L = 2,4,10,25,60`.

**The noisy `z^2` certificate.** Correct: `z^2 <= 15.2 n (19/20)^L/L^2 < 1`
for `L >= 594` at `n <= 5121 L^5`; the exact certificate
`15.2 * 5121 * 594^3 (19/20)^594 < 1` holds and `L^3 (19/20)^L` decreases from
`L = 59`.

- **R-O7SP-6.** The displayed intermediate `q_S >= ... >= (19/20)^L/114`
  gives only `26.55 n (19/20)^L/L^2`, not `15.2`. The `q_S >=
  2L/(57m)(19/20)^L` bound gives `13.275... n (19/20)^L/L^2`, and
  `1/(1-q_S) <= 8/7` at `L >= 594` completes `15.2`. The conclusion is
  unchanged; the display is corrected.

**The second moment.**

- **R-O7SP-5.** At a `d`-site the factor of `59^{-2k}` is
  `1/60 + (59/60)/59^2 = 1/59`, not `59/60 + 1/(60*59^2)` (match and
  mismatch are swapped). Hence `E_S[T_w^2] = V''^L sum_d p_S(d)(B_0/A)^d`
  with `B_0 = 1/59`, and `Var_S >= c_L V''^L - 1` with
  `c_L = (12 + 2L/(59A))/m`. The note's `Var_S >= V''^L - 1` is false, first
  at `L = 8` (`Var = 0.487289... < V''^8 - 1 = 0.529202...`; it holds at
  `L = 7`, `0.470204... >= 0.450130...`), and also at `484`, where
  `c_484 V''^484 - 1` is about `V''^484 - 1` divided by `33.5`. The
  deconvolution certificate is kept: with the exact
  `Delta^2 = (56/57)^4 (19/20)^{2L}/m^2` it holds for every `L >= 162`
  (`162` checked, `161` fails), in particular at `484`; with the cruder
  `Delta^2 <= 1/m^2` it holds from `L = 559` (`558` fails), not `484`.

**Imported cells.** `Psi_lag` at `2^43 N*` (Theorem TopLag) and the top triple
at `2^15 N*` (Theorem TriLag) are marked imported audited, and the order-2/
order-3 obstructions are marked imported audited. The conclusion is stated as
an obstruction for this family of checks, not as a lower bound.

## 8. Item 7: Section 6, what changes (PASS)

- The anti7 heuristic correction is a premise correction only: `t_x` in
  `Pr[j] ~ t_x (4/5)^j`, `n t_x -> 0` is the entrance pmf `T_L`, not the
  far-event mass (which tends to `1`). No merged theorem is touched.
- No merged statement is claimed changed or narrowed; the note's Section 6
  says so and the review confirms it (LLT-1 and saddle §5 use `(6.1)`
  conditionally, and the positive ranges are imported).
- The width-`L` obstruction is stated as "an obstruction for this family of
  checks, not a lower bound for the problem".
- O7 and E27 labels: O7 stays **OPEN**, E27 keeps `LABEL: OPEN`.

## 9. Item 8: scope (PASS)

- O7 stays **OPEN**; E27 keeps its label; `(6.1)` for `L > 600` stays
  **OPEN**; no leaf is upgraded; milestone 2 is not claimed complete.
- No claim removed by an earlier audit is reintroduced: `G_d <= 9/10`
  (R-O7A7-5), the `27/20` ratio (R-O7A7-3), the `L >= 10^5` scope of
  Corollary S4 (R-O7A6-6), the anti7 [H] ratios as an exact input with the
  comparison conjectured (R-O7A7-13), and the anti7 heuristic as a premise
  correction are used only in their repaired forms.
- No `axiom`, `sorry` or `admit` (the note is not Lean); exactly
  `epsilon = 1/20`; no other noise rate is considered.

## 10. Item 9: the packet verifier (PASS with repairs)

`python3 docs/research/verify_506_x10_o7_sparse.py` reruns
`OK (319 exact checks)` in 2.7 s.

**What it checks well.** The exact-rational identities are real: `P_d`
against a full four-letter enumeration ([A]), the profiles against a fixed
table and the second-difference profile ([A]), the mean identity ([A]), the
near-mass Chernoff (`1/(1+v) >= e^{-v}` is a valid stronger form) and the
far mass `> 9/10` ([B]), the point-mass Chernoff and the three `n_L T_L`
thresholds ([C]), the closed masses, gap, top-lag cell, brute-force second
moment and both obstruction thresholds ([D]), the toy quantile instances
([E]), and six genuine before/after mutations ([F]). Every value is compared
as an exact `Fraction` or integer; nothing is a substring test.

**Further mutations** (my runs; each must fail): the `S`-profile of `w_1`
`(12,2L)/m -> (12,2L+1)/m` (18 checks fail), the `d`-site mismatch
`59/60 -> 19/20` in `P_d` (76), the top-lag kernel `K -> 19/20` (29), the
`L_1` search exponent `L^3 -> L^4` (2), `V'' -> V'' + 1/100` (1), and
`near_mass` with `K -> K+1` (3). All are killed.

- **R-O7SP-8.** [B] asserts only the far mass `> 9/10`; it does not pin the
  displayed digits, so a wrong 6-digit display would survive. The (W) maxima
  of Section 4 are not checked at all (and were wrong, R-O7SP-7). The [C]
  monotone step is weaker than the argument of item 2 (the thresholds are
  nevertheless valid), and [D]'s `L_1' = 484` check tests the arithmetic of a
  chain whose variance step is false (R-O7SP-5; the 484 conclusion survives
  via the exact `Delta^2`). These are coverage remarks; the verifier is not
  vacuous.

## 11. Item 10: the gap-map update (PASS with repairs)

The E27 paragraph is accurate: it keeps the OPEN label and delimits the
shared `(P-sound)` self-check without upgrading anything. The O7 pointer
paragraph is labelled unaudited, upgrades no label, and its content matches
the note except for two sentences that inherited the note's defects: "the
concentration route to it fails" (R-O7SP-4) and the maxima `7.5, 8.3, 8.65,
8.73, 8.8` (R-O7SP-7). Both are corrected in the gap map, and an
AUDIT-STATUS quote for this audit is added to the O7 entry.

## 12. Repairs applied

In [x10-o7-sparse-506.md](x10-o7-sparse-506.md) (Section 9 records them) and
in the O7 gap-map entry:

- **R-O7SP-1** (Lemma 2.2 proof): the sitewise coupling instead of the
  unsupported intermediate bound; conclusion unchanged.
- **R-O7SP-2** (Theorem 1): the exact far mass is the `S_L` value
  (`0.938884...`); `g_L` is `0.938882...`.
- **R-O7SP-3** (Lemma 2.3): `L >= 5000` scope of the atom-sum bound (it fails
  at `L = 10, 25`).
- **R-O7SP-4** (Proposition 4.2, Theorem 4, failed approaches): the
  zero-mass inequality is `>=`, not `<=`; the concentration route is not
  excluded.
- **R-O7SP-5** (Theorem 5.3): the `d`-site second-moment factor is `1/59`;
  `Var >= c_L V''^L - 1`, not `V''^L - 1`; the deconvolution certificate
  keeps `484` via the exact `Delta^2` (crude: `559`).
- **R-O7SP-6** (Theorem 5.3 proof): the `15.2` constant comes from
  `q_S >= 2L/(57m)(19/20)^L`, not from `(19/20)^L/114`.
- **R-O7SP-7** (Section 4, ledger): corrected (W) maxima
  `8.596, 8.752, 8.814, 8.832, 8.845`, ledger `<= 8.85`.
- **R-O7SP-8** (Section 7): the verifier asserts the far mass `> 9/10`, not
  the displayed digits.
- **R-O7SP-9** (Section 1): the (JA4) scope `L = 465`.
- **R-O7SP-10** (Lemma 3.1): the `v_S` convention when the minimum is not
  attained.

No O7 status, label or imported theorem changed. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

## 13. Ledger

**Question.** Are the sparse-regime note's lower-tail theorem, quantile form, entrance-pmf
bounds, TV/concentration discussion, (W) evidence, width-`L` spectrum
certificate, Section 6 changes, labels and verifier correct and honestly
scoped?

**Result.** Yes with the repairs above. Independently reproduced: the read
law from a full four-letter enumeration; the window profiles and their second
difference; the mean identity; the stochastic domination of Lemma 2.1; the
near-event Chernoff bound for both truths; the exact far masses
`0.938884...` (`S`) and `0.938882...` (`g`) at `L = 1000`; the `T_L`
point-mass Chernoff and the three `n_L T_L` thresholds (boundary certificates
plus monotonicity, `n_L T_L = 0.157293...` at `50000`); the `103/100` atom
constant for `L >= 5000` (failing below); the quantile criterion on eight toy
laws; the TV criterion; the width-`L` masses, gap, top-lag cell and
brute-force second moment; the noisy obstruction threshold `594`; the
corrected second-moment base and the `484` deconvolution certificate. The
false statements found are the proof step of Lemma 2.2, the zero-mass
inequality, and `Var_S >= V''^L - 1`; the (W) maxima were off by one; the atom
sum needs `L >= 5000`. `(6.1)` at the pair stays **OPEN** for `L > 600`; O7
and E27 are unchanged.

**Epistemic class.** Independent audit of a research note: exact finite
recomputation plus re-derived proofs. The audit promotes no label of the
target.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run pair
`S_L = A^{L+5}C`, `g_L = A^{L+12}C A^{L-2}C`; `B_L = 2L+12`, `n_L` with
`C0 = 1`; the audited imports at their scopes.

**Evidence.** [verify_506_x10_o7_sparse_audit.py](verify_506_x10_o7_sparse_audit.py)
(`OK (1034 exact checks)`, 283 s, 63 MB, no shared code), the packet
verifier rerun (`OK (319 exact checks)`), the six additional mutation runs,
and the repairs of Section 12.

**Failed approaches.** In my first drafts: a kernel that assigned the letter's
own substitution probability instead of the match probability for `a = b`
(fixed), a per-call polynomial rebuild that was unusably slow (fixed by
caching), and a `Var >= V''^L - 1` check that used the target's wrong `B`
before I re-derived the per-site factor (fixed). In the target: the Lemma 2.2
proof step, the zero-mass direction, the second-moment base, the (W) maxima,
the atom-sum scope and two quantile-lemma details.

**Recommended next packet.** As the note: prove (W), i.e. the pointwise
intensity ratio `|p_g(j)/p_S(j)-1| <= c/L` uniformly in `j` together with a
quantile-continuity lemma; or a direct comparison of the compound-Poisson
entrance laws; and `(H-cov)` in general via the middle-block DFT.

**Branch and commit.** `research/506-s50-o7sparseaudit-20261218`, based on
`origin/research/506-s50-o7sparse-20261218` at `b7aa329f` with
`origin/optimal-noisy` merged; this review, the audit verifier, the note
repairs and the O7 gap-map AUDIT-STATUS are committed there (signed).

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7SP-1--R-O7SP-10; O7 remains OPEN)
