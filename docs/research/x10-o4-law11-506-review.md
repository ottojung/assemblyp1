# Independent audit of the O4 law11 note: the weighted second-order bound `S_1 <= 1 + b_1^2/N` on `3 <= N <= 33670873` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-O4L11-1--R-O4L11-5**
(applied on this audit branch, Section 9). No general lower bound; no
milestone completion; `(Info-Upper)` stays a **conjecture** and `O4` stays
**OPEN**. Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. Session 50, 2026-12-19, branch
`research/506-s50-o4law11audit-20261219`, based on
`origin/research/506-s50-o4law11-20261219` (`26e257c2`) with
`origin/optimal-noisy` merged first. I did not write the audited note and I
did not reuse its verifier code; my verifier is
`verify_506_x10_o4_law11_audit.py` (written from the definitions, no shared
code).

Audit target: `x10-o4-law11-506.md` at
`origin/research/506-s50-o4law11-20261219` (`26e257c2`), companion verifier
`verify_506_x10_o4_law11.py`, and the O4 gap-map entry of
`m2-gap-map-506.md`.

Companion verifier of this audit: `verify_506_x10_o4_law11_audit.py`
(standard library only, exact integers and `fractions.Fraction`): the two
bulk laws enumerated from the substitution model, the cumulants from the
log-mgf series, the moment polynomials against exact powers, the weighted
identity of Lemma 11.1 exactly, the Riccati chain `G_k = w_k/(1+G_{k-1})`
and its alternating truncations, the ratio identity of Lemma 11.2 as an
exact rational identity, the majorant of Lemma 11.3 at every `k <= K_0` for
sampled `N`, the Bernstein certificate exactly, the Laurent coefficients,
`N_max`, the tail, the exact `N`-scaled certificate at every `N` in
`[200,4000]`, the base range `[3,199]`, and exact text pins of the note.
Default run: `OK: 21177 exact checks passed` (about 3.3 min: blocks
`A-F` 12947 in 63 s, `G` 7785 in 16 s, `H,I` 435 in 53 s, `J` 10 in 63 s,
`K,L,P` 138 in 0.5 s, run in chunks by `--blocks=`; peak memory about
30 MB, far below 1.5 GB). `--mutations`: 12 of 12 own
statement-level mutations caught.

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only), **computed
certified interval**, **computed float** (evidence only), **heuristic**,
**conjecture**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem 11.7 (weighted second-order bound): `S_1(N) <= 1 + 1225/N` for `gA_4`, `200 <= N <= 107994201411`, and `gT_4`, `200 <= N <= 33670873`; the chain of Lemmas 11.1, 11.3, 11.5, 11.6; the tail term; the monotone bound; `N_max` exact | **PASS with repairs** R-O4L11-1, R-O4L11-2 (the theorem and its exact range are correct and independently reproduced; the displayed monotone-bound derivation and the displayed certificate are wrong as written and are corrected in place) |
| 2 | Lemma 11.1 (weighted identity `S_1 = sum_k A_k rho(k+1)` for every `N >= 1`) | **PASS** (proof re-derived; identity checked exactly for `N = 1..12` in both forms with my own code) |
| 3 | Lemma 11.2 (chain facts), with (iii) imported audited and `t_2 <= G_k` at its scope | **PASS** (both laws: `w_k` increasing, the ratio identity exact, the lower bound, `t_2 <= G_k`; the imported Lemma 10.3 re-derived independently: `T^(even)_j <= G_k <= T^(odd)_j`, monotone in the depth `j`, termination `T^(k-1)_k = G_k`) |
| 4 | Lemma 11.3 (majorant, `N >= 200`, `0 <= k <= K_0`): the exact ratio, the hypotheses, the scope | **PASS with repair** R-O4L11-3 (the majorant `rho(k+1) <= rhoB(k+1)/(1+t_2(k+1)) <= Poly(k/N)` checked exactly at every `k <= K_0` for `N = 200, 201, 250, 400, 1000`, both laws, and every comparison step of the proof re-derived; the expansion display is wrong: `A_0 B_1`, not `B_1`) |
| 5 | Lemma 11.4 (moment evaluation), Lemma 11.5 (extension), Lemma 11.6 (tail from the imported monotonicity) | **PASS** (11.4: `E[X^r]` is a degree-`r` polynomial in `N`, checked against exact powers `N = 1,2,3,5`, `r <= 24`; 11.5: `Poly >= 0` on `[0,2]` by exact Bernstein coefficients and the extension argument; 11.6: `rho` nondecreasing and `rho(M) = N p_1/p_2` checked exactly, the tail bound dominating the exact tail at `N = 200, 201, 300, 500`) |
| 6 | The Bernstein-nonnegative majorant certificate: the polynomial identity and every coefficient exactly; nonnegativity implies the claim on the stated range | **PASS** (all Bernstein coefficients of `Q_0, Q_1, Q_2` on `[0,2]` nonnegative, the Bernstein form reproduces each `Q` exactly, and `Poly >= 0` on `[0,2]` with `X/N in [0,2]` gives the extension) |
| 7 | The negative statement: `c_0 = Poly(mu)-1 = 2.24*10^-10` (`gA_4`) `> 0`; the limit majorant at the mean equals `1` exactly; so `c_0 >= 0` for every polynomial majorant and this scheme must end | **PASS** (`W(mu) = rhoB_inf(mu)(rhoB_inf(mu)-1)` exactly, `G_inf(mu) = rhoB_inf(mu)-1`, `f_inf(mu) = 1` exactly; `c_0 = Q_0(mu)-1 > 0`; the truncation slacks at `mu` are strict: `(1-mu)Geo(mu) > 1`, `W_u(mu) > W(mu)`, `t_2(mu) < G_inf(mu)`, `4W^3 > 0`; the argument is complete for this scheme, not for all analyses) |
| 8 | Theorem 11.8 (base range `3 <= N <= 199` exact fixed point) and Corollary 11.9 (`Var_1 <= b_1^2/N`), the combination with Theorem 11.7, and the `(1,1)` entry of `(MI)` | **PASS with repair** R-O4L11-4 (Theorem 11.8: exact `S_1` on `[3,40]` and the fixed-point certificate on `[41,199]` recomputed for both laws, supremum at `N = 3`, `34^2 < sup(gA) <= 35^2`; Corollary 11.9's displayed proof is false as written and is replaced; the `(1,1)` entry also follows directly from Theorem 11.8 and Lemma Z2's lower half) |
| 9 | Scope: `(MI)` not proved for `j >= 2`; `(Info-Upper)` a conjecture; O4 OPEN; no leaf upgraded; milestone 2 not complete; no general lower bound; no new axiom, sorry or admit; exactly `eps = 1/20`; no removed claim reintroduced; Theorem 7.5 not used | **PASS** (Status, Section 8 and the Ledger keep all of these; exact text pins: no `sorry`/`admit`/`axiom`, no `0.999999931426`, no `2.191457`, no `1/Var`, no `nonincreasing`, no `--long j`; Theorem 7.5 appears only as retired; `(MI)` and O4 stated open) |
| 10 | The verifier: rerun; checks test the stated claims at the stated strength, not vacuous; mutations beyond its 11; exact text pins are parsing, not substring; every block failure fatal | **PASS with repair** R-O4L11-5 (rerun `OK: 10249 exact checks passed` in 78 s, `--mutations` 11 of 11 in 26 s; every `check()` failure raises, names are unique; deficiencies recorded: `[G2]`/`[G1 exact]` check the unscaled Laurent value, 4 pins are substring tests, `[D]` runs at `N < 200` outside Lemma 11.3's scope, and 5 further statement-level slackenings survive my probes) |

## 1. Method and scope

I read the target from scratch at `26e257c2` and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the law10 fix re-audit
(R-O4L10F-1--R-O4L10F-8; Theorem 10.9: the pointwise Riccati-majorant scheme
cannot close), law9 (R-O4L9-1--R-O4L9-5), law8 (R-X8-1--R-X8-6), law7
(R-X7-1--R-X7-6, Theorem 7.5 retired), law4 (R-X4-1--R-X4-12), law3
(R-X3-1--R-X3-11) and law1 (R-L1--R-L5) with their reviews, and the imports
they cite. Their repairs stay in force; the target reintroduces none of the
repaired statements (checked by exact text pins).

The target has a Status, Sections 1-9 and a Ledger, with no verdict table,
so I checked every claim of its theorem list (items 1-4 of the Status),
Sections 2-6, Section 8 and the Ledger.

Two independent computations matter below. First, the bulk laws: I
enumerate all `4^4` noisy words of a 4-window from the substitution model
(`K(a,a) = 19/20`, `K(a,b) = 1/60`) and count internal `(T,C)` edges. For
`AAAA` I get `(12949201, 10798, 1)/60^4` and for `TTTT`
`(12347649, 609102, 3249)/60^4`, matching Lemma 6.1. Second, the cumulants:
`kappa_1 = 1/1200`, `kappa_2 = 10793/12960000`, `kappa_3 = 1077901/1296000000`,
`kappa_4 = 23222289553/27993600000000` for `gA_4`, and
`kappa_1 = 19/400`, `kappa_2 = 65873/1440000` for `gT_4`.

## 2. Item 1: Theorem 11.7 (PASS with repairs R-O4L11-1, R-O4L11-2)

**The exact Laurent coefficients.** Writing
`E[Poly]-1 = c_0 + c_1/N + sum_{q>=2} c_q N^{-q}`, my own exact computation
(no shared code) gives

```
gA_4: c_0 = 2.24076272646843771...*10^-10, c_1 = 1200.77955050196791676..., K = 4.3022756687...
gT_4: c_0 = 3.57292422978468555...*10^-5,  c_1 = 21.940495472751398661..., K = 4.9440031369...
```

with `K = sum_{q>=2} max(c_q,0)/200^{q-2}`. The displayed values of the note
are correct to their last digit: `c_1(gA)` agrees with my exact value to
`7.7*10^-19` (the `%.15f` rendering of the nearest double differs earlier,
which is a display artefact, not an error). `c_0 = Q_0(mu)-1` exactly.

**The range.** `N_max = floor((1225 - c_1 - K/200 - T_0)/c_0)` reproduces
exactly: `107994201411` (`gA_4`) and `33670873` (`gT_4`). The monotone
certificate `c_0 N_max + c_1 + K/200 + T_0 <= 1225` holds at `N_max` and
fails at `N_max+1`; since `c_0 > 0` the bound increases in `N`, so
`[200, N_max]` is exactly the range of this certificate. The slack at
`N_max` is `3.9194...*10^-11` (`gA_4`) and `4.6845...*10^-6` (`gT_4`).
The exact `N`-scaled Laurent plus `T_0` is `<= 1225` at every `N` in
`[200,4000]` and at `N_max`, both laws.

**The tail.** `rho_0 = phi(s) e^{-sc} < 1` and `((N+1)/N)^2 rho_0 < 1` at
`N = 200` for both laws (`s = 2` for `gA_4`, `s = 1` for `gT_4`), so
`N(Np_1/p_2)e^s rho_0^N` decreases. The exact tail numerator
`sum_{k>K_0} a_k^2/a_{k+1}` is at most `(Np_1/p_2) P(X>K_0)` (exactly,
cross-multiplied) and `P(X>K_0) <= rho_0^N` at `N = 200, 201, 300, 500`.

**The repairs.** The proof's display `N(E[Poly]-1) = sum_q c_q N^{-q}` is
wrong (the series with these `c_q` is that of `E[Poly]-1`), and the
consequence is drawn in the wrong direction: the monotone bound is
`c_0 N + c_1 + K/200`, increasing in `N`, not "all three terms decrease"
(R-O4L11-1). The displayed `certificate(gA) = 6.0040053096...` is the bound
divided by `N` at `N = 200`, so it must be compared with `1225/200 = 6.125`,
not with `1225`; the unscaled bound at `N = 200` is `1200.801061...`
(`gA_4`) and `21.972361...` (`gT_4`) (R-O4L11-2). Neither repair changes the
theorem or its range.

## 3. Item 2: Lemma 11.1 (PASS)

The proof is correct: `A_k rho(k+1) = A_k^2/A_{k+1}`, and shifting the index
gives `sum_{k=0}^{M-1} A_k^2/A_{k+1} = sum_{j=1}^{M} A_{j-1}^2/A_j = S_1`;
the second form subtracts `sum_k A_k = 1`. I checked both forms exactly with
my own code for `N = 1..12`, both laws.

## 4. Item 3: Lemma 11.2 (PASS)

* (1) `w_k` increasing on `1 <= k <= N`: `w_k` is a positive constant times
  `(2N-k+2)(k-1)/((N-k+1)(N-k+2))`; the numerator has derivative
  `2N+3-2k > 0` for `k <= N+1` and the denominator is positive and
  decreasing. Checked exactly for `N = 2..20, 50, 200, 1000`.
* (2) The ratio identity: `w_{k+1} (N-k+1)(2N-k) = W(k/N)((N-k+1)(2N-k) - N)`
  is verified exactly for every `N = 2..29` and `0 <= k < N`, both laws,
  i.e. `w_{k+1}/W(k/N) = 1 - N/((N-k+1)(2N-k))`. The lower bound
  `w_{k+1} >= W(1 - 1/((1-c)^2 N))` holds on `0 <= x <= c`, from
  `(N-k+1)(2N-k) >= (1-c)(2-c)N^2 >= (1-c)^2 N^2`.
* (3) `t_2(k) <= G_k` is imported (Lemma 10.3, alternation with `j = 2 <= k-1`
  for `k >= 3`; the base cases `t_2(1) = 0 = G_1` and `t_2(2) = w_2 = G_2`).
  I re-derived the import independently: `G_k = w_k/(1+G_{k-1})` exactly
  from the coefficients, the triangular array `T[0][l] = 0`,
  `T[j][l] = w_l/(1+T[j-1][l-1])` satisfies `T[j][k]` above `G_k` for odd
  `j` and below for even `j`, even entries increase with `j`, odd decrease,
  `T[k-1][k] = G_k`, and `T[2][k] = w_k/(1+w_{k-1}) = t_2(k)`, for
  `N = 3,4,5,8,10,20,40`.

## 5. Item 4: Lemma 11.3 (PASS with repair R-O4L11-3)

At every `k <= K_0 = floor(N/4)` and `N = 200, 201, 250, 400, 1000`, both
laws, I checked exactly `rho(k+1) <= rhoB(k+1)/(1+t_2(k+1))` and
`rhoB(k+1)/(1+t_2(k+1)) <= Poly(k/N)`, and the intermediate steps
`1/(1+t_2(k+1)) <= (1+u)/(1+2u)` with `u = W(x)(1-y)`,
`(1+u)/(1+2u) <= ((1+W)/(1+2W))(1+4Wy)`, and
`2Wy/(1+2W) <= 1/2` at `N = 200` (the only place where `N >= 200` enters,
together with `W <= W_u(c)`). I also checked the exact assembly identity:
`Poly(x) = (p_0/p_1) Geo(x) (x+1/N)(A_0(x) + A_0(x)B_1(x)/N)`, and the
`W_u` tail inequality as the exact polynomial identity
`(6-5c)(1-x)^2 - (6-5x)(1-c)^2 = (c-x)(7-6(x+c)+5xc) >= 0` on `[0,c]`.

The repair: the note's proof says "Expanding `(x+1/N)(A_0 + B_1/N)` gives
`Q_0 + Q_1/N + Q_2/N^2` exactly", but the displayed identity is false - the
factors `(1+4Wy) <= (1+B_1/N)` and `(1+W)/(1+2W) <= A_0` are bounded
separately, so the second factor is `A_0 B_1`. The definitions of `Q_0, Q_1,
Q_2` in the note are the correct ones.

## 6. Item 5: Lemmas 11.4, 11.5 and 11.6 (PASS)

* **11.4.** The mgf of `A = p^N` is `(p_0+p_1e^t+p_2e^{2t})^N`, and the
  coefficients of `exp(N log p(e^t))` are polynomials in `N` of degree `r`
  in `t^r/r!`. I computed them with my own recursion and checked
  `E[X^r]` against the exact power `p^N` at `N = 1,2,3,5` for every
  `r <= 24`, both laws, and `deg E[X^r] = r`, `E[X] = N kappa_1`.
* **11.5.** The Bernstein coefficients of `Q_0, Q_1, Q_2` on `[0,2]` are all
  nonnegative, so every Bernstein coefficient of `Poly` is a sum of
  nonnegative terms and `Poly >= 0` on `[0,2]`. Since `X/N` takes values in
  `[0,2]`, `sum_{k<=K_0} A_k Poly(k/N) <= E[Poly(X/N)]` (the omitted terms
  are nonnegative).
* **11.6.** `rho` is nondecreasing and `rho(M) = N p_1/p_2` (both checked
  exactly at `N = 3, 5, 10, 40`, both laws), so
  `sum_{k>K_0} A_k rho(k+1) <= (Np_1/p_2) P(X>K_0)`, and Markov with the
  tilt `s` gives `P(X>K_0) <= e^{-s cN} phi(s)^N` because `K_0+1 > cN`.

## 7. Item 6: The Bernstein certificate (PASS)

All Bernstein coefficients of `Q_0, Q_1, Q_2` on `[0,2]` are nonnegative
(computed exactly, both laws), and the Bernstein form reproduces each `Q`
exactly when converted back (verified coefficientwise). A polynomial whose
Bernstein coefficients on `[a,b]` are nonnegative is nonnegative on `[a,b]`
(the Bernstein basis weights are nonnegative and sum to one), and
`Poly = Q_0 + Q_1/N + Q_2/N^2` has Bernstein coefficients equal to sums of
nonnegative terms for `N > 0`. The certificate implies the claim on the
stated range.

## 8. Item 7: The negative statement (PASS)

At the mean `mu = p_1 + 2p_2`, with `rhoB_inf(x) = x p_0/(p_1(1-x))` and
`W(x) = p_2p_0x(2-x)/(p_1^2(1-x)^2)`, I checked exactly
`W(mu) = rhoB_inf(mu)(rhoB_inf(mu)-1)`, that `G_inf(mu) = rhoB_inf(mu)-1`
solves `G(1+G) = W`, and `f_inf(mu) = rhoB_inf(mu)/(1+G_inf(mu)) = 1`
exactly. Since any polynomial majorant `P` of `f_inf` on `[0,c]` has
`P(mu) >= 1`, its constant term `c_0 = P(mu)-1` is `>= 0`, with equality
only if it touches at `mu`. For this construction the slacks are strict:
`(1-mu)Geo(mu) > 1`, `W_u(mu) > W(mu)`, `t_2(mu)(1+t_2(mu)) < W(mu)` (so
`t_2(mu) < G_inf(mu)`) and `4W^3 > 0`, hence `c_0 > 0` and
`N(E[Poly]-1) >= c_0 N + c_1 - O(1)` exceeds `1225` for large `N`. The
argument is complete for this certificate scheme; it says nothing about other
analyses, as the note itself states.

## 9. Item 8: Theorem 11.8 and Corollary 11.9 (PASS with repair R-O4L11-4)

**Theorem 11.8.** For `3 <= N <= 40` I recomputed `S_1` exactly for both
laws; for `41 <= N <= 199` I recomputed the fixed-point certificate
`floor(a_{k-1}^2 10^60/a_k)` summed over `k`, with the explicit truncation
`(M+1) 10^-60` (checked to dominate the exact value at `N <= 45` and to be
tight to `(2M+1) 10^-60`). Every `N` in `[3,199]` satisfies
`S_1 <= 1 + 1225/N`. The supremum of `N(S_1-1)` over `[3,40]` is at `N = 3`:
`1201.323686...` (`gA_4`) and `22.462879...` (`gT_4`), so
`34^2 < sup <= 35^2` and `b_1 = 35`. Combined with Theorem 11.7 this gives
`(D1)` on `3 <= N <= 33670873` for both laws (`107994201411` for `gA_4`
alone).

**Corollary 11.9, the repair.** `Var_1 = S_1 - (1-tau_1)^2` and
`N Var_1 <= N(S_1-1) + 2N tau_1`. The note's proof says "`N(S_1-1)` is at
most `eval_lau(N) + T_0`, which decreases to `eval_lau(200) + T_0 =
6.0040053096...`". That is false: `eval_lau(N)` is `E[Poly]-1`, and
`N(S_1-1)` is `N` times it, `1200.78...` at `N = 200`, not `6.004...`; the
laurent series is not decreasing in `N` either (its leading term is
`c_0 N`). The statement is nevertheless true, and I checked the corrected
argument exactly: on `200 <= N <= N_max`,
`N(S_1-1) <= c_0 N + c_1 + K/200 + T_0 <= 1225 - slack` with
`slack = 3.9194...*10^-11` (`gA_4`) / `4.6845...*10^-6` (`gT_4`) at `N_max`,
and `2N tau_1 <= 2*200*(1/2)^200 = 2.49*10^-58`; on `3 <= N <= 199`,
`N(S_1-1) <= 1201.33`. So `N Var_1 < 1225` on the whole range. Separately,
the `(1,1)` entry of `(MI)` follows directly from Theorem 11.8 and the lower
half of Lemma Z2: `T_{1,1}-1 <= S_1-1 <= 1225/N` and
`T_{1,1}-1 >= -2 tau_1 >= -2/N >= -1225/N`, independent of Corollary 11.9.

## 10. Item 9: Scope (PASS)

The Status, Section 8 and the Ledger keep `(MI)` unproved for `j >= 2`,
`(Info-Upper)` a **conjecture**, O4 **OPEN**, no leaf upgraded, milestone 2
not claimed complete, no general lower bound, no new `axiom`/`sorry`/`admit`,
exactly `eps = 1/20`, and Theorem 7.5 retired and unused. Exact text pins
confirm none of the earlier-removed claims is reintroduced
(`0.999999931426`, `2.191457`, `1/Var`, `nonincreasing`, `--long j` all
absent). The note works only on the `B = L` slice, `e = L/4`, `m = 4`,
`N = e-3`.

## 11. Item 10: The verifier (PASS with repair R-O4L11-5)

**Rerun.** `OK: 10249 exact checks passed` (78 s first run; 3 min 28 s under
load; the note's ledger says about 3 min). `--mutations`: 11 of 11 caught in
26 s.

**What is checked.** Every `check()` failure raises `AssertionError`
(block failure is fatal), and check names are unique (a duplicate raises).
The checks exercise real computations: the laws from enumeration, moments
against exact powers, the weighted identity exactly, the ratio identity
exactly, the pointwise majorant at sampled `N`, the Bernstein coefficients
exactly with a Bernstein-form consistency check, the Laurent coefficients and `N_max`
with the certificate holding at `N_max` and failing at `N_max+1`, the base
range exactly and by fixed point, and text pins parsed as rationals.

**Deficiencies (R-O4L11-5, recorded).**

* `[G2]` and `[G1 exact Laurent]` check `eval_lau(N) + T_0 <= 1225` with
  `eval_lau(N) = E[Poly]-1` at the point, which is much weaker than the
  needed `N*eval_lau(N) + T_0 <= 1225`: for `N = 200` the checked quantity is
  `6.004...` while the needed one is `1200.78...`. The range is nevertheless
  established by `[G1]`'s monotone certificate at `N_max`, which I checked
  independently.
* `[J]` pins four values by substring (`b_1 = 35`, `N >= 200`, `107994201411`,
  `33670873`) rather than exact parsing; they duplicate values checked
  exactly elsewhere.
* `[D]` runs at `N = 3,4,5,...`, below Lemma 11.3's stated scope `N >= 200`
  (harmless extra evidence, not a proof of the scope).
* The mutation claim is reproduced, but several of its 11 count as caught
  only because the check manifest changes (e.g. `RMAX lowered`), not because
  a check fails. With the manifest disabled I probed further mutations with
  unchanged check names: 2 are caught (Bernstein interval `[0,2] -> [0,1]`,
  the `C4` identity slackened to `1+W`) and 5 survive (the `[C3]` ratio lower
  bound loosened from `(1-c)^2` to `(1-c)`, the `[H]` truncation dropped, the
  tail tilt `gA_4: 2 -> 1`, `w` monotonicity slackened to `<=`, and
  `S1-1 <= Eb-1+tb` slackened by `1`). These are sensitivity limits from the
  margins, not incorrect checks.

## 12. The gap map (PASS with repair)

The O4 entry already carries the law11 packet paragraph, labelled
**unaudited**, which quotes `10215` exact checks (the current verifier
prints `10249`, a later revision) and keeps O4 OPEN. This audit adds a dated
sub-entry with the AUDIT-STATUS below, labelled **unaudited** for the
repaired note (only this audit is independent), upgrading no label. The
`E22` entry (`X10'` decoder remainder) is unchanged and stays OPEN.

## 13. Repairs from this audit (dated 2026-12-19)

* **R-O4L11-1** (Theorem 11.7 proof). `N(E[Poly]-1) = sum_q c_q N^{-q}` is
  wrong; it is `E[Poly]-1 = c_0 + c_1/N + ...`, so the monotone bound is
  `c_0 N + c_1 + K/200`, increasing in `N`. **Repair note:** applied in the
  note; the range and its formula are unchanged.
* **R-O4L11-2** (Theorem 11.7 displayed certificate). `certificate = 6.004...`
  is the monotone bound divided by `N` at `N = 200` and must be compared
  with `1225/200 = 6.125`; the unscaled bound at `N = 200` is `1200.801...`
  (`gA_4`) / `21.972...` (`gT_4`). **Repair note:** applied in the note; the
  numbers are kept (pinned by the companion verifier).
* **R-O4L11-3** (Lemma 11.3 proof). The expanded polynomial is
  `(x+1/N)(A_0 + A_0 B_1/N)`, not `(x+1/N)(A_0 + B_1/N)`. **Repair note:**
  applied in the note; the definitions of `Q_0, Q_1, Q_2` are correct.
* **R-O4L11-4** (Corollary 11.9 proof). The bound `N(S_1-1) <= eval_lau(N)+T_0`
  and its decreasing claim are false; replaced by the exact argument with the
  slack at `N_max` and `2N tau_1 <= 2*200*(1/2)^200`. **Repair note:**
  applied in the note; the statement is unchanged.
* **R-O4L11-5** (companion verifier). The unscaled `[G2]`, the four
  substring pins, the `N < 200` scope of `[D]` and the mutation sensitivity
  are recorded above. **Repair note:** recorded, not repaired (the
  deficiencies are not load-bearing for the note's claims, which the audit
  verifier checks at full strength).

## Ledger

* **Question.** At exactly `eps = 1/20`, gap-map leaf O4, the `B = L`
  information slice `h = L`, `e = L/4` (`L = 4e`, `m = 4`, `N = e-3`): is
  the weighted second-order route - the exact identity
  `S_1 = sum_k A_k rho(k+1)` and a polynomial majorant that integrates the
  comparison error against `A_k` with a sign - a correct proof of the
  diagonal bound `S_1(N) <= 1 + b_1^2/N` on the explicit range
  `3 <= N <= 33670873` (and `3 <= N <= 107994201411` for `gA_4`), and is the
  range exactly the one the certificate gives?
* **Result.** Yes after repairs R-O4L11-1--R-O4L11-5. Theorem 11.7's range
  is exactly `[200, N_max]` with `N_max = 107994201411` (`gA_4`) /
  `33670873` (`gT_4`), the monotone bound `c_0 N + c_1 + K/200 + T_0 <= 1225`
  holding at `N_max` and failing at `N_max+1`; Theorem 11.8's base range
  `[3,199]` is exact or certified; the Bernstein certificate and the
  negative statement are correct; Corollary 11.9 is true with a corrected
  proof. The note's proof displays for the monotone bound and for the
  assembly expansion, and its Corollary 11.9 proof, were wrong as written and
  are repaired. `(MI)` for `j >= 2` is still open; `(Info-Upper)` stays a
  **conjecture**; O4 stays **OPEN**.
* **Epistemic class.** Independent audit with exact rational computation and
  exact polynomial certificates; the repaired note is unaudited; this audit
  is independent.
* **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e-3`; imports at audited scopes with R-L1--R-L5,
  R-X3-1--R-X3-11, R-X4-1--R-X4-12, R-X7-1--R-X7-6, R-X8-1--R-X8-6 and
  R-O4L10F-1--R-O4L10F-8 in force. Theorem 7.5 is not used. No claim removed
  by an earlier audit is reintroduced.
* **Evidence.** `x10-o4-law11-506.md` (Sections 1-9 and Ledger);
  `verify_506_x10_o4_law11.py` (10249 checks, 78 s; 11/11 mutations in 26 s);
  `verify_506_x10_o4_law11_audit.py` (21177 checks, about 3.3 min, run in
  chunks; 12/12 own mutations); the audited law9, law10 fix and law8 notes
  with their reviews.
* **Failed approaches.** The pointwise Riccati-majorant scheme (Theorem
  10.9); the law9 Riccati denominator bound (ends at `N = 57402`); the
  first-order pointwise saddle point (the comparison is false); the
  two-sided Edgeworth with explicit remainder (obstructed below `N ~ 2.1*10^8`);
  the uniform Fisher route (retired); and the note's own cap: a positive
  constant term `c_0` ends every polynomial majorant of this scheme at a
  finite `N_max`.
* **Recommended next packet.** Extend the weighted identity to `R_j` for
  `2 <= j <= 9` (the same `E_A[R_j f] = E_A[f(X+j)]` structure with the
  `j`-step chain) and write the corresponding verifier, to close the
  remaining diagonals of `(MI)`; independently, the decoder remainder of
  `X10'` (O4) and the full `(P-sound)` for `B > L` remain.
* **Branch and commit.** `research/506-s50-o4law11audit-20261219`, based on
  `origin/research/506-s50-o4law11-20261219` (`26e257c2`) with
  `origin/optimal-noisy` merged first; signed commit per `AGENTS.md`,
  pushed by the ssh URL.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L11-1–R-O4L11-5 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L11-1–R-O4L11-5; the note merges as an audited partial note, and O4 stays **OPEN**.
