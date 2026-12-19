# Independent audit of the O4 law10 note: the sharpened Riccati moment bound and its majorant certificate (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; the central proof does not close** (R-O4L10-1-R-O4L10-7).
No general lower bound; no milestone completion; `(Info-Upper)` stays a
**conjecture** and `O4` stays **OPEN**. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. Session 50, 2026-12-18,
branch `research/506-s50-o4law10audit-20261218`, based on
`origin/research/506-s50-o4law10-20261218` (`87a9a55c`) with
`origin/optimal-noisy` merged first. I did not write the audited note and I
did not reuse its verifier code.

Audit target: [x10-o4-law10-506.md](x10-o4-law10-506.md) at
`origin/research/506-s50-o4law10-20261218` (`87a9a55c`), author verifier
[verify_506_x10_o4_law10.py](verify_506_x10_o4_law10.py). Rerun on this
machine: default `OK: 756 exact checks passed` (0.9 s), `--quick`
`OK: 744 exact checks passed`, `--mutations` `9 of 9 caught` (2.4 s),
`--long` `OK: 756 exact checks passed` (the flag changes nothing, R-O4L10-6).

Companion verifier of this audit:
[verify_506_x10_o4_law10_audit.py](verify_506_x10_o4_law10_audit.py),
written from the definitions and sharing no code with the author's
verifier: the `m = 4` chain laws enumerated from the substitution model, the
cumulants from the raw moments, the moment polynomials `E[X^s]` in `N` by exact
interpolation (not the mgf series), the exact first-order term `g(k)` of the
Riccati chain and its exact limit as `N -> infinity` (leading coefficients
of a rational function), exact `Fraction`s throughout, and the exact `S_1`
bracket at `N = 4001` by the forward recurrence in `O(1)` memory behind
`--long`. Default run: `OK: 3333 exact checks passed` in 3.6 s;
`--long`: `OK: 11336 exact checks passed` in 95 s (a few MB peak, the
largest integer below 57000 decimal digits); `--mutations`: `9 of 9` own
mutations caught.

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only), **computed
certified interval**, **computed float** (evidence only), **heuristic**
(never a premise), **conjecture** (never a premise), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem 10.2 `S_1(N) <= 1 + 1225/N`, both bulk laws, every `N >= 4001`: the chain of Lemmas 10.1, 10.4, 10.5, 10.6, 10.7 and the certificate line by line | **FAIL** (the chain breaks at Lemma 10.6: the `g` of Lemma 10.4 is not the `g(k)` produced by Lemma 10.1. The correct limit is `p_2p_0x(2-x)/(p_1^2(1-x)^2+p_2p_0x(2-x))`, proved here by leading coefficients; the note's `g` is strictly larger on `(0,2/3)`. At `N = 4001`, `k = 500` the exact inequality `h_5(1/8) - q/N > g(k)` holds, so `z <= g(k)` fails. With the correct `g`, the certificate's leading coefficient is negative (`-3.817e-11` for `gA_4`, `-7.979e-6` for `gT_4`), so the scheme cannot prove the theorem for all `N`: the exact-majorant limit at the mean is `1 + 1.2719565e-11 > 1`. The theorem's statement is true at every point I computed (`S_1(4001) = 1.3001196163...`, exact, `--long`), but it is not proved for all `N >= 4001`.) |
| 2 | Lemma 10.1 (Riccati chain): the two-step lower bound `l(k-1)`, the audited Q1/Q2 forms, the nonnegativity of the dropped terms | **PASS** (the induction is correct: `f_k` is decreasing in `r >= 0` with a positive denominator for `k <= K0 <= N/8`, `rho(k-1) = f_{k-1}(rho(k-2)) >= f_{k-1}(rhoB(k-2))` by `rho(k-2) <= rhoB(k-2)` (Q2, `1 <= k-2 <= N`) and `rho(1) = l(1)`; the `p_2` term is kept to first order and the omitted terms are nonnegative. Checked exactly at `N = 2..40`: `rho(k) <= U(k)` for every `k <= K0` and `rho(k) <= rhoB(k)` for every `k <= N`, with the exact `A_k`.) |
| 3 | Lemma 10.4 (polynomial majorant): the exact Bernstein certificate `h_5 <= g` on `[0,1/8]`, and the majorant constants at the mean `0.999999931426...` (gA) and `2.191457e-4` below 1 (gT) as rigorous intervals | **FAIL** (the Bernstein certificate `h_5 <= g_note` is exact and correct for the written `g` (min coefficient exactly `0` at `x = 0`, first nonzero coefficient positive, both laws), but the written `g` is not the chain's `g`: `g_note(1/8) = 0.0338342...` against the exact limit `0.0328800...`, more than 2% too large. Consequently the constants are wrong: with the correct `g` the leading coefficient `1-P(mu)` is `-3.817206686e-11` for `gA_4` and `-7.979041765e-6` for `gT_4`, i.e. the majorant constant at the mean is **above** 1, not below it by `6.857430e-8`.) |
| 4 | Lemma 10.5 (weight truncation): the exact `1/(1-x)^2` truncation for `d = 4`, `x in [0,1/8]`, the tail bounded | **PASS** (the exact identity `1 - (1-x)^2 T(x) = x^5(6-5x)`, i.e. `1/(1-x)^2 - T = x^5(6/(1-x)+x/(1-x)^2)`, is checked by polynomial arithmetic; `R = 6/(7/8)+(1/8)/(7/8)^2 = 344/49 = 7.0204...`; `(1-2z+3z^2)(1+z)^2 = 1+4z^3+3z^4 >= 1` for `z >= 0`. The tail is bounded, not dropped.) |
| 5 | Lemma 10.6 (discrete correction, `q = 1/2`) and Lemma 10.7 (moment expansion) exactly at small `N` | **FAIL for 10.6, PASS for 10.7** (10.6 as stated with the note's `g` is false: at `N = 4001`, `k = 500`, `h_5(k/N) - 1/(2N) > g(k)` exactly, and `g_note(k/N) - g(k) > 0` at `N = 10^4, 10^6` too; the proof's algebra actually derives the correction for the correct `g`. Its `k = 1, 2` line is also wrong: `0.04 <= q/N` fails for `N >= 4001`, though the conclusion holds since `g(u) <= G u <= 0.2902/N < q/N`. 10.7 is correct: `E[e^{tX}] = (p_0+p_1e^t+p_2e^{2t})^N`, the coefficients of `exp(N log(...))` are polynomials in `N`; checked at `N = 9, 10, 12` for `s <= 8` against the exact power by interpolation, and `E[X] = N(p_1+2p_2)`, `E[X^2] = N(p_1+4p_2)+N(N-1)mu^2`.) |
| 6 | The final polynomial certificate `(1+1224/N-F(N))N^18 >= 0` for `N >= 4001` with all `G(4001+u)` coefficients nonnegative; the polynomial identity and every coefficient; that coefficientwise nonnegativity implies the claim; that `F` is the right function | **FAIL** (the arithmetic is right and I reproduce it: with the note's `h`, all coefficients of `G(4001+u)` are `>= 0`, the minimum is the leading one `6.857430069e-8` (gA) / `2.191467281e-4` (gT), `deg G = 18`, and `G(N) = N^18(1+1224/N-F(N))` holds exactly at `N = 4001, 4002, 10^4, 10^6, 57402` with `F` evaluated from my independently interpolated moments. The implication `G(4001+u) >= 0 for u >= 0 => G(N) >= 0 for N >= 4001` is valid. But `F` is **not** a majorant of `S_1`: `P` majorizes only when `z = h - q/N <= g(k)`, which fails (item 5). With the correct `h_5`, `G(4001+u)` has a **negative** leading coefficient for both laws, so the certificate fails.) |
| 7 | Corollary 10.3: (D1) for every `N >= 3` by combining `N >= 4001` with law9's certified table `[3,4000]`; the table scope, the `gT_4` caveat, `Var_1 <= b_1^2/N` with the `2p_2^N` correction | **FAIL** (it rests on Theorem 10.2 for `N >= 4001`, which is not proved. What stands: law9 proves (D1) on `[278,57401]` and certifies `[3,4000]`; at `N = 4001` the exact `S_1 = 1.3001196...` is below `1+1225/4001 = 1.3061734...`. The small-`N` table is exact for both laws and `Var_1 <= b_1^2/N` holds exactly for `3 <= N <= 40`; `2 tau_1 = 2 p_2^N <= 1/N` holds there, and the correction is absorbable only because the tail slack is far below `1/N`, which needs the (unproved) `S_1` bound. The `gT_4` rows caveat is stated honestly in Section 7 and the `gA_4` rows are the ones (D1) needs.) |
| 8 | Scope: (MI) not proved for `j >= 2`; the `j >= 2` extension computed only on `[4001,10^7]`; (Info-Upper) a conjecture; O4 OPEN; no leaf upgraded; milestone 2 not complete; no general lower bound; no new axiom/sorry/admit; `eps = 1/20`; no removed claim reintroduced | **PASS with repairs** (the Status, Section 7 and the Ledger keep O4 **OPEN** and `(Info-Upper)` a **conjecture**, no leaf is upgraded, no milestone completion is claimed, Theorem 7.5 is not used, exactly `eps = 1/20`, no `sorry`/`admit`/`axiom`, and no claim removed by the earlier audits is reintroduced. But Section 7 asserts "the `(1,1)` entry of (MI) holds for every `N >= 3`", which is not proved (R-O4L10-3), and the `j >= 2` rows on `[4001,10^7]` are cited from `--long` rows that do not exist (R-O4L10-6).) |
| 9 | The ladder/table claims: `N = 10^4, 2*10^4, 5*10^4` re-certified (16.5 s, 45.2 s, 148.0 s), `N = 10^6` by the law8 `--far` run (43 MB); labelled computed certified interval, not proof; plausible/reproducible | **PASS** (I reran the repaired final law9 verifier: `--far 10000` 17.0 s, `--far 20000` 47.6 s, `--far 50000` 145.3 s, each 252 checks and "(MI) certified for every pair, both laws"; the chunk `--sweep 2042:2100` gives 14868 checks in 94.7 s against the note's 75.9 s; the law8 stream at `--far 1000000` certifies both laws in 9.1 s + 13.5 s with **43 MB** peak RSS and `N(S_1-1) = 1200.778283...`. The paragraph is labelled "computed certified interval, goal 2", not proof. Times vary with load but the claims reproduce.) |
| 10 | The verifier: rerun (default and `--long`); the 756 checks test the stated claims at the stated strength and are not vacuous; statement-level mutations beyond its 9; the polynomial certificate actually checked; single values pinned by exact parsing | **PASS with repairs** (default and `--quick` pass, 9 of 9 built-in mutations are caught, and the chain laws, moments, Bernstein certificate, truncation, constants, certificate and tail are real exact computations. Defects: `--long` is parsed and never used; 512 of the 756 checks are the tautological `F: exponent >= 0` (the exponent is nonnegative by construction); the 12 text pins are substring tests; 104 check names are duplicated; the module docstring is stale (`N >= 601`, `[0,1/16]`, `3 <= N <= 600`); block `[C]`'s check names say `[0,1/16]` while `XMAX = 1/8`; and 5 of my 9 further statement-level mutations survive (`N0 = 4001 -> 4000`, the tail check weakened to `lam > 0`, the small-`N` range shortened to `[3,30]`, the `e^s` upper bounds loosened, the `b_1` window check removed). No check connects `h` to the exact `g(k)`; with the true `g` the verifier fails, i.e. it rejects the correct majorant.) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **FAIL** for the Theorem 10.2 proof (R-O4L10-1-R-O4L10-7 applied on this audit branch); the note merges only as a narrowed partial note, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the target from scratch on its branch and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the earlier law notes
with their reviews:
[x10-o4-law-506.md](x10-o4-law-506.md) /
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (R-L1-R-L5),
[x10-o4-law3-506.md](x10-o4-law3-506.md) /
[x10-o4-law3-506-review.md](x10-o4-law3-506-review.md) (R-X3-1-R-X3-11),
[x10-o4-law4-506.md](x10-o4-law4-506.md) /
[x10-o4-law4-506-review.md](x10-o4-law4-506-review.md) (R-X4-1-R-X4-12),
[x10-o4-law6-506.md](x10-o4-law6-506.md) /
[x10-o4-law6-506-review.md](x10-o4-law6-506-review.md) (R-X6-1-R-X6-10),
[x10-o4-law7-506.md](x10-o4-law7-506.md) /
[x10-o4-law7-506-review.md](x10-o4-law7-506-review.md) (R-X7-1-R-X7-6),
[x10-o4-law8-506.md](x10-o4-law8-506.md) /
[x10-o4-law8-506-review.md](x10-o4-law8-506-review.md) (R-X8-1-R-X8-6) and
[x10-o4-law9-506.md](x10-o4-law9-506.md) /
[x10-o4-law9-506-review.md](x10-o4-law9-506-review.md) (R-O4L9-1-R-O4L9-5).
Their repairs stay in force; the target reintroduces none of the repaired
statements. Theorem 7.5 is retired and the target does not use it.

The target has no verdict table, so I checked every claim of its Status,
Section 2, Sections 3-5, Section 6, Section 7 and the Ledger.

## 2. Item 1: Theorem 10.2 (FAIL)

The statement `S_1(N) <= 1 + 1225/N` for both bulk laws and every
`N >= 4001` is true at every point I can compute exactly (Section 8 of
law9 proves it on `[278,57401]`; at `N = 4001`, the first `N` of the new
range, the exact bracket of the forward recurrence gives
`S_1 = 1.300119616352...` against `1.306173456...`), but the proof does not
establish it. The break is exactly located:

* Lemma 10.4 defines `g(x) = p_2p_0x(2-x)/(p_1^2(1-x)^2 + 2p_2p_0x^2)`.
  The `g(k)` that Lemma 10.1 produces is
  `g(k) = p_2(2N-k+2) l(k-1)/(p_1(N-k+1))`, and its exact limit as
  `N -> infinity` at `k = uN` is the ratio of the leading coefficients of a
  rational function of `N`:
  `g_inf(u) = p_2p_0u(2-u)/(p_1^2(1-u)^2 + p_2p_0u(2-u))`
  (proved here, exact; my verifier checks it against the exact `g(k)` at
  `N = 10^8`). Since `2u^2 < u(2-u)` for `u in (0,2/3)`,
  `g_note(u) > g_inf(u)` there: at `u = 1/8`, `0.0338342... > 0.0328800...`.
* Lemma 10.6 needs `g(k) >= g_note(k/N) - q/N`. At `N = 4001`,
  `k = 500`: `g_note(1/8) - 1/8002 = 0.0337092...` while
  `g(4001,500) = 0.0327906...`; the inequality is false, and it stays
  false at `N = 10^4` and `N = 10^6` (exact rational comparisons).
  Consequently `z = h_5(k/N) - q/N <= g(k)` fails (the same computation
  with `h_5`).
* The final certificate: the coefficient of `N^18` in `G` is exactly
  `1 - P(mu)`. With the note's `h_5` it is `+6.857430069e-8` (`gA_4`) and
  `+2.191467281e-4` (`gT_4`); with the correct `h_5` it is
  `-3.817206686e-11` and `-7.979041765e-6`. Even with the exact `g` and the
  exact factor `1/(1+g)^2`, the majorant's limit at the mean is
  `1 + 59947241682698622457324185801593/4712994476475497483564199358654942584326416
  = 1 + 1.2719565e-11 > 1` for `gA_4`, so no choice of the split `c`, of
  `q`, or of a higher Taylor truncation of this scheme can close it.

So the chain proves no all-`N` bound. Every other link (Lemma 10.1,
Lemma 10.5, Lemma 10.7, the truncation, the tail) is correct; the missing
`1.27*10^{-11}` is the whole gap.

## 3. Item 2: Lemma 10.1 (PASS)

The induction is correct (see the verdict table). I checked it exactly at
`N = 2..40` with the exact coefficients `A_k`: `rho(k) <= U(k)` for every
`k <= floor(N/8)` and `rho(k) <= rhoB(k)` for every `k <= N`. The `p_2`
denominator term is kept to first order in `l(k-1)` and the neglected terms
(`p_2(2N-k+3)(rhoB(k-2) - rho(k-2)) >= 0`) are nonnegative. The scope note
`K0 <= N/8 <= N+1` is correct for `N >= 2`.

## 4. Item 3: Lemma 10.4 (FAIL)

The Bernstein part is exact and correct as written: with `h_5` the Taylor
polynomial of the written `g`, `q = num - h_5 den` has all Bernstein
coefficients `>= 0` on `[0,1/8]` for both laws, `beta_0 = beta_1 = 0`
(the double zero at `x = 0`) and `beta_2 > 0`. But the written `g` is not
the function the chain needs (item 1): the exact limit is
`p_2p_0u(2-u)/(p_1^2(1-u)^2 + p_2p_0u(2-u))`. The claimed constants are
therefore the constants of an invalid majorant: `0.999999931426...` is
`1 - 6.857430069e-8` for the written `g`, while the correct majorant
constant at the mean is `1 + 3.817206686e-11` (with the quadratic
`1-2z+3z^2`) or `1 + 1.2719565e-11` (with the exact `1/(1+g)^2`). For
`gT_4` the correct constant is `1 + 7.979041765e-6`.

## 5. Item 4: Lemma 10.5 (PASS)

The identity and both inequalities are correct (see the verdict table).
The tail is bounded by `R x^5` with `R = 344/49`, not dropped.

## 6. Item 5: Lemmas 10.6 and 10.7 (FAIL / PASS)

Lemma 10.6 as stated is false (item 1). Its proof, read carefully, derives
the bound for the correct `g`: the ratio
`(2N-k+2)/(N-k+1) >= (2-u)/(1-u)(1-8/(7N))`,
`k-1 >= Nu(1-1/(Nu))`, the denominator bound for `D_k` and
`1/(1+a/N) >= 1-a/N` are all right, and `q = 1/2 >= G + 3.5 Gc` holds with
`G = 414374432/1428310849 = 0.290115...` and `Gc = 0.036264...`
(the note's `G = 0.29017...` is a typo for `0.290115...`). Two further
defects: the `k = 1, 2` line says `0.04 <= q/N` "for `N >= 1`", false for
`N >= 4001` (`q/N = 1/(2N) <= 1/8002`); the conclusion is saved by
`g(u) <= G u <= G/N < q/N` since `G < 1/2`. And the range `k <= K0` plus
`N >= 4001` is stated explicitly, so no other step assumes `N` large
silently.

Lemma 10.7 is correct and is checked independently: `E[e^{tX}]` is the
`N`-th power of the one-read mgf, so `E[X^s]` is a polynomial in `N`; my
interpolated polynomials agree with the exact moments at `N = 9, 10, 12`
for `s <= 8`, and `E[X] = N(p_1+2p_2)`, `E[X^2] = N(p_1+4p_2)+N(N-1)mu^2`.

## 7. Item 6: the final certificate (FAIL)

What is right: `P = P_0 + P_1/N + P_2/N^2` with
`P_1 = 2q(p_0/p_1)^2x^2(T+Rx^5)(1-3h)` and `P_2 = 3q^2(p_0/p_1)^2x^2(T+Rx^5)`
(multiplying out `1-2z+3z^2` with `z = h-q/N`), `F = E[P_0]+E[P_1]/N+E[P_2]/N^2`
is an exact rational function of `N`, and `G(N) = N^18(1+1224/N-F(N))`
satisfies `G(4001+u) >= 0` for all `u >= 0` coefficientwise (I reproduce every
coefficient exactly with my own interpolated moments). The implication is
valid. The display in Section 6,
`A_k U(k)^2 <= A_k x^2/(1-x)^2/(1+g(k))^2`, is missing the factor
`(p_0/p_1)^2` that the definition of `P` carries (R-O4L10-4).

What is wrong: `F` is not a majorant because `z <= g(k)` fails (item 1).
With the correct `h_5` the leading coefficient of `G(4001+u)` is negative
for both laws, so the certificate proves nothing about `S_1`.

The tail part of Section 6 is correct: `rho` is nondecreasing with
`rho(M) = Np_1/p_2`, Theorem 7.4 gives
`P(X > K0) <= (2N+1)e^{-NI((K0+1)/N)}`, `I(u) >= su - (psi(s)-1)` with the
tilt `s`, and the base case
`e^{lam N0} >= (lam N0)^100/100! > 3(p_1/p_2)^2N0^4` holds for both laws
(my own `e^s` brackets give `lam > 1/40` for both laws, and
`4/lam < 200 < 4001`).

## 8. Item 7: Corollary 10.3 (FAIL)

The `N >= 4001` half is Theorem 10.2, not proved. The table half is real:
law9's certified table covers `[3,4000]` (`gA_4`; the `gT_4` rows of
`[601,4000]` rest on the earlier revision plus the audit's 151-point sample,
as the note says, and `(D1)` needs `gA_4`), and law9's Theorem 9.4 proves
`[278,57401]`. So `(D1)` currently stands on `[3,57401]` (proved or
certified) and is unproved on `N >= 57402`. `Var_1 = S_1 - (1-tau_1)^2`
satisfies `Var_1 <= S_1 - 1 + 2p_2^N`; `2p_2^N <= 1/N` holds for `N >= 3`
(exactly checked on `[3,40]`), so `Var_1 <= b_1^2/N` follows from the
`S_1` bound plus the tail slack, which is unproved.

## 9. Item 8: scope (PASS with repairs)

O4 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, `(Info-Off)` is
untouched, no leaf is upgraded and milestone 2 is not claimed complete.
Exactly `eps = 1/20`; the `B = L`, `e = L/4` slice only; no general lower
bound is claimed; there is no `sorry`, `admit` or axiom; no claim removed by
an earlier audit is reintroduced (in particular `rho` is said to be
nondecreasing, and `1/Var(gA_4) = 1200` does not reappear). Repairs needed:
the `(1,1)` entry of (MI) "for every `N >= 3`" (Section 7) is not proved
(R-O4L10-3), and the `j >= 2` finite-range rows are cited without a verifier
(R-O4L10-6).

## 10. Item 9: the certified table and the ladder (PASS)

Reruns on this machine (repaired final law9 verifier, both laws, all pairs):
`--far 10000` 17.0 s, `--far 20000` 47.6 s, `--far 50000` 145.3 s, each
`OK: 252 exact checks`; `--sweep 2042:2100` `OK: 14868 exact checks` in
94.7 s (the note's 75.9 s; the difference is load). The law8 stream
`--far 1000000` certifies both laws (9.1 s + 13.5 s) at **43 MB** peak RSS
with `N(S_1-1) = 1200.778283...`. The paragraph is labelled computed
certified interval, not proof, and every number reproduces within load
variation.

## 11. Item 10: the verifier (PASS with repairs)

`python3 verify_506_x10_o4_law10.py` passes (756 checks, 0.9 s), `--quick`
744, `--mutations` 9 of 9 caught. The substantive blocks are real exact
computations (chain laws from `4^4` enumeration, moment polynomials against
the exact power at `N = 1, 2, 3, 5` up to `s = 17`, the Bernstein
certificate, the truncation identity, the constants, the coefficientwise
certificate `G(4001+u)`, the identity `G(N) = N^18(1+1224/N-F(N))` at
`N = 4001, 1000, 57402`, the tail, the exact table `[3,40]`). The
polynomial certificate is genuinely checked (the coefficients of the
shifted polynomial are compared to zero; it is not recomputed from the same
formula alone, and the identity check ties `G` back to `F`).

Defects (R-O4L10-7): `--long` is parsed and never used, so the note's
"`--long` rows" do not exist; 512 of the 756 checks are
`F: exponent >= 0`, which holds by construction (`expo = i-s-r+deg` with
`s <= deg` for `P_0`, and `s <= 7` for `P_1, P_2`); the text pins in `[I]`
are substring tests, not exact parsing; 104 check names are duplicated
(e.g. the two laws both emit `C: Bernstein certificate ... [0,1/16]`); the
module docstring is stale (`N >= 601`, `[0,1/16]`, `3 <= N <= 600`) and the
`[C]` names say `[0,1/16]` while `XMAX = 1/8`; and 5 of my 9 further
statement-level mutations survive (`N0 = 4001 -> 4000`, `lam > 1/40 ->
lam > 0`, the `[3,40]` range shortened to `[3,30]`, loosened `e^s` bounds,
and the `b_1` window check removed). Most importantly, no check relates
`h_5` to the exact `g(k)`: with the correct `g` the verifier fails, so it
certifies the wrong majorant.

## 12. Repairs applied

The note repairs are in [x10-o4-law10-506.md](x10-o4-law10-506.md) Section 9
(dated, 2026-12-18) and marked inline where the text changed. The verifier
defects are recorded in R-O4L10-7, not silently changed.

* **R-O4L10-1** (Lemma 10.4, Section 3): the displayed `g` is not the
  chain's `g(k)`. The exact limit is
  `p_2p_0x(2-x)/(p_1^2(1-x)^2+p_2p_0x(2-x))`; the displayed formula with
  `2p_2p_0x^2` overestimates it on `(0,2/3)`.
* **R-O4L10-2** (Lemma 10.4, Section 6): the majorant constant at the mean
  is above 1 (by `3.817e-11` for `gA_4` with the quadratic factor, and the
  exact-majorant limit is `1+1.2719565e-11`), not `0.999999931426...`; the
  claimed `6.857430e-8` margin is exactly the error of the wrong `g`.
* **R-O4L10-3** (Theorem 10.2, Corollary 10.3, Section 7, Ledger): the proof
  does not close. Theorem 10.2 is not proved; `(D1)` is proved or certified
  on `[3,57401]` and open for `N >= 57402`; the `(1,1)` entry of (MI) is
  proved only there.
* **R-O4L10-4** (Section 6): the display
  `A_k U(k)^2 <= A_k x^2/(1-x)^2/(1+g(k))^2` misses the factor
  `(p_0/p_1)^2` present in `P`.
* **R-O4L10-5** (Lemma 10.6): the `k = 1, 2` line `0.04 <= q/N` is false for
  `N >= 4001`; the conclusion holds since `g(u) <= G u <= G/N < q/N`
  (`G = 0.290115... < 1/2`). The displayed `G = 0.29017...` is
  `0.290115...`.
* **R-O4L10-6** (Section 7): the `j >= 2` Bernstein certificates on
  `[4001,10^7]` are cited from `--long` rows that the verifier does not
  contain (`--long` is a no-op).
* **R-O4L10-7** (companion verifier): stale docstring and `[C]` check
  names; 512 tautological `exponent >= 0` checks; substring text pins;
  duplicated names; surviving statement-level mutations; no check of
  `h_5` against the exact `g(k)`.

## Ledger

- **Question.** Is the O4 law10 note correct at its stated scope: the
  Riccati chain, the polynomial majorant with its Bernstein certificate, the
  weight truncation, the discrete correction, the moment expansion, the
  final polynomial certificate, the resulting `(D1)` for every `N >= 3`,
  the scope and the companion verifier?
- **Result.** No for the central proof. Independently reproduced: the bulk
  laws from the model; the moment polynomials by interpolation; the exact
  limit of the chain's `g(k)` and the fact that the note's `g` is strictly
  larger; the failure of Lemma 10.6 at `N = 4001, k = 500` (exact); the
  Bernstein certificates for both `g`s; the truncation identity; the tail;
  the exact `[3,40]` table with `Var_1 <= b_1^2/N`; the coefficientwise
  certificate for the note's `h` and its failure for the correct one
  (leading coefficient `-3.817206686e-11` for `gA_4`,
  `-7.979041765e-6` for `gT_4`); `S_1(4001) = 1.300119616...` exactly
  (`--long`); and the ladder re-certification times (`17.0 / 47.6 / 145.3 s`)
  and the law8 `10^6` run (43 MB). Theorem 10.2 remains unproved.
- **Epistemic class.** Independent audit with exact rational computation and
  exact polynomial certificates; the target remains a partial research note:
  `(Info-Upper)` is a conjecture and O4 is OPEN.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e-3`; the imports at their audited scopes; the
  repairs R-L1-R-L5, R-X3-1-R-X3-11, R-X4-1-R-X4-12, R-X6-1-R-X6-10,
  R-X7-1-R-X7-6, R-X8-1-R-X8-6 and R-O4L9-1-R-O4L9-5 stay in force.
- **Evidence.** [verify_506_x10_o4_law10_audit.py](verify_506_x10_o4_law10_audit.py)
  (`3333` exact checks in 3.6 s default; `11336` in 95 s with `--long`;
  `9 of 9` own mutations caught; standard library only); the reruns of the
  author's verifier and of the law8/law9 streams above.
- **Failed approaches.** The note's majorant scheme: with the correct
  first-order term its limit at the mean is `1+1.2719565e-11`, above 1, so
  no Taylor truncation, split `c` or correction `q` closes it; the law9
  Riccati denominator bound has the limit `1.0003708...`, above 1 as well.
- **Recommended next packet.** Keep the Riccati stability direction: the
  two-step invariant of the exact recurrence with a contraction
  `~ 2p_2/p_1`, or a weighted second-order analysis that keeps the exact
  `1/(1+g)^2` factor and integrates the comparison error against the weight
  instead of taking a supremum; the present moment-majorant scheme is
  short by `1.27*10^{-11}` at the mean and cannot be repaired by
  truncation.
- **Branch and commit.** `research/506-s50-o4law10audit-20261218`, based on
  `origin/research/506-s50-o4law10-20261218` (`87a9a55c`) with
  `origin/optimal-noisy` merged first; signed commit per `AGENTS.md`, pushed
  by the ssh URL.

Overall for merge into `optimal-noisy`: **FAIL** for the Theorem 10.2 proof (R-O4L10-1-R-O4L10-7 applied on this audit branch); the note merges only as a narrowed partial note, and O4 stays **OPEN**.
