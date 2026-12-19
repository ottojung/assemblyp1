# Independent audit: `x10-o4-law13-506.md` (the touching majorant at the mean)

Status: **independent audit; PASS with repairs R-O4L13-1--R-O4L13-7**.
The core claims are correct and are reproduced here from scratch: the touching
majorant `Q_0` (with `c_0(j) = 0` exactly for every `j = 1..9` and both bulk
laws), the Laurent certificate `c_1+K/N_0+T_0' <= b_j^2`, the two-sided
comparison, and `(MI)` for every `N >= 3` on the `B = L`, `e = L/4` slice.
The displayed proofs of Lemmas 13.2/13.3/13.5 and Theorem 13.8 needed
repairs (all applied in the note with dated repair notes); none of the
conclusions changes. O4 stays **OPEN**: the decoder remainder `E22` and the
full `(P-sound)` for `B > L` are untouched, `(Info-Upper)` is not upgraded and
no leaf is upgraded. Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered.

Session 50, 2026-12-19, branch `research/506-s50-o4law13audit-20261219`,
based on `origin/research/506-s50-o4law13-20261219` (`f8d409f3`) with
`origin/optimal-noisy` merged in. I did not write the audited note, and I did
not reuse its verifier code: my verifier is
[verify_506_x10_o4_law13_audit.py](verify_506_x10_o4_law13_audit.py)
(standard library only, exact integers and `Fraction`s, written from the
definitions).

## 0. Verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | The touching majorant: constructed and certified for both bulk laws and every `j = 1..9`, with `c_0(j) = Q_0(mu)^j - 1 = 0` exactly and `c_1(j) + K(j)/N_0 + T_0'(j) <= b_j^2` (tightest `gA_4, j = 1`: `1216.783423 <= 1225`); the polynomial identity and every coefficient verified exactly, the equality `c_0 = 0` and the constant bound | **PASS with repairs R-O4L13-2, R-O4L13-3, R-O4L13-6** (every `c_0`, `c_1`, `K` and certificate value reproduces exactly, as do the `Q_0` identities; the Taylor part is degree 10, not 11, and the `F_2` bound behind `Q_2` was not rigorous as displayed; the conclusions stand) |
| 2 | The two-sided comparison `-E(x_k)/N - E_2/N^2 <= G_k - G_inf(k/N) <= 0` (`E = 1/4+6x/5`, `E_2 = 3`) and the exact gap `rho(t) <= f_inf(t/N)(1-1/(4N))`, both inequalities line by line and the constants exactly | **PASS with repair R-O4L13-1** (the lemma is true and the gap is verified end-to-end exactly at `N = 200, 201`, but the displayed proof chain `E+2E^2/N <= 97/125 <= N eta_k` is false: `N eta_k` ranges over `[1/2, 16/21+O(1/N)]`; the corrected proof is checked exactly on a rational partition) |
| 3 | Hence `(MI)` holds for every `N >= 3` on the slice (analytic range `[200,infinity)` plus exact base `[3,199]`), extending the imported `[3, 33670873]` to all `N`; the base range computation and the assembly | **PASS with repairs R-O4L13-4, R-O4L13-5** (the base range is recomputed exactly for `N <= 40` and by the certified fixed point for `41..199`; the tail extension needs `Poly_j >= 1`, not `>= 0`; the `tau` step is a Markov bound, not a consequence of Theorem 13.8; all pairs verified at `N = 3..6` and the required `tau` inequality at every `N`) |
| 4 | The `L chi^2` constant of law8 Section 7 becomes unconditional in `(MI)`: about `3.1*10^4` at `e = 512` with the computed `U'_0, V'_0`, about `6.0*10^12` with the proved `V'_0 >= (39/400)^9`; only the `(MI)` conditionality removed | **PASS** (`8(1/U'_0+1/V'_0)S_c^2 = 31491.9` and `5.996*10^12`; `L/N <= 8` at `e >= 6`; the note keeps `U'_0 >= 0.322088`, `V'_0 >= 0.286453` and the `d_V` hypothesis explicit, and claims no bound on the full problem) |
| 5 | Scope: O4 stays OPEN, `(Info-Upper)` not upgraded, no leaf upgraded, milestone 2 not complete, no general lower bound, no new axiom/sorry/admit, exactly `eps = 1/20`, no removed claim reintroduced, Theorem 7.5 not used | **PASS** (all present by exact text pins; the removed constants `0.999999931426`, `2.191457` and the `nonincreasing` claim are absent) |
| 6 | The verifier: rerun (default and longer flags); checks test the stated claims at the stated strength and are not vacuous (further mutations, including statement-level ones); exact values pinned by exact parsing | **PASS with repair R-O4L13-7** (rerun `OK: 6399 exact checks passed`, 435 s, 32 MB; `--mutations` 12 of 12; but `[D1]`/`[D2]` do not test Lemma 13.2's steps, `[J]` does not pin the certificate column or `b_j^2`, and four statement-level slackenings survive my probes) |
| 7 | The gap-map update: O4 entry text accurate, labelled unaudited, no label upgraded | **PASS** (the law13 paragraph quotes the correct count and mutation result, is labelled **unaudited**, and keeps O4 OPEN; this audit adds a dated sub-entry with the AUDIT-STATUS below) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L13-1-R-O4L13-7 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

## 1. What I read, what I imported, what I re-derived

I read the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
the O4 and E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the target
note and its verifier, and the earlier notes with their reviews: law12
(R-O4L12-1--R-O4L12-4), law11 (R-O4L11-1--R-O4L11-5), law10fix
(R-O4L10F-1--R-O4L10F-8), law9 (R-O4L9-1--R-O4L9-5), law8 (R-X8-1--R-X8-6),
law7, law6, law4 and law3. The target reintroduces none of the repaired
statements.

Imported at their audited scope and not re-proved here: Lemma Q1 (Riccati),
Lemma Q2, Lemma Z0, Lemma Z2, Lemma Z3, Proposition 8.1, Lemmas C0/X1/X2/X3,
Lemma L1, Theorem 7.4 and the law11/law12 results. Theorem 7.5 is retired and
is not used.

Re-derived from the definitions in my own verifier (no code reuse): the bulk
laws and their moments/cumulants, the mean identities, the rational `sqrt(Q)`
bounds, the comparison lemma, the touching majorant and its Bernstein
certificates, the Laurent coefficients of the product majorant, `c_0`, `c_1`,
`K`, the tail bracket, the base range and the pair checks.

## 2. Item 1: the touching majorant and the Laurent certificate (PASS with repairs R-O4L13-2, R-O4L13-3, R-O4L13-6)

Independently reproduced, exactly:

* `Q_0(mu) = 1`, `Q_0'(mu) = f_inf'(mu) = 1/kappa_2`,
  `Q_0''(mu) = f_inf''(mu)`, for both laws;
* `Q_0 >= f_inf` on `[1/N_0, X_1]` by the exact Bernstein certificate
  `A^6[(1-x)Q_0 - 2(p_0/p_1)x] + Q_0 A^7 S_6(u) >= 0` (the worst Bernstein
  coefficient is `9.3*10^-25` for `gA_4`, `9.9*10^-19` for `gT_4`), and
  `Q_0 >= 0` (also `>= 1`) on `[1/N_0, 2+9/N_0]`;
* for both laws and every `j = 1..9`: `c_0(j) = 0` exactly, both from the
  Laurent expansion and from `Q_0(mu)^j - 1`; `c_1(j) = j^2/kappa_2 +
  j kappa_2 f''(mu)/2` (the closed form of Lemma 13.7); `K(j)`; and
  `c_1 + K/N_0 + T_0' <= b_j^2`. The tightest row is `gA_4, j = 1`:
  `1216.783423... <= 1225`. The `T_0'` is reproduced from the two-piece
  tail bracket at `N_0` times `4.49`.
* the end-to-end Laurent value equals the direct sum
  `sum_k A_k prod_i (Q_0+Q_2/N^2)((k+i)/N)` at `N = 20`, `j = 1, 2`.

Repairs:

* **R-O4L13-2** (degree): the note said the Taylor part of `Q_0` has degree
  `11`; it has degree `10` (eleven coefficients), and the `(x-mu)^12`
  correction is the only degree-12 term. Also the displayed certificate was
  checked against `f(1-1/(4N_0))`; the certificate with the target `f`
  itself also holds (checked above) and is now the displayed one.
* **R-O4L13-3** (`Q_2` bound): the verifier's `F_2_bound` evaluates
  `s` at `A(lo) S_6(u(hi))`, which is not a lower bound of `s` on
  `[lo,hi]`, so its `2105.42...` was not a certified upper bound for the
  stated `F_2`. With `s(x) >= A(hi)S_6(u(hi))` (valid because `s` is
  decreasing on `[0,X_1]`) the rigorous maximum is `1983.05` (`gA_4`) and
  `33.64` (`gT_4`), still below `Q_2 = 2105.43`, `35.66`.
* **R-O4L13-6** (Lemma 13.3): the text said `zmax <= 0.556`; `0.556` is
  `E(X_1)`, while `z <= (E+E_2/N_0)/(N_0(1+g)) < 0.003`. The conclusion
  `1/(1-zmax) <= 3` stands.

## 3. Item 2: the two-sided comparison and the gap (PASS with repair R-O4L13-1)

The lemma is true. My verifier checks, with exact rational interval bounds:

* the base `2a/(1-1/N_0)^2 <= 1/4 <= E(1/N_0)`;
* `g'' >= 0` on `[0, X_1]` (from `3Q >= 4a`, `Q >= (1-x)^2`);
* the upper-step inequality `g'(x) >= g(x)[-1/2 + (E+E_2/N_0)/(1+g) +
  2(E+E_2/N_0)^2/(N_0(1+g)^2)]`, using `N eta_k >= 16/21`;
* the lower-step inequality `g'(x+1/N_0) + g(x) a_1(x) <= E(x)`, using
  `eta_k <= a_1(x)/N`;
* the invariant pointwise at `N = N_0` for every `k <= N_0/4+1`, with exact
  rational bounds on `g`.

**R-O4L13-1.** The displayed proof claimed `E+2E^2/N <= 97/125 <= N eta_k`.
The last step is false: `N eta_k = N^2/((N-k+1)(2N-k))` ranges over
`[1/2, 16/21+O(1/N)]` on `1 <= k <= cN+1`, and `97/125 = 0.776 > 16/21`.
The chain also silently dropped the `1+g` denominators, and the derivation
of the upper step from `g' >= 0` alone was invalid (the `g` factor and the
convexity `g(x')-g(x) >= g'(x)/N` are needed); the lower-step paragraph was
garbled ("hmm, precisely") and displayed an inequality in the wrong
direction. The corrected proof is in the note; its two inequalities are the
ones checked above.

The gap of Lemma 13.3 is also verified end-to-end, exactly: for
`N = 200, 201` and every `1 <= t <= cN+1`, with `rho(t) = a_{t-1}/a_t` from
the exact coefficients and a rational upper bound for `f_inf`,
`rho(t) <= f_inf(t/N)(1-1/(4N))`.

## 4. Item 3: `(MI)` for every `N` (PASS with repairs R-O4L13-4, R-O4L13-5)

* Base range: `Var_j(N) <= b_j^2/N` recomputed exactly for every
  `3 <= N <= 40` and both laws, and by the certified fixed point
  `floor(a_{k-j}^2 10^60/a_k)` with the truncation `(M-j+1)10^-60` for
  `41 <= N <= 199`. The `b_j` are consistent with
  `sup_{N<=40} N(S_j-1) <= b_j^2` (and `(b_j-1)^2 < sup` for `gA_4`).
* The all-pairs inequality `|T_{j,j'}-1| <= b_j b_{j'}/N` verified exactly at
  `N = 3..6` for all `0 <= j, j' <= 9`.
* The `tau` inequality `N(tau_j+tau_j') <= b_j b_{j'}` needed by the lower
  half: checked for every pair at `N = 3..40` with the exact `tau`, and for
  `41 <= N <= 199` and `N >= 200` with the Markov bound
  `tau_j <= e^{8(j-1)} r_8^N` (`r_8 = r(2980) < 1`, `N r_8^N` decreasing).

**R-O4L13-4.** The tail extension in Theorem 13.8 read "`Poly_j >= 0` for
`k > K0j`". With `S_j-1 <= E[Poly_j]-1 + Tail_j + sum_{k>K0j} A_k(1-Poly_j)`
the proof needs `Poly_j >= 1` there; `Q_0 >= 1` on `[c, 2+9/N_0]` holds
(checked exactly), so the conclusion stands.

**R-O4L13-5.** Theorem 13.9 derived `tau_j+tau_j' <= b_j b_{j'}/N` "from
Theorem 13.8", which only bounds variances. The `tau` bound is the Markov
bound above (as in Proposition 8.1's proof), and it is now stated so. The
note also now cites Lemma Z3 of law4 (R-X4-1) for `V'_0 >= (39/400)^9`,
alongside R-X6-8.

## 5. Item 4: the `L chi^2` constant (PASS)

`8(1/U'_0+1/V'_0)(sum_j |c_j| b_j)^2` with `U'_0 = 0.322088`,
`V'_0 = 0.286453`, `S_c = 24.43` is `31491.9` ("about `3.1*10^4`"), and with
`V'_0 = (39/400)^9 = 7.962*10^-10` it is `5.996*10^12` ("about
`6.0*10^12`"). `L/N = 4e/(e-3) <= 8` holds at `e = 512` and for `e >= 6`.
Corollary 13.10 removes only the `(MI)` conditionality: it keeps the
hypotheses `U'_0 >= 0.322088`, `V'_0 >= 0.286453` and
`sum_j |(d_V)_j| b_j <= sum_j |c_j| b_j`, and says explicitly that these
are not bounds on `L chi^2` for the full problem. (`V'_0 = 0.286453` is the
`e = 8` value of R-X6-8 and is conservative against the `e = 64` value
`0.286460`.)

## 6. Item 5: scope (PASS)

By exact text pins: `O4 stays **OPEN**`, `(Info-Upper)` not upgraded, no leaf
upgraded, no milestone completion claimed, no general lower bound, no
`sorry`/`admit`/`axiom`, exactly `eps = 1/20`, Theorem 7.5 retired and not
used, and none of the previously removed claims (`0.999999931426`,
`2.191457`, the `nonincreasing` monotone-tail claim) reintroduced.

## 7. Item 6: the verifier (PASS with repair R-O4L13-7)

Rerun: `OK: 6399 exact checks passed` in 435 s with 32 MB peak (the note said
"about 7 minutes", "under 30 MB" - now corrected to about 32 MB);
`--mutations`: 12 of 12 caught; `--fast`: 3107 checks. The default set also
runs green in two chunks under the shared machine's wall limit (F+J with the
full `CERT`, 7 min 17 s, then E2+G+H+I, 42 s), and after the last prose
repairs `--fast` re-ran block `[J]` for `j <= 4` and all static pins.

**R-O4L13-7 (deficiencies recorded).**

* `[D1]` checks `Emax + 2Emax^2/N_0 <= 16/21`, and `[D2]` checks a mixed
  inequality; neither tests the actual step inequalities of Lemma 13.2 at
  the stated strength (the audit verifier does).
* `[J]` pins only the `c_1` and `K` columns of the table (half-unit windows),
  not `c_1+K/N_0+T_0'`, and not the `b_j` or `b_j^2`; the count `6399` is not
  asserted in the code.
* `F_2_bound` uses `A(lo) S_6(u(hi))`, which is not a lower bound of `s` on
  `[lo,hi]` (see R-O4L13-3).
* Statement-level slackenings that survive: the `Q_0` certificate interval
  can be shortened to `[1/N_0, c]`, the tail constant `4.49` can be replaced
  by `1`, `d['c0'] == 0` can be weakened to `<= 0`, and the base-range
  `tau` term can be dropped. `[E2]` checks `prod Q_0 + Q_2/N^2` (stronger than
  the note's display) only at sampled `k <= K0j`.
* My verifier's own mutations: 9 of 9 caught; it has the same
  tail-constant weakness as the target.

## 8. Item 7: the gap map (PASS)

The law13 paragraph of the O4 entry quotes `6399` exact checks, about 7
minutes, 12 of 12 mutations, is labelled **unaudited**, and upgrades no
label (O4 stays **OPEN**, `(Info-Upper)` stays a conjecture). The `E22`
entry is unchanged: this note touches no decoder content. I added a dated
audit sub-entry to the O4 section with the AUDIT-STATUS quoted verbatim
from Section 0 above.

## 9. Repairs

* **R-O4L13-1** (Lemma 13.2 proof). The false chain `97/125 <= N eta_k` and
  the dropped `1+g` denominators; the garbled lower step. The corrected
  proof is checked exactly by the audit verifier. Applied in the note.
* **R-O4L13-2** (Lemma 13.5 / Status item 2). Taylor degree `11 -> 10`; the
  certificate target `f(1-1/(4N_0)) -> f`. Applied in the note.
* **R-O4L13-3** (Lemma 13.5 / verifier `F_2_bound`). The mixed `lo/hi`
  evaluation is not a certified bound; the rigorous maximum is `1983.05` /
  `33.64`, below `Q_2`. Applied in the note.
* **R-O4L13-4** (Theorem 13.8 proof). `Poly_j >= 0 -> Poly_j >= 1`. Applied
  in the note.
* **R-O4L13-5** (Theorem 13.9 proof). The `tau` step cited Theorem 13.8; it
  is a Markov bound. Applied in the note.
* **R-O4L13-6** (Lemma 13.3). `zmax <= 0.556 -> zmax < 0.003`; the
  conclusion stands. Applied in the note.
* **R-O4L13-7** (companion verifier). Recorded deficiencies (Section 7);
  no change to the verifier.

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, the `B = L`
  information slice `h = L`, `e = L/4` (`L = 4e`, `m = 4`, `N = e-3`): is
  the touching-majorant argument of `x10-o4-law13-506.md` correct, complete
  and in scope, and are `c_0 = 0`, the Laurent certificate `c_1+K/N_0+T_0'
  <= b_j^2` for `j = 1..9` and `(MI)` for every `N >= 3` actually proved?
- **Result.** Yes after repairs R-O4L13-1--R-O4L13-7. `c_0(j) = 0` exactly,
  every table entry and the tightest row `1216.783423 <= 1225` reproduce
  exactly; the comparison and the gap are verified exactly; the base range
  `[3,199]` is recomputed; the pair and `tau` checks hold. The displayed
  proofs of Lemmas 13.2, 13.3, 13.5 and Theorem 13.8 needed repairs; all
  conclusions stand. No leaf is upgraded and O4 stays **OPEN**.
- **Epistemic class.** Independent audit of an analytical research note:
  exact rational computation with my own verifier (22046 exact checks, 88 s,
  28 MB), no shared code; imports taken at their audited scopes; not
  Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e-3`; the imported audited lemmas at their scopes with
  R-L1--R-L5, R-X3-1--R-X3-11, R-X4-1--R-X4-12, R-X7-1--R-X7-6,
  R-X8-1--R-X8-6, R-O4L9-1--R-O4L9-5, R-O4L10F-1--R-O4L10F-8,
  R-O4L11-1--R-O4L11-5 and R-O4L12-1--R-O4L12-4 in force. Theorem 7.5 not
  used.
- **Evidence.** Sections 2-8;
  [verify_506_x10_o4_law13_audit.py](verify_506_x10_o4_law13_audit.py)
  (default `22046` exact checks in 88 s, 28 MB peak; `--mutations` 9 of 9
  caught; `--fast`/`--quick`/`--only=`/`--progress` development flags);
  the target verifier rerun (`6399` checks, `12` of `12` mutations).
- **Failed approaches / things not re-derived.** The note's displayed
  Lemma 13.2 proof (wrong constant chain) and its verifier's `[D1]`/`[D2]`
  (do not test the steps); the `F_2` bound with `A(lo)S_6(u(hi))`. Not
  re-proved here: the imported lemmas Q1, Q2, Z0, Z2, Z3, C0, X1, X2, X3,
  L1, Proposition 8.1 and Theorem 7.4.
- **Recommended next packet.** The decoder remainder of `X10'` (E22) and the
  full `(P-sound)` for `B > L` remain the O4 blockers; for the note, a
  re-audit is not needed for the repaired proofs (they are checked by the
  audit verifier), but the companion verifier's `[D]` block should be
  strengthened to the actual comparison inequalities.
- **Branch and commit.** `research/506-s50-o4law13audit-20261219`, based on
  `origin/research/506-s50-o4law13-20261219` (`f8d409f3`) with
  `origin/optimal-noisy` merged; commits `175e7981` (audit verifier) and the
  review/repair commit; signed per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L13-1–R-O4L13-7; the note merges as an audited partial note with corrected proofs, and O4 stays **OPEN**.
