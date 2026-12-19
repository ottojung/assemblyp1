# Independent audit of the O4 law12 note: the weighted identity for `R_j` and the diagonal certificates for `j = 2..9` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-O4L12-1--R-O4L12-4**
(applied on this audit branch, Section 13). No general lower bound; no
milestone completion; `(Info-Upper)` stays a **conjecture** and `O4` stays
**OPEN**. Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. Session 50, 2026-12-19, branch
`research/506-s50-o4law12audit-20261219`, based on
`origin/research/506-s50-o4law12-20261219` (`35f71563`) with
`origin/optimal-noisy` merged first. I did not write the audited note and I
did not reuse its verifier code; my verifier is
`verify_506_x10_o4_law12_audit.py` (written from the definitions, no shared
code).

Audit target: `x10-o4-law12-506.md` at
`origin/research/506-s50-o4law12-20261219` (`35f71563`), companion verifier
`verify_506_x10_o4_law12.py`, and the O4 gap-map entry of
`m2-gap-map-506.md`.

Companion verifier of this audit: `verify_506_x10_o4_law12_audit.py`
(standard library only, exact integers and `fractions.Fraction`): the two
`m = 4` chain laws enumerated from the substitution model, the cumulants from
the log-mgf series, the moment polynomials against exact powers, Lemma 12.1
in both forms, the Riccati chain and its alternating truncations, the ratio
identity, the geometric/`W` majorants, the Bernstein nonnegativity, the
shifted factor majorant at every `k <= K_0`, the product majorant at every
`k <= K0j` for every `j = 2..9`, the two-piece tail against the exact tail,
the `b_j` by exact fixed point, the Laurent coefficients with the closed forms
for `c_0` and `c_1`, `K <= K_ub` for every `j`, the exact `N_max` table plus
the corrected endpoints, the base range with the exact `tau`, and exact text
pins of the note. Default run: `OK: 12359 exact checks passed` (4 min 28 s,
peak memory about 60 MB, far below 1.5 GB; `--fast`, `--long` and
`--blocks=A,B,...` for chunked runs).

Labels as in the audited note: **proved here**, **imported audited**,
**computed exact** (evidence for the displayed instances only), **computed
certified interval**, **computed float** (evidence only), **heuristic**,
**conjecture**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 12.1: `S_j = sum_k A_k R_j(k+j) = sum_k A_k prod_{i<=j} rho(k+i)` for every `j >= 1`, and `S_j - 1 = -sum_{k>M-j} A_k + sum_{k<=M-j} A_k (R_j(k+j) - 1)` (`j = 1` is law11's Lemma 11.1); the proof, and an exact check at small `N` for several `j` | **PASS** (proof re-derived: `R_j(k+j) = prod_i A_{k+i-1}/A_{k+i} = prod_i rho(k+i)` and the index shift `l = k+j`; both forms checked exactly with my own code for `j = 0..9` and `N = 1..6`, both laws, `S_0 = 1` included) |
| 2 | The product majorant from the audited single-factor majorant at shifted arguments, the two-piece tail, and the exact rational certificate: for every `j = 2..9` and both bulk laws, `S_j <= 1 + b_j^2/N` on `3 <= N <= N_max(j)` and `Var_j <= b_j^2/N` on `3 <= N <= N_max(j)-1`, with `N_max(j)` between `18343020975` (`gT_4, j = 2`) and `32277387901602820329578717219961366841354` (`gA_4, j = 9`); the `b_j` values, the endpoints exactly (certificate holds at `N_max`, fails at `N_max+1`), and the tail bounded, not dropped | **PASS with repairs R-O4L12-1, R-O4L12-2** (all `16` `N_max` reproduce exactly and the certificate holds at each and fails at `N_max+1`; every `b_j` is pinned by exact fixed point; the exact tail is dominated by the two-piece Markov bound at sampled `N`; but the displayed monotone-tail claim is false - exact counterexample `gT_4, j = 2, N = 203`, ratio `2.2548...` - and is replaced by the proved `N*Tail_j(N) <= e^{3/2} T_0(j)`, under which only `4` endpoints shrink and all still exceed `33670873`; the `r_8` bound was cited in the wrong direction and is corrected) |
| 3 | Hence (MI) holds on `[3, 33670873]` for every pair `0 <= j, j' <= 9` and both laws; the assembly from the per-j bounds and the `b_j` | **PASS** (`j = 0` Lemma Z0, `j = 1` law11 Corollary 11.9 (`[3, 33670873]` for `gT_4`), `j = 2..9` Theorem 12.6 since every corrected `N_max'(j) >= 33670873`, and Proposition 8.1 (repaired, R-X8-1) for the pairs; the exact pair table at `N = 3..8` for every pair reproduces with the pinned `b_j`) |
| 4 | The obstruction: no diagonal is closed for all `N`, because `c_0(j) = Q_0(mu)^j - 1 > 0` and the limit majorant at the mean is exactly `1`, so every polynomial majorant has `c_0 >= 0`; no touching majorant is constructed; the argument is complete for the scheme it claims (not for all analyses) | **PASS** (`W(mu) = rhoB_inf(mu)(rhoB_inf(mu)-1)` exactly, `G_inf(mu) = rhoB_inf(mu)-1` is the nonnegative root, `f_inf(mu) = 1` exactly, `Q_0(mu) > 1` and `c_0(j) = Q_0(mu)^j - 1 > 0` for every `j = 1..9`; any polynomial majorant `P` of `f_inf^j` on `[0,c]` has `P(mu) >= 1`, so its `c_0 = P(mu)-1 >= 0`; the note explicitly limits the conclusion to this certificate scheme) |
| 5 | Scope: `(Info-Upper)` stays a conjecture; O4 stays OPEN; no leaf upgraded; milestone 2 not claimed complete; no general lower bound; no new axiom, sorry or admit; exactly `epsilon = 1/20`; no claim removed by an earlier audit reintroduced; Theorem 7.5 not used | **PASS** (Status, Section 7, Section 8 and the Ledger keep all of these; exact text pins: no `sorry`/`admit`/`axiom`, no `0.999999931426`, no `2.191457`, no `1/Var`, no `nonincreasing`; Theorem 7.5 appears only as retired and unused; exactly `eps = 1/20`) |
| 6 | The verifier: rerun it (`10487` exact checks, about `40` s, `11/11` statement-level mutations); its checks test the stated claims at the stated strength and are not vacuous (further mutations, including statement-level ones); exact values pinned by exact parsing rather than substring tests | **PASS with repair R-O4L12-3** (rerun `OK: 10487 exact checks passed` in 30-37 s; `--mutations` 11 of 11; deficiencies recorded: the count `10487` is not asserted, the `b_j` table is not pinned, `K <= K_ub` is checked only at `j = 2`, two constants were used in the wrong direction (repaired), and several statement-level slackenings survive; the `N_max` pins are exact equality after exact parsing, the `c_0`/`K_ub` pins are half-unit windows on exact rationals) |
| 7 | The gap-map update: the O4 entry text is accurate, labelled unaudited, and upgrades no label | **PASS with repair R-O4L12-4** (the law12 paragraph quotes the correct check count and mutation result, is labelled **unaudited**, and keeps O4 OPEN; this audit adds a dated sub-entry with the AUDIT-STATUS below, labelled unaudited for the repaired note, upgrading no label) |

## 1. Method and scope

I read the target from scratch at `35f71563` and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4 and
E22 entries of [m2-gap-map-506.md](m2-gap-map-506.md), the law11 note
[x10-o4-law11-506.md](x10-o4-law11-506.md) with its review
[x10-o4-law11-506-review.md](x10-o4-law11-506-review.md) (R-O4L11-1--R-O4L11-5
in force), the law10 fix re-audit
[x10-o4-law10fix-506-review.md](x10-o4-law10fix-506-review.md)
(R-O4L10F-1--R-O4L10F-8), the law9 note with its review
(R-O4L9-1--R-O4L9-5), the law8 note with its review (R-X8-1--R-X8-6), and
the law7/law6/law5/law4/law3 notes with their reviews. Their repairs stay in
force; the target reintroduces none of the repaired statements (checked by
exact text pins). Theorem 7.5 is not used.

The target has a Status, Sections 1-9 and a Ledger, with no verdict table,
so I checked every claim of its Status list (items 1-5), Sections 2-5,
Section 6 and its table, Section 7 and the Ledger.

Two independent computations matter below. First, the bulk laws: I
enumerate all `4^4` noisy words of a 4-window from the substitution model
(`K(a,a) = 19/20`, matching weight `57 = 19*3`, others `1`, denominator
`60^4`) and count internal `(T,C)` edges. For `AAAA` I get
`(12949201, 10798, 1)/60^4` and for `TTTT` `(12347649, 609102, 3249)/60^4`,
matching Section 1. Second, the cumulants from the log-mgf series:
`kappa_1 = 1/1200`, `kappa_2 = 10793/12960000` for `gA_4`, and
`kappa_1 = 19/400`, `kappa_2 = 65873/1440000` for `gT_4`.

## 2. Item 1: Lemma 12.1 (PASS)

For `R_j(k) = A_{k-j}/A_k` (zero for `k < j`),
`R_j(k+j) = A_k/A_{k+j} = prod_{i=1}^{j} A_{k+i-1}/A_{k+i} =
prod_{i=1}^{j} rho(k+i)`, and summing against `A_k` gives
`sum_k A_k R_j(k+j) = sum_k A_k^2/A_{k+j} = sum_l A_{l-j}^2/A_l = S_j`
with `l = k+j`. The second form subtracts `sum_{k<=M-j} A_k = 1 -
sum_{k>M-j} A_k`. I checked both forms exactly, with my own code, for
`j = 0..9` and `N = 1..6`, both laws (`S_0 = 1` for `j = 0`); `j = 1`
coincides with the audited Lemma 11.1.

## 3. Item 2: the product majorant, the tail and the certificate (PASS with repairs R-O4L12-1, R-O4L12-2)

**The shifted factor majorant.** Lemma 12.2 is Lemma 11.3 (repaired,
R-O4L11-3) applied at the index `t = k+i-1 <= floor(cN)`; every step of the
proof is the audited one. I checked exactly, for `N = 200, 201, 250, 400`
and every `k <= K_0`, both laws, `rho(k+1) <= rhoB(k+1)/(1+t_2(k+1))` and
`rhoB(k+1)/(1+t_2(k+1)) <= Poly_1(k/N;N)`, with `t_2 <= G` re-derived from
the alternating truncation table.

**The product majorant.** Lemma 12.3 multiplies the factor bounds for
`1 <= i <= j` when `k+j-1 <= floor(cN)`. I checked the product inequality
exactly at every `k <= K0j` for every `j = 2..9` separately (the note's
verifier only checks the cumulative products for `i = 2..9` along `j = 9`'s
range, which is the same statement for all `j`).

**The two-piece tail.** Lemma 12.4 splits at `K1 = floor(N/2)`: on
`k <= K1`, `R_j(k+j) <= rhoB(K1+j)^j` (monotone `rho`, `rho <= rhoB`); on
`k > K1`, `R_j(k+j) <= rho(M)^j = (N p_1/p_2)^j`; then Markov on `e^{sX}`.
I checked the exact tail `sum_{k>K0j} A_k R_j(k+j)` against the bracket at
`N = 200, 201, 250, 400`, both laws, every `j = 2..9`: it is dominated, so
the tail is bounded, not dropped.

**The `b_j`.** `b_j = ceil(sqrt(sup_{3<=N<=200} N(S_j-1)))` is recomputed
from the exact law with a `10^50` fixed-point upper bound and a lower bound:
for every `j = 1..9`, `b_j^2 >= sup` and `(b_j-1)^2 < sup`. The table of
Section 1 is correct.

**The certificate and the endpoints.** The exact Laurent coefficients give
`c_0(j) = Q_0(mu)^j - 1` and the closed-form `c_1(j)` (Section 5); both
equalities are checked against my own independently computed Laurent
series for every `j = 1..9`. `K = sum_{q>=2} max(c_q,0)/N_0^{q-2}` satisfies
`K <= K_ub` for every `j` (the note's verifier checks this only at `j = 2`),
and `K_ub >= 0`. All `16` `N_max(j)` values of the Section 6 table
reproduce exactly, and for each the certificate holds at `N_max(j)` and
fails at `N_max(j)+1`.

**R-O4L12-1: the monotone tail is false as displayed.** The note claims
`N * Tail_j(N) <= T_0(j) := N_0 * Tail_j(N_0)` for every `N >= N_0`. This is
false: at `gT_4, j = 2, N = 203` the exact ratio is `2.2548...`, and every
`j` has such a violation near `N = 201..203` for at least one law (the
floor of `N/4` jumps and `rhoB(K1+j)` does not decrease fast enough). What
the argument actually proves is `N * Tail_j(N) <= e^{3/2} T_0(j)` (the
first piece carries `e^{s(r-r_0)/4} <= e^{3/2}`, the second
`e^{s(r2-r2_0)/2} <= e`), and with `T_0' = e^{3/2} T_0` the corrected
endpoints `N_max'(j)` are `32277387901602820329578717219961366840302` for
`gA_4, j = 9` and `...485`, `...304`, `...422` for `gT_4, j = 7, 8, 9`
(the other `12` entries are unchanged). All still exceed `33670873`
(the smallest is `18343020975`), so Theorem 12.6's useful range and the
`(MI)` assembly are unchanged. **Repair note:** applied in the note
(Section 4 and Theorem 12.6, dated), narrowed, not strengthened.

**R-O4L12-2: the `r_8` bound is used in the wrong direction.** With
`r(E) = p_0/E^2 + p_1/E + p_2` decreasing in `E`, `r_8 = r(e^8) <= r(E)` needs
`e^8 >= E`, i.e. a lower bound `e^8 >= 2980`, not the cited `e^8 <= 2981`
(which gives `r(2981) <= r_8`). The conclusion
`2N_0 e^{8(j-1)} r_8^{N_0} <= c_0` still holds with the valid
`r_8 = r(2980)` for every `j = 1..9` and both laws (checked exactly). The
same wrong direction appears for `r_2 = phi(2) e^{-1}`: the verifier used
`phi/E_s` with `e^2 <= 7.39`, which is not an upper bound of `r_2`; the
valid bound is `phi/2.718`. **Repair note:** applied in the note
(Theorem 12.6 proof) and in the companion verifier (`[I]`, `[J]`).

## 4. Item 3: the `(MI)` assembly (PASS)

For `N` in `[3, 33670873]` and both bulk laws: `j = 0` is Lemma Z0
(`T_{0,j'} = 1 - tau_{j'}` and `N tau_{j'} <= 1`, `b_0 = 1`); `j = 1` is
law11 Corollary 11.9 (the `gT_4` endpoint is exactly `33670873`); `j = 2..9`
is Theorem 12.6, since every corrected `N_max'(j) >= 33670873`. Proposition
8.1 (repaired R-X8-1) then gives `|T_{j,j'}-1| <= b_j b_{j'}/N` for every
pair `j, j' >= 1`, and Lemma Z0 for the pairs with a zero index. The exact
pair table at `N = 3..8` for every `0 <= j, j' <= 9` reproduces with the
pinned `b_j`, so the assembly is consistent with the exact laws. This is
`(MI)` on `[3, 33670873]`, not for all `N`.

## 5. Item 4: the obstruction (PASS)

At `mu = p_1+2p_2`, with `rhoB_inf(x) = x p_0/(p_1(1-x))`, I checked
exactly `W(mu) = rhoB_inf(mu)(rhoB_inf(mu)-1)`, so `G_inf = rhoB_inf - 1` is
the nonnegative root of `G(1+G) = W`, and `f_inf(mu) = rhoB_inf/(1+G_inf) =
1` exactly. Every polynomial majorant `P` of `f_inf^j` on `[0,c]` satisfies
`P(mu) >= 1`, hence its constant Laurent term `c_0 = P(mu)-1 >= 0`; equality
requires touching at `mu`. The constructed product does not touch:
`(1-mu) Geo(mu) > 1`, `W_u(mu) > W(mu)`, `t_2(mu) < G_inf(mu)`, so
`c_0(j) = Q_0(mu)^j - 1 > 0` with `Q_0(mu) > 1` (checked exactly for
`j = 1..9`). No touching majorant is constructed, and the note says
whether one exists is open. The argument is complete for this certificate
scheme; the note explicitly says nothing about other analyses, and I agree
with that scope.

## 6. Item 5: Scope (PASS)

The Status, Section 7, Section 8 and the Ledger keep `(MI)` open beyond
`33670873`, `(Info-Upper)` a **conjecture**, `O4` **OPEN**, no leaf
upgraded, milestone 2 not claimed complete, no general lower bound, no new
`axiom`/`sorry`/`admit`, exactly `eps = 1/20`, and Theorem 7.5 retired and
unused. Exact text pins confirm none of the earlier-removed claims is
reintroduced (`0.999999931426`, `2.191457`, `1/Var`, `nonincreasing` all
absent). The note works only on the `B = L` slice, `e = L/4`, `m = 4`,
`N = e-3`.

## 7. Item 6: The verifier (PASS with repair R-O4L12-3)

**Rerun.** `OK: 10487 exact checks passed` (37 s before my repairs, 30 s
after). `--mutations`: 11 of 11 caught (67 s before, 53 s after). Every
`check()` failure raises `AssertionError`, and check names are unique (a
duplicate raises).

**What is checked.** The laws from the substitution model, moments against
exact powers, the weighted identity exactly, the ratio identity, the
pointwise majorant at sampled `N`, the product majorant for the cumulative
products `i = 2..9`, the end-to-end inequality at sampled `N`, the tail
facts, the `j = 1` cross-check against law11, the `j = 2` Laurent sums, the
certificate with the exact `N_max` table, the base range, the pair table,
and the text pins. The checks are not vacuous: each exercises a real
computation, and the `N_max` pins are exact equality after exact parsing
(not substring tests); the `c_0`/`K_ub` pins compare exact rationals within
half a unit of the last displayed digit.

**Deficiencies (R-O4L12-3, recorded).**

* The check count `10487` is not asserted anywhere: a silently removed check
  block with unique names would go unnoticed. (My verifier pins its own
  default count.)
* The `b_j` table of the note is not pinned at all.
* `K <= K_ub` is checked only at `j = 2` (`[H2]`); `[I]` checks `K_ub >= 0`
  but never `K <= K_ub` for `j = 3..9`, although `K_ub` is what the
  certificate uses.
* Two constants were used in the wrong direction (`r_8` with `e^8 <= 2981`,
  `r_2` with `e^2 <= 7.39`); both are repaired in the note's verifier and
  checked in the correct direction by my verifier.
* The mutation claim is reproduced, but it runs in `--quick --fast` mode,
  where `[B]` is skipped, and a mutant counts as caught if its check-name
  manifest changes. With the manifest held fixed, several statement-level
  slackenings still survive: dropping the `N_max+1` failure check, doubling
  the `b_j` product in `[K]`, weakening `K <= K_ub` at `j = 2`, `N_max` pin
  to `<=`, `c_0 > 0` to `c_0 != 0`, `N_max >= 33670873` to `>= 0`,
  `tau <= c_0` to `tau <= 1`, dropping the tail-decrease check, relaxing the
  scaled Laurent bound, `t_2 <= G` to `2G`, the `kappa_2` pin to `> 0`. These
  are sensitivity limits from the margins, not incorrect checks.

## 8. Item 7: The gap map (PASS with repair R-O4L12-4)

The O4 entry's law12 paragraph is accurate: it quotes `10487` exact checks
in about `35` s (I measure 30-37 s), 11 of 11 statement-level mutations, the
identity, the majorant, the two-piece tail, the certificate, the `N_max`
range, the `(MI)` range `[3, 33670873]`, the structural obstruction, and it
keeps `(MI)` open, `(Info-Upper)` a **conjecture** and O4 **OPEN**. It is
labelled **unaudited**, and it upgrades no label. This audit adds a dated
sub-entry with the AUDIT-STATUS below, recording R-O4L12-1--R-O4L12-4 and
labelling the repaired note **unaudited** (only this audit is independent).
The E22 entry is unchanged and stays OPEN.

## 9. The note and its companion verifier: further detail

**Base range with the exact `tau`.** For `3 <= N <= 40` I recomputed `S_j`
and `tau_j` exactly for both laws, and for `41 <= N <= 199` the fixed-point
upper bound of `S_j` with the explicit truncation `(M-j+1) 10^-60`; with the
exact `tau_j` the conclusion `Var_j <= b_j^2/N` holds for every `j = 1..9`
(the worst margin is `0.1217` at `gA_4, N = 199, j = 1`). The note's verifier
`[J]` uses `tau_up = e^{8(j-1)} r_8^N` with the wrong `r_8`; the exact `tau`
is in fact larger than that bound at `gA_4, j = 9, N = 41`, so the check was
not a proof of the `Var_j` conclusion there (the conclusion itself is true,
as the exact check shows). Repaired with R-O4L12-2.

**The `j = 1` cross-check.** The Laurent coefficients reproduce the audited
law11 values: `c_0 = 2.2407627264684377...*10^-10` and
`c_1 = 1200.7795505019678...` for `gA_4`, and `N_max = 107994201411`
(`gA_4`) / `33670873` (`gT_4`) from the exact `K`.

**The `N_max` table.** All `16` entries reproduce exactly from
`floor((b_j^2 - c_1 - K_ub/N_0 - T_0)/c_0)`, each holding at the endpoint
and failing at the next integer.

## 10. Repairs from this audit (dated 2026-12-19)

* **R-O4L12-1** (Section 4, monotone tail; Theorem 12.6; Section 6 table;
  Status item 4; Theorem 12.7; Ledger Result). `N * Tail_j(N) <= T_0(j)` is
  false for every `j` near `N = 203` (exact maximum ratio `2.2548...` at
  `gT_4, j = 2, N = 203`); the proved statement is
  `N * Tail_j(N) <= e^{3/2} T_0(j)`. **Repair note:** applied in the note
  (narrowed, with the corrected endpoints `N_max'(j) >= 33670873`); the
  `[3, 33670873]` range is unchanged.
* **R-O4L12-2** (Theorem 12.6 proof; companion verifier `[I]`, `[J]`). The
  `r_8` and `r_2` bounds were used in the wrong direction (`e^8 <= 2981`,
  `e^2 <= 7.39`); with `r(E) = p_0/E^2+p_1/E+p_2` decreasing, the valid
  sides are `e^8 >= 2980` and `e >= 2.718`. **Repair note:** applied in the
  note and in the companion verifier; the conclusions are unchanged.
* **R-O4L12-3** (companion verifier). The count is not asserted, the `b_j`
  table is not pinned, `K <= K_ub` is checked only at `j = 2`, and several
  statement-level slackenings survive. **Repair note:** recorded; the count,
  `b_j`, `K <= K_ub` and the repaired constants are checked at full strength
  by my audit verifier.
* **R-O4L12-4** (gap map). A dated audit sub-entry with the AUDIT-STATUS is
  added to the O4 entry, labelled **unaudited** for the repaired note,
  upgrading no label. **Repair note:** added below.

## Ledger

* **Question.** At exactly `eps = 1/20`, gap-map leaf O4, the `B = L`
  information slice `h = L`, `e = L/4` (`L = 4e`, `m = 4`, `N = e-3`): is
  the extension of the weighted second-order route to `R_j` for `2 <= j <= 9`
  correct, is the exact rational certificate with the `b_j` of law8 valid on
  the stated ranges and exactly at its endpoints, does it give the two-sided
  `(MI)` on `[3, 33670873]`, and is the negative statement about the
  structural cap complete for the scheme?
* **Result.** Yes after repairs R-O4L12-1--R-O4L12-4. Lemma 12.1 holds in
  both forms; the shifted factor and product majorants hold at every `k` for
  every `j = 2..9`; the two-piece tail dominates the exact tail; every `b_j`
  is pinned; all `16` `N_max` reproduce exactly with the certificate holding
  at each and failing at the next integer; the constant term is
  `c_0(j) = Q_0(mu)^j - 1 > 0` and `f_inf(mu) = 1` exactly, so every
  polynomial majorant of the scheme has `c_0 >= 0` and none closes a
  diagonal for all `N`. The displayed monotone-tail claim was false and is
  narrowed to `e^{3/2} T_0` (the corrected endpoints still all exceed
  `33670873`), and two constants were used in the wrong direction. The
  two-sided `(MI)` holds on `[3, 33670873]` for every pair and both laws;
  it is open beyond. `(Info-Upper)` stays a **conjecture**; O4 stays
  **OPEN**.
* **Epistemic class.** Independent audit with exact rational computation and
  exact polynomial certificates; the repaired note is unaudited; this audit
  is independent.
* **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the `B = L`
  slice; `m = 4`, `N = e-3`; imports at audited scopes with R-L1--R-L5,
  R-X3-1--R-X3-11, R-X4-1--R-X4-12, R-X7-1--R-X7-6, R-X8-1--R-X8-6,
  R-O4L9-1--R-O4L9-5, R-O4L10F-1--R-O4L10F-8 and R-O4L11-1--R-O4L11-5 in
  force. Theorem 7.5 is not used. No claim removed by an earlier audit is
  reintroduced.
* **Evidence.** `x10-o4-law12-506.md` (Sections 1-9 and Ledger);
  `verify_506_x10_o4_law12.py` (10487 checks, 30-37 s; 11/11 mutations);
  `verify_506_x10_o4_law12_audit.py` (12359 checks, 4 min 28 s, about 60 MB;
  exact counterexamples and corrected endpoints); the audited law11, law10
  fix, law9 and law8 notes with their reviews.
* **Failed approaches.** The pointwise Riccati-majorant scheme (Theorem
  10.9); the first-order saddle point (comparison false); the Edgeworth
  route with explicit remainder (obstructed below `N ~ 2.1*10^8`); the
  uniform Fisher route (retired); and now the polynomial-majorant cap: a
  positive constant term `c_0(j)` ends every `j` at a finite `N_max'(j)`,
  and no polynomial majorant of `f_inf^j` can have `c_0 < 0`.
* **Recommended next packet.** Either construct a majorant touching
  `f_inf^j` at `mu` (which would give `c_0 = 0`), or a genuinely asymptotic
  argument for `N > N_max`; independently, the decoder remainder of `X10'`
  (O4) and the full `(P-sound)` for `B > L` remain.
* **Branch and commit.** `research/506-s50-o4law12audit-20261219`, based on
  `origin/research/506-s50-o4law12-20261219` (`35f71563`) with
  `origin/optimal-noisy` merged first; signed commit per `AGENTS.md`,
  pushed by the ssh URL.

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L12-1-R-O4L12-4 (applied on this audit branch); every packet item passes after the repairs, the repaired note is unaudited, and O4 stays **OPEN**.>>

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O4L12-1–R-O4L12-4; the note merges as an audited partial note with corrected tail constants, and O4 stays **OPEN**.
