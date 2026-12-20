# Audit of the vertex-degree singleton-fibre note: the Euler-fibre cap, the difference circulation and the full-window chain bound (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R-O1D-1-R-O1D-3, applied on
this branch to [x10-o1-d0-506.md](x10-o1-d0-506.md) and to the O1 entry of
[m2-gap-map-506.md](m2-gap-map-506.md); every packet item passes after the
repairs and O1 stays OPEN.** Session 50, 2026-12-20, branch
`research/506-s50-o1d0audit-20261220`, based on
`origin/research/506-s50-o1d0-20261220` at `9aa17c89` (which contains
`origin/optimal-noisy` at `91d81ce6`). Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate. Milestone 2 is not claimed, no general
lower bound is proved, and leaf O1 stays **OPEN**.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Goal 1: `D = 0` at the vertex degree documented as an obstruction and staying OPEN; the obstruction is real; `r0 in [4,L]` still stands | **PASS** (the obstruction is re-derived; R-O1D-3 clarifies the wording of the `D = 0` route; `r0 in [4,L]` is unchanged) |
| 2 | Goal 2: the proved range, the bound, the constants and the exact base-bound obstruction | **PASS with repairs** R-O1D-1 (the chain bound is on `Sigma_v`, not on `V_v`) and R-O1D-2 (Proposition 3.4's displayed algebra; the conclusion is unchanged) |
| 3 | Goal 3: shared-one exclusion and length rigidity untouched and labelled open | **PASS** |
| 4 | The verifier: `2974` pinned checks, rerun, non-vacuous, exact parsing, further mutations including statement-level ones | **PASS** |
| 5 | Scope: O1 stays OPEN, no leaf upgraded, milestone 2 not claimed complete, no merged statement contradicted, exactly `epsilon = 1/20`, no new axiom/sorry/admit, no claim removed by an earlier audit reintroduced | **PASS** |
| 6 | Gap-map update: the O1 entry text is accurate, labelled unaudited, and upgrades no label | **PASS** (one phrase of the same paragraph repaired under R-O1D-1; an AUDIT-STATUS is appended) |
| -- | Theorem 2.1 (Euler-fibre identity at the vertex degree) | **PASS** |
| -- | Lemma 2.2 (arborescence cap) and its equality remark | **PASS** |
| -- | Theorem 2.3 (signs and product form) | **PASS** |
| -- | Corollary 2.4 (the forced inequality) | **PASS** |
| -- | Theorem 2.5 (`kappa = 2`) | **PASS** |
| -- | Sec. 2.6 obstruction (Propositions 2.6-2.7) | **PASS** |
| -- | Sec. 2.7 exhaustive search table | **PASS** |
| -- | Theorem 3.3 (`TB subset J*` in the range) | **PASS** |
| -- | Proposition 3.4 (monotonicity) | **PASS with repair** R-O1D-2 |
| -- | Sec. 3.4 exact obstruction at large `L` | **PASS** |

**AUDIT-STATUS (2026-12-20, O1 singleton-fibre vertex-degree packet audit).**
Independent audit [x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) §0.
Verdicts of [x10-o1-d0-506.md](x10-o1-d0-506.md) (verifier written for the
audit, [verify_506_x10_o1_d0_audit.py](verify_506_x10_o1_d0_audit.py),
`3637` exact checks, about `23` s, about `50` MB peak RSS): Overall for
merge into `optimal-noisy`: **PASS with repairs** R-O1D-1-R-O1D-3 (applied
on this audit branch); every packet item passes after the repairs and O1
stays **OPEN**.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1D-1-R-O1D-3 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

## 1. Goal 1: the vertex-degree obstruction (item 1)

PASS. I re-derived the four analytical steps from their imports.

* **Theorem 2.1.** Under `(L-1)`-balance against a simple `C`, Theorem 2.1 of
  [x10-o1-tbdec-506.md](x10-o1-tbdec-506.md) gives `c_S(u) = kappa c_C(u)`,
  `kappa = h/p` integral and `p | w`; the support has exactly the `p`
  vertices of `C` with out-degree `kappa`. The Euler-fibre identity of
  [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.4 (as repaired R-r0-1..6) is
  `t_w prod_v (out(v)-1)! = prod_e c(e)! sum_T 1/per(T)`; a primitive
  singleton fibre has one term with `per = 1`, so
  `t_w ((kappa-1)!)^p = prod c_S!`. The `per` correction is necessary: on
  `S = C^2` (`L = 4`) the singleton form fails while the per-corrected
  identity holds (my verifier [A]).
* **Lemma 2.2.** Each in-arborescence chooses one incoming edge at every
  non-root vertex, and the in-degree is `kappa`: at most `kappa^{p-1}`. I
  enumerated every circulation with `p <= 4`, `kappa <= 3` (2435 matrices)
  by explicit arborescence enumeration: the maximum is `kappa^{p-1}` and
  equality holds exactly for `kappa` copies of a single Hamiltonian cycle
  (the packet verifier's equality predicate is weaker, but the statement is
  true on the whole grid; see Sec. 4).
* **Theorem 2.3.** `c_S(e_u) <=` the out-degree `kappa` gives `D(e_u) <= 0`;
  off `C`, `c_S(f) = D(f) >= 0`. `out_D = in_D = 0` gives
  `s_u = -D(e_u) =` extras out of `u` `=` extras into `u+1`, and the product
  form follows. I checked it on a simple-`C` instance with `D != 0`, where
  the two sides are both `16` (four shared edges).
* **Corollary 2.4** is Theorem 2.1 + Lemma 2.2 + Theorem 2.3(4).

**The obstruction is real.** The cap inequality does not force `D = 0`: on
the `L = 5` instance `C = 00010011` with its second Hamiltonian cycle `C2`
(which shares four edges), `D = 1_{C2} - 1_C` is a nonzero circulation with
`s_u in {0,1}`, `d_f in {0,1}`, and the left side `16` is below
`kappa^{p-1}((kappa-1)!)^p = 128`. Proposition 2.7's numerical shape is
therefore realized (this corrects my own first reading, under which I
wrongly thought `M = p` was necessary: the heads of the extras are the
shifted tail set, which is a bijection and not an equality of sets). The
`kappa = 2` case is genuinely reduced: `W` is a Hamiltonian cycle `C'`, and
edge-disjoint petals would give `F >= 2` by the audited two-petal bound
[x10-o1-fibre-506.md](x10-o1-fibre-506.md) Theorem 2.1 (R-F1-R-F2), so the
singleton case has `C` and `C'` sharing an edge; the shared-edge case is not
closed. The exhaustive search (Sec. 2.7) reproduces exactly
(`350/1555/3955/17203` primitive singletons, `0` fully balanced pairs). No
case that the note calls open is actually closed by the material it cites;
the finite search is evidence only and is labelled so.

**`r0 in [4,L]` stands.** The note imports the repaired form (`r0 <= L`;
`r0 in [4,L]` for triple-balanced truths, [x7-o1-tb-506.md](x7-o1-tb-506.md)
Corollary 4.3 as repaired R-TB1 and [x10-o1-pair-506.md](x10-o1-pair-506.md)
Corollary 4.2), and no statement in the note removes or strengthens it. The
gap-map O1 entry still says `r0 <= L-1` is OPEN (R-O1P-1).

**R-O1D-3.** The note's shorthand "`D = 0` (equivalently `r0 <= L-1`)" is
misleading: `D = 0` is excluded by the proved `D != 0` (Theorem 2.1(6) of
tbdec), so it is a contradiction target, not a possible case; the open
statement is `r0 <= L-1`. The verdict row and the Ledger are narrowed
accordingly.

## 2. Goal 2: the full-window chain bound and the range (item 2)

PASS with repairs R-O1D-1 and R-O1D-2.

* **The bound.** For the full-window offset set (`q = 1`), Theorem 2.2 of
  [x10-o1-jp-506.md](x10-o1-jp-506.md) and Lemma 2.1 there give
  `E[Z_v^2] = (1/H_k) sum_w c_{H_k}(w) prod_t G_2(w_t)`. On the chain
  `c_{H_k}(e) <= H_k/p`, and for `w != e` at most `L-1` positions match, so
  `E[Z_v^2] <= V^L[c(e)/H_k + (1-c(e)/H_k) rho] <= V^L(1/p + rho)` with
  `rho = 59/3307`. Hence `Sigma_v(k) <= V^L(1/p + rho)`.
* **R-O1D-1.** The note stated this as `V_v <= ...`, but
  `V_v = max_k c_v^2 Sigma_v(k)` carries the square of the coefficient
  `c_v > 0` of Definition 5.2 of the jp note; for `c_v > 1` the statement is
  false. I narrowed it to the `Sigma_v` bound (with the `c_v^2` consequence).
  The application in Theorem 3.3 is unaffected: `G_v^2 >= (560 L/C_eff) V_v`
  is homogeneous of degree 2 in `c_v`, so the coefficient cancels.
* **The range and constants.** Exact integer/rational recomputation gives:
  the inequality holds on `400..464` and fails at `465` for `C'`; holds on
  `400..521` and fails at `522` for `C_Q(3) = 22548731222`; and it fails for
  every `L` in `465..3000` (resp. `522..3000`). `p_min` values
  `1189, 18117, 954882767` (`C'`) and `500, 4292, 225067285` (`C_Q(3)`) at
  `L = 500, 600, 1000` are exact and minimal.
* **R-O1D-2.** Proposition 3.4's conclusion is right but its
  displayed algebra was not: `g` simplifies to `560 V^L(1+rho L)/(C L^2)`
  (not `.../(C L)`), the ratio is `V/(R(L)(L+1)/L)` (not `V/R(L)`), and the
  `p` ratio is with `p^3` (not `p^2`). The corrected proof is in the note;
  `R(L)(L+1)/L` is decreasing and `< V` at `L = 465`, so `g` is increasing
  for `L >= 465`, and `p^3/(3307+59p)` is increasing in `p`.
* **The base-bound obstruction.** At `L = 465`, `p = L`, `C_eff = C'` the
  sufficient inequality fails exactly, and it keeps failing by monotonicity;
  at `C_Q(3)` the first failure is `522`. This is an obstruction for the base
  bound `V^L` only, and the note says so.

## 3. Goal 3 (item 3)

PASS. The note proves nothing new about shared-one exclusion or length
rigidity. It cites Conjecture 5.1 of [x10-o1-share-506.md](x10-o1-share-506.md)
(open for `L >= 5`; proved at `L = 3, 4` by [x10-o1-l5-506.md](x10-o1-l5-506.md)
Theorem 2.1 as audited under R-L5-1) and Conjecture 2.3 of
[x10-o1-rig-506.md](x10-o1-rig-506.md) (open, R-O1R-1..6 in force). Both
remain labelled OPEN and neither is upgraded in the gap map.

## 4. The verifier (item 4)

PASS. `python3 docs/research/verify_506_x10_o1_d0.py` prints
`OK 2974 checks passed` (about `13` s on this machine; no floating point in
a decision; the total is pinned and asserted; a block failure is fatal). It
is non-vacuous: [A] has a real singleton instance with `t_w = 4` and
`prod c! = 4`; [B] enumerates the complete circulation grid `p <= 4`,
`kappa <= 3` and pins totals; [C] pins two Hamiltonian cycles and a fibre of
`4`; [D] has a nonzero circulation and a fibre of `12`; [E] pins four
positive search counts; [F] pins `A, B`, the chain maximum and the bound and
recomputes the crossovers; [G] has five semantic mutations.

I reproduced the mathematical content independently (my verifier, Sec. 7):
the Euler-fibre identity and the `per` correction, the full cap grid, the
two Hamiltonian cycles and the brute-force fibre `64/16 = 4`, the `L = 3`
instance (`prod c! = 216`, cap `64`, fibre `12`), the four search rows, the
chain values, the crossovers `464/521`, the `p_min` table and the `465`
failure. Two limitations of the packet verifier are observations, not
failures: its [B] equality predicate does not check that the support
multiplicity is `kappa` (the claim is nevertheless true on the grid), and
its [F] scans `k = 0..5` without pinning `K` (the chain maximum is
nevertheless exact: the derivative numerator is negative at `0` with
negative slope and the limit is below the value at `0`, so the maximum over
the whole chain is at `k = 0`; my verifier checks this).

Statement-level mutations tried in my verifier, each rejected: the cap
exponent `kappa^{p-2}`; equality at a non-`k`-cycle; the reversed sign off
`C`; the product form with `(kappa-s_u+1)!`; "edge-disjoint petals give
`F = 1`"; the threshold constant `600` (which moves the crossover to
`463`); the claim `L <= 465`; `p_min - 1`; the base kernel `alpha^2`; and
the singleton identity without primitivity.

## 5. Scope (item 5)

PASS. The note uses exactly `epsilon = 1/20` (`K(a,a) = 19/20`,
`K(a,b) = 1/60`, `lambda = 14/15`, `alpha = 59/56`), the #506 read model with
neither `h` nor `B` given to the estimator, and the `O(nL)` word-RAM target.
It contains no `axiom`, `sorry` or `admit` (no Lean at all), upgrades no leaf,
claims no milestone, changes no selector or constant (`Q <= 1021`,
`C = 2^4149` are the standing values), and proves no general lower bound. It
keeps TB = PB1 \ A3* (R-O1T-3, R-O1JP-4), keeps `r0 in [4,L]` qualified to
triple-balanced truths (R-TB1, R-O1JP-4), states the `C'` obstruction with
`C_eff = C'` and the full-window base `V^L` (R-O1T-2), does not claim
`r0 <= L-1` (R-O1P-1), and uses the repaired two-petal bound with the
edge-disjoint hypothesis (R-F1). No claim removed by an earlier audit is
reintroduced.

## 6. The gap-map update (item 6)

PASS. The O1 paragraph added by the packet is accurate: it describes the
identity, the cap, the sign/product structure, the forced inequality, the
`kappa = 2` subcase, the failure to prove `D = 0`, and the `464/521` range
with the `465` base-bound failure; it says "not independently audited" (true
of the packet branch) and changes no label. I repaired one phrase under
R-O1D-1 ("chain maximum" to "chain variance") and appended:

> **AUDIT-STATUS (2026-12-20, O1 singleton-fibre vertex-degree packet
> audit).** Independent audit
> [x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) §0. Verdicts of
> [x10-o1-d0-506.md](x10-o1-d0-506.md) (verifier written for the audit,
> [verify_506_x10_o1_d0_audit.py](verify_506_x10_o1_d0_audit.py), `3637`
> exact checks, about `23` s, about `50` MB peak RSS): Overall for merge
> into `optimal-noisy`: **PASS with repairs** R-O1D-1-R-O1D-3 (applied on
> this audit branch); every packet item passes after the repairs and O1
> stays **OPEN**.

## Repairs applied (2026-12-20)

* **R-O1D-1 (Theorem 3.2, verdict row 9, honest summary, Ledger Result,
  gap-map paragraph).** The proved bound is on the chain variance
  `Sigma_v(k)`, not on `V_v = max_k c_v^2 Sigma_v(k)` with an unbounded
  coefficient `c_v`. The statement is narrowed to
  `Sigma_v(k) <= V^L(1/p + 59/3307)` (and `V_v <= c_v^2 ...`); the `J*`
  application is unchanged because it is homogeneous in `c_v`.
* **R-O1D-2 (Proposition 3.4).** The displayed simplification of `g`
  omitted a factor `L`, the ratio identity was `V/R(L)` instead of
  `V/(R(L)(L+1)/L)`, and the `p` ratio was displayed with `p^2` instead of
  `p^3`. The corrected proof gives the same monotonicity conclusions.
* **R-O1D-3 (verdict row 8, Ledger Result).** `D = 0` is the sufficient
  contradiction route (it is excluded by the proved `D != 0`), not a
  possible case; the open statement is `r0 <= L-1`.

## 7. Verifier written for this audit

`python3 docs/research/verify_506_x10_o1_d0_audit.py` (`3637` exact checks,
about `23` s, about `50` MB peak RSS; standard library only; every decision
is an exact integer, tuple, counter or `Fraction` comparison; the total is
pinned and asserted; the first failure aborts). It shares no code with the
packet verifier and checks independently:

* `[A]` the Euler-fibre identity on the `L = 3` Exhibit and the per-corrected
  identity on the imprimitive `S = C^2` (where the singleton form fails);
* `[B]` the cap on all `2435` circulations with `p <= 4`, `kappa <= 3`, with
  exact equality characterization by explicit arborescence enumeration;
* `[C]` the two Hamiltonian cycles at `L = 5` and the fibre `4` by brute
  force over all `2^16` binary words (`64` linear words);
* `[D]` the sign/product structure on a nonzero-`D` simple-`C` instance,
  the `L = 3` instance (`216` against `64`, fibre `12`) and Proposition 2.7;
* `[E]` the four exhaustive rows (`350/1555/3955/17203`, `0` balanced);
* `[F]` the chain instance and its exact maximum, the bound, the crossovers
  `464/521`, the failures at `465/522`, the `400..464`/`400..521` ranges,
  monotonicity of `g`, and the `p_min` table;
* `[G]` the statement-level mutations listed in Sec. 4, each rejected.

It checks no analytical proof, and its exhaustive statements are complete
only for the stated bounds.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1D-1-R-O1D-3 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.
