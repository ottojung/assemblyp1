# Independent audit of the chi-square-route note at `B = L` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R-X3-1-R-X3-11 (applied on
this audit branch, Section 10 of the note); the repaired note is not
re-audited.** The note's own conclusion is unchanged: `(Info-Upper)` stays
a **conjecture**, no leaf is upgraded and O4 stays **OPEN**.

Audit target: `x10-o4-law3-506.md` on
`origin/research/506-s50-o4law3-20261217` at `3f947274`. Own verifier:
[verify_506_x10_o4_law3_audit.py](verify_506_x10_o4_law3_audit.py)
(standard library only; exact integer/rational arithmetic; the chi-square
is summed as a rigorous fixed-point interval with integer floor/ceil, never
as accumulated `Fraction`s; no code shared with the target verifier or any
earlier 506 verifier). `python3 verify_506_x10_o4_law3_audit.py` prints
`OK: 354 exact checks passed` in about 15 s (30 MB peak memory).

Branch `research/506-s50-o4law3audit-20261217`, based on
`research/506-s50-o4law3-20261217` with `origin/optimal-noisy` merged.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma C0 (`KL <= log(1+chi^2) <= chi^2`): proof and hypotheses | **PASS with repair R-X3-1** (the statement is true; the displayed Jensen step was wrong, and finite support was missing) |
| 2 | Lemma X1 (exact chi-square expansion with the convolved denominator) | **PASS with repair R-X3-2** (re-derived; the positivity hypothesis on `U'*A` is now stated) |
| 3 | Lemma X2 (comparison bound reducing to the bulk kernels) | **PASS with repair R-X3-3** (re-derived and checked exactly; `U'_0, V'_0 > 0` and their uniform boundedness are needed) |
| 4 | Lemma X3 (`T_{j,j'} >= (1199/1200)^2` at `m = 4`) | **PASS with repair R-X3-4** (proof correct; the scope is `j, j' <= 3`, and the bound is side information, not the upper bound the target needs) |
| 5 | Exact values (`L*chi^2` rows, `N*(S_1-1)`, `1/Var(gA_4) = 1200`) | **PASS with repairs R-X3-5-R-X3-7** (`L = 256..4096` independently reproduced; `L = 8192` not; `1/Var(gA_4) = 12960000/10793 = 1200.778`, not `1200`) |
| 6 | The refuted naive factorisation | **PASS** (the exact counterexample really refutes the equality; reproduced with my own instance) |
| 7 | Scope: not-proved label, sufficiency of the missing input, O4 OPEN | **PASS with repair R-X3-8** (labels and leaf status correct; the stated one-sided missing input does **not** suffice, so the claim is narrowed) |
| 8 | The companion verifier: rerun, `108` checks, mutations | **PASS with recorded limits** (all `108` pass; 9 of 12 mutations caught; Lemmas C0 and X2, the `1/Var` constant, the reverse value and the asymptotic constant are not covered) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-X3-1-R-X3-11 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.>>

## 1. Method and scope

I read the target from scratch on its branch and did not write it. Before
judging it I read the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the earlier notes the
target cites with their reviews:
[x10-o4-seq-506.md](x10-o4-seq-506.md) /
[x10-o4-seq-506-review.md](x10-o4-seq-506-review.md) (`H_d`, Lemma INFO,
SEQ-TC, repairs S-A1-S-A7),
[x10-o4-info-506.md](x10-o4-info-506.md) /
[x10-o4-info-506-review.md](x10-o4-info-506-review.md),
[x10-o4-upper-506.md](x10-o4-upper-506.md) /
[x10-o4-upper-506-review.md](x10-o4-upper-506-review.md) (Section 5),
[x10-o4-law-506.md](x10-o4-law-506.md) /
[x10-o4-law-506-review.md](x10-o4-law-506-review.md) (Lemma L1, repairs
R-L1-R-L5) and [x10-o4-law2-506.md](x10-o4-law2-506.md) /
[x10-o4-law2-506-review.md](x10-o4-law2-506-review.md) (certified
`e = L/4` values, repairs R-A1-R-A4). Their repairs stay in force and the
target does not reintroduce any of them.

My verifier recomputes the object from the definitions: the residue-chain
law is enumerated over all `4^m` noisy chains; the chain decomposition is
checked against a direct DP over the whole read (state: the last `e`
letters); polynomial powers are exact integer convolutions (Kronecker
substitution); the chi-square is a rigorous fixed-point interval. I also
used my own float scan code for one cross-check, and the earlier scratch
files in `/tmp/opencode/o4law3` are my own previous session work, not code
reuse from the target.

Not reproduced, for resource reasons: the note's full-support float scan
of Section 7 (my process was killed by the environment at `L = 8192`), and
the exact `L = 8192` chi-square (killed twice at about 4 GB; the packet's
`L = 256..2048` minimum is covered and `4096` too). Both are labelled
evidence-only or imported in the note.

## 2. Item 1: Lemma C0 (PASS with repair R-X3-1)

The statement `KL(p||q) <= log(1+chi^2(p||q)) <= chi^2(p||q)` for
probability laws with `q > 0` on the support of `p` is true. The second
inequality is `log(1+x) <= x` at `x = chi^2 >= 0`. For the first, put
`f = p/q`; then `E_p[f] = sum p^2/q = 1 + chi^2`, and Jensen with the
concave `log` and weights `p` gives `KL(p||q) = E_p[log f] <= log E_p[f]`.

The note's proof instead uses weights `q`:
`sum_k q_k log((p_k/q_k)^2) <= log sum_k q_k (p_k/q_k)^2`. The right side
is `log(1+chi^2)`, but the left side is `-2 KL(q||p)`, not `2 KL(p||q)`
(as the note claims). My verifier checks this exactly on an instance: the
left side equals `-2 KL(q||p)` and differs from `2 KL(p||q)`. The repair
replaces the proof. The statement also lacked the finite-support (or
finite `chi^2`) hypothesis; it is added (on an infinite set the chi-square
sum may diverge).

My verifier checks the true inequality on four rational instances
**exactly**, without floating point: `e^{KL} <= 1+chi^2` is equivalent,
after raising to the common denominator `D` of `p`, to an integer
inequality (see the verifier's `exp_kl_le_one_plus_chi2_exact`).

## 3. Item 2: Lemma X1 (PASS with repair R-X3-2)

Line by line: `(U*A)_k - (U'*A)_k = sum_j (U_j - U'_j) A_{k-j} = sum_j c_j
A_{k-j}`; the chi-square denominator is `(U'*A)_k`; squaring the finite sum
and exchanging the finite sums gives `sum_{j,j'} c_j c_{j'} sum_k
A_{k-j}A_{k-j'}/(U'*A)_k`, which is the display with the stated `K` and
`T`. The definition of `c_j = U_j - U'_j` and of
`K_{j,j'}(A,U') = sum_k A_{k-j}A_{k-j'}/(U'*A)_k` is exactly what the
expansion produces; `T` is `K` with `U'` replaced by the point mass at `0`
(`T_{j,j'} = K_{j,j'}(A, delta_0)`).

What the proof needs and did not state: `(U'*A)_k > 0` wherever `(U*A)_k >
0` (absolute continuity, the hypothesis of Lemma C0). This is added
(R-X3-2). My verifier checks the identity exactly on three instances with
`N = 2, 3, 4` against the direct chi-square.

## 4. Item 3: Lemma X2 (PASS with repair R-X3-3)

Every inequality checks:

- `P - Q = (1/2)(c*A + d_V*GT)` and `Q = (1/2)(U'*A + V'*GT)`, exactly;
- `(a+b)^2 <= 2a^2 + 2b^2` for all real `a, b`;
- `U'*A >= U'_0 A` and `V'*GT >= V'_0 GT` because all convolution
  coefficients are nonnegative and `A, GT` are supported from `0`; hence
  `Q >= U'_0 A/2` and `Q >= V'_0 GT/2`;
- dividing by `Q` and summing gives the display, with
  `sum_k (c*A)_k^2/A_k = sum_{j,j'} c_j c_{j'} T_{j,j'}(A)`.

The signs of `c_j` are irrelevant: the proof bounds `(P-Q)^2/Q`, and the
quadratic forms in the display are signed but exact. What is needed and
was not stated: `U'_0 > 0`, `V'_0 > 0` (added, R-X3-3). They are true (the
verifier checks them at small cases), but the note should also ask that
`1/U'_0` and `1/V'_0` be bounded uniformly on the family, otherwise the
constant in the final `U` is not absolute.

My verifier checks the inequality exactly at `(L,e) = (12,3)` and
`(16,4)` with the actual marker and bulk laws. The centre of the bound is
not tight (the exact chi-square is much smaller), but the inequality
holds.

## 5. Item 4: Lemma X3 (PASS with repair R-X3-4)

The proof is correct. `R_j(k) = A_{k-j}/A_k = prod_{i<j} (A_{k-i-1}/
A_{k-i})^{-1}` is a product of nondecreasing positive factors because
`A_{k-1}/A_k` is nonincreasing by log-concavity (and `R_j(k) = 0` for
`k < j` only makes the jump at `k = j` upward). Increasing functions of
one random variable are positively correlated (Chebyshev), so
`T_{j,j'} = E_A[R_j R_{j'}] >= E[R_j] E[R_{j'}]`. On the support
`E_A[R_j] = sum_{k=j}^{M} A_{k-j} = 1 - tau_j`, and `tau_j =
P_A(X > M-j) <= E[X]/(M-j) = (N/1200)/(2N-j) <= 1/1200` for `j <= 3 <= N`.
The support is `{0,...,2N}`: `gA_4` has maximum pair count `m-2 = 2`
(`TCTC` gives two disjoint `TC` pairs), which my verifier checks exactly.
So `T_{j,j'} >= (1199/1200)^2`.

Two scoping points are repaired:

- "every entry of `T - 1` is at least `-1/600`" is only proved for
  `j, j' <= 3`, the lemma's range (R-X3-4).
- A **lower** bound on `T` is side information for the target, not the
  input it needs: the target is an **upper** bound on `sum c_j c_{j'}
  T_{j,j'}`. The lower bound only shows that `T - 1` cannot produce the
  `1/L` decay through negative entries against positive `c c'`. The note's
  Section 6 says this correctly ("heuristic mechanism ... never a
  premise"); the sentence after the lemma is narrowed to say it too.

My verifier checks the tail identity, the Markov bound, the full
`4 x 4` matrix `T_{j,j'} >= (1199/1200)^2` for `N = 3..8`, the
monotonicity of every `R_j`, and log-concavity for every `N <= 8`. The
exact values are in fact `>= 0.9998`, so the bound is not tight (a stricter
threshold also passes; recorded under item 8).

## 6. Item 5: exact values (PASS with repairs R-X3-5-R-X3-7)

**Independently reproduced**, with my own code (chain enumeration over all
noisy chains, exact Kronecker convolution, rigorous fixed-point
chi-square):

```
L     chi^2 (mine)        note
256   0.8347956400210408  0.834796
512   0.8273536090859684  0.827354
1024  0.7241620084417786  0.724162
2048  0.5529573489831512  0.552957
4096  0.347553692...      0.347554
```

so `L*chi^2 = 213.7077, 423.6050, 741.5419, 1132.4567, 1423.5799`, matching
the note's `213.71, 423.61, 741.54, 1132.46, 1423.58`. `L = 8192` was not
reproduced (process killed by the environment's resource limit twice);
its row is the imported certified interval of
[x10-o4-law2-506.md](x10-o4-law2-506.md) Section 6 and is covered by the
audited [x10-o4-law2-506-review.md](x10-o4-law2-506-review.md).

**`1/Var(gA_4) = 1200` is false (R-X3-5).** `gA_4 = [12949201, 10798,
1]/12960000`, so `Var(gA_4) = 10793/12960000 = 1/1200 - 7/12960000` and
`1/Var(gA_4) = 12960000/10793 = 1200.778282...`, not `1200`. My exact
`S_1(N)` values (own code, `N <= 40`) decrease to about `1200.78`
(`N*(S_1-1) = 1200.841` at `N = 20`, `1200.809` at `N = 40`), consistent
with `1/Var`, not with `1200`; the note's own `1200 < N*(S_1-1)` check
passes either way. The displayed table `S_1-1` values all reproduce
exactly, as does `S_1(N) >= 1`.

**Other repairs.** The pooled and forward-only values differ by
`5.4*10^-4` at `L = 1024`, not by `<= 10^-4` (R-X3-6). The reverse-only
value `KL = 1.3*10^-11` at `L = 2048` (R-X3-7) is not checked by the
companion verifier and I could not reproduce it; with exact laws and
floating-point logarithms I get `2.6*10^-11` for the reverse component
`KL(v_{D'}*gT^{e-3} || v_e*gT^{e-3})`. The note's `S_1(N)-1 <= 1206.22/N`
holds on the displayed range, but the asymptotic constant is `1/Var`,
not `1206.22`.

## 7. Item 6: the refuted naive factorisation (PASS)

The claim refuted is `chi^2(U*A||U'*A) = chi^2(U||U')`. My own exact
instance: `U = (1/3, 1/2, 1/6)`, `U' = (1/4, 1/4, 1/2)`,
`A = gA_4^N`, gives `chi^2(U*A||U'*A) = 0.498659...` (N=2), `0.497991...`
(N=3), `0.496656...` (N=5), against `chi^2(U||U') = 1/2`. One exact
counterexample refutes the equality, so the note's statement is correct
(as is the remark that convolution is a Markov kernel and chi-square
contracts without factoring). The target verifier's block `[C]` checks
the same.

## 8. Item 7: scope (PASS with repair R-X3-8)

- The `O(1/L)` bound is **not proved** and is labelled so in the Status,
  in Section 8 ("NOT FINISHED", no `L0`) and in the gap-map entry; no
  milestone completion is claimed.
- O4 stays **OPEN**, `(Info-Upper)` stays a **conjecture**, no leaf is
  upgraded, and Corollary 6.2 stays conditional. No claim removed by an
  earlier audit is reintroduced (the note quotes Lemma L1, Lemma INFO and
  the `H_d` family at their audited scopes, uses `(L-e)/3600` nowhere
  incorrectly, and keeps the SEQ-TC steps as conjectures).
- No merged theorem is contradicted. The remark on
  [x10-o4-upper-506.md](x10-o4-upper-506.md) Section 5 is about a
  computed-float reading, not a theorem, and is consistent with repair
  R-A4 of the law2 audit.

**The stated missing input does not suffice as written (R-X3-8).** The
note says that `T_{j,j'}(N) - 1 <= C_{j,j'}/N` for `j, j' >= 1`, together
with Lemmas X1-X3, would give the goal. It would not:

- the coefficients `c_j c_{j'}` have both signs. For a pair with
  `c_j c_{j'} < 0`, a one-sided upper bound on `T - 1` gives a *lower*
  bound on `c_j c_{j'} (T_{j,j'}-1)`. The only proved lower bounds are
  `T - 1 >= -1/600` (Lemma X3, `j,j' <= 3`) and
  `T_{0,j} - 1 = -tau_j >= -1/1200`, which are `O(1)`, not `O(1/N)`;
- the `j = 0` row is outside the stated range and is only bounded by
  Markov, again `O(1)`;
- the display `(sum_{j >= 1} |c_j| sqrt(C_{j,j'}/N))^2` is malformed
  (a single sum with two indices) and would need a factorised
  `C_{j,j'} = b_j b_{j'}` or another explicit summability condition;
- `1/U'_0` and `1/V'_0` must be bounded uniformly, which is not discussed.

The repaired statement: `|T_{j,j'}(N)-1| <= b_j b_{j'}/N` for all
`j, j' >= 0` with summable `b` gives
`sum c c' (T-1) <= (sum |c_j| b_j)^2/N`, which does give the goal with
Lemmas X2 and C0. The bound itself stays unproved; O4 stays OPEN.

## 9. Item 8: the companion verifier (PASS with recorded limits)

`python3 verify_506_x10_o4_law3.py` prints `OK: 108 exact checks passed`
in 1 min 57 s. Blocks `[A]` (chain law against brute force at `m = 3, 4`),
`[B]` (power recurrence against direct convolution), `[C]` (Lemma X1, the
naive-factorisation refutation, `E[X] = N/1200`, the tail identity and its
Markov bound), `[D]` (log-concavity at `N = 2, 4`, `T_{j,j}` at `N >= 3`,
monotonicity), `[E]` (rounded pooled/forward values at `L = 256..1024` and
the `c` entries), `[F]` (`S_1` values) and `[G]` (text substrings) are
exact computations over distinct cases.

Mutation testing (12 mutations, on a copy; restoring the file between
runs): 9 are caught (`chain weight 57 -> 56`, `poly_pow` recurrence, `QA`
denominator, `lhs != chi2(U,Up)` -> `==`, a pooled value, `c_0`, an
`S_1` value, `O4 stays OPEN`, the gap-map pointer). The survivors:

- the `[D]` threshold `(1199/1200)^2`: `(9999/10000)^2` also passes,
  because the exact values are `>= 0.9998` - the claimed bound is true
  but far from tight;
- `[G]`'s label check with `'theorem'` substituted for `'conjecture'`
  passes, because the word "theorem" occurs elsewhere in the note:
  `[G]` is substring-only;
- a weakened Markov threshold (`M-j` -> `M+j`) passes, as expected for a
  weakening (recorded, not a defect).

Coverage gaps (recorded limits): no check covers Lemma C0 (nothing), Lemma
X2 (block `[D]`'s docstring even calls its monotonicity check "Lemma X2"),
the `1/Var(gA_4) = 1200` claim (the `[F]` band `1200 < N*(S_1-1) <=
1206.22` passes with the true limit `1200.778`), the reverse-only value,
the `10^-4` agreement, `M = 2N`, the monotonicity of `R_j`, the
off-diagonal `T_{j,j'}` with `j != j'`, or the asymptotic constant.
Log-concavity is checked at `N = 2, 4` only, while the note says `N <= 8`.
The `[E]` and `[F]` comparisons use rounded decimals with tolerances
(`1e-3`, `1e-6`), not exact equality.

## 10. Repairs applied

All are applied in [x10-o4-law3-506.md](x10-o4-law3-506.md) Section 10
(dated), with the inline text marked:

R-X3-1 the Lemma C0 proof (Jensen with weights `p`) and finite support;
R-X3-2 the Lemma X1 positivity hypothesis;
R-X3-3 `U'_0, V'_0 > 0` in Lemma X2;
R-X3-4 the scope `j, j' <= 3` and the side-information reading of X3;
R-X3-5 `1/Var(gA_4) = 12960000/10793 = 1200.778`, not `1200`, and the
asymptotic constant `1/Var`, not `1206.22`;
R-X3-6 the `L = 1024` pooled/forward difference `5.4*10^-4`;
R-X3-7 the reverse-only value `2.6*10^-11` (the `1.3*10^-11` was not
reproducible);
R-X3-8 the two-sided missing input with `j, j' >= 0` and uniform factors;
R-X3-9 "Lemmas X1-X4" -> "X1-X3" (no Lemma X4 exists);
R-X3-10 the ledger: only `L = 256, 512, 1024` are exact in the note;
R-X3-11 the Gaussian heuristic `exp(jj'/V)`.

## Ledger

- **Question.** Is the chi-square-route note `x10-o4-law3-506.md`
  correct at its stated scope: Lemma C0, the exact kernel reduction
  (Lemmas X1-X2), the positive-dependence lemma X3, the exact values, the
  refuted factorisation, the missing-input sufficiency, and the
  companion verifier?
- **Result.** Yes after repairs R-X3-1-R-X3-11. Independently confirmed:
  the chain decomposition against a full-read DP; Lemma X1 exactly;
  Lemma X2 exactly (small instances); Lemma X3's proof and exact
  instances; the pooled `L*chi^2` at `L = 256..4096`; the `S_1` table;
  the refutation of the naive factorisation. Corrected: the Lemma C0
  proof, `1/Var(gA_4) = 1200.778` (not `1200`), the `L = 1024`
  agreement, the reverse value, the ledger's "exact" range, and the
  missing input (narrowed to a two-sided form).
- **Epistemic class.** Independent audit with exact computation and
  rigorous intervals; the note under audit remains a partial research
  note: `(Info-Upper)` is a conjecture and O4 is OPEN.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the
  `B = L` slice; Lemma L1, Lemma INFO and SEQ-TC at their audited scopes;
  the earlier audits' repairs R-L1-R-L5, R-A1-R-A4, S-A1-S-A7 stay in
  force.
- **Evidence.** [verify_506_x10_o4_law3_audit.py](verify_506_x10_o4_law3_audit.py)
  (`354` exact checks, about 15 s, 30 MB peak memory); the mutation runs
  on the companion verifier; the reproduction of the `L = 256..4096`
  values.
- **Failed approaches / limits.** The exact `L = 8192` chi-square (killed
  twice at about 4 GB) and the note's full-support float scan (killed) are
  not reproduced; the reverse-only `1.3*10^-11` is not reproduced; the
  `[D]` threshold mutation and the `[G]` text mutation survive.
- **Recommended next packet.** Prove the two-sided (MI) of the repaired
  Section 6 (or `S_1(N) <= 1 + C/N` with an Edgeworth bound), and check
  `U'_0, V'_0` are bounded below uniformly on the family.
- **Branch and commit.** `research/506-s50-o4law3audit-20261217`, based on
  `research/506-s50-o4law3-20261217` with `origin/optimal-noisy` merged,
  signed commit per `AGENTS.md`, pushed by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-X3-1-R-X3-11 (applied on this audit branch); every packet item passes after the repairs, and O4 stays **OPEN**.
