# X10 O7 anti2 audit: the range extension to `L = 419`/`464` reproduces exactly; the joint band analysis is repaired where it overstates

Status: **independent audit; PASS with repairs R-O7A2-1--R-O7A2-9,
2026-12-17.** Session 50, 2026-12-17, branch
`research/506-s50-o7anti2audit-20261217`, based on
`origin/research/506-s50-o7anti2-20261217` at `61c65b2b` (the packet
commit is `34609d0e`) with `origin/optimal-noisy` merged in (already
contained). It audits [x10-o7-anti2-506.md](x10-o7-anti2-506.md)
(packet verifier [verify_506_x10_o7_anti2.py](verify_506_x10_o7_anti2.py),
`5010` exact checks) at the scale of its own claims. It does **not**
settle `(6.1*)`, does not prove Lemma W, does not close O7 (O7 stays
**OPEN**, E27 keeps its label), proves no general lower bound and claims
no milestone completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); the
two-run pair and `(6.1*)` in [x10-o7-joint-506.md](x10-o7-joint-506.md)
(audited in [x10-o7-joint-506-review.md](x10-o7-joint-506-review.md)) and
[x10-o7-anti-506.md](x10-o7-anti-506.md) (audited in
[x10-o7-anti-506-review.md](x10-o7-anti-506-review.md), repairs
R-A1--R-A5 and R-V1--R-V4 in force); the box normal form LLT-1 and the
Hellinger criterion LLT-2 in [lemmaw-llt-506.md](lemmaw-llt-506.md); the
envelope (JC) in [lemmaw-chern-506.md](lemmaw-chern-506.md); `(H-cov)`
and M5 in [lemmaw-multi-506.md](lemmaw-multi-506.md); `(6.1*)` and the
saddle in [lemmaw-saddle-506.md](lemmaw-saddle-506.md); the ternary
support in [x10-o7-joint-506.md](x10-o7-joint-506.md); `B_L`, `n_L` in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2; `phi_x(w) = eta_L
sum_v p_x(v) a_{d(v,w)}` in [lemmaw-mu-506.md](lemmaw-mu-506.md).

Companion verifier of this audit:
[verify_506_x10_o7_anti2_audit.py](verify_506_x10_o7_anti2_audit.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision; no code shared with the packet verifier or
any other 506 verifier; `OK (236860 exact checks)`, 162 s, peak RSS
31.7 MB).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **evidence**, **open**.

## 0. Verdicts

AUDIT-STATUS: <<item 1 **PASS with repairs** (the generating function, full_d, the m_d formula and the a_d formula are correct and independently reproduce the direct sums; R-O7A2-1: the displayed e_L recurrence misses the factor 59^{-(K_L+1)} in both cases - the packet verifier implements the correct one; R-O7A2-2: 59 e_L is not 59^{K+1} e_L and no T is defined in Section 0; R-O7A2-9: O(K_L) holds for d = O(1), as used; the L=4 values Var_g/eta_L^2 and Var_S/eta_L^2 are correct, recomputed exactly and matched against the brute-force variance); item 2 **PASS** (the exact sweep L=4..600 is independently reproduced: envelope range [4,419], first failure 420, failure intervals [420,421],[464,466],[508,511],[552,555] and no others, both box sides at every L, variance range [4,464], failure only at 465, recovery at 466; the extension of the audited [4,80] is strict; x_25 matches the audited pin but is not tested by the packet verifier); item 3 **PASS with repairs** (the per-coordinate inequality, the band sandwich with 2/x_L and the per-lambda Bernstein step are correct; R-O7A2-3: t_w <= Delta_w is not proved for an arbitrary witness - it is exact for the D1 box; R-O7A2-4: the displayed lambda_* and best exponent are not optimal, the correct bound is (n/2) t^T M_S^{-1} t; R-O7A2-5: (H-cov) is stated for M_g only, the M_S analogue is a separate hypothesis (verified finite L=4..10 here), |Delta|^2 needs max_w |Delta_w|, and the factor against n x_L^2/8 is 96 L(L+2), not 24 L(L+2)(1+c_*/3); R-O7A2-7: the exact oracle gain is 1.3762 at L=4, not <= 1.36, because verify_506_lemmaw_multi.py's joint second moment omits the sign (-1)^{k+k'}; the n=1 joint box sup 931/12500 is exact); item 4 **PASS with repairs** (the note states it as a report of attempts; R-O7A2-6 narrows the gap map's can extend); item 5 **PASS** (O7 stays OPEN, E27 keeps its label, (6.1*) outside the range, (H-cov) and (6.1) in general remain open, no leaf upgraded, no removed claim reintroduced, no merged theorem contradicted; the note names research/506-s50-o7anti2-20261217 and 20261717 occurs nowhere in the repository); item 6 **PASS with repairs** (the verifier reruns OK (5010 exact checks) in 2m14s at 34 MB and kills 9 of 10 real mutations, the survivor a slack n-bound; R-O7A2-8: [A]'s normalisation and [G]'s m_d check are constant-level, x_25 is not pinned, the variance recovery at 466 and the separate box sides are not checked, [H] is missing from the Section 7 list)>>

| # | Claim | Verdict |
|---|---|---|
| 1 | Theorem D3 (exact second moment `m_d`, short formulas, `L = 4` values) | **PASS with repairs** (R-O7A2-1, R-O7A2-2, R-O7A2-9) |
| 2 | Theorem D1 (certificate ranges `[4,419]`, `[4,464]`, failure points and intervals) | **PASS** |
| 3 | Theorem D2 (joint band analysis (i)--(iv)), oracle gain, `n = 1` box sup | **PASS with repairs** (R-O7A2-3, R-O7A2-4, R-O7A2-5, R-O7A2-7) |
| 4 | "No joint bound found extends the range" is a report, not an impossibility theorem | **PASS with repairs** (R-O7A2-6) |
| 5 | Scope, labels, branch names | **PASS** |
| 6 | The packet verifier | **PASS with repairs** (R-O7A2-8) |

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 entry of the gap
map, the target note and its verifier, and the audited inputs it cites:
(JLLT) LLT-1/2/3/4 of [lemmaw-llt-506.md](lemmaw-llt-506.md) (audited
with repairs in [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md)),
(JC) Lemma 2.1 and CHERN-1 of [lemmaw-chern-506.md](lemmaw-chern-506.md),
(JMU) Theorem 2.5 and Lemma 2.3 of
[lemmaw-mu-506.md](lemmaw-mu-506.md), (JMULTI) M1--M5 and `(H-cov)` of
[lemmaw-multi-506.md](lemmaw-multi-506.md), (JSAD) Theorems S2--S3 and
Corollary S4 of [lemmaw-saddle-506.md](lemmaw-saddle-506.md), (JANTI)
Theorems A1--A5 of [x10-o7-anti-506.md](x10-o7-anti-506.md), (JJOINT)
Theorems J1--J5 of [x10-o7-joint-506.md](x10-o7-joint-506.md) and
(JNEAR) Section 1.2 of [lemmaw-near-506.md](lemmaw-near-506.md). The
repairs of the earlier audits stay in force and the target uses the
repaired statements (it explicitly avoids LLT-1(ii), states `e^{21/10} >
8`, cites Corollary S4 at `L >= 10^5` and the product obstruction only
for `Q_x`).

I re-derived every statement by hand and wrote an independent exact
verifier with a different internal route from the packet: the per-`d`
atoms are summed directly over `k` from the exact polynomial
`(19+z)^{L-d}(1+59z)^d` (the packet's sweep uses the closed short
formulas), the start-window profiles come from my own C-position
convolution, the `L = 4` joint law is rebuilt by brute force over all
`4^L` reads, every threshold corner is handled as a bitmask over atoms,
and the covariances `M_g`, `M_S` at `L = 4..10` are rebuilt from the
start-window mixture with per-position two-variable polynomials.

## 2. Item 1: Theorem D3 (PASS with repairs)

**The proof, line by line.** For a start window `v` with
`d = d_H(v,w)` mismatches, a read position is mismatched from `w` with
probability `1/20` if `v_i = w_i` and `59/60` otherwise (the substitution
channel is symmetric with match `19/20`). Hence
`sum_k P_d(k) z^k = (19+z)^{L-d}(1+59z)^d/(20^{L-d}60^d)` -- correct.
At `z = 1/59^2` this gives
`full_d = (19+1/59^2)^{L-d}(1+1/59)^d/(20^{L-d}60^d)` -- correct
(`19+1/59^2 = 66140/3481`, `1+1/59 = 60/59`). The truncated part
`sum_{k<=K}` with `z^k = 59^{-2a} 59^{-2b}` gives the displayed double sum
with `59^{-b}` -- correct. `m_d = 59^{2K+2}(full_d - part)` -- correct.

For `a_d` at `d >= 1` the alternating total sum vanishes,
`sum_{k=0}^{L} P_d(k)(-1/59)^k = (19-1/59)^{L-d}(1-1)^d/... = 0`, so only
`k <= K` contributes with a sign; the displayed formula
`-59/(20^{L-d}60^d) sum_a C(L-d,a) 19^{L-d-a} 59^{K-a} (-1)^a
[-sum_{j=K-a+1}^d C(d,j)(-1)^j]` is exactly
`-59^{K+1} sum_{k<=K} P_d(k)(-1/59)^k` restricted to `K-a < d` -- correct.
My verifier reproduces it against the direct sums for `L = 4..30` (all
`d <= 4`) and at `L = 50, 100, 200, 419, 600` (block [B]).

**R-O7A2-1 (repair).** The displayed recurrence for `e_L` is wrong in both
cases: it misses the factor `59^{-(K_L+1)}`. The correct recurrence, which
the packet verifier itself implements (`Fr(-1, 59) ** (K + 1)`), is
`e_{L+1} = (1120/59) e_L - C(L,K_L) 19^{L-K_L} (-1)^{K_L+1} 59^{-(K_L+1)}`
when `K_{L+1} = K_L` and
`e_{L+1} = (1120/59) e_L + 19 C(L,K_L+1) 19^{L-K_L-1} (-1)^{K_L+1}
59^{-(K_L+1)}` otherwise. (At `K = 0`, `e_L = 19^L`; the note's recurrence
would give `19^4 * 1179/59 != 19^5`.) My verifier checks the corrected
recurrence for `L = 4..100`.

**R-O7A2-2 (repair).** The `a_0` display
`a_0 = 56^L 59^{K+1-L} - 59 e_L/20^L` with
"`59 e_L = 59^{K+1} e_L` the integer `T` of Section 0" is wrong: the
second term is `59^{K+1} e_L/20^L`, and Section 0 defines no `T`
(`59^{K_L} e_L` is the integer). The verifier's `a_fast` uses the correct
`Fr(59)*(59**K*eL)/Fr(20)**L`.

**The `L = 4` values.** With `w = A^4` I recompute exactly
`Var_g(F_w)/eta_L^2 = 20411101865638313412719/87465554557977600000000`
and
`Var_S(F_w)/eta_L^2 = 60121762066880760607871/242959873772160000000000`
-- both match the note (block [F]). My verifier also checks, for all six
windows and both truths, that the `a_d`/`m_d` formula gives exactly the
mean and variance of the brute-force per-read law over all `4^4` reads
(`mean = eta_L P_n`, `var = eta_L^2 (sum p m_d - P_n^2)`), so the pins are
values of a real law, not only of the formulas.

**R-O7A2-9 (repair).** "`m_d` costs `O(K_L)`" holds for `d = O(1)` (as at
the two-run pair, where `d <= 4`); the inner sum over `b` has
`min(d,K_L-a)+1` terms, so it is `O(K_L min(d,K_L))` in general. Narrowed
in the note.

## 3. Item 2: Theorem D1 (PASS)

**Independent reproduction.** My own exact sweep over `L = 4..600`
(block [D]; different code and a different evaluation of `a_d`, `m_d`)
gives exactly:

- the envelope certificate (`n = 4 B_L^4 (B_L+3)`,
  `n x^2 >= (42/5)(2+(20/59)x)`) holds on `L = 4..419`, first fails at
  `L = 420`, and the failure intervals up to `600` are
  `[420,421]`, `[464,466]`, `[508,511]`, `[552,555]` -- the note's list is
  complete, not only its first four entries;
- both box sides (`p_g(w_L) - phi_g(w_L) + t_L >= 0` and
  `2 p_g(w_L) - phi_S(w_L) - t_L >= eta_L`) hold at **every** `L = 4..600`,
  so the failure is indeed the Bernstein inequality alone;
- the exact-variance certificate holds on `L = 4..464`, fails only at
  `L = 465`, holds again at `466`, and never fails again up to `600`.

The packet verifier only checks the first four envelope intervals, the
range `[4,464]` for the variance and the first failure `465`; it does not
check the recovery at `466`, and it folds the box sides into the same
`row_ok` predicate. Those are coverage gaps (R-O7A2-8), not errors: the
claims are true.

**Pins.** `x_4`, `x_5`, `x_10` and `n_box(4,5,10,25)` are reproduced. The
71-digit `x_25` is *not* pinned in the packet verifier (only `n_box(25)`
is); my verifier pins it and it equals the audited pin
`30557158547387591860475515462128569186202252737319237387356047252815359/9810257381622771022915369912363572902111176949760000000000000000000000000`.

**Strict extension.** The audited Theorem A2 of the anti note is verified
finite on `L = 4..80`; `[4,419]` (and `[4,464]`) strictly contains it, and
the method is the same single-coordinate Bernstein box, so the note's
"strict extension, not a change of method" is accurate. The displayed
renderings of Section 5 (`2/x_L` and `n x_L^2` at `L = 392`) are exact at
three decimals: `26.664`, `69.964`, `642.092`, `7491.761`, `1798771.302`,
`20540502.705`, `1586.233`.

## 4. Item 3: Theorem D2 (PASS with repairs)

**R-O7A2-3 (repair).** (i) The inequality `Pr_x[O(ell)] <=
Pr_x[A(w) >= ell_w]` is correct, and so is
`ell_w <= q_g(w) = sup{t : Pr_g[A(w) >= t] >= 7/8}` for a witness. The
next claim, "`t_w <= Delta_w` for every `w`", does **not** follow:
`ell_w <= q_g(w)` gives `t_w = ell_w - phi_S(w) <= q_g(w) - phi_S(w)`,
which is `Delta_w + (q_g(w) - phi_g(w))`; nothing proves
`q_g(w) <= phi_g(w)`, and in the CLT regime the `7/8` quantile is above
the mean, so the claim is not a theorem about arbitrary witnesses.
For the box of Theorem D1 (and A2) it is exact: at `w_L`,
`t = Delta/2 <= Delta`; at `w != w_L`, `ell_w = -3 eta_L` and
`phi_g(w) >= -eta_L` give `t_w = -3eta_L - phi_S(w) <= -eta_L - phi_S(w)
<= Delta_w`. The note is narrowed accordingly; (iv) is then about that box.

**R-O7A2-4 (repair).** (iii) The per-`lambda` Bernstein step is correct
(with `c = 2 eta_L |lambda|_1`; the centred range `(60/59) eta_L` of
CHERN-1 even gives `(40/59) eta_L t`), but the optimisation is wrong.
At `lambda_* = M_S^{-1}t/(1-c_*/3)`, with `s = 1-c_*/3` and
`T = t^T M_S^{-1}t`, `c(lambda_*) = c_*` and the exponent is
`T(1/s - 1/(2s^3))`, not `T/(2s)`; and `T/(2s)` is not attained anywhere
(the true maximum is below it). What is correct and sufficient for the
cap is the elementary bound
`lambda.t - lambda^T M lambda/(2(1-c/3)) <= lambda.t - lambda^T M lambda/2
<= T/2` for every `lambda` (as `c >= 0`), so the joint exponent is at
most `(n/2) T`. The note now states this.

**R-O7A2-5 (repair).** (iv) Four separate points:
- `(H-cov)` is stated in [lemmaw-multi-506.md](lemmaw-multi-506.md) for
  `M_g` (`lambda_min(M_g/eta_L^2) >= 1/(24L)`), not for `M_S`. The `M_S`
  analogue is a separate hypothesis; my verifier checks it exactly at
  `L = 4..10` (all `LDL^T` pivots of `M_S/eta_L^2 - I/(24L)` positive), but
  it is not proved. The note's parenthetical "(the matrix is the same
  family at `m' = 2L+12`)" is not a justification.
- `|Delta|^2 <= (L+2) x_L^2 eta_L^2` with `x_L = max_w Delta(w)/eta_L`
  needs `|Delta_w| <= x_L eta_L` for all `w`, which fails at `L = 25`
  (`min_w Delta(w)/eta_L = -0.003764... < -max_w Delta(w)/eta_L =
  -0.003114...`). The safe constant is `x'_L = max_w |Delta_w|/eta_L`.
- Against `n x_L^2/8` the factor is `96 L(L+2)`, not `24 L(L+2)`:
  `(n/2) 24 L(L+2) x^2 = 12 n L(L+2) x^2 = 96 L(L+2) (n x^2/8)`. The
  verifier's own `[F]`/`[H]` blocks compute the ratio as
  `96 L(L+2) psi(2)` and bracket `96 L(L+2) (12/5 n x^2/2)`, contradicting
  the note's `24`.
- The step `t_w <= Delta_w => t^T M_S^{-1} t <= Delta^T M_S^{-1} Delta`
  is false without sign information on `M_S^{-1}` (which has negative
  entries; exact at `L = 4..10`), and it fails for the D1 box's `t`
  (the far coordinates have `t_w ~ -3 eta_L`): at `L = 4`,
  `t^T M_S^{-1} t / ((L+2)x^2) = 8800.1...` against
  `Delta^T M_S^{-1} Delta / ((L+2)x^2) = 2.40...`. The positive part
  `t^+ = max(t,0)` is supported on `w_L` for that box, and then
  `(t^+)^T M_S^{-1} t^+ <= (Delta(w_L)/2)^2 24 L/eta_L^2 = 6 L x_L^2`,
  giving `24 L (n x_L^2/8)`; for a hypothetical witness with
  `t_w <= Delta_w` everywhere the factor is `96 L(L+2)`.

**(ii)** The sandwich proof is correct
(`|A(w)-A(w')| <= 2 eta_L` from `|F_w| <= eta_L`, JC): if
`A(w*) >= ell_{w*}+2eta_L` then `A(w) >= A(w*)-2eta_L >= ell_{w*}-2eta_L
>= ell_w` when `w*` maximises `ell`. The numbers are correct:
`2/x_4 = 26.664... >= 26.6` and `2/x_419 = 20540502.7... > 2*10^7`.

**R-O7A2-7 (repair).** The oracle gain is **not** `<= 1.36`. I recompute
the exact per-read covariance at `L = 4` by brute force over all `4^4`
reads and get
`Delta^T M_g^{-1} Delta / max_w Delta_w^2/M_g(w,w) = 1.376247...`; for
`L = 5..10` the exact values are `1.368214`, `1.352241`, `1.333351`,
`1.313262`, `1.292821`, `1.272577` (all from my exact `M_g`), so the true
maximum is `1.3762` at `L = 4`, and it is decreasing, not peaking at
`L = 6`. The cause is upstream: `verify_506_lemmaw_multi.py`'s
`joint_second` sums `59^{-(k_1+k_2)}` but `F_w = (59/56)^L (-1/59)^{k_w}
1[k_w>K]` (the multi note's own line 207), so the sign `(-1)^{k_1+k_2}`
is missing; the diagonal is unaffected (`k_1 = k_2`), the off-diagonals
are. The multi note's M5 table is therefore not reproduced. Since
`1.3762 <= 1.38`, the qualitative use (the gain is a small constant, not
`sqrt(K) ~ 2.4`) is unchanged; the note now says `<= 1.38` and records
the discrepancy. This is an observation about a merged audited note, not
repaired here.

**The `n = 1, L = 4` joint box sup.** Reproduced exactly by brute force
over all `4^4` reads: the box supremum is `931/12500`, equal to the best
single-coordinate supremum, and every corner satisfies
`Pr_g[orthant] <= Pr_g[A(w) >= ell_w]`; band clipping holds at every
corner.

**Conditional labelling.** `(H-cov)` is labelled conditional everywhere it
is used (Section 0 (iv), the ledger), but it is applied to the wrong
matrix (above); after the repair the statement is conditional on the
`M_S` analogue, which is finite-verified only.

## 5. Item 4: report, not impossibility (PASS with repairs)

The note's own phrasing is a report: the ledger says "No joint bound found
here extends the range beyond the marginal one", and Section 5 says "No
joint bound found here extends...". Section 6 says a positive answer
"needs a joint gain beyond the oracle-gain factor ... at most polynomial
under `(H-cov)`" -- conditional and about the Chernoff class, not an
impossibility theorem. One sentence overstates it: the O7 gap-map
addition says "So no joint lower-orthant Chernoff bound of this class
**can** extend the range qualitatively". **R-O7A2-6** narrows it to "was
found to extend". No general impossibility is claimed by the note, and
none is proved.

## 6. Item 5: scope (PASS)

- `(6.1*)` outside the certified range is stated open; `(H-cov)` in
  general and `(6.1)` in general are stated open; O7 is stated **OPEN**
  and E27 keeps its label (checked in the gap map: E27 is still `OPEN`).
- No leaf is upgraded and no milestone completion is claimed.
- No claim removed by an earlier audit is reintroduced: the note avoids
  LLT-1(ii) (R-A2), uses `e^{21/10} > 8` (R-A3), cites Corollary S4 at
  `L >= 10^5` (R-A5), uses the product obstruction only for `Q_x`
  (R-J2), and does not use `Gap >= 3/4 => (6.1)` (R-SAD-6) or the wrong
  Hellinger product form (R-J5).
- No merged theorem is contradicted, except that `(H-cov)` is extended to
  `M_S` without proof (R-O7A2-5) and the M5 gain is misquoted
  (R-O7A2-7).
- **Branch names.** The note's Status and Ledger name
  `research/506-s50-o7anti2-20261217`, which is the correct branch (the
  packet commit `34609d0e` is on it). The agent-ledger typo `20261717`
  does not appear in the note or the gap map: a search of the repository
  finds no occurrence of `20261717`.

## 7. Item 6: the packet verifier (PASS with repairs)

`python3 docs/research/verify_506_x10_o7_anti2.py` reruns
`OK (5010 exact checks)` in 2 m 14 s at 34 MB peak RSS. Block counts:
`[A] 696`, `[B] 273`, `[C] 8`, `[D] 5`, `[E] 4008`, `[F] 6`, `[G] 4`,
`[H] 10`.

**Mutations** (one-token changes of copies outside the repository, each
run in full):

| mutation | result |
|---|---|
| `[eta]` exponent `-(K+1) -> -K` | killed |
| `[a_fast]` `K = L//25 -> L//24` | killed |
| `[cert]` threshold `42/5 -> 21/5` | killed |
| `[n]` `4 m^4 (m+3) -> 4 m^4 (m+2)` | **survived** (slack lower bound) |
| `[P_d]` match `19/20 -> 18/20` | killed |
| `[m_fast]` `full_d` `66140 -> 66139` | killed |
| `[n_box]` `20/59 -> 19/59` | killed |
| `[profile_formula]` `2*diffs -> diffs` | killed |
| `[E]` pin `931/12500 -> 931/12501` | killed |
| `[e recurrence]` `1120/59 -> 1121/59` | killed |

Nine of ten are killed; the survivor is a slack lower bound (the verifier
uses `n = 4B^4(B+3)` as a sufficient sample size and does not pin it, so
`4B^4(B+2)` is still sufficient). The verifier is substantive and not
vacuous overall.

**R-O7A2-8 (documentation gaps, recorded not rewritten).**
- `[A]`'s `sum(direct.values()) == 1` is a tautology of the construction
  of a profile.
- `[G]`'s fourth check, `m_fast(10,0) != m_direct(10,0) - 1`, is a
  constant-level check, not a mutation (the same pattern as the old
  R-V3).
- `[E]` checks 4000+ corners, not every corner (the note says so); the
  band-clipping check stops after 40 corners.
- `x_25` is not pinned, although Section 3 lists it among the audited
  pins.
- The separate box sides and the variance recovery at `466` are not
  checked.
- Section 7 of the note lists `[A]`--`[G]` but not `[H]` (the variance
  pins and the `2/x_L` brackets).

## 8. Repairs applied

In [x10-o7-anti2-506.md](x10-o7-anti2-506.md) (Section 9 records them):

- **R-O7A2-1** (D3 proof): the `e_L` recurrence gains the factor
  `59^{-(K_L+1)}` in both cases.
- **R-O7A2-2** (D3 proof): `a_0 = 56^L 59^{K+1-L} - 59^{K+1} e_L/20^L`;
  the "`T` of Section 0" is removed.
- **R-O7A2-3** (D2(i)): `t_w <= Delta_w` is narrowed to the box of
  Theorem D1.
- **R-O7A2-4** (D2(iii)): the optimisation is replaced by the valid bound
  `(n/2) t^T M_S^{-1} t`.
- **R-O7A2-5** (D2(iv)): `(H-cov)` for `M_S` named as a separate
  hypothesis, `x'_L` for the norm bound, the factor `96 L(L+2)`.
- **R-O7A2-7** (D2, M5): the oracle gain is `<= 1.38`, with the
  discrepancy recorded.
- **R-O7A2-9** (D3): `O(K_L)` for `d = O(1)`.

In the O7 gap-map entry: **R-O7A2-6** ("can extend" -> "was found to
extend") and the AUDIT-STATUS quote of Section 0.

No O7 status, label or imported theorem changed. Lemma W and O7 stay
**OPEN**; E27 keeps its label.

## 9. Ledger

**Question.** Does the `o7anti2` packet's note hold at its stated scope:
the exact certificate ranges `L = 4..419` (envelope) and `4..464`
(exact variance) with the stated failure points and intervals, Theorem D3
(short formulas, `L = 4` second moments), Theorem D2 (joint band
analysis (i)--(iv), the oracle-gain cap, the `n = 1` box sup), the
"no joint bound extends the range" report, the scope claims, and a
verifier that tests them?

**Result.** Yes with the repairs above. The ranges, the first failures
`420` and `465`, the intervals `[420,421]`, `[464,466]`, `[508,511]`,
`[552,555]`, the recovery at `466`, the box sides at every `L`, the pins
(including `x_25`) and the `L = 4` values are all reproduced exactly by an
independent method. D3's formulas are correct after two display repairs;
D2's (i) first half, (ii) and the per-`lambda` Bernstein step are correct,
while the quantile-to-margin step, the optimisation and the cap need the
narrowing above. The M5 oracle gain is `1.3762`, not `1.36`. `(6.1*)`
outside the range, `(H-cov)` in general and `(6.1)` in general remain
open; O7 remains OPEN; E27 keeps its label.

**Epistemic class.** Independent audit of a research note: exact finite
recomputations plus re-derived proofs. The audit promotes no label of the
target.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run
pair `S_L = A^{L+5}C`, `g_L = A^{L+12}CA^{L-2}C`; `B_L`, `n_L` of
(JNEAR); `C0 >= 1`; the audited imports at their scopes; `(H-cov)` only
where stated.

**Evidence.** [verify_506_x10_o7_anti2_audit.py](verify_506_x10_o7_anti2_audit.py)
(`OK (236860 exact checks)`, 162 s, 31.7 MB, no shared code), the packet
verifier rerun, and the mutation table of Section 7.

**Failed approaches.** None of the audit's own computations failed; the
first versions of the audit verifier had a wrong threshold constant
(`2*thresh` instead of `4*thresh`) and a mutation that varied a parameter
the pipeline no longer uses, both fixed before the final run. The packet's
own `[A]` normalisation and `[G]` `m_d` checks are constant-level; its
`n` is not pinned; its `x_25` is not tested.

**Recommended next packet.** As the note's: a non-Chernoff joint
lower-orthant comparison in the band (a multivariate local-limit or
coupling statement), and `(H-cov)` in general via the middle-block
formula -- for both matrices (`M_g` and `M_S`), or a proof that one
implies the other.

**Branch and commit.** `research/506-s50-o7anti2audit-20261217`, based on
`origin/research/506-s50-o7anti2-20261217` at `61c65b2b` with
`origin/optimal-noisy` merged; this review, the audit verifier, the note
repairs and the O7 gap-map AUDIT-STATUS are committed there (signed). Not
merged into `optimal-noisy` or `main` by this packet.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-O7A2-1--R-O7A2-9; O7 remains OPEN)
