# Independent audit of the fourth middle-band note (#506)

Status: **independent audit note with finite exact checks**, written by an
auditor who wrote neither the audited note nor the earlier middle-band
audits, 2026-12-11 UTC. Issue #506, milestone 2, exactly `eps = 1/20`
symmetric substitution noise, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
proves no new estimator, no lower bound on `N*`, and no completed milestone.
It audits the mathematical claims it can re-derive and says so when a claim
is only an obstruction estimate.

Materials audited, fetched from `origin` at the stated heads:

* `docs/research/middle-band4-c1-length-506.md` with
  `docs/research/verify_506_middle_band4.py` on
  `origin/research/506-s49-midband4-20261211` at `698b0e6` (the note and its
  verifier; they are not present in this worktree and are cited by path, not
  linked);
* context on `origin/optimal-noisy`: [coverage-map-506.md](coverage-map-506.md)
  (band boundaries and the `(C)`/`(A)` branch conditions),
  [middle-band-506.md](middle-band-506.md),
  [three-stage-middle-band-506.md](three-stage-middle-band-506.md),
  [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md),
  and their audits [middle-band-audit-506.md](middle-band-audit-506.md) and
  [middle-band3-audit-506.md](middle-band3-audit-506.md).

The accepted notes on `main` were read first (benchmark and scope lock,
[filtered-spectrum-506.md](filtered-spectrum-506.md) and
[filtered-unique-window-506.md](filtered-unique-window-506.md) for the
`(C)`/`(A)` conditions, [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
for the covering inequality, [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
for the recorded `N*` lower bound, and
[nstar3-audit-506.md](nstar3-audit-506.md) for the `(O1)` status quoted in
the note). The audited note's own verifier passes unchanged; its recorded
output is reproduced in the note's §8 and was re-run here.

Companion verifier:
[`verify_506_middle_band4_audit.py`](verify_506_middle_band4_audit.py)
(standard library only; exact integer/`Fraction` arithmetic throughout, with
floating point only in labelled exponential-rate comparisons whose margins
are billions).

## Summary of verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**
(as stated). "PASS with stated repairs" means the mathematical conclusion
survives after the repair written in this audit; the audited text does not
contain that repair.

| Claim | Verdict |
|---|---|
| Theorem 2.1: `(O2)` length narrowing for `(C1)` in `ceil(6L/5) <= h <= min(L^2, K-1)`, `L >= 2^40`, at `65536 B^4 t/L` reads, `O(nL)` work | **PASS** |
| Lemma 1.3: `WinSep(2/5-1/L)` implies `(C1)`; the `Q=1` `(A)` hypothesis implies `(C1)` | **PASS** (wording repair: the first inequality is for `L >= L0`) |
| Lemma 4.1: arithmetic at `L0` and `K > L^2` | **PASS with stated repair** (`119/320` should be `123/320`; conclusion correct) |
| Lemma 6.1: `(C1)` members outside `WinSep(2/5-1/L)` in the sub-band, primitive, singleton fibre | **PASS** (one derivative typo) |
| Assumptions `t >= 3`, `L >= 2^40` shrink the benchmark only by constants | **PASS with stated repairs**: the excluded set is finite, but the note's "`(C1)` is empty" explains only `L < 361152`, not all `L < 2^40` |
| Open items stated exactly | **PASS with stated repairs**: the `Q >= 2` covering threshold repeats the corrected middle-band3 algebra; the deep-band estimate is heuristic, not proved |
| Audited verifier `verify_506_middle_band4.py` | **PASS as finite evidence**, with the limits in §D (guard block only `L <= 40`, exponents only `b <= 200`, one extra term, labelled floats) |

## A. Theorem 2.1 re-derived

### A.1 Setting

`L0 = 2^40`, `L >= L0`, `b = ceil(log2 L)`,
`a = ceil(sqrt(33 L b))`, `t = ceil(log2(1/delta)) >= 3`,
`C2 = 32768`, `G = 2 C2 = 65536`. The truth `S` has length `h` with
`ceil(6L/5) <= h <= min(L^2, K-1)` and satisfies `(C1)`: for every anchor
`a0 in Z_h`, the number of starts `s` with
`Hamming(W_a0, W_s) < 24a` is at most one. Since `s = a0` is always close,
the condition is exactly

    Hamming(W_a0, W_s) >= 24a    for all s != a0.

Lemma 4.1(2) gives `K > L^2` for `L >= L0`, so the sub-band is
`ceil(6L/5) <= h <= L^2` and `h <= 2^{2b}`. In particular `h > L`, so
`B >= h` forces `B > L`, which is the range of the recorded lower bound
`N* >= c0 B^4 t/L`.

### A.2 The estimator

`LenCert(n,L,t)` (the note's Algorithm 3.1):

1. `U = max{u >= 0 : u^4 G t <= n L}` (binary search, products saturated at
   `nL+1`), `m2 = C2 U^3` (saturated at `n+1`).
2. Guard: if `t < 1`, `U = 0`, or `t(1+m2) > n`, output `L`.
3. Split the first `t(1+m2)` reads into `t` groups of `1+m2`. In group `j`
   the first read is the anchor `R0`; let `z_j` be the fraction of the other
   `m2` reads `Y` with `Hamming(Y,R0) <= p0 L + 8a`, `p0 = 29/300`. If
   `z_j = 0` or the nearest integer to `1/z_j` is outside `[1,U]`, output
   `L`; else output that integer.
4. Boyer-Moore majority of the `t` group outputs.

### A.3 Ceiling and guard

`n >= G B^4 t/L` gives `B^4 G t <= n L`, so `U >= B >= h >= L`. Also
`B > L` gives `B^4/L > L^3 >= 1`, hence `n >= G t`. From
`U^4 <= nL/(Gt)` and `U >= L`,

    t C2 U^3 = t C2 U^4 / U <= C2 n L/(G t U) <= C2 n/G = n/2,

so `t(1+m2) = t + t C2 U^3 <= n/G + n/2 <= n`. The saturated products do not
change this path: every value compared with `n` or `nL` is at most that cap,
and a saturated value only triggers the cheap fallback. **PASS.**

The audited verifier tests this only for `L <= 40`. The audit's verifier
rechecks it exactly at the asymptotic extremes: `L in {2^40, 2^40+1, 2^41}`,
`h` at the low end, the midpoint and `L^2`, `B in {h, 2h}`, `t in {3,4,10}`,
`n` equal to the ceiling `ceil(G B^4 t/L)` and to `7` times it (108 exact
instances). All satisfy `U >= B` and `t(1+C2U^3) <= n`.

### A.4 Good anchor

Given anchor start `a0`, `Hamming(R0,W_s)` is a sum of `L` independent
Bernoulli variables with mean `eps L + lambda d_s`, `d_s = Hamming(W_a0,W_s)`,
`lambda = 14/15`. Hoeffding at deviation `a` gives failure at most
`2 exp(-2a^2/L) <= 2^{1-66b}`. The union over `h <= 2^{2b}` starts gives
`2^{1-64b} <= 1/64` for `b >= 1`. Let `Good` be the event that

    |Hamming(R0,W_s) - (eps L + lambda d_s)| < a    for all s.

Then `P(Good) >= 1 - 1/64`. **PASS.**

### A.5 The filter

For a fresh read `Y`, conditional on `R0` and `start(Y)=s`, the mean of
`Hamming(Y,R0)` is `eps L + lambda Hamming(R0,W_s)`: per coordinate it is
`1/20` if `Y`'s clean letter equals `R0`'s noisy letter and `59/60 = eps +
lambda` otherwise.

* If `s = a0`, then on `Good` the mean is at most
  `eps L + lambda(eps L + a) = p0 L + lambda a <= p0 L + a`.
* If `s != a0`, then `d_s >= 24a`, and on `Good` the mean is at least
  `p0 L + (24 lambda^2 - lambda)a >= p0 L + 15a`, because
  `24 lambda^2 - lambda = 4494/225 >= 15` (exact).

With `T* = p0 L + 8a`, both means are at least `7a` from `T*`. Hoeffding
gives, for each start,

    P(Hamming(Y,R0) > T* | s=a0) <= eta,
    P(Hamming(Y,R0) <= T* | s!=a0) <= eta,
    eta = 2 exp(-98 a^2/L) <= 2^{1-3234b} <= 2^{-11-4b} <= 1/(2048 h^2).

The last step uses `h <= 2^{2b}`. No placed pattern is involved: the
acceptance set is the whole read and the ideal mass of the anchor cluster is
`1/h`. **PASS.**

### A.6 Certification per group

Let `p = P(accept | R0)`. On `Good`,
`|p - 1/h| <= eta` (the `a0` term is at least `1-eta`, the other `h-1` terms
at most `eta`). The `m2` indicators are iid Bernoulli(`p`) given `R0`, with
variance at most `p <= 1/h + eta <= 2/h`. Chebyshev at tolerance `1/(16h^2)`
gives failure at most

    512 h^3 / m2 <= 512/C2 = 1/64,

using `m2 = C2 U^3 >= C2 h^3`. On the complement,
`|z_j - 1/h| <= 1/(16h^2) + eta <= 1/(8h^2)`. Then

    |1/z_j - h| = |1 - h z_j|/z_j
                <= (1/(8h)) / (1/h - 1/(8h^2))
                 = (1/8)/(1 - 1/(8h)) <= 1/7 < 1/2,

so the nearest integer is `h`, and `1 <= h <= U` so the cap does not fire.
**PASS.** (The all-`h` inequality `(1/8)/(1-1/(8h)) <= 1/7` is equivalent to
`h >= 1` and is checked exactly in the audit verifier.)

### A.7 Majority and work

Each group succeeds with probability at least `1 - 1/64 - 1/64 = 31/32`.
Groups use disjoint reads and are independent. If more than `t/2` groups
output `h`, the Boyer-Moore candidate is `h`; otherwise at least `t/2`
groups failed. Hence

    P(fail) <= sum_{k >= t/2} C(t,k) (1/32)^k
            <= 2^t (1/32)^{t/2} = 2^{-3t/2} <= 2^{-t}.

Work: `O(log(nL))` for the binary search; on the guarded path
`t m2 L <= n L` for the Hamming distances, `O(t L) <= O(nL)` for anchors,
`O(t)` for the majority and `O(1)` output; on the fallback `O(L) <= O(nL)`
for `n >= 1`. **PASS.**

### A.8 Repairs

The conclusion is unchanged, but three displayed computations need repair:

1. Lemma 4.1(1) says `L/64 <= 2L/5 - 1` iff `1 <= (119/320)L`; the correct
   coefficient is `2/5 - 1/64 = 123/320` (the conclusion holds for `L >= 3`).
2. Lemma 1.3(1) says `24a <= L/64 <= 2L/5-1` "for `L >= 1`"; the first
   inequality is proved only for `L >= L0` (the lemma's hypothesis).
3. Lemma 6.1's monotonicity derivative of
   `ln(4L^2+2) - L/256` is `8L/(4L^2+2) - 1/256`, not
   `4L/(4L^2+2) - 1/256`; it is negative for `L >= L0` either way.

The note's §2 also calls the third middle-band clustering "unaudited"; that
note has since been independently audited
([middle-band3-audit-506.md](middle-band3-audit-506.md)), so this is stale
but harmless.

## B. Lemma 6.1 re-derived

Construction: `h = ceil(6L/5)`; `S_0..S_L` is a binary Markov chain with
`S_0 = A` and independent flips of probability `1/8`; `S_{L+1}..S_{h-1}` are
iid fair coins.

**(a) Matching.** Fix distinct starts `x,y`, `d = y-x`, and the `L` comparison
pairs `(x+i, y+i) mod h`. Every position is incident to at most two pairs, so
the multigraph has maximum degree two. A maximal matching therefore has at
least `L/3` edges: every edge shares an endpoint with a matching edge, and a
matching edge accounts for itself plus at most one further edge at each
endpoint.

**(b) Sequential mismatch bound.** Reveal matching pairs in order of their
later endpoint. For a pair `(u,v)`, `u < v`, conditional on all letters before
`v`, the mismatch probability is at least `1/8`: if `v <= L` it is `1/8` or
`7/8` according as `S_{v-1}` equals `S_u`; if `v > L`, `S_v` is an independent
fair coin, so it is `1/2`. With `Z` the mismatch sum over `m >= L/3` pairs,

    P(Z <= 24a) <= P(Z <= m/16)
      <= exp(m/16) (1 - (1-e^{-1})/8)^m
      <= exp(-m/64) <= exp(-L/192),

where `24a <= L/64 <= m/16`, the second step is Markov on `e^{-Z}` applied
sequentially, and `1/16 + ln(1-(1-e^{-1})/8) = -0.019812 <= -1/64`.

**(c) Planted pair.** `Hamming(W_0,W_1)` is the number of flips among the `L`
Markov steps, i.e. `Bin(L,1/8)`. The Chernoff bound at `theta = 1` gives

    P(Hamming(W_0,W_1) > L/5) <= exp(-L/256),
    -1/5 + ln(7/8 + e/8) = -0.005433 <= -1/256.

**(d) Union.** There are at most `h^2 <= 4L^2` ordered pairs, so the total
failure is at most `4L^2 exp(-L/192) + exp(-L/256)`, whose log is negative at
`L0` with margin about `4.3e9` and decreasing. So some word satisfies all
window pairs `>= 24a` (i.e. `(C1)`) and `Hamming(W_0,W_1) <= L/5`; since
`L/5 < 2L/5 - 1` for `L >= 6`, it is not `WinSep(2/5-1/L)`.

**(e) Class membership.** Distinct windows give distinct `L`-mers; equal
`(L-1)`-mers would give two windows at Hamming distance at most one, below
`24a`. Hence the `L`-spectrum graph has in- and out-degree one at each vertex
and is connected (the word traverses all its edges), so it is a single
directed cycle and the own-length fibre is a singleton. A period would make
two windows equal, so the word is primitive.

**PASS.** The audited verifier checks the degree and matching facts for
`L = 5..60`; the audit's verifier extends this to `L = 5..100`
(434,660 shift cases) and checks the two Chernoff constants and the union
bound at `L0`.

## C. Constants, assumptions, and open items

### C.1 `t >= 3` and `L >= L0`

`t >= 3` is exactly `0 < delta <= 1/8` (`2^-t <= delta`), so this is the
benchmark range, not a restriction.

`L >= L0` excludes a **finite** set of sub-band pairs:
`E = {(L,h) : 2 <= L < L0, ceil(6L/5) <= h <= L^2}` has
`sum_{L=2}^{L0-1} (L^2 - ceil(6L/5) + 1) = 4.431e35` elements (exact closed
form, cross-checked by brute force for `L <= 1000`). This is the same
constant-size gap convention as in
[middle-band3-audit-506.md](middle-band3-audit-506.md) §D: the set is finite
and independent of `n, B, delta`, so it is absorbed into the absolute
competitiveness constant (the note does not carry out that finite case
analysis). What the note does say, that for small `L` the radius `24a`
exceeds `L` and `(C1)` is empty, is true but only for
`L <= 361151`: scanning exactly, `361152` is the first `L` with `24a <= L`,
and at `L = 2^20` one has `24a <= L`. For `L` in `[361152, 2^40)` the
`(C1)` class is not excluded by that argument; those `L` are simply outside
the theorem's asymptotic hypothesis. **PASS with stated repairs.**

### C.2 Open items

* **(O1)** is stated as the equal-composition Chernoff separation and the
  quoted status of the `k*` subset route matches the audited
  [nstar3-audit-506.md](nstar3-audit-506.md). **PASS.**
* **(O2) for `Q >= 2`**: the qualitative obstruction is right, but the
  covering bound is quoted as `h - r(h-L)` and then declared vacuous "once
  `h >= 3L/2`". The recorded inequality is `h - r(h-L) = rL - (r-1)h`
  (corrected in [middle-band3-audit-506.md](middle-band3-audit-506.md) §C.3):
  it is positive for `h < rL/(r-1)` (`2L` at `r=2`), and the source's
  `p_P > 1/6` condition is `h < 6rL/(6r-5)` (`12L/7` at `r=2`). At
  `L=100, r=2, h=160` the recorded bound is `40 > 0`, not `-20`. So the
  threshold is `3L/2` only in the audited-wrong algebra; the conclusion
  (the near-full covering route does not reach the band) survives because
  the band extends to `L^2`. **PASS with stated repairs.**
* **(O2) for `h > L^2`**: the statement that the good-anchor maximum
  deviation is of order `sqrt(L log h) = Theta(L)` is a heuristic estimate,
  not a proved bound; it is presented in the open-item discussion and
  should be labelled as an estimate. The qualitative conclusion (the present
  union bound cannot isolate the anchor) is consistent with it. **PASS with
  the label repaired.**
* **Genome recovery** at the certified length is correctly left open. The
  filtered-spectrum subroutine it points to is stated for `5h < 6L` and is
  unreviewed, so it is not a length-`h` spectrum subroutine for the band.
  **PASS.**
* **Small `L`** is the `L < L0` item of §C.1. **PASS with stated repairs.**

## D. The audited verifier

`python3 docs/research/verify_506_middle_band4.py` passes and prints exactly
the output recorded in the note's §8:

    L0_constants: b=40;a=38096658;24a_le_Lover64=1;24a_le_2Lover5_minus1=1
    band_K: ceil6L5_le_L2_L2_200=199;K_gt_L2_at_L0_floatmargin=3.811e+10
    exponents: good_anchor_le_1over64=1;eta_le_1over2048h2=1;b=1..200
    thresholds: p0=29/300;24lambda^2-lambda>=15=1
    reciprocal_rounding: h=2..5000 both_endpoints=10000
    ceiling_guard: cases=216;U_ge_B_and_guard=1
    matching_bound: shift_cases=95020;greedy_ge_Lover3=1
    chernoff_constants: lower=-0.019812<=-0.015625;upper=-0.005433<=-0.003906
    existence_union_at_L0: max_log_term=-4.295e+09<-10
    chebyshev: 512/C2=1/64;G=2*C2=65536
    OK: middle-band4 C1 length checks passed

Its blocks recheck: the `L0` constants and the integer
monotonicity helper; band arithmetic and `K > L^2` (float margin); exponent
inequalities for `b = 1..200`; the threshold Fractions; reciprocal rounding
for `h = 2..5000`; 216 small-`L` guard instances; the matching bound for
`L = 5..60`; the two Chernoff constants; the existence union bound at `L0`;
and `512/C2 = 1/64`.

Limits, none of which is a false assertion except the extra term noted:

1. The exponent inequalities are linear in `b` and hold for all `b >= 1`;
   checking `b <= 200` is finite evidence only.
2. The guard block uses `L <= 40` and `B <= 2L+5`, far from the sub-band's
   asymptotic regime; the audit verifier adds exact extreme-value checks.
3. The union-bound block includes a term `exp(-L/64)` that is not in the
   note's union bound (`4L^2 exp(-L/192) + exp(-L/256)`). The extra term is
   smaller, so the check remains valid but its comment is inaccurate.
4. The `K > L^2` and existence checks are floating point, explicitly
   labelled; the margins are enormous (`3.8e10` and `4.3e9` in the log).

The verifier does not check the analytical proofs, the infinite families, or
any minimax statement, as the note says.

## E. Audit verifier output

`python3 docs/research/verify_506_middle_band4_audit.py`:

    A_arithmetic: b=40;a=38096658;24a_le_Lover64=1;24a_le_2Lover5_minus1=1;K_margin_log=3.811e+10
    B_exponents: p0=29/300;24lambda^2-lambda=4494/225;good_anchor<=2^-6;eta<=2^(-11-4b) for b=1..100000
    C_reciprocal: h=2..20000 both endpoints; all-h form h>=1
    D_guard_asymptotic: cases=108;U_ge_B_and_guard=1
    E_finite_set: pairs=4.431e+35;first_L_with_24a_le_L=361152;24a_le_L_at_2^20=1
    F_covering: h-r(h-L)=rL-(r-1)h; r=2,h=3L/2 still positive;p_P>1/6 threshold 6rL/(6r-5)
    G_matching: shift_cases=434660;maxdeg<=2;greedy_ge_Lover3=1
    H_planted: lower=-0.019812<=-0.015625;upper=-0.005433<=-0.003906;union_max_log=-4.295e+09
    OK: middle-band4 audit checks passed

The script checks the audit's own statements, not the audited text.

## Ledger

* **Question.** Audit the fourth middle-band note at `698b0e6`:
  the `(O2)` length-narrowing theorem for the `(C1)` subclass in
  `ceil(6L/5) <= h <= min(L^2, K-1)`, the planted-Markov existence lemma
  outside `WinSep(2/5-1/L)`, and the treatment of the constants and open
  items.
* **Result.** Theorem 2.1: **PASS** (the guard, all four probability
  bounds, the reciprocal rounding, the majority step and the `O(nL)` work
  accounting re-derive correctly; three displayed computations need
  editorial repair). Lemma 1.3: **PASS**. Lemma 6.1: **PASS**. Constants
  and open items: **PASS with stated repairs** (finite `L < L0` set of
  `4.431e35` pairs with the note's emptiness sentence valid only for
  `L <= 361151`; covering threshold `rL/(r-1)` / `6rL/(6r-5)` instead of
  `3L/2`; the deep-band deviation is a heuristic).
* **Epistemic class.** Independent analytical audit with exact finite
  checks. No Lean, no minimax theorem, no milestone completion.
* **Assumptions.** The #506 benchmark and scope lock; exactly
  `eps = 1/20`; audited head `698b0e6`; context notes at `origin/optimal-noisy`;
  imported results at their stated scopes.
* **Evidence.** Re-derivations in §§A-C; the audited verifier re-run
  unchanged (passes); `verify_506_middle_band4_audit.py` output in §E;
  exact extreme-band guard checks, exact matching checks for `L <= 100`, and
  the exact finite-set count.
* **Failed approaches.** In the audited note: the `119/320` coefficient,
  the `4L/(4L^2+2)` derivative, the "`for L >= 1`" wording, the inherited
  `3L/2` covering threshold, and the finite-`L` explanation by `(C1)`
  emptiness. In this audit: an initial attempt to check the planted-Markov
  events by brute force for small `L` is not meaningful, because `24a > L`
  there makes `(C1)` empty; the check was replaced by the exact matching and
  large-deviation constants.
* **Recommended next packet.** (a) Carry out the finite `L < L0` case
  analysis explicitly, or state the constant-size convention in the note.
  (b) Extend the empty-pattern certificate to `Q >= 2` by determining the
  cluster size, and to `h > L^2` by a different radius/separation
  trade-off. (c) `(O1)` equal-composition Chernoff separation. (d) Genome
  recovery at the certified length in the band.
* **Branch and commit.** `research/506-s49-mb4audit-20261211`; this note and
  its verifier are committed on that branch (commit in the branch history).
