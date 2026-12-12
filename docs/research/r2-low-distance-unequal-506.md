# R2 low-distance band, unequal lengths: a counterexample family to uniform `(LOW-D)`, and the sharp `1/(Lh^2)` order for `F_L` mismatch (#506 milestone 2, `L >= 400`)

Status: **research note, partial result**; independently audited in
[r2-low-distance-unequal-audit-506.md](r2-low-distance-unequal-audit-506.md)
(all items pass; one proof repair: the displayed step `(3/10)Vt^2` in
Lemma 4.3 is wrong, the exact factor is `3/5`, but the lemma's constant
`1/8` holds by the audit's unrestricted optimisation, and Theorem 4.4's
`49/43200` stands). Session 49, 2026-12-12, branch
`research/506-s49-lowdun-20261212`, based on `origin/optimal-noisy` at
`d930849` (newest tip pulled; it already contains the closure note, its
audit, and the tier-B retune merged by PR #587). No Lean formalization, no
manuscript change, no milestone completion. Milestone 2 and full `X8'`
remain open. Exactly `epsilon = 1/20` throughout; no other noise rate is
considered. This note is itself **not independently audited**.

Short answers, in packet order:

* **(1) General unequal-length `(LOW-D)` is false.** The proved lcm bound
  of the closure note,
  `C(q_S,q_T) >= 98/(225 lcm(h_S,h_T)^2)`, is the right uniform bound in
  terms of the lcm alone, but no bound `c_D/h_T^2` with absolute `c_D > 0`
  holds for all unequal-length pairs. Counterexample family (Sec. 2):
  `S = F_L` (length `2L`) against `T_L = A^L CGT A^{L-3} C` (length
  `2L+1`, the run-insert word), both in `C_506 ∩ R2` for every
  `L >= 400`, with `gcd = 1`, `h_S/gcd = 2L -> infinity`, and
  `C(q_S,q_T) <= 143498438/(L·(2L+1)^2)`, i.e.
  `C·h_T^2 <= 143498438/L -> 0` (Theorem 3.4). The bounded-ratio case
  `h_S/gcd <= Q` is unaffected: there the lcm bound gives
  `c_D = 98/(225 Q^2)` (closure Corollary 3.2/Theorem 3.1, audited).
* **(2) `F_L` mismatch at `g = 1`: the `L^2` loss improves to `L^1`, and
  the remaining `L` is necessary.** For every letter-mismatch rival,
  `C >= 49/(43200 L h^2)` (Theorem 4.4, variance-aware Bernstein bound
  for a letter-count statistic), improving the closure bound
  `49g^2/(450 L^2 h^2)` by the factor `L/(96 g^2)` (so by `L/96` at
  `g = 1`; for `g ≳ L` the closure bound is better and the combined
  bound is the maximum of the two). The counterexample pair of (1) is
  itself a `g = 1` letter-mismatch rival with
  `C <= 143498438/(L h^2)`, so no uniform `c/h^2` bound holds in the
  mismatch case and the order `Theta(1/(Lh^2))` is sharp up to the
  (large) explicit constants for that pair. The letter-matching case
  keeps the uniform bound `C >= 2lambda^4/h^2` (closure Sec. 4.2).
* **(3) Enumeration ML and `X8'`.** The `(LOW-ML'-STAT)` proof via
  general `(LOW-D)` (next note Theorem 5.2, union bound) is now vacuous:
  its hypothesis is false. Enumeration ML itself is **neither proved nor
  refuted** by this pair: at competitive scale the per-pair exponent
  against the closest rivals is `Theta(u)` while a union bound over the
  capped class costs `Theta(B)`, so that proof route fails, but the
  near rivals are few and no ML failure is proved (Sec. 5). The `(C1)`
  fixed-length ML route is unaffected (equal lengths, `(LOW-D-C1)`
  proved). Full `X8'` remains open; `R2_open'` still contains `F_L` and
  `T_L`. No `O(nL)` promise-certified branch is constructed here.
* **(4) Tag 5 / tier B from `L = 410`: already wired.** The retune was
  merged on the current tip (PR #587,
  [r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md)):
  tag 5 (`R2-D`) now schedules tier B from `L = 410` with unchanged
  `C_0 = 10^13`, `c_q = 1.4·10^13` and final constant `2^4149`
  (bookkeeping in Sec. 6). This packet does not duplicate it.

Sources read on `origin/optimal-noisy` at `d930849`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock: exactly `eps = 1/20`, primitive circular singleton own-length
`L`-spectrum fibre truths, unknown `h >= L >= 2`, branching allowed,
`n` iid uniform-start oriented reads of common length `L`, estimator
gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L`, `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`);
[r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) with
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md)
(equal-length `(LOW-D)`/`(LOW-D-C1)` with `98/225`, lcm Theorem 3.1,
`F_L` mismatch `49g^2/(450L^2h^2)` and its first-marginal obstruction);
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) with audit
(tier B from `L = 410`, `(LOW-D-FL)` block case);
[r2-low-distance-residual-506.md](r2-low-distance-residual-506.md) with
audit (480/488 pair, lag-3 first difference);
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with audit
(`(LOW-D)`, `(LOW-ML')`, Lemmas 5.4–5.5);
[composition3-promise-506.md](composition3-promise-506.md) with audit
(Definition P/V, `X8'`, `X5(2)` `c_B = 1/52500`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
audit (shared `VERIFY_u`, tags 0–9);
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
with audit (tag 5 home class, composition constant `2^4149`);
[r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md) (tag 5
at `L >= 410`); and the `F_L`/`LenCert`/P3 sources at their audited
scopes. Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[verify_506_r2_low_distance_unequal.py](verify_506_r2_low_distance_unequal.py)
(standard library only; exact `int`/`Fraction` arithmetic; no Monte
Carlo; 172 exact checks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Unequal-length `(LOW-D)`: uniform `c_D/h_T^2`, or counterexample with `h_S/gcd` unbounded | **REFUTED in general**: explicit `C_506 ∩ R2` family with `C·h_T^2 <= 143498438/L -> 0` (Thm 3.4); lcm bound and bounded-ratio case stand |
| 2 | `F_L` mismatch at `g = 1`: remove the `L^2` loss, or prove it necessary | **Improved to `1/(Lh^2)`** (Thm 4.4); remaining `L` **necessary** by the same family (full-law upper bound, Thm 3.4) |
| 3 | Consequences for enumeration ML unconditional status and `X8'` | `(LOW-D)` route vacuous; ML itself **OPEN** (neither proved nor refuted); `(C1)` route unaffected; full `X8'` **OPEN** (Sec. 5) |
| 4 | Wire `H'` (tier B from `L=410`) into tag 5 | **Already integrated** on this tip (PR #587 retune note); bookkeeping recorded in Sec. 6, no change here |

## 1. Setting and imports

Benchmark and scope lock as in the goal note (above): `eps = 1/20`,
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`;
`C_506 = C_506(L)` primitive circular words, `h = |S| >= L >= 2`,
singleton own-length `L`-spectrum fibre over all circular words of
length `h`; `q_S` the read law; `n` iid uniform-start oriented reads;
estimator gets neither `h` nor `B`.

```
R2(L)      = {S in C_506 : ceil(6L/5) <= |S| < K}, K = ceil(L sqrt(V^L)), V = 3307/3136
F_L        = A^(L-1) C G T A^(L-3) C            (length 2L)
T_L        = A^L C G T A^(L-3) C                (length 2L+1; "run-insert")
C(P,Q)     = sup_{0<s<1} -log BC_s(P,Q), BC_s = sum_y P(y)^(1-s) Q(y)^s
lcm        = lcm(h_S,h_T),  g = gcd(h_S,h_T)
```

Imported at audited scopes: the support/TV Theorem 3.1 of the closure
note (`C >= 98/(225 lcm^2)` for `p_S != p_T`, via the audited support
lemma and marginal collapse; equal-length `(LOW-D)` and `(LOW-D-C1)`
with `98/225`); the `F_L` letter-matching bound (closure Sec. 4.2,
`C >= 2lambda^4/h^2`); `LenCert` (`L >= 2^40`, `h <= L^2`, length only);
P3 (bounded-defect decoder at fixed `Q`, decoder only); Definition P/V
and the shared `VERIFY_u`; `X5(2)` with `c_B = 1/52500`; the tier
branches (tag 5 as retuned, Sec. 6).

Two elementary inequalities used repeatedly (proved here):
`C(P,Q) <= KL(P||Q)` (Jensen: `log BC_s(P,Q) = log E_P[(Q/P)^s]
>= s E_P[log(Q/P)] = -s KL(P||Q)`, so `-log BC_s <= s KL <= KL`;
sup over `s`; `C` is symmetric under `s <-> 1-s`), and
`KL(P||Q) <= chi2(P||Q) := E_Q[(P/Q-1)^2]`
(`log x <= x-1` under `P`: `KL = E_P[log(P/Q)] <= E_P[P/Q-1]
= sum P^2/Q - 1 = chi2`). All read laws are strictly positive
(every channel entry `>= 1/60`), so no infinite quantities arise.

## 2. The counterexample family: `F_L` versus the run-insert word

Fix `L >= 400`. Let `S = F_L` and `T = T_L` as above (the first
`A`-run lengthened by one). Both have exactly one `G`, two `C`'s and
one `T`; letter counts are `(2L-4,2,1,1)` resp. `(2L-3,2,1,1)` for
`(A,C,G,T)`, so the letter frequencies differ, `h_S = 2L`,
`h_T = 2L+1`, `gcd = 1`, `h_S/gcd = 2L`, `lcm = 2L(2L+1)`.

**Lemma 2.1 (membership; proved here).** For every `L >= 400`,
`S, T ∈ C_506 ∩ R2`, and `T` is not a rotation of `S`.

*Proof.* Primitivity: each word has a unique `G`. A nontrivial period
would make the word a repetition of a shorter block repeated
`k >= 2` times, forcing the `G`-count to be a multiple of `k`,
contradiction. (Lengths differ, so no rotation identification.)

`R2` bounds: `2L, 2L+1 >= ceil(6L/5)` is clear. For the upper bound
it suffices that `(2L+1)^2 · 3136^L < L^2 · 3307^L`, i.e.
`2L+1 < L·sqrt(V^L) <= K`. At `L = 400` this is an exact integer
inequality (verifier block E). The ratio of successive sides is
`(3307/3136)·((L+1)/L)^2·((2L+1)/(2L+3))^2
>= (3307/3136)·(801/803)^2 > 1` for `L >= 400` (drop the
`((L+1)/L)^2 > 1` factor; `(2L+1)/(2L+3) = 1 - 2/(2L+3)` is
increasing, hence minimal at `L = 400`; exact check in block E).
So the inequality holds for all `L >= 400`, for `T` and a fortiori
for `S`.

Singleton fibre: write the circular word as
`A^{r1} C G T A^{L-3} C` with `r1 = L-1` (`S`) resp. `L` (`T`).
The `(L-1)`-mers by start region are, with `d` = distance from the
start to the first `C` (for starts in the first run) and
`e` = distance to the second `C` (starts in the second run):

* first run, `1 <= d <= r1`: `A^d CGT A^{L-4-d}` if `d <= L-4`;
  `A^{L-3}CG` if `d = L-3`; `A^{L-2}C` if `d = L-2`;
  `A^{L-1}` if `d >= L-1`;
* at the first `C`: `CGT A^{L-4}`; at `G`: `GTA^{L-3}`;
  at `T`: `TA^{L-3}C`;
* second run, `1 <= e <= L-3`: `A^e C A^{L-2-e}`; at the second
  `C`: `CA^{L-2}`.

These are all the starts (`r1 + 3 + (L-3) + 1 = 2L` resp. `2L+1`).
Distinctness: the mers containing `G` are exactly the first-run
mers with `d <= L-3` (with `G` at position `d+1 ∈ [2, L-2]`), the
first-`C` mer (`G` at position 1) and the `G`-start mer (`G` at
position 0) — all distinct by `G`-position, covering positions
`0..L-2` once each. Among the remaining mers: `TA^{L-3}C` is the
unique mer starting with `T`; `CA^{L-2}` is the unique mer starting
with `C` followed by `A`; the second-run mers are distinguished by
the `C`-position `e ∈ [1, L-3]` (always followed by an `A`);
`A^{L-2}C` has `C` in the last position, distinct from those;
`A^{L-1}` is the unique all-`A` mer. Hence for `S` (`r1 = L-1`)
all `2L` `(L-1)`-mers are distinct. For `T` (`r1 = L`) the starts
with `d = L-1` and `d = L` both give `A^{L-1}`, and every other
mer occurs once.

Now the de Bruijn graph (vertices = distinct `(L-1)`-mers, edges =
`L`-windows with their spectrum multiplicities; words with the
same spectrum are exactly its Euler circuits, the standard
correspondence used in the audited notes). For `S` every vertex
has out-degree and in-degree 1 (its unique start gives the unique
outgoing window and the unique incoming window), and the graph is
the single cycle traced by `S`; its Euler circuit is unique up to
rotation. For `T` the vertex `A^{L-1}` has out-degree and
in-degree 2 (outgoing: the loop `A^L` and `A^{L-1}C`; incoming:
the loop and `CA^{L-1}`), every other vertex has degrees 1/1.
Deleting the single loop edge `A^L` leaves in-degree = out-degree
= 1 everywhere; following the remaining edges in word order from
the second occurrence of `A^{L-1}` traverses every vertex exactly
once before returning, so the remaining graph is a simple directed
cycle. An Euler circuit of the full graph restricts to that cycle
with the loop inserted at the unique visit to `A^{L-1}`, forced up
to rotation. Hence both fibres are singletons. `[]`

Finite corroboration: verifier blocks B/C recompute the distinctness
counts, all de Bruijn degrees (including after loop deletion), and
the loop count (0 for `S`, 1 for `T`) at `L = 27, 50, 400`.

## 3. Window terms, the chi-square bound, and refutation of uniform `(LOW-D)`

Let `q0(y) = prod_i K(y_i|A)` be the read law of the constant word
`A^L`, and for a clean window `w` let
`R_w(y) = prod_{i: w_i != A} K(y_i|w_i)/K(y_i|A)`, so that
`q_W(y) = q0(y)·(1/h_W)·Sum_W(y)` with
`Sum_W(y) = sum_x R_{W_x}(y)` over the `h_W` starts. For a letter
`a != A`, `r^a_i(y) = K(y_i|a)/K(y_i|A)` takes values `57`
(probability `1/60` under `q0`), `1` (probability `1/30`), and
`1/57` (probability `19/20`, when `y_i = A`); hence
`E_{q0}[r^a_i] = 1` and `E_{q0}[(r^a_i)^2] = 46327/855 <= 55`
(block A). A term `R_w` is a product of such factors over distinct
positions (at most 3 here), so it has `q0`-mean 1.

**Lemma 3.1 (window terms; proved here).** For `S = F_L`, writing
`s_t = r^C_t` (`0 <= t <= L-3`),
`u_t = r^C_t r^G_{t+1} r^T_{t+2}` (`0 <= t <= L-3`), and the four
partial terms `p1 = r^C_{L-1}`, `p2 = r^C_{L-2} r^G_{L-1}`,
`p3 = r^G_0 r^T_1 r^C_{L-1}`, `p4 = r^T_0 r^C_{L-2}`:

```
Sum_S(y) = sum_{t=0}^{L-3} (s_t + u_t) + p1 + p2 + p3 + p4,
Sum_T(y) = Sum_S(y) + 1.
```

*Proof.* Enumerate `L`-windows by start region (notation of
Lemma 2.1). For `S`: starts in the first run at distance
`d = 1..L-1` from the first `C` give `A^{L-1}C` (`d = L-1`,
term `p1`), `A^{L-2}CG` (`d = L-2`, term `p2`), and
`A^d CGT A^{L-3-d}` (`d <= L-3`, term `u_d`); the start at the
first `C` gives `u_0`; the start at `G` gives `GTA^{L-3}C`
(term `p3`); the start at `T` gives `TA^{L-3}CA` (term `p4`);
starts in the second run at distance `e = 1..L-3` from the second
`C` give `A^e C A^{L-1-e}` (term `s_e`); the start at the second
`C` gives `CA^{L-1}` (term `s_0`). The counts are
`(L-1) + 1 + 1 + 1 + (L-3) + 1 = 2L`, matching the formula.
For `T` the first run has length `L`: the extra start at distance
`d = L` gives the pure window `A^L` (term `1`), and every other
start gives exactly the same term as in `S` (the `d = L-1` start
gives `A^{L-1}C`, as in `S`). Hence `Sum_T = Sum_S + 1`. `[]`

(Verifier block C checks both the formula and the identity
as multisets of window signatures at `L = 27, 50, 400`.)

Write `Rbar_S = Sum_S/(2L)`, so `q_S = q0·Rbar_S`,
`q_T = q0·(Sum_S+1)/(2L+1)`, `E_{q0}[Rbar_S] = 1`, and

```
q_T/q_S - 1 = (1 - Rbar_S) / ((2L+1)·Rbar_S),
chi2(q_T||q_S) = E_{q0}[(1-Rbar_S)^2 / ((2L+1)^2 · Rbar_S)].
```

**Lemma 3.2 (variance and minimum; proved here).**
`Var_{q0}(Rbar_S) <= 2495625/(2L)` and
`Rbar_S >= (L-2)/(114L) >= 1/115` for `L >= 400`.

*Proof.* `Sum_S` is a sum of `2L` terms, each a product of at most
3 independent factors `r^a_i` at distinct positions, so each term
has second moment `<= 55^3 = 166375` (block A) and variance at
most that. Two terms at disjoint position sets are independent
under `q0`. Counting incidences from Lemma 3.1: position `0` lies
in `s_0,u_0,p3,p4`; position `1` in `s_1,u_1,u_0,p3`; a generic
position `2 <= i <= L-3` in `s_i,u_i,u_{i-1},u_{i-2}`; position
`L-2` in `u_{L-4},u_{L-3},p2,p4`; position `L-1` in
`u_{L-3},p1,p2,p3`. So each position lies in at most 5 terms, each
term (at most 3 positions) overlaps at most 15 terms, and the
number of ordered overlapping pairs (including diagonal) is at
most `30L` (block D recomputes the incidence count at `L = 400`).
By Cauchy–Schwarz `|Cov| <= 166375` on overlapping pairs and
`0` otherwise, so
`Var(Sum_S) <= 30L·166375 = 4991250·L` and
`Var(Rbar_S) = Var(Sum_S)/(4L^2) <= 2495625/(2L)`.
For the minimum, every term is positive and each `s_t >= 1/57`
(values `57,1,1/57`), so
`Sum_S >= sum_{t=0}^{L-3} s_t >= (L-2)/57` and
`Rbar_S >= (L-2)/(114L)`. The bound `114L/(L-2) = 114(1+2/(L-2))`
is decreasing in `L`, maximal at `L = 400` with value
`45600/398 <= 115` (since `45600 <= 115·398 = 45770`, block D).
`[]`

**Theorem 3.4 (counterexample bound; proved here).** For every
`L >= 400`, with `S = F_L`, `T = T_L` as above,

```
C(q_S,q_T) <= 143498438 / (L·(2L+1)^2),
C(q_S,q_T)·(2L+1)^2 <= 143498438 / L.
```

In particular `C(q_S,q_T)·h_T^2 -> 0` along the family, so no
absolute `c_D > 0` satisfies `C >= c_D/h_T^2` for all
`S,T ∈ C_506` / all `L >= 400`: general `(LOW-D)` is **false**.

*Proof.* `C(q_S,q_T) = C(q_T,q_S) <= KL(q_T||q_S)
<= chi2(q_T||q_S)` (Sec. 1), and by
Lemma 3.2,
`chi2 <= (115/(2L+1)^2)·Var(Rbar_S)
<= 115·2495625 / (2L(2L+1)^2) <= 143498438/(L(2L+1)^2)`
(the last step rounds `115·2495625/2 = 143498437.5` up; block D).
`[]`

Remarks. (i) The quantisation step of the lcm bound is attained
for this pair in the letter marginal: the `G`-frequency difference
is `1/(2L(2L+1)) = 1/lcm` (closure Sec. 4.3), yet the full-law
Chernoff separation is `O(1/(Lh^2))`, a factor `L` above the lcm
lower bound `49/(450L^2h^2)` and a factor `L` below the `(LOW-D)`
target `c/h^2`. (ii) The constants `143498438` (upper) and
`49/43200` (lower, Theorem 4.4) are crude; only the order in `L`
is claimed sharp. (iii) At each fixed `L` the class in `R2` is
finite, so some `c_D(L) > 0` trivially exists; the refutation is
of uniformity in `L` (equivalently in `h_S/gcd = 2L`).

## 4. `F_L` mismatch rivals: the improved `1/(Lh^2)` lower bound

Let `L >= 400`, `S = F_L`, `T ∈ C_506` with `h = |T|`, `T` not a
rotation of `S`, and suppose `T`'s letter frequencies differ from
`F_L`'s. Write `delta_a = freq_a(S) - freq_a(T)`,
`d = max_a |delta_a|`, `g = gcd(2L,h)`. Each nonzero `delta_a` is a
multiple of `1/lcm(2L,h) = g/(2Lh)` (numerator divisible by `g`),
the signed deltas sum to 0, so at least two are nonzero and
`sum_a |delta_a| >= g/(Lh)`, whence `d >= g/(4Lh) >= 1/(4Lh)`.

**Lemma 4.1 (Bernstein mgfs; standard, proved here).** If `Z` is
centred with `|Z| <= B0` and `Var Z <= V0`, then for
`|s| < 3/B0`, `log E exp(sZ) <= V0 s^2/(2(1 - B0|s|/3))`.
*Proof.* `E|Z|^k <= B0^{k-2} V0` for `k >= 2`, so
`log E e^{sZ} <= sum_{k>=2} E|Z|^k |s|^k/k!
<= V0 s^2/2 · sum_{j>=0} (B0|s|)^j/(j+2)!·2` and
`k! >= 2·3^{k-2}` for `k >= 2` (induction; block A checks
`k <= 59`) gives the geometric bound. For a sum of independent
bounded centred terms the variances add. `[]`

**Lemma 4.2 (letter-count Bernstein; proved here).** Let
`f_a = #{i <= L: Y_i = a}` for the maximising letter `a`. Under
both `q_S` and `q_T`,
`log E exp(s(f_a - E f_a)) <= V s^2/(2(1 - L|s|/3))` for
`|s| < 3/L`, with `V <= 3L + L^2 d`, and
`Delta := |E_S f_a - E_T f_a| = L·lambda·d`.

*Proof.* `E_W f_a = L(1/60 + lambda·freq_a(W))`, giving `Delta`.
Condition on the start `X = x`: the summands are independent
Bernoulli, conditional variance sum `<= L/4`, conditional mean
`mu(x) = L/60 + lambda·N_a(x)` with `N_a(x)` the `#a` in the clean
window. Lemma 4.1 applied conditionally (bound 1) and to the
bounded variable `mu(X)` (range `<= lambda·L <= L`), then combined
with the common Bernstein denominator at `B = L`, gives the claim
with `V = L/4 + Var(mu)`.
Bounds on `Var(N_a(X))`: under `S`, every window contains at most
4 non-`A` letters (the whole word has 4), so for `a = A`,
`Var(N_A) = Var(N_nonA) <= E[N_nonA^2] <= 16`, and for
`a ∈ {C,G,T}`, `N_a ∈ [0,2]`, so `Var(N_a) <= 1` by
`Var(Z) <= (range)^2/4`. Hence `Var(mu_S) <= 16` and
`V_S <= L/4 + 16 <= L` for `L >= 400`.
Under `T`: for `a != A`,
`Var(N_a) <= E[N_a^2] <= L·E[N_a] = L^2·freq_a(T)
<= L^2(freq_a(S) + d) <= L + L^2 d`
(using `freq_C(S) = 1/L`, `freq_G(S) = freq_T(S) = 1/(2L)`);
for `a = A`, `Var(N_A) = Var(N_nonA) <= L·E[N_nonA]
= L^2(1 - freq_A(T)) <= L^2(2/L + d) = 2L + L^2 d`.
Hence `Var(mu_T) <= lambda^2(2L + L^2 d)` and
`V_T <= L/4 + 2L + L^2 d <= 3L + L^2 d`. `[]`

**Lemma 4.3 (Chernoff from Bernstein; proved here).** If a
statistic `f` satisfies Lemma 4.2's bound under both laws, then
`C(q_S,q_T) >= (1/8)·Delta^2/(V + L·Delta)`.

*Proof.* Data processing (`C(fine) >= C(coarse)`, Holder direction
of the closure note) reduces to the laws of `f`. Assume
`E_S f - E_T f = Delta > 0`. For `t >= 0`, Cauchy–Schwarz on
`sqrt(P_k Q_k) = [P_k e^{-t(k-E_S)}]^{1/2}
[Q_k e^{t(k-E_T)}]^{1/2} e^{-t·Delta/2}` gives
`-log BC_{1/2} >= t·Delta/2 - V t^2/(2(1 - Lt/3))`.
Restrict to `t <= 1/(2L)`: the subtracted term is at most
`(3/10)V t^2`. Optimising: at `t0 = 5·Delta/(6V)` (if
`t0 <= 1/(2L)`) the value is `5Delta^2/(24V)`; otherwise at
`t = 1/(2L)` it exceeds `Delta/(8L)`. Both are at least
`(1/8)Delta^2/(V + L·Delta)` (block F constants). `[]`

**Theorem 4.4 (`F_L` mismatch, improved; proved here).** In the
setting above,
`C(q_{F_L},q_T) >= 49/(43200·L·h^2)`.
Combined with the closure bound, in all letter-mismatch cases

```
C >= (49/h^2)·max{ g^2/(450 L^2), 1/(43200 L) }.
```

*Proof.* Lemma 4.3 with `V <= 3L + L^2 d`, `B = L`,
`Delta = lambda·L·d`, so `V + B·Delta <= 3L + 2L^2 d`.
Case `2L^2 d <= 3L`: `C >= (1/8)lambda^2 L d^2/6
>= lambda^2 g^2/(768 L h^2) >= 49/(43200 L h^2)`
(using `d >= g/(4Lh)` and `lambda^2/768 = 49/43200`, block F).
Case `2L^2 d > 3L`: `C >= (1/8)lambda^2 d/4 > 3lambda^2/(64L)
>= 49/(43200 L h^2)` (since `h >= 1`). The combined display
adjoins the closure bound `49g^2/(450L^2h^2)`. `[]`

Sharpness: for the pair of Theorem 3.4 (`g = 1`), Theorem 4.4
gives `C >= 49/(43200 Lh^2)` and Theorem 3.4 gives
`C <= 143498438/(Lh^2)`: the `L` factor is therefore **necessary**
in the worst case over mismatch rivals, for the full read law and
a fortiori for the letter/lag/trinucleotide statistics of
Lemma 5.4 in the next note (whose `1/(1000L^2h^2)` is improved by
Theorem 4.4 at `g = 1` by the factor `L/96` up to the displayed
constants). The first-marginal quantum obstruction of the closure
note (attained at `g = 1`) is thereby superseded: the loss is not
only an artefact of the first-marginal method, it is attained by
an actual `C_506` pair. Letter-matching rivals are unaffected
(`2L | h`, uniform `2lambda^4/h^2`, closure Sec. 4.2).

What is *not* proved: the exact worst-case order over all
unequal-length pairs as a function of `(L,h_S,h_T,gcd)` (the lcm
lower bound `98/(225lcm^2)` may be loose by a factor `L` in
general, as the family shows it is loose there); and any uniform
bound for arbitrary (non-`F_L`) truths beyond the lcm bound.

## 5. Consequences for enumeration ML and for `X8'`

**Enumeration ML.** The implication "`(LOW-D)` ⟹ `(LOW-ML'-STAT)`"
(next note Theorem 5.2, union bound over `C_506(Bcap_G)`) remains
a correct conditional statement, but its hypothesis is false by
Theorem 3.4, so it discharges nothing unconditionally. This does
**not** refute enumeration ML: the union bound is lossy when only
few rivals are at minimal separation. Quantitatively, for the
`F_L` home class at competitive scale `n ≍ C·B^4u/L` with
`B ≍ 2L`, Theorem 4.4 gives per-pair exponent
`n·C ≳ n/(Lh^2) ≍ Theta(u)` against the closest (mismatch)
rivals, while the union over the capped class costs
`Bcap·ln 4 ≍ Theta(L)`; so no union-bound proof of
`(LOW-ML'-STAT)` for `F_L` exists at that scale from per-pair
bounds alone, and whether ML itself succeeds there (e.g. because
the near rivals such as `T_L` are few and structured) is **open**.
For general `R2_open'` the same conclusion holds a fortiori.
The `(C1)` route is unaffected: `(LOW-D-C1)` is proved (closure
Theorem 3.3, equal lengths), and fixed-length enumeration ML at
the `LenCert` length is statistically unconditional modulo the
audited imports (with the audit's explicit constant remark,
closure audit Sec. 5: the `4^h` union uses Theorem 3.1 for all
length-`h` rivals), at superlinear work `O(4^h n h L)`. P3 for
`F_L` remains an `O(nL)` decoder with no certificate; Theorem 4.4
improves the per-pair exponent available to a sparse-payload tag
from `Theta(u/L)` to `Theta(u)` at `B = h = 2L+1`, still far from
the `Theta(B)` union cost, so the closure note's blocker (d) for
that tag stands in substance. No `O(nL)` promise-certified branch
for `R2_open'` is constructed here, and none is refuted.

**`X8'`.** Status at audited scopes (closure Sec. 7 as updated by
the retune, Sec. 6 below): the `L < 400` slice is discharged by
`SHORT`; at `L >= 400` the tier class `H'` is discharged by tag 5
as retuned. The residual

```
R2_open' = {400<=L<410, dmin<8L/25-1} ⊔ {410<=L<4000, dmin<29L/100-1}
           ⊔ {L>=4000, dmin<13L/50-1}
```

is not discharged; it contains `F_L`, `T_L` (both `dmin <= 2`)
and the low-separation `(C1)` family. Theorem 3.4 shows this
residual contains pairs with separation `Theta(1/(Lh^2))`, so
`X8'` cannot be completed by adding a uniform `(LOW-D)`
enumeration-ML branch there; any completion must exploit
structure (few near rivals, direct sparse decoding, or a
certificate beyond per-pair Chernoff separation). Full `X8'`
and milestone 2 remain **open**; no lower bound against arbitrary
`O(nL)` algorithms is proved or claimed.

## 6. Tag 5 at tier B from `L = 410` (already integrated)

The optional packet item is already done on this tip and is not
repeated here. The retune note
([r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md),
merged PR #587) keeps the `R2-D` slot tag 5 with certificate
`(5,g,c,payload)`, deriving the tier from the input `L` in both
producer and `check_5`:

| Tier | `L` range | `a` (`Bcap` coeff.) | `b` (`m'L >=`) | Sep test |
|---|---|---|---|---|
| A | `400 <= L < 410` | `30000` | `6000` | `25d >= 8L-25` |
| B | `410 <= L < 4000` | `10^8` | `400000` | `100d >= 29L-100` |
| C | `L >= 4000` | `10^8` | `400000` | `50d >= 13L-50` |

Bookkeeping (retune note, checked in verifier block G):
`(P-complete)` on the enlarged home class `H'` and `(P-sound)`
for every truth transfer from the final note's Theorem 3.4
(audited) through the shared-verifier transfer; `C_0 = 10^13`,
`c_q = 1.4·10^13` are unchanged (`C_0·c_B/10^8 = 40/21 >= 1`);
the `G = 10^9` dispatch envelope is still met (tier-B coefficient
`10^8` already occurs in tiers B/C of the old table); the final
composition constant remains `2^4149`; the newly covered band is
`{410 <= L < 1000, (29/100)L - 1 <= dmin < (8/25)L - 1}` inside
`R2`, witnessed there by an explicit `C_506` word at `L = 410`.
The residual `R2_open'` above is the retune note's remaining set.
This packet adds no tag and changes no constant.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_low_distance_unequal.py`
(172 exact checks, ~0.1 s) checks, with exact `int`/`Fraction`
arithmetic:

* **A** `q0` ratio moments (`E r = 1`, `E r^2 = 46327/855 <= 55`),
  the Bernstein factorial bound (`k <= 59`), and the
  Chernoff-optimisation constants (`5/24 >= 1/8`,
  `(1/8)lambda^2/96 = 49/43200`).
* **B/C** at `L = 27, 50, 400`: word lengths and letter counts;
  unique `G`; `(L-1)`-mer distinctness (`S`: all distinct;
  `T`: exactly `A^{L-1}` twice); de Bruijn in/out-degrees
  (including loop deletion for `T`; loop counts 0 resp. 1);
  window-signature identity `T = S + pure` and the explicit
  `Sum_S` formula of Lemma 3.1.
* **D** the variance constants: term count `2L`, per-position
  incidence `<= 5`, ordered overlapping pairs `<= 30L` (brute
  count at `L = 400`), `30·166375 = 4991250`, the minimum-bound
  `1/115`, and the chi-square constant
  `115·4991250/4 <= 143498438`.
* **E** `R2` membership: the exact big-integer inequality at
  `L = 400`, the induction factor `(3307/3136)(801/803)^2 > 1`,
  monotonicity of `(2L+1)/(2L+3)`, `gcd(800,801) = 1`, letter
  frequencies and the `4/(Lh)` L1 difference for the pair.
* **F** Theorem 4.4 arithmetic: variance coefficient forms,
  case constants (`3/64`, minimum `49/43200`), and the
  comparison `450/43200 = 1/96` with the closure bound.
* **G** tag-5 retune bookkeeping (`40/21`, `125·c_q < 2^4148`,
  tier order).

Finite checks are evidence for the finite instances and endpoint
inequalities; universal statements (`L >= 400`, all rivals) are
the arguments in the text.

## 8. What remains (honest list)

1. Exact worst-case separation order over all unequal-length
   pairs in `R2` as a function of `(L, h_S, h_T, gcd)`: the lcm
   bound is proved, uniform `c/h_T^2` is refuted, and the
   `F_L`-mismatch order `Theta(1/(Lh^2))` is pinned up to
   constants; a general interpolation (e.g. in `L`, `lcm`) is open.
2. `(LOW-ML'-STAT)` itself for `F_L` / `R2_open'`: ML may succeed
   despite the failure of the uniform per-pair bound (few near
   rivals); neither a proof nor an ML counterexample is given.
3. `(LOW-ML'-ALG)`: an `O(nL)` `(P-sound)` certificate for the P3
   `F_L` decoder or another decoder on `R2_open'`, or a hardness
   result; a sub-exponential `(C1)`-word decoder.
4. Full `X8'` and milestone 2 (Sec. 5), including the
   `X7'`/`X9'`/`X10'` residuals unchanged from the long-read note.

Failed approaches recorded here, not evidence: removing the
`L^2` factor by a first-marginal/letter-quantisation argument
(quantum `1/lcm` attained, closure Sec. 4.3 — and now shown
lossy for the full law by Theorem 3.4); the range-based mgf bound
`A = O(L^2)` of Lemma 5.4 (replaced by the variance-aware
Bernstein bound of Lemma 4.2); trinucleotide-count statistics
for the run-insert pair (background mean `Theta(L/60^3)` at
large `L` gives only `Theta(1/(Lh^2))`, matching the upper
bound — no statistic of that form beats it); power scaling of
the residual note's 480/488 pair (imprimitive, closure Sec. 2.3).

## Ledger

* **Question.** (1) Unequal-length `(LOW-D)`: a proved bound with
  explicit `h`/`h_S-gcd` power, or a `C_506` counterexample family
  with `C·h_T^2 -> 0`. (2) `F_L` mismatch at `g = 1`: remove the
  `L^2` loss or prove it necessary. (3) Consequences for
  enumeration ML and `X8'`. (4) Optionally wire `H'` into tag 5.
* **Result.** (1) **Counterexample**: `F_L` vs run-insert `T_L`,
  both in `C_506 ∩ R2` for all `L >= 400`, `gcd = 1`,
  `C <= 143498438/(Lh_T^2)` (Thm 3.4), refuting uniform
  `(LOW-D)`; lcm and bounded-ratio bounds stand. (2) **Improved
  lower bound** `C >= 49/(43200Lh^2)` for all `F_L`
  letter-mismatch rivals (Thm 4.4), and the remaining `L` is
  **necessary** (same family, full-law upper bound). (3)
  Enumeration ML via `(LOW-D)` vacuous; ML itself open; `(C1)`
  route unaffected; `X8'` open with `R2_open'` unchanged.
  (4) Tag-5 retune already integrated (PR #587); recorded, not
  duplicated.
* **Epistemic class.** Proved analytic results here (Lemmas 2.1,
  3.1, 3.2, 4.1–4.3; Theorems 3.4, 4.4) conditional on audited
  imports at their scopes (support lemma via the closure
  Theorem 3.1 for the letter-matching recap, tier branches,
  Definition P/V, `LenCert`, P3); exact finite computations
  (verifier, 172 checks); explicit open statements. No Lean, no
  general lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`;
  `C_506` as defined in composition3 (singleton fibre over all
  circular words); Definition P/V and shared `VERIFY_u`
  (audited, tags 0–10 with the retuned tag 5); `X5(2)`
  `c_B = 1/52500`, `X2'(c)`; `LenCert` at `L >= 2^40`; P3 at
  fixed `Q` (source fact).
* **Evidence.** Proofs in Secs. 2–6;
  `verify_506_r2_low_distance_unequal.py` (172 exact checks);
  the closure/final/residual/next notes and audits, the
  shared-verify and long-read notes with audits, and the
  tier-B retune note, at the commits cited in the header.
* **Failed approaches.** As listed at the end of Sec. 8.
* **Recommended next packet.** (i) Independent audit of Secs. 2–4
  (window enumeration, de Bruijn loop argument, Bernstein
  constants). (ii) Worst-case separation order for general
  unequal pairs in `R2` (interpolation between `1/lcm^2` and
  `1/(Lh^2)` regimes). (iii) Enumeration ML for `F_L` exploiting
  few near rivals, or an ML counterexample at competitive scale.
  (iv) `(LOW-ML'-ALG)`: `(P-sound)` certificate for P3 or a
  hardness result on `R2_open'`.
* **Branch and commit.** `research/506-s49-lowdun-20261212`,
  based on `origin/optimal-noisy` at `d930849`; verifier
  committed first (signed), this note committed on the branch
  (signed). Not merged.
