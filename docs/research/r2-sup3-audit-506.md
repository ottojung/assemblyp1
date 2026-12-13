# Independent audit of the multiplicity support-recovery note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit.** Session 50, 2026-12-12, branch
`research/506-s50-s3audit-20261212`, based on `origin/optimal-noisy` at
`f8a7080`. I wrote neither the audited note nor its verifier. Audited
objects: `docs/research/r2-sup3-506.md` and
`docs/research/verify_506_r2_sup3.py` on
`origin/research/506-s50-sup3-20261212` at `e1c0bff`, whose base is
`origin/optimal-noisy` at `f45620d`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.**

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >=
L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Companion verifier:
[`verify_506_r2_sup3_audit.py`](verify_506_r2_sup3_audit.py) (standard
library only; exact `int`/`Fraction` arithmetic; rigorous rational
logarithm bounds from the `atanh` series; no floating point in any
assertion; no randomness; 78338 exact checks). It does not import the
shipped verifier.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every import inside its audited scope, especially the sup2 lemmas in their repaired form, and `(DET)`, `(MAR)`, `(I)` | **PASS with repair.** The definitions, `Clust`, `X5(2)`, the log bounds and wspec Lemmas 3.1/3.3 are imported at their audited scopes. The `B > L` side condition of `X5(2)` is not stated (it is automatic on `R2`). The sup2 status "UNAUDITED" was true at the audited base but is stale on current `origin/optimal-noisy`, and the re-derivations do not reflect the repaired sup2: the membership label is missing, the unit-multiplicity window-count upper bound is carried over to `m_w > 1`, and the shipped verifier keeps the pre-repair `1681/270` coefficient. |
| 2 | Theorem 7.1: clustering with multiplicities, exact tails at `epsilon = 1/20`, `C_0 = 1575000000`, `O(nL)` | **FAIL (repairable).** Lemma 4.1(3)'s upper bound `J_w <= 2m/h` is false for `m_w > 1` (exact binomial counterexample). Lemma 4.3's `m >= 2500 B^3/L` ignores the cap `m <= 60 L Kguard` and is false for `B > B_cap(L)`. The guard `m < 60 L Bcap` can ABSTAIN while `(DET)` and `(MAR)` both hold (exact instance), so Theorem 7.1's output claim is false. No fixed `C_0` makes `(DET)` hold on the whole subclass. The channel constants, the `8L/25 - 1` threshold and the majority arithmetic are correct. |
| 3 | Lemma 6.4, Lemma 6.5, Theorem 7.2 under `(I)`; exact `(I)` at the stated points and its boundary | **Lemma 6.5 PASS. Lemma 6.4 PASS with repair. FAIL for the `(I)` evaluation.** The table evaluates `(I)` at `m = 2500 B^3/L`, but the procedure caps `m` at `60 L Kguard`. With the actual `m`, every "holds" row reverses: e.g. `(L,h,B) = (1000,1200,10^12)`, `|G| = h`, pair, holds uncapped and fails capped. The packet's point `(10^3,10^3,10^12)` has `h = L`, not in `R2`, and fails capped. The exact boundary is the interval `[B*, B_hold]` of Sec. 4.4; the first certified holding region I find is at `L = 4000`, not at the stated points. |
| 4 | Membership of the subclass in `R2_open` versus `H_gamma3`, length- and `B`-blindness, abstention or silent mis-decoding off the subclass | **PASS with repair.** The note is `h`- and `B`-blind. The part with a component of size `>= 2` lies in `R2_open`; the all-singleton part lies in `H_gamma3`, not `R2_open`. The note is silent on this and inherits sup2's ambiguity. The guarantee is completeness on the subclass only: there is no off-promise soundness, and the ABSTAIN guards are not certificates. |
| 5 | The Sec. 9.4 diagnosis and the radius-3 count | **PASS with repair.** `N_ball = 286563001` is exact. The promise scale is `nL >= 30000 L^4 u`, not `L^3` (a factor `L`); at `L = 400`, `u = 3` it is `2.304 * 10^15`, not `5.76 * 10^12`. Sec. 9.4 has an algebra slip (`sqrt(L/(30000u))` should be `sqrt(L/(30000Bu))`); the corrected bound is always `< 1`, so the conclusion survives. The claim that assigning all reads is the only remaining obstruction ignores the proportion term. |
| 6 | Every status label; finite checks evidence only; reproduce the shipped verifier | **PASS with repair.** The shipped verifier reproduces exactly: `OK: 27161 exact checks passed (r2-sup3-506)`. Status repairs: "unconditional" Theorem 7.1 is conditional on `(DET)`, `(MAR)` and the guards; `(400,400,400)` is not an admissible `R2` point; the `(I)` boundary is not exact without the `m` cap; "increasing the absolute constant repairs `(DET)`" is false uniformly in `L`; sup2 is now audited on `origin/optimal-noisy`. Verifier repairs: Block B's Lemma 4.3 constant test is the wrong inequality; Block D keeps the pre-repair `1681/270`; Block E does not exhaust the triple partitions as Lemma 6.3 says. |

Headline: **the support-recovery logic of Lemma 5.2 survives this audit,
but the multiplicity adaptation of the clustering count, the scale
lemma, and the exact `(I)` boundary do not.** The decisive exact
counterexample is that at `(L,h,B,|G|) = (1000,1200,10^12,1200)` the
pair inequality `(I)` is certified to hold with `m = 2500 B^3/L` and
certified to fail with the procedure's actual `m = 60 L Kguard`
(Block D of my verifier).

## 1. Method

I read on `origin/optimal-noisy` (at `f8a7080`): the scope lock,
[r2-open-wspec-506.md](r2-open-wspec-506.md) Sec. 1.1 and Lemmas
3.1/3.3, [r2-open-wlist-506.md](r2-open-wlist-506.md) Lemma 5.1,
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 2.1 and
the `H_gamma3` tiers of Sec. 3.1,
[r2-gamma-band-506.md](r2-gamma-band-506.md) Secs. 1-2.1,
[composition3-promise-506.md](composition3-promise-506.md) `X5`, the
repaired [r2-sup2-506.md](r2-sup2-506.md) and its audit
[r2-sup2-audit-506.md](r2-sup2-audit-506.md), and on its branch the
audited sup3 note and verifier. I re-derived every analytic claim from
the definitions and wrote my own verifier: channel constants,
three-point factors, the scale and cap, the guard, `(DET)`, `(MAR)`,
the exact `(I)` boundary with and without the cap, finite combinatorics,
Lemma 6.5 by brute force, the Sec. 9.4 algebra, the promise scale, the
runtime summation and the membership arithmetic. I ran the shipped
verifier separately. No verdict rests on agreement between agents.

## 2. Item 1: imports at audited scope

* **Definitions** `C_506`, `R2`, `K`, `V`, `q_S`, `N*`, `R2_open`,
  `W_band`, `H_gamma3` (wspec Sec. 1.1; low-distance-next Secs. 3.4-3.5;
  audited). The note's Sec. 1.1 matches them. `H_gamma3` is
  `{S in R2 : dmin >= 8L/25-1}` for `400 <= L < 1000`,
  `dmin >= 29L/100-1` for `1000 <= L < 4000`, and
  `dmin >= 13L/50-1` for `L >= 4000`; `R2_open = R2 \ H_gamma3`.
  **PASS.**
* **`Clust_gamma` algorithm, work, ceiling** (gamma-band Sec. 2.1;
  low-distance-next Sec. 2.1; audited): `k_L = ceil(L/4)`,
  `U = floor((n_b L/192)^{1/4})`, `m = min(floor(n_b/U), 60L Kguard)`,
  pruning counter `< 3L`, least-minimiser assignment. **PASS.**
* **`X5(2)`** (composition3 `X5` item 2; audited):
  `N*(B,L,2^-u) >= c_B B^4 u/L`, `c_B = 1/52500`, stated for `B > L`.
  The note applies it without the side condition. On `R2`,
  `B >= h >= 6L/5 > L`, so it is automatic; the note should say so.
  **PASS with repair.**
* **Log bounds** `e in [27/10, 28/10]`, `ln 2 in [2/3, 7/10]`
  (gamma-band Sec. 1; audited). Used only in those brackets. **PASS.**
* **wspec Lemma 3.1** (`gcd{m_w} = 1`) and **Lemma 3.3**
  (minimal-multiple rule) (audited). Lemma 3.1 is used in Lemma 6.5;
  Lemma 3.3 is the `n`-scaled form of Lemma 6.5. **PASS.**
* **wlist Lemma 5.1** is imported in the definitions but not used in the
  proof. Fine.
* **Sup2 note.** The note imports it as **UNAUDITED**, which was true at
  `f45620d` (sup2 was not yet merged there) but is stale on current
  `origin/optimal-noisy`: sup2 is merged, audited and repaired. Its
  statements are re-derived rather than imported, which is the right
  stance; but the re-derivations must then be compared with the repaired
  form. Three differences:
  * the membership repair R4 (paired part in `R2_open`, all-singleton
    part in `H_gamma3`) is absent from sup3;
  * Lemma 4.1(3)'s `J_w <= 2m/h` is the unit-multiplicity statement and
    is false here (Sec. 3.1 below);
  * the shipped verifier Block D keeps the pre-repair coefficient
    `1681/270`; the repaired sup2 uses `961/750` (and labels the old one
    as context). Sup3 has no repaired counterpart.
  The note's claim that sup2 Lemma R uses `1/(8hBcap)` is correct, and
  Lemma 6.5's sharpening to `1/(2hBcap)` is correct.

## 3. Item 2: Theorem 7.1

### 3.1 Lemma 4.1(3): the window-count upper bound

Lemma 4.1(3) states `30L <= J_w <= 2m/h` for every window, and its proof
says `J_w ~ Bin(m, m_w/h)`, mean `m m_w/h <= m`, "the audited two-sided
concentration gives `J_w <= 2m/h`". The concentration around the mean
gives `J_w <= 2 m m_w/h`, not `2m/h`; the two agree only at `m_w = 1`.
For `m_w = 3`, a Chernoff lower tail gives
`P[J_w <= 2m/h] = P[Bin(m,3/h) <= (2/3) mu] <= exp(-mu/18) = exp(-m/(6h))`,
so `P[J_w > 2m/h] >= 1 - exp(-m/(6h))`, not `<= exp(-m/(3h))`.
Exact finite illustration (my Block B): `Bin(60,3/10)` exceeds `12`
with probability `> 1/2`, while the claimed bound is `exp(-2) < 1/4`.
The statement is false, and Remark 4.2's "no step uses `m_w = 1`" is
false at this step. It is not used downstream in sup3, so the repair is
local: replace the bound by `J_w <= 2m m_w/h` with tail
`exp(-m m_w/(3h))`, or delete the upper bound.

### 3.2 The `R_j` geometric sum

The proof sums `exp(-j/3)` over `j >= L` and writes `<= 3h exp(-L/3)`.
The geometric factor is `1/(1-e^{-1/3}) >= 25/7 > 3` (using the audited
`e >= 27/10`), so the correct bound is `(25/7) h exp(-L/3)`. The endpoint
check `30000 H <= 2^{L/3}` certifies `h exp(-L/3) <= 1/30000`, which does
not imply the needed `1/35715`; the check should be `35715 H <= 2^{L/3}`
(or `40000 H`, or a direct evaluation). At `L = 400` there is enormous
room, so this is a repair, not a break.

### 3.3 Lemma 4.3 and the cap on `m`

Lemma 4.3 proves `m = floor(n_b/U) >= 2500 B^3/L`, but the procedure has
`m = min(floor(n_b/U), 60L Kguard)`. Put
`B_cap(L) = floor((0.024 L^2 Kguard(L))^{1/3})`, the largest `B` with
`2500 B^3/L <= 60 L Kguard`. At any `n >= C_0 N*` the note's own chain
gives `floor(n_b/U) >= 2500 B^3/L`; if `B > B_cap` then
`m = 60 L Kguard < 2500 B^3/L`, so Lemma 4.3 is false. Exact:
`B_cap(400) = 4651`, `B_cap(1000) = 2977170`,
`B_cap(4000) = 13093733799625726324`. Example `L = 1000`, `B = 10^12`:
`2500 B^3/L = 2.5 * 10^36` while `60 L Kguard = 65970697666620000000`
(6.597 * 10^19). Repair:
`m >= min(2500 B^3/L, 60 L Kguard)`.

### 3.4 The guard: Theorem 7.1's output claim is false

Step 2 ABSTAINs if `m < 60 L Bcap`. Take `L = 400`, `u = 3`,
`Bcap = 3 * 10^7`, `n = 30000 Bcap^4 u/L = 1.8225 * 10^32`, and any
`S` in the class with `h = B = 800` (e.g. the audited two-close-start
family of sup2 Lemma 6.1, whose components are pairs with `|G| = 2`).
Then `U = 98705550`, `floor(n_b/U) = 461600183576303460139779`, and
`m = 60 L Kguard = 629155200000 < 60 L Bcap = 720000000000`, so the
procedure ABSTAINs. Yet, for `h = 800`, `|G| = 2`,
`J = m|G|/(2h)` gives `J/h^2 = 1228.8 >= 2 ln(8 L Bcap/eps)` and
`26 J/h^2 = 31948.8 >= L + ln(64^3)`: both `(DET)` and `(MAR)` hold.
So the theorem's "outputs `Ahat = A_S`" is false under its own
hypotheses. Repair: replace `Bcap` by `min(Bcap, Kguard)` in the
procedure (valid since `h < K <= Kguard`), or impose an upper bound on
`n`. This is independent of `C_0`.

Separately, step 6 can ABSTAIN when `H_acc` is empty, and this is not
excluded by `(DET)`, `(MAR)`: at `L = 400`, `h = 800`, `Bcap = 2*10^7`,
`|G| = 2`, the error `e_w = 1/Bcap - 1/(2Bcap^2)` (below the Lemma 6.4
bound) makes every `h' < Bcap` have distance at least `1/(2Bcap)` and
`h' = Bcap` exactly `1/(2Bcap)`, so `H_acc` is empty. Theorem 7.1 must
therefore stop before step 6 or assume `(I)`.

### 3.5 No fixed `C_0` repairs `(DET)` on the subclass

At `L = 400`, `h = B = 800`, `|G| = 2`, `m = 2500 B^3/L`, the left side
of `(DET)` is `J/h^2 = 6.25` while the right side is `2 ln(2.56*10^9) >
43`. At `L = 400`, `h = B = 10^7`, `|G| = h`, `m = 60 L Kguard`, the left
side is `J/h^2 = 0.003145` while the right side exceeds `62`. And no
constant helps uniformly: take `h = floor(K/2)`, so `B >= h` and
`Bcap >= B >= h`; then
`J/h^2 <= m/h^2 <= 60 L Kguard / h^2 = O(2^{L/25}/V^L) -> 0`,
while `2 ln(8 L Bcap/eps) >= 2 ln(4 L K) = Omega(L) -> infinity`.
The same bound kills `(MAR)`: `26 J/h^2 -> 0 < L`. Hence the note's
"increasing the absolute constant repairs this" is false in the uniform
sense; the theorem only covers the sub-subclass where the inequalities happen to hold.

There is a second `(MAR)` issue. Lemma 5.2 says the inequality
`J (14/(15h))^2/30 >= ln(8 L Bcap/eps)` is "already `(DET)`". It is
not: `(DET)` gives `J/h^2 >= 2 ln`, while this needs
`J/h^2 >= (225/196)*30 ln = 34.4 ln`. The intended present-class margin
is `(14/15)/h - t/2 >= 41/(60h)` (using `t <= 1/(2h)`), whose Bernstein
exponent `14 J/h^2` is implied by `(DET)`. The displayed constant is
simply too weak. Repair: use the `41/60` gap. The likelihood
separation itself is a sketch: the expected deficit
`J (1/h)^2 (3/2)` is correct, but the fluctuation term is not derived;
`(MAR)` is only a claimed sufficient inequality.

### 3.6 Correct parts

The channel constants at `epsilon = 1/20` are exact: row sums,
`p_eq(a,a) = 271/300`, `p_eq(a,b) = 29/900`,
`p_neq(a,b)-p_neq(a,a) = 196/225`, the `r = 3` moments `179/150` and
`1321/450`, `Ue = 209069209/164025000`, `Ud = 171951371/492075000`,
`F2 = 3473783051/492075000`, `Ud^2 <= 1/8`, `Ue^25 <= 2^9`, `F2 <= 8`,
and the orientation values `65/72`, `19/600`. The threshold arithmetic
`d0 = ceil(8L/25)-1 = tau` for integer distances is exact, as is
`C_0 = 30000*52500 = 1575000000` and `C_0 c_B = 30000`.

### 3.7 Runtime

The per-block bounds are `O(n_b L)` for clustering and `O(Bcap^2)` for
rounding (since `|A| <= h <= Bcap`, `Bcap^4 <= nL/(30000u)`, hence
`Bcap^2 <= sqrt(nL/(30000u)) <= nL`). The note stops at one block. Over
`nb = u+1 <= 2u` blocks, `(u+1) Bcap^2 <= 2 sqrt(u n L/30000) <= nL`
because `4u <= 30000 n L` (as `u <= n`, `L >= 1`). So the total is
`O(nL)`; the note's proof is incomplete but the claim is repairable by
adding this summation.

## 4. Item 3: Lemma 6.4, Lemma 6.5, Theorem 7.2 and `(I)`

### 4.1 Lemma 6.4 and Lemma 6.5

Lemma 6.4 is correct but conservative. The mass tail uses `ln(4h/eps_C)`
(union over `h` windows although the mass is one parameter) and the
proportion tails use `ln(4hL/eps_A)`, `ln(8hL/eps_A)`. The `J_min`
Chernoff event `P[J_C <= m|G|/(2h)] <= exp(-m|G|/(8h))` is not in the
`2/1000` budget; add it (it is astronomically small). The alternative
`J_min = 30L|C|` uses `|C|` in a role that Lemma 4.1(3) suggests is the
number of distinct windows, while `|G|` elsewhere is total multiplicity;
the two must be named separately.

Lemma 6.5 is correct and sharp. Acceptance needs
`Delta h < 1/(2Bcap)`, rejection uses `gcd(m) = 1` and
`dist(h' m_w/h, Z) >= 1/h`, and `Bcap >= h` closes it. The strictness is
real: at `h = Bcap = 1`, `thetahat = 1/2` gives `H_acc` empty. My Block F
brute-forces it over `h <= 6`, `Bcap in {h,2h}`, gcd-1 multiplicity
vectors and all boundary error signs; it holds throughout, and fails
above the threshold. **PASS.**

### 4.2 Theorem 7.2

Under `(I)`, `H_acc = {h}` and rounding is exact, so `m`, `h = sum m`
and the weights `m/h` are exact. `(I)` also implies the `m` guard:
`t_C < 1/(2hBcap)` gives `m > 2h^2 Bcap^2 ln(4h/eps)`, which is at least
`60 L Bcap` for `L >= 400`. The proof should cite Lemma 5.2 directly
rather than Theorem 7.1, whose output claim is false. **PASS with
repair.**

### 4.3 The `(I)` evaluation ignores the cap on `m`

Sec. 9.2 evaluates `(I)` at `m = 2500 B^3/L`. But Sec. 7.1 caps `m` at
`60 L Kguard`, and Lemma 4.3 is exactly the false statement that the cap
never binds. At `(L,h,B,|G|) = (1000,1200,10^12,1200)`, `k = 1`:
with `m = 2.5*10^36` the inequality is certified to hold; with the
actual `m = 65970697666620000000` it is certified to fail
(my Block D). The same reversal happens at the note's `(400,400,10^9)`
and `(10^3,10^4,10^14)` rows. The packet's point
`(10^3,10^3,10^12)` additionally has `h = L`, which is not in `R2`
(`R2` needs `h >= 6L/5`), and it fails capped as well.

At `|G| = h` the verdicts of the table are as shipped; at smaller `|G|`
they are worse. For example, at `(400,400,10^9)` the pair inequality
holds for `|G| = h` but fails for `|G| = 1`; at `(10^3,10^4,10^14)` the
triple inequality holds for `|G| = h` but fails for `|G| = 1,2`.
Since a component can have total multiplicity `1`, the table must
report the worst `|G|`, not only `|G| = h`.

### 4.4 The exact boundary

For fixed `(L,h,G,k)` and `Bcap = B` (the note's evaluation), put
`A = L ln(4h/eps)/5000`, `C = (15/14)^2 k^2 h L ln(4^k hL/eps)/(2500 G)`,
and
`B* = 4h^2 (sqrt(A)+sqrt(C))^2`
(the threshold of the uncapped inequality, exact by squaring). Put
`B_cap = floor((0.024 L^2 Kguard)^{1/3})`, and at `m = 60 L Kguard`
`B_hold = sqrt(60 L Kguard)/(2h (sqrt(A')+sqrt(C')))` with
`A' = ln(4h/eps)/2`, `C' = (15/14)^2 k^2 h ln(4^k hL/eps)/G`.
Since `m(B) = min(2500B^3/L, 60LKguard)`, `(I)` holds exactly when
`B* <= B_cap` and `B* <= B <= B_hold`. Certified integer values
(my Block D):

```
(L,h,G,k)              B*                 B_cap               B_hold
(400,400,400,1)        5755751            4651                none
(1000,1200,1200,1)     141332557          2977170             none
(4000,4800,4800,1)     10060005652        13093733799625726324  472385054310353015504682
(4000,4800,1,1)        20683803416830     13093733799625726324  10417897021535506788532
(4000,4800,1,3)        204566283617197    13093733799625726324  3312670446964042573644
```

So at `L = 400` and `L = 1000` no `B` satisfies `(I)` at the tested `h`;
at `L = 4000`, `h = 4800`, `Bcap = B`, `(I)` holds for every
`G in {1,2,h}` and both models when `2.05*10^14 <= B <= 3.31*10^21`
(the individual thresholds are in the table). Since `Bcap` is determined
by `n` and can exceed `B`, this interval is the best-case evaluation,
not a uniform-in-`n` guarantee. The note's claim that
`(I)` holds at `(10^3,10^3,10^12)` is false, and its claim that it holds
on "a genuine part of `R2`" survives only at other parameters. The verdicts are
monotone in `B` for fixed `(L,h,G,k)` (a single interval), so "not
monotone in `B` alone" should be read as "not determined by `B` alone".

## 5. Item 4: membership, blindness, abstention

**Membership.** `R2_pair^m` and `R2_tri^m` are defined inside
`C_506 cap R2`. If a component has size `>= 2` and diameter `<= 2`, then
`dmin <= 2`, which is below every `H_gamma3` tier threshold and below the
`W_band` threshold `2L/5 - 1` for `L >= 400`; that part lies in
`R2_open`. If all components are singletons, `dmin >= tau = 8L/25 - 1`;
since `tau` is the tier-A threshold and exceeds the tier-B/C thresholds
(`8/25 > 29/100 > 13/50`; `tau(1000) = 319 > 289`,
`tau(4000) = 1279 > 1039`), that part lies in `H_gamma3`, **not** in
`R2_open`. The note says neither, so it inherits sup2's ambiguity. The
correct label is: the subclass meets `R2_open`; its non-singleton part is
inside `R2_open`; its all-singleton part is in `H_gamma3`; it is not
disjoint from `H_gamma3` and is not a subset of `R2_open`.

**Blindness.** The procedure uses reads and `(n,L,u)`, `Bcap(n,L,u)`,
`Kguard(L)`; it never uses `h` or `B`. `L` is the given read length.
**PASS.**

**Abstention / silent mis-decoding.** The ABSTAIN branches are guards
(undersampled, cap, impossible model, empty `H_acc`, non-coprime or
inconsistent `mhat`); none is a certificate that an output is correct.
Off the subclass there is no soundness guarantee, and silent
mis-decoding is possible (the `F_L` family of sup2 Sec. 7 is the known
mechanism; sup3 does not analyse it). The note should state explicitly
that the guarantee is completeness on the subclass only, with no
off-promise soundness. It does not claim otherwise, but it does not say
it either.

## 6. Item 5: Sec. 9.4 and the radius-3 count

**Sec. 9.4.** The mass-term normalisation has an algebra slip. With
`h = B`, `theta_C = 1/B` and `n = 30000 B^4 u/L`,
`sqrt(theta_C/n) * h B = sqrt(L/(30000 B u))`, not
`sqrt(L/(30000 u))` (the displayed line drops `1/B`). The corrected
expression is always `< 1` for `B >= L >= 1`, so the intended conclusion
is true; the note's expression is not always `< 1` (e.g. `L = 10^6`,
`u = 3` gives `10/3 > 1`). The variance sentence is a Fisher-information
heuristic, not an estimator lower bound; label it. And assigning all
reads does not remove the proportion term: at `h = K`, `|G| = 1`, the
proportion error obeys `t_A >= c/sqrt(L Kguard)` while the rounding
threshold is at most `1/(2K^2)`, so
`t_A / threshold >= c K^2/sqrt(L Kguard) -> infinity`. Sec. 9.4
identifies a real term, but not the only remaining one.

**Radius-3 count.** `N_ball = sum_{j=0}^{3} C(400,j) 3^j = 286563001` is
exact (my Block E), and all `2L` windows of `F_L` are within distance 3
of `A^L` (the four non-`A` positions have circular gaps `1,1,L-2,L`).
The promise scale, however, is
`nL >= C_0 c_B B^4 u >= 30000 L^4 u`, not `30000 L^3 u`: at
`L = 400`, `u = 3` the correct value is `2304000000000000`, and the note
writes `5760000000000`. The conclusion still holds, and in fact for all
`L`: `N_ball <= 10 L^3`, so `N_ball * L <= 10 L^4 <= 30000 L^4 u <= nL`.
The exact ratio at `L = 400`, `u = 3` is `2.304*10^15/286563001`, about
`8.04*10^6`, not `2*10^4`.

## 7. Item 6: status labels, finite checks, shipped verifier

**Shipped verifier reproduced exactly:**
`OK: 27161 exact checks passed (r2-sup3-506)`.

**Status repairs.**

* "Theorem 7.1 (support recovery, unconditional)" is conditional on
  `(DET)`, `(MAR)` and the guards; "unconditional" only means "not
  conditional on `(I)`". It also claims an output that the procedure
  does not always produce.
* `(400,400,400)` is not "the first admissible diagonal point": `R2`
  requires `h >= 6L/5 = 480`. The same applies to the
  `(10^3,10^3,10^12)` row with `h = L`.
* "Increasing the absolute constant repairs `(DET)`" is false uniformly
  in `L` (Sec. 3.5).
* The "exact boundary" of `(I)` is not exact until the `m` cap is
  included (Sec. 4.4).
* sup2 is no longer "UNAUDITED" on `origin/optimal-noisy`; either update
  the label or say explicitly that the note re-derives the `bf712d1`
  version.
* The verdict table's `(i)` says support recovery is proved without the
  `(DET)`/guard qualifiers.

**Finite checks.** Blocks E and F are correctly labelled evidence, except
that Lemma 6.3 says "exhaustiveness over the partitions of a 3-set is
checked in verifier Block E": Block E enumerates triples of binary words
of length 3 and checks rank, which is not exhaustive over `Z4` partition
patterns. My Block E does exhaust `Z4` triples at `L = 3` (49536 valid
triples) and finds a solve with 1-norm at most 2 (so the note's `<= 3`
is safe). Block B's Lemma 4.3 constant check is `16 x >= y` instead of
the needed `x >= 16 y`; the needed inequality happens to be true, but
the check does not certify it. Block D's `1681/270` coefficient is the
pre-repair sup2 constant and certifies nothing here.

## 8. Repairs

* **R1** (Lemma 4.1(3)): replace `J_w <= 2m/h` by `J_w <= 2m m_w/h` with
  tail `exp(-m m_w/(3h))`, or delete the upper bound; fix Remark 4.2.
* **R2** (Lemma 4.3): `m >= min(2500 B^3/L, 60 L Kguard)`; the proof must
  keep the `min`.
* **R3** (Theorem 7.1): cap `Bcap` at `Kguard` in the procedure, or add an
  upper bound on `n`; add the guard counterexample to the boundary
  analysis; make step 6 conditional on `(I)` or move it out of the
  support theorem.
* **R4** (`(DET)`/`(MAR)`): state that no fixed `C_0` makes them hold on
  the whole subclass; delete "increasing the absolute constant repairs
  this"; restrict the theorem to the parameter region where they hold.
* **R5** (`R_j`): geometric factor `25/7`, endpoint `35715 H <= 2^{L/3}`.
* **R6** (`(I)`): evaluate at `m = min(2500B^3/L, 60LKguard)`; replace the
  "holds" rows; report `|G| = 1,2,h` or the worst `|G|`.
* **R7** (`(I)` points): `(400,400,400)`, `(10^3,10^3,10^12)`,
  `(10^4,10^4,10^4)` are outside `R2` (`h = L`); relabel or replace by
  `h = ceil(6L/5)` points.
* **R8** (notation): distinguish total multiplicity `|G|` from the
  number of distinct windows `|C|` (Lemma 6.4's `30L|C|`).
* **R9** (membership): add the sup2 R4 label (paired/triple part in
  `R2_open`; all-singleton part in `H_gamma3`; no disjointness).
* **R10** (off-promise): state "completeness on the subclass; no
  off-promise soundness".
* **R11** (Sec. 9.4): `sqrt(L/(30000Bu))`; label the Fisher sentence;
  do not claim assignment is the only remaining obstruction.
* **R12** (Sec. 10): promise scale `30000 L^4 u`; update the ratio.
* **R13** (status): the labels of Sec. 7 above.
* **R14** (verifier): Block B's constant test; Block D's `1681/270`;
  Block E's partition exhaustiveness.

## 9. What survives

Lemma 5.1's split-set combinatorics (`|U| <= 3`) and the channel constants.
Lemma 5.2's support-recovery skeleton (the likelihood separation is a
sketch, but no counterexample was found; `(MAR)` is sufficient if the
fluctuation bound is supplied). Lemma 6.5 (sharp minimal-multiple
rounding), and Theorem 7.2 as a conditional statement once it cites
Lemma 5.2 rather than Theorem 7.1. The `h`- and `B`-blindness. The
`O(nL)` runtime after the block summation. The exact ball count.
Open unchanged: `(SUP')` on `R2_open`, `(PSOUND)`, `X8'`, milestone 2.

## Ledger

* **Question.** Independently audit the multiplicity support-recovery
  note (#506 milestone 2, exactly `epsilon = 1/20`): imports, Theorem
  7.1's clustering/tails/constant/runtime, Lemmas 6.4/6.5 and Theorem
  7.2 under `(I)` with its exact boundary, `R2_open`/`H_gamma3`
  membership and blindness/abstention, the Sec. 9.4 diagnosis and the
  radius-3 count, status labels and the shipped verifier.
* **Result.** The support-recovery logic survives, but the multiplicity
  adaptation does not: `J_w <= 2m/h` is false for `m_w > 1`; Lemma 4.3
  ignores the `m` cap and is false for `B > B_cap(L)`; the guard can
  ABSTAIN while `(DET)` and `(MAR)` hold; no fixed `C_0` repairs
  `(DET)`/`(MAR)` at `h` near `K`. Because the `(I)` table ignores the
  cap, its "holds" rows reverse: e.g. `(1000,1200,10^12,|G|=1200)` holds
  uncapped and fails capped. The packet's holding point
  `(10^3,10^3,10^12)` is outside `R2` and fails capped. The exact
  boundary is `[B*,B_hold]`, with no `B` at `L = 400,1000` and a
  certified region at `L = 4000`. Membership is unlabelled (all-singleton
  part in `H_gamma3`), the guarantee is completeness only, and Sec. 9.4
  has an algebra slip (the radius-3 count itself is exact). Shipped
  verifier reproduced: `OK: 27161 exact checks passed`.
* **Epistemic class.** Independent audit: analytic re-derivations
  (proved), exact finite computations (evidence where labelled),
  status/import review. No Lean, no milestone completion, no lower bound.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  definitions of the audited note Sec. 1; audited imports at their
  scopes; `u >= 3`; the two-close-start family exists (audited sup2
  Lemma 6.1).
* **Evidence.** Secs. 2-7 above;
  [`verify_506_r2_sup3_audit.py`](verify_506_r2_sup3_audit.py)
  (78338 exact checks); shipped verifier output reproduced.
* **Failed approaches.** Breaking the channel constants or the
  three-point factors (exact enumeration agrees); breaking Lemma 6.5
  (brute force agrees, and the strict hypothesis is sharp); breaking
  `|U| <= 3` (the pair-sum proof is valid); breaking the triple solve
  error bound (exhaustive `Z4` triples at `L = 3` give 1-norm at most 2).
  Successful breaks: the `J_w` upper bound, Lemma 4.3/cap, the guard,
  the `(I)` "holds" rows, and the unlabelled membership/completeness
  status.
* **Recommended next packet.** Apply R1-R14 on the sup3 branch, then
  re-audit: re-derive the multiplicity clustering count, cap `Bcap`,
  recompute the `(I)` boundary with the cap at `|G| = 1,2,h`, and add the
  membership and completeness labels.
* **Branch and commit.** `research/506-s50-s3audit-20261212`, based on
  `origin/optimal-noisy` (`f8a7080`); this note and its verifier are
  committed on the branch, not merged.
