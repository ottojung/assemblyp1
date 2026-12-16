# Near `B ~ L`: all read-independent width-`L` coordinate thresholds fail
# (noisy fully; deconvolved outside an exponentially narrow window), and an
# aggregated order-2 span-`L` check proving same-length Lemma W on the
# order-2-separated class (#506, milestone 2, leaf O7)

Status: **research note, independently audited in
[lemmaw-near-506-review.md](lemmaw-near-506-review.md) §0 (PASS with
repairs R-NEAR-1--R-NEAR-5, 2026-12-16, applied inline); proved here
modulo the audited imports of Section 1.** Session 50, 2026-12-16, branch
`research/506-s50-o7near-20261216`, based on `origin/research/506-s50-o7spanaudit-20261215`
at `417f0d10` (which contains `origin/optimal-noisy` at `8acd440d` merged and
the audited `o7span`/`o7spanaudit` packets). It attacks gap-map leaf O7
(Lemma W outside `F_A`, at `B` near `L`). It does **not** prove Lemma W in
general, does not close O7 (O7 stays **OPEN**, E27 keeps its label), proves
no general lower bound, and claims no milestone completion. Exactly
`epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Section 0; Theorem SpanPos /
Theorem SpanObs / Lemma Typ / Lemma F2 in
[lemmaw-span-506.md](lemmaw-span-506.md) (audited PASS with repairs
R-SPAN-1--R-SPAN-6 in [lemmaw-span-506-review.md](lemmaw-span-506-review.md));
Theorem Blind / Theorem Imp-F / Theorem QL in
[lemmaw-select-506.md](lemmaw-select-506.md) (audited PASS with repairs
R1--R4 in [lemmaw-select-506-review.md](lemmaw-select-506-review.md));
`Psi_lag` (Theorems Lag-a/Lag-b, Theorem TopLag) and the cross-length
conditional-separation residue in [psound-lag-506.md](psound-lag-506.md)
Section 6 (audited PASS with repairs R-L1--R-L4); the width-`L` variance
pinning in [b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) (audited).

Companion finite verifier:
[`verify_506_lemmaw_near.py`](verify_506_lemmaw_near.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point in any decision).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **evidence**, conjectures labelled
**open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}`, `b_L = (31/28)^L`, `V = 3307/3136`, integer `u >= 3`,
`delta = 2^{-u}`, `G = 10^9`, and
`U = max{u0 in [0,n+L+1] : G u0^4 u <= nL}`. For a width-`L` word `w`,
`T_w(Y) = prod_{i=0}^{L-1} M(w_i, Y_i)`,
`Pdec(w) = (1/n) sum_i T_w(Y_i)`, `qhat(w) = (1/n) sum_i 1[Y_i = w]`,
`p_x(w) = D_w(x)/|x|`, `q_x(w) = Pr_x[Y = w]` (noisy width-`L` marginal).
Lemma W ([b-gt-l-width9-506.md](b-gt-l-width9-506.md) Section 0) asks for
an absolute `C` and a deterministic `O(nL)` predicate, correct and sound
uniformly in `B > L`, `0 < delta <= 1/8`, against read-dependent
candidates `L <= |g| <= U` (full statement in Section 1).

Two width-`L` coordinatewise classes are defined by their threshold
dependence (Section 1.3): a check tests `T(g) subset supp(p_g)` with
thresholds `tau_w` and accepts iff every test passes. Class **NF**
(noisy): acceptance `|qhat(w) - q_g(w)| <= tau_w`. Class **DF**
(deconvolved): acceptance `|Pdec(w) - p_g(w)| <= tau_w`. In both classes
`T(g)` is a function of the candidate `g` alone and every `tau_w` is a
deterministic function of `(g, w, n, u, L)` — **not** of the reads. This
includes every `p_g`-scaled adaptive rule (`tau_w = kappa p_g(w)`,
`tau_w = c sqrt(p_g(w) z/n)`, fixed `1/(4U)`, studentised floors) and
excludes read-dependent thresholds/subsets (Section 6, item 2).

### Theorem NearNF (noisy read-independent width-`L` checks fail near `B ~ L`; proved here modulo Section 1 imports)

*For every fixed `C0 > 0` there are `L >= 10`, `B = 2L+12` and
`n >= C0 N*(B,L,1/8)` with `n = poly(L)` such that no check in class NF
(run at `u = 3`) is both complete and sound for Lemma W: completeness at
the same-length candidate `g'_L = A^(L+5)G` forces `tau_w >= q_{g'}(w)`
for every `w in T(g'_L)`, and then under the wrong truth
`S_L = A^(L+5)C` the check accepts `g'_L` with probability `>= 7/8`
(and likewise for the cross-length candidate `g_L`). The mechanism is
Lemma Typ in its exact form: `qhat(w) = 0` for every `w in supp(p_g)`
simultaneously with probability `>= 1 - n|supp(p_g)|(19/20)^L` under
every truth, so the deviation is exactly `q_g(w)`, which completeness
forces the threshold to cover.*

This extends Theorem SpanObs's SN/PN_c obstruction from threshold floors
(`tau_w >= 3z/n`, resp. population-studentised) to **every**
read-independent threshold rule on candidate-only subsets (SpanObs also
allows read-dependent subsets, which are outside NF, Section 6 item 2;
audit repair R-NEAR-1, 2026-12-16), and it refutes packet candidate (a)
(`p_g`-adaptive thresholds) for noisy coordinates in both directions:
`tau_w < q_g(w)` fails completeness, `tau_w >= q_g(w)` fails soundness.

### Theorem NearDF (deconvolved dichotomy and the residual window; proved here modulo Section 1 imports)

*For every fixed `C0 > 0` there are `L >= 10`, `B = 2L+12` and
`n >= C0 N*(B,L,1/8)` with `n = poly(L)` such that every check in class
DF (run at `u = 3`) with some tested coordinate `w in T(g)` satisfying
`tau_w < p_g(w) - e^{-L/10}` fails completeness at candidate `g` (on the
Lemma Typ event `|Pdec(w)| <= e^{-L/10}`, which has probability
`>= 1 - n e^{-L/1250}` per coordinate under truth `g`), and every check
in class DF with all tested thresholds `tau_w >= p_g(w) + e^{-L/10}`
fails soundness under every wrong truth (same typical event). Hence a
DF check complete and sound near `B ~ L` must have every tested
threshold `>= p_g(w) - e^{-L/10}`, and at least one tested threshold
`<= p_g(w) + e^{-L/10}`: a threshold above the window is inert on the
far event and cannot by itself cause rejection, so if all are above the
check is unsound. Separation at the in-window coordinates is possible
only through the
far-conditional means `mu_x(w) = E_x[T_w(Y) | d_H(Y,w) > L/25]`
(`|mu_x(w)| <= e^{-L/10}`): separation at `w` under truth `S` is
implied by
`mu_g(w) - mu_S(w) > 2 sqrt(32) e^{-L/10} / sqrt(n)` (the Hoeffding
form of Section 3.3; the exact necessary constant is not claimed and
the condition is necessary only up to the explicit Hoeffding
constants; audit repairs R-NEAR-2/R-NEAR-3, 2026-12-16). Whether such
`mu`-separation occurs for in-class pairs near `B ~ L` is **open**
(Section 6, item 1).*

Consequences: the SD/PD_c classes of Theorem SpanObs are re-obstructed
by the large-threshold half (their floors exceed `p_g(w) + e^{-L/10}` at
`n = poly(L)`; finite instances in the verifier), and every
`p_g`-scaled adaptive deconvolved rule with `tau_w <= (1 - kappa) p_g(w)`
(fixed `kappa > 0`), in particular `tau_w = kappa p_g(w)` and the
Poisson-scale rule `tau_w = c sqrt(p_g(w) z/n)` whenever `n p_g(w) >> z`,
fails **completeness** near `B ~ L` (small-threshold half). Packet
candidate (a) for deconvolved coordinates is therefore refuted outside
the `e^{-L/10}` window. There is no contradiction with Theorem SpanPos:
its subsampled fixed-threshold check operates at exponential `n` where
the typical event of Lemma Typ fails; the present theorems are stated
at `n = poly(L)` with `n >= C0 N*` at `B = 2L+12`.

### Theorem NearPos (aggregated order-2 span-`L` check: same-length Lemma W on the order-2-separated class; proved here modulo Section 1 imports)

*Let `Psi_{lag1}` be the single-offset all-lags pair check of Section
4.1 (per read, the indicators `1[Y_0 = a, Y_k = b]` for all lags
`1 <= k <= L-1` and cells `(a,b)`, studentised thresholds with integer
`z0`, header `L <= m <= U`). It is deterministic, length-blind, and
worst-case `O(nL)` for every `n >= 1`. For `L >= 2`, `B > L`, `u >= 3`
and absolute `C1 = 8 x 10^13`, at every `n >= C1 N*(B,L,2^{-u})` and
every truth `S in C_506(L)` with `h = |S| <= B`:*

- *(complete) if `g` is a rotation of `S`,
  `Pr[Psi_{lag1} accepts g] >= 1 - 2^{-u}` (at every `n >= 1` with
  `h <= U`);*
- *(sound on `H2^{sl}`) if `|g| = |S| = h`, `g` is not a rotation of
  `S`, and the normalised clean order-2 pair profiles of `S` and `g`
  differ at some lag `1 <= k <= L-1` and cell, then
  `Pr[Psi_{lag1} accepts g] <= 2^{-u}` (read-dependent `g` allowed).*

*For arbitrary `0 < delta <= 1/8` the same holds at `n >= 5 C1
N*(B,L,delta)` by running at `u = ceil(log2(1/delta))` and import (J8).*

The class `H2^{sl}` is the set of same-length pairs `(S,g)` whose
normalised clean pair profiles differ at some tested lag
`1 <= k <= L-1` and cell (audit repair R-NEAR-4, 2026-12-16). It is
genuinely
partial: order-2-equal distinct in-class pairs exist (finite audited
instances in [psound-lag-506.md](psound-lag-506.md) Section 5, e.g.
`AACACC`/`AACCAC` at `L = 4,5`), and outside `H2^{sl}` the check may
accept wrong candidates. The improvement over `Psi_lag` is runtime:
`Psi_lag`'s within-read averaged counts at all lags cost `Theta(nL^2)`
naively ([psound-lag-506.md](psound-lag-506.md) Section 2.4), while
`Psi_{lag1}`'s single-offset indicators cost `O(L)` per read for all
lags at the same first/second moments (Bernoulli variance bound
`sigma^2 <= 1/4` used in place of `sigma^2 <= q_S`). Completeness and
soundness are re-proved here (Lemmas Lag1'/Lag-a'/Lag-b' in Section 4)
from the imported studentised Bernstein package; `Psi_{lag1}` is not
the imported `Psi_lag`.

**Cross-length (Section 5).** The same check separates cross-length
pairs whose order-2 profiles differ and whose `lcm(h,m)` is at most
`Lambda = B^2 sqrt(C1 u / (60000 K_* L z0))` (explicit `K_*` in
Section 4.3), including every pair with equal normalised width-9
spectra and `h_min >= sqrt(60000 K_* L z0/(C1 u))` (with `m <= B`).
The residual `{lcm(h,m) > Lambda}` — in particular coprime
minimum-gap pairs at sufficiently large `L` — stays **open**,
consistently with [psound-lag-506.md](psound-lag-506.md) Section 6;
the sharp integrality gap `1/lcm(h,m)` (Section 4.3) replaces the
lossy `1/(hm)` there. Cross-length width-`L` coordinatewise separation
is obstructed for all pairs near `B ~ L` by Theorems NearNF/NearDF.

Lemma W in general and O7 remain **OPEN**; E27 keeps its label; no
other leaf is upgraded.

## 1. Setting and imports (audited scopes)

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) Sections 0--1 and
[composition3-promise-506.md](composition3-promise-506.md) Sections 1--3
(imported at their audited scopes; Lemma W itself is the open statement
below, restated for self-containment).

**Lemma W.** *There are an absolute `C` and a fixed deterministic
predicate `W(g, reads, L, u)` with worst-case `O(nL)` word-RAM work such
that for every `B > L`, every `S in C_506` with `h <= B`, every
`n >= C N*(B,L,2^{-u})` and every read-dependent `g` with
`L <= |g| <= U`: (i) if `g` is a rotation of `S` then
`Pr[W accepts g] >= 1 - 2^-u`; (ii) if `g` is not a rotation of `S` then
`Pr[W accepts g] <= 2^-u`. The arbitrary-`delta` form
(`0 < delta <= 1/8`, failure `delta`) is required by the scope lock and
follows from the dyadic form at factor `5` by (J8) as in
[lemmaw-span-506.md](lemmaw-span-506.md) R-SPAN-3.*

Exactly `eps = 1/20` throughout. Imported audited inputs used, at their
stated scopes (numbering as in [lemmaw-span-506.md](lemmaw-span-506.md)
Section 1 where shared):

- (J1) Studentised Bernstein package, Lemma Z1 of
  [psound-nonspread-506.md](psound-nonspread-506.md) Section 2.3
  (audited PASS with repairs; used identically as Lemma Lag1 in
  [psound-lag-506.md](psound-lag-506.md) Section 2.2): for iid
  `[0,1]` summands with mean `q` and variance `sigma^2`, with
  `z >= ln(4M/eps)` over `M` coordinates, simultaneously with
  probability `>= 1 - eps`:
  `sigma^2/4 - 4z/n <= s^2 <= 2 sigma^2 + 2z/n` and
  `|qhat - q| <= sqrt(2 sigma^2 z/n) + (2/3) z/n`.
  Used in Section 4 with the integer `z0 >= ln(4M 2^u)` defined there.
- (J3) `N*(B,L,2^{-u}) >= c_B B^4 u/L` for `B > L`, `u >= 3`, with
  `c_B = (ln 2)/(684 v_5) > 1/60000` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) Section 7;
  audited context as in [lemmaw-span-506.md](lemmaw-span-506.md) (J3)).
  Used as `c_B >= 1/60000`.
- (J4) Dispatch fact ([b-gt-l-width9-506.md](b-gt-l-width9-506.md)
  Section 1, audited): if `n >= C N*(B,L,delta)` with `C c_B >= (4/3)G`
  and `B > L`, then `U >= B`. With `c_B >= 1/60000` the sufficient
  condition is `C >= (4/3) * 10^9 * 60000 = 8 x 10^13`.
- (J5) Lemma Upoly of [psound-wide-506.md](psound-wide-506.md)
  Section 4.1 (audited): `N*(B,L,2^{-u}) <= 4 B^4 (B+u)` for all
  `B >= L >= 2`, `u >= 3`. Used to place `n_L := ceil(4 C0 B_L^4 (B_L+3))`
  above `C0 N*(B_L,L,1/8)` in Sections 2--3.
- (J6) Two-run family membership (Proposition 4.1 of
  [psound-wide-506.md](psound-wide-506.md) Section 4.2, audited; restated
  as (J6) in [lemmaw-span-506.md](lemmaw-span-506.md)): for `L >= 10`,
  `S_L = A^(L+5)C` and `g_L = A^(L+12) C A^(L-2) C` are primitive, both
  in `C_506(L)`, with `D_9(g_L) = 2 D_9(S_L)` and width-`L` gap `1/m` at
  `A^L`. The same-length partner `g'_L = A^(L+5)G` is in `C_506(L)` by
  the Parikh argument of R-SPAN-6 in
  [lemmaw-span-506.md](lemmaw-span-506.md) Section 4 (audited): the
  width-`L` spectrum determines all letter multiplicities (each
  position lies in exactly `L` cyclic `L`-windows), so the
  own-length fibre of `g'_L` has Parikh vector `(L+5,0,1,0)` and is the
  singleton `[g'_L]`; primitivity from the unique `G`.
- (J8) `N*` exponent-shift stability (`X2'(c)` of
  [composition3-promise-506.md](composition3-promise-506.md) Section X2';
  PROVED and audited): for every `s' >= 0`,
  `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)` uniformly in `B,L`.
  Used for the arbitrary-`delta` forms (factor `5`).
- (J10) Lemma Typ of [lemmaw-span-506.md](lemmaw-span-506.md) Section 3
  (audited): for any circular truth `x`, read `Y`, pattern `w`, with
  `k = #{i : Y_i != w_i}`:
  `Pr[k <= L/25] <= exp(-L/1250)`, and on `{k > L/25}`,
  `|T_w(Y)| <= exp(-L/10)`. Also `q_x(w) <= (19/20)^L` for every `w, x`.
- (J11) Lemma F2 of [lemmaw-span-506.md](lemmaw-span-506.md) Section 3
  (audited, support-restricted by R-SPAN-1): for `w in supp(p_x)`,
  `Var_x(T_w) >= p_x(w) V^L - p_x(w)^2 >= V^L/|x| - 1` with
  `V = 3307/3136`. Used only to place PD_c thresholds above the
  `p_g(w) + e^{-L/10}` line in Section 3.4.

Everything else is proved here or is finite (verifier). The channel
decomposition `K = (14/15) I + (1/60) 1 1^T` (diagonal
`14/15 + 1/60 = 19/20`, off-diagonal `1/60`) is used in Section 4.3:
`K` is symmetric, acts as `(14/15) I` on `1^perp`, and `K (x) K` has
eigenvalues `1, 14/15` (multiplicity `6`) and `(14/15)^2` (multiplicity
`9`) on `R^{16}`; on sum-zero vectors the `L2` contraction is
`>= (14/15)^2`. Elementary bounds `ln(1+t) <= t`, `ln x <= 2(sqrt(x)-1)`,
`e^x >= x^k/k!`, Chernoff and Hoeffding are used in their rational forms
(verifier blocks [A]--[B]).

### 1.1 Conventions for the width-`L` classes

For a candidate `g` of length `m >= L`,
`supp(p_g) = {w : D_w(g) > 0}` (at most `m` words). A width-`L`
coordinatewise check specifies `T(g) subset supp(p_g)` (possibly empty)
and thresholds `tau_w = tau(g,w,n,u,L) >= 0` deterministic; it accepts
iff the header `L <= m <= U` passes and its acceptance condition holds
for every `w in T(g)`. Class **NF**: `|qhat(w) - q_g(w)| <= tau_w`.
Class **DF**: `|Pdec(w) - p_g(w)| <= tau_w`. The flags "candidate-only"
for `T` and "read-independent" for `tau` are part of the class
definitions; read-dependent variants are outside both classes
(Section 6, item 2 explains why this restriction is necessary for the
classes to be meaningful, paralleling the `F_A` loophole discussion in
[lemmaw-select-506.md](lemmaw-select-506.md) Section 3).

### 1.2 Obstruction parameters (shared by Sections 2--3)

Fix `C0 > 0` (the putative Lemma W constant), `u = 3` (`eps = 1/8`),
`B_L = 2L+12` with `L >= 10`, and
`n_L = ceil(4 C0 B_L^4 (B_L + 3))`. By (J5) at `u = 3`,
`n_L >= C0 N*(B_L,L,1/8)`. For `L >= 10`, `B_L <= 4L` and `B_L + 3 <= 5L`,
so `n_L <= 5121 max(C0,1) L^5 =: nbound(L)` (the same grid arithmetic as
[lemmaw-span-506.md](lemmaw-span-506.md) Section 4, verifier block [D]).
Both candidates have length `m' <= 2L+12 <= 4L`; the header passes for
large `L`: `G m'^4 * 3 <= n_L L` follows from `m' <= B_L` and
`4 C0 L (B_L+3) >= 3 * 10^9` eventually (verifier block [D] instances;
note the `G = 10^9` ceiling here, not `G' = 2^23`). The two typicality
scales are

- (T-N) `n_L * m' * (19/20)^L <= 1/8`: suffices (by
  `(20/19)^L >= binom(L,9) (1/19)^9`, the audited (T2) sufficient form of
  [lemmaw-span-506.md](lemmaw-span-506.md) Section 4) that
  `binom(L,9) >= 163872 max(C0,1) L^6 19^9` (since
  `n_L m' <= 20484 max(C0,1) L^6`).
- (T-D) `n_L * m' * exp(-L/1250) <= 1/8` (hence per-coordinate
  `n_L * exp(-L/1250) <= 1/(8m') <= 1/16`): suffices (by
  `e^{L/1250} >= (L/1250)^7 / 5040`, the audited (T1) form, with
  `n_L m' <= 20484 max(C0,1) L^6`) that
  `L >= 163872 * 5040 * 1250^7 * max(C0,1)`.

Choose `L` large enough for (T-N), (T-D) and the header; finite
instances at `(C0) in {1, 10^6}` are in verifier block [D].

## 2. Theorem NearNF: read-independent noisy width-`L` thresholds

**Theorem NearNF.** *For every fixed `C0 > 0` there are `L >= 10`,
`B = 2L+12` and `n = n_L >= C0 N*(B,L,1/8)` (Section 1.2) such that no
check in class NF (run at `u = 3`) is both complete and sound for Lemma
W at `(B,L,1/8)`: for each of the wrong in-class candidates
`g'_L = A^(L+5)G` (same length `L+6`) and `g_L` (cross length `2L+12`)
under truth `S_L`, every complete NF check accepts the candidate under
`S_L` with probability `>= 7/8`.*

*Proof.* Fix such an NF check with subset rule `T` and thresholds
`tau_w(g,w,n_L,3,L)` read-independent. Fix one candidate
`g in {g'_L, g_L}` of length `m'`, in `C_506(L)` by (J6) (and R-SPAN-6
for `g'_L`), not a rotation of `S_L`. If `T(g) = empty`, the check
accepts `g` whenever the header passes; the header passes at
`(n_L, L)` by Section 1.2, so acceptance under `S_L` has probability
`1 >= 7/8` and soundness already fails. Assume `T(g) != empty`.

*Completeness forces the thresholds.* Apply completeness with truth
`g` and candidate `g` (`h = m' <= B_L`, header passes):
`Pr_g[accept] >= 7/8`. For `w in supp(p_g)` let
`E_w = {forall i : Y_i != w}` (no read equals `w`). By (J10),
`Pr_g[E_w^c] <= n_L q_g(w) <= n_L (19/20)^L <= 1/8` by (T-N) (in fact
`<= 1/(8 m')`). On `E_w`, `qhat(w) = 0`. If `tau_w < q_g(w)` then
`E_w` is contained in rejection at `w`, so
`Pr_g[accept] <= 1 - Pr_g[E_w] <= n_L (19/20)^L <= 1/8 < 7/8`,
contradicting completeness. Hence

```
tau_w >= q_g(w)    for every w in T(g).        (NF-forced)
```

*Soundness fails.* Apply the check with truth `S_L` and candidate `g`.
Let `E = cap_{w in T(g)} {forall i : Y_i != w}`. By (J10) under `S_L`
and a union bound over `i <= n_L` and `w in T(g)` (`|T(g)| <= m'`),
`Pr_{S_L}[E] >= 1 - n_L m' (19/20)^L >= 7/8` by (T-N). On `E`,
`qhat(w) = 0` for every `w in supp(p_g)`, in particular for
`w in T(g)`, so the deviation is `|0 - q_g(w)| = q_g(w) <= tau_w` by
(NF-forced): the check accepts. Hence
`Pr_{S_L}[accept] >= Pr[E] >= 7/8 > 1/8 = 2^-3`, violating Lemma W
soundness at `u = 3`. The argument is per candidate. []

*Remarks.* (i) The identical proof with `Pdec` replaced by a subsampled
frequency over `n_1 <= n` reads gives the same conclusion for
subsampled variants (the bounds only improve). (ii) The candidate-only-subset
members of Theorem SpanObs's SN/PN_c are subsumed: their floors
(`3z/n`, resp. `c sqrt(q_g(1-q_g)z/n)`) are read-independent
thresholds, hence in NF (SpanObs additionally allows read-dependent
subsets, which are outside NF, Section 6 item 2; audit repair
R-NEAR-1, 2026-12-16); the present theorem needs no floor hypothesis
because completeness itself forces `tau_w >= q_g(w) > 0` on `T(g)`. (iii) The class is
exactly the width-`L` noisy coordinatewise checks with candidate-only
subsets and read-independent thresholds; aggregated marginal checks
(`Psi_{lag1}` of Section 4), read-dependent thresholds, and
non-coordinatewise statistics are outside NF and are not obstructed
here. In particular NF does not touch Theorem TopLag's pair-marginal
separation of the two-run pair.

## 3. Theorem NearDF: the deconvolved dichotomy

### 3.1 Completeness barrier (small thresholds)

**Lemma (DF-small).** *Let `Psi` be in class DF, complete at candidate
`g` (truth `g`) at `n = n_L` of Section 1.2 (`u = 3`). Then for every
`w in T(g)`, `tau_w >= p_g(w) - e^{-L/10}`.*

*Proof.* For `w in supp(p_g)` let
`F_w = cap_i {d_H(Y_i, w) > L/25}`. By (J10) under truth `g`,
`Pr_g[F_w] >= 1 - n_L e^{-L/1250} >= 1 - 1/16` by (T-D). On `F_w` every
`|T_w(Y_i)| <= e^{-L/10}`, hence `|Pdec(w)| <= e^{-L/10}`. If
`tau_w < p_g(w) - e^{-L/10}` then on `F_w` the deviation satisfies
`|Pdec(w) - p_g(w)| >= p_g(w) - |Pdec(w)| >= p_g(w) - e^{-L/10} > tau_w`,
so rejection at `w` occurs on `F_w` and
`Pr_g[accept] <= n_L e^{-L/1250} <= 1/16 < 7/8`, contradicting
completeness. (If `T(g) = empty` the claim is vacuous; soundness then
fails by the header remark in Section 2.) []

*Corollary (packet candidate (a), deconvolved).* Any DF rule with
`tau_w <= p_g(w) - e^{-L/10}` at some tested `w` fails completeness at
`n = n_L`. In particular, for fixed `kappa in (0,1)`,
`tau_w = kappa p_g(w)` fails completeness for all large `L`
(`(1-kappa) p_g(w) >= (1-kappa)/(2L+12) >> e^{-L/10}` on
`supp(p_g)`), as does the Poisson-scale rule
`tau_w = c sqrt(p_g(w) z/n_L)` whenever `n_L p_g(w) >= 4 c^2 z` and
`p_g(w) >= 2 e^{-L/10}` (then `c sqrt(p_g z/n_L) <= p_g/2`, and
`p_g/2 <= p_g - e^{-L/10}`). The fixed threshold
`tau = 1/(4U)` of Theorem SpanPos is in this regime at `n = poly(L)`
(`1/(4U) < p_g(w) - e^{-L/10}` for `w` with `p_g(w) >= 1/m` and
`U >= m` once `4U e^{-L/10} < 1`, i.e. large `L`): it is incomplete at
polynomial `n` near `B ~ L`, which is the typicality explanation of why
Theorem SpanPos needs exponential `B`.

### 3.2 Soundness barrier (large thresholds)

**Lemma (DF-large).** *Let `Psi` be in class DF with
`tau_w >= p_g(w) + e^{-L/10}` for every `w in T(g)` at `n = n_L`. Then
under every truth `S` (in `C_506(L)` or not),
`Pr_S[Psi accepts g] >= 1 - n_L |T(g)| e^{-L/1250} >= 7/8` for large
`L` (header passing). In particular soundness against any wrong
candidate fails.*

*Proof.* For each `w in T(g)`, `F_w` as above has
`Pr_S[F_w] >= 1 - n_L e^{-L/1250}` by (J10) under `S`. On
`cap_{w in T(g)} F_w` (probability `>= 1 - n_L m' e^{-L/1250} >= 7/8`
by (T-D)), `|Pdec(w)| <= e^{-L/10}` for all tested
`w`, so the deviation is at most `p_g(w) + e^{-L/10} <= tau_w`:
acceptance. [] (The simultaneous event uses `|T(g)| <= m'` patterns;
(T-D) as stated in Section 1.2 carries the factor `m'` in (T-N)'s
radius; the verifier checks `n_L (2L+12) e^{-L/1250} <= 1/8` at the
same thresholds.)

*Corollaries (SpanObs floors re-obstructed).* At `n = n_L`:
SD's floor `tau_w >= 3 b_L z/n_L` with `z = ln(32m) >= 4`
(`e^4 < 64`, verifier block [B]) exceeds `p_g(w) + e^{-L/10} <= 2`
once `12 b_L / n_L >= 2` (the audited (A1) sufficient form
`binom(L,9) (3/28)^9 >= nbound(L)/6`); PD_c's
`tau_w >= c sqrt(Var_g(T_w) z/n_L)` with
`Var_g(T_w) >= V^L/(2m)` on `supp(p_g)` by (J11) exceeds `2` once
`c^2 binom(L,10) (1/20)^10 >= 2 (4L) nbound(L)` (the audited (A2)
form, using `V >= 21/20`). Both are finite instances of DF-large;
Theorem NearDF's new content beyond Theorem SpanObs is Lemma DF-small
and Section 3.3. Verifier block [G] rechecks (A1)/(A2) on a grid.

### 3.3 The residual window and far-conditional means

Combine Sections 3.1--3.2: a DF check complete and sound at
`n = n_L` must satisfy `tau_w >= p_g(w) - e^{-L/10}` for every tested
`w`, and must have some tested `tau_w <= p_g(w) + e^{-L/10}` (if every
tested threshold is above the window, DF-large gives acceptance w.h.p.
under every truth); call the latter coordinates *in-window*. A tested
threshold above the window is inert on the far event `F_w` (the
coordinate accepts there), so separation under a wrong truth `S` must
occur at an in-window coordinate, on the
atypical event or through the conditional behaviour on the typical
event (audit repair R-NEAR-2, 2026-12-16). Make this precise. For a truth `x` and pattern `w` let
`mu_x(w) = E_x[T_w(Y) | d_H(Y,w) > L/25]`. On the conditioning event
`|T_w| <= e^{-L/10} =: eps_L`, so `|mu_x(w)| <= eps_L` for every `x, w`.
Conditioned on `cap_i F_w(Y_i)` the reads are iid from the conditional
law, the summands are bounded by `eps_L`, and Hoeffding gives, for
`t > 0`,

```
Pr_x[ |Pdec(w) - mu_x(w)| >= t | cap_i F_w ] <= 2 exp(-n t^2/(2 eps_L^2)).
```

Completeness at `g` (per coordinate: acceptance implies
`Pdec_g(w) >= p_g(w) - tau_w =: ell_w`) with
`t_0 = eps_L sqrt(32/n)` (so the Hoeffding tail is `< 1/16`) and
`Pr_g[F_w^all] >= 15/16` gives `ell_w <= mu_g(w) + t_0` for every
`w in T(g)` (else `Pr_g[accept] <= 1/16 + exp(-16) < 7/8`).
Contrapositively, rejection under `S` at `w` with probability
`> 1/8` requires `mu_S(w) < ell_w - t_0` (same Hoeffding tail); with
`ell_w <= mu_g(w) + t_0` this gives `mu_S(w) < mu_g(w)`, and using the
sharper tails available on each side gives a positive margin of order
`eps_L/sqrt(n)` with an absolute constant strictly below `2 sqrt(32)`.
Conversely the displayed condition is sufficient to place a separating
threshold between the two means:

```
mu_g(w) - mu_S(w) > 2 eps_L sqrt(32/n)     (mu-separation, sufficient)
```

The exact necessary-and-sufficient constant is not claimed (audit
repair R-NEAR-3, 2026-12-16). Since `|mu| <= eps_L`, any
DF-window separation signal is exponentially small; whether it is
realised with the required sign and size for in-class pairs near
`B ~ L` is **open** (Section 6, item 1). No DF obstruction is claimed
inside the window.

### 3.4 Theorem NearDF statement

**Theorem NearDF.** *For every fixed `C0 > 0` there are `L >= 10`,
`B = 2L+12` and `n = n_L >= C0 N*(B,L,1/8)` such that every DF check
(run at `u = 3`) either has a tested threshold below
`p_g(w) - e^{-L/10}` (hence fails completeness at `g`), or has all
tested thresholds above `p_g(w) + e^{-L/10}` (hence fails soundness
under every wrong truth), or has every tested threshold
`>= p_g(w) - e^{-L/10}` and at least one tested threshold
`<= p_g(w) + e^{-L/10}`; in the last case thresholds above the window
are inert on the far event and separation is governed by the
`mu`-condition at the in-window coordinates (open). In particular SD
and PD_c of Theorem SpanObs fail by the second alternative; every
`p_g`-scaled adaptive deconvolved rule of Section 3.1 fails by the
first; and no DF check with a tested threshold below the window, or
with all tested thresholds above it, satisfies Lemma W near
`B ~ L` (audit repair R-NEAR-2, 2026-12-16).*

## 4. Theorem NearPos: the single-offset all-lags pair check

### 4.1 Definition of `Psi_{lag1}`

Fix `u >= 3`, `G = 10^9`, `U` as in Section 0, and the integer threshold
scale

```
M = 16 (L-1),   z0 = u + ceil(log2(64 (L-1))) + 1.
```

Then `z0 >= ln(4 M 2^u)`: indeed
`ln(4M2^u) = ln(64(L-1)) + u ln 2 <= log2(64(L-1)) + u <= z0`
(`ln t = log2(t) * ln 2 <= log2 t` since `ln 2 < 1`, as `e >= 65/24 > 2`;
verifier block [A]). For a read `Y`, lag `1 <= k <= L-1`, cell
`(a,b)`, let `X(k,a,b) = 1[Y_0 = a, Y_k = b]` (single offset, not the
within-read average of `Psi_lag`). Over the `n` reads put
`qhat = (1/n) sum X_i`, `s^2 = (1/n) sum (X_i - qhat)^2`
(`= qhat(1-qhat)` for indicators), and

```
tau(k,a,b) = sqrt( 24 (s^2 + 2 z0/n) z0/n ) + 3 z0/n.
```

For a candidate `g` of length `m`, let
`p_g^{pair}(k,a',b') = (1/m) #{i in Z_m : g_i = a', g_{i+k} = b'}` (clean
pair marginal) and `q_g(k,a,b) = sum_{a',b'} p_g^{pair}(k,a',b')
K(a',a) K(b',b)` (noisy pair marginal — the noisy reading required by
import (J1), cf. the `q_g` defect recorded for `Psi_lag` in
[psound-lag-506.md](psound-lag-506.md) Section 2.1 audits; the clean
sum `sum_{a',b'}` is over all 16 cells). Similarly `q_S`. Then

```
Psi_{lag1}(Y, g, u) accepts iff L <= m <= U and
  |qhat(k,a,b) - q_g(k,a,b)| <= tau(k,a,b) for all k, (a,b).
```

`Psi_{lag1}` is deterministic and length-blind. It differs from the
imported `Psi_lag` in the per-read variable (single offset vs
within-read average over `L-k` positions); expectation and the
`[0,1]`/variance inputs to (J1) are the same (Section 4.2), which is
what makes all lags affordable in `O(nL)` (Section 4.4).

### 4.2 Moments and completeness

**Lemma Lag1'.** *With the notation above, `E_S X(k,a,b) = q_S(k,a,b)`,
`sigma^2 = Var_S(X) = q_S(1-q_S) <= 1/4`, and by (J1) with `z0`,
simultaneously over all `M` coordinates with probability
`>= 1 - 2^-u`: `sigma^2/4 - 4 z0/n <= s^2 <= 2 sigma^2 + 2 z0/n` and
`|qhat - q_S| <= sqrt(2 sigma^2 z0/n) + (2/3) z0/n`.*

*Proof.* Uniform start `r`: the clean pair is
`(S_r, S_{r+k})`, distributed as `p_S^{pair}(k, .)`; independent noise
per position gives `E X = q_S(k,a,b)` by definition of the noisy
marginal. `X in {0,1}` gives the variance form. The conclusions are
(J1) at `z = z0` (union bound `4M e^{-z0} <= 4M/(4M 2^u) = 2^-u`). []

**Theorem Lag-a'.** *Let `L >= 2`, `S in C_506` with `h <= B`, `u >= 3`.
If `h <= U` then for every `n >= 1` and every `g in [S]`,
`Pr_S[Psi_{lag1} accepts g] >= 1 - 2^-u`.*

*Proof.* Identical to Theorem Lag-a of
[psound-lag-506.md](psound-lag-506.md) (audited template) with `z0` in
place of `z`: `g in [S]` gives `q_g = q_S`; if `sigma^2 >= 16 z0/n`
then `s^2 >= sigma^2/4 - 4z0/n` gives
`24(s^2 + 2z0/n) >= 6 sigma^2 - 48 z0/n >= 3 sigma^2 >= 2 sigma^2`,
so `tau >= sqrt(2 sigma^2 z0/n) + 3 z0/n` dominates the deviation
bound; if `sigma^2 < 16 z0/n` the deviation is
`< sqrt(32) z0/n + (2/3) z0/n < 7 z0/n <= tau` (using `s^2 >= 0`:
`tau >= sqrt(48) z0/n + 3 z0/n`). Header: `m = h`, `L <= h <= U`. []

**Theorem Lag-b'.** *For every truth `S`, candidate `g` with
`m <= U`, and coordinate `(k,a,b)` with
`|q_S - q_g| > (21/2) sqrt(sigma^2 z0/n) + (27/2) z0/n`
(`sigma^2` under `S`), `Pr_S[Psi_{lag1} accepts g] <= 2^-u`.*

*Proof.* Verbatim the Lag-b algebra of
[psound-lag-506.md](psound-lag-506.md) Section 2.3 with `z0`:
acceptance on the Lemma Lag1' event (probability `>= 1 - 2^-u`) gives
`|q_S - q_g| <= [sqrt(2 sigma^2 z0/n) + (2/3) z0/n] +
[sqrt(24(2 sigma^2 + 4z0/n) z0/n) + 3 z0/n]`, and
`sqrt2 + sqrt48 <= 3/2 + 7 = 17/2 < 21/2`,
`2/3 + sqrt96 + 3 <= 2/3 + 49/5 + 3 = 202/15 < 27/2`
(rational checks: `2 <= 9/4`, `48 <= 49`, `96 <= 2401/25`;
verifier block [A]), so the displayed gap excludes acceptance on
the event. The Lag1' event is `g`-independent, hence read-dependent
candidates are covered whenever the realised pair satisfies the gap
condition. []

### 4.3 The integrality gap and the `C1 N*` condition

**Gap Lemma (proved here).** *Let `S, g` be circular words of lengths
`h, m`, not both profiles equal at lag `k`: some cell has clean pair
marginals differing. Then the clean difference vector `Delta` at lag
`k` (16 cells, sum zero) has `||Delta||_2 >= 1/lcm(h,m)`, and the noisy
difference `Delta' = (K (x) K) Delta` has a cell with
`|Delta'| >= 49/(225 lcm(h,m))`. For `h = m` the bound is
`49/(225 h)`.*

*Proof.* Entrywise,
`counts_S/h - counts_g/m = (counts_S (lcm/h) - counts_g (lcm/m))/lcm`
is an integer multiple of `1/lcm`; a differing cell has
`|Delta| >= 1/lcm`, hence `||Delta||_2 >= ||Delta||_infty >= 1/lcm`.
`Delta` is sum-zero, so by the eigenvalue decomposition of Section 1
(`K = (14/15)I + (1/60)11^T`), `||Delta'||_2 >= (14/15)^2 ||Delta||_2`.
The largest of 16 cells is at least `||Delta'||_2/4`. Hence the cell
gap is `>= (196/225)(1/(4 lcm)) = 49/(225 lcm)`. []

**Condition.** With `sigma^2 <= 1/4`, Lag-b' applies at that cell
whenever both `(21/2) sqrt(z0/(4n)) <= gap/2` and
`(27/2)(z0/n) <= gap/2`. The first is `n >= 441 z0/(4 gap^2)`; with
`gap^2 >= (49/225)^2/lcm^2` this is `n >= K_* z0 lcm(h,m)^2` where
`K_* = 441 * 225^2 / (4 * 49^2) = 22325625/9604 <= 2400`
(verifier block [A]). The second, `n >= 27 z0 lcm * 225/49`, is implied
by the first since `6075/49 <= K_*` and `lcm >= 1` (verifier block [A]).
So: `n >= K_* z0 lcm(h,m)^2` plus the Lag-b' algebra gives rejection
with probability `>= 1 - 2^-u` for the realised pair.

At `n >= C1 N*(B,L,2^-u)`, by (J3),
`n >= C1 B^4 u/(60000 L)`. The condition therefore follows from

```
C1 B^4 u / (60000 L) >= K_* z0 lcm(h,m)^2.        (COND)
```

*Same length.* `lcm = h <= B`: (COND) follows from
`C1 B^2 u >= 60000 K_* L z0`, and since `B > L` it suffices that
`C1 L u >= 60000 K_* z0`, i.e. `C1 >= 60000 K_* z0/(L u)` for all
`L >= 2, u >= 3`. Now `z0/(L u) = 1/L + (ceil(log2(64(L-1)))+1)/(L u)`
is decreasing in `u` (second term `propto 1/u`), so `u = 3` is worst;
`z0(2,3)/(2*3) = 10/6`; for `L >= 64`,
`ceil(log2(64(L-1)))+1 <= L/4` (base `2^16 = 65536 >= 128*63`; step by
`(L/(L-1))^4 <= (64/63)^4 < 2`, verifier block [E]), giving
`z0/(Lu) <= 1/64 + 1/12`; the range `2 <= L <= 64` is checked exactly
in verifier block [E]. In all cases `60000 K_* z0/(Lu) <= 8 x 10^13`
with wide margin (the grid maximum is below `2.4 x 10^8`), so
`C1 = 8 x 10^13` satisfies (COND) same-length. (COND) also gives
`U >= B` by (J4) since `C1 = 8 x 10^13 = (4/3) G * 60000`.

*Read-dependent candidates.* Completeness needs only `h <= U`: at
`n >= C1 N*`, (J4) gives `U >= B >= h` (for `B > L`). Soundness: the
Lag1' event is simultaneous over coordinates and `g`-independent; on
it, acceptance of the realised `g` forces every coordinate gap to
violate the Lag-b' bound, contradicting (COND) at a separating cell.
This proves Theorem NearPos (dyadic form). The arbitrary-`delta` form
follows by (J8) at factor `5` exactly as in R-SPAN-3: run at
`u = ceil(log2(1/delta)) >= 3`; `2^-u <= delta`; and
`N*(B,L,2^-u) <= 5 N*(B,L,delta)`, so `n >= 5 C1 N*(B,L,delta)`
implies the dyadic hypothesis. []

### 4.4 Runtime

**Lemma (runtime).** *`Psi_{lag1}` runs in worst-case `O(nL)` word-RAM
operations for every `n >= 1`, including preprocessing and output.*

*Proof.* Compute `U` by binary search over `[0, n+L+1]`:
`O(log(n+L+1))` word operations; reject if `m < L` or `m > U`. On
header-passing inputs `G m^4 u <= nL` and `m >= L >= 2`, so
`L^3 <= n/(G u) <= n`, hence `L <= n`, and `m^4 <= nL <= n^2`, hence
`m <= n` (verifier block [F] instances). Candidate pair marginals: for
each lag `k = 1..L-1` one scan of `g` counts the 16 cells:
`O(mL) <= O(nL)`. Reads: per read and per lag, one cell increment and
`(sum X^2 = sum X)` update: `O(L)` per read, `O(nL)` total. All counts
are integers `<= n`; `qhat` has denominator `n`, `s^2` denominator
`n^2`, `q_g` denominator `m * 60^2` (from `K` entries with denominator
60). Each threshold comparison
`|qhat - q_g| <= sqrt(24(s^2 + 2z0/n) z0/n) + 3 z0/n` is, after moving
the rational term and squaring (both sides `>= 0`), an exact integer
inequality on integers of `O(log(nL))` bits (`z0` is an integer of
`O(log L)` bits), i.e. `O(1)` word operations per coordinate under the
`Theta(log(nL+2))`-bit word model; there are `16(L-1)` coordinates.
Total `O(nL + mL + L) = O(nL)`. Header-failing inputs cost
`O(log(n+L+1))`. []

## 5. Cross-length refinement, `h_min` sufficient condition, residual

Theorem NearPos's proof gives more than the same-length statement.
Restating (COND): `Psi_{lag1}` rejects a wrong candidate `g` (any
lengths `h <= B`, `m <= U`) at `n >= C1 N*(B,L,2^-u)` whenever the
order-2 profiles differ and

```
lcm(h,m)^2 <= C1 B^4 u / (60000 K_* L z0) =: Lambda^2.   (COND-cross)
```

**Corollary (cross-length on the `lcm` class).** *`Psi_{lag1}` satisfies
the Lemma W clauses (completeness for `g in [S]`; soundness against
`g notin [S]`) for every pair `(S,g)` with `h <= B`, `m <= B`, differing
order-2 profiles and `lcm(h,m) <= Lambda`, at `n >= C1 N*` dyadic
(`5 C1` for arbitrary `delta`), with `O(nL)` work; header `U >= B` by
(J4). The restriction `m <= B` is part of the class (candidates with
`B < m <= U` are in the residual below).*

**`h_min` sufficient condition.** Suppose additionally the normalised
width-9 spectra agree: `p_9(S) = p_9(g)` as rationals. Then the minimal
common denominators coincide: `h_min(S) = h_min(g) =: h_min`, and
`h_min | h`, `h_min | m` (each length is a multiple of the lcm of the
denominators `den(p_w)`). Write `h = a h_min`, `m = b h_min`; then
`lcm(h,m) = h_min lcm(a,b) <= h_min a b = hm/h_min <= B^2/h_min`
(class `m <= B`). Hence (COND-cross) holds whenever

```
h_min >= B^2 / Lambda = sqrt( 60000 K_* L z0 / (C1 u) ).   (HMIN)
```

With `C1 = 8 x 10^13` and `K_* <= 2400` the threshold is
`h_min >= 0.0014 sqrt(L z0/u)`-scale (verifier block [E] instances):
for moderate `L` (precisely while `60000 K_* L z0 <= C1 u`, i.e.
`L z0/u <~ 5 x 10^5`, up to about `L ~ 6 x 10^4`) the condition is
already implied by `h_min >= 1`, and it becomes a genuine restriction
for larger `L`, including the obstruction range of Sections 2--3
(audit repair R-NEAR-5, 2026-12-16). This is a
class property of the pair (no width-9 recovery by the estimator is
used or needed; in particular the unaudited width-9 recovery of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) is not imported).

**Residual (exact).** What remains cross-length for the order-2 route
is precisely: pairs with differing order-2 profiles and
`lcm(h,m) > Lambda` (with `m <= B`; `m > B` candidates are likewise
unresolved by this check). Since `lcm(h,m) <= hm <= B^2` on the class,
the residual is nonempty only when `Lambda < B^2`, i.e.
`60000 K_* L z0 > C1 u` (`L` large, `u` fixed); it contains coprime
minimum-gap pairs (`lcm = hm ~ B^2`, clean gap `1/lcm`) at large `L`.
This is consistent with, and sharpens, the conditional-separation
residue recorded in [psound-lag-506.md](psound-lag-506.md) Section 6
(gap `1/(hm)` there; `1/lcm` here; same-length gap `1/h`, not `1/h^2`,
is what makes Theorem NearPos uniform). Pairs with equal order-2
profiles (same or cross length) are outside `H2` entirely. Cross-length
Lemma W in general stays **open**; width-`L` coordinatewise
cross-length separation near `B ~ L` is obstructed for all pairs by
Theorems NearNF/NearDF (the two-run pair included).

## 6. What remains open (precise)

1. **DF window / `mu`-separation.** Whether far-conditional means
   `mu_x(w)` (Section 3.3) satisfy
   `mu_g(w) - mu_S(w) > 2 e^{-L/10} sqrt(32/n)` at a tested separating
   coordinate for some in-class pair `(S,g)` near `B ~ L` — equivalently
   whether any DF check inside the window separates uniformly at
   `C N*`. Typicality alone cannot decide it (the signal, if any, is
   the conditional mean on the far event).
2. **Read-dependent thresholds/subsets in NF/DF.** Excluded from the
   classes by definition. A read-dependent `tau_w` can encode an
   arbitrary statistic's decision (choose lenient/strict thresholds by
   batch-1 evidence), leaving the coordinatewise class in substance —
   the same loophole as for `F_A` in
   [lemmaw-select-506.md](lemmaw-select-506.md) Section 3. No
   obstruction is claimed for read-dependent variants; formalising the
   boundary (which read-dependence is "encoding" vs legitimate
   studentisation, as in `Psi_{lag1}`'s empirical `s^2`) is open.
3. **`H2`-complement pairs.** Distinct in-class pairs with equal
   order-2 profiles (examples audited finite in
   [psound-lag-506.md](psound-lag-506.md) Section 5) need order `>= 3`.
   Order-3 separation at `O(1)` triples is imported audited
   ([psound-triple-506.md](psound-triple-506.md): top-triple separation
   of the two-run pair, Theorem TriLag), but a uniform order-3
   `O(nL)` selector over `Theta(L^2)` shapes is open (single-offset
   all-triples cost `Theta(nL^2)`; coordinate-query barriers of
   Theorem QL apply at order `<= 4` in Model Q only).
4. **Cross-length `lcm` residual** of Section 5.
5. **Unchanged residues:** out-of-class candidates (candidate-side gate;
   `O(mL)` decision for `Phi_L` open), injectivity of the order-`<=4`
   profile map for `5 <= L <= 31` (open), `U < L` completeness, KEY-L
   positivity at `|g| > L`, general Chernoff conversion (cf. gap-map
   O7 residues).

No general lower bound is claimed: Theorem NearNF's class is exactly
width-`L` noisy coordinatewise checks with candidate-only subsets and
read-independent thresholds; Theorem NearDF's obstruction covers all
read-independent thresholds outside the window (and the window is
left open); Theorem NearPos is a positive result on the named class
`H2` only.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_near.py` (exact
integer/`Fraction` arithmetic; no randomness; no floating point in any
decision):

- [A] Channel and constants: `K M = I`; `K = (14/15)I + (1/60)11^T`
  entrywise; gap constant `G_2 = (49/225)^2`;
  `K_* = 441/(4 G_2) = 22325625/9604 <= 2400`; second-condition
  `6075/49 <= K_*`; Lag-b' constant forms `2 <= 9/4`, `48 <= 49`,
  `96 <= 2401/25`, `202/15 < 27/2`; `e >= 65/24` by exact series
  partial sums; `ln 2 < 1` integer form; `z0 >= ln(4M 2^u)` integer
  `ceil(log2)` form via `bit_length`.
- [B] Elementary bounds: `(87/32)^4 < 59` and `< 64`;
  `(5/4)^100 <= (65/24)^23`; Chernoff constant
  `(24/25)(1/96) - (1/25)(23/100) = 1/1250`; `149/1400 > 1/10`.
- [C] Pair instances at `L = 10..16`: two-run width-9 proportionality
  `D_9(g_L) = 2 D_9(S_L)`; width-`L` counts at `A^L` (`6` vs `13`);
  exact noisy lag-`(L-1)` cell `CC` values matching
  `(L+118)/(3600(L+6))` and `(L+1686)/(3600(L+6))` by enumeration;
  same-length partner `g'_L`: distinct width-`L` spectra, separating
  coordinate gap `>= 1/(L+6)`, Parikh fibre enumeration (`L+6`
  rotations); order-2 clean profile differences with gaps
  `>= 1/h` (same length) and `>= 1/lcm` (cross length).
- [D] Obstruction instances: `n_L <= 5121 max(C0,1) L^5` ingredients
  (`B_L <= 4L`, `B_L+3 <= 5L`) on a grid; header
  `3*10^9 m'^4 <= n_L L` instances; (T-N) in the integer form
  `(20/19)^L > 8 n_L m'` on a grid and via the `binom(L,9)` sufficient
  form at exhibited thresholds for `C0 in {1, 10^6}`; (T-D) via the
  `(L/1250)^7/5040` sufficient form at `L = 163872*5040*1250^7*max(C0,1)`
  (exact big-integer comparison).
- [E] NearPos inequalities: `z0(L,u)` by `bit_length`; grid
  `L = 2..64`, `u = 3`: `60000 K_* z0/(L u) <= 8*10^13` in exact
  rationals; `L >= 64` log bound base/step integers
  (`2^16 >= 128*63`, `64^4 < 2*63^4`); `u`-monotonicity form;
  cross-length `Lambda` instances at `B = 2L+12`, `u = 3`
  (`lcm = 2L+12 <= Lambda`); same-length worst case `B = L+1`.
- [F] Runtime instances: header-passing tuples give `L <= n`, `m <= n`,
  `mL <= nL`, per-read update count `L-1 <= L`.
- [G] DF-floor instances: (A1) `binom(L,9)(3/28)^9 >= nbound(L)/6` and
  (A2) `c^2 binom(L,10)(1/20)^10 >= 2(4L)nbound(L)` for
  `c in {1/10, 1, 10}` on grids (exact `math.comb` cross-multiplication).
- [H] Dispatch/delta constants: `(4/3)*10^9*60000 = 8*10^13`;
  `u = ceil(log2(1/delta))` instances on rational deltas;
  `5^{ceil(s'/2)} <= 5` for `s' in [0,1)` grid.

The computations are the finite instances and exact constants listed;
the all-parameter statements are Theorems NearNF/NearDF/NearPos and
Lemmas Lag1'/Lag-a'/Lag-b'/Gap above.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, near `B ~ L` (in particular
`B = 2L+12` and `B in [L+1, poly(L)]`): is there a same-length span-`L`
separation functional outside SD/PD/SN/PN, with worst-case `O(nL)` and
`N_A <= C N*` uniformly in `0 < delta <= 1/8`, confronting Lemma Typ —
either by thresholds scaled adaptively by `p_g(w)` or by aggregated
order-`>=5` marginals with an `O(nL)` selector — or is there a precise
obstruction for a named wider class? Secondarily: cross-length
uniformity (`1/lcm` vs `1/(4U)`, or an `h_min` argument).

**Result.** Both horns, on named classes. (i) *Obstructions (proved
here modulo Section 1 imports):* all noisy width-`L` coordinatewise
checks with candidate-only subsets and read-independent thresholds
fail near `B ~ L` (Theorem NearNF: completeness forces
`tau_w >= q_g(w)`, typical `qhat(w) = 0` then accepts any wrong
candidate; extends SpanObs SN/PN_c to all threshold rules and refutes
`p_g`-adaptive noisy thresholds). Deconvolved width-`L` checks with
read-independent thresholds fail outside the window
`tau_w in [p_g(w) - e^{-L/10}, p_g(w) + e^{-L/10}]` (Theorem NearDF:
small thresholds, including every `p_g`-scaled rule, fail
completeness; large thresholds, including SD/PD_c floors, fail
soundness); inside the window separation is equivalent to an open
far-conditional-mean condition. (ii) *Positive (proved here modulo
Section 1 imports):* the single-offset all-lags pair check
`Psi_{lag1}` (`O(nL)`, all lags) proves same-length Lemma W at
`C1 = 8 x 10^13` (`5 C1` arbitrary `delta`) on the order-2-separated
class `H2^{sl}`, and cross-length on the explicit `lcm <= Lambda`
class, with an `h_min` sufficient condition
(`h_min >= sqrt(60000 K_* L z0/(C1 u))` when width-9 spectra agree).
Sharp integrality gap `1/lcm(h,m)` (same-length `1/h`). Lemma W in
general and O7 remain **OPEN**; E27 keeps its label; no other leaf is
upgraded.

**Epistemic class.** Theorems NearNF, NearDF (Lemmas DF-small/DF-large
and the window/`mu` analysis), Theorem NearPos (Lemmas Lag1',
Lag-a', Lag-b', Gap, runtime), Corollary cross: proved here (exact
rational/integer arithmetic; constants in verifier blocks [A]--[H]).
Imports (J1), (J3)--(J6), (J8), (J10), (J11): audited at the scopes
cited. Finite instances (spectra, pair cells, thresholds, grids):
verified finite. DF-window `mu`-separation, read-dependent-threshold
boundary, uniform order-`>=3` `O(nL)` selector, cross-length
`lcm > Lambda` residual: **open**. Not Lean. No general word-RAM or
benchmark lower bound is claimed; the obstructions cover exactly the
classes NF and DF (read-independent thresholds, candidate-only
subsets) as defined in Section 1.1.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; Lemma W quantifiers of Section 1
(`B > L`, `L <= |g| <= U`, failure `2^-u`, arbitrary `delta` via (J8));
Theorems NearNF/NearDF restricted to classes NF/DF as defined
(read-independent thresholds, candidate-only subsets, `u = 3`,
`n = poly(L)` at `B = 2L+12`); Theorem NearPos restricted to class
`H2` (order-2-separated pairs; cross-length additionally
`lcm <= Lambda` and `m <= B`).

**Evidence.** Sections 2--5 proofs;
`verify_506_lemmaw_near.py`: [A] channel/gap/Bernstein constants,
[B] elementary `e`/`ln`/Chernoff bounds, [C] two-run and same-length
pair spectra and pair cells, [D] obstruction thresholds and header,
[E] NearPos `(COND)`/`Lambda`/`h_min` instances, [F] runtime
instances, [G] DF-floor instances, [H] dispatch/delta constants.

**Failed approaches.**
- `p_g`-adaptive thresholds (packet candidate (a)): refuted. Noisy:
  completeness-or-soundness dichotomy at `tau_w = q_g(w)` (Theorem
  NearNF). Deconvolved: every rule with `tau_w < p_g(w) - e^{-L/10}`
  somewhere tested fails completeness on the typical event
  (Lemma DF-small) — `Pdec(w) ~ 0` typically while `p_g(w) >= 1/m`.
- Fixed threshold `1/(4U)` near `B ~ L` (Theorem SpanPos mechanism):
  incomplete at polynomial `n` by the same typicality (Section 3.1
  corollary); it works only at exponential `B` where Lemma Typ's
  typical event fails.
- All-lags `Psi_lag` in `O(nL)`: blocked by the `Theta(nL^2)` naive
  within-read correlation cost ([psound-lag-506.md](psound-lag-506.md)
  Section 2.4); bypassed here by single-offset indicators
  (`Psi_{lag1}`, same moments, `O(L)` per read for all lags).
- Cross-length gap `1/(hm)` ([psound-lag-506.md](psound-lag-506.md)
  Section 6): lossy same-length (`1/h^2` vs true `1/h`); sharpened to
  `1/lcm(h,m)` here — the `lcm > Lambda` residual (coprime
  minimum-gap pairs at large `L`) remains open, consistently.
- DF-window obstruction by typicality alone: blocked by the
  far-conditional-mean signal `mu_x(w)` (deviation `p_g(w) +/- e^{-L/10}`
  vs completeness-forced threshold `>= p_g(w) - e^{-L/10}` leaves an
  `e^{-L/10}` window decided by `mu`-differences at fluctuation scale
  `e^{-L/10}/sqrt(n)`); distilled to the precise necessary condition
  of Section 3.3 and left open rather than overclaimed.
- Aggregated order-`>=5` marginals with `O(nL)` selector (packet
  candidate (b)): not proved. Fixed-order blindness at exponential
  `h` (counting, generalising Theorem Blind) and the `F_A`/Model-Q
  barriers leave order `>= 3` uniform selection open; the positive
  result here is at order 2, where all lags are affordable.

**Recommended next packet.** (i) Decide the DF window: compute or
bound `mu_x(w) = E_x[T_w(Y) | far]` for in-class pairs near `B ~ L`
(does `mu`-separation `> 2 e^{-L/10} sqrt(32/n)` occur? a negative
result with rate would close DF entirely; a positive family would
give the first near-`B` width-`L` coordinatewise separation).
(ii) Order-3 uniform class: an `O(nL)` selector over single-offset
triples beating the `Theta(nL^2)` all-triples cost (sketch/group-testing
outside Model Q), or an obstruction for aggregated order-3 checks at
`B ~ L`. (iii) Cross-length residual `{lcm > Lambda}`: an
`h_min`-recovery estimator in `O(nL)` (width-9 recovery is currently
unaudited) combined with `Psi_{lag1}`, or a sharper `N*` lower bound
at minimum-gap pairs. (iv) Out-of-class candidates (`Phi_L` decision
in `O(mL)`), unchanged.

**Branch and commit.** `research/506-s50-o7near-20261216`, based on
`origin/research/506-s50-o7spanaudit-20261215` at `417f0d10`
(`origin/optimal-noisy` at `8acd440d` not containing `417f0d10`, hence
merged first, already an ancestor via `aabd0010`); this note,
`verify_506_lemmaw_near.py`, and the O7 progress entry are committed
on it (signed; see branch history). Not merged into `optimal-noisy` or
`main` by this packet.

## Appendix: audit repairs (independent audit, 2026-12-16, `o7nearaudit`)

Applied inline above; details and verdicts in
[lemmaw-near-506-review.md](lemmaw-near-506-review.md) §0--§1.

- **R-NEAR-1.** The subsumption of Theorem SpanObs's `SN`/`PN_c` is
  narrowed to candidate-only subsets: SpanObs also allows read-dependent
  subsets, which are outside `NF` (Section 6, item 2). The threshold
  extension itself (from floors to all read-independent thresholds) is
  correct.
- **R-NEAR-2.** The DF trichotomy is narrowed: a tested threshold above
  the window is inert on the far event and does not by itself make a
  check unsound. A complete and sound DF check must have every tested
  threshold `>= p_g(w) - e^{-L/10}` and at least one
  `<= p_g(w) + e^{-L/10}`; separation is driven by the in-window
  coordinates. The earlier text claimed every tested threshold must lie
  in the window, which is too strong.
- **R-NEAR-3.** The far-conditional-mean condition
  `mu_g(w) - mu_S(w) > 2 eps_L sqrt(32/n)` is a sufficient condition
  (Hoeffding) for a separating threshold, not an exactly necessary one;
  §0's earlier constant `4` disagreed with §3.3's `2 sqrt(32)`. The exact
  constant is open.
- **R-NEAR-4.** `H2^{sl}` is defined to require a differing pair profile
  at a *tested* lag `1 <= k <= L-1` (the check sees only those lags).
- **R-NEAR-5.** The `h_min >= 1` simplification of (HMIN) is narrowed to
  moderate `L` (`L z0/u <~ 5 x 10^5`); for larger `L`, including the
  obstruction range of Sections 2--3, (HMIN) is a genuine restriction.
