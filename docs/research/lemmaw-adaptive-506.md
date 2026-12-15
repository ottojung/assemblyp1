# Lemma W by read-dependent shape selection: adaptive identification is
# statistically free, its `O(nL)` implementation is the wall; a proved
# `L <= 4` DNA separation (#506, milestone 2, leaf O7)

Status: **research note, two proved results (Theorem A: quantitative
adaptive identification at general `L`, conditional on a full-family gap;
Theorem B: a same/cross-length separation at `L in {2,3,4}` for all DNA
both-in-class pairs, with an `O(nL)` two-batch adaptive check) plus an
exact localisation of why the counting obstruction of
[lemmaw-shapes-506.md](lemmaw-shapes-506.md) does not extend statistically
to read-dependent selection.** Session 50, 2026-12-15, branch
`research/506-s50-o7adapt-20261215`, based on `origin/optimal-noisy` at
`222baaca`. It attacks gap-map leaf O7 (Lemma W route (b): data-adaptive
shape selection). It does **not** prove Lemma W in general, does not close
O7 (O7 stays **OPEN**, E27 keeps its label), proves no general lower bound,
and claims no milestone completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Open-leaf context: O7 in [m2-gap-map-506.md](m2-gap-map-506.md); Lemma W
in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0; the restricted shared
check `Psi^sharp` in [psound-selfcheck-506.md](psound-selfcheck-506.md)
(audited, no FAIL); route (a) candidate-only `O(1)` shapes closed
negatively in [lemmaw-shapes-506.md](lemmaw-shapes-506.md) (Theorem OBS,
audited with repairs R-A1–R-A5, re-audited R-B1/R-B2, second re-audited
R-C1–R-C3); full-family order-4 separation conditional on injectivity
(Theorem S), Theorem L4, and the cross-length factor-`L` obstruction in
[lemmaw4-506.md](lemmaw4-506.md) (audited PASS with repairs R1–R6);
identical-read-law characterisation Theorem R and the Theorem E pairs in
[psound-noncentral-506.md](psound-noncentral-506.md) (audited PASS with
repairs R-1–R-4).

Companion finite verifier:
[`verify_506_lemmaw_adaptive.py`](verify_506_lemmaw_adaptive.py)
(standard library only; integers and `Fraction`s only; no randomness; no
floating point; 968,981 exact checks, about 15 s).

Labels: **proved here**, **imported audited** (named note with independent
PASS audit, at that scope), **verified finite** (exact bounded
computation; listed instances only), **evidence**, conjectures labelled
**open**.

## 0. Result

Fix `L >= 2`, `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`t = log2(1/delta) >= 3` for `0 < delta <= 1/8`, `ti = ceil(max(3,t))`,
`G = 10^9`, and the dispatch ceiling
`U = max{u0 in [0,n+L+1] : G u0^4 ti <= nL}` (width9 §0).
A *shape* is `J subset [0,L-1]` with `0 in J`, `1 <= |J| <= 4`; there are
`N_sh = sum_{s=1}^4 C(L-1,s-1) <= 4L^3` shapes. For a circular DNA word
`w` of length `>= L` and pattern `p in {A,C,G,T}^J`, let
`counts_J(w)[p]` be the number of starts `t` (mod `|w|`) with
`w_{t+J} = p`, and `P^J_w = counts_J(w)/|w|` its normalised clean
`J`-profile. The noisy `J`-profile law of one uniform-start read is
`K^{tensor |J|} P^J_w` (pushforward through the coordinatewise channel).

A *two-batch adaptive `q`-shape check* (the class attacked here) reads a
first independent batch `R1` of `n1` reads and a second independent batch
`R2` of `n2` reads (`n1 + n2 = n`), computes a shape set
`F = F(g, R1)` with `|F| <= q` by a rule deterministic given
`(g, R1, L, ti, n)`, and then accepts or rejects `g` by a fixed factored
test on the empirical `F`-profiles of `R2` against the predicted
`F`-profiles of `g` (plus the length header `L <= |g| <= U`). The total
worst-case work, selection included, must be `O(nL)`; the check is
length-blind (it never uses `h` or `B`). The candidate may enter the
selection rule (per-candidate selection); a shared rule `F(R1)` is the
special case where it does not. Batch sizes are part of the check design;
below `n1 = ceil(n/2)`, `n2 = n - n1` (so `n1, n2 >= n/3` for `n >= 3`;
the promise scale below has `n >= 6`).

### Theorem A (adaptive identification; proved here, all `L`, conditional on a gap)

*Let `J`-profiles be as above, `N_tot = sum_J 4^{|J|} <= 256 N_sh` the
number of `(J,p)` coordinates, `S, g` DNA words of lengths `h, m >= L`,
and `gamma = max_{J,p} |(K^{tensor|J|} P^J_S)[p] -
(K^{tensor|J|} P^J_g)[p]|` the largest noisy order-`<=4` profile gap.
Suppose `gamma > 0`. Let the selector compute, from batch 1, the empirical
anchored `J`-profiles `Phat^1_J` (the pattern of each read at the offsets
`J`) for **every** shape `J`, and output the single coordinate
`(J*, p*)` of largest empirical deviation from the candidate prediction
`K^{tensor|J|} P^J_g` (ties broken by a fixed order). If*

```
3 n1 gamma^2 / 160 >= (ti+1) ln 2 + ln(2 N_tot),          (A-cond)
```

*then with probability at least `1 - 2^{-ti-1}` over batch 1 under the
truth `S`, the selected coordinate has true noisy gap at least `gamma/2`.
Consequently a batch-2 test at any threshold `< gamma/4` (e.g. the
computable lower bound of Theorem B) rejects `g` except with probability
`<= 2^{-ti-1}` more. The selector as stated costs `Theta(n1 N_sh) =
Theta(n1 L^3)` word operations (anchored evaluation: per read per shape
`O(|J|)`) and `Theta(N_tot) = Theta(L^3)` aggregate words — imported
audited materialisation bound, [lemmaw4-506.md](lemmaw4-506.md) §4.5 — so
Theorem A is a statistical statement, **not** an `O(nL)` Lemma W
predicate at general `L`.*

In particular the counting obstruction Theorem OBS does **not** extend
statistically to read-dependent selection: the all-moments selector above
is a concrete deterministic read-dependent rule that, whenever the full
order-`<=4` family separates the pair at scale `gamma` satisfying
(A-cond), selects a `q = 1` shape set separating them (§5 explains exactly
where the OBS union bound breaks for adaptive rules). At the promise
scale `n >= C N*` with `n1 = Theta(n)`, (A-cond) holds for every
same-length pair whose full-family gap is at the integrality scale
`gamma >= c/B` (binary moments: `2(14/15)^4/B`,
[lemmaw4-506.md](lemmaw4-506.md) §4.2, audited; profiles lose only a
factor `<= 128`, still `c/B`; the imported lower bound
`N*(B,L,2^{-ti}) >= c_B B^4 ti/L`, `c_B > 1/60000`, §1 below, dominates
`B^2 (ti + log L)` for `B > L` by the audited Theorem S algebra). The two
genuine barriers left are (i) the selection runtime `Theta(n1 L^3)` and
(ii) pairs on which the full family is blind (`gamma = 0`): no
both-in-class order-4-blind pair is known (binary census `h <= 20`,
`L = 5..12`, audited finite in [lemmaw4-506.md](lemmaw4-506.md) §3;
`L <= 4` every length by Theorem L4D below), but injectivity at general
`L, h` is **open**.

### Theorem B (proved same/cross-length separation at `L <= 4`, all DNA, both-in-class; proved here modulo imports)

*Let `L in {2,3,4}`, `B > L`, `0 < delta <= 1/8`, `ti` as above,
`C_0 = 10^30`, `lambda = 14/15`, `gamma_0 = lambda^4/(16 B U)`. Consider
DNA truths `S in C_506(L)` with `h = |S| <= B` and DNA candidates
`g in C_506(L)` with `L <= m = |g| <= U` (the length header rejects
`m > U` or `m < L`). The two-batch adaptive check with `q = 1` — batch 1
forms the empirical full-window pattern frequencies over all `4^L <= 256`
patterns and selects `w*` of largest deviation from
`K^{tensor L} P_g`, batch 2 tests the single pattern `w*` at threshold
`tau_2 = sqrt(10 (ti+6)/n2)` — is deterministic given the reads,
length-blind, worst-case `O(nL)`, and at `n >= C_0 N*(B,L,delta)`:*

- *(complete) if `g` is a rotation of `S`,
  `Pr[accept] >= 1 - delta` (in fact `>= 1 - 2^{-ti}`);*
- *(sound, both-in-class) if `g` is not a rotation of `S`,
  `Pr[accept] <= delta` (in fact `<= 2^{-ti}`).*

*The same statement holds in the `2^{-u}` form at `u = ti`. This is a
Lemma-W-shaped separation on the named class `L <= 4` (all of `C_506` at
those fixed lengths, binary and quaternary letters, same and cross
length, uniformly in `B > L` and `0 < delta <= 1/8`). It does not prove
Lemma W: `C_0` may depend on the fixed length bound `L <= 4` (the
cross-length factor-`L` loss of [lemmaw4-506.md](lemmaw4-506.md) §4.4,
audited, is absorbed because `L <= 4`), the `B = L` slice is excluded
(`B > L` is Lemma W's slice; the imported `N*` lower bound needs it),
and candidates outside `C_506(L)` are excluded (§6: profile-equal
out-of-class candidates exist by Theorem E and are accepted by any
profile check, so an unrestricted-candidate form needs a candidate-side
gate, which is open).*

The proof (§§2–4) is: Theorem L4D (no both-in-class pair at `L <= 4` has
equal normalised `D_L` laws; proved here from the imported audited
Theorem R), the integrality gap `>= 1/lcm(h,m) >= 1/(BU)`, the channel
contraction bound `>= (14/15)^L/(2^L lcm(h,m))` (eigenvalues of `K` are
`1, 14/15, 14/15, 14/15`), Bernstein in the audited form of
[lemmaw4-506.md](lemmaw4-506.md) §4.3, and the imported lower bound
`N* >= c_B B^4 t/L` with `c_B > 1/60000` (§1). The `C_0 = 10^30` chain is
checked exactly in verifier block [F].

**Cross-length, honestly.** Theorem B *does* include cross-length pairs
at `L <= 4`: there `lcm(h,m) <= hm <= BU` and `U^4 <= nL/(G ti)` give
`n gamma_0^2 >= const * ti * sqrt(C_0)` uniformly (§4), so the factor
`L <= 4` and the `U/B` growth are absorbed into the fixed-length constant
`C_0`. At general `L` the audited factor-`L` obstruction is unchanged:
uniformity in `L` is exactly what is lost, and no uniform-`C` cross-length
order-4 statement is proved here ([lemmaw4-506.md](lemmaw4-506.md) §4.4,
audited; the `1/lcm` scale is attained by the two-run family at gap
`4/lcm`, and whether both-in-class pairs with `lcm = Theta(B^2)` attain
it at general `L` is open there). Lemma W (uniform `C`, all `L`) remains
**OPEN**; O7 remains **OPEN**; E27 keeps its label.

## 1. Setting and imports (audited scopes)

Benchmark, read law, `C_506`, `N*`, `U`, Definition P/V and Lemma W are
as in [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§1 and
[composition3-promise-506.md](composition3-promise-506.md) §1–§3
(imported, audited). Truths: primitive circular DNA words of length
`h >= L >= 2` with singleton own-length `L`-spectrum fibre
(`C_506(L)`); reads: `n` iid oriented uniform-start length-`L` windows
under exactly `eps = 1/20` symmetric substitution
(`K(a,a) = 19/20`, `K(a,b) = 1/60`).

Imported audited inputs used, at their stated scopes:

- (I1) `N*(B,L,delta) >= c_B B^4 t/L` for `B > L`, `t = log2(1/delta)`,
  with `c_B = (ln 2)/(684 v_5)`, `v_5 = 45472/855`, hence
  `c_B > 1/60000` ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
  §7; audited context in [nstar-audit-506.md](nstar-audit-506.md) §1b;
  used identically in [lemmaw4-506.md](lemmaw4-506.md) §1(ii), audited).
  Verifier block [C] rechecks `c_B > 1/60000` from `ln 2 > 2/3`
  (from `e < 87/32`: `e^2 < (87/32)^2 = 7569/1024 < 8`; the series bound
  `e < 87/32` is elementary and is the same style as the audited
  `e > 65/24` bound of [lemmaw4-506.md](lemmaw4-506.md) block G(iv), used
  here for `ln 2 < 7/10`) and `ln 2 < 7/10` from `e > 65/24`
  (`2^10 < (65/24)^7`, integer check).
- (I2) Theorem R of [psound-noncentral-506.md](psound-noncentral-506.md)
  §3 (audited PASS with repairs R-1–R-4): distinct-length words with
  identical read laws have the longer word outside `C_506(L)`.
- (I3) Bernstein form of [lemmaw4-506.md](lemmaw4-506.md) §4.3 (audited):
  for iid summands `Z in [-1,1]` with `Var <= 1`,
  `Pr[|Zhat - EZ| >= tau] <= 2 exp(-n tau^2/(2 + 4 tau/3))
  <= 2 exp(-3 n tau^2/10)` for `tau <= 1`.
- (I4) Materialisation bound of [lemmaw4-506.md](lemmaw4-506.md) §4.5
  (audited): forming all empirical order-4 moments writes
  `Omega(N_sh)` words (`Omega(L^3)`); at `n = 1` this already exceeds an
  `O(nL) = O(L)` budget for `L >= 5`. No general lower bound against
  sketching selectors is claimed there or here.
- (I5) The dispatch facts `G U^4 ti <= nL` (definition of `U`) and, for
  `n >= (4/3) G B^4 ti/L` with `B > L`, `U >= B`
  ([composition3-promise-506.md](composition3-promise-506.md) X1',
  audited context; reproved in §4 from the definition).

Everything else is proved here or is finite (verifier).

## 2. The adaptive check class and the anchored estimator

For a read `Y` (length `L`) and shape `J`, `Y_J` is the subword at the
offsets `J`. The anchored per-read variable is
`Z_{J,p}(Y) = 1{Y_J = p}`, with `E[Z_{J,p}] = (K^{tensor|J|} P^J_w)[p]`
for truth `w`: the read start is uniform on `Z_{|w|}`, so the anchored
positions `start + J` are a uniform translate, and each coordinate passes
through `K` independently. `Z in {0,1}`, `Var <= 1/4 <= 1`, so (I3)
applies with the same constants as in Theorem S. (The start-averaged
variant of [lemmaw4-506.md](lemmaw4-506.md) §4.1 has the same mean; its
direct evaluation costs `sum_J (L - max J) = Theta(L^4)` per read —
verified finite instances in block [A] (`L = 5..12`:
`sum_J (L-maxJ) >= L^4/100`); the anchored estimator used here costs
`O(|J|)` per shape per read. Both are `omega(L)` per read at general `L`.)

A two-batch adaptive check in the sense of §0 with `q = 1` is determined
by: the split `(n1, n2)`, the selection rule (deterministic given
`(g, R1, L, ti, n)`), and the batch-2 threshold rule (a fixed function of
`(g, J*, n2, L, ti)`). Theorems A and B use the argmax-deviation selector
over respectively all `(J,p)` coordinates (general `L`) and all
full-window patterns `w in {A,C,G,T}^L` (`L <= 4`, where the full window
is itself a shape of size `L <= 4`).

## 3. Proof of Theorem A (identification)

Let `E_{J,p}` be the true noisy mean under `S` and
`pred_{J,p} = (K^{tensor|J|} P^J_g)[p]`. Batch-1 empirical means
`Zhat^1_{J,p}` satisfy, by (I3) at `tau = gamma/4 <= 1` (note
`gamma <= 1` since profiles are distributions) and a union bound over
the `N_tot` coordinates,

```
Pr[max_{J,p} |Zhat^1_{J,p} - E_{J,p}| > gamma/4]
  <= 2 N_tot exp(-3 n1 gamma^2 / 160).
```

Under (A-cond) the right side is `<= 2^{-ti-1}`. On the complementary
event, let `(J0,p0)` attain `gamma`; the selected coordinate `(J*,p*)`
has empirical deviation at least that of `(J0,p0)`, hence at least
`gamma - gamma/4 = 3gamma/4`, so its true gap is at least
`3gamma/4 - gamma/4 = gamma/2`. Batch 2 is independent of batch 1 (hence
of `(J*,p*)`); at threshold `< gamma/4` it rejects whenever its own error
at `(J*,p*)` is `<= gamma/4`, an event of probability
`>= 1 - 2 exp(-3 n2 gamma^2/160)` by (I3). []

*Runtime of the stated selector.* Evaluating every anchored profile
costs, per read, `sum_J O(|J|) = Theta(N_sh)` word operations, i.e.
`Theta(n1 L^3)` total, and the aggregate counter vector has
`N_tot = Theta(L^3)` entries (at least the `Omega(N_sh)` words of (I4)).
Candidate predictions for all shapes cost `Theta(m N_sh)` direct
(`m <= U`); neither fits an `O(nL)` budget at general `L` (already at
`n = 1`, (I4)). This is an upper bound on this procedure plus the
imported output-size lower bound for materialising selectors; it is
**not** a lower bound against every `O(n1 L)` selector (§5).

*Corollary (statistical adaptive separation on the census range).*
Binary both-in-class same-length pairs with `L in [5,12]`, `h = m <= 20`
have profile gap `gamma >= (14/15)^4/2560 > 0`: the normalised moment
vectors differ (census, imported audited finite,
[lemmaw4-506.md](lemmaw4-506.md) §3) and a nonzero same-length normalised
binary-moment difference is `>= 2/h >= 1/10` (parity;
[lemmaw4-506.md](lemmaw4-506.md) §4.2, audited); a moment difference at
`J` forces a clean profile difference `>= (1/10)/2^{|J|} >= 1/160` at
`J` (the moment is a signed sum over the `2^{|J|}` binary patterns), and
the channel contraction of §4 (with `2^{|J|} <= 16` patterns) gives the
noisy profile gap `>= (14/15)^4/2560`. (A-cond) is `n1 gamma^2 >=
const(ti + log N_tot)` with `gamma` an absolute positive constant and
`N_tot <= 1024 * 12^3` bounded; since `n1 >= n/3 >= C_1 c_B B^4 ti/(3L)`
with `B >= L >= 5`, an absolute `C_1` (depending only on the fixed range
`L <= 12`, `h <= 20`) satisfies (A-cond) and the batch-2 analogue at
`n >= C_1 N*`. So adaptive `q = 1` selection separates these pairs
statistically at `C_1 N*`; the selector costs `Theta(n1 L^3)`, not
`O(nL)`. []

## 4. Proof of Theorem B

**Theorem L4D (DNA, `L <= 4`; proved here modulo (I2)).** *Let
`L in {2,3,4}`. There are no distinct rotation classes `[S] != [g]` of
primitive DNA words, both in `C_506(L)` (any lengths `h, m >= L`), with
equal normalised `D_L` laws `D_L(S)/h = D_L(g)/m`.*

*Proof.* If `h = m`, equal normalised laws give equal window multisets,
so `g` is in the own-length `L`-fibre of `S`, which is `[S]` since
`S in C_506(L)` — contradiction. If `h != m`, the noisy read laws agree:
`q_w(y) = sum_v (D_L(w)[v]/|w|) prod_i K(v_i, y_i)`. By (I2) the longer
of `S, g` is outside `C_506(L)` — contradiction. [] (Finite instances:
verifier block [E], all DNA necklaces `h <= 6`, `L = 2,3,4`.)

**Gap.** By L4D some pattern `w` has `p_S(w) != p_g(w)`,
`p_w = D_L(w)/|w|`. The difference is a rational with denominator
dividing `lcm(h,m)`: `|p_S(w) - p_g(w)| = |k|/lcm(h,m)` for an integer
`k != 0` (numerator `D_S(w) m - D_g(w) h` is divisible by
`gcd(h,m)`), hence `>= 1/lcm(h,m) >= 1/(hm)` (verified finite instances
in block [D]; the argument is the exact gap lemma form of
[lemmaw4-506.md](lemmaw4-506.md) §4.2, audited). The noisy gap at `w` is
`|((K^{tensor L}) v)[w]|` for `v = p_S - p_g`. Now
`K = (14/15) I + (1/60) J` (`J` all-ones): diagonal
`14/15 + 1/60 = 19/20`, off-diagonal `1/60`. `K` is symmetric with
eigenvalues `1` (on `1`) and `14/15` (on `1^perp`, multiplicity 3);
`K^{tensor L}` is symmetric positive with eigenvalues `>= (14/15)^L`.
Hence `||K^{tensor L} v||_2 >= (14/15)^L ||v||_2 >= (14/15)^L/lcm(h,m)`
(some coordinate of `v` is `>= 1/lcm` in absolute value), and
`||K^{tensor L} v||_inf >= ||K^{tensor L} v||_2 / 2^L`. With
`lcm(h,m) <= hm <= BU` (header: `m <= U`; truth: `h <= B`) and `L <= 4`,

```
gamma := max_w noisy gap >= (14/15)^L / (2^L BU) >= lambda^4/(16 BU) =: gamma_0,
lambda = 14/15.                                                          (4.1)
```

**Constant chain.** `t >= 3`, `ti = ceil(t) <= t+1 <= (4/3) t` (since
`t >= 3`; block [G]); `c_B >= 1/60000` by (I1); `N* >= c_B B^4 t/L`,
`B >= 3` (as `B > L >= 2`), `L <= 4`. At `n >= C_0 N*`, `C_0 = 10^30`:

- (B0) `C_0 c_B >= (4/3) G` (block [F]): then
  `nL >= C_0 c_B B^4 t >= (4/3) G B^4 t >= G B^4 ti` (using
  `ti <= (4/3)t`), and `B <= n` (since `B^4 t/L >= B` for `B >= 3, t >= 3`),
  so `B` is in the set defining `U`, i.e. `U >= B` (I5). Also
  `n >= C_0 (1/60000) 81*3/4 >= 6` (block [F]), so `n1, n2 >= n/3`.
- `U^4 <= nL/(G ti)` by definition of `U`, so
  `1/U^2 >= sqrt(G ti/(nL))` and, with `n1, n2 >= n/3`,
  `n_i gamma_0^2 >= lambda^8 sqrt(n G ti/L)/(768 B^2)` for `i = 1,2`.
  Using `n >= C_0 c_B B^4 t/L` and `t >= (3/4) ti`:
  `sqrt(n G ti/L)/B^2 >= ti sqrt(3 C_0 c_B G)/(2L)`, hence

  ```
  3 n_i gamma_0^2/160 >= lambda^8 ti sqrt(3 C_0 c_B G)/(81920 L).       (4.2)
  ```

- (B1) Batch-1 identification at `tau = gamma_0/4 <= 1`
  (`gamma_0 <= lambda^4/(16*3*3) <= 1/4`, block [F]): union bound over
  `4^L <= 256` patterns gives failure
  `<= 512 exp(-3 n1 gamma_0^2/160) <= 2^{-ti-1}` provided
  `3 n1 gamma_0^2/160 >= (ti+10) ln 2`. By (4.2) and
  `ti/(ti+10) >= 3/13` (`ti >= 3`), it suffices that
  `lambda^8 sqrt(3 C_0 c_B G) * 3/(81920 * 13 * L) >= ln 2`. Squaring
  and using `ln 2 < 7/10` (I1/block [C]), it suffices that
  `lambda^{16} * 3 C_0 c_B G * 9 >= (49/100) (81920 * 13 * L)^2` at the
  worst case `L = 4`, `c_B = 1/60000` — verified exactly (block [F],
  `C_0 = 10^30`). On the good event the selected `w*` has true gap
  `>= gamma_0/2` (same argument as Theorem A).
- (B2) Batch-2 error at `w*` at `tau = gamma_0/4`: failure
  `<= 2 exp(-3 n2 gamma_0^2/160) <= 2^{-ti-1}` provided
  `3 n2 gamma_0^2/160 >= (ti+2) ln 2`; by (4.2) and
  `ti/(ti+2) >= 3/5` this follows from (B1)'s condition
  (`3/5 > 3/13` and `ti+2 < ti+10`). (Audit repair R-A1, 2026-12-15:
  the exponent was displayed as `(ti+1) ln 2` with `ti/(ti+1) >= 3/4`;
  `2 exp(-x) <= 2^{-ti-1}` needs `x >= (ti+2) ln 2`, and
  `ti/(ti+2) >= 3/5` for `ti >= 3`. The theorem is unaffected: the
  corrected requirement is weaker than (B1)'s.)
- (B3) `tau_2 := sqrt(10(ti+6)/n2) <= 1` and `tau_2 < gamma_0/4`:
  `tau_2 <= 1` iff `n2 >= 10(ti+6)`; `n2 >= C_0 c_B B^4 t/(3L)
  >= C_0 t/8889`-scale chain (block [F] coefficient form with
  `B >= 3`, `L <= 4`, `ti + 6 <= (10/3)t`) holds at `C_0 = 10^30`.
  `tau_2 < gamma_0/4` iff `n2 gamma_0^2 > 160(ti+6)`; by (4.2)'s
  precursor `n2 gamma_0^2 >= lambda^8 ti sqrt(3 C_0 c_B G)/(1536 L)`
  and `ti/(ti+6) >= 1/3`, it suffices that
  `lambda^8 sqrt(3 C_0 c_B G)/(4608 L) > 160`, i.e.
  `lambda^{16} * 3 C_0 c_B G > 160^2 * 4608^2 * L^2` — verified exactly
  (block [F]).

**Completeness.** If `g` is a rotation of `S` then `m = h <= B <= U` (B0),
the header passes, predictions equal true means at every pattern, and
the batch-2 deviation at `w*` (independent of batch 2) exceeds `tau_2`
with probability `<= 2 exp(-3 n2 tau_2^2/10) = 2 exp(-3(ti+6))`
((I3) at `tau_2 <= 1`, (B3)) `<= 2^{-ti}` since
`3(ti+6) >= (ti+1) ln 2` (block [G]: `30(ti+6) >= 7(ti+1)` for
`ti >= 3`, using `ln 2 < 7/10`). And `2^{-ti} <= 2^{-t} = delta`.

**Soundness.** If `g in C_506(L)`, `L <= m <= U`, and `g` is not a
rotation of `S`: by (4.1) some pattern has noisy gap `>= gamma_0`
(Theorem L4D). On the batch-1 good event (failure `<= 2^{-ti-1}`) the
selected `w*` has true gap `>= gamma_0/2`; on the batch-2 good event
(failure `<= 2^{-ti-1}`) the empirical deviation from prediction is
`>= gamma_0/2 - gamma_0/4 = gamma_0/4 > tau_2` (B3), so the check
rejects. Acceptance probability `<= 2^{-ti} <= delta`. Header cases are
sure rejections and are correct: `m > U >= B >= h` or `m < L <= h` imply
`m != h`, so `g` is not a rotation of `S`. []

**Runtime.** `U` is computed by integer fourth root / binary search in
`O(log n)` word operations. Batch 1: one counter per pattern
(`4^L <= 256`), per read one hashed increment `O(L)`: `O(n1 L)`.
Candidate: `D_L(g)` by sliding windows `O(mL) = O(nL)` (`m <= U <= n+L+1`);
`K^{tensor L} P_g` is a `4^L x 4^L` matrix-vector product with
`4^L <= 256` (block [I]): `O(1)` at fixed `L <= 4` (exact rational
entries, denominators `<= 60^4`). Batch 2: one pattern frequency,
`O(n2 L)`. Total worst-case `O(nL)` for every `n >= 1` (for `n2 = 0` the
check rejects in `O(1)`; correctness is claimed only at
`n >= C_0 N*`). Deterministic given the reads (fixed tie-breaking);
length-blind (uses only `n, L, ti, g`, the reads, and `U(n,L,ti)`). []

## 5. Why Theorem OBS does not extend to read-dependent selection

Theorem OBS ([lemmaw-shapes-506.md](lemmaw-shapes-506.md), audited)
proves: for every fixed `q` and `L >= L_0^joint(q)` there is a class word
`g` (length `L^2`, simple) such that **for every fixed shape set `F`** of
at most `q` shapes there is a distinct class truth `S` with the same
joint profile as `g` on `union(F)`. The proof unions `Bad_F` over all
`F` (there are `<= (q+1)(4L^3)^q` of them) and uses that the candidate-only
rule commits to one `F` before seeing any reads from `S`.

For an adaptive rule the adversary would need a **single** `S` with
`Pr_{R1 ~ q_S}[S in P_{F(g,R1)}]` close to `1`, where
`P_F = {S' : joint profile of S' on union(F) equals that of g}` and
`F(g,R1)` is the rule's output on batch 1 drawn from `S`. The OBS union
bound gives no such `S`: the pools `P_F` for different `F` are different
subsets of the simple-necklace pool `G`, and the counting only shows each
pool is large (in fact the proof shows `|P_F| >= 1` for the chosen `g`,
and a strengthening gives large pools, but large pools for different `F`
need not share any element besides possibly `g` itself). Worse for the
adversary, `F(g,R1)` is correlated with `S` through `R1`: a selector that
decodes batch 1 (the all-moments selector of Theorem A) outputs, with
probability `>= 1 - 2^{-ti-1}`, a coordinate where `S` and `g` genuinely
differ — i.e. it steers `F` into the complement of `P_F` whenever the
full family separates the pair. Formally: Theorem A exhibits, for every
full-family-separated pair with `(A-cond)` satisfied, a deterministic
read-dependent `q = 1` rule whose acceptance probability under `S` is
`<= 2^{-ti}`; hence **no** pair defeats *every* read-dependent rule
statistically on separated pairs, and any extension of OBS counting to
adaptive rules must use either full-family-blind pairs (`gamma = 0`;
none known in class, existence at large `L` open) or the runtime budget.

The runtime budget is where the wall is, precisely: the Theorem A
selector materialises `Theta(L^3)` aggregate words (I4) and costs
`Theta(n1 L^3)` anchored evaluations. No `O(n1 L)` selector is known.
Whether one exists — e.g. by structured sketching (weighted sums over
shapes computable by sliding-window recurrences in `O(L)` per read) with
a group-testing identification step — is **open**; no general lower bound
is proved here. (A failed attempt in this packet: geometric-weight
sketches `sum_J beta^{max J} Zhat_J` are `O(n1 L)`-computable by
recurrence, but a signal planted at lag `~L` is damped by `beta^L` while
the sketch noise from the remaining `Theta(L^3)` coordinates is
`Theta(L^{3/2}/sqrt{n1})`; at the promise scale the damped signal
`beta^L gamma` falls below the sketch noise for any fixed `beta < 1`,
and `beta -> 1` loses lag resolution. This is a heuristic obstacle to
that specific sketch family, labelled evidence, not a theorem.)

So the exact status of route (b) is: **statistically, read-dependent
selection defeats the OBS counting (Theorem A); computationally, the only
known selector costs `Theta(n1 L^3)`. Lemma W route (b) in `O(nL)` is
open, now localised to the selection algorithm (plus injectivity at
large `L`).** This is consistent with
[lemmaw4-506.md](lemmaw4-506.md) §4.5 (audited): materialising the full
empirical vector is not `O(nL)`; what Theorem A adds is that the
*information* needed for selection is present in batch 1 at the promise
scale — the obstruction is purely algorithmic.

## 6. Scope boundaries (what Theorem B does not cover)

- **General `L` (uniform `C`).** Theorem A is conditional on
  full-family separation; injectivity of the order-`<=4` profile map on
  `C_506(L)` at general `L, h` is open (binary census `h <= 20` audited
  finite; quaternary beyond screens open). Uniform-in-`L` cross-length
  separation loses exactly the audited factor `L`
  ([lemmaw4-506.md](lemmaw4-506.md) §4.4): Theorem B absorbs it only
  because `L <= 4` is fixed. Lemma W's absolute `C` remains open.
- **`B = L` slice.** Excluded: (I1) needs `B > L`. At `L <= 4`, `B = L`
  forces `h = m = L` (finitely many words per `L`); a separate argument
  via the imported scale `N*(L,L,delta) = Theta(L(t + ln L))`
  ([lemmaw4-506.md](lemmaw4-506.md) §1(iii), audited) is plausible but is
  **not** proved here.
- **Candidates outside `C_506(L)`.** Theorem B requires `g in C_506(L)`.
  Profile-equal out-of-class candidates exist for every `L`: by
  Theorem E of [psound-noncentral-506.md](psound-noncentral-506.md)
  (audited), e.g. at `L = 2`, `S = A^3 C^4 in C_506(2)` and primitive
  `g = A^4 C^3 A^2 C^5 notin C_506(2)` have `D_2(g) = 2 D_2(S)`, hence
  identical read laws (verifier block [H]: primitivity, the doubling,
  `S`'s singleton fibre over all `4^7` DNA words). Every profile-based
  check (including Theorem B's) accepts such a `g` under `S` with its
  completeness probability. Rejecting them needs a candidate-side gate
  (e.g. the width-`L` fibre predicate `Phi_L` of
  [psound-noncentral-506.md](psound-noncentral-506.md) §4, whose `O(mL)`
  decision is open there). Lemma W's clause (ii) as stated in
  [b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0 quantifies over all
  `g` with `L <= |g| <= U`; the both-in-class form proved here matches
  the scopes of Theorem S, Theorem L4 and Theorem OBS. The
  unrestricted-candidate form is **not** addressed by Theorem B.
- **Order `>= 5` / span statistics.** Not used; Theorem A is stated for
  the order-`<=4` family. Nothing here rules out growing-order adaptive
  selectors.

## 7. Finite verifier

`python3 docs/research/verify_506_lemmaw_adaptive.py` (968,981 exact
checks, about 15 s; integers/`Fraction`s only):

- [A] Shape counts `N_sh(2..5,20) = 2,4,8,15,1160`; `N_sh(L) = 2^{L-1}`
  for `L <= 4`; start-averaged costs `sum_J (L-maxJ) >= L^4/100`,
  `L = 5..12` (the `Theta(L^4)` per-read direct-evaluation instance of
  §2).
- [B] `E[f|A] = 19/20 - 1/60 = 14/15`; `(15/14)^8 < 2`;
  `(14/15)^4 = 38416/50625 > 3/4`; `(14/15)^16 > 1/4`.
- [C] `ln 2 < 7/10` via `(65/24)^7 > 2^10`; `ln 2 > 2/3` via
  `8*1024 > 87^2`; `c_B = (ln2)/(684 v_5) > 1/60000` with
  `v_5 = 45472/855` (import (I1) constant rechecked).
- [D] Gap-lemma instances: over binary necklaces `h <= 7` (all
  `L = 2,3,4` moments) and DNA necklaces `h <= 5` (all `L = 2,3,4`
  profiles), every nonzero normalised difference is `>= 1/lcm(h,m)`
  (and `>= 2/h` same-length binary moments). Instances of the analytic
  gap argument of §4, not a substitute for it.
- [E] Theorem L4D instances: over all DNA words of each length `h <= 6`
  grouped by `D_L` multiset (`L = 2,3,4`), no two class necklaces
  (fibre = rotations, any lengths `<= 6`) share a normalised `D_L` law.
- [F] The `C_0 = 10^30` chain of §4: (B0) `C_0 c_B >= (4/3)G`;
  `n >= 6`; (B1) `lambda^{16} 3 C_0 c_B G 9 >= (49/100)(81920*13*4)^2`;
  (B3) coefficient form for `tau_2 <= 1`; (B2)
  `lambda^{16} 3 C_0 c_B G > 160^2 4608^2 4^2`; `gamma_0 <= 1/4`.
  All with `c_B = 1/60000`, `G = 10^9`, `lambda = 14/15`, worst case `L = 4`.
- [G] Exponent algebra: completeness `23 ti >= -173` form;
  `ti <= (4/3)t` endpoint; `ti/(ti+10) >= 3/13`, `ti/(ti+6) >= 1/3`,
  `ti/(ti+1) >= 3/4` endpoint forms.
- [H] Theorem E instance at `L = 2, t = 3` (§6): lengths `7/14`,
  primitivity, `D_2(g) = 2 D_2(S)`, distinct necklaces, `S`'s fibre over
  all `4^7` DNA words is its rotation set.
- [I] Runtime integers: `4^L <= 256`, `(4^L)^2 <= 65536` for `L <= 4`.

## 8. Ledger

**Question.** At exactly `epsilon = 1/20`, can Lemma W be attacked by
read-dependent (data-adaptive) shape selection — batch 1 chooses `O(1)`
order-`<=4` shapes from the reads, batch 2 tests the candidate on them,
worst-case `O(nL)`, length-blind, deterministic given the reads — either
by a proved same-length separation at the `B`-scaled rate for a named
class, or by showing the candidate-only counting obstruction (Theorem
OBS) extends to read-dependent rules?

**Result.** Both horns, at stated scopes. (1) Theorem A (proved here):
the all-moments adaptive selector identifies a separating coordinate
whenever the full order-`<=4` family separates at scale `gamma`
satisfying (A-cond) — in particular at the promise scale for
integrality-separated pairs — so OBS counting does **not** extend
statistically; the selector costs `Theta(n1 L^3)` time and
`Theta(L^3)` aggregate words, not `O(nL)`. (2) Theorem B (proved here
modulo audited imports (I1)–(I3), (I5)): at fixed `L in {2,3,4}`, for all
DNA both-in-class pairs (same and cross length), uniformly in `B > L`
and `0 < delta <= 1/8`, the two-batch adaptive check with `q = 1` is
complete and sound at `n >= 10^30 N*` in worst-case `O(nL)`. Cross-length
at general `L` still loses the audited factor `L` (uniformity in `L` is
genuinely lost); the `B = L` slice and unrestricted (out-of-class)
candidates are not covered. Lemma W in general and O7 remain **OPEN**;
E27 keeps its label. No other leaf is upgraded.

**Epistemic class.** Theorems A, B, L4D and the gap/contraction chain:
proved here (exact rational/integer arithmetic; constants in verifier
blocks [F]/[G]). Imports (I1)–(I5): audited at the scopes cited.
Census-range corollary: statistical separation conditional on the audited
finite census of [lemmaw4-506.md](lemmaw4-506.md) §3. Gap-lemma and L4D
instances, Theorem E instance: verified finite (blocks [D]/[E]/[H]).
Non-extension of OBS: proved for the stated selector class (Theorem A);
the `O(n1 L)` selector existence question and large-`L` injectivity are
**open** (sketch obstacle in §5 is labelled heuristic evidence only).
Not Lean. Not a general lower bound.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon = 1/20`; Lemma W quantifiers of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0 (`B > L`, `L <= |g| <= U`,
failure `2^{-u}`; here run at `u = ti` for general `delta`); Theorem B
candidates restricted to `C_506(L)` (both-in-class matching Theorem
S/L4/OBS scopes); imports (I1)–(I5) above.

**Evidence.** §§2–4 proofs; `verify_506_lemmaw_adaptive.py` (968,981
exact checks): [A] shape counts/start sums, [B] eigenvalue facts,
[C] `ln 2` bounds and `c_B`, [D] gap instances, [E] L4D instances,
[F] the `C_0 = 10^30` chain, [G] exponent algebra, [H] Theorem E
instance, [I] runtime integers.

**Failed approaches.**
- Extending the OBS pool counting to adaptive rules: blocked by
  self-consistency — pools `P_F` for different `F` need not share an
  element, and Theorem A's decode-style selector steers `F` using
  batch-1 information correlated with the truth, so no single partner
  `S` defeats it on separated pairs (§5). The obstruction relocates to
  selection runtime; this packet does not claim a general `Omega(nL)`
  selection lower bound.
- Geometric-weight sketch selection in `O(n1 L)`: signal at lag `~L`
  damped by `beta^L` below the `Theta(L^{3/2}/sqrt{n1})` sketch noise
  (§5; heuristic obstacle for that family, not a proof).
- Unrestricted-candidate strengthening of Theorem B: refuted for
  profile checks by the Theorem E instance (block [H]) — a
  profile-equal out-of-class candidate is accepted with completeness
  probability; needs a candidate-side fibre gate (open, §6).
- Binary-moment route via imported Theorem L4 was superseded during the
  packet by the direct DNA `D_L`/pattern-profile argument (Theorem L4D),
  which needs no Walsh inversion and covers quaternary words.

**Recommended next packet.** The live Lemma W route (b) residue is now
exactly: (i) an `O(nL)` selection algorithm (sketching/group-testing with
proved identification at the promise scale) or a model-precise
impossibility theorem for `O(nL)` selectors; (ii) injectivity of the
order-`<=4` profile map on `C_506(L)` at general `L, h` (a blind pair or a
determination theorem); (iii) the `B = L` slice at `L <= 4` via the
imported `N*(L,L,delta)` scale; (iv) out-of-class candidates via an
`O(mL)` candidate-side fibre gate. Any of (i)–(ii) must also face the
general-`L` cross-length factor-`L` obstruction.

**Branch and commit.** `research/506-s50-o7adapt-20261215`, based on
`origin/optimal-noisy` at `222baaca`; this note,
`verify_506_lemmaw_adaptive.py`, and the §O7 progress entry are committed
on it (signed; see branch history). Not merged into `optimal-noisy` or
`main` by this packet.
