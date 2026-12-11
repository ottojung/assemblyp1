# A composite self-check for the R2 branch relative to `N*` (#506)

Status: **research note, partial result, independently audited** in
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md): the
two-point Bhattacharyya bound (Theorem 2.6, `C0 = 6`), the `O(nL)` membership
check, the length-cap obstruction and Theorems 4.1/4.2 pass (some with small
repairs: Lemma 2.2 states its test with `P`/`Q` interchanged; `2u/(u-2)` is
not the sharp threshold). **Failures and repairs:** the exact-window-count
refutation fails as stated, because `n_q >= C0 N*` is not shown (it needs an
upper bound on `N*`); Prop. 4.3 needs a factor `5` in `N*` for the `u -> u+1`
shift, reconciliation of the internal exponent with `VERIFY_u`, and an
ABSTAIN guard for `L < 400`. Earlier status: **research note, partial
result, not audited**, session 49,
2026-12-11, branch `research/506-s49-compchk-20261211`
(base `origin/optimal-noisy` at `f259ed25`). No Lean formalization, no
manuscript claim, no milestone completion. Milestone 2 remains open.

This note answers the three questions of the packet on the R2
middle-band branch. The short answers are:

* **(1) Pairwise, relative to `N*` itself: PROVED here, no `(US)`
  needed.** The exact divergence is the Bhattacharyya divergence
  `D(q_S,q_T) = -ln sum_y sqrt(q_S(y) q_T(y))` (the `s = 1/2` Chernoff
  exponent), not `KL`. At `n0 = N*(B,L,2^-u)` every class pair
  `|S|,|T| <= B` satisfies `n0 * D >= (u-2) ln 2 / 2`, and the
  pair-knowing Bayes test therefore has both errors `<= 2^-u` already
  at `n >= 6 N*`, with the absolute constant `C0 = 6` for all `u >= 3`.
  A `KL` lower bound on `N*` also holds (and improves the Pinsker
  bound (2.1) of the mbcheck note for `u >= 5`), but `KL` alone does
  not imply the Bayes-test conclusion: `min KL / D` is unbounded for
  general finite laws (Sec. 2.4, finite check in the verifier).
* **(2) Candidate `g` outside the home class: class membership is
  checkable in `O(nL)` deterministically; `|g| <= B` is not.**
  Checks (V1)-(V3) force any returned `g` to be a simple-spectrum
  member of `C_506` at zero statistical cost (Sec. 3.1). No
  length-only cap `phi(|g|,n,L,u)` can certify `|g| <= B` (Sec. 3.2,
  proved here along m-sequences): completeness forces the cap to pass
  home lengths `h ~ 6L/5` at `n = 192 h^4 u/L`, and at the same
  `(n,L,u)` the `B = L` promise already holds, where the same length
  must be rejected. (P-sound) therefore needs a separate
  decoder-length statement (LEN) for the event `|g| > B`, stated
  exactly in Sec. 4.5. It is **open**, and not refuted for
  decoder-produced simple candidates.
* **(3) The composite step: information-theoretically proved with
  `B` known, in `O(nL)` length-blind form OPEN.** With `B` given, an
  unrestricted test exists at `C0 = 1` (Sec. 4.1, proved here from
  the definition of `N*`). With a list of `M = O(1)` rivals containing
  the truth, all of length `<= B`, pairwise Bayes tests work in
  `O(nL)` *conditional on the evaluation interface `(O3)`* (Sec. 4.2).
  The exact GLR over all rivals of length `<= Bcap(n)` costs
  `O(4^{Bcap} n L)` with `(O3)` (Sec. 4.3; an upper bound on the
  fastest known exact cost, **not** a lower bound). Candidate-only
  score tests and exact-window-count tests are refuted (Sec. 4.4,
  the second along m-sequences at the R2 scale). The exact missing
  statements are (LEN) and (COMP) in Sec. 4.5. Definition P for R2
  outright is **not proved**.

Sources read: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, Definition V/`VERIFY_u`, the obstruction family);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with its audit (Theorem 6.1, the R2 decoder on `W_band`; Lemma 1.3,
m-sequences in `W_band`);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Theorem 3.1'',
`X1'`-`X5'`, `X2'(c)` stability);
[composition2-promise-506.md](composition2-promise-506.md) with
[composition2-audit-506.md](composition2-audit-506.md);
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
with [nstar6-audit-506.md](nstar6-audit-506.md),
[nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md)
with [nstar7-audit-506.md](nstar7-audit-506.md),
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md) (Lemma A, Proposition 4.1
`p_S != p_T` cross-length, Theorem 4 spread case);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
Sec. 7 (`X5(2)`) and
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`, `10^-8 L(t+ln L) <= N*(L,L) <= 15000 L(t+ln L)`).
The mbcheck note `regime-r2-promise-check-506.md` on branch
`research/506-s49-mbcheck-20261211` (unverified) and the compose3 note
on `research/506-s49-compose3-20261211` at `11c86b7` (now integrated
as `composition3-promise-506.md`) were read; where their claims are
used they are re-derived or cited to their audits. In particular the
`(US)` threshold discussion of mbcheck Secs. 2.3, 4, 5, 6 and its
necessary condition (2.1) are addressed in Sec. 2 below.

Companion finite verifier:
[`verify_506_r2_composite.py`](verify_506_r2_composite.py)
(standard library only; exact `Fraction`/integer arithmetic except the
explicitly labelled floating-point blocks).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Two-point bound at `N*` with Bhattacharyya `D`, constants, `C0 = 6` pairwise Bayes | **PROVED here** (Sec. 2) |
| 2 | `KL` form of the two-point bound; improvement of mbcheck (2.1) for `u >= 5`; `KL` alone insufficient in general | **PROVED here** (Sec. 2.2, 2.4; finite floats in verifier block 2) |
| 3 | (V1)-(V3) force `g in C_506` simple, `O(nL)`, deterministic | **PROVED here** (Sec. 3.1; decoder imported audited) |
| 4 | Any length-only check `phi(|g|,n,L,u)` certifying `|g| <= B` | **REFUTED here** (Sec. 3.2) |
| 5 | Decoder-length statement (LEN) for `|g| > B` | **OPEN** (exact statement Sec. 4.5) |
| 6 | Composite test with `B` known, unrestricted work, `C0 = 1` | **PROVED here** (Sec. 4.1) |
| 7 | List/Euler-circuit composite, `M = O(1)`, all lengths `<= B`, truth in list, conditional on `(O3)` | **PROVED here conditional** (Sec. 4.2) |
| 8 | Score-only self-check (universal form) | **REFUTED exactly** at `L = 2` (Sec. 4.4a; scope caveat stated) |
| 9 | Exact-window-count-only self-check at the R2 scale | **REFUTED here** along m-sequences (Sec. 4.4b) |
| 10 | `O(nL)` length-blind composite test for all decoder outputs | **OPEN** (Sec. 4.5); fastest known exact GLR cost in Sec. 4.3, no lower bound proved |
| 11 | Definition P for R2 outright | **NOT PROVED** (reduces to (LEN) + (COMP)) |

## 1. Setting

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` primitive circular words,
`h = |S| >= L >= 2`, singleton own-length `L`-spectrum fibre;
`p_S` the length-`L` window law, `q_S = K^{tensor L} p_S` the read
law; `n` iid uniform-start oriented reads; estimator gets neither
`h` nor `B`; `t = log2(1/delta)`, integer exponent `u >= 3` with
`delta = 2^-u` in Definition P.

```
N*(B,L,delta) = inf{ n integer : some (randomized, unrestricted,
    B,L,delta-dependent) estimator has sup_{S in C_506, |S|<=B}
    Pr[output not a rotation of S] <= delta }.
```

The home class is the audited `WinSep` band (middle-band3
Definition 1.2)

    W_band = {S in C_506 : L >= 400, 6L/5 <= |S| < K,
              Hamming(W_x,W_y) >= 2L/5 - 1 for all x != y},

`K = ceil(L sqrt(V^L))`, `V = 3307/3136`. The R2 decoder `E`
(middle-band3 Theorem 6.1, audited) on `W_band` at
`n >= 192 B^4 u/L` (`B >= |S|`) returns the exact window multiset in
`O(nL)` work with error `<= 2^-u`. The branch skeleton studied here
is the mbcheck Sec. 3.1 skeleton, restated self-containedly:

1. Guard `n < L`: `ABSTAIN`.
2. Run `E`; on failure token `ABSTAIN`. Otherwise `E` returns
   `(g, M)`, `M` a multiset of `L`-mers from the winning block.
3. Deterministic checks (V1)-(V3) (Sec. 3.1). On failure `ABSTAIN`.
4. Data test `Psi(Y_1..Y_n, g, u)`. Return `(g,M)` iff it accepts.

Interface `(O3)` (middle-band-certified audit Sec. 6.5): an exact
`O(L)`-per-read word-RAM evaluation of `q_g(y)` for branch-produced
`g`, including finite-word precision sufficient for the signs of
likelihood sums used. `(O3)` is **open**; nothing below assumes it
except where stated.

Definition P is quoted in composition3 Sec. 3.2 (audited): a branch
with `VERIFY_u` (Definition V) is promise-certified with `C0, c_q`
if (P-complete) holds on `H_q` at `N_q <= c_q N*`, and (P-sound)
holds for all `S` with `|S| <= B` at `n >= C0 N*(B,L,2^-u)`:
`Pr[verified (g,C), g not a rotation of S] <= 2^-u`.

## 2. Q1: the two-point bound at `N*`

### 2.1 Affinity lemmas

For laws `P, Q` on a finite set write
`rho(P,Q) = sum_y sqrt(P(y)Q(y))` (affinity),
`D(P,Q) = -ln rho(P,Q) >= 0` (Bhattacharyya divergence, the
`s = 1/2` Chernoff exponent `phi(1/2)`), and
`TV(P,Q) = sup_A |P(A)-Q(A)| = (1/2) sum_y |P(y)-Q(y)|`.

**Lemma 2.1 (Bretagnolle-Huber form; proved here).**
`TV(P,Q) <= sqrt(1 - rho(P,Q)^2)`. Hence for tensor powers, with
`D = D(P,Q)`,
`TV(P^{tensor n}, Q^{tensor n}) <= sqrt(1 - e^{-2nD})`.

*Proof.* By Cauchy-Schwarz,
`sum |p-q| = sum |sqrt p - sqrt q| |sqrt p + sqrt q|
 <= sqrt(sum (sqrt p - sqrt q)^2) sqrt(sum (sqrt p + sqrt q)^2)
 = sqrt(2(1-rho)) sqrt(2(1+rho)) = 2 sqrt(1-rho^2)`.
For tensors `rho(P^{tensor n}, Q^{tensor n}) = rho(P,Q)^n`
(expand the product). `[]`

**Lemma 2.2 (Bayes test by affinity; proved here).** The test
"declare `P` iff `q(Y_1..Y_n) >= p(Y_1..Y_n)`, else `Q`" (ties
either way) has both errors `<= e^{-nD} = rho^n`.

*Proof.* Let `A = {y^n : q >= p}` be the set declared `Q`.
`P(A) = sum_A p <= sum_A sqrt(pq) <= rho^n`, since on `A`,
`sqrt(q/p) >= 1`, i.e. `sqrt(pq) >= p`. Symmetrically
`Q(A^c) <= rho^n`. `[]`

**Lemma 2.3 (necessity; proved here).** Let `e_n` be the infimum
over randomized tests of `max(err_P, err_Q)` for
`P^{tensor n}` vs `Q^{tensor n}`. Then
`1 - TV_n <= 2 e_n`; in particular `e_n <= 2^-u` implies
`TV_n >= 1 - 2^{1-u}` and `n D >= ((u-2) ln 2)/2`
(for `u >= 3`, in fact `2nD >= (u-2) ln 2 - ln(1-2^-u)`).

*Proof.* Any randomized test is an acceptance function
`phi in [0,1]` (prob. of declaring `P`); its error sum is
`1 - sum phi (p^n - q^n) >= 1 - TV_n`, so
`max >= (1-TV_n)/2`. If `e_n <= 2^-u` then
`TV_n >= 1 - 2^{1-u}`. Lemma 2.1 gives
`e^{-2nD} <= 1 - TV_n^2 <= 1-(1-2^{1-u})^2
 = 2^{2-u}(1-2^-u) <= 2^{2-u}`; take `-ln`. `[]`

Note only the valid direction `e_n >= (1-TV_n)/2` is used; no
equality `e_n = (1-TV_n)/2` is claimed (it is false for the
max-error criterion in general).

**Lemma 2.4 (`KL` corollary; proved here).**
`D(P,Q) <= min(KL(P||Q), KL(Q||P))/2`. Hence `e_n <= 2^-u` implies
`n * minKL >= (u-2) ln 2`.

*Proof.* `rho = E_P sqrt(Q/P) >= exp(E_P (1/2) ln(Q/P))
 = exp(-KL(P||Q)/2)` by Jensen (`ln` concave); similarly with
`P, Q` swapped. So `-ln rho <= KL/2` both ways. Combine with
Lemma 2.3. `[]`

Pinsker on the tensor law (mbcheck (2.1)) gives the additional
`n KL >= 2(1-2^{1-u})^2 <= 2`. Lemma 2.4 improves this for
`u >= 5` (there `(u-2) ln 2 >= 3 ln 2 > 2`); at `u = 3, 4` Pinsker's
bound is the larger of the two. Both are recorded; the bound used
for sufficiency below is Lemma 2.3, in terms of `D`.

### 2.2 Application to `N*`

**Lemma 2.5 (attainment and `D > 0`; proved here).** Fix
`B >= L >= 2`, `u >= 3`. The class `{S in C_506 : |S| <= B}` is
finite; distinct rotation classes in it have `D(q_S,q_T) > 0`.
The feasible set in the definition of `N*(B,L,2^-u)` is nonempty
and upward closed, so the infimum is a minimum `n0 >= 1`
(`X5(3)` gives `n0 >= 10^-8 L(u+ln L) > 0`).

*Proof.* Finiteness: at most `sum_{h=L}^B 4^h` words.
`D = 0` iff `rho = 1` iff `q_S = q_T`; `K^{tensor L}` is
invertible (`K` has eigenvalues `1, lambda`), so `q_S = q_T`
implies `p_S = p_T`. Same length: equal spectra + singleton fibre
=> rotations. Cross length: an audited fact
([nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
Proposition 4.1, audited PASS in
[nstar8-audit-506.md](nstar8-audit-506.md) Sec. 2.1): `p_S != p_T`
for distinct cross-length class truths (unique `L`-mer from
Lemma A forces `a = 1` and `T` a rotation of the imprimitive
`S^b`, contradiction). Nonemptiness: the finite class has a
positive minimum pairwise `D`; maximum likelihood over the class
errs with probability `<= |class| e^{-n D_min}` (Lemma 2.2 +
union bound), `<= 2^-u` for large `n`. Upward closure: ignore
extra reads. `[]`

**Theorem 2.6 (two-point bound at `N*`; proved here).** Let
`u >= 3`, `n0 = N*(B,L,2^-u)`. For every
`S, T in C_506` with `|S|, |T| <= B`, `T` not a rotation of `S`,

    n0 * D(q_S, q_T) >= ((u-2) ln 2)/2,                     (2.A)
    n0 * min(KL(q_S||q_T), KL(q_T||q_S)) >= (u-2) ln 2.      (2.B)

Equivalently `N* >= ((u-2) ln 2)/(2D)` and
`N* >= (ln 2) u / (3 minKL)` (using `(u-2) >= u/3` for `u >= 3`).

*Proof.* At `n0` an estimator `A*` (depending on `B`) has
sup-error `<= 2^-u` (Lemma 2.5). It induces a pair test:
declare `S` iff `A*` outputs a rotation of `S`. Both errors are
`<= 2^-u` (under `T`, outputting the `S`-class is an error).
So `e_{n0} <= 2^-u`; Lemma 2.3 gives (2.A), Lemma 2.4 gives (2.B) —
note (2.B) is also exactly Lemma 2.4 applied to this pair. `[]`

This is the precise form of the packet's observation: the
necessary condition is in terms of the symmetric affinity
divergence `D` (and, corollarily, `minKL`, asymmetrically the
minimum of the two directions). No absolute `kappa` and no
comparison with `c_B B^4 t/L` is used; the yardstick is `N*`
itself.

### 2.3 Pairwise sufficiency at `6 N*`

**Corollary 2.7 (pairwise oracle test; proved here).** Under the
hypotheses of Theorem 2.6, the Bayes test of Lemma 2.2 for the
known pair `(S,T)` at `n >= 6 n0` has both errors `<= 2^-u`.
The constant `C0 = 6` works for all `u >= 3` and is best possible
for this argument at `u = 3` (`C0 >= 2u/(u-2)`, maximized at
`u = 3`).

*Proof.* At `n >= 6 n0`, `nD >= 6 * ((u-2) ln 2)/2
 = 3(u-2) ln 2 >= u ln 2` iff `2u >= 6`. Lemma 2.2:
errors `<= e^{-nD} <= 2^-u`. `[]`

So the *pairwise* part of an R2 self-check needs no `(US)`, no KL
inventory (nstar6/nstar7/nstar8), and no balanced-second-moment
hypothesis (mbcheck Lemma 4.1): the pair is separated at the
`N*` scale by definition of `N*`, quantitatively via Lemma 2.3.
The test in Corollary 2.7 is an oracle: it knows both `q_S` and
`q_T` and uses threshold `1` on the likelihood ratio. Sec. 4 is
about removing the oracle.

### 2.4 Why `KL` alone does not suffice

Theorem 2.6(B) is a *necessary* condition. It does not imply
Corollary 2.7 through `KL`: sufficiency needs a lower bound on
`D` (or on Chernoff information `C >= D`), while (2.B) bounds
`minKL` below. For general finite laws `minKL / D` is unbounded:

**Proposition 2.8 (abstract; proved here, finite floats in
verifier block 2).** For integers `M >= 5`, `p = 1/M`,
`eta = p e^{-M}`, let on three points
`P = (1-p-eta, p, eta)`,
`Q = (1-p-eta, p e^{-M}, p(1-e^{-M})+eta)`.
Then `minKL(P,Q) -> 1` and `D(P,Q) ~ 1/M` as `M -> infinity`;
hence `minKL / D -> infinity` (verifier: ratio `> M/4` at
`M = 5,10,20,40,80`, float values `5.38, 9.63, 19.50, 39.50, 79.50`).

*Proof sketch.* `rho = (1-p-eta) + p e^{-M/2}
 + sqrt(eta (p(1-e^{-M})+eta))`, with the last two terms
`o(p)`; so `-ln rho = p + o(p)`.
`KL(P||Q) = pM + eta ln(eta/(p(1-e^{-M})+eta)) = 1 + o(1)`;
`KL(Q||P) = 1 + o(1)` similarly (dominant term
`p ln((p+eta)/eta) ~ pM`). `[]`

Therefore any argument of the form "`N* >= c u / minKL`, hence
the pairwise test works at `C0 N*`" is invalid for general laws;
the affinity form (2.A) is the exact needed statement. (For read
laws `|log(q_S/q_T)| <= L ln 57`, so this abstract ratio example
is not itself a read-law pair; whether `minKL/D` is uniformly
bounded over class read-law pairs is not proved here and is not
needed.) The mbcheck Lemma 4.1 balanced condition
`f'' <= a * kl` is one sufficient bridge from `KL` to Chernoff
`C`; Corollary 2.7 bypasses it by using `D` directly.

## 3. Q2: what `g` the branch may return

### 3.1 Class membership is checkable in `O(nL)`

Checks (restated from mbcheck Sec. 3.1, deterministic part proved
here):

* **(V1) shape:** `M` is a multiset of DNA `L`-mers, total
  `h_g = sum M(w)` in `[L, U]`, `U = max{u' : G u'^4 u <= nL}`
  the dispatch ceiling (composition3 `X1'`).
* **(V2) Eulerian:** the order-`(L-1)` spectrum multigraph with
  multiplicities `M(w)` is balanced and connected.
* **(V3) simple cycle:** every vertex has in-degree =
  out-degree = 1, all multiplicities 1, and the cycle spelling is
  a rotation of `g`.

**Proposition 3.1 (proved here).** (V1)-(V3) are decidable in
`O(h_g L)` word-RAM work, hence `O(nL)` under the guard `n >= L`
and `h_g <= U <= n+L+1`. Any `g` passing (V1)-(V3) is in
`C_506` with simple spectrum. Non-class decoder outputs are
rejected deterministically (zero statistical error).

*Proof.* Build the dictionary of `(L-1)`-mers (`h_g` entries,
`O(L)` hashing/comparison each): `O(h_g L)`. Walk the unique
cycle from any vertex (`O(h_g)` steps, spelling comparison
`O(h_g L)`). Pass conditions give: all `L`-windows distinct and
all `(L-1)`-mers distinct (vertices), one directed cycle;
Eulerian circuits of a simple directed cycle are unique up to
rotation, so singleton own-length fibre; a period would repeat
windows, so primitive; `h_g >= L` by (V1). Output size
`O(h_g L) = O(nL)`. `[]`

This is sufficient for R2 because `W_band` truths have simple
spectra (middle-band3 Lemma 1.4). A general singleton-fibre test
for branching spectra (BEST-theorem count) is not needed and not
claimed here.

### 3.2 `|g| <= B` is not checkable by length alone

**Lemma 3.2 (length-only caps cannot certify `|g| <= B`;
proved here).** There is no deterministic sub-check depending
only on `(|g|, n, L, u)` that (i) passes every home length at its
completeness scale and (ii) rejects every `|g| > B` at every
promise scale `n >= C0 N*(B,L,2^-u)`, for any fixed absolute
`C0`.

*Proof.* Use m-sequences (middle-band3 Lemma 1.3, audited):
for `q >= 4`, `h_q = 2^q - 1`, `L_q = floor(5 h_q/6)` there is
`g_q in W_band(L_q)` with `|g_q| = h_q >= 6L_q/5`. Fix `u = 3`
(the argument works for any fixed `u >= 3` with adjusted
constants) and `n_q = 192 h_q^4 * 3 / L_q`, the R2 completeness
scale at `B = h_q`. Completeness forces any length sub-check to
pass `(h_q, n_q, L_q, 3)` (else the branch never returns the home
candidate at its completeness scale).

At the same `(n_q, L_q, 3)` the `B = L_q` promise holds for
large `q`: by `X5(3)` (audited full-read sharp bound)
`N*(L_q,L_q,2^-3) <= 15000 L_q (3 + ln L_q)`, while
`n_q >= 192 (6L_q/5)^4 * 3 / L_q = 3 (248832/625) L_q^3`.
For `C0 = 6` the required inequality
`n_q >= 90000 L_q (3+ln L_q)`, divided by `3 L_q` and using
`ln L <= L`, reduces to the quadratic
`(248832/625) L^2 >= 90000 (1 + L/3)`, true at `L = 400` with
positive derivative there and increasing thereafter (verifier
block 5, exact `Fraction`s; for general fixed `C0` the same
asymptotic `L^2 >> ln L` argument applies for large `q`). But in the `B = L_q` scenario
soundness by length alone would require rejecting every length
`> L_q`, in particular `h_q > L_q` at `n_q`: contradiction. `[]`

Remarks. (a) The dispatch ceiling `U >= B` under the promise
(`X1'(3)`, composition3 audited) points the wrong way: `h_g <= U`
does not imply `h_g <= B`, and `B <= U` is all the promise gives.
(b) The decoder-length cap from the lower bound
`N*(B) >= c_B B^4 u/L` (`X5(2)`) gives only
`B <= (nL/(C0 c_B u))^{1/4} + L =: Bcap(n)` under the promise;
enforcing `|g| <= Bcap(n)` ensures both lengths are `<= Bcap(n)`
but `N*(Bcap)` may exceed `n/C0` (`X5(5)`, the uniform upper
bound, is open), so Theorem 2.6 at ceiling `Bcap` does not apply.
(c) The obstruction family `S_k` of the audited
middle-band-certified note (Lemma 3.1 there) has branching
spectra (multiplicities `> 1` / two outgoing types at the defect
vertex), so (V3) rejects it deterministically; no
simple-spectrum long near-collision family is exhibited in the
audited notes. Lemma 3.2 therefore does **not** refute a
data-dependent check for decoder-produced candidates; it shows
the `|g| > B` case cannot be disposed of by length alone.

## 4. Q3: the composite step

### 4.1 `B`-known information-theoretic test (proved)

**Theorem 4.1 (proved here).** Fix `B, L, u`. There is a
(computationally unrestricted, `B`-dependent) test `Psi_B` such
that for every `g, S in C_506` with `|g|, |S| <= B`:

* if `S` is a rotation of `g` and `n >= N*(B,L,2^-u)`,
  `Pr[accept] >= 1 - 2^-u`;
* if `S` is not a rotation of `g` and `n >= N*(B,L,2^-u)`,
  `Pr[accept] <= 2^-u`.

*Proof.* Let `A*` be an optimal estimator at
`n0 = N*(B,L,2^-u)` (Lemma 2.5); for `n > n0` ignore extra
reads. `Psi_B` accepts iff `A*` outputs a rotation of `g`.
Truth `g`: rejection is an `A*` error, `<= 2^-u`. Truth
`S != g`: acceptance means `A*` output the `g`-class, an error
under `S`, `<= 2^-u`. `[]`

So statistically the composite problem at fixed `B` is settled
at `C0 = 1`; the entire remaining difficulty is computational
(`O(nL)`) and length-blindness (`B` unknown). Two naive
length-blind variants fail for stated reasons: running `A*` at
ceiling `|g|` gives no soundness when `|g| > |S|` (no guarantee
at `n >= C0 N*(|S|)` for the larger ceiling); running at ceiling
`Bcap(n)` (Sec. 3.2(b)) gives no guarantee since
`n >= C0 N*(B)` does not imply `n >= N*(Bcap)`.

### 4.2 List/Euler-circuit version (conditional on `(O3)`)

**Theorem 4.2 (proved here, conditional).** Assume `(O3)`.
Let `List` be a list of `M >= 1` rotation classes, all of length
`<= B`, containing the truth `S` and the candidate `g` (promise,
not checked). Let `u' = u + ceil(log2 M)`. At
`n >= 6 N*(B,L,2^-u')`, outputting the argmax-likelihood member
of `List` (equivalently running all pairwise Bayes tests) is
correct with probability `>= 1 - 2^-u`. By `X2'(c)` stability
(5-fold majority, composition3 audited),
`N*(B,L,2^-u') <= 5^{ceil((u'-u)/2)} N*(B,L,2^-u)`, so
`C0 = 6 * 5^{ceil(ceil(log2 M)/2)}` suffices; for `M = O(1)` this
is absolute and the work is `O(M n L) = O(nL)` under `(O3)`.

*Proof.* Compute `sum_i log q_R(Y_i)` for each `R in List`
(`O(MnL)` by `(O3)`), output the maximizer. Under `S`, error
implies some `R != S` beats `S`, i.e. the pairwise Bayes test
`S` vs `R` errs; each such event has probability
`<= e^{-n D_{S,R}} <= 2^-u'` by Corollary 2.7 at exponent `u'`.
Union bound: `<= M 2^-u' <= 2^-u`. `[]`

Euler-circuit specialisation: if the decoder recovers the exact
spectrum `M_S`, rivals with that spectrum are exactly the Euler
circuits of `M_S` (BEST count; on a simple spectrum there is
exactly one rotation class, so `M = 1`). This does not discharge
the composite problem: (i) exact spectrum recovery off `W_band`
is not proved (Theorem 6.1 is on `W_band`, where the list is
already a singleton); (ii) rivals with a different spectrum are
not in the list at all; (iii) for branching spectra `M` can be
super-constant (factorial in branching), inflating both `C0`
and work. Theorem 4.2 is therefore a proved conditional piece,
not a self-check.

### 4.3 Exact GLR cost (upper bound; no lower bound claimed)

The statistically canonical composite test is the GLR/MLE over
all rivals `R` with `|R| <= Bcap(n)` (Sec. 3.2(b); under the
promise `B <= Bcap(n)`). The number of rivals is at most
`sum_{h<=Bcap} 4^h <= (4/3) 4^{Bcap}` (geometric series;
verifier block 7 checks small cases exactly). Evaluating one
likelihood costs `O(nL)` under `(O3)` and `O(n Bcap L)` naively
(sum over windows: `q_R(y) = (60^-L/|R|) sum_x 57^{matches}`).
Hence the fastest *known* exact GLR implementation costs
`O(4^{Bcap} nL)` with `(O3)`, `O(4^{Bcap} n Bcap L)` without,
`Bcap = Theta((nL/u)^{1/4})` — exponential in `n^{1/4}`.
**No lower bound is proved here**: no `Omega(nL log n)` or
superlinear lower bound for composite testing at the `N*` scale
is claimed, and a structure-exploiting `O(nL)` algorithm is not
ruled out. The statement "no `O(nL)` test exists" is not proved.

### 4.4 Refuted specific forms

**(a) Candidate-only score tests.** With `s_g = log q_g`,
`E_{q_S} s_g - E_{q_g} s_g = -KL(q_S||q_g) - (H(q_S)-H(q_g))`
(one line from `E_{q_S} log q_g = -H(q_S) - KL(q_S||q_g)`), so
the mean shift is not controlled by `KL` alone. Exactly at
`L = 2`: `g = 0011`, `S = 01` are both in `C_506(2)` (verifier
block 3, exhaustive DNA fibre checks) and
`T_g(y) = sum_{w in W_g} 57^{matches(y,w)}` (hence `s_g`) has
*exactly* the same law under `q_g` and `q_S` (exact `Fraction`
grouping), although `KL(q_S||q_g) = 0.5094...`,
`D = 0.1783...` (floats, verifier block 6, labelled). Every test
based on `s_g` alone therefore has zero power on this pair.
Scope caveat: this refutes the score-only test as a
uniform-in-`L` principle and any proof from `KL` alone; no
exact cancelling pair at `L >= 400` is exhibited here (the
one-`C` pair gap is large; composition3 audit Sec. 0 item 8).

**(b) Exact-window-count tests at the R2 scale (proved here).**
Let `g_L in W_band` be the m-sequence of Lemma 3.2's proof
(`h = 2^q-1`, `L = floor(5h/6)`, `h <= 2L`), `B = h`, `u = 3`,
`n = 192 h^4 * 3/L`. Let `N_hit = #{i : Y_i in W_{g_L}}` (the set
of distinct windows of `g_L`). For *any* truth law,
`p := Pr[Y in W_{g_L}] <= h (19/20)^L` (each
`q_R(w) <= (19/20)^L`, since each channel factor is `<= 19/20`).
Couple Bernoulli coordinates maximally: the total variation
between the `N_hit` laws under `q_{g_L}` and under any rival
`S_L` (e.g. `S_L = A^{h-1}C in C_506`, not a rotation of the
m-sequence by letter counts for `q >= 4`) is at most
`2 n h (19/20)^L <= 2 b_L` with
`b_L = 18432 L^4 (19/20)^L` (using `h <= 2L`,
`n <= 9216 L^3`). For `L >= 400` the ratio
`b_{L+1}/b_L = ((L+1)/L)^4 (19/20) < 24/25` (exact, verifier
block 4), so `b_L -> 0` geometrically. A test depending only on
`N_hit` that accepts `g_L` with probability `>= 7/8` at `n`
(completeness) therefore accepts under `S_L` with probability
`>= 7/8 - 2 b_L`, eventually `> 1/8`: count-only tests are not
`(P-sound)` at the R2 scale. (This refutes count-only tests;
tests using match counts/Hamming distances to windows are not
refuted here.)

**(c) Fixed-order marginal / sum-pattern tests.** The audited
nstar8 Theorem 4 proves a *pairwise* `KL >= c L/B^4` bound under
an explicit spread hypothesis `(S)` for a pair-specific
lower-order statistic; the audited nstar7 Sec. 7 variance bound
shows the naive sum-of-triples statistic has
`Var = Omega(L^2)` on a clustered family. A uniform composite
version would need the spread hypothesis proved for all class
pairs (the nstar8 conjecture: spread from Lemma A's segment
structure) plus an `O(nL)` search over patterns. Neither is
proved; no marginal composite test is claimed here.

### 4.5 The exact missing statements

**Statement (LEN) — OPEN.** There is an absolute `C0` such that
for all `L >= 400`, `B >= L`, `S in C_506` with `|S| <= B`,
`u >= 3`, `n >= C0 N*(B,L,2^-u)`:

    Pr[ decoder E with (V1)-(V3) returns g with |g| > B ] <= 2^-u.

(Non-class returns are already `0` by Proposition 3.1; only the
length event remains. Theorem 6.1 controls `E` only on
`W_band`, where `|g| = |S| <= B` on the success event.)

**Statement (COMP) — OPEN.** There are absolute `C0` and a
worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` such that
for all `L >= 400`, `B >= L`, `u >= 3`:

* (soundness) for all `S, g in C_506` with `|S|, |g| <= B`, `g`
  simple-spectrum, `g` not a rotation of `S`, and
  `n >= C0 N*(B,L,2^-u)`: `Pr_{q_S}[Psi accepts] <= 2^-u`;
* (completeness) for all `g in W_band`, `B >= |g|`,
  `n >= 192 B^4 u/L`: `Pr_{q_g}[Psi accepts] >= 1 - 2^-u`.

**Proposition 4.3 (proved here).** (LEN) + (COMP) (run at
exponent `u+1`, absorbing the factor `2` below into `C0` via
`X2'(c)`) imply (P-sound) for the R2 branch skeleton of Sec. 1
at `n >= C0' N*(B,L,2^-u)`, with (P-complete) on `W_band` from
Theorem 6.1 + Proposition 3.1.

*Proof.* On the bad event (verified `g` not a rotation of `S`):
split on `|g| > B` (probability `<= 2^-(u+1)` by (LEN)) and
`|g| <= B` (`g` simple by (V3); acceptance probability
`<= 2^-(u+1)` by (COMP)-soundness). Union bound `<= 2^-u`.
Completeness: run `E` and `Psi` at exponent `u+1`. Theorem 6.1
gives the correct `g` with `h_g = |S| <= B` with probability
`>= 1 - 2^-(u+1)` at `n >= 192 B^4 (u+1)/L <= 256 B^4 u/L`
(for `u >= 3`), which is `<= (256/c_B) N*(B,L,2^-u)`; (V1)-(V3)
pass on that event (`WinSep` => simple spectrum, middle-band3
Lemma 1.4); (COMP)-completeness at `u+1` accepts with
probability `>= 1 - 2^-(u+1)`. Intersection gives
`>= 1 - 2^-u`, and `192 B^4 (u+1)/L <= (256/c_B) N*` supplies
the `c_q` of Definition P. `[]`

(COMP) is sufficient, not necessary: the decoder-coupled
statement "Psi accepts only the decoder's own output" is
exactly (P-sound) itself. What is proved unconditionally is:
pairwise separation at `6N*` for every pair `<= B` (Corollary
2.7, no oracle beyond the laws), and composite separation at
`N*` with `B` known and unrestricted work (Theorem 4.1). The
gap is precisely: `O(nL)` computation + length-blindness +
the `|g| > B` decoder event. In particular the cross-length
`(US)` question (nstar8, audited OPEN) is **bypassed for the
pairwise part** but reappears inside (COMP)/(LEN) as a
computational/uniformity problem: a proof of (COMP) via
pairwise `KL >= kappa L/B^4` would need `(US)`, but (COMP)
itself is a statement about algorithms at the `N*` scale, not
about `kappa`.

## 5. Finite verifier

`python3 docs/research/verify_506_r2_composite.py` (4098 checks,
ends `all checks passed`) checks:

1. Two-point constants (exact): `3(u-2) >= u` (`u = 3..1000`,
   the `C0 = 6` condition), `(u-2) >= u/3`, and the dyadic
   identity/inequality `1-(1-2^{1-u})^2 = 2^{2-u}(1-2^-u)`
   (`u = 3..199`, `Fraction`).
2. Abstract `minKL/D` example (labelled floats): ratio
   `> M/4` at `M = 5,10,20,40,80` (values in Sec. 2.4).
3. Score blindness (exact): both `0011` and `01` in `C_506(2)`
   (exhaustive DNA fibre enumeration, `4^4` and `4^2` words),
   read laws normalise, grouped `T_g` laws identical
   (`{4: 1/900, 116: 29/450, 3364: 841/900}`).
4. Exact-window bound (exact): ratio
   `((L+1)/L)^4 (19/20) < 24/25` for `L = 400..2000`, and
   `b_1000 = 18432 * 1000^4 * (19/20)^1000 < 1`.
5. Length-cap arithmetic (exact): m-sequence relations
   `6L <= 5h`, `h <= 2L` for `q = 4..12`; quadratic endpoint +
   derivative at `L = 400` and spot values.
6. Pair `(0011,01)` divergences (labelled floats):
   `rho = 0.836651`, `D = 0.178348`, `KL(S||g) = 0.509402`,
   `KL(g||S) = 0.949802`; `D <= minKL/2` numerically.
7. Rival count (exact): `sum_{h<=B} 4^h <= (4/3) 4^B` for
   `B = 2..39`.

Finite checks are evidence for the finite instances; proof
claims are proved in the text.

## Ledger

* **Question.** (1) Exact two-point lower bound needed for R2
  (P-sound) at `n >= C0 N*`, without absolute-`kappa` `(US)`.
  (2) Can the branch check `g in C_506` with `|g| <= B` in
  `O(nL)`? (3) An `O(nL)` composite test at `C0 N*`, or a
  rigorous obstruction / exact missing statement.
* **Result.** (1) Proved: with `D` = Bhattacharyya divergence,
  `N* D >= ((u-2) ln 2)/2` for every class pair `<= B`
  (Theorem 2.6), hence pair-knowing Bayes errors `<= 2^-u` at
  `n >= 6 N*` (Corollary 2.7). The `minKL` form holds and
  improves mbcheck (2.1) for `u >= 5`, but `KL` alone is
  insufficient in general (Proposition 2.8). (2) Class
  membership (simple spectrum) checkable in `O(nL)`
  deterministically (Proposition 3.1); `|g| <= B` not checkable
  by any length-only cap (Lemma 3.2); the decoder-length event
  is the open statement (LEN). (3) Composite with `B` known
  proved at `C0 = 1` unrestricted (Theorem 4.1); list version
  proved conditional on `(O3)` (Theorem 4.2); exact GLR costs
  `O(4^{Bcap} nL)` with `(O3)` (upper bound, no lower bound);
  score-only and exact-window-count-only forms refuted
  (Sec. 4.4). The `O(nL)` length-blind composite test is open;
  exact missing statements (LEN)+(COMP) in Sec. 4.5, which
  together with the proved pairwise bound give (P-sound)
  (Proposition 4.3). Definition P for R2 is not proved.
* **Epistemic class.** Proved analytical results (Sec. 2,
  Sec. 3, Theorems 4.1-4.2 conditional as stated, Proposition
  4.3) building on audited imports at their stated scopes;
  exact finite computations (verifier blocks 1,3,4,5,7 and
  labelled floats in blocks 2,6); explicit open statements.
  No Lean, no lower bound on `N*` beyond the two-point
  necessity in Theorem 2.6, no milestone completion.
* **Assumptions.** `#506` scope lock; `eps = 1/20`;
  Definition P/V of composition3 (audited); Theorem 6.1 on
  `W_band` (audited); `X5(2)`, `X5(3)`, `X2'(c)` (audited);
  nstar8 Proposition 4.1 for cross-length `p_S != p_T`
  (audited); `(O3)` only where explicitly conditional.
* **Evidence.** Proofs in Secs. 2-4;
  `verify_506_r2_composite.py` (4098 checks); audited notes
  cited at section level.
* **Failed approaches.** Comparing a `B`-scaled threshold with
  `c_B B^4 t/L` and demanding absolute-`kappa` `(US)`
  (unnecessary for the pairwise part; bypassed by Theorem 2.6);
  deriving Bayes sufficiency from a `KL` lower bound on `N*`
  (false in general, Proposition 2.8); length-only caps for
  `|g| <= B` (Lemma 3.2); candidate-only score tests
  (Sec. 4.4a); exact-window counts (Sec. 4.4b); uniform-mixture
  and Euler-list composites without spectrum-recovery and
  length control (Sec. 4.2); claiming a superlinear lower bound
  for composite testing (not proved; GLR cost in Sec. 4.3 is an
  upper bound on the fastest known exact method).
* **Recommended next packet.** Prove (LEN) for the R2 decoder
  (length of the majority spectrum off `W_band` at
  `n >= C0 N*`), and attack (COMP) via an `O(nL)` approximate
  likelihood for simple/`WinSep` candidates (nearest-window
  evaluation with worst-case caps) with a uniform fluctuation
  bound over rivals — equivalently, prove or refute `(O3)`
  restricted to branch-produced simple candidates, including
  precision. In parallel, the nstar8 spread-from-Lemma-A
  question remains the pairwise-`KL` route to `(COMP)`.
* **Branch and commit.** `research/506-s49-compchk-20261211`;
  this note and its verifier are committed on that branch
  (signed commits in the branch history).
