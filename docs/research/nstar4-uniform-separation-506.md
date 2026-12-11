# Uniform separation at 5% noise: same-length pairs at 1/h², and a k* = L family with only 1/L divergence (#506)

Status: **update: the same-length case for every `k*` is now proved, with a
different argument, in `nstar6-same-length-support-506.md` (audited in
`nstar6-audit-506.md`): `KL >= 8 lambda^4/h^2 >= 8 lambda^4 L/B^4`.** Earlier
status: **research note, partial result, independently audited** in
`nstar4-audit-506.md`, session 49, branch `research/506-s49-nstar4-20261211`.
**The audit found Theorem A's proof invalid**: the step that bounds the KL of
a mixture below by the weighted sum of per-component terms uses convexity in
the wrong direction. Theorem A is proved only for `k* <= 2` (same constant);
the same-length case with `k* >= 3` is **open**, and Proposition E's
cross-length bound has the same gap. Lemma B and Proposition C pass; the
upper bound of Theorem D passes and its lower bound is conditional on
Theorem A. The text below is the original note; read it with the audit.
The different-length case is not decided. The note also proves the exact form of the k* = L read-law
difference (Lemma B) and exhibits an explicit primitive singleton-fibre
family with k* = L whose divergence is only polynomial (Proposition C,
Theorem D), so that family is **not** a counterexample to the target.
No Lean formalization, no manuscript claim, and no claim that milestone 2
is complete.

Built on [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[nstar-scale-506.md](nstar-scale-506.md) (`847c9bd`),
[nstar2-separation-506.md](nstar2-separation-506.md) (`ceeb21a`) and their
audit [nstar-audit-506.md](nstar-audit-506.md) (`855561a`).  The
`nstar3` note (`docs/research/nstar3-uniform-separation-506.md` on
`origin/research/506-s49-nstar3-20261211`, `e89d97b`) is not on this
branch; its results are cited by branch and commit only, and its
`k*`-marginal counterexample is re-checked here.

## 1. Question and outcome

At exactly `eps = 1/20` symmetric substitution noise, for primitive
circular singleton-fibre truths `S, T` of lengths `L <= h, h' <= B`, the
frequency pre-filter leaves only pairs with proportional compositions
`c_T/h' = c_S/h`.  The uniform separation question is

> **(US)** Is `KL(q_S || q_T) >= c L / B^4` for all such pairs, with `c`
> independent of `L, B, h, h'`?

`k* = k*(S,T)` is the shortest window length at which the contiguous
window marginals of the two truths differ; `k* <= L` for distinct
singleton-fibre truths.  The packet asks to decide the `k* = Theta(L)`
case.  This note decides it for same-length pairs and leaves the
different-length case open:

| Case | Status here |
| --- | --- |
| `h = h'`, `P_S^{(L)} != P_T^{(L)}`, all `L >= 2`, any composition | **PROVED**: `KL >= lambda^2/h^2 >= lambda^2 L/B^4` (Theorem A) |
| `k* = L`, exact read-law difference | **PROVED**: `q_S - q_T = lambda^L A^{tensor(L-2)} D`, `A = I + (1/56) 11^T` (Lemma B) |
| explicit `k* = L` family, `h = 2L` | **PROVED** class members (Proposition C); `lambda^2/(4L^2) <= KL <= (28/15) log(57) / L` (Theorem D) |
| `h != h'`, general | **OPEN**; partial bound `lambda^2 g^2 |A|^2/(h^2 h'^2)`, `g = gcd(h,h')` (Proposition E) |

In particular, for every same-length pair with `k* = Theta(L)` the
uniform separation holds with the absolute constant `c = lambda^2 =
196/225`.  The natural `k* = L` family does not refute (US): its
divergence is at least `~0.22/L^2` and at most `~7.55/L`, while the target
at `B = 2L` is only `~1/(16 L^3)`.

## 2. Setting and notation

The 5% channel is `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, with
`lambda = 14/15`:

    K = lambda I + (1-lambda) Pi,   Pi = (1/4) 1 1^T,   1 - lambda = 1/15.

For a circular word `S` of length `h`, `p_S(w) = (1/h) #{x : W_x(S) = w}`
is its length-`L` window law and `q_S = K^{tensor L} p_S` its read law.
`P_S^{(k)}` is the length-`k` window law, `k*` the first `k <= L` with
`P_S^{(k)} != P_T^{(k)}`, and `D = p_S - p_T` the signed window
difference.  We write `U` for the uniform law on the alphabet and use the
constants `v5 = 45472/855`, `beta = 784/855` of the `nstar2` note.

The 5% channel is symmetric, so `K` is self-adjoint; it acts as the
identity on constants and as `lambda` on the sum-zero subspace.

## 3. Same-length pairs: a uniform 1/h² separation

**Theorem A.** Let `L >= 2`, let `h >= L`, and let `S, T` be primitive
circular words of the **same** length `h` with different length-`L`
window laws, `P_S^{(L)} != P_T^{(L)}` (no composition or singleton-fibre
hypothesis; in the benchmark distinct singleton-fibre truths always
satisfy this).  Then

    KL(q_S || q_T) >= lambda^2 / h^2 = 196/(225 h^2).

Consequently in the benchmark, for every same-length pair with
`h <= B`,

    KL(q_S || q_T) >= lambda^2 L / B^4,

so (US) holds with `c = lambda^2` on all same-length pairs, in
particular on all same-length pairs with `k* = Theta(L)`.

**Proof.**  Put `k = k* - 1`.  The length-`k` window marginals agree, so
the distribution `q_V` of the first `k` read letters is the same under
`S` and `T`.  For `v in Sigma^k` and a letter `c`, summing the read law
over the remaining `L-k-1` letters gives

    q_S(v,c) = (1/h) [ lambda B_S(v,c) + (1-lambda) C(v)/4 ],
    B_S(v,c) = sum_u M(u,v) n_S(u,c),
    C(v)     = sum_u M(u,v) n(u),
    M(u,v)   = prod_{i<k} K(v_i|u_i),

where `n_S(u,c)` is the number of length-`L` windows of `S` whose first
`k+1` letters are `(u,c)`, and `n(u) = sum_c n_S(u,c) = sum_c n_T(u,c)`.
Since `sum_c K(c|a) = 1`, `q_V(v) = C(v)/h`, and the conditional law of
the next letter is

    m_S(v) = (1-lambda) U + lambda B_S(v,.)/C(v).

Write `w_v(u) = M(u,v) n(u)/C(v)`; these weights sum to one and
`m_S(v) = sum_u w_v(u) [(1-lambda) U + lambda n_S(u,.)/n(u)]`.  By
convexity of `KL` and then the affinity bound `KL(P||Q) >= -2 log
rho(P,Q) >= 2(1-rho(P,Q))`,

    KL(q_S||q_T) = sum_v q_V(v) KL(m_S(v)||m_T(v))
                 >= 2 sum_u (n(u)/h) (1 - rho(m_S^u, m_T^u)),

because `sum_v q_V(v) w_v(u) = n(u)/h sum_v M(u,v) = n(u)/h`.  For a
differing `u` the integer vectors `n_S(u,.)` and `n_T(u,.)` have the same
sum `n(u)` but are not equal, so their `l1` distance is at least `2`.
Since `m_S^u - m_T^u = lambda (n_S(u,.) - n_T(u,.))/n(u)` and Hellinger
satisfies `H^2 >= ||.||_1^2/4`, while `1 - rho = H^2/2`,

    1 - rho(m_S^u, m_T^u) >= lambda^2 / (2 n(u)^2).

Hence

    KL(q_S||q_T) >= lambda^2 sum_{u: n_S(u,.) != n_T(u,.)} 1/(h n(u))
                 >= lambda^2/(h max_u n(u)) >= lambda^2/h^2.

The last inequality uses `n(u) <= h`.  The benchmark consequence is
`lambda^2/h^2 >= lambda^2/B^2 >= lambda^2 L/B^4`, since `h <= B` and
`L <= B <= B^2`.  `[]`

**Remark 3.1.** This proves the `1/h^2` version of the same-length
conjecture recorded in `nstar-scale-506.md` Sec. 4.3 (which conjectured
`c/h`).  The constant `lambda^2` is not optimized; the proof only uses
`h = h'` through the integrality `l1 >= 2`.

**Remark 3.2 (relation to the sharp `B = L` note).**  The sharp `B = L`
note (`docs/research/full-read-nstar-sharp-506.md` on
`origin/research/506-s49-blnstar-20261211`, `793e29c`, unaudited) proves
`N*(L,L,delta) = Theta(L(t + log L))`; its upper bound needs a per-read
separation between rotation classes.  Theorem A supplies such a
separation uniformly for all same-length pairs, `lambda^2/h^2` (at
`h = L`: `lambda^2/L^2`).  It also shows that at `B = L` the target
`B^4 t/L = L^3 t` is far above `N* = Theta(L(t + log L))`, so the
`B = L` boundary is not where the `B^4 t/L` scale is sharp.

## 4. The exact form of the `k* = L` difference

**Lemma B.** Let `S, T` be truths with `P_S^{(L-1)} = P_T^{(L-1)}` (in
particular `k* = L`), and `D = p_S - p_T`.  Then

    q_S - q_T = K^{tensor L} D = lambda^L A^{tensor(L-2)} D,
    A = I + (1/56) 1 1^T = I + ((1-lambda)/(4 lambda)) 1 1^T.

The matrix `A` acts on the middle `L-2` read coordinates; it has
eigenvalues `15/14` on constants and `1` on the sum-zero subspace.

**Proof.**  Expand `K^{tensor L} = sum_{J subset [L]} lambda^{L-|J|}
(1-lambda)^{|J|} Pi_J`, where `Pi_J` averages the coordinates in `J`.
The term `Pi_J D` vanishes if the marginal of `D` on `[L] \ J` vanishes.
The marginals on `{1,...,L-1}` and on `{2,...,L}` vanish, so only
`J subset {2,...,L-1}` survives.  Summing those terms,

    K^{tensor L} D = lambda^L
      sum_{J subset {2..L-1}} ((1-lambda)/lambda)^{|J|} Pi_J D
      = lambda^L A^{tensor(L-2)} D.   []

In particular `||q_S - q_T||_1 <= lambda^2 ||D||_1` and
`||q_S - q_T||_2 <= lambda^2 ||D||_2`, since `lambda (15/14) = 1`.

**Remark 4.1.** The `nstar2` Theorem B proof used `K^{tensor k*} D =
lambda^{k*} D`.  The `nstar3` note refuted that identity for `k* >= 3`
(and its counterexample is re-checked here).  Lemma B is the exact
replacement when `k* = L`: the failure is precisely the `A` factors,
which expand the constant direction of `D`.  Lemma B alone does not give
a lower bound on `KL`: `A` can shrink the `l1` norm of a signed measure.

## 5. An explicit `k* = L` family

Take letters `A = 0`, `C = 1`, `L >= 4`, `h = 2L`, and

    S_L = A^L C A^{L-3} C C,      T_L = A^L C C A^{L-3} C.

The `C` positions are `{L, 2L-2, 2L-1}` in `S_L` and `{L, L+1, 2L-1}` in
`T_L`; the cyclic zero gaps are `(L-3, 0, L)` and `(0, L-3, L)`.

**Proposition C.** For every `L >= 4`:

1. `S_L` and `T_L` are primitive;
2. they have the same composition (three `C`);
3. `P_{S_L}^{(L-1)} = P_{T_L}^{(L-1)}` and `P_{S_L}^{(L)} != P_{T_L}^{(L)}`;
   hence `k* = L`;
4. each has a singleton own-length `L`-spectrum fibre (the only length
   `2L` word with its `L`-spectrum is itself up to rotation).
5. `D = p_S - p_T` has exactly eight nonzero entries, all `+-1/(2L)`:
   with prefixes
   `u_1 = A^{L-2}C`, `u_2 = C A^{L-3} C`, `u_3 = A C A^{L-3}`,
   `u_4 = C C A^{L-3}`,

       D = (1/(2L)) [ (delta_{u_1 A} - delta_{u_1 C})
                    - (delta_{u_2 A} - delta_{u_2 C})
                    - (delta_{u_3 A} - delta_{u_3 C})
                    + (delta_{u_4 A} - delta_{u_4 C}) ].

   Hence `||D||_1 = 4/L` and `||D||_2^2 = 2/L^2`.

**Proof.**
1. A period `d < 2L` would preserve the set of three `C` positions.  The
   orbits of `+d` on `Z_{2L}` have sizes dividing `2L`: three points are
   either one orbit of size `3` (needs `3 | 2L` and the points equally
   spaced, impossible because two gaps are `0` and `L-3`), or a fixed
   point plus a `2`-orbit (then the set is `{p, p+L}` with a repetition,
   impossible for a set of three distinct points), or three fixed points
   (`d = 0`).  So the word is primitive.
2. Obvious.
3. A window of length `L-1` cannot contain all three `C`'s (their span is
   `L-1 > L-2`).  Windows with exactly one `C` are `0^j C 0^{L-2-j}`;
   the admissible `j` are determined by the left and right zero runs of
   each `C`, capped at `L-2`.  For both `S_L` and `T_L` the union over the
   three `C`'s is `j = 0,...,L-2`.  Windows with exactly two `C`'s: the
   pair distances are `{L-2, 1}` for both words; a pair at distance
   `L-2` gives the single window `C 0^{L-3} C`, and a pair at distance
   `1` gives `0^i C C 0^{L-3-i}`, `0 <= i <= L-3`.  So the multisets
   agree.  For length `L`, the single-`C` windows are `j in {0} union
   {2,...,L-1}` for `S_L` and `j in {0,...,L-3} union {L-1}` for `T_L`;
   these differ at `j = L-2` (in `S_L` only) and `j = 1` (in `T_L`
   only).  So the `L`-spectra differ.
4. Let `W` be a length-`2L` word with the `L`-spectrum of `S_L`.  Every
   position lies in some window, so `W` uses only `A, C`.  Summing the
   number of `C`'s over all windows counts each position `L` times, so
   `W` has exactly three `C`'s.  The spectrum contains a unique window
   with three `C`'s (a window of length `L` containing all three must start
   in an interval of length `L - (L-1) = 1`).  That window is
   `C 0^{L-3} C C`, which fixes the two inner gaps `(L-3, 0)`; the remaining
   gap on the circle `2L` is `L`.  Hence `W` is a rotation of `S_L`.
   The same argument with `C C 0^{L-3} C` gives the singleton fibre of
   `T_L`.
5. Direct window comparison; the companion verifier checks it exhaustively
   for `L = 4,...,9`.  Each of the four prefixes occurs once, and the
   successor counts are `(1,0)` in one truth and `(0,1)` in the other.  []

**Remark 5.1.** The fibre statement is about words of the same length
`2L`; it is checked exhaustively over all binary words for `L <= 8` in
the verifier and proved above for all `L >= 4`.

## 6. The divergence of the family is only polynomial

**Theorem D.** For `L >= 4`, the pair of Proposition C satisfies

    49/(225 L^2) <= KL(q_S || q_T) <= (28/15) log(57) / L
                  = 7.5475... / L.

**Proof.**  The lower bound is Theorem A with `h = 2L`.  For the upper
bound use the conditional decomposition from the proof of Theorem A at
level `k = L-1` and convexity:

    KL(q_S||q_T) <= sum_u (n(u)/h) kappa(u),
    kappa(u) = KL((1-lambda)U + lambda n_S(u,.)/n(u)
                  || (1-lambda)U + lambda n_T(u,.)/n(u)).

Only the four prefixes `u_1,...,u_4` of Proposition C have
`n_S(u,.) != n_T(u,.)`, each with `n(u) = 1` and `(n_S(u,.), n_T(u,.))`
equal to `(delta_A, delta_C)` or `(delta_C, delta_A)`.  For one such
coordinate

    kappa = KL((1-lambda)U + lambda delta_A
               || (1-lambda)U + lambda delta_C)
          = lambda log(1 + lambda/((1-lambda)/4)) = (14/15) log 57.

Therefore `KL <= 4 (1/(2L)) (14/15) log 57 = (28/15) log 57 / L`.  `[]`

Exact values of `KL(q_{S_L}||q_{T_L})` (probabilities exact, logs in
floating point; recomputed by the verifier):

| L | KL | L * KL |
| --- | --- | --- |
| 4 | 1.212030 | 4.84812 |
| 5 | 0.957926 | 4.78963 |
| 6 | 0.794586 | 4.76751 |
| 7 | 0.677907 | 4.74535 |
| 8 | 0.590450 | 4.72360 |
| 9 | 0.522471 | 4.70224 |
| 10 | 0.468126 | 4.68126 |
| 11 | 0.423696 | 4.66066 |
| 12 | 0.386702 | 4.64042 |

The product `L * KL` decreases slowly; this is finite evidence only and
does not establish the asymptotic rate.  What is proved is the bracket of
Theorem D: the family has polynomial divergence and is far from the
`L/B^4` scale (`7.55/L` versus `1/(16L^3)` at `B = 2L`).  It therefore
does **not** refute (US), and in fact Theorem A shows it satisfies (US)
with a wide margin.

**Remark 6.1.** Theorem D also rules out the tempting reading of Lemma B
as "`A` must lose exponentially": in this family the `A` factors produce
only a polynomial loss, because the four differing prefixes each occur
once and the common part of the mixture stays large.  A counterexample
family would need the common window mass to be small wherever the
difference is large.

## 7. Different-length pairs

**Proposition E.** Let `S, T` be pre-filter survivors with `h < h'`,
`m = h'/h`, `g = gcd(h,h')`, and let `A` be the set of length-`(k*-1)`
prefixes `u` with `n_S(u,.) != n_T(u,.)/m`.  Then

    KL(q_S||q_T) >= (lambda^2 g^2/(h h'^2)) sum_{u in A} 1/n(u)
                 >= lambda^2 g^2 |A|^2/(h^2 h'^2).

In particular, if `h` divides `h'` (so `g = h`), then
`KL >= lambda^2/h'^2 >= lambda^2 L/B^4`.

**Proof.**  Repeat the proof of Theorem A.  At level `k = k*-1` the
counts satisfy `n_T(u) = m n_S(u)`, so with `n_T'(u,c) = n_T(u,c)/m` both
truths have successor sums `n(u)`.  The entries of
`n_S(u,.) - n_T'(u,.)` are of the form `(a h' - b h)/h'`, i.e. multiples
of `g/h'`; since the vector is nonzero and sums to zero its `l1` norm is
at least `2g/h'`.  Hence `||p-q||_1 >= 2g/(h' n(u))`, and the rest is as
before.  `[]`

Proposition E meets the target when `g |A|` is at least a constant times
`sqrt(L)`.  For `g = 1` and `|A| = 1` it only gives `lambda^2/(h^2 h'^2)`,
which is short of `L/B^4` by a factor `L`.  That loss is real for the
method: the adjacent one-`C` pair has `k* = 1`, `g = 1`, `|A| = 1`, and
its exact `KL` is `Theta(L/B^4)` (Theorem A of `nstar-scale-506.md`), i.e.
exactly at the target.  So the cross-length case is calibrated at the
target and the affinity argument cannot decide it.

## 8. What is decided, and what is not

* **Decided.** For same-length pairs, (US) holds with `c = lambda^2`,
  uniformly in `L >= 2` and `B >= L` (Theorem A).  In particular every
  same-length pair with `k* = Theta(L)` is separated at the target scale.
  Also, the `k* = L` read-law difference has the exact form of Lemma B,
  and the explicit family of Proposition C has polynomial divergence
  (Theorem D), so it is not a counterexample.
* **Not decided.** Different-length pairs with `gcd(h,h')` small and few
  differing prefixes.  Proposition E does not reach `L/B^4` there.
  The target scale `B^4 t/L` for `N*` is therefore not confirmed nor
  refuted uniformly in `L` by this note; no counterexample family with
  `KL = o(L/B^4)` was found.
* The constant in Theorem A is not optimized, and the exact asymptotic of
  the family's `KL` is not determined.

## 9. Evidence

Run `python3 docs/research/verify_506_nstar4_uniform_separation.py`
(standard library only, about 20 seconds).  It checks exactly:

* `K = lambda I + (1-lambda) 11^T/4` and `1/56 = (1-lambda)/(4 lambda)`;
* Theorem A on three small same-length pairs (exact read laws, float logs);
* for the family at `L = 4,...,9`: primitivity, equal composition, equal
  `(L-1)`-spectra, different `L`-spectra, `|supp D| = 8` with entries
  `+-1`;
* for `L = 4,...,8`: singleton own-length fibre by exhaustive enumeration
  of binary words of length `2L`;
* the exact identity of Lemma B at `L = 4` with `Fraction` arithmetic over
  all `4^4` reads, and on the `nstar3` counterexample pair `0000101` /
  `0001001` at `L = 3` (where `K^{tensor 3} D != lambda^3 D` but the `A`
  form holds);
* `kappa_total = (56/15) log 57` for `L = 8,...,14`;
* the exact `KL` table of Sec. 6 for `L = 4,...,12` and the bracket of
  Theorem D.

These are finite checks of identities and small cases; the asymptotic
statements rest on the proofs of Secs. 3-7.

## 10. Failed approaches and limitations

* **Refuting (US) with the switch family.**  The family `S_L, T_L` gives
  only `O(1/L)` divergence, not `o(L/B^4)`.
* **The `k*`-marginal bound.**  It genuinely loses `lambda^{2k*}` (as the
  `nstar3` note found); Lemma B shows that at `k* = L` the loss is exactly
  the `A` expansion, and Theorem A shows a different argument avoids it
  for same-length pairs.
* **The chi-square route at `k* = L`.**  `chi^2(q_S||q_T)` is not
  controlled by `||D||_2` alone, because `A` spreads mass to reads where
  `q_T` is small.  In the family the computed `chi^2` is about `31/L` for
  `L = 4,...,12`, so it does not give exponential decay either.
* **Cross-length affinity.**  The lattice gap `2g/h'` is attained by the
  one-`C` pair, so no improvement of Proposition E can reach the target
  without new structure.

## Ledger

* **Question.** Decide the `k* = Theta(L)` case of the uniform per-read
  separation `KL >= c L/B^4` at 5% noise, uniformly in `L >= 2`.
* **Result.** Same-length pairs are separated: `KL >= lambda^2/h^2 >=
  lambda^2 L/B^4` for all `L >= 2`, `h <= B` (Theorem A), which decides
  `k* = Theta(L)` for same-length pairs.  At `k* = L` the exact
  difference is `lambda^L A^{tensor(L-2)} D` (Lemma B).  The explicit
  family `A^L C A^{L-3} C C` / `A^L C C A^{L-3} C` consists of primitive
  singleton-fibre truths with `k* = L` and has
  `49/(225L^2) <= KL <= (28/15)log(57)/L` (Proposition C, Theorem D);
  it is not a counterexample.  Different-length pairs remain open;
  Proposition E gives `lambda^2 g^2 |A|^2/(h^2 h'^2)`.
* **Epistemic class.** Two proved analytical theorems (A, D), one proved
  exact identity (B), one proved family construction (C), one proved
  partial cross-length bound (E), plus an exact finite table (Sec. 6).
  The general cross-length uniform separation is explicitly open.
* **Assumptions.** `eps = 1/20`; primitive circular singleton-fibre
  truths; `L <= h, h' <= B`; common read length `L`; proportional
  compositions for Sec. 7.
* **Evidence.** `verify_506_nstar4_uniform_separation.py`; the exact
  table of Sec. 6.
* **Failed approaches.** Exponential-decay counterexample via the switch
  family; the `k*`-marginal identity; a naive chi-square bound at
  `k* = L`; improving the cross-length lattice bound.
* **Recommended next packet.** Decide the cross-length case.  A natural
  target is the adjacent one-`C` pair, whose `KL` is `Theta(L/B^4)`: prove
  a matching uniform lower bound for all cross-length survivors, or find
  a pair with `KL = o(L/B^4)`.  A second target is the exact asymptotic
  of the family's `KL` (the table suggests `Theta(1/L)` with a slowly
  varying constant).
* **Branch and commit.** `research/506-s49-nstar4-20261211`, commit
  recorded in the branch history.
