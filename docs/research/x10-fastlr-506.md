# Fast pairwise likelihood at `B = L`: exact profile formula, `O(n L log L)` evaluation, and a periodic-defect decomposition (#506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary identities and algorithmic cost bounds); not independently audited; not Lean-checked.** Session 51, 2026-12-23, branch `research/506-s51-fastlr-20261223`, based on `origin/optimal-noisy` at `9073cf34`. It addresses speed question (a) of [tournament-composition-506.md](tournament-composition-506.md) §4.4 at the slice `B = L` (`h = L`, every read a noisy rotation). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

At the `B = L` slice each read is one noisy full rotation of a candidate word. The likelihood of a read is a sum, over all `L` possible rotations, of `57` to the power "how many positions match". This note records the exact formula, gives an exact way to compute all rotation match-counts for one read in `O(L log L)` word operations by four cyclic convolutions (one per DNA letter), and therefore decides the exact sign of the pairwise log-likelihood difference `Lambda(g,g')` in `O(n L log L)` arithmetic plus exact integer comparison. It also gives a periodic-defect decomposition: when a candidate is close to a word with period `q`, the rotation score splits into a background part depending only on `theta mod q` (computable in `O(L + q*|Sigma|)` per read) and a defect correction (`O(d)` per rotation, `O(q*d)` per read over the `q` phases). This makes the near-periodic structure of the remaining hard contests explicit. The worst-case `O(nL)` exact-sign method asked for by §4.4(a) is **not** proved here; the `O(n L log L)` exact evaluation and the decomposition are the sharpest partial result obtained.

## 1. Setting

Fix `L >= 2`, `B = L`. A candidate is a circular word `g in {A,C,G,T}^L` (a representative of a rotation class). A read is `Y in {A,C,G,T}^L`, generated under truth `S` by choosing `phi in Z_L` uniformly and applying the symmetric substitution channel `K` independently: `K(a,a)=19/20`, `K(a,b)=1/60` for `a != b` (exactly `epsilon = 1/20`).

For words `x,y` of length `L` write `M(x,y) = |{j in Z_L : x_j = y_j}|` for the number of matches and `mm(x,y)=L-M(x,y)` for Hamming distance. For a rotation `theta in Z_L` let `M_theta(Y,g) = M(Y, rot_theta g)`.

The pairwise log-likelihood sum is
```
Lambda(g,g') = sum_{r=1}^{n} log( P_g(Y_r) / P_{g'}(Y_r) ),
```
with the convention that `Lambda(g,g') > 0` means `g` strictly beats `g'` and ties are charged against the first word (the same convention as [tournament-composition-506.md](tournament-composition-506.md) §2 and §4.4).

## 2. Exact profile formula

**Lemma 1 (profile formula).** [proved] For every `g,Y in {A,C,G,T}^L`,
```
P_g(Y) = (1/L) * (1/60)^L * S_g(Y),    S_g(Y) := sum_{theta=0}^{L-1} 57^{M_theta(Y,g)}.
```
Consequently `Lambda(g,g') > 0` iff `prod_{r=1}^{n} S_g(Y_r) > prod_{r=1}^{n} S_{g'}(Y_r)`, and `Lambda(g,g') = 0` iff the products are equal.

*Proof.* Conditioned on rotation `theta`, the read probability is `prod_{j=0}^{L-1} K(g_{j+theta}, Y_j) = (19/20)^{M_theta} (1/60)^{L-M_theta} = (1/60)^L * 57^{M_theta}`. Averaging over uniform `theta` gives the formula. The factors `(1/L)(1/60)^L` cancel in the ratio, and `log` is strictly increasing on positive reals, so the sign of `Lambda` is the sign of the difference of the two positive integer products. ∎

**Remark (integer arithmetic).** Each `S_g(Y)` is a positive integer `< L * 57^L`. The exact sign is decidable by exact integer comparison of the two products (or by any exact method that compares their logs with a certified error smaller than half the minimum possible nonzero gap; no floating-point shortcut is used here).

## 3. Full profile by cyclic convolution

**Lemma 2 (cyclic convolution identity).** [proved] Let `Sigma = {A,C,G,T}`. For `a in Sigma` define `chi_Y^a(j) = 1[Y_j == a]` and `eta_g^a(k) = 1[g_k == a]`, indices in `Z_L`. Then
```
M_theta(Y,g) = sum_{a in Sigma} sum_{j=0}^{L-1} chi_Y^a(j) * eta_g^a(j + theta mod L).
```

*Proof.* For fixed `j`, `sum_a chi_Y^a(j) eta_g^a(j+theta) = 1` iff `Y_j == g_{j+theta}` and `0` otherwise; summing over `j` gives `M_theta(Y,g)`. ∎

This is a cyclic cross-correlation (a sum of four letterwise correlations). It is computable by a length-`L` cyclic convolution: letting `tilde eta_g^a(m) = eta_g^a((-m) mod L)`, one has `M_theta = sum_a (chi_Y^a * tilde eta_g^a)(theta)`.

**Proposition 1 (exact profile evaluation).** [proved, algorithmic] For one read `Y` and one candidate `g`, the whole profile `(M_theta(Y,g))_{theta=0}^{L-1}` is computable by an exact integer algorithm in `O(L log L)` word-RAM operations on `Theta(log(L+2))`-bit words (four cyclic convolutions over `Z` via an integer FFT/NTT, or any equivalent exact cyclic-convolution method). Consequently `S_g(Y)` and the exact pairwise sign of `Lambda(g,g')` over `n` reads are computable exactly in `O(n L log L)` arithmetic operations for the profiles plus the cost of comparing two positive integers of bit-length `O(n L log 57)`.

*Proof.* The identity is Lemma 2. A standard exact cyclic convolution of two length-`L` integer 0/1 sequences is computable in `O(L log L)` word operations by an integer NTT (e.g. three-prime NTT / CRT) or by an FFT with certified integer rounding; the four letters are independent. Summing the four convolutions gives every `M_theta`. Evaluating `S_g(Y)=sum_theta 57^{M_theta}` is an exact integer computation from those `L` integers. The pairwise sign is the sign of `Prod_r S_g(Y_r) - Prod_r S_{g'}(Y_r)` (Lemma 1), an exact comparison of two positive integers. The bit-length bound follows from `S_g(Y_r) <= L*57^L`. No claim is made that this integer comparison is `O(nL)` word operations in the worst case; it is polynomial in `nL` and the profile stage is `O(n L log L)`. ∎

**What this gives and does not give.** Proposition 1 is an exact, worst-case, per-pair algorithm improving the direct `O(n L^2)` all-rotations count to `O(n L log L)` for the profile stage. It does **not** by itself satisfy the `O(nL)` worst-case word-RAM bound requested in §4.4(a), because of the `log L` factor and because exact comparison of `O(nL)`-bit products is not shown here to be `O(nL)`. It is therefore a partial (near-linear) answer to the exact-sign question.

## 4. Dominant-rotation structure

**Lemma 3 (total mass and dominance).** [proved] For every read `Y` and candidate `g`,
```
sum_{theta=0}^{L-1} M_theta(Y,g) = sum_{a in Sigma} f_Y(a) * f_g(a),
```
where `f_w(a)` is the number of occurrences of letter `a` in word `w`. In particular the average match count over rotations is `(1/L) sum_a f_Y(a) f_g(a) <= L`.

Moreover, writing `M* = max_theta M_theta(Y,g)` and `r_k = |{theta : M_theta = M* - k}|`,
```
S_g(Y) = 57^{M*} * sum_{k>=0} r_k * 57^{-k},    1 <= sum_{k>=0} r_k * 57^{-k} <= L.
```
For any cutoff `K >= 0`, the tail satisfies
```
0 <= S_g(Y) - 57^{M*} * sum_{k=0}^{K} r_k * 57^{-k} <= L * 57^{-(K+1)} * 57^{M*}.
```

*Proof.* The sum identity is the standard double-count (Lemma 2 summed over `theta`, using `sum_theta eta_g^a(j+theta)=f_g(a)`). The decomposition is algebraic. The tail bound uses `sum_{k>K} r_k <= L`. ∎

Lemma 3 makes precise the hint "only near-maximal rotations matter": rotations `K` below the maximum contribute at most a `L/57^{K+1}` relative tail. It does not by itself give an `O(L)` way to *find* those rotations in the worst case.

## 5. Periodic-defect decomposition

This section makes the second hint explicit.

Let `p` be a circular word with exact period `q >= 1` dividing `L` (i.e. `p_{i+q}=p_i` for all `i`, and `q` is the smallest such positive integer; equivalently `p` is a repetition of a primitive word of length `q`). Let `D(g,p) = { j in Z_L : g_j != p_j }` be the defect set and `d(g,p)=|D(g,p)|`.

**Lemma 4 (periodic background depends on `theta mod q`).** [proved] For `p` of period `q | L` and any read `Y`,
```
M_theta(Y,p) = sum_{r=0}^{q-1} c_{r, p_{r + (theta mod q)}}(Y),
    where  c_{r,a}(Y) := |{ j in Z_L : j ≡ r (mod q), Y_j == a }|.
```
In particular `M_theta(Y,p)` depends only on `theta mod q`, and the table of values `B_p(Y, t) := M_t(Y,p)` for `t=0,...,q-1` is computable in `O(L + q * |Sigma|)` word operations from `Y` and `p` (one pass to build `c_{r,a}`, then `q` residues times alphabet lookups, `|Sigma|=4`).

*Proof.* Write `j = m q + r`, `r in {0,...,q-1}`. Since `p_{j+theta}=p_{r+theta}=p_{r+(theta mod q)}` by periodicity,
`M_theta(Y,p)=sum_{r=0}^{q-1} sum_{m} 1[Y_{m q+r} == p_{r+(theta mod q)}] = sum_{r=0}^{q-1} c_{r,p_{r+(theta mod q)}}(Y)`. The computation cost is one `O(L)` pass over `Y` to accumulate `c_{r,a}(Y)` and `O(q*|Sigma|)` to evaluate the `q` background values. ∎

**Lemma 5 (defect correction).** [proved] For any `g,p,Y` and any `theta`,
```
M_theta(Y,g) = M_theta(Y,p) + Delta_theta(Y,g;p),
Delta_theta(Y,g;p) := sum_{j in D(g,p)} ( 1[Y_j == g_{j+theta}] - 1[Y_j == p_{j+theta}] ).
```
Hence `|Delta_theta(Y,g;p)| <= d(g,p)`, and `Delta_theta(Y,g;p)$ is computable in `O(d(g,p)) word operations given direct access to `Y,g,p`.

*Proof.* The identity is term-by-term: positions outside `D(g,p)` contribute equally to `M_theta(Y,g)` and `M_theta(Y,p)`, and positions in `D(g,p)` contribute the displayed difference. The bound follows because each term is in `{-1,0,1}`. ∎

**Corollary 1 (periodic-defect evaluation).** [proved] Let `p` have period `q|L` and `d=d(g,p)`. For one read `Y`, the value `S_g(Y)=sum_{theta=0}^{L-1} 57^{M_theta(Y,p)+Delta_theta(Y,g;p)}` is computable exactly by: (i) compute `c_{r,a}(Y)` and the `q` background values `B_p(Y,t)` in `O(L+q|Sigma|)`; (ii) for every `theta in Z_L` evaluate `Delta_theta(Y,g;p)` in `O(d)` and accumulate `57^{B_p(Y,theta mod q)+Delta_theta(Y,g;p)}` in `O(1)` integer additions/multiplications-by-57 steps. Total `O(L + q|Sigma| + dL)` word operations per read (and `O(n(L+q+dL))` per candidate over `n` reads), plus exact big-integer accumulation.

*Proof.* Immediate from Lemmas 4 and 5. ∎

**Corollary 2 (background cancellation for a close pair).** [proved] If `g,g'` are both within defect sets of the same periodic background `p` (period `q`), then for every read
```
M_theta(Y,g) - M_theta(Y,g') = Delta_theta(Y,g;p) - Delta_theta(Y,g';p),
```
which depends on at most `d(g,p)+d(g',p)` positions per `theta` and is zero at positions where `g,g',p` agree. In particular the background `B_p(Y,theta mod q)` cancels in the match-count difference (but not in `S_g` itself, which is nonlinear).

*Proof.* Subtract Lemma 5 for `g'` from Lemma 5 for `g`. ∎

## 6. Consequence for the `B=L` speed question

**Proposition 2 (what is obtained).** [proved as a combination of existing and new pieces]

1. **SEP pairs (already `O(nL)` at threshold).** If `(g,g')` is a SEP pair in the sense of [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (rotation distance >= `d_1(L)` or one word `tau_0(L)`-separated), then the majority-vote contest decides it with the two-sided error bound of Lemma C there, using `m_1 = O(t+ln k)` reads and `O(L^2)` word operations per vote; at the Theorem-TC read threshold this is `O(m_1 L^2)=O(nL)` (Theorem SEP-TOUR, item 2). This is a valid two-sided test in the form allowed by §4.4(a).
2. **All pairs, exact sign, near-linear.** Proposition 1 gives an exact sign decision for every pair in `O(n L log L)` profile-arithmetic operations plus exact integer comparison.
3. **Near-periodic close pairs, structural decomposition.** For a pair admitting a common period-`q` background with defects `d,d'`, Corollary 1 gives exact evaluation in `O(n(L + q|Sigma| + (d+d')L))` word operations. This is `O(nL)` when `q|Sigma| + (d+d')L = O(L)`, i.e. in particular when `d+d' = O(1)` and `q = O(L)`.

**What remains open (the actual §4.4(a) gap).** [open] A worst-case `O(nL)` word-RAM method that, for every two words `g,g' in C_L` (including near-periodic close non-SEP pairs with many defects) and every read multiset, outputs either the exact strict sign of `Lambda(g,g')` or a two-sided test with the error bound required by Theorem TC. The hard case is exactly the non-SEP close-pair regime isolated by [tournament-bl-sep-506.md](tournament-bl-sep-506.md) §4: both words `tau_0(L)`-non-separated and `d(g,g') < d_1(L)=O(sqrt(L ln L))`.

## 7. Verifier

[verify_506_x10_fastlr.py](verify_506_x10_fastlr.py) (standard library only, exact integer/Fraction arithmetic) checks:
* **[A] Lemma 1 profile formula** against a direct per-position product on all reads for small `(L,g)`.
* **[B] Lemma 2 convolution identity**: direct $M_\theta$ equals the four-letter cyclic-correlation formula for random/exhaustive small cases.
* **[C] Lemma 3 sum identity** and tail bound.
* **[D] Lemma 4/5 decomposition**: background depends only on $\theta\mod q$, defect correction identity, and Corollary 1 evaluation equals direct $S_g(Y)$.
* **[E] Proposition 1 exact sign**: FFT/convolution profile gives the same $S_g(Y)$ and same $\Lambda$ sign as direct evaluation.
* **[F] SEP/non-SEP classification sanity** on small `L` (consistent with $d_1,\tau_0$ definitions).

Default run is under 20 seconds and peak memory well under 1.5 GB (small exact instances only). `--mutate` applies semantic mutations.

## Ledger

**Question:** Is there an `O(nL)` (or `O(nL)` per pair) method to decide the exact strict sign of $\Lambda(g,g')=\sum_r \log(P_g(Y_r)/P_{g'}(Y_r))$ for two candidates in $C_L$, `B=L=h`, $\epsilon=1/20$?

**Result:** Partial. Proved: exact profile formula $P_g(Y)=(1/L)(1/60)^L\sum_\theta 57^{M_\theta(Y,g)}$ (Lemma 1); exact all-rotation profile computation in $O(L\log L)$ per read via four cyclic convolutions (Lemma 2, Proposition 1), giving exact sign in $O(nL\log L)$ profile arithmetic plus exact integer comparison; periodic-defect decomposition $M_\theta(Y,g)=B_p(Y,\theta\mod q)+\Delta_\theta(Y,g;p)$ with `O(L+q|Sigma|+dL)` exact evaluation (Lemmas 4-5, Corollary 1). SEP pairs already have an `O(nL)`-at-threshold two-sided test by SEPTOUR (imported). The worst-case `O(nL)` exact-sign / two-sided test for all non-SEP close near-periodic pairs remains **open**.

**Epistemic class:** proved elementary identities and algorithmic cost bounds; imported SEPTOUR consequence; open remainder. Not independently audited, not Lean-checked.

**Assumptions:** scope lock; exactly $\epsilon=1/20$; `B=L=h`; reads are noisy rotations (uniform start, iid substitution); integer word-RAM model as in §4.4(a).

**Evidence:** proofs above; [verify_506_x10_fastlr.py](verify_506_x10_fastlr.py).

**Failed approaches:** no worst-case `O(L)` anchor method was proved for arbitrary near-periodic words (anchors can be non-unique); no exact `O(nL)` big-integer product-sign method was proved.

**Recommended next packet:** attack the non-SEP close near-periodic pair case by combining Corollary 1 with a bound on the number of defect-relevant rotations (use $d(g,g')<d_1(L)=O(\sqrt{L\ln L})$ and $\tau_0$-non-separation to control `q` and `d`), aiming for either an `O(nL)` exact sign or a two-sided test satisfying Theorem TC's error condition.
