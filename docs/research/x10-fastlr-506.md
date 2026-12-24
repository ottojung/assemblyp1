# Fast pairwise likelihood at `B = L`: exact profile formula, `O(n L log L)` profile evaluation, and a periodic-defect decomposition (#506, exactly `epsilon = 1/20`)

Status: **research note, audited PASS with repairs R-FLR-1..R-FLR-10 ([x10-fastlr-506-review.md](x10-fastlr-506-review.md), audit checker [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py)), repairs applied in place; proved here (elementary identities and algorithm cost bounds); not Lean-checked.** Session 51, 2026-12-23, branch `research/506-s51-fastlr-20261223`, based on `origin/optimal-noisy` at `9073cf34`; audited and repaired on `research/506-s51-fastlraudit-20261223`. It addresses speed question (a) of [tournament-composition-506.md](tournament-composition-506.md) §4.4 at the slice `B = L` (`h = L`, every read a noisy rotation). No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## Plain-words summary

At the `B = L` slice each read is one noisy full rotation of a candidate word. The likelihood of a read is a sum, over all `L` possible rotations, of `57` to the power "how many positions match". This note records the exact formula, gives an exact way to compute all rotation match-counts for one read in `O(L log L)` word operations by four cyclic convolutions (one per DNA letter), and keeps that **profile stage** separate from two big-integer steps: evaluating `S_g(Y)=sum_theta 57^{M_theta(Y,g)}` (whose values have `Theta(L)` bits) and comparing the `n`-read products for the exact sign. It also gives a periodic-defect decomposition: when a candidate is close to a word with exact period `q`, the rotation score splits into a background part depending only on `theta mod q` (computable in `O(L + min(q^2, |Sigma| q log q))` word operations per read: direct `q^2`, or four length-`q` cyclic convolutions) and a defect correction (`O(d)` per rotation, `O(dL)` per read over all `L` rotations; `Delta_theta` is not `q`-periodic in `theta`). Full exact `S_g(Y)` evaluation adds the big-integer accumulation cost stated in Proposition 1. This makes the near-periodic structure of the remaining hard contests explicit. The worst-case `O(nL)` exact-sign method asked for by §4.4(a) is **not** proved here; the `O(n L log L)` profile stage and the periodic-defect decomposition are the sharpest partial result obtained.

## 1. Setting

Fix `L >= 2`, `B = L`. A candidate is a circular word `g in {A,C,G,T}^L` (a representative of a rotation class). A read is `Y in {A,C,G,T}^L`, generated under truth `S` by choosing `phi in Z_L` uniformly and applying the symmetric substitution channel `K` independently: `K(a,a)=19/20`, `K(a,b)=1/60` for `a != b` (exactly `epsilon = 1/20`).

For words `x,y` of length `L` write `M(x,y) = |{j in Z_L : x_j = y_j}|` for the number of matches and `mm(x,y)=L-M(x,y)` for Hamming distance. For a rotation `theta in Z_L` let `M_theta(Y,g) = M(Y, rot_theta g)`.

The pairwise log-likelihood sum is
```
Lambda(g,g') = sum_{r=1}^n log( P_g(Y_r) / P_{g'}(Y_r) ),
```
with the convention that `Lambda(g,g') > 0` means `g` strictly beats `g'` and ties are charged against the first word (the same convention as [tournament-composition-506.md](tournament-composition-506.md) §2 and §4.4).

## 2. Exact profile formula

**Lemma 1 (profile formula).** [proved] For every `g,Y in {A,C,G,T}^L`,
```
P_g(Y) = (1/L) * (1/60)^L * S_g(Y),    S_g(Y) := sum_{theta=0}^{L-1} 57^{M_theta(Y,g)}.
```
Consequently `Lambda(g,g') > 0` iff `prod_{r=1}^n S_g(Y_r) > prod_{r=1}^n S_{g'}(Y_r)`, and `Lambda(g,g') = 0` iff the products are equal.

*Proof.* Conditioned on rotation `theta`, the read probability is `prod_{j=0}^{L-1} K(g_{j+theta}, Y_j) = (19/20)^{M_theta} (1/60)^{L-M_theta} = (1/60)^L * 57^{M_theta}`. Averaging over uniform `theta` gives the formula. The factors `(1/L)(1/60)^L` cancel in the ratio, and `log` is strictly increasing on positive reals, so the sign of `Lambda` is the sign of the difference of the two positive integer products. ∎

**Remark (integer arithmetic).** Each `S_g(Y)` is a positive integer `< L * 57^L`. The exact sign is decidable by exact integer comparison of the two products (or by any exact method that compares their logs with a certified error smaller than half the minimum possible nonzero gap; no floating-point shortcut is used here).

## 3. Full profile by cyclic convolution

**Lemma 2 (cyclic convolution identity).** [proved] Let `Sigma = {A,C,G,T}`. For `a in Sigma` define `chi_Y^a(j) = 1[Y_j == a]` and `eta_g^a(k) = 1[g_k == a]`, indices in `Z_L`. Then
```
M_theta(Y,g) = sum_{a in Sigma} sum_{j=0}^{L-1} chi_Y^a(j) * eta_g^a(j + theta mod L).
```

*Proof.* For fixed `j`, `sum_a chi_Y^a(j) eta_g^a(j+theta) = 1` iff `Y_j == g_{j+theta}` and `0` otherwise; summing over `j` gives `M_theta(Y,g)`. ∎

This is a cyclic cross-correlation (a sum of four letterwise correlations). It is computable by a length-`L` cyclic convolution. With the convention `(f*h)(t) = sum_{j=0}^{L-1} f(j) h((t-j) mod L)`, define the reversal `tilde chi_Y^a(m) = chi_Y^a((-m) mod L)`; then
```
M_theta(Y,g) = sum_{a in Sigma} (tilde chi_Y^a * eta_g^a)(theta).
```
With `tilde eta_g^a(m) = eta_g^a((-m) mod L)` instead, `sum_a (chi_Y^a * tilde eta_g^a)(theta) = M_{-theta}`, not `M_theta` (repair R-FLR-1). For example `L=4`, `Y=AACC`, `g=ACCA` has `M_1=0` and `M_3=4`, while the `tilde eta` convolution at `theta=1` equals `4 = M_3 = M_{-1}`.

**Proposition 1 (exact profile evaluation and cost accounting).** [proved, algorithmic] For one read `Y` and one candidate `g`, the whole profile `(M_theta(Y,g))_{theta=0}^{L-1}` is computable by an exact integer algorithm in `O(L log L)` word-RAM operations on `Theta(log(L+2))`-bit words (four cyclic convolutions over `Z` via an integer FFT/NTT, or any equivalent exact cyclic-convolution method). Evaluating `S_g(Y) = sum_theta 57^{M_theta(Y,g)}` and comparing the `n`-read products for the exact sign are separate big-integer costs, not part of that `O(L log L)` profile bound:
* profile stage: `O(L log L)` word operations per read, hence `O(n L log L)` for `n` reads (all `M_theta <= L` fit in `Theta(log(L+2))` bits);
* `S_g(Y)` evaluation: the values `57^M` have `Theta(M)` bits, up to `Theta(L)` bits, and do not fit in one `w=Theta(log(nL))`-bit word. A power table `57^0,...,57^L` followed by summing the `L` terms (or the equivalent Horner accumulation of multiplicities) costs `O(L)` big-integer operations, i.e. `O(L^2/w)` word operations (equivalently `O(L^2)` bit operations) per read under this accounting; this stage is **not** `O(L log L)` word operations;
* product comparison: each `S_g(Y_r) <= L 57^L`, so each `n`-read product has `O(n L)` bits; the exact sign is the sign of the difference of two positive `O(nL)`-bit integers. Under a big-integer arithmetic model this is one exact multiplication/comparison per side; in the word-RAM model a schoolbook comparison costs `O((nL)^2/w)` word operations, and no `O(nL)` word-RAM comparison is claimed here.

*Proof.* The profile identity is the repaired Lemma 2. A standard exact cyclic convolution of two length-`L` integer 0/1 sequences is computable in `O(L log L)` word operations by an integer NTT (e.g. three-prime NTT / CRT) or by an FFT with certified integer rounding; the four letters are independent. Summing the four convolutions gives every `M_theta`. Evaluating `S_g(Y)` from those `L` integers is exact big-integer accumulation with the cost stated above. The pairwise sign is the sign of `Prod_r S_g(Y_r) - Prod_r S_{g'}(Y_r)` (Lemma 1), an exact comparison of two positive integers whose bit-length follows from `S_g(Y_r) <= L*57^L`. The profile stage is `O(n L log L)` word operations; the `S` evaluation and product comparison are charged separately, and no `O(nL)` word-RAM bound for them is claimed. ∎

**What this gives and does not give.** Proposition 1 is an exact, worst-case, per-pair algorithm improving the direct `O(n L^2)` all-rotations count to `O(n L log L)` **for the profile stage**. It does **not** by itself satisfy the `O(nL)` worst-case word-RAM bound requested in §4.4(a), because of the `log L` factor in the profile stage, because accumulating the `Theta(L)`-bit values `57^{M_theta}` is big-integer work, and because comparing `O(nL)`-bit products is not shown to be `O(nL)`. It is therefore a partial (near-linear-profile) answer to the exact-sign question.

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

**Lemma 4 (periodic background depends on `theta mod q`).** [proved] For `p` of exact period `q | L` (with indices of `p` taken modulo `q`) and any read `Y`,
```
M_theta(Y,p) = sum_{r=0}^{q-1} c_{r, p_{(r+theta) mod q}}(Y),
    where  c_{r,a}(Y) := |{ j in Z_L : j ≡ r (mod q), Y_j == a }|.
```
In particular `M_theta(Y,p)` depends only on `theta mod q`, and the table of values `B_p(Y, t) := M_t(Y,p)` for `t=0,...,q-1` is computable in `O(L + min(q^2, |Sigma| q log q))` word operations from `Y` and `p`: one `O(L)` pass to build `c_{r,a}`, then either `O(q^2)` direct lookups for the `q` outputs (`B_p(Y,t) = sum_{r=0}^{q-1} c_{r,p_{(r+t) mod q}}`) or `O(|Sigma| q log q)` word operations via four length-`q` cyclic convolutions of the residue tables with the letter indicators of `p` (repair R-FLR-3, R-FLR-6). It is not `O(L + q|Sigma|)`.

*Proof.* Write `j = m q + r`, `r in {0,...,q-1}`. Since `p_{j+theta}=p_{r+theta}=p_{(r+theta) mod q}` by periodicity, `M_theta(Y,p)=sum_{r=0}^{q-1} sum_{m} 1[Y_{m q+r} == p_{(r+theta) mod q}] = sum_{r=0}^{q-1} c_{r,p_{(r+theta) mod q}}(Y)`. The computation cost is one `O(L)` pass over `Y` to accumulate `c_{r,a}(Y)`; evaluating each of the `q` entries `B_p(Y,t)` sums `q` terms, hence `O(q^2)` direct lookups, or `O(|Sigma| q log q)` with length-`q` cyclic convolutions of `c_{r,a}` against `1[p_r == a]`. ∎

**Lemma 5 (defect correction).** [proved] For any `g,p,Y` and any `theta`,
```
M_theta(Y,g) = M_theta(Y,p) + Delta_theta(Y,g;p),
Delta_theta(Y,g;p) := sum_{i in D(g,p)} ( 1[Y_{(i-theta) mod L} == g_i] - 1[Y_{(i-theta) mod L} == p_i] )
= sum_{j in Z_L : (j+theta) mod L in D(g,p)} ( 1[Y_j == g_{j+theta}] - 1[Y_j == p_{j+theta}] ).
```
Hence `|Delta_theta(Y,g;p)| <= d(g,p)`, and `Delta_theta(Y,g;p)` is computable in `O(d(g,p))` word operations given direct access to `Y,g,p`.

*Proof.* Write `M_theta(Y,g) - M_theta(Y,p) = sum_{j in Z_L} (1[Y_j == g_{j+theta}] - 1[Y_j == p_{j+theta}])`. The terms with `(j+theta) mod L notin D(g,p)` vanish because `g_{j+theta}=p_{j+theta}`; reindexing `i = (j+theta) mod L` gives the displayed defect-set sum. The bound follows because each term is in `{-1,0,1}`. ∎

(Repair R-FLR-4: the originally printed formula summed `1[Y_j == g_{j+theta}] - 1[Y_j == p_{j+theta}]` over `j in D(g,p)`, which is false in general. For `L=4`, `p=AAAA`, `g=CAAA` (`D={0}`), `Y=AAAA`, `theta=1` one has `M_1(Y,p)=4` and `M_1(Y,g)=3`, while that old sum is `0`; the repaired sum is `-1`.)

**Corollary 1 (periodic-defect evaluation and costs).** [proved] Let `p` have exact period `q|L` and `d=d(g,p)`. For one read `Y`, the exponent profile `(M_theta(Y,g))_{theta=0}^{L-1}` and `S_g(Y)` are computable by:
1. compute `c_{r,a}(Y)` and the `q` background values `B_p(Y,t)` in `O(L + min(q^2, |Sigma| q log q))` word operations;
2. for every `theta in Z_L` evaluate `Delta_theta(Y,g;p)` in `O(d)` word operations (so `O(dL)` for all `L` rotations) and form `M_theta = B_p(Y, theta mod q) + Delta_theta(Y,g;p)`;
3. evaluate `S_g(Y) = sum_{theta=0}^{L-1} 57^{M_theta}` exactly. This step is **not** `O(1)` per rotation or `O(L)` word operations: the terms have `Theta(L)` bits, so a power table or Horner accumulation costs `O(L)` big-integer operations, i.e. `O(L^2/w)` word operations with `w=Theta(log(nL))`, as in Proposition 1.

Thus the **exponent-profile stage** costs `O(L + min(q^2, |Sigma| q log q) + dL)` word operations per read, and `O(n(L + min(q^2, |Sigma| q log q) + dL))` per candidate over `n` reads, plus the big-integer `S_g(Y)` evaluation and product comparison of Proposition 1. In particular the exponent-profile stage is `O(nL)` when `d = O(1)` and either `q = O(sqrt(L))` (direct `q^2` background) or `q = O(L/log L)` (convolution background); the subsequent exact `S` accumulation is still charged separately (repair R-FLR-5).

*Proof.* Immediate from Lemmas 4 and 5 and the accounting of Proposition 1. ∎

**Corollary 2 (background cancellation for a close pair).** [proved] If `g,g'` are both within defect sets of the same periodic background `p` (exact period `q`), then for every read
```
M_theta(Y,g) - M_theta(Y,g') = Delta_theta(Y,g;p) - Delta_theta(Y,g';p),
```
which depends on at most `d(g,p)+d(g',p)` positions per `theta` and is zero at positions where `g,g',p` agree. In particular the background `B_p(Y,theta mod q)` cancels in the match-count difference (but not in `S_g` itself, which is nonlinear).

*Proof.* Subtract Lemma 5 for `g'` from Lemma 5 for `g`. ∎

## 6. Consequence for the `B=L` speed question

**Proposition 2 (what is obtained).** [proved as a combination of existing and new pieces]

1. **SEP pairs (imported; already `O(nL)` at threshold in the separated case, but not in the §4.4(a) constant-factor Bayes form).** Let `(g,g')` be distinct rotation classes that are SEP in the sense of [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (rotation distance `>= d_1(L)`, or one word `tau_0(L)`-separated). Lemma C there gives majority-vote error at most `exp(-0.0162 m_1) <= delta/(4k)` under each hypothesis for `m_1 = ceil(ln(4k/delta)/0.0162) = O(t+ln k)` reads (Lemmas V1-V2, Corollary V), with each vote costing `O(L^2)` word operations directly. In the tournament `SEPTOUR_L` of that note, the SEP phase costs `O(k^2 m_1 L^2)` when no non-SEP contest is run (in particular `O(nL)` at the Theorem-TC threshold when the truth is `tau_0(L)`-separated, by Theorem SEP-TOUR item 2) and `O(k^2 nL)` worst case (item 3). This is imported and is a sequential fixed-read test; it does **not** furnish the §4.4(a) alternative, as the remark below shows. (By [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) the class SEP is contained in the computable larger class SEP*.)
2. **All pairs, exact sign, near-linear profile.** Proposition 1 gives the exact profile in `O(n L log L)` word operations, plus the separate big-integer evaluation of `S_g(Y)` and exact comparison of the two `O(nL)`-bit products.
3. **Near-periodic close pairs, structural decomposition.** For a pair admitting a common exact-period-`q` background `p` with defects `d=d(g,p)`, `d'=d(g',p)`, Corollary 1 gives the exponent profiles in `O(n(L + min(q^2, |Sigma| q log q) + (d+d')L))` word operations (the two `O(dL)` defect stages add), plus the separate big-integer `S` evaluation and product comparison of Proposition 1. The exponent-profile stage is `O(nL)` when `d+d'=O(1)` and `q=O(sqrt(L))` (direct) or `q=O(L/log L)` (convolution), but the full exact `S_g,S_{g'}` evaluation still carries the big-integer accumulation cost. Here `Delta_theta` is not `q`-periodic in `theta`; all `L` rotations are scanned, giving `(d+d')L`, not `q(d+d')` (repair R-FLR-7).

**Remark (why item 1 is not the §4.4(a) alternative).** [proved counterexample] Section 4.4(a) of [tournament-composition-506.md](tournament-composition-506.md) allows a two-sided test only if
```
Pr_g[phi=0] + Pr_{g'}[phi=1] <= C' * sum_Y min(P_g^m(Y), P_{g'}^m(Y))
```
at `m = n/C''` reads for absolute constants `C', C''`. Lemma C's majority vote gives `exp(-0.0162 m)` in `m` reads, and that can fail the displayed inequality for every constant `C'`. Take `L=9`, `g=ACACACACA`, `g'=GGGGGGGGT` (both primitive, `d(g,g')=9=d_1(9)`, so the pair is SEP by the distance branch; `tau_0(9)=13`). Exact enumeration over all `4^9` reads gives
```
rho := sum_Y min(P_g(Y), P_{g'}(Y)) = 492173569008 / (9 * 60^9) = 5.426433989673831... x 10^{-6},
p_g := Pr_g[vote != g] = 1.011248459766994... x 10^{-6},
p_{g'} := Pr_{g'}[vote != g'] = 6.078502049873304... x 10^{-6}.
```
At `m=200` reads, the probability that the majority vote errs under `g` is at least
`C(200,101) p_g^{101} (1-p_g)^{99} > 10^{506} * rho^{200}`
(exact computation), so no absolute `C'` bounds the majority-vote error by `C' rho^m` for all `m`. Since an absolute `C''` permits `m=n/C''=200` at arbitrarily large `n`, the §4.4(a) form fails; the imported Theorem SEP-TOUR uses the `exp(-0.0162 m_1)` bound directly and is unaffected. Repairs R-FLR-8; checked exactly by [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py) part [E].

**What remains open (the actual §4.4(a) gap).** [open] A worst-case `O(nL)` word-RAM method that, for every two words `g,g' in C_L` (including the remaining close non-SEP* pairs) and every read multiset, outputs either the exact strict sign of `Lambda(g,g')` or a two-sided test with the error bound required by Theorem TC. The hard case is now the non-SEP* regime of the audited [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md): pairs of distinct rotation classes with `beta(g,g') > 0.40`, where `beta(g,g') = sum_theta f^{e_theta}`, `f = (sqrt(57)+1)/30`, and `e_theta = mm(rot_theta g', g)`. By Lemma S there, both words have a non-zero shift with self-distance `< tau_*(L) = ceil((ln(2.5 L) + ln(8.7 L))/1.255) = Theta(ln L)` and `d(g,g') < ln(L/0.40)/1.255 = O(ln L)`. Since SEP is contained in SEP* (the computable `beta^ <= 0.405` class with `d_0(L)=ceil(ln(8L)/1.255)`) and not-SEP* forces `beta > 0.40`, this strictly shrinks the older non-SEP `tau_0(L)`-non-separated regime (repair R-FLR-9). The worst-case `O(nL)` exact-sign / two-sided guarantee remains **open**.

## 7. Verifier

[verify_506_x10_fastlr.py](verify_506_x10_fastlr.py) (standard library only, exact integer/Fraction arithmetic) checks:
* **[A] Lemma 1 profile formula** against the channel definition `K(a,a)=19/20`, `K(a,b)=1/60`, the cancellation of `(1/L)(1/60)^L` in read-law ratios, and the strict-sign/tie convention (exhaustive for `L=2,3`, samples for larger).
* **[B] Lemma 2 convolution identity**: the repaired cyclic convolution with reversed `chi` equals direct `M_theta`; the originally printed `tilde eta` convolution is checked to equal `M_{-theta}`, including the explicit `L=4` counterexample.
* **[C] Lemma 3** sum identity, dominance decomposition (exact Fraction scaling and bounds) and exact tail bound.
* **[D] Lemmas 4-5 and Corollaries 1-2**: residue indexing `p_{(r+t) mod q}`, background depends only on `theta mod q`, the repaired defect-set formula and the counterexample to the old printed formula, Corollary 1 evaluation equals direct `S_g(Y)`, and Corollary 2 cancellation.
* **[E] Proposition 1 exact sign**: convolution profiles give the same `S_g(Y)` and exact `Lambda` sign as direct evaluation (and as exact Fraction channel products for small `L`), sampled and exhaustively over ordered pairs for `L=2,3`.
* **[F] SEP/non-SEP classification sanity** on small `L` (consistent with `d_1, tau_0` definitions, with `is_sep` requiring distinct rotation classes), plus an explicit `L=36` `tau_0`-separated word check. It does not prove SEP-TOUR or the imported bounds (those are in [tournament-bl-sep-506.md](tournament-bl-sep-506.md) and audited separately).

Default run is under 20 seconds and peak memory well under 1.5 GB (small exact instances only). `--mutate` applies 10 semantic mutations (including convolution orientation, residue indexing, the old printed Lemma 5 formula, tail factor, and self-separation). The independent audit checker [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py) shares no code with this verifier and adds exact big-integer convolution, the `L=9` SEP counterexample enumeration, and threshold checks (repair R-FLR-10).

## Ledger

**Question:** Is there an `O(nL)` (or `O(nL)` per pair) method to decide the exact strict sign of $\Lambda(g,g')=\sum_r \log(P_g(Y_r)/P_{g'}(Y_r))$ for two candidates in $C_L$, `B=L=h`, $\epsilon=1/20$?

**Result:** Partial. Proved: exact profile formula $P_g(Y)=(1/L)(1/60)^L\sum_\theta 57^{M_\theta(Y,g)}$ (Lemma 1); exact all-rotation profile stage in $O(L\log L)$ word operations per read via four cyclic convolutions (Lemma 2, Proposition 1), with exact $S_g(Y)$ evaluation and comparison of the two $O(nL)$-bit products charged separately as big-integer costs; periodic-defect exponent profile in `O(L + min(q^2, |Sigma| q log q) + dL)` word operations per read (Lemmas 4-5, Corollary 1), with the exact `S` accumulation still a separate big-integer cost. SEP pairs have the imported SEPTOUR majority-vote contest at `O(nL)` at threshold in the separated case, but it is not the §4.4(a) constant-factor Bayes form (an explicit `L=9` SEP pair shows that form fails); SEP is contained in the newer audited SEP* class. The worst-case `O(nL)` exact-sign / two-sided test for the remaining non-SEP* pairs (`beta > 0.40`, both words `tau_*(L)=Theta(ln L)`-near-periodic, `d=O(ln L)`) remains **open**.

**Epistemic class:** proved elementary identities and algorithmic cost bounds; imported SEPTOUR/SEP* consequences; open remainder. Independently audited: PASS with repairs R-FLR-1..R-FLR-10, applied in place ([x10-fastlr-506-review.md](x10-fastlr-506-review.md)), not Lean-checked.

**Assumptions:** scope lock; exactly $\epsilon=1/20$; `B=L=h`; reads are noisy rotations (uniform start, iid substitution); word-RAM with `Theta(log(nL+2))`-bit words for the profile stage, exact big-integer arithmetic for `S` evaluation and product comparison as stated in Proposition 1; SEP/SEP* thresholds and theorems imported from the cited notes.

**Evidence:** proofs above; [verify_506_x10_fastlr.py](verify_506_x10_fastlr.py); independent audit checker [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py); [x10-fastlr-506-review.md](x10-fastlr-506-review.md).

**Failed approaches:** no worst-case `O(L)` anchor method was proved for arbitrary near-periodic words (anchors can be non-unique); no `O(nL)` exact big-integer accumulation/product-sign method was proved; the majority-vote test does not meet the §4.4(a) constant-factor Bayes form even on a SEP pair.

**Recommended next packet:** attack the non-SEP* close log-near-periodic pair case (`beta > 0.40`, both words near-periodic with `tau_*(L)=Theta(ln L)` and `d=O(ln L)`) by combining Corollary 1 with the near-period structure (near-period `s`, `q=gcd(s,L)` or the coset walk in [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) §5), aiming for an `O(nL)` exponent profile plus an exact sign or a two-sided test satisfying Theorem TC's error condition; handle near-squares separately.
