# The `B = L` cheap rounded-likelihood contest (D24(c), #506, exactly `epsilon = 1/20`)

Status: **research note, proved here (elementary budget/cost specialization of audited ingredients); not independently audited, not Lean-checked.** Session 51, 2026-12-24, branch `research/506-s51-blcheap-20261224`, based on `origin/optimal-noisy` at `63605b4b`. It records the small `B = L` first step suggested by D24(c): the cheap rounded-likelihood phase of `TOUR2_B` already settles every same-length pair whose Bhattacharyya distance is above an absolute constant, and Lemma S shows that a `B = L` near-twin needs `L > 380`. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported, audited)

Exactly `epsilon = 1/20`, `B = L = h >= 2`, alphabet `Sigma = {A,C,G,T}`. A candidate is a circular word `g in Sigma^L` (a rotation-class representative); truths lie in `C_L := C_506(L) intersect Sigma^L / rotation`. A read is `Y in Sigma^L`: under truth `S`, pick `phi in Z_L` uniformly and apply the substitution channel `K` independently, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`). The read law is `q_g(y) = (1/L) sum_phi prod_{j=0}^{L-1} K(g_{j+phi}, y_j) > 0`.

Parameters (as in [tournament-bgl-506.md](tournament-bgl-506.md) / [near-twin-narrow-506.md](near-twin-narrow-506.md), audited): `t = log2(1/delta) >= 3` (`0 < delta <= 1/8`), `k <= 16` raw-complete branches, `C = 3 * 10^14`, `n_2 = n - floor(n/2) >= n/2` second-half reads, `m' = floor(n_2 / L)`, `delta'' = delta/(8 e k)`, `eta = ln(1/delta'')`. For read laws `p,q`, `D_B(p,q) = -ln BC(p,q)`, `BC(p,q) = sum_y sqrt(p(y)q(y))`.

Imported audited facts (used by reference only):

* **(X5(4), PROVED-AUDITED, E07 of [m2-gap-map-506.md](m2-gap-map-506.md)).** `N*(L,L,delta) >= 10^-8 * L * (t + ln L)`.
* **(Lemma S, [near-twin-narrow-506.md](near-twin-narrow-506.md), PASS R-NT-1..R-NT-9).** For distinct rotation classes `S,g in C_506(L)` of the same length `L`, `D_B(q_S,q_g) >= lambda^2 / (2 L^2) = (98/225) / L^2 >= 0.435555.../L^2` (`lambda = 14/15`).
* **(Lemma R, [tournament-bgl-506.md](tournament-bgl-506.md), PASS R-BG-1..R-BG-10).** For circular words `g,g'` with `|g|,|g'| <= B` and `m <= n` reads, a value `Lambda^(g,g') = sum_{r=1}^{m} (l^_g(Y_r) - l^_{g'}(Y_r))` with `|Lambda^(g,g') - Lambda(g,g')| <= 1` is computable in `O(m (|g|+|g'|) L)` word operations plus one-time `o(nL)` log-table preprocessing; it is exactly antisymmetric. Here `Lambda(g,g') = sum_{r=1}^{m} ln(q_g(Y_r)/q_{g'}(Y_r))`.
* **(TC / two-sided form, [tournament-composition-506.md](tournament-composition-506.md), PASS R-TC-1..R-TC-8; used as in Theorem T of near-twin-narrow, R-NT-4).** The rounded test `phi = 1[Lambda^(g,g') > 0]` has `Pr_S[phi fails against g]` controlled by the Markov/Chernoff bounds below; in particular it is the cheap-phase shape used inside `TOUR2_B` / Theorem TC.

## 2. Budget and threshold (proved)

**Proposition 2.1 (B=L cheap-phase budget).** [proved] Assume `n >= C N*(L,L,delta)`, `C = 3*10^14`. Then
`m' = floor(n_2/L) >= 1.5 * 10^6 * (t + ln L) - 1`.

*Proof.* `n_2 >= n/2 >= C N*(L,L,delta)/2 >= (3*10^14 / 2) * 10^-8 * (t + ln L) = 1.5*10^6 * (t + ln L)`. Dividing by `L` and using `floor(x/L) >= x/L - 1` gives the claim.  QED.

**Lemma 2.2 (eta bound).** [proved] For `k <= 16` and `t >= 3`,
`eta = ln(8 e k) + t ln 2 <= ln(128 e) + t ln 2 <= 5.852 + 0.693147 * t`, hence
`1.5 * eta + 0.5 <= 9.278 + 1.03972 * t <= 4.14 * t`.

*Proof.* `delta'' = delta/(8 e k) >= delta/(128 e) = 2^{-t} / (128 e)`, so `eta <= t ln 2 + ln(128 e)`. Numerically `ln(128 e) = 7 ln 2 + 1 <= 5.852030...` and `1.5*ln(128 e) + 0.5 <= 9.278045...` Also `9.278045 + 1.03972*t <= (9.278045/3 + 1.03972)*t <= 4.1324*t <= 4.14*t` for `t >= 3`. The endpoint `t=3, k=16` is checked exactly by the verifier (`1.5*eta+0.5 < 12.398 < 12.42 = 4.14*3`).  QED.

**Proposition 2.3 (uniform B=L distance threshold).** [proved] Under the promise of Proposition 2.1, for distinct rotation classes `S,g in C_506(L)`,
`m' * D_B(q_S,q_g) >= 1.5 * eta + 0.5` whenever
`D_B(q_S,q_g) >= D_thr(L,t) := 4.14 * t / (1.5 * 10^6 * (t + ln L) - 1)`.
Moreover `D_thr(L,t) < 2.76 * 10^-6` for every `L >= 2`, `t >= 3` (and `D_thr(L,t) -> 0` as `L -> infinity` for fixed `t`; `D_thr(L,t) -> 4.14/1.5*10^6 = 2.76*10^-6` from below as `t -> infinity`, at fixed `L`).

*Proof.* The first claim is Propositions 2.1 and Lemma 2.2. For the uniform bound, compare `D_thr(L,t)` with `2.76*10^-6 = 4.14/1.5*10^6`: cross-multiplying (all positive) gives `4.14*t * 1.5*10^6 < 4.14*(1.5*10^6*(t+ln L) - 1)` iff `0 < 4.14*(1.5*10^6*ln L - 1)`, which holds since `L >= 2` (`ln L >= ln 2`). Hence `D_thr(L,t) < 2.76*10^-6` for every `L >= 2`, `t >= 3`. (Dropping `ln L` instead gives only the weaker `4.14/(1.5*10^6 - 1/3) = 2.7600006...*10^-6`; the audit verifier [verify_506_blcheap_audit.py](verify_506_blcheap_audit.py) checks both the true bound and this weaker dropped-ln-`L` bound.) The `t -> infinity` limit at fixed `L` is `4.14/1.5*10^6 = 2.76*10^-6`.  QED.

*Remark (the prompt's round constant).* Since `2.76*10^-6 < 3.0*10^-6`, the condition `D_B(q_S,q_g) >= 3.0*10^-6` is also sufficient under the same promise; it is a looser convenient constant.

## 3. Which B=L pairs the cheap phase settles

**Proposition 3.1 (cheap rounded-likelihood decision, B=L).** [proved] Let `S,g in C_506(L)` be distinct rotation classes, `|S|=|g|=L`, and condition on the first tournament half as in TC (so the candidate set is fixed and contains `S` on the good first-half event). On the `m'`-read rounded statistics `Lambda^` of Lemma R,
`Pr_S[Lambda^(g,S) >= eta] <= e * delta''`, and
`Pr_S[Lambda^(S,g) <= eta] <= e^{(eta+1)/2} * exp(-m' * D_B(q_S,q_g))`.
Consequently, if `D_B(q_S,q_g) >= D_thr(L,t)` (in particular if `D_B(q_S,q_g) >= 2.76*10^-6`), then
`Pr_S[Lambda^(S,g) <= eta] <= delta''`.

*Proof.* Since `|Lambda^-Lambda| <= 1` (Lemma R), `Lambda^(g,S) >= eta` implies `Lambda(g,S) >= eta-1`, and `Lambda^(S,g) <= eta` implies `Lambda(S,g) <= eta+1`. Markov gives `Pr_S[Lambda(g,S) >= eta-1] <= e^{-(eta-1)} = e*e^{-eta} = e*delta''` because `E_S exp(Lambda(g,S)) = 1`. Bhattacharyya--Chernoff gives `Pr_S[Lambda(S,g) <= eta+1] <= e^{(eta+1)/2} BC(q_S,q_g)^{m'} = e^{(eta+1)/2} exp(-m' D_B(q_S,q_g))` because `E_S exp(-Lambda(S,g)/2)=BC(q_S,q_g)^{m'}`. The final implication is Proposition 2.3: `m'*D_B >= 1.5*eta+0.5 >= (eta+1)/2 + ln(1/delta'')`.  QED.

**Corollary 3.2 (B=L settled / near-twin band).** [proved] For same-length `S != g` in `C_506(L)`:
(a) the cheap phase settles the pair under the promise once `D_B(q_S,q_g) >= 2.76*10^-6` (sufficient, uniform in `L>=2,t>=3`);
(b) by Lemma S, `D_B(q_S,q_g) >= 0.435555/L^2`, so (a) holds whenever `0.435555/L^2 >= 2.76*10^-6`, equivalently `L <= 397`;
(c) using the looser round constant `3.0*10^-6` gives the sufficient range `L <= 381` (i.e. a near-twin below `3.0*10^-6` needs `L >= 382`, and below the sharper `2.76*10^-6` needs `L >= 398`).

*Proof.* (a) is Proposition 3.1. (b),(c) are the elementary inequalities `L^2 <= 0.435555/2.76*10^-6 = 157810.8...` and `L^2 <= 0.435555/3.0*10^-6 = 145185`, whose integer square-root cutoffs are `397` and `381` respectively. The exact `t=3` crossover against the non-uniform `D_thr(L,3)` is `L=709` (checked by the verifier), which is weaker (easier) because it uses the actual `ln L` budget rather than the uniform `t->infinity` bound.  QED.

*Interpretation (D24(c), B=L).* The `m'=floor(n_2/L)` cheap phase is the `B=L` specialization of `TOUR2_B`'s cheap phase: it settles every same-length pair whose `D_B` is above a fixed constant (`2.76*10^-6`, or `3.0*10^-6` conservatively). A same-length near-twin below that constant is possible only for sufficiently large `L` (`L >= 398` under the sharp uniform constant, `L >= 382` under `3.0*10^-6`; the actual `t=3` crossover is `L >= 710`). This is exactly the B=L small checkable step: the cheap phase is not the obstruction at small/moderate `L`; the obstruction is the large-`L` near-twin band.

## 4. Cost and TC plug-in (B=L)

**Proposition 4.1 (word-RAM cost, B=L).** [proved, cost bound] Under the word-RAM model with `Theta(log(nL+2))`-bit words (scope lock), for one candidate pair `(g,g')` with `|g|=|g'|=L`:
(a) direct evaluation of one read log-likelihood term `ln q_g(Y)` by the defining sum over all `L` rotations costs `O(L^2)` word operations (`L` rotations times `L` symbol comparisons/arithmetic); therefore `m'` reads cost `O(m' * L^2) = O((n/L) * L^2) = O(nL)` per pair;
(b) the rounded table/log evaluation of Lemma R gives the same `Lambda^` in `O(m' (|g|+|g'|) L) = O(m' * L^2) = O(nL)` per pair, plus one-time `o(nL)` preprocessing;
(c) over at most `k-1 <= 15` opponents of the truth (and `O(k^2)` total pairs), the B=L cheap phase is `O(k^2 * nL) = O(nL)` word operations.

*Proof.* (a) is the direct formula for `q_g(Y)`; the index arithmetic is mod `L`. (b) is Lemma R with `B=L`, `m=m'`. (c) multiplies by the pair count and uses `k <= 16` fixed.  QED.

**Proposition 4.2 (TC plug-in, two-sided form).** [proved] The B=L cheap phase is compatible with the `TOUR2_B` / Theorem TC shape in its two-sided rounded form:

* (antisymmetry) `Lambda^(g,g') = -Lambda^(g',g)` exactly (Lemma R).
* (wrong-way error) for a fixed wrong candidate `g != S`, `Pr_S[S does not strongly beat g] <= e^{(eta+1)/2} exp(-m' D_B(q_S,q_g))` and `Pr_S[g strongly beats S] <= e*delta''` (Proposition 3.1 / Theorem T argument).
* (two-sided bounded-loss form) for the decision `phi = 1[Lambda^(S,g) > 0]` on `m'` reads, `Pr_S[Lambda^(S,g) <= 0] <= e * sum_y min(P_S^{m'}(y), P_g^{m'}(y)) <= e * exp(-m' D_B(q_S,q_g))` and symmetrically `Pr_g[Lambda^(g,S) <= 0] <= e * sum_y min(P_S^{m'},P_g^{m'})`; hence `Pr_S[phi=0] + Pr_g[phi=1] <= 2e * sum_y min(P_S^{m'},P_g^{m'})`. This is the TC §4.4 two-sided form (the same calculation as Corollary LT-TC of [nearpercontest-506.md](nearpercontest-506.md) / Theorem T of [near-twin-narrow-506.md](near-twin-narrow-506.md), at `B=L`).
* (role in `TOUR2_B`) on the first-half event `E` (truth retained), strong-beating `S` against every other candidate means the cheap phase outputs `S`; failure over `k-1` opponents is controlled by `(k-1)*delta''` plus the near-twin condition. This is exactly the `B=L` instance of `TOUR2_B` step 1 / Theorem TOUR2 in [tournament-bgl-506.md](tournament-bgl-506.md), with the `B=L` budget supplied by X5(4).

*Proof.* Antisymmetry is by construction. The wrong-way bounds are Proposition 3.1. The two-sided sum bound uses `Lambda^<=0 => Lambda<=1` and `Pr_S[Lambda<=1] <= e sum_y min(P_S^{m'},P_g^{m'})`, and the symmetric `g`-side inequality (the same as R-NT-4 / Corollary LT-TC). The `TOUR2_B` role is a direct specialization of tournament-bgl-506.md Theorem TOUR2, items 1--2, with `B=L` and the X5(4) budget.  QED.

## 5. What remains (open)

[open] **The B=L near-twin band.** The cheap `m'=floor(n_2/L)` phase does **not** by itself settle same-length pairs with `D_B(q_S,q_g) < D_thr(L,t)` (in particular below `2.76*10^-6`); by Corollary 3.2 this is possible only for large `L` (`L >= 710` at `t=3`, and larger for larger `t` when using the exact threshold). It remains open to decide that band in worst-case `O(nL)` per the #506 scope lock.

[open, but not a read-budget obstruction] Under the X5(4) promise the full second-half read budget `n_2` is ample up to very large `L` (the threshold `D_B >= 4.14*t/(1.5*10^6*L*(t+ln L)-1)` is below `0.435555/L^2` up to `L` of order `6*10^5` at `t=3`; see [nearpercontest-506.md](nearpercontest-506.md) Remark after Proposition BL). The obstruction is profile/log evaluation cost on large-`L` near-twins, not statistical power.

This note does not claim that non-`SEP*`/close pairs have large `D_B`, does not claim an `O(nL)` worst-case contest for all large-`L` near-twins, and does not change any M2 leaf label.

## 6. Evidence

The companion verifier [verify_506_blcheap.py](verify_506_blcheap.py) (stdlib only) checks: the X5(4) budget arithmetic; the eta/threshold inequalities and their `t>=3` endpoint; the uniform `2.76e-6` / round `3.0e-6` constants; the Lemma-S crossover calculations (`L<=381` for `3.0e-6`, `L<=397` for `2.76e-6`, exact `t=3` crossover `L=709`); the two-sided Markov/Chernoff inequalities on a small exact rational/product-law family; antisymmetry of the rounded sum; and the `O(m'*L^2)=O(nL)` count identity. A `--mutate` mode runs semantic mutations (all must be caught).

## Ledger

**Question:** Give a clean, proved, B=L-specialized statement of the cheap rounded-likelihood phase: exact constants, which pairs it settles (`D_B` threshold), why `L>380` is needed for near-twins, word-RAM cost, and how it plugs into TC (two-sided form). State what remains (the near-twin band).

**Result:** Proved (by specialization of audited ingredients). Under `C=3*10^14`, `X5(4)`, the `m'=floor(n_2/L)` rounded-likelihood cheap phase (Lemma R) has budget `m' >= 1.5*10^6*(t+ln L)-1` and settles every same-length pair with `D_B(q_S,q_g) >= D_thr(L,t) = 4.14*t/(1.5*10^6*(t+ln L)-1)`, in particular every pair with `D_B >= 2.76*10^-6` (uniform) and hence every pair with `D_B >= 3.0*10^-6`. Since Lemma S gives `D_B >= 0.435555/L^2` for distinct same-length members of `C_506(L)`, near-twins below `3.0*10^-6` require `L >= 382` (below `2.76*10^-6`, `L >= 398`; exact `t=3` non-uniform crossover `L >= 710`). Cost is `O(m'*L^2)=O(nL)` per pair (`O(k^2 nL)` total) in the `Theta(log(nL+2))`-bit word-RAM model. The test is exactly antisymmetric and has the TC two-sided rounded-likelihood form (`Pr_S[phi=0]+Pr_g[phi=1] <= 2e*sum_y min(P_S^{m'},P_g^{m'})`), plugging into `TOUR2_B` / TC step 1 exactly as the B=L cheap phase. Remaining: the large-`L` near-twin band below `D_thr(L,t)` (profile/log-evaluation obstruction, not read budget).

**Epistemic class:** proved elementary specialization/cost/budget calculation from audited ingredients (X5(4) E07; Lemma S R-NT-1..9; Lemma R R-BG-1..10; TC R-TC-1..8 / Theorem T R-NT-4). Not independently audited. No Lean.

**Assumptions:** scope lock (exactly `epsilon=1/20`, `B=L=h>=2`, unknown `h,B`, uniform-start iid substitution reads, word-RAM `Theta(log(nL+2))` bits); imported audited facts listed in §1.

**Evidence:** §2--§4 proofs; [verify_506_blcheap.py](verify_506_blcheap.py).

**Failed approaches:** none (this is a clean specialization/writeup, not a closure attempt).

**Recommended next packet:** independent audit of this B=L cheap-phase note (it is a small audited-ingredient specialization) and/or the large-`L` near-twin profile/log-evaluation subcase isolated in [nearpercontest-506.md](nearpercontest-506.md) §6.
