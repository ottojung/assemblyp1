# `B > L` balanced-composition near-twin contest residual: exact subclass exclusion and obstruction (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (proved exclusion on an explicit subclass, plus an explicit obstruction condition); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-30, branch `research/506-s51-bl-balanced-neartwin-contest-residual-20261230`, based on `origin/optimal-noisy`. It gives one precise, checkable statement about the `B > L` near-twin contest residual: the balanced-composition subclass (equal level-1 letter laws) is certified outside the residual for every read length `L <= 2.2 x 10^9`, and for larger `L` it can remain only under an explicit tiny-gcd/short-first-difference obstruction. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

As in [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) and [near-twin-residual-506.md](near-twin-residual-506.md). Primitive circular DNA genomes `S, g in C_B`, `B > L >= 2`; unknown true length `h = |S|`, `L <= h <= B`; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`; symmetric substitution `epsilon = 1/20`, `lambda = 14/15`. Confidence `0 < delta <= 1/8`, `t = log2(1/delta) >= 3`; promise `n >= C N*(B,L,delta)`, `C = 3 x 10^14` unless named; `c_B = ln 2/(684 v5)`, `v5 = 45472/855`, `C c_B ~ 5.716 x 10^9`; `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`; `G0 = 0.0111 C = 3.33 x 10^12`; `Q_LC = 4.2 x 10^-4 C`. Near-twin: `|g| != |S|`, `D_B(q_S,q_g) < kappa L/B^3`. `g0 = gcd(|S|,|g|)`, `a=|S|/g0`, `b=|g|/g0`, `lcm = a b g0`. `p_w^{(j)}` is the level-`j` cyclic-window law of `w`; `k(S,g)` is the first differing level (least `j>=1` with `p_S^{(j)} != p_g^{(j)}`, or `+infinity` if none up to the compared range; for near-twins `k(S,g) <= L` by Lemma D of [near-twin-narrow-506.md](near-twin-narrow-506.md)). `R_{B>L}` is the residual class of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) (near-twin, Guard T failing, no menu contest of `TOUR5_B` certified).

Imported (audited/proved elsewhere):
- Lemma GCD / (R2) [near-twin-residual-506.md, Lemma GCD; uniform-near-twin-contest-506.md Thm 5(3)(b)]: `(R2)` is `L*lcm^2/B^4 > 5.5 x 10^8`; it implies `g0 < sqrt(L/5.5 x 10^8)` and `a,b > sqrt(5.5 x 10^8 L) > 5.5 x 10^8`; in particular `g0 = 1` whenever `L < 2.2 x 10^9`.
- Lemma K [near-twin-residual-506.md]: if `p_S^{(j)} = p_g^{(j)}` for some `1 <= j < min(|S|,|g|)`, then `g0 >= j+1`; in particular `k(S,g) <= g0` when the first differing level exists (`p_S != p_g`).
- Theorem 5(3)(b) / Theorem M [uniform-near-twin-contest-506.md]: failure of (R2), i.e. `L*lcm^2/B^4 <= 5.5 x 10^8`, makes the one-marginal contest certified under the promise.
- Corollary N1 / Proposition E [near-twin-residual-506.md]: equal-`(L-1)`-law pairs satisfy `g0 >= L` and so fail (R2); the explicit family `S_a = A^a (A^{L-2}C)^a`, `S_{a+1}` has equal level-1 law `( (L-1)/L, 1/L, 0, 0 )`, `g0=L`, and is certified (`Gamma <= 80612.2 < G0`).

## 1. Balanced-composition subclass (definition)

**Definition (balanced-composition near-twin, B>L).** A cross-length pair `(S,g)` with `S,g in C_B`, `B>L>=2`, `|S| != |g|`, is *balanced-composition* if its level-1 letter laws agree:

`p_S^{(1)}(x) = n_x(S)/|S| = n_x(g)/|g| = p_g^{(1)}(x)` for every `x in {A,C,G,T}`,

equivalently `k(S,g) >= 2`.

This is the cross-length composition-balance analogue of the B=L balanced thread (which used the stronger uniform condition `n_x = L/4` for both words). Uniform-balanced cross-length pairs (`n_x(S)=|S|/4`, `n_x(g)=|g|/4`, when `4` divides both lengths) are a special case. Proposition E is a non-uniform balanced-composition example.

## 2. Main statement (proved)

**Proposition (balanced-composition B>L near-twins are outside the residual below the gcd barrier).** [proved by imported Lemma GCD + Lemma K + Theorem 5(3)(b); finite arithmetic sanity in the verifier]

Let `(S,g)` be a balanced-composition cross-length near-twin candidate: `S,g in C_B`, `B>L>=2`, `|S|!=|g|`, `D_B(q_S,q_g) < kappa L/B^3`, and `k(S,g) >= 2`.

1. (**gcd obstruction**) `g0 = gcd(|S|,|g|) >= k(S,g) >= 2`.
2. (**small-L exclusion**) If `L <= 2.2 x 10^9`, then (R2) fails: `g0 < sqrt(L/5.5 x 10^8) <= 2` together with `g0 >= 2` is impossible, hence `L*lcm^2/B^4 <= L/g0^2 <= L/4 <= 5.5 x 10^8`. Therefore the one-marginal contest is certified under the promise (Theorem 5(3)(b)), and `(S,g)` is not in `R_{B>L}`.
3. (**large-L obstruction form**) If `(S,g) in R_{B>L}`, then necessarily `L > 5.5 x 10^8 * g0^2` (in particular `L > 2.2 x 10^9` since `g0 >= 2`), `2 <= k(S,g) <= g0 < sqrt(L/5.5 x 10^8)`, and the Theorem R spread/score conditions hold (`N = L-k+1 > L(1-2x10^-9)`, `beta(f_*) > 2.1 x 10^7 g0^2 (1-2x10^-9) - 1`, every menu score failing).
4. (**certified witness class**) The equal-`(L-1)`-law family `S_a = A^a (A^{L-2}C)^a`, `S_{a+1}` (`L>=3`, `a>=1`) is balanced-composition (`k=L`) but never in `R_{B>L}`: it fails (R2) because `g0=L`, and moreover `Gamma <= 80612.2 < G0` (Proposition E).

*Proof.* (1) Balanced composition gives `k(S,g) >= 2`. For the `g0 >= k(S,g)` bound, apply Lemma K at `j := k(S,g)-1`: levels `1,...,j` agree, and `j < k(S,g) <= L <= min(|S|,|g|)` (the near-twin condition gives `p_S != p_g` and hence `k(S,g) <= L` by Lemma D), so Lemma K yields `g0 >= j+1 = k(S,g)`. (The `j=1` case already gives `g0 >= 2`.) (2) By Lemma GCD, `(R2)` would imply `g0 < sqrt(L/5.5 x 10^8) <= 2` for `L <= 2.2 x 10^9`, i.e. integer `g0 <= 1`, contradicting `g0 >= 2`; hence (R2) fails. Equivalently and directly, `L*lcm^2/B^4 <= L/g0^2 <= L/4 <= 5.5 x 10^8` (Lemma GCD plus `g0>=2`, `L<=2.2x10^9`). Theorem 5(3)(b) certifies the one-marginal contest under the promise. (3) is the contrapositive together with Theorem R (R3-wide and the `f_*` spread bound); `L > 2.2 x 10^9` follows from `L > 5.5 x 10^8 * g0^2 >= 2.2 x 10^9` and the integer boundary exclusion in (2). (4) is Proposition E plus Corollary N1. QED.

## 3. What this means (and does not mean)

- This is a **proved fast contest/certificate on an explicit subclass**: balanced-composition (`k>=2`) cross-length near-twins are certified for all `L <= 2.2 x 10^9` by the existing one-marginal contest (no new contest needed).
- It gives an **exact obstruction** for the remaining balanced-composition case at very large `L`: any balanced-composition member of `R_{B>L}` would need a common length factor `g0>=2` but still smaller than `sqrt(L/5.5 x 10^8)`, with first difference at level `<=g0` and huge spread. No such pair is known.
- It does **not** claim `R_{B>L}` is empty, does **not** close the unbalanced (`k=1`) case, and does **not** close milestone 2.
- The unbalanced `k=1` case is the residual content for `L < 2.2 x 10^9` identified by Theorem R / [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md) §5.

## 4. Evidence / verifier

[verify_506_bl_balanced_neartwin_contest_residual.py](verify_506_bl_balanced_neartwin_contest_residual.py) (stdlib only, deterministic) checks:
- imported constant brackets (`c_B`, `C*c_B`, `kappa`, `G0`, `Q_LC`, `(98/225)/kappa`, `R2` threshold);
- (R2) arithmetic and the `L < 2.2 x 10^9` / `g0>=2` exclusion boundary;
- Lemma K on small primitive cross-length pairs over alphabets `AC/ACG/ACGT` (the `k>=2 => g0>=2` consequence and level-1 agreement);
- explicit balanced-composition witnesses (uniform and non-uniform), confirming `k>=2`, `g0>=2`, and (R2) impossible at their small `L`;
- the exclusion-logic contrapositive (`g0>=sqrt(L/5.5e8)` iff (R2) fails by the Lemma GCD upper bound).

Run: `python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_balanced_neartwin_contest_residual.py --mutate` (prints `MUTATION FAIL`, exit 1).

## 5. Recommended next packet

Attack the complementary unbalanced case `g0=1`, `k=1`, `L < 2.2 x 10^9` (different letter compositions): prove `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` for near-twin cross-length pairs, or construct an explicit counterexample satisfying all §4 necessary conditions of [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md).

## References

- [bl-neartwin-residual-506.md](bl-neartwin-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [near-twin-residual-506-review.md](near-twin-residual-506-review.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Give one precise, checkable statement about the `B>L` near-twin contest residual beyond `C/R(k)`: either a proved fast contest/certificate on an explicit subclass, or an exact obstruction/witness showing why existing contests do not cover it.

**Result:** Defined the balanced-composition subclass (`k(S,g)>=2`, equal level-1 letter laws; includes uniform-balanced pairs). Proved (by imported Lemma K + Lemma GCD + Theorem 5(3)(b)): for `L <= 2.2 x 10^9` every balanced-composition near-twin fails (R2) and is certified by the one-marginal contest, so it lies outside `R_{B>L}`. For larger `L`, a balanced-composition residual member would require `g0>=2`, `2 <= k <= g0 < sqrt(L/5.5x10^8)`, and the Theorem R spread/score obstruction. The Proposition E equal-`(L-1)`-law family is a certified balanced-composition witness (`g0=L`, `Gamma <= 80612.2 < G0`).

**Epistemic class:** proved composition of audited imported statements + finite arithmetic sanity checks. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; `B>L>=2`; `0 < delta <= 1/8`; promise `n >= C N*`; imported audited Lemmas GCD/K and Theorem 5(3)(b)/Theorem M/Proposition E/Corollary N1 as cited.

**Evidence:** [verify_506_bl_balanced_neartwin_contest_residual.py](verify_506_bl_balanced_neartwin_contest_residual.py) (`OK: 18246 checks passed`); `--mutate` gives `MUTATION FAIL` (exit 1). `python3 scripts/check-research-docs.py` passes.

**Failed approaches:** none new (this packet isolates a certified subclass and states the remaining obstruction; it does not attempt residual closure).

**Recommended next packet:** attack the complementary unbalanced case `g0=1`, `k=1`, `L < 2.2 x 10^9` (single-letter composition contrast): prove the Phi-kept spread target `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` or construct an explicit counterexample satisfying all `R_{B>L}` necessary conditions.

**Branch:** `research/506-s51-bl-balanced-neartwin-contest-residual-20261230`
**Commit:** (this commit)
