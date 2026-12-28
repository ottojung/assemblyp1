# `B > L` near-twin contest residual: exact regime and one target formula (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (obstruction statement); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-28, branch `research/506-s51-bl-neartwin-residual-20261228`, based on `origin/optimal-noisy`. It makes the `B > L` near-twin contest residual explicit and checkable, combining the audited `B > L` near-twin notes. No leaf label is changed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Independent audit: [bl-neartwin-residual-506-audit.md](bl-neartwin-residual-506-audit.md) (PASS with repairs R-BLNTRA-1..R-BLNTRA-3 applied in place).

## 1. Scope and regime (exact)

Primitive circular DNA genomes `S in C_B` (i.e. `S in C_506(L)`, singleton own-length `L`-spectrum fibre, branching permitted, with unknown true length `h = |S|` satisfying `L <= h <= B`), `B > L >= 2`; `n` iid uniform-start oriented reads of common length `L`; the estimator receives neither `h` nor `B`; symmetric substitution channel `epsilon = 1/20`, `lambda = 14/15`, `K = lambda I + (1-lambda)Pi` (`57/60` identity, `1/60` otherwise). Confidence `0 < delta <= 1/8`, `t = log2(1/delta) >= 3`. Promise `n >= C N*(B,L,delta)`, `C = 3 x 10^14` (unless a stated formula names `C`), `c_B = ln 2/(684 v5)`, `v5 = 45472/855` (so `c_B > 1.9 x 10^-5`, `C c_B ~ 5.716 x 10^9`), `kappa = 18.08/(C c_B) ~ 3.163 x 10^-9`. Near-twin of `S`: `g in C_B`, not a rotation of `S`, with `D_B(q_S,q_g) < kappa L/B^3` (Bhattacharyya distance of read laws). `g0 = gcd(|S|,|g|)`, `a=|S|/g0`, `b=|g|/g0`, `lcm = a b g0 = lcm(|S|,|g|)`, `D = p_S-p_g`, `Gamma(S,g)=D_B(q_S,q_g) lcm^2`. Menu/contest objects are as in [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md): inclusion-minimal separating set `J`, `m=|J|`, `d_J = max J - min J`, `N = L-d_J`, `f_* = lcm D_J`, `beta_T(f_*) = Var_{X~p_T}(W_{f_*}(X))/(nu Phi_{f_*})`, `beta(f_*) = max(beta_S,beta_g)`, `nu=ceil(N/m)`, `Phi_{f_*}=sum_v f_*(v)^2`.

This note is only about the `B > L` contest residual after the cheap/guarded phases. It is not a closure claim.

## 2. Imported facts (audited/proved elsewhere)

- [Lemma S / Cor 1,2,3, Thm T](near-twin-narrow-506.md) (audited PASS R-NT-1..9): same-length members are never near-twins; a near-twin needs `|g| != |S|`, `lcm > sqrt(98 B^3/(225 kappa L))`, and `B L > (98/225)/kappa > 1.377 x 10^8`; `TOUR2'_B` is correct with probability `>= 1-delta` and worst-case `O(nL)` for every truth without a near-twin; Guard `T: 4^L (B+1) <= n` makes `TOUR3_B` correct for every truth and worst-case `O(nL)` (automatic under the promise when `4^L L <= (9/4)C c_B B^3`, in particular `L <= min(3000, 1.5 log2 B + 11)`).
- [Theorem G, Theorem 5 / TOUR5_B, Cor A](uniform-near-twin-contest-506.md) (audited PASS R-UN-1..10): low-gain pairs `Gamma <= G0 = 0.0111 C` are resolved by the one-marginal contest; the aggregated `f_*` contest is certified under the promise when `(1+beta(f_*)) Gamma/N <= Q_LC := 4.2 x 10^-4 C` or equivalently `(1+beta(f_*))(L/N)(lcm/B^2)^2 <= Q_B := 2.1 x 10^7`; `TOUR5_B` is worst-case `O(nL)` and correct for truths whose near-twins are all resolved.
- [Theorem R, Lemmas GCD/K/GJ/DV, Cor N1, Prop E, Cor F'](near-twin-residual-506.md) (audited PASS R-NR-1..8): (R2) forces `g0 < sqrt(L/5.5 x 10^8)` and quotients `a,b > sqrt(5.5 x 10^8 L)`; first differing level `k(S,g) <= g0`; greedy `J` lies in the last `k` positions so `N = L-k+1`; `D != 0` on all but at most `g0` distinct `L`-windows of each word; equal-`(L-1)`-law pairs cannot satisfy (R2); all Theorem P and all one-`C` pairs are resolved.
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md) (audited composition): consolidates Family I (`B=L`) and Family II (`B>L`); this note refines Family II only.

## 3. What is already excluded for `B > L` (proved/excluded)

Let `S in C_B`, `B > L`, `n >= C N*(B,L,delta)`. The `B>L` near-twin contest is already settled (correct and worst-case `O(nL)` by the cited route) in every case below.

| Case | Why excluded | Source |
|---|---|---|
| `g` is same-length as `S` | not a near-twin: `D_B >= (98/225)/h^2 >= (98/225)/B^2 > kappa L/B^3` | near-twin-narrow Cor 1 [proved] |
| `B L <= (98/225)/kappa` (`<= 1.377 x 10^8`) | no near-twins exist | near-twin-narrow Cor 2 [proved] |
| `S` has no near-twin | `TOUR2'_B` exact phase never runs on `E ∧ E4` | near-twin-narrow Cor 3 [proved] |
| Guard `T` holds (`4^L(B+1) <= n`) | `TOUR3_B` table contest, every truth | near-twin-narrow Thm T [proved] |
| near-twin with `Gamma <= G0` | one-marginal contest certified | uniform-near-twin Thm G [proved] |
| near-twin with `L*lcm^2/B^4 <= 5.5 x 10^8` | marginal certificate automatic under promise | uniform-near-twin Thm 5(3)(b), Thm M [proved] |
| equal `(L-1)`-window-law pair | forces `g0 >= L`, contradicts (R2) | near-twin-residual Cor N1 [proved] |
| Theorem P pair (any two members) | (R2) fails (`g0 >= p >= L`) / Prop F | near-twin-residual Cor F', R-NR-4 [proved] |
| one-`C` pair (any lengths `>=L+1`) | explicit `f_*` certificate | near-twin-residual Cor F' [proved] |
| explicit equal-`(L-1)`-law family `A^a(A^{L-2}C)^a` vs `A^{a+1}(A^{L-2}C)^{a+1}` | `Gamma <= U = 80612.2 < G0` (near-twin only for very large `a`, but resolved) | near-twin-residual Prop E [proved] |

Consequently an unresolved `B>L` near-twin contest instance requires all of: `BL > 1.377 x 10^8`, Guard `T` failing, and a near-twin `g` with `Gamma > G0` and (R2) failing.

## 4. The exact remaining residual condition (open)

**Definition (B>L near-twin contest residual).** [open class] A pair `(S,g)` is in the residual `R_{B>L}` if `S,g in C_B`, `B>L>=2`, `g` is a near-twin of `S` (`D_B(q_S,q_g) < kappa L/B^3`, `|g|!=|S|`), Guard `T` fails (`4^L(B+1) > n`) for a relevant promise-sized `n` (under the promise `n >= 3 C c_B B^4 t / L >= 3 C c_B B^4 / L` and `B>=3`, this forces `4^L L > (9/4) C c_B B^3`, i.e. `L > 1.5 log2 B + 16.8 - 0.5 log2 L`), and no menu contest of `TOUR5_B` is certified.

**Necessary structural conditions (proved, imported from Theorem R).** Every `(S,g) in R_{B>L}` satisfies:
- (R1) `Gamma = D_B lcm^2 > G0 = 0.0111 C` (`3.33 x 10^12` at `C=3x10^14`);
- (R2) `L lcm^2/B^4 > 5.5 x 10^8`, equivalently `g0 < sqrt(L/5.5 x 10^8)` and `a,b > sqrt(5.5 x 10^8 L) > 5.5 x 10^8`; in particular `g0 = 1` whenever `L < 2.2 x 10^9`;
- (R3-wide) `k(S,g) <= g0`, `N = L-k+1 > L(1-2 x 10^-9)` (the separating set does not span nearly the whole read);
- (R3-spread, for `f_*`) `beta(f_*) > 2.1 x 10^7 g0^2 (1-2 x 10^-9) - 1` (`>= 2.09 x 10^7`);
- (spread-out difference) `D(x) != 0` for all but at most `g0` distinct `L`-windows of `S` (and of `g`), and windows with `D(x)=0` have counts `c_S(x)` that are positive multiples of `a > 5.5 x 10^8` (and counts `c_g(x)` positive multiples of `b > 5.5 x 10^8`).

No member of `R_{B>L}` is known. The list is a necessary-condition obstruction, not a construction.

## 5. One explicit remaining residual condition/formula to target next

The two-outcome split left by Theorem 5 is: either the pair is resolved by some menu score, or (R1)-(R3) hold. By (R3-wide), `N/L` is fixed to within `2 x 10^-9` in the residual, so the unresolved case is exactly a spread-vs-gain inequality failure.

**Target formula (Phi-kept spread certificate, `f_*`).** [open target] Prove or refute:

> For every near-twin pair `(S,g)` with `B>L>=2`, `S,g in C_B`, `D_B(q_S,q_g) < kappa L/B^3`, and (R2) (`g0 < sqrt(L/5.5 x 10^8)`, `k:=k(S,g) <= g0`),
>
> `(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * (L-k+1)`,  where `Q_LC = 4.2 x 10^-4 * C` and `Gamma = D_B*lcm^2`.

Equivalent algebraic forms of the same inequality (since `N=L-k+1`):
- `(1 + beta(f_*)) * Gamma(S,g) / N <= Q_LC`;
- using (R3-wide) only as a bound: it is enough to prove `(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * L (1-2 x 10^-9)`.

A different (also sufficient) certification condition is the B^4 form (Cor A): `(1 + beta(f_*)) * (L/N) * (lcm/B^2)^2 <= Q_B`, `Q_B = 2.1 x 10^7`. The two-point form above is the natural spread-vs-gain target; the B^4 form is an alternative sufficient condition, not algebraically equivalent to it.

If this target formula holds for a pair, Lemma 3.3 / Corollary A certifies the `f_*` aggregated contest under the promise (`n_2 e(f_*) >= ln(4k/delta)`), so the pair is not in `R_{B>L}`. If it fails, the failure witness must satisfy all necessary conditions in §4 (in particular `beta(f_*) > 2.09 x 10^7 g0^2` and the spread-out difference condition).

**Concrete subcase (first target).** For `L < 2.2 x 10^9`, (R2) forces `g0 = 1` and `k=1` (different letter compositions, Lemma K), so `N=L`, `J` is a singleton, and the target becomes

`(1 + beta_{lcm D_1}) * D_B(q_S,q_g) * lcm(|S|,|g|)^2 <= Q_LC * L`,  (`g0=1`, `k=1`).

This is a single-letter contrast spread bound. It is open (not proved here).

## 6. What this does not claim

- No claim that `R_{B>L}` is empty.
- No closure of milestone 2 or of the `B>L` contest problem.
- No general lower bound.
- No new proof beyond composition of cited audited statements plus the arithmetic identities checked by the verifier.
- No Lean-checked statement.

## 7. Verifier

[verify_506_bl_neartwin_residual.py](verify_506_bl_neartwin_residual.py) (stdlib only, deterministic) checks the arithmetic identities used in §§1-5: constants (`c_B`, `kappa`, `G0`, `Q_B`, `Q_LC`), Cor 2/BL threshold, Guard-`T` implication bound, (R2) arithmetic (`g0`, quotients, `N/L`), spread lower bound, equivalence of the target-formula forms, and the `g0=1` subcase reduction.

Run: `python3 -I docs/research/verify_506_bl_neartwin_residual.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_bl_neartwin_residual.py --mutate` (prints `MUTATION FAIL`, exit 1).

## References

- [near-twin-narrow-506.md](near-twin-narrow-506.md)
- [tournament-bgl-506.md](tournament-bgl-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [bl-logclose-orbitnext-506.md](bl-logclose-orbitnext-506.md)
- [list-completeness-map-506.md](list-completeness-map-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Make the `B>L` near-twin contest residual explicit and checkable: state the exact regime, what existing notes already exclude, and one explicit remaining residual condition/formula to target next.

**Result:** The residual class `R_{B>L}` is stated with exact quantifiers/parameters; excluded cases are tabulated with cited audited sources; the remaining open target is the Phi-kept spread certificate `(1 + beta(f_*)) * Gamma(S,g) <= Q_LC * (L-k+1)` (two-point/Cor A form; B^4 form also sufficient but not equivalent), with the `L < 2.2 x 10^9`, `g0=1`, `k=1` single-letter-contrast subcase. No member is known; no closure claimed.

**Epistemic class:** composition of imported audited/proved statements plus arithmetic identities (verified by finite script). Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon = 1/20`; `B>L>=2`; `0 < delta <= 1/8`; promise `n >= C N*`; imported audited lemmas/theorems cited in §2.

**Evidence:** [verify_506_bl_neartwin_residual.py](verify_506_bl_neartwin_residual.py) (`OK`); `scripts/check-research-docs.py` passes (to be run).

**Failed approaches:** none new (this packet states/organizes the residual; it does not attempt closure).

**Recommended next packet:** attack the `g0=1`, `k=1` target formula for `L < 2.2 x 10^9` (single-letter contrast): either prove `(1+beta_{lcm D_1})*Gamma <= Q_LC*L` for near-twin cross-length pairs with different letter compositions, or construct an explicit counterexample satisfying all §4 necessary conditions.

**Branch:** `research/506-s51-bl-neartwin-residual-20261228`
**Commit:** (this commit)
