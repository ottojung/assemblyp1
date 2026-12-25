# `B > L` witness: no-tie impossible, small `d2`, span guard inapplicable (#506, exactly `epsilon = 1/20`)

Status: **small exact research note (explicit witness / obstruction-shape example); not Lean-checked; no milestone 2 closure claim.** Session 51, 2026-12-25, branch `research/506-s51-blresidualwitness-20261225`, based on `origin/optimal-noisy` at `faa843a0f`. It gives one explicit `B > L` near-twin witness exhibiting the residual geometry named in the handover/packet: the pair has no tie (`p_S != p_g`, Lemma D), the equal-`(L-1)`-law tie mechanism is impossible (`g0 = 1`, Corollary N1), and the separating-set diameter is small (`d2 := d = k-1 = 0`), so the span-guard branch of Theorem R(3) is not applicable; the remaining obstruction for such a shape would be spread, but this particular witness is resolved by the one-`C` menu item. No leaf label is changed and milestone 2 is not claimed. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Setting (imported)

`B > L >= 2`. Truths are `S in C_B` (primitive circular words of length between `L` and `B` with singleton own-length `L`-spectrum fibre, i.e. members of `C_506(L)`). Reads are independent uniform-start cyclic `L`-windows seen through the exact `1/20` symmetric substitution channel; `q_w` is the read law of `w`. `N*(B, L, delta)` is the unrestricted minimax sample requirement over the class with length at most `B`. `D_B` is Bhattacharyya distance, `lcm = lcm(|S|,|g|)`, `g0 = gcd(|S|,|g|)`, and `k(S,g)` is the first differing level (least `n` with `p_S^{(n)} != p_g^{(n)}`). For an inclusion-minimal separating set `J`, `d = diam(J) = max J - min J` and `Nsep = L-d` (number of allowed shifts). Near-twin means `g in C_B`, not a rotation of `S`, with `D_B(q_S,q_g) < kappa L/B^3`, `kappa = 18.08/(C c_B) = 3.163 x 10^-9` at `C = 3 x 10^14` [imported: near-twin-narrow-506.md, tournament-bgl-506.md, cross-length-near-twin-506.md, near-twin-residual-506.md, uniform-near-twin-contest-506.md].

## 2. Witness (explicit)

Fix `L >= 2` and `B >= L+1`. Define

```
S_B := A^{B-1} C,      |S_B| = B,
g_B := A^{B-2} C,      |g_B| = B-1.
```

This is the adjacent one-`C` pair (the `X5(2)` hard pair) at the cross-length boundary `B > L`. Both words are primitive (one `C`) and in `C_506(L)` [imported: bounded-defect-all-lengths-506.md §7 / Corollary F' context; one-`C` words have singleton `L`-spectrum fibre]. The pair is cross-length: `|S_B| - |g_B| = 1`.

### 2.1 Exact parameters

[proved by direct calculation; verifier [B],[F]] For every `L >= 2` and `B >= L+1`:

- `g0 = gcd(B, B-1) = 1`.
- `lcm = B (B-1)`.
- Level-1 laws differ: `p_{S_B}^{(1)}(A) = (B-1)/B`, `p_{S_B}^{(1)}(C) = 1/B`, while `p_{g_B}^{(1)}(A) = (B-2)/(B-1)`, `p_{g_B}^{(1)}(C) = 1/(B-1)`. Therefore the first differing level is `k(S_B, g_B) = 1`.
- Lemma J's greedy separating set (drop positions `1..L` in turn while the rest still separates) is a singleton, with diameter `d2 := d = k-1 = 0` and shift count `Nsep = L-d = L`.
- `D = p_{S_B}^{(L)} - p_{g_B}^{(L)} != 0` (Lemma D no-tie; also visible at level 1).

### 2.2 The three named properties

**No-tie impossible.** [proved] The pair is not a tie in either relevant sense:
- *Window-law no-tie (Lemma D):* `S_B, g_B in C_506(L)` are not rotations of each other (different lengths), hence `p_{S_B} != p_{g_B}` [imported: near-twin-narrow-506.md, Lemma D].
- *Equal-`(L-1)`-law tie impossible in this geometry:* since `g0 = 1 < L` for every `L >= 2`, Lemma K / Corollary N1 rules out `p_{S_B}^{(L-1)} = p_{g_B}^{(L-1)}` for this pair (equal level-`(L-1)` laws would force `g0 >= L`) [imported: near-twin-residual-506.md, Lemma K and Corollary N1]. In particular the first differing level is `k=1 <= g0`, not `L`.

**Small `d2` (small separating diameter).** [proved] `d2 := diam(J) = k-1 = 0`. This is the smallest possible separating diameter: the two laws already differ at level 1, so a singleton separating set suffices.

**Span-guard lemma not applicable.** [proved] Theorem R(3) considers the span-guard branch: if the separating set spanned nearly the whole read, `Nsep` would be below `L/10^7` (when spread is `O(1)`) and the span-guard would be the obstruction. Here

`Nsep = L - d2 = L > L (1 - 2 x 10^-9)`,

so the spanning-separating-set branch of (R3) is impossible for this witness [imported: near-twin-residual-506.md, Theorem R(3), same arithmetic]. Consequently the span guard does not apply; for a pair of this shape the only remaining R(3) obstruction would be spread (`beta(f_*)` large), not span.

## 3. The witness is a genuine `B > L` near-twin for explicit large `B`

[proved by the X5(2) chi-square/KL upper bound; verifier [D]] For lengths `B-1, B` and read length `L <= B-1`,

`D_B(q_{g_B}, q_{S_B}) <= KL(q_{g_B} || q_{S_B}) / 2 <= 57 * L * v5 / (2 * (B-1)^2 * B^2)`,

where `v5 = 45472/855` is the one-position chi-square constant [imported: bounded-defect-all-lengths-506.md §X5 / composition3-promise-506.md; the same bound is used in tournament-bgl-506.md §1 and near-twin-narrow-506.md context]. The near-twin threshold is `kappa * L / B^3`, `kappa = 3.163 x 10^-9` at `C = 3 x 10^14`. Therefore `S_B, g_B` form a near-twin pair whenever

`57 * v5 * B / (2 * (B-1)^2) < kappa`,

for which the explicit sufficient condition is

`B >= B0 := ceil(57*v5/(2*kappa) + 2) = 479,222,331,695`.

Thus for every `L >= 2` and every `B >= max(L+1, B0)`, the pair `(S_B, g_B)` is an explicit `B > L` near-twin with the properties of §2. (The near-twin property itself needs only `B >= L+1`; the one-`C` menu resolution of §4 additionally needs `B >= L+2`, so that the smaller length `B-1` is at least `L+1` as required by Corollary F'.)

*Numerical sanity (not the proof):* the bound is loose/sufficient; the actual `D_B` is much smaller than this upper bound. The point is only that an explicit parameter regime exists.

## 4. This witness is resolved (not a residual member)

[proved/imported] Although the pair has the residual geometry of §2 (no-tie impossible, small `d2`, span guard inapplicable) and is a near-twin for large `B`, it is **not** in the `TOUR5_B` residual: it is resolved by the one-`C` aggregated/menu certificate.

By Corollary F' of [near-twin-residual-506.md](near-twin-residual-506.md) (one-`C` pairs, any two lengths), the menu's contrast for this pair has exponent

`e >= 0.205 * L / lcm^2 = 0.205 * L / (B(B-1))^2`,

and under the promise `n_2 >= (C c_B B^4 t/L - 1)/2` this gives `n_2 * e >= 0.1 * C * c_B * t - 1 >> 2.08 * t >= ln(4k/delta) + 1/2` (for `t >= 3`, `k <= 16`). Therefore `TOUR5_B` resolves this pair for every `L` with `B >= L+2` (equivalently `B-1 >= L+1`), i.e. whenever the smaller length is at least `L+1` as required by Corollary F' [imported: near-twin-residual-506.md, Corollary F'; uniform-near-twin-contest-506.md, Lemma 3.3/Theorem 5]. For `B = L+1` the near-twin property of §3 still holds, but Corollary F' does not apply and that boundary case is not claimed as resolved here. Verifier [E] checks the arithmetic for the admissible regime.

This is exactly why the note makes **no closure claim**: the witness shows the obstruction shape (small diameter / span guard inapplicable) occurs in an explicit genuine near-twin, but this instance is settled by another menu certificate (the one-`C` exponent of Corollary F', for `B >= L+2`), not by the span guard.

## 5. What this does and does not show

**Shows (explicit).**
- A concrete `B > L` near-twin family exists in the regime where equal-`(L-1)`-law tie is impossible (`g0=1`) and the separating diameter is small (`d2=0`), so the span-guard branch is not applicable.
- The residual geometry named by Theorem R is real: after span-guard exclusion, spread is the only remaining branch for such shapes.

**Does not show.**
- No residual pair is exhibited. This witness is resolved (Corollary F').
- No claim that `U_{B>L}` is empty or nonempty.
- No claim that every small-diameter / `g0=1` near-twin is resolved (Corollary F' covers one-`C` pairs; the general `g0=1, k=1` different-composition case remains open in general as part of the residual).
- No closure of milestone 2, no change to any leaf label.

## 6. Evidence / verifier

The finite verifier [verify_506_blgt_small_d2_witness.py](verify_506_blgt_small_d2_witness.py) checks:

- [A] constants `kappa`, `G0`, `c_B`.
- [B] exact witness structure on sampled `(L,B)`: `g0=1`, `k=1`, singleton greedy `J`, `d2=0`, `Nsep=L`, Lemma-D no-tie, level-1 difference.
- [C] span-guard inapplicability (`Nsep == L`, not below `L/10^7`).
- [D] explicit near-twin threshold: `B0 = 479,222,331,695` sufficient, and the full `D_B` upper bound is below `kappa L/B^3` for sampled large `B,L`.
- [E] one-`C` menu resolution arithmetic (`n_2 * e >> ln(4k/delta)`).
- [F] Theorem R-shape arithmetic: `g0=1 < L` makes equal-`(L-1)`-law tie impossible while `k<=g0` allows `k=1`.

Run: `python3 -I docs/research/verify_506_blgt_small_d2_witness.py` (prints `OK`).
Mutation: `python3 -I docs/research/verify_506_blgt_small_d2_witness.py --mutate` (prints `MUTATION FAIL` and exits nonzero).

## References

- [near-twin-residual-506.md](near-twin-residual-506.md) (Theorem R, Corollary N1, Corollary F')
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) (TOUR5_B, Lemma 3.3, Theorem 5)
- [cross-length-near-twin-506.md](cross-length-near-twin-506.md) (Lemma J, cross-length setup)
- [tournament-bgl-506.md](tournament-bgl-506.md) (near-twin definition, TOUR2_B)
- [near-twin-narrow-506.md](near-twin-narrow-506.md) (Lemma D, Guard T)
- [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) (one-C / X5(2) bound)
- [blgt-contest-residual-506.md](blgt-contest-residual-506.md) (B>L residual boundary)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock)
