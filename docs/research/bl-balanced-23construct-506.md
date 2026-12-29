# `B = L` balanced `(2,3)` construction attempt / rho=4k bound probe (exactly `epsilon = 1/20`)

Status: **small exact research note (proved `D`-window restatement, proved
hypothetical rho=4k beta-lower-bound thresholds, small algebraic/exhaustive
obstruction for the natural `(2,2)`-family extension, and a narrow targeted
no-witness search; no non-`SEP*` witness found; not Lean-checked; no milestone
2 closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-23construct-20261229`, based on
`origin/optimal-noisy`. It follows the task instruction (23struct
recommendation): attempt an explicit `(2,3)` balanced family/witness
construction at `L>=60` (first Phi-uncertified `(2,3)` length), targeting
feasible `D=4` or `D=5` structure, derive/probe the `rho=4k` term pattern and
beta lower bound, and if a witness appears evaluate `O1`/`L_cp` and
residual-menu obligations explicitly. No witness appeared. No leaf label is
changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, `m := L/4`. `S,g in P_L` are primitive circular length-`L`
words with singleton own-length `L`-spectrum fibre, not rotations of each
other, with balanced equal composition `n_a(S)=n_a(g)=L/4` (`Q=L^2/4`,
`sum_rho e_rho = 3L^2/4`).

`e_rho := mm(rot_rho g,S)`, sorted `e_(1) <= ... <= e_(L)`,
`e1 := e_(1)`, `e2 := e_(2)`. `D_g(h) := mm(g,rot_h g)` for a nonzero shift
`h (mod L)`. `f=(sqrt(57)+1)/30`, `ln(1/f) >= 1.255`,
`beta(g,S)=sum_rho f^{e_rho}`. A non-`SEP*` pair is one with `beta(g,S) > 0.40`.

Imported:
- Balanced floor `D_w(h) >= 4` for primitive balanced `w`, and triangle
  `D_g(delta) <= e1+e2` for the closest-alignment shift `delta`
  ([bl-balanced-d2next-506.md](bl-balanced-d2next-506.md),
  [bl-balanced-23next-506.md](bl-balanced-23next-506.md)). [proved]
- `(2,3)` D-window `{4,5}`, `(3,3)` D-window `{4,5,6}`; full-profile Phi
  first uncertified at `L=60` for `(2,3)` and `L=72` for `(3,3)`
  ([bl-balanced-23next-506.md](bl-balanced-23next-506.md)). [proved/numerical]
- Explicit `(2,2)` family `S_m="CGTA"+("TGCA")^(m-1)`,
  `g_m=swap(S_m,0,4)` with proved `rho=4k` term pattern
  `e_0=e_4=2`, `e_{4k}=4` for `k>=2`, and proved lower bound
  `beta(g_m,S_m) >= 2*f^2 + (m-2)*f^4 > 0.40` for `m>=39`
  ([bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)).
  [proved for term pattern / bound; primitivity checked m=2..45]

## 1. D-window (restated) [proved]

**Proposition (restated from 23next).** For a balanced equal-composition
primitive non-rotation pair with closest-alignment shift `delta`:
`D_g(delta) in {4,5}` when `(e1,e2)=(2,3)`, and `D_g(delta) in {4,5,6}` when
`(e1,e2)=(3,3)`.

*Proof.* Balanced floor gives `D_g(delta) >= 4`; triangle gives
`D_g(delta) <= e1+e2`. QED. ∎

This is the same obstruction to the `(2,2)` D-pinning trick noted in 23next:
the window is non-degenerate, so no single `D` value is forced.

## 2. Hypothetical rho=4k beta lower bounds [proved algebra, conditional on existence]

These are algebraic consequences of a hypothetical term pattern; they do **not**
assert that any pair realising the pattern exists.

**(2,3) analog.** If for some `m>=2` a balanced primitive pair has
`e_0=2, e_4=3, e_{4k}=4` for `k=2,...,m-1` (a rho=4k pattern analogous to the
`(2,2)` family, with one closest term weakened by 1), then
`beta >= f^2 + f^3 + (m-2)*f^4`.
This lower bound is strictly increasing in `m` and crosses `0.40` at
`m=46` below / `m=47` above: `f^2+f^3+44*f^4 < 0.40 < f^2+f^3+45*f^4`.
Thus such a family would be non-`SEP*` for every integer `m>=47` (`L>=188`).
[proved arithmetic; existence not established]

**(3,3) analog.** If `e_0=3, e_4=3, e_{4k}=4` for `k>=2,...,m-1`, then
`beta >= 2*f^3 + (m-2)*f^4`, crossing at `m=55` below / `m=56` above
(`L=220/224`). [proved arithmetic; existence not established]

**Comparison.** The `(2,2)` threshold is `m=39` (`L=156`), so the hypothetical
`(2,3)`/`(3,3)` analogs would need larger `L` to cross `0.40` by the same
rho=4k mechanism (consistent with their smaller leading terms
`f^2+f^3 < 2*f^2` and `2*f^3 < f^2+f^3`).

## 3. Natural `(2,2)`-family extension: obstruction / no partner found

### 3a. Algebraic obstruction for a position-0 swap (partial, explained)

Let `S_m,g_m` be the `(2,2)` family (`e_0=e_4=2`, `e_{4k}=4`, `k>=2`).
Consider `S'` obtained by swapping positions `0` and `j` in `S_m`, where
`j != 0` and `j != 4`. Since `g_m` differs from `S_m` only at `{0,4}`,
one has `e_0' := mm(g_m,S') = 1_{j!=4} + 1_{S_m[j] != 'T'} + 1_{S_m[j] != 'C'}`
(for `j!=4`), hence `e_0'=2` exactly when `S_m[j] in {'C','T'}`.

The original e_4 differences between `rot_4(g_m)` and `S_m` are exactly
`B triangle A_1 = {2, 4*(m-1)+2}` (size 2), by the family-note proof.
For a swap with `e_0'=2`:

- `S_m[j]=='T'` (`j=2` or `j=4p`, `p>=2`): position `0` becomes a new
  difference (`rot_4(g_m)[0]=g_m[4]='C'` but `S'[0]='T'`). If `j==2`
  (an original difference), then `rot_4(g_m)[2]=g_m[6 mod L]='C'` and
  `S'[2]='C'`, so position `2` is removed (net `e_4'=2`); if `j==4p`,
  `p>=2` (not an original difference), then `rot_4(g_m)[j]==S_m[j]=='T'`
  but `S'[j]='C'`, so position `j` is added (net `e_4'=4`).
- `S_m[j]=='C'` (`j=4p+2`, `p>=1`): position `0` stays a match
  (`S'[0]='C'`). If `j==4*(m-1)+2` (an original difference), then
  `rot_4(g_m)[j]=g_m[2]='T'` and `S'[j]='C'`, so position `j` remains a
  difference (net `e_4'=2`); if `j==4*p+2`, `p=1,...,m-2`, then
  `rot_4(g_m)[j]==S_m[j]=='C'` and `S'[j]='C'`, so position `j` stays a
  match (net `e_4'=2`).

Therefore `e_4' = mm(rot_4(g_m), S') in {2,4}` for every position-0/`j`
swap of `S_m` that preserves `e_0'=2`, never `3`. [proved by case split;
covers `S_m[j] in {'C','T'}`, the full `e_0'=2` condition for `j!=4`]

This rules out the simplest position-0/4 one-swap extension of the explicit
`(2,2)` family from producing a `(2,3)` rho=4k witness; it does **not** rule
out other constructions.

### 3b. Exhaustive 2-swap check on the `(2,2)` base `g_m` [numerical]

For `m=3..12` (`L=12..48`), exhaustive search over all 2-swaps of `g_m` (all
`S` with `mm(g_m,S)=2`, i.e. all potential `e_0=2` partners up to the chosen
alignment; note this search can only produce `e1<=2`, so it cannot produce a
`(3,3)` witness) found `(2,2)` partners but **no** `(2,3)` partner. Sampled
2-swap search on `m=15,20` (`L=60,80`, 2500 swaps each, seed 506231) likewise
found `(2,2)` partners but no `(2,3)` partner. [numerical]

## 4. Targeted no-witness search (narrow) [numerical/evidence]

A deterministic sampled search (seed 506232) over `L in {60,72,80,100,120,160,200}`
used periodic `("TGCA")^m` plus 6 random balanced primitive bases per length,
with 120 random 2-swaps per base (i.e. `e_0=2` candidates). It found **no**
`(2,3)` pair at all (and therefore no non-`SEP*` `(2,3)` witness). This search
is narrow (2-swap/identity-alignment candidates only, small sample) and is
**not** evidence of nonexistence; it is reported only as the attempted
construction/search outcome.

## 5. O1 / L_cp / residual-menu obligations (explicit)

No non-`SEP*` witness was found. Therefore no `O1`/`L_cp` or residual-menu
evaluation was triggered. Per the task instruction and scope discipline:

- Non-`SEP*` alone is **not** contest-residual membership and is **not** closure.
- A future witness, if found, would still need explicit evaluation against the
  `B=L` residual obligations (`O1`/`L_cp`, `U_BL(n,delta)`, menu / tau_*
  guards) before any residual-membership claim
  ([bl-balanced-residual-506.md](bl-balanced-residual-506.md)).
- This note makes no residual-membership claim.

## 6. What this does not claim

- No non-`SEP*` witness is exhibited for `(2,3)` or `(3,3)`.
- No proof that `(2,3)` or `(3,3)` balanced non-`SEP*` pairs do not exist.
- No proof of a `D` value pinning for `(2,3)` or `(3,3)`.
- No proof that the hypothetical rho=4k `(2,3)`/`(3,3)` patterns are realizable.
- No O1 / `L_cp` resolution and no residual-menu closure.
- No general lower bound, no closure claim for milestone 2.
- No Lean-checked statement.

## 7. Evidence / verifier

Verifier:
[verify_506_bl_balanced_23construct.py](verify_506_bl_balanced_23construct.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `f^2` identity.
- [B] D-window proposition for `(2,2),(2,3),(3,3)`.
- [C] Phi crossing values (`(2,3)` at 56/60, `(3,3)` at 68/72, and the
  certified ranges used).
- [D] hypothetical rho=4k lower-bound formulas/thresholds for `(2,3)` and
  `(3,3)`, plus `(2,2)` sanity.
- [E] exhaustive 2-swap no-`(2,3)`-partner check for `g_m`, `m=3..12`, and
  sampled `m=15,20`.
- [F] targeted sampled no-witness search at
  `L in {60,72,80,100,120,160,200}`.
- [G] mutation: flips the `(2,3)` D upper bound to 4 and fails.

Run:
`python3 -I docs/research/verify_506_bl_balanced_23construct.py`
prints `OK (260 checks); found_23=0 best_beta_23=0.000000` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_23construct.py --mutate`
prints `MUTATION FAIL` (2 failures) and exits 1.

## References

- [bl-balanced-23next-506.md](bl-balanced-23next-506.md)
- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
