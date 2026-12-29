# `B = L` balanced `(2,2)` `rho=4k` term pattern for the explicit family (exactly `epsilon = 1/20`)

Status: **small exact research note (proved term pattern and proved
beta-lower-bound threshold for the explicit family; primitivity/non-rotation
remain numerically checked; not Lean-checked; no milestone 2 closure
claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-d2next-family-20261229`, based on
`origin/optimal-noisy`. It proves the `rho=4k` term pattern recommended by
[bl-balanced-d2next-506-audit.md](bl-balanced-d2next-506-audit.md) for the
explicit balanced `(e1,e2)=(2,2)` family of
[bl-balanced-d2next-506.md](bl-balanced-d2next-506.md), for all `m >= 2`.
This makes the infinite beta lower-bound family fully proved as an algebraic
consequence of the proved term pattern. It does **not** establish
O1/`L_cp` residual membership, does **not** treat non-`SEP*` alone as
residual membership, and does **not** close milestone 2. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4` is a word length, `4 | L`, `m := L/4 >= 1`. A balanced
equal-composition word has `n_a(w) = L/4 = m` for every `a in {A,C,G,T}`.
`S,g in P_L` are primitive circular length-`L` words (singleton own-length
`L`-spectrum fibre, rotation-primitive), not rotations of each other.
`mm` is Hamming distance, `rot_rho` is the left cyclic shift by `rho`
(`rot(s,r) = s[r:] + s[:r]`), `e_rho := mm(rot_rho g, S)`,
`beta(g,S) = sum_{rho=0}^{L-1} f^{e_rho}`, and `f=(sqrt(57)+1)/30`
(`ln(1/f) >= 1.255`). A non-`SEP*` pair is one with `beta > 0.40`.

Imported:
- the balanced `(2,2)` `D=4` upgrade and the explicit `m=39` witness are
  recorded in [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md);
- the audit recommendation is in
  [bl-balanced-d2next-506-audit.md](bl-balanced-d2next-506-audit.md): prove
  the `rho=4k` term pattern for all `m>=2` while keeping O1/`L_cp` and
  residual-menu obligations explicit;
- O1 is the `B=L` contest-residual obstruction of
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md) and requires,
  among other things, `L > L_cp(C,k)`.

## 1. Construction [proved]

For `m >= 2` and `L := 4m`, define
`P_m := ("TGCA")^m`,
`S_m := "CGTA" + ("TGCA")^(m-1)`,
and `g_m` as `S_m` with positions 0 and 4 swapped (0-indexed).

Then
`S_m = "CGTA" + ("TGCA")^(m-1)`,
`g_m = "TGTA" + "CGCA" + ("TGCA")^(m-2)` (empty suffix when `m=2`).

Both are balanced equal-composition: `S_m` is one `CGTA` block plus `m-1`
`TGCA` blocks, hence contains exactly `m=L/4` copies of each letter; `g_m`
is obtained from `S_m` by swapping one `C` and one `T`, preserving counts.
[proved]

The deviation sets from the 4-periodic baseline `P_m` are
`Delta(S_m) := {i : S_m[i] != P_m[i]} = {0,2}` and
`Delta(g_m) := {i : g_m[i] != P_m[i]} = {2,4}`.
Indeed `P_m[0]='T', S_m[0]='C', g_m[0]='T'`;
`P_m[2]='C', S_m[2]='T', g_m[2]='T'`;
`P_m[4]='T', S_m[4]='T', g_m[4]='C'`; and every other position is copied
from the same periodic `TGCA` pattern in `P_m`, `S_m`, `g_m`. [proved]

Primitivity and non-rotation are not proved here for all `m`; they are
checked numerically for `m=2..45` by this verifier (and by the earlier
verifier over the same range) (recorded as [numerical]). The
term-pattern/balance/deviation sanity checks run to `m=200`.

## 2. The `rho=4k` term pattern [proved]

**Proposition (all `m >= 2`).** For the construction above and
`k = 0,...,m-1`,
`e_{4k} := mm(rot_{4k}(g_m), S_m) = 2` when `k in {0,1}`, and
`e_{4k} = 4` when `k in {2,...,m-1}`.

*Proof.* Since `P_m` is 4-periodic, `rot_{4k}(P_m)=P_m`. Therefore
`e_{4k} = mm(rot_{4k}(g_m), S_m) = mm(rot_{4k}(Delta_g), Delta_S)` in the
sense that the mismatch positions are exactly the symmetric difference of
the two deviation sets, except that an intersection position contributes a
mismatch only when the two deviated letters differ there.

The deviation set of `rot_{4k}(g_m)` relative to `P_m` is
`A_k := { (p - 4k) mod L : p in Delta(g_m) } = { (2-4k) mod L, (4-4k) mod L }`.
Writing indices by block/offset gives
`A_k = {4*((-k) mod m) + 2, 4*((1-k) mod m)}`.
The deviation set of `S_m` is `B := Delta(S_m) = {0,2}`.
The two elements of `A_k` have different residues mod 4 (2 and 0), so
`A_k` has size 2.

- `k=0`: `A_0 = {2,4}`. Thus `A_0 ∩ B = {2}` and `A_0 △ B = {0,4}`.
  At the intersection position 2, `rot_0(g_m)[2]=g_m[2]='T'` and
  `S_m[2]='T'` (both deviate from `P_m[2]='C'` to the same letter), so the
  intersection contributes 0. Hence `e_0 = |A_0 △ B| = 2`.

- `k=1`: `A_1 = {0, 4*(m-1)+2}` (using `(-1) mod m = m-1`). Thus
  `A_1 ∩ B = {0}` (and `4*(m-1)+2 != 2` because `m>=2`) and
  `A_1 △ B = {2, 4*(m-1)+2}`. At position 0,
  `rot_4(g_m)[0]=g_m[4]='C'` and `S_m[0]='C'`, so the intersection
  contributes 0. Hence `e_4 = 2`.

- `k>=2` (hence `m>=3`): `4*((1-k) mod m)` is `0 mod 4` and equals `0`
  only when `k==1 mod m`, impossible for `k in {2,...,m-1}`; it is never
  `2 mod 4`. Similarly `4*((-k) mod m)+2` is `2 mod 4` and equals `2`
  only when `k==0 mod m`, impossible. Therefore `A_k ∩ B` is empty and
  `e_{4k} = |A_k △ B| = |A_k| + |B| = 4`.

This covers all `k=0,...,m-1` for every `m>=2`. QED. ∎

## 3. Beta lower bound and threshold [proved from Proposition 2]

**Corollary.** For every `m >= 2`,
`beta(g_m,S_m) >= 2*f^2 + (m-2)*f^4`.
Moreover this lower bound is strictly increasing in `m`, is `< 0.40` at
`m=38`, and is `> 0.40` at `m=39`; consequently
`2*f^2 + (m-2)*f^4 > 0.40` for every integer `m >= 39`.

*Proof.* The `rho=4k` terms contribute
`f^{e_0}+f^{e_4}+sum_{k=2}^{m-1} f^{e_{4k}} = 2*f^2 + (m-2)*f^4` by
Proposition 2 (the sum over `k=2..m-1` is empty when `m=2`). All remaining
terms are `f^{e_rho} >= 0`. The lower bound is strictly increasing because
`f^4>0`. The `m=38,39` Decimal inequalities are certified in the verifier
(`2*f^2+36*f^4 < 0.40 < 2*f^2+37*f^4`). Therefore every integer `m>=39`
satisfies `2*f^2+(m-2)*f^4 >= 2*f^2+37*f^4 > 0.40`. QED. ∎

**Pinned witness (numerical, m=39).** The `m=39` (`L=156`) witness has
profile counts `{2:2,4:37,152:38,156:79}` and
`beta = 2*f^2 + 37*f^4 + 38*f^152 + 79*f^156 = 0.40653232439424564 > 0.40`,
with `sum e_rho = 3L^2/4 = 18252` and `D_g(4)=4`. The `m=38` witness has
`beta = 0.3999353348... < 0.40`. [numerical, pinned by verifier]

## 4. What this does not claim

- No claim that `S_m,g_m` are primitive or non-rotations for all `m>=2`
  (checked numerically for `m=2..45` by this verifier and the earlier
  verifier; not proved here).
- No claim that any `S_m,g_m` is a resolved `B=L` contest-residual member.
  Non-`SEP*` alone is not residual membership.
- No O1 resolution: O1 requires a pair with `L > L_cp(C,k)` and the
  remaining `U_BL(n,delta)` / menu / tau_* guards; the family here is
  moderate-length explicit evidence, not an O1 witness.
- No general lower bound, no closure claim for milestone 2.
- No proof of the full profile beyond the proved `rho=4k` terms.
- No Lean-checked statement.

## 5. Evidence / verifier

Verifier:
[verify_506_bl_balanced_d2next_family.py](verify_506_bl_balanced_d2next_family.py)
(stdlib only, deterministic; `--mutate` exits 1).

It checks:
- [A] constants and `f^2` algebraic identity.
- [B] for `m=2..200`: balanced/composition formulas and exact deviation sets
  `Delta(S_m)={0,2}`, `Delta(g_m)={2,4}`.
- [C] for `m=2..200`: direct numerical sanity check of the proved `rho=4k`
  term pattern.
- [D] for `m=2..200`, all `k`: modular-arithmetic proof cases
  (`A_k` form, intersection size/position, and equality of deviated letters
  on intersections).
- [E] lower-bound monotonicity and threshold
  `2*f^2+36*f^4 < 0.40 < 2*f^2+37*f^4`.
- [F] pinned `m=38/m=39` profiles/betas and `m=2..45` sanity range.

Run:
`python3 -I docs/research/verify_506_bl_balanced_d2next_family.py`
prints `OK (83007 checks)` and exits 0.
Mutation:
`python3 -I docs/research/verify_506_bl_balanced_d2next_family.py --mutate`
prints `MUTATION FAIL (199 failures)` and exits 1.

## References

- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-d2next-506-audit.md](bl-balanced-d2next-506-audit.md)
- [bl-balanced-d2-obstruction-506.md](bl-balanced-d2-obstruction-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Prove the `rho=4k` term pattern for all `m>=2` for the
explicit balanced `(2,2)` family in `bl-balanced-d2next-506.md`, making the
infinite non-`SEP*` beta-lower-bound family fully proved; or give a precise
obstruction.

**Result:** [proved] For
`S_m="CGTA"+("TGCA")^(m-1)`, `g_m=swap(S_m,0,4)`, `m>=2`, `L=4m`,
the deviation sets are `{0,2}` and `{2,4}` relative to `("TGCA")^m`, and
`e_{4k}=mm(rot_{4k}(g_m),S_m)` is `2` for `k=0,1` and `4` for `k=2,...,m-1`.
[proved] Consequently `beta(g_m,S_m) >= 2*f^2 + (m-2)*f^4`, strictly
increasing in `m`, with threshold `m=38` below / `m=39` above `0.40`;
hence the lower bound is `>0.40` for every integer `m>=39`. [numerical]
Primitivity/non-rotation of `S_m,g_m` remain checked for `m=2..45`
(this verifier and prior note), not proved here. Term-pattern sanity was
checked to `m=200`.

**Epistemic class:** [proved] term pattern and algebraic beta lower-bound
threshold; [numerical] primitivity/non-rotation sanity range and pinned
`m=38/39` profiles/betas. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; balanced equal-composition `B=L` primitive-pair setting for
interpretation; the term-pattern proof itself uses only the explicit strings
and the Hamming/rotation definitions.

**Evidence:** [verify_506_bl_balanced_d2next_family.py](verify_506_bl_balanced_d2next_family.py)
(`OK (83007 checks)`); `--mutate` fails (199 failures).

**Failed approaches / not attempted:** no attempt to prove primitivity or
non-rotation for all `m`; no attempt to prove the full profile; no attempt
to decide O1/`L_cp` or residual-menu membership; no attempt to treat
non-`SEP*` as residual membership.

**Recommended next packet:** [judgement] test whether this explicit family
(or a subfamily) satisfies the remaining `B=L` residual obligations
(tau_*-separation / `U_BL` guards / near-period-resolution menus) under the
O1/`L_cp` caveat, rather than treating the proved non-`SEP*` lower bound
as residual membership or milestone-2 progress.

**Branch:** `research/506-s51-bl-balanced-d2next-family-20261229`
**Commit:** (this commit)
