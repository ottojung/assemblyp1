# `B = L` balanced FP-remaining finite witness search (exactly `epsilon = 1/20`)

Status: **small exact finite-search note (witnesses found: the pinned
`(2,2)` family witness at `L=156`; no other non-`SEP*` witnesses found in the
checked ranges); not Lean-checked; no closure / no nonexistence claim beyond
checked ranges.** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-fpsearch-20261229`, based on
`origin/optimal-noisy`. No leaf label is changed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, read length `L`, `B = L`. `S,g in P_L` are primitive
circular length-`L` words with singleton own-length `L`-spectrum fibre, not
rotations of each other, with balanced equal composition
`n_a(S)=n_a(g)=L/4` (`Q=L^2/4`, `sum_rho e_rho = 3L^2/4`).

`e_rho := mm(rot_rho g,S)`, sorted `e_(1)<=...<=e_(L)`,
`e1:=e_(1)`, `e2:=e_(2)`. `f=(sqrt(57)+1)/30`, `ln(1/f)>=1.255`.
`beta(g,S)=sum_rho f^{e_rho}`. A non-`SEP*` pair has `beta>0.40`.
`D_g(delta)=mm(g,rot_delta g)` for the shift between the two closest
alignments.

Imported (used as filters/constraints, not reproved here):
- full-profile polarization sandwich
  [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md):
  balanced composition forces `e1>=2`; the upper bound certifies SEP* for all
  feasible Lemma-S candidate `(e1,e2)` except `(2,2)` (`L>=20`), `(2,3)`
  (`L>=60`), `(3,3)` (`L>=80`), and a few larger-`L` small pairs such as
  `(2,4)` (`L>=200`).
- balanced floor `D_w(h) not in {1,2,3}` and `D=4` for `(2,2)`
  [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md).
- C-e2 sufficiency [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md).

The FP-remaining candidate set (this search's target) is therefore
`{(e1,e2) : e1>=2, e1+e2 < d_log(L)+d2_log(L), upper_bound(L,e1,e2) > 0.40}`
intersected with the orbit constraint `D_g(delta) in {4,...,e1+e2}`. This note
starts with `(2,2),(2,3),(3,3),(2,4)`.

## 1. Search method (finite / explicit)

The verifier
[verify_506_bl_balanced_fpsearch.py](verify_506_bl_balanced_fpsearch.py)
(stdlib only, deterministic, `python3 -I`) uses the D-construction:

- fix a primitive balanced canonical `g` and a shift `delta` with
  `D = D_g(delta) = mm(g, rot_delta g) in {4,...,e1+e2}`;
- enumerate the algebraic `(p,qg,qb_t,k)` solutions placing `e1/e2`
  mismatches relative to `T = {i : g_i != rot_delta(g)_i}` (the same
  parametrization as [verify_506_bl_balanced_d2next.py](verify_506_bl_balanced_d2next.py),
  generalized);
- for each candidate `S`, require balanced equal composition, primitivity,
  non-rotation, and exact sorted profile prefix `(e1,e2)`;
- record `beta` and whether `beta > 0.40` (non-`SEP*`).

This enforces the orbit/deficit constraints `D>=4` and `D <= e1+e2` by
construction. It is exhaustive over the checked canonical class lists when a
full class list is supplied; otherwise it is a sampled search with explicit
seeds/ranges.

## 2. Checked ranges and result

**(2,2), `D=4` (the only relevant D for balanced `(2,2)`).**
- `L=8` exhaustive (312 primitive balanced canonical classes): 30 pairs,
  max `beta = 0.1692582995772014`, no non-`SEP*`.
- `L=12` exhaustive (30798 classes): 540 pairs, max
  `beta = 0.1691297484806965`, no non-`SEP*`.
- `L=16,20,24` sampled D-construction (1200/800/400 sampled canonical
  primitive balanced `g` classes, seeds 5062201/5062202/5062203): no
  non-`SEP*` witness found in the sampled D-construction range (the
  sampled search produced no `(2,2)` candidate pair at `L=20,24` under
  those seeds; this is a sampling limitation, not evidence of absence).
- **Pinned witness (imported from d2next family):** `L=156` (`m=39`),
  `S="CGTA"+("TGCA")^38`, `g=swap(S,0,4)`, profile
  `[2,2,4,...,4,152,...,152,156,...,156]`,
  `beta = 0.40653232439424564 > 0.40`, `D_g(4)=4`. This is a non-`SEP*`
  balanced equal-composition primitive `(2,2)` witness (already recorded in
  [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)).

**(2,3), `D in {4,5}`.**
- `L=8` exhaustive: 96 (`D=4`) + 96 (`D=5`) pairs, max beta 0.105451, no
  non-`SEP*`.
- `L=12` exhaustive: 96 + 144 pairs, max beta 0.105067, no non-`SEP*`.
- `L=16,20,24,60,80` sampled D-construction (800/500/300/120/80 sampled `g`,
  seeds 5062301..5062305): no non-`SEP*` witness found in the sampled range;
  most sampled sizes yielded no exact `(2,3)` candidate pair.

**(3,3), `D in {4,5,6}`.**
- `L=8` exhaustive: 144/144/384 pairs (`D=4/5/6`), max beta 0.053329, no
  non-`SEP*`.
- `L=12` exhaustive: 1680/288/1296 pairs, max beta 0.046995, no non-`SEP*`.
- `L=16,20,24,80` sampled (600/400/250/60 `g`, seeds 5063301..5063304): no
  non-`SEP*` witness found in the sampled range; a few `(3,3)` candidates at
  `L=16`, `D=6` (max beta 0.046383).

**(2,4), `D in {4,5,6}`.**
- `L=8` exhaustive: 240/384/672 pairs, max beta 0.095126, no non-`SEP*`.
- `L=12` exhaustive: 4980/864/7728 pairs, max beta 0.094960, no non-`SEP*`.
- `L=16,20,24,200` sampled (600/400/250/40 `g`, seeds 5062401..5062404): no
  non-`SEP*` witness found in the sampled range; a few `(2,4)` candidates at
  `L=16` (max beta 0.087833).

**Witnesses found (checked/pinned):** one non-`SEP*` witness record in range of
this packet's target family: the pinned `(2,2)` `L=156` family witness
(`beta=0.40653232439424564`). No `(2,3)`, `(3,3)`, or `(2,4)` non-`SEP*`
witness was found in the checked ranges.

## 3. What this means (and does not mean)

- The search confirms the existing `(2,2)` non-`SEP*` witness at `L=156` and
  the d2next `L=8,12` exhaustive maxima.
- It gives finite evidence (not proof) that `(2,3),(3,3),(2,4)` non-`SEP*`
  balanced pairs are absent in the checked small-`L` exhaustive ranges and in
  the stated sampled ranges.
- It does **not** claim nonexistence beyond the checked ranges.
- It does **not** decide O1 / BAL-BL-SEP / C-e2, and does **not** close
  milestone 2.
- It does **not** give a general lower bound.
- The sampled larger-`L` searches are sparse (few or zero exact `(e1,e2)`
  candidates hit), so absence there is weak evidence only.

## 4. Evidence / verifier

Run: `python3 -I docs/research/verify_506_bl_balanced_fpsearch.py`
prints `OK (165 checks)` and exits 0.
Mutation: `python3 -I docs/research/verify_506_bl_balanced_fpsearch.py --mutate`
prints `MUTATION FAIL (22 failures)` and exits 1.

## References

- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-ce2-506.md](bl-balanced-ce2-506.md)
- [bl-balanced-orbit-polar-506.md](bl-balanced-orbit-polar-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- Verifier: [verify_506_bl_balanced_fpsearch.py](verify_506_bl_balanced_fpsearch.py)

## Ledger

**Question:** Is there a finite non-`SEP*` witness among balanced
equal-composition primitive non-rotation non-`SEP*` pairs in the FP-remaining
candidate set, starting with `(2,2),(2,3),(3,3),(2,4)`, under orbit/deficit
constraints?

**Result:** One pinned non-`SEP*` witness found/confirmed: `(2,2)` at
`L=156` (`beta=0.40653232439424564 > 0.40`, `D_g(4)=4`), imported from the
d2next family. No `(2,3),(3,3),(2,4)` non-`SEP*` witness found in the checked
ranges (`L=8,12` exhaustive; `L=16,20,24` and selected larger FP-uncertified
`L` sampled with explicit seeds). No nonexistence claim beyond checked ranges.

**Epistemic class:** finite computation / explicit witness check + sampled
search. Not Lean-checked.

**Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
pairs; FP-remaining/orbit constraints as imported above.

**Evidence:** [verify_506_bl_balanced_fpsearch.py](verify_506_bl_balanced_fpsearch.py)
(`OK (165 checks)`); `--mutate` fails (22 failures).

**Failed approaches / limits:** sampled D-construction at `L>=16` produced few
or zero exact `(e1,e2)` candidates for some targets, so absence in those
sampled ranges is weak evidence only. No family construction was found for
`(2,3),(3,3),(2,4)`.

**Recommended next packet:** (a) targeted constructive search for `(2,3)` /
`(3,3)` / `(2,4)` families analogous to the `m>=39` `(2,2)` family (use the
D-construction parametrization to solve for periodic balanced words with
controlled `rho=4k` profiles), at the first FP-uncertified lengths
(`L>=60,80,200` respectively); (b) alternatively prove a structural
obstruction for these cases using the orbit/near-period constraints beyond
the full-profile upper bound. Do not claim closure.

**Branch:** `research/506-s51-bl-balanced-fpsearch-20261229`
**Commit:** (this commit)
