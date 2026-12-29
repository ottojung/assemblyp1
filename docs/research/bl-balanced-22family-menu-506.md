# `B = L` balanced `(2,2)` family: residual/menu guard checks (exactly `epsilon = 1/20`)

Status: **small exact research note (finite/mechanical guard checks for the
explicit proved `(2,2)` family; not a residual-membership or milestone-2
closure claim).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-22family-menu-20261229`, based on
`origin/optimal-noisy`. It checks the remaining `B=L` residual obligations
named in the residual/map/contest-residual notes for the explicit proved
balanced `(2,2)` family of
[bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
(`m>=2`, `rho=4k` term pattern proved). It does **not** treat non-`SEP*`
as residual membership and does **not** close milestone 2. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Conventions and imported facts

`L >= 4`, `4 | L`, `m := L/4 >= 2`. `S_m,g_m in P_L` are the explicit
balanced equal-composition primitive length-`L` words from
[bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md):
`S_m = "CGTA" + ("TGCA")^(m-1)`,
`g_m = swap(S_m,0,4) = "TGTA" + "CGCA" + ("TGCA")^(m-2)`.
`mm` is Hamming distance, `rot_rho` is the left cyclic shift by `rho`,
`e_rho := mm(rot_rho g_m,S_m)`, `D_w(s)=mm(w,rot_s w)`,
`f=(sqrt(57)+1)/30`, `beta(g,S)=sum_rho f^{e_rho}`.
`tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)` and
`d_log(L)=ln(L/0.40)/1.255` (contest-residual conventions).

Imported:
- [proved] `e_0=e_4=2`, `e_{4k}=4` for `k=2,...,m-1`, hence
  `beta(g_m,S_m) >= 2*f^2 + (m-2)*f^4` and this lower bound is `>0.40`
  for every integer `m>=39` (and `<0.40` at `m=38`).
  [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md).
- [numerical, this verifier and the d2next-family verifier] primitive and
  non-rotation for `m=2..60` (this packet checks to `60`; the earlier
  note checked to `45` for primitivity).
- [imported] B=L contest residual obligations / guards:
  [bl-contest-residual-506.md](bl-contest-residual-506.md) Prop. (a)-(d),
  and the balanced residual/map summaries
  [bl-balanced-residual-506.md](bl-balanced-residual-506.md),
  [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md).

## 1. Tau_*-separation: fails for the whole family [proved]

**Claim.** For every `m>=2` (`L=4m>=8`),
`D_{S_m}(4)=4` and `D_{g_m}(4)=4`. Since `tau_*(L) >= 6` for `L>=8`,
neither `S_m` nor `g_m` is `tau_*(L)`-separated.

*Proof (deviation-set symmetric difference).* Let `P_m=("TGCA")^m`, which
is 4-periodic, so `rot_4(P_m)=P_m`. For a word `w` with deviation set
`Delta(w):={i : w[i]!=P_m[i]}`, we have
`D_w(4)=mm(w,rot_4 w)=|Delta(w) △ rot_4(Delta(w))|` unless an intersection
position has equal deviated letters; intersections are checked below.

For `S_m`, `Delta(S_m)={0,2}` (proved in d2next-family). Thus
`rot_4(Delta(S_m))={( -4) mod L, (2-4) mod L}={L-4, L-2}`. For `L>=8`
these four indices are distinct (`L-4==0` would mean `L==4`). The symmetric
difference is `{0,2,L-4,L-2}` and there is no intersection, hence
`D_{S_m}(4)=4`.

For `g_m`, `Delta(g_m)={2,4}`. Thus
`rot_4(Delta(g_m))={(2-4) mod L, (4-4) mod L}={L-2, 0}`. Again the four
indices are distinct for `L>=8` and the symmetric difference is
`{0,2,4,L-2}`, with no intersection, hence `D_{g_m}(4)=4`.

For the `tau_*` threshold, `tau_*(8)=ceil((ln(20)+ln(69.6))/1.255)=6`, and
`tau_*(L)` is nondecreasing in the relevant range (`tau_*(12)=7`,
`tau_*(156)=11`, `tau_*(10^6)=25`, checked mechanically). Therefore
`D_{S_m}(4)=4 < tau_*(L)` and `D_{g_m}(4)=4 < tau_*(L)` for all `L>=8`.
This means the tau_*-separated cheap-vote branch (contest residual
Prop. (b), imported) does not apply to either `S_m` or `g_m`. QED.

[finite/mechanical] The verifier also computes the minimum nonzero
self-distance over all shifts for `m=2..60` and confirms it is `<=4`
(witness shift 4 gives exactly 4) for both `S_m` and `g_m`.

## 2. SEP* / beta menu status [proved for m>=39; finite for m<=38]

For `m>=39`, `beta(g_m,S_m) >= 2*f^2 + (m-2)*f^4 >= 2*f^2 + 37*f^4 =
0.4065323... > 0.405 > 0.40` (proved lower bound from d2next-family; exact
pinned `beta_39 = 0.40653232439424564...` checked). Thus the pair is
non-`SEP*` (no SEP* certificate `beta^ <= 0.405`; in particular
`beta > 0.405`). The SEP* cheap-vote / SEP* menu item does not resolve this
pair for `m>=39`.

For `m<=38`, the exact checked beta is `<0.40` in the range
`m=2..38` (finite check in the verifier). This does **not** by itself
produce a SEP* certificate (SEP* is a deterministic upper-certificate
condition), but it means the `beta>0.40` non-SEP* obstruction is absent in
that checked range.

The non-`SEP*` status for `m>=39` is not treated here as residual
membership.

## 3. U_BL / contest-residual guards [structural check]

Contest residual Prop. (c) of
[bl-contest-residual-506.md](bl-contest-residual-506.md) requires, for
membership of a truth `S` in `U_BL(n,delta;k,C)`: (i) `L > L_cp(C,k)`;
(ii) `S` not `tau_*(L)`-separated; (iii) some length-`L` rival `g` is not
SEP* (`beta>0.40`); and (iv) LO-F table/promise guards do not already
resolve it (`4^L (L+1) > n` and no `B'>L` has `n >= C N*(B',L,delta)`).

For the explicit family (`L=4m`):

- **(i) `L > L_cp(C,k)` fails (O1 caveat).** `L_cp(C_LO,k)` is
  `8.58e12` for `k=39` and `9.95e12` for `k=46`
  (contest-residual §2.1 / map v2 §4). At the family constant
  `C >= 18*2^4140+1`, `L_cp` is on the order of `2^4137`.
  The checked family has `L<=240` for `m<=60` and is moderate-length in
  all intended uses; in particular `L << L_cp(C_LO,39)` for every moderate
  `L`. Therefore the O1 size condition is not satisfied by this family.
  This is a structural obstruction to `U_BL` residual membership, not a
  closure of the balanced residual.
- **(ii) tau_*-separation fails.** Proved in §1: both sides have
  `D(4)=4 < tau_*(L)`.
- **(iii) non-SEP* rival exists for `m>=39`.** Proved/imported from
  d2next-family for the beta lower bound; exact `beta>0.405` checked.
- **(iv) LO-F table/promise guards are parameter-dependent.** The
  condition `4^L(L+1) > n` depends on `n`; `n >= C N*(B',L,delta)` depends
  on `n,delta,C,B'`. No decision is made here from the pair alone. The
  verifier records only structural sanity (`4^L(L+1)` is enormous for
  moderate `L`), not a parameter verdict.

**Conclusion for the family (scoped).** The family satisfies the
log-close/non-SEP* shape conditions (ii),(iii) for `m>=39` but fails the
O1 size guard (i) at every moderate length. Hence no member of this
explicit moderate-length family is a `B=L` contest-residual witness under
the stated residual definition; this does not exclude larger-length or
different balanced witnesses and does not close O1/O2/O3.

## 4. Near-period / menu-condition interpretation [explicit]

The task names "near-period-resolution menu conditions" as an example
residual obligation. Interpreted against the cited residual/map notes:

- **tau_*-separated SEP* menu (contest residual §2.2, map v2 §4):** not
  applicable; §1 gives a nonzero shift with `D=4 < tau_*(L)` on both sides.
- **SEP* pair certificate menu (contest residual Prop. (b)/(c)):** fails
  for `m>=39` because `beta>0.405`.
- **LO-F promise/table guards:** parameter-dependent; not decided here.
- **Lemma-S log-close / near-periodic obstruction (necessary condition,
  not a resolution menu):** satisfied as expected for a non-SEP* pair:
  `d(g_m,S_m)=2 < d_log(L)`, and both words are near-periodic with
  `D_{S_m}(4)=D_{g_m}(4)=4 < tau_*(L)`. This is consistent with the
  obstruction and gives no closure.
- **Part-(a) near-period proposer/listing conditions (NPOW0/NPOW etc.,
  map v2 §1):** not evaluated in this packet. They concern listing (part a),
  not the B=L contest-residual menu; evaluating them would require a
  separate claim about proposer class membership and is out of scope.

No other near-period-resolution menu condition is named for this `B=L`
residual in the cited contest-residual note.

## 5. What this does not claim

- No residual-membership claim. In particular non-`SEP*` (`beta>0.40`) is
  not treated as membership in `U_BL`.
- No claim that O1 is satisfied (it is not satisfied by this moderate
  family).
- No closure of O1/O2/O3, no closure of the balanced residual, no
  milestone-2 closure.
- No Lean proof.
- No general lower bound, no other noise rates.
- No evaluation of part-(a) proposer listing membership for `S_m,g_m`.

## 6. Evidence

Verifier:
[verify_506_bl_balanced_22family_menu.py](verify_506_bl_balanced_22family_menu.py)
(stdlib only, deterministic).

It checks:
- constants (`f`, `ln(1/f)`, `tau_*`, `d_log`, `d2_log` samples);
- family structure/deviation sets for `m=2..60`;
- `D_{S_m}(4)=D_{g_m}(4)=4` and tau_*-separation failure for `m=2..60`;
- beta/profile sum / `rho=4k` terms / threshold for `m=2..60` and pinned
  `m=38,39`;
- U_BL O1 size guard failure for `m=2..60` against `L_cp(C_LO,39/46)`;
- Lemma-S log-close consequences (`d(g,S)=2`, `D_S(4)=D_g(4)=4 < tau_*`);
- parameter-dependent promise guards recorded as structural only.

Run: `python3 -I docs/research/verify_506_bl_balanced_22family_menu.py`
(`OK (checks=10662, m_max=60)`).
Mutation: `python3 -I docs/research/verify_506_bl_balanced_22family_menu.py --mutate`
(`MUTATION FAIL (8 mutations caught)`, exit 1).

## References

- [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md)
- [bl-balanced-d2next-506.md](bl-balanced-d2next-506.md)
- [bl-balanced-residual-506.md](bl-balanced-residual-506.md)
- [bl-balanced-residual-map-506.md](bl-balanced-residual-map-506.md)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** For the explicit proved `(2,2)` balanced family (`m>=2`,
`rho=4k` term pattern proved), test/check the remaining `B=L` residual
obligations named in the residual/map notes (tau_*-separation / U_BL guards
/ near-period-resolution menu conditions) as far as finite/mechanical checks
go, under the explicit O1 `L>L_cp(C,k)` caveat.

**Result:** [proved] For every `m>=2`, `D_{S_m}(4)=D_{g_m}(4)=4` by the
deviation-set symmetric-difference argument, while `tau_*(L)>=6` for
`L=4m>=8`; hence neither `S_m` nor `g_m` is `tau_*(L)`-separated and the
tau_*-separated SEP* menu branch does not apply. [proved/imported+finite]
For `m>=39`, `beta(g_m,S_m)>0.405` (proved lower bound from d2next-family;
exact beta checked), so the SEP* certificate menu fails; for `m<=38` exact
beta is `<0.40` in the checked range. [structural] The O1 guard
`L > L_cp(C,k)` fails for every moderate `L` in this family (`L<=240` checked,
`L_cp(C_LO,39)=8.58e12`, family-constant `L_cp ~ 2^4137`), so the family
does not satisfy residual guard (i). The LO-F table/promise guards are
parameter-dependent and are not decided. Lemma-S log-close/near-periodic
consequences hold (`d(g_m,S_m)=2 < d_log(L)`, `D=4 < tau_*`).
No residual-membership or milestone-2 closure claim.

**Epistemic class:** proved structural/mechanical checks plus finite
computations; no Lean proof.

**Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L`; balanced equal-composition primitive
singleton `L`-spectrum fibre convention from the cited notes; O1 caveat
`L > L_cp(C,k)` kept explicit.

**Evidence:** [verify_506_bl_balanced_22family_menu.py](verify_506_bl_balanced_22family_menu.py)
(`python3 -I ...` => `OK (checks=10662, m_max=60)`; `--mutate` =>
`MUTATION FAIL (8 mutations caught)`, exit 1).

**Failed approaches:** none (bounded guard-check packet; no closure
attempt). A natural misreading to avoid: non-SEP* (`beta>0.40`) alone is
not `U_BL` residual membership because O1/LO-F guards remain.

**Recommended next packet:** [judgement] If pursuing this family further,
target a proof-level question that could actually change residual status:
either construct/locate a balanced non-SEP* witness satisfying O1
(`L > L_cp`) and the parameterized LO-F guards under explicit assumptions,
or prove those guards impossible for this family shape. Do not spend effort
promoting the moderate-length non-SEP* family to residual membership.

**Branch:** `research/506-s51-bl-balanced-22family-menu-20261229`
**Commit:** (this commit)
