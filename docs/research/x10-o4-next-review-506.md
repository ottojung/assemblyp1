# Independent audit of `x10-o4-next-506.md`: the exact `U \ E_16` residual, the widened `PAIRWG2` on `WIDE2`, tag-`15` reuse and the fixed-lag obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repairs R1-R4 (applied on
this review branch); not Lean-checked; no milestone completion; no
general lower bound.** Session 50, 2026-12-15, branch
`research/506-s50-o4nextaudit-20261215`, based on
`origin/research/506-s50-o4next-20261215` (`683294fa`) with
`origin/optimal-noisy` merged first. I did not write the audited
note and I did not reuse its verifier code. Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered.

Audited note: [x10-o4-next-506.md](x10-o4-next-506.md), author
verifier [`verify_506_x10_o4_next.py`](verify_506_x10_o4_next.py)
(`74` recorded checks after repair R4, all passing on this branch).

Companion finite verifier of this audit:
[`verify_506_x10_o4_next_audit.py`](verify_506_x10_o4_next_audit.py)
(written from the definitions, sharing no code with the author's
verifier; standard library and `fractions.Fraction` only; exact
integer and rational arithmetic; no randomness; no floating point
in any decision).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for
the displayed instances), **repair**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem CHAR: `U_aud'''` empty at the slice for `L >= 2000` (and what that means for the registration note), exact residual characterisation, honest dependence on the recorded `SUPERLIN` readings, exact `Snext`/`S4G` membership | **PASS with repair R4** (the author's verifier checked only `>= 2` where the note claims exact `A^15`/`A^16` counts and fold defects `3`/`4`; the mathematical claims are correct) |
| 2 | `PAIRWG2`: Lemma 4.1 at `d = 2000, L = 4000`; the type-`BG` forcing; `(P-complete)` on `WIDE2` at `10^18 N*`; full `(P-sound)` at `2^205`/`2^210`; worst-case `O(nL)` at lag bound `2000`; length blindness | **PASS with repair R2** (the `2000 <= L < 4000` stage is `PAIRW` plus the `BG` type, not the audited `PAIRW`; the `20000 nL` total still holds) |
| 3 | REG2: tag-`15` replacement of `PAIRWG` by `PAIRWG2` in the same slot, cap update, unchanged budget `k = 6`, `s = 4`, `C = 2^4149`, no-override | **PASS with repair R3** (the growth statement "by exactly `H2000^TCG u H2000^TGC u H4G`" is imprecise: the growth over the old registered set is `WIDE2 \ WIDE`, i.e. the new set is `U_aud''' u WIDE2`) |
| 4 | Theorem OBS: the fixed-lag family, the claim, and its limitation to that named family (not a general lower bound) | **PASS with repair R1** (the displayed instance at `L = 4002` has third gap `2000`, not `1999`) |
| 5 | Scope: O4 stays OPEN, nothing upgraded | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R4 (applied on this review branch); every packet item passes after the repairs.>>

## 1. Method and scope

I read the audited note in full and its companion verifier, the goal
scope lock ([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2 (with
the regime partition `R0`-`R4` and the constants `K`, `K4` of §4),
the O4 statement of [m2-plan-506.md](m2-plan-506.md) §3.2 and the O4
entry of [m2-gap-map-506.md](m2-gap-map-506.md), and the notes this
packet builds on:

* [x10-o4-wide-506.md](x10-o4-wide-506.md) with its audit
  [x10-o4-wide-review-506.md](x10-o4-wide-review-506.md) (PASS with
  repair R1: the implicit position range `a1 + a2 < L`), which supply
  `WIDE`, `PAIRW`, Theorems W/GCW/GSW and Proposition 7.1;
* [x10-o4-reg-506.md](x10-o4-reg-506.md) with its audit
  [x10-o4-reg-review-506.md](x10-o4-reg-review-506.md) (PASS with
  repair R1: the tag scan skipping review notes), which supply the
  tag-`15` registration and Theorem REG on `U_aud''' u WIDE`;
* [x10-superlin-506.md](x10-superlin-506.md) for the `SUPERLIN`
  readings (`C2odd`/`C3neq`/`REFL` are the pair-list count classes and
  the reflection-mate family, recorded by gloss);
* [x10-decoder-half-506.md](x10-decoder-half-506.md) §2 for the literal
  definitions of `H_10`, `H^(k)`, `k*`, `A_dag`, `H_V`, `H_ACAG^bal`,
  `H_R1`, `NP1-home`, `SUPERLIN`, and
  [x9-word-soundness-506.md](x9-word-soundness-506.md) §6 for
  `U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2`.

Then I re-derived every new statement from the definitions and
recomputed the exact claims with my own code
([`verify_506_x10_o4_next_audit.py`](verify_506_x10_o4_next_audit.py)):
the variance algebra at the lag-`2000` boundary, all three Bernstein
coefficients, the affine gate comparisons, the power comparisons, the
exact pair-scan and overhead counts; the literal members `Snext` and
`S4G` (exact multiplicities, primitivity, repeated windows for every
`k = 9..15`, exact `A^15`/`A^16` counts, exact false-match minima,
fold defects at every divisor, `D_16` mates, `WIDE2` containment and
`WIDE` exclusion, present sets); the whole `PAIRW2` decision rule on
scaled analogues (completeness on every class word, exhaustive
soundness over all `A*`/`B*`/`BG*` words); the fixed-lag obstruction
instances; and the note/gap-map text.

Taken as imported at their audited scopes (not re-proved here):
Definition P/V, `X5(1)`/`X5(3)`, `X2'(c)`, the slice pair-mean and
letter-variance laws, `Psi_long`'s Theorem COMP and Corollary SG-ALL
(with SG-2L), `(I-CUR)` for the current selector composition, and the
`S_U`/`E_16` memberships of [x10-pu-remainder-506.md](x10-pu-remainder-506.md).
No unaudited statement is used as a premise.

## 2. Item 1: Theorem CHAR (PASS with repair R4)

### 2.1 `U_aud'''` is empty at the slice for `L >= 2000`

The pieces of `U_aud'''` sit in the regime partition of
composition3 §4 (`R0 = {h = L}`, `R1 = {L < h < 6L/5}`,
`R2 = {6L/5 <= h < K}`, `R3 = {K <= h < K4}`, `R4 = {h >= K4}`,
with `K >= 6L/5 > L` and `K4 >= 64K`):

* `{L < 400}` is a condition on the instance's read length; at fixed
  `L >= 2000` it is empty;
* `R4 = {h >= K4}` has `h > L`;
* `W_R1 = {S in C_506 : L >= 400, L < |S| < 6L/5, ...}` lies in `R1`,
  so `h > L`;
* `H_gamma3` is defined as a subset of `R2`, and `W_band` is
  `{6L/5 <= h < K}`, so both have `h > L`;
* `H7^2` is `{S in C_506 : L >= 400, K <= |S| < K4, ...}`, so `h > L`.

Hence `U_aud''' cap H_10(L) = empty` for every `L >= 2000`, as Theorem
CHAR states. This is the same `WIDE subset R0` disjointness already
recorded in the reg note's proof of Theorem REG and confirmed by
[x10-o4-reg-review-506.md](x10-o4-reg-review-506.md) §6.

**What this means for the earlier registration note.** Nothing in
[x10-o4-reg-506.md](x10-o4-reg-506.md) needs correction: its
unconditional set `U_aud^reg = U_aud''' u WIDE` is still the right
global statement (the two sets are disjoint, and `U_aud'''` still
covers the `L < 400` and `h > L` truths it covered). What becomes
explicit is that at the slice `h = L`, `L >= 2000`, the registration's
entire coverage is the `WIDE` summand: `U_aud'''` contributes only
off-slice truths. The next note's Theorem REG2 then replaces `WIDE`
by `WIDE2` in the same slot.

### 2.2 Exactness of the residual characterisation

With `U(L) = {S in H_10(L) : k* >= 16, S in SUPERLIN, S notin
NP1-home u A}`, `E16(L) = {S in H_10(L) : Phi_16(S) = 1}` and
`WIDE(L) subset H_10(L)`, the element chase gives

```
U(L) \ (E16 u [U_aud''' cap H_10(L)] u WIDE)
  = {S in H_10(L) : k* >= 16, S in SUPERLIN \ (NP1-home u A),
     Phi_16(S) != 1, S notin WIDE},
```

and `Phi_16(S) != 1` is `Phi_16(S) > 1` because `Phi_16(S) >= 1`: the
word `S` itself spells an Eulerian circuit of the order-`16` graph
`G_16(D_16(S))`, so the class count is at least one. This is exact,
not an inclusion, and `S_U^(L)` is not in the residual because
`S_U^(L) in WIDE` (audited `(I-PU)`/`(I-WIDE)`).

### 2.3 The recorded `SUPERLIN` readings

The note's caveat (§2.1) is accurate and honestly placed: `SING` is
literal, while `C2odd`, `C3neq` and `REFL` are recorded in the merged
notes only by gloss (the anchor §5.2 and the superlin note's
definitions). Theorem CHAR is therefore unconditional on the `SING`
summand and conditional on those readings on the `SUPERLIN \ SING`
summand, as stated. This matters for the characterisation only: every
new decoder class of Sections 3-7 (`H^TCG_D`, `H^TGC_D`, `H4`,
`H4G`) has a unique `T`, hence lies in `SING`, so the new decoding
content does not depend on the readings.

### 2.4 The explicit members (recomputed exactly)

My verifier recomputes, from the literal words:

| | `Snext` (`L = 4000`) | `S4G` (`L = 2000`) |
|---|---|---|
| multiplicities | `A 3997, C 1, G 1, T 1` | `A 1996, C 1, G 2, T 1` |
| primitive, unique `T` | yes | yes |
| `A^15` / `A^16` | `3955` / `3952` | `1940` / `1936` |
| `A^8` non-loop out-multiplicity | `3` | `4` |
| min `W(a)` over unique 9-mers | `19877/300 = 66.2566...` | `29513/900 = 32.7922...` |
| min fold defect over `p \| L`, `2p <= L` | `3` | `4` |
| `D_16` mate, distinct class | `G` at `3200` | second `G` at `700` |
| `WIDE2` class | `H2000^TCG` | `H4G_151,300` |
| `WIDE` | not (`1500 > 1000`, `m_C = 1`) | not (`m_G = 2`, `m_C = 1`) |

A repeated `k`-window is present for every `k = 9..15` (so
`k* >= 16` by monotonicity of `H^(k)`), the words are `SING`, not
`NP1-home`, not `H_R1` (hence not `H_V` at `L >= 100`), not
`H_ACAG^bal` (they contain `T`), not `A_dag`, and not `E_16` (equal
`D_16` with a distinct primitive rotation class gives `Phi_16 >= 2`).
Hence both lie in `(U cap SING cap E_16^c) \ WIDE`, as claimed, and
`Snext in H2000^TCG \ WIDE` shows `WIDE2` strictly contains `WIDE`.

**Repair R4.** The author's verifier checked `A^15/A^16 >= 2` and a
fold defect `>= 2` for both members, while the note's Proposition 2.4
and Section 10 state the exact counts and the minima `3`/`4`. The
mathematical claims are correct (table above); I strengthened the
verifier to check the exact counts and the minima, and updated the
Section 10 description. The author's verifier now records `74`
checks, all passing.

## 3. Item 2: `PAIRWG2` (PASS with repair R2)

### 3.1 Lemma 4.1 at `d = 2000`, `L = 4000`

For `Z_d^{a,c}` with the read start uniform, condition on the start:
the indicators `xi_i` have nonzero covariance only at `|i - j| = d` (at
most two partners, each covariance at most `1/4`), so
`Var(Z | x) <= 3/(4(L-d))`; the conditional mean is the average of
`v_p = K(S_p,a)K(S_{p+d},c) in [0,1]` over a cyclic arc of length
`L - d`, so it ranges over an interval of length at most `d/(L-d)`
and Popoviciu gives `Var_x(E[Z|x]) <= (1/4)(d/(L-d))^2`. At
`d = 2000`, `L = 4000` (`d = L/2`) the exact two-component value is

```
3/(4*2000) + (1/4)*(2000/2000)^2 = 3/8000 + 1/4 = 2003/8000 = 0.250375
                                    <= 1002/4000 = 0.2505,
```

and the maximum over every `d = 1..2000` is at most `1002/L` for
`L = 4000, 4001, 4096, 8192` (and at most `502/L` for every
`d = 1..1000` at `L = 2000, 2001, 3000, 3999`), all recomputed
exactly. The `d <= L/2` hypothesis holds at every scanned lag in both
regimes.

The concentration step (Corollary 4.2) recomputes the three
Bernstein coefficients exactly: `98/365` (letters),
`2401/25366800` (pairs at `s = 1002`), `2401/12710550` (pairs at
`s = 502`); at `n >= 10^5 L(v+2)` each two-sided deviation is at most
`2^{-(v+14)}`, and `9504 < 2^14` (resp. `5504 < 2^13`) gives the union
bound `< 2^-v`. The affine comparisons at `v = 3` and the positive
slopes are exact.

### 3.2 The type-`BG` forcing

Write the `BG*` truth as `T` at `0`, `G` at `x < y`, `C` at `z`, and
the certified lags as `d1, d2, d3 in [151,300]`. On the good event the
`BG` present pattern says `(T,G) = {d1}`, `(G,C) = {d2}`,
`(C,G) = {d3}`, and `(T,C), (C,T), (G,T)` are empty over `[1,300]`.
Then:

* `(T,G)` distances are `x, y`; a singleton in range forces
  `x = d1 <= 300 < y`;
* `z > 300` (`(T,C)` empty) and `z < L - 300` (`(C,T)` empty:
  `L - z > 300`), and `y < L - 300` (`(G,T)` empty: `L - y > 300`);
  in particular `z > x`.

If `z < y`: the `(G,C)` distances are `z - x` and `L - (y - z)`, the
second `> 300` because `y - z < y < L - 300`, so `z - x = d2`; the
`(C,G)` distances are `L - (z - x)` and `y - z`, the first `> 300`,
so `y - z = d3`; the positions are `0, d1, d1+d2, d1+d2+d3`, i.e. the
candidate `gBG`. If `z > y`: both `(C,G)` distances `L - (z - x)` and
`L - (z - y)` exceed `300`, contradicting the singleton `{d3}`. So
every `BG` output on the good event is the truth's rotation. My
exhaustive scaled enumeration (see §3.4) finds no wrong `BG` output.

The other cases carry over: type `A`/`R` outputs identify the unique
markers from singleton present sets; type `B` is the audited wide-note
forcing verbatim (the `B` present sets are still over `[1,300]`).

### 3.3 `(P-complete)`, `(P-sound)`, work and length blindness

`(P-complete)` on `WIDE2` at `N_q^G = 2^29 L(u+3+ceil(log2 L))`: the
gate dominates both the `PAIRW2` gate `10^5 L(u+5)` and the guard's
`2^29 L(u+3+ln L)`; `ceil(log2 L) <= (3/2) ln L + 1` and
`u+3+ceil(log2 L) <= 3(u+ln L)` give
`N_q^G <= 3*2^29*10^8 N* = 161061273600000000 N* <= 10^18 N*`.
The union bound over the two stages is `2^{-(u+3)} + 2^{-(u+3)} =
2^{-(u+2)} <= 2^-u`.

Full `(P-sound)` at `2^205`/`2^210`: for `h = L`, `(M1)` plus
Theorem W2(b) at `v = u+3` (the `25`-shift and `25*10^13 <= 2^205`);
for `h > L`, `(M2)` plus the existential guard `(I-GUARD-S)` at
`v = u+3` (the `25`-shift and `25*2^200 <= 2^205`). The general-`delta`
form uses `25*2^205 <= 2^210` and `2^{-u_delta} <= delta/4`. The
quantifier is over every truth `S in C_506` with `|S| <= B`, not just
`WIDE2`, which is what the selector's no-override argument needs.

Work at `L >= 4000`: pair scans `<= 19000 nL`, letters `4 nL`,
fixed overhead `22912 <= 6 nL` (`nL >= 4000`), output `<= nL`, total
`19011 nL <= 20000 nL`; at `L = 4000, d = 2000` the two-component
variance expression is exactly `2003/8000` (within `1002/4000`).
Length blindness holds: the
stage reads only `(n, L)` and the reads, the guard only `(n, L, u)`,
the candidate and the reads.

**Repair R2.** The proof said that at `2000 <= L < 4000` the stage is
"the audited `PAIRW` (<= 11100 nL)". `PAIRW2` also runs the `BG` type
there, so the fixed overhead is `14916`, not `12208`; the audited
`7 nL` allocation alone does not cover it at `nL = 2000`
(`14916 > 14000`). The total budget is unaffected:
`11005 nL + 14916 <= 20000 nL` for `nL >= 2000`, so the `20000 nL`
claim is true. I corrected the text; no constant or theorem changes.

### 3.4 The decision rule on scaled analogues

My own implementation (`present` iff `N_d >= 1`, the good-event
reduction) passes:

* **completeness**: `2050` class words at `L = 96`, `D_A = 30`,
  `D_B = 10`, minimum lag `6` (`900` TCG, `900` TGC, `125` H4, `125`
  H4G) each yield exactly one candidate, of the right type, equal to
  the `T`-at-`0` rotation;
* **exhaustive soundness**: over all `61200` words at `L = 17`,
  `D_A = 6`, `D_B = 5`, minimum lag `3` with multiplicities
  `A*`, `B*` or `BG*`, every defined candidate is the truth's
  rotation (`A: 612`, `R: 612`, `B: 170`, `BG: 170` defined, `0`
  wrong);
* the literal `Snext` and `S4G` through the same rule at their real
  lengths yield exactly one candidate of type `A` resp. `BG`, equal
  to their rotations.

These are evidence for the displayed parameters; the general forcing
is the proof of Section 5 of the note.

## 4. Item 3: REG2 (PASS with repair R3)

Tag `15` is reused: `PAIRWG2_u` replaces `PAIRWG_u` in the same
`FULLREAD` slot, so the scheduled count stays `k = 6` at `L >= 2000`,
`s = 4` is unchanged, and `(k+1) 2^{-u} = 7*2^{-(ti+4)} <= 16*2^{-(ti+4)}
= 2^-ti <= delta`. The caps are updated only in the branch-local header
(`type in {A,R,B,BG}`, lags in `[1,D(L)]` for `A`/`R`, `[151,300]` for
`B`/`BG`); `L >= 2000` and `n >= L` give `2000 <= n+L+1`, so the
lags fit the shared envelope's saturated caps, and `c = spectrum(g)`
is within the support/count caps. The recompute is `PAIRW2` plus
`Psi_long_{u+3}`, exactly `VERIFY^{PW2}_u`, so the transfer lemma is
the reg-note Lemma 2.2 with the new stage.

Affordability is unchanged and exact: `125*2^205 <= 2^4148`,
`125*10^18 <= 2^4148`, `125*2^210 <= 2^4148`, so
`C_0^comp = 2^4148` still dominates and **`C = 2^4149` is
unchanged**. No-override: `WIDE2 subset R0` (every class has
multiplicity vector summing to `L`), disjoint from the `h > L` pieces
`R4, W_R1, H_gamma3, W_band, H7^2` and from `{L < 400}`; outside the
union of the `k+1` bad events every accepted certificate is a
rotation of the truth, so the first-verified order is irrelevant.

**Repair R3.** The Result bullet and Theorem REG2 wrote that the
unconditional set "grows by exactly `(H2000^TCG u H2000^TGC) u
H4G_151,300`". Since `H2000^TCG` contains the already-registered
`H1000^TCG` (and similarly for `TGC`), the growth over `U_aud^reg` is
`WIDE2 \ WIDE`, not all of `WIDE2`; the correct statement is that the
new unconditional set is `U_aud''' u WIDE2`. The ledger already said
this; I corrected the two other occurrences. No theorem changes.

## 5. Item 4: Theorem OBS (PASS with repair R1)

Definition 6.3 fixes `D >= 300`, replaces `D(L)` by the constant `D`
in the `A`/`R` present sets, keeps the `B`/`BG` sets over `[1,300]`,
and runs at `L >= max(2000, 2D)`. For the word `S` with `T` at `0`,
`C` at `D+1`, `G` at `D+2` (gaps `D+1, 1, L-D-2`), on the good event
`E_v^{(D)}`:

* `LetterA` passes (`A*` multiplicities) and `LetterB`/`LetterBG`
  fail (the letter test identifies the multiplicity vector);
* the `(T,C)` present set over `[1,D]` is empty (`T -> C = D+1`), so
  type `A` is undefined;
* the `(T,G)` present set over `[1,D]` is empty (`T -> G = D+2`), so
  type `R` is undefined;
* types `B`/`BG` need the failing letter tests.

So `stage_D` abstains on `E_v^{(D)}`, and any correct or guarded
output requires the complement: for `v >= 3`, `Pr[correct] <=
2^-v < 1 - 2^-v`, so `stage_D` (and `stage_D /\ Psi_long`) is not
`(P-complete)` on any home class containing `S` at any gate where the
good-event bound holds. The parenthetical existence argument for such
a gate is sound: for fixed `D` the Bernstein coefficient depends on
`D` through `s = (D+3)/2`, and the union factor `4 + 9*300 +
4(D-300) <= 4D + 1504` is a fixed constant, absorbed by the gate
constant `G_D`.

My verifier checks the `D = 2000` instance (`L = 4002`, `T 0`,
`C 2001`, `G 2002`): `(T,C)` and `(T,G)` present sets empty over
`[1,2000]`, `(C,G) = {1}`; and the parametric instances
`D = 300, 301, 500, 1000, 2000`. The instance word satisfies the
checked `U` ingredients: it is in `C_506(L)` (primitive, `SING`,
`k* >= 16`), not `NP1-home`, not `H_R1` (hence not `H_V` at
`L >= 100`), not `H_ACAG^bal` (it contains `T`) and not `A_dag`.
So it is a genuine slice truth, in `U` under the imported definitions;
the theorem itself only needs `S in C_506(L)`, and no claim beyond
these memberships is made.

The scope paragraph is honest: the statement is about the named
fixed-lag present-set family only, and no general lower bound is
claimed (the direct-scan `Theta(D nL)` and the `O(nL log L)`
convolution front end are recorded as such).

**Repair R1.** The `D = 2000` instance at `L = 4002` has gaps
`(2001, 1, 2000)` (`T 0`, `C 2001`, `G 2002`), not
`(2001, 1, 1999)` (which sums to `4001`). The author's verifier already
used `G` at `2002`; only the displayed text was wrong. Corrected in
the theorem proof and in Section 10.

## 6. Item 5: Scope (PASS)

The note keeps O4 **OPEN** in its status line, Section 9, the honesty
section and the ledger; no leaf is upgraded, and no milestone
completion or general lower bound is claimed. The Theorem REG2 gain
(`WIDE` to `WIDE2` in the registered slot) is a coverage gain inside
O4, not a closure: dense `SING` words outside `WIDE2`, the non-`SING`
pieces, gaps above `2000`, other marker patterns, `L < 2000` and the
rest of `X10'` remain open. The O4 gap-map entry retains the OPEN
label; I added the audit status quote.

## 7. Repairs applied

* **R1** ([x10-o4-next-506.md](x10-o4-next-506.md), Theorem OBS proof
  and Section 10 [D]): the `D = 2000`, `L = 4002` instance has third
  gap `2000` (`L - D - 2`), not `1999`.
* **R2** ([x10-o4-next-506.md](x10-o4-next-506.md), Proposition 8.1
  proof): at `2000 <= L < 4000` the stage is `PAIRW` plus the `BG`
  type; the fixed overhead is `14916`, which the `20000 nL` budget
  absorbs, while the audited `7 nL` allocation covers only `PAIRW`.
* **R3** ([x10-o4-next-506.md](x10-o4-next-506.md), Section 0 Result
  and Theorem REG2): the unconditional set becomes `U_aud''' u WIDE2`;
  its growth is `WIDE2 \ WIDE`, not all of `WIDE2`.
* **R4** ([verify_506_x10_o4_next.py](verify_506_x10_o4_next.py) block
  [C]): check the exact `A^15`/`A^16` counts (`3955`/`3952` and
  `1940`/`1936`) and the exact minimum fold defects (`3` for `Snext`,
  `4` for `S4G`) instead of only `>= 2`; the Section 10 description is
  updated accordingly.

No repair changes a theorem, constant, class or label.

## 8. Honesty

**Proved here (this audit):** no new mathematical theorem; the audit
re-derives the note's lemmas and constants, re-proves the type-`BG`
forcing case split, the fixed-lag abstention and the selector
bookkeeping, and finds four documentation/verifier repairs.

**Verified finite (exact, bounded; evidence only for the displayed
instances):** the checks of
[`verify_506_x10_o4_next_audit.py`](verify_506_x10_o4_next_audit.py):
the exact lag-`2000` variance boundary and the maxima at the four
lengths, the three Bernstein coefficients, the affine comparisons,
the power comparisons and exact scan/overhead sums; the literal
members' exact counts, false-match minima, fold defects, `D_16` mates
and class memberships; the scaled completeness and the exhaustive
scaled soundness of the decision rule; the obstruction present sets;
the note/gap-map text. The universal steps are the algebraic and case
arguments proved in the audited note (and re-checked above), of which
these are exact instances.

**Imported audited:** Definition P/V, `X5(1)`/`X5(3)`, `X2'(c)`, the
slice pair-mean/letter-variance laws, `Psi_long`'s COMP/SG-ALL
(with SG-2L)/runtime, `(I-CUR)`, and the `S_U`/`E_16` memberships, each
at its audited scope.

**Open:** everything the audited note lists in its Section 9. Not
Lean-checked. No leaf is upgraded, and no general lower bound or
milestone completion is claimed.

## Ledger

- **Question.** For packet #506 milestone 2 (exactly `eps = 1/20`),
  gap-map leaf O4: is Theorem CHAR's claim that `U_aud'''` is empty at
  the slice (`L >= 2000`) and the residual characterisation exact (and
  honest about the recorded `SUPERLIN` readings), with `Snext`/`S4G`
  memberships correct; is `PAIRWG2` (`PAIRW2` at lag bound `2000` for
  `L >= 4000` plus the repeated-`G` type `BG`, with the same `Psi_long`
  guard) `(P-complete)` on `WIDE2` at `10^18 N*` and fully `(P-sound)`
  at `2^205`/`2^210`, `O(nL)` and length-blind; is tag `15` correctly
  reused with the unchanged budget and no override; is Theorem OBS
  correctly limited to the named fixed-lag family; and does O4 stay
  OPEN?
- **Result.** Yes, with repairs R1-R4. `U_aud'''` is disjoint from
  `H_10(L)` at `L >= 2000` (all its pieces lie in `h > L`, or the
  `L < 400` case is empty), so the registration's slice coverage is
  exactly `WIDE` and Theorem CHAR's residual is exactly
  `{k* >= 16, Phi_16 > 1, SUPERLIN \ (NP1-home u A), not WIDE}`. The
  readings caveat is honest and confined to the non-`SING` summand.
  Lemma 4.1 gives `2003/8000 <= 1002/4000` at `d = 2000, L = 4000`;
  the `BG` forcing is correct; `N_q^G <= 10^18 N*`, the full
  `(P-sound)` at `2^205`/`2^210`, `O(nL)` and length blindness hold.
  Tag `15` is reused in the same slot with `k = 6`, `s = 4`,
  `C = 2^4149`, and the no-override argument is unchanged. Theorem OBS
  correctly defeats every fixed lag bound within its named family and
  claims nothing more. O4 stays **OPEN**.
- **Epistemic class.** Independent audit of an analytical research note
  composing audited imports, with exact finite verification; PASS with
  repairs R1-R4; not Lean-checked; no milestone completion; no general
  lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; `L >=
  2000` for the home classes (`L >= 4000` for the lag-`2000` part);
  `u >= 3`; Definition P/V; recorded readings only where flagged; the
  audited imports of the note's Section 1 at their scopes.
- **Evidence.** Sections 2-6 above;
  [`verify_506_x10_o4_next_audit.py`](verify_506_x10_o4_next_audit.py)
  (`108` exact checks: constants, variance boundary, literal members,
  decision-rule analogues, obstruction, text); the audited sources
  listed in Section 1; the author's repaired verifier (`74` checks,
  all passing).
- **Failed approaches.** Trying to find a lag `d <= 2000` at
  `L = 4000` where the two-component variance exceeds `1002/L` (the
  boundary `d = 2000` is the maximum, `2003/8000 < 501/2000`); trying to
  realise the note's `(2001, 1, 1999)` gaps at `L = 4002` (they sum to
  `4001`; the verifier's word is `(2001, 1, 2000)`); trying to break the
  `BG` forcing with `z > y` (both `(C,G)` distances then exceed `300`,
  contradicting the singleton) or with a non-singleton `(T,G)` (the
  two `G` positions would both be in range); reading `U_aud'''` as
  nonempty at the slice (every piece is in `R1`-`R4`, all `h > L`);
  reading the registration's `U_aud''' u WIDE` as a slice statement
  stronger than `WIDE`; reading Theorem OBS as a general lower bound
  (it is limited to the named fixed-lag family).
- **Recommended next packet.** A decoder for another named subclass of
  `U \ E_16` outside `WIDE2` (five markers, repeated-`T` patterns, or
  dense `SING` with gaps above `2000`), or a growing-lag front end
  inside `O(nL)` work for the `(D+1, 1, ...)` family that Theorem OBS
  defeats at fixed lag; the non-`SING` `SUPERLIN` pieces need a decoder
  using information outside the reversal-invariant lag class.
- **Branch and commit.** `research/506-s50-o4nextaudit-20261215`,
  based on `origin/research/506-s50-o4next-20261215` (`683294fa`)
  with `origin/optimal-noisy` merged first; signed commits per
  `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
