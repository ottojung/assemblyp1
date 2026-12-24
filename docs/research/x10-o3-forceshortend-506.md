# O3 `c = 2`, `q ∤ m`: the E-FORCE short-end remainder is exactly the `G-k in [1,q-1]` regime, where the limit-form transfer is unavailable (#506 milestone 2, exactly `eps = 1/20`)

Status: **research note with one proved obstruction/reduction and exact finite
computations; UNAUDITED.** No Lean formalization, no milestone completion, no
leaf upgraded. Issue #506, milestone 2, exactly `eps = 1/20`, under the scope
lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s51-o3force-20261224`, based on `origin/optimal-noisy`.
The exact verifier is
[verify_506_x10_o3_force_shortend.py](verify_506_x10_o3_force_shortend.py)
(standard library only, exact integers, no randomness, no floating point in
any decision; default `OK` `363522` checks in about `0.2` s, `6/6` semantic
mutations detected, `~11` MB peak).

This packet attacks the **E-FORCE short-end remainder** for O3/E16 (gap-map
E16), as identified by the merged route reviews/gap map: the remainder of the
`c = 2` E-FORCE problem at the short end `A := G-k in [1,q-1]`, `q ∤ k`
(equivalently `q ∤ (rho-A)`), where the LIMIT-REDUCTION transfer route is
arithmetically unreachable (audited Proposition REMAINDER-UNREACHABLE,
[x10-o3-s0-506.md](x10-o3-s0-506.md), R-O3S0-1..6). It delivers a sharp
correct partial result: a proved reduction of this remainder to a
direct-instance E-system problem, a proved obstruction showing that the whole
limit-form/L_s machinery is unavailable on it, and an exact scan with no
primitive non-orbit common zero. It does **not** claim O3 closure, does **not**
claim E-FORCE on the remainder, and does **not** start `c = 3`.

It continues the audited chain
[x10-o3-phizero-506.md](x10-o3-phizero-506.md) (R-O3PZ-1..3),
[x10-o3-midhalf-506.md](x10-o3-midhalf-506.md) (R-O3MH-1..3),
[x10-o3-midid-506.md](x10-o3-midid-506.md) (R-O3MI-1..4),
[x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) (R-O3FP-1..2),
[x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) (R-O3KU-1..3),
[x10-o3-s0-506.md](x10-o3-s0-506.md) (R-O3S0-1..6),
[x10-o3-limitz-506.md](x10-o3-limitz-506.md) (R-O3LZ-1..4),
[x10-o3-force-506.md](x10-o3-force-506.md) (R-O3F-1..4) and their merged
audits. **All repairs stay in force**; only repaired/audited forms are used.
Refuted routes are recorded and not retried (`LIMIT-FORCE(1)`, unrestricted
periodicity, rotation closure at `q = 6`, the `q-1` route, reversal route,
the `Phi = 0` sharpening).

## 0. Verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | Remainder characterization: `A := G-k in [1,q-1]`, `q ∤ (rho-A)` is exactly the short-end remainder where LIMIT-REDUCTION is unreachable | **PROVED** (arithmetic, Sec. 2; restates audited REMAINDER-UNREACHABLE) |
| 2 | On the remainder, `G >= s+q+k` fails for every `s >= 1`, so no `L_s`/limit-form transfer is available on the whole E-system range | **PROVED** (Sec. 2.2) |
| 3 | E-ID-BAND is an instance identity and holds in the remainder (`0 <= s <= G-q`) | **PROVED by audited E-ID-BAND import; COMPUTED exact** on the pinned remainder scan (Sec. 3) |
| 4 | The G-free MID-ID/FRONT/TAIL limit formulas can differ from `E_s` in the remainder (they equal `L_s`, not `E_s`) | **COMPUTED exact** obstruction (Sec. 4): `17678` of `22836` middle-block checks differ, `0` transfer-ok in remainder |
| 5 | No primitive non-orbit common zero of `E_1,..,E_{L-q-1}` in the scanned short-end remainder | **COMPUTED exact** (Sec. 5): `118` instances, `16824` primitive non-orbit word tests, `0` zeros |
| 6 | E-FORCE on the short-end remainder | **OPEN** |
| 7 | O3 / E16 | **UNCHANGED, OPEN**; no leaf upgraded; milestone 2 not complete |

Labels: **PROVED** (a complete argument in this note or an imported audited
theorem at its audited scope), **COMPUTED exact** (an exact finite
computation, complete only for the stated range), **OPEN**, **NOT STARTED**.
No floating-point computation.

## 1. Setting and notation

The `c = 2` normal form (Theorem `TWO-ARC-CLASS` with `S = X A`, `T = X X`,
imported audited) is as in the chain: `m = G+d`, `d = q D0`, `G = q T + rho`,
`0 <= rho < q`, `A := G-k`, `e_t = f_t` for `t < A` and `e_t = h_t` for
`A <= t < G` (Lemma E-FIX, audited), with

```
Delta_a := p_{a+rho} - p_a,
f_a     := p_{a+k} - p_a,
h_a     := p_{a+k-rho} - p_a,
cut_k   := sum_c (p_c - p_{c+k})^2.
```

`D_s := n_11(S,s) - n_11(T,s)` on the `2m`-circle and `E_s := D_{s+q}-D_s`.
The limit form is

```
L_s(q,rho,k) := E_s at any instance with G = rho (mod q) and G >= s+q+k,
```

well defined by Lemma M-IND and independent of `d` by Corollary `L-IND`
(both audited, R-O3DF-1 / R-O3L). `S0(q,rho,k)` is the least `S` such that
no primitive `p` has `L_s(p) = 0` for every `1 <= s <= S`.

Imported audited facts used (at their audited scope only): C2-DEFECT /
E-SYSTEM (R-O3RC2-1), E-ID-BAND (R-O3PD), Lemma M-IND / Corollary L-IND
(R-O3DF-1, R-O3L), Theorem LIMIT-REDUCTION (R-O3F/R-O3L), Theorem TAIL-CUT
and Corollary LIMIT-CONTAIN (R-O3LZ), Theorem S0-BOUND / Proposition
REMAINDER-UNREACHABLE / Corollary E-FORCE-TAIL (R-O3S0), Theorem MID-ID
(R-O3MI), FRONT-POLY / FRONT-ZERO / TAIL-POLY (R-O3KU), MID-LAG / MID-HALF
(R-O3FP / R-O3MH).

## 2. The short-end remainder

### 2.1 Definition (the remainder)

A `c = 2` instance is in the **short-end remainder** when

```
A := G-k in [1, q-1],      q ∤ k   (equivalently q ∤ (rho-A)).
```

This is exactly the non-orbit range not covered by LIMIT-REDUCTION through
any `S0` bound: `k = G-q` is an orbit (`q | G-k`), while `A in [1,q-1]` and
`q ∤ (rho-A)` is the non-orbit short end (Proposition REMAINDER-UNREACHABLE,
audited R-O3S0-1).

### 2.2 Proposition SHORT-END-NO-TRANSFER (PROVED)

**Statement.** Let `A = G-k in [1,q-1]`. Then for every `s >= 1`,

```
G - (s+q+k) = A-q-s <= -1-s <= -2.
```

In particular `G >= s+q+k` fails for every `s >= 1`, so Lemma M-IND cannot
identify `E_s` with the limit form `L_s` at any `s` in the E-system range.

*Proof.* Immediate arithmetic: `G-k-q-s = A-q-s <= (q-1)-q-s = -1-s`. `[]`

This is the audited REMAINDER-UNREACHABLE obstruction restated at the level
of the transfer condition itself (not only at `S0`). It means the whole
limit-form route -- FRONT-POLY, FRONT-ZERO, TAIL-POLY, PERIOD, ID-CUT,
MID-ID as a formula for `L_s`, and LIMIT-FORCE -- is not available as an
identity for the instance value `E_s` anywhere in the short-end remainder.

### 2.3 What the remainder does contain

The E-system range is `1 <= s <= L-q-1 <= G-q-1`. Since `k = G-A >= G-q+1`,
the "tail" condition `s >= k` is incompatible with `s <= G-q-1` except not at
all: there is no tail range. The range splits as

```
front  : 1 <= s <= k-q-1 = G-A-q-1      (empty unless G >= A+q+2)
middle : k-q <= s <= k-1 = G-A-q .. G-A-1
upper  : k <= s <= L-q-1                 (empty in the remainder, since k > G-q-1 >= L-q-1)
```

Thus the short-end remainder is a pure front+middle instance problem. The
upper/tail limit formulas cannot even be *indexed* inside the admissible
E-system range.

## 3. What still holds in the remainder (instance identities)

### 3.1 E-ID-BAND still holds (PROVED by import; COMPUTED exact)

Lemma E-ID-BAND (audited, R-O3PD) is an instance identity: for
`0 <= s <= G-q`,

```
E_s = B_s + C2_s + C3_s,
B_s  = sum_{x<G-s-q} e_x e_{x+s+q} - sum_{x<G-s} e_x e_{x+s},
C2_s = sum_{j<q} Delta_j e_{s+j},
C3_s = - sum_{j<q} Delta_j e_{G-s-q+j}.
```

Its hypotheses are `0 <= s <= G-q` only; they do **not** require
`G >= s+q+k`. Therefore E-ID-BAND holds at every short-end remainder
instance.

The verifier checks this definitionally on the whole pinned remainder scan:
`163092` E-ID-BAND identities, `0` failures (Block C, `q <= 7`,
`Gmult <= 5`, `d = q`).

### 3.2 MID-ID as an instance split

The middle-block algebraic split of MID-ID is derived from E-ID-BAND. The
boundary decomposition for `s = k-r` (`1 <= r <= q`) uses the index
`G-s-q = A+r-q in [A-q+1,A]`, which is determined by `A = G-k` alone and is
valid whenever `0 <= s <= G-q`. Consequently the E-ID-BAND decomposition of
`E_s` in the middle block is available in the remainder (Block C covers it;
Block F covers front/middle indices through E-ID-BAND).

What is **not** available in the remainder is the final identification
`E_s = L_s =` the G-free MID-ID formula: that identification uses M-IND.

## 4. The limit-form obstruction (COMPUTED exact)

The MID-ID right-hand side is G-free; by M-IND it equals `L_s`. In a
non-remainder instance with `G >= s+q+k` it also equals `E_s`. In the
short-end remainder, Proposition SHORT-END-NO-TRANSFER forbids that
identification.

Block E compares the G-free MID-ID right-hand side to the actual instance
`E_s` on middle-block indices of pinned remainder instances (`q <= 7`,
`Gmult <= 5`, `d = q`) and, separately, on non-remainder instances where the
transfer condition holds:

| class | checks | MID-ID rhs == E_s | MID-ID rhs != E_s |
|---|---:|---:|---:|
| non-remainder, transfer holds | 7384 | 7384 | 0 |
| short-end remainder, transfer fails | 22836 | 5158 | 17678 |

So the limit-form value is not a reliable proxy for `E_s` in the remainder:
it differs in `17678/22836` checked middle-block evaluations (and coincides in
`5158` by accidental equality). This is the concrete computational form of the
obstruction: the existing proved E-FORCE machinery controls `L_s`, but the
short-end remainder needs `E_s`.

## 5. Computational scan of the short-end remainder

Block D scans all short-end remainder instances with `q <= 8`, `d = q`,
`G = rho + t*q` for `2 <= t <= 5`, every admissible `L` (`5*m < 6*L`,
`L <= G`, `L >= q+2`), every `A = G-k in [1,q-1]` with `q ∤ k`, and every
primitive binary `q`-periodic word `p` (`q ∤ k` and `q ∤ (G-k)` both hold by
construction).

Result: `118` remainder instances, `16824` primitive non-orbit word tests,
`0` common zeros of `E_1,...,E_{L-q-1}`.

This extends the audited `s0` scan's "no counterexample in the scans"
statement (R-O3S0) with an explicit remainder-focused check. It is evidence
only (COMPUTED exact on the pinned range), not a proof of E-FORCE.

## 6. What remains open (exact)

The short-end remainder is **OPEN**. The precise missing statement is:

> (**E-FORCE-SHORT-END**, open) For every short-end remainder instance
> (`A = G-k in [1,q-1]`, `q ∤ k`, `L` admissible, `d = q` at least), there is
> no primitive non-orbit binary `q`-periodic `p` with `E_s(p) = 0` for all
> `1 <= s <= L-q-1`.

A proof cannot route through LIMIT-FORCE / M-IND transfer (Sec. 2.2). The
available instance identities are E-ID-BAND (and its middle/front splits) plus
the actual defect formula; any successful route must use them at the instance
`E_s`, not at the limit `L_s`.

This note does **not** prove E-FORCE-SHORT-END, does **not** close O3/E16,
does **not** prove the middle window, and does **not** start `c = 3`.

## 7. Verification

[verify_506_x10_o3_force_shortend.py](verify_506_x10_o3_force_shortend.py)
(standard library only, exact integers, no randomness, no floating point in
any decision; every asserted value is pinned; a failure raises and exits
nonzero):

- **A** (`34888` checks): C2-DEFECT formula matches definitional
  `2m`-circular pair counts for `S = w+v+z`, `T = w+w` (`q <= 4`,
  `d in {q,2q}`).
- **B** (`252` cases): every scanned short-end remainder case has
  `A-q <= -1`, hence no `s >= 1` satisfies `G >= s+q+k` (`q <= 8`,
  `Gmult <= 6`, `d = q`).
- **C** (`163092` checks): E-ID-BAND holds for `E_s` at remainder instances
  (`q <= 7`, `Gmult <= 5`).
- **D** (`118` instances, `16824` primitive non-orbit word tests, `0` zeros):
  no common E-system zero in the scanned short-end remainder.
- **E** (`30220` checks): MID-ID formula equals `E_s` in `7384/7384`
  non-remainder transfer cases and differs in `17678/22836` short-end
  remainder middle-block evaluations (with `5158` accidental equalities);
  E-ID-BAND holds in all checked cases.
- **F** (`134952` checks): front-range E-ID-BAND holds in remainder while
  transfer is unavailable.

Default `OK` `363522` checks in about `0.2` s, `6/6` semantic mutations
detected, `~11` MB peak. `python3 docs/research/verify_506_m2_gap_map.py`
prints `OK` and `python3 scripts/check-research-docs.py` passes.

## 8. Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3
(`X9'` on the near-full band `R1`, gap-map E16): attack the E-FORCE
short-end remainder (the remainder where LIMIT-REDUCTION is unreachable,
`A = G-k in [1,q-1]`, `q ∤ k`). Deliver the sharpest correct partial result
(proved subcase / reduced equivalent condition / precise obstruction),
explicit about what remains open. Do not claim O3/E16 closure.

**Result.** (1) PROVED (arithmetic, restating audited REMAINDER-UNREACHABLE at
the transfer-condition level): the short-end remainder is exactly
`A = G-k in [1,q-1]`, `q ∤ (rho-A)`, and on it `G >= s+q+k` fails for every
`s >= 1`, so no `L_s` limit-form transfer is available anywhere in the
E-system range. (2) PROVED by audited import + COMPUTED exact: E-ID-BAND
remains a valid instance identity in the remainder (`163092` checks).
(3) COMPUTED exact obstruction: the G-free MID-ID/L_s formula differs from the
actual instance `E_s` in `17678/22836` checked remainder middle-block
evaluations (while matching in all `7384` checked transfer-holding
non-remainder evaluations). (4) COMPUTED exact scan: no primitive non-orbit
common zero in `118` remainder instances / `16824` word tests (`q <= 8`,
`d = q`, pinned range).

**Epistemic class.** PROVED: the remainder characterization and the
no-transfer obstruction (Sec. 2). PROVED-by-import/COMPUTED exact: E-ID-BAND
instance validity on the scan. COMPUTED exact: the L_s-vs-E_s mismatch counts
and the no-zero scan. OPEN: E-FORCE on the short-end remainder; O3; E16;
middle window; `c = 3`. No Lean, no general lower bound, no milestone
completion.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; `c = 2` normal form;
`d = q` for the computational scan; binary alphabet; primitive/non-orbit as
stated; audited imports used only at their audited scope (R-O3S0, R-O3LZ,
R-O3F, R-O3L, R-O3DF, R-O3PD, R-O3KU, R-O3MI, R-O3FP, R-O3MH and earlier
repairs in force).

**Evidence.** Secs. 2-6 and
[verify_506_x10_o3_force_shortend.py](verify_506_x10_o3_force_shortend.py):
`A=34888`, `B=252` (all transfer-fail), `C=163092`, `D=118/0/16824`,
`E=30220` (`7384` transfer-ok matches, `17678` remainder diffs, `5158`
remainder equalities), `F=134952`, total `363522`, `6/6` mutations, `~11` MB
peak. Plus the audited statements listed in Sec. 1.

**Failed approaches.** None retried. Recorded as unavailable here: any
LIMIT-REDUCTION / limit-form (`L_s`) route on the short-end remainder (fails
for every `s` by Proposition SHORT-END-NO-TRANSFER); the refuted routes of the
chain (LIMIT-FORCE(1), unrestricted periodicity, rotation closure at `q = 6`,
`q-1` route, reversal identity, `Phi = 0` sharpening).

**Recommended next packet.** (i) An independent audit of this note and
verifier (unaudited). (ii) A direct-instance E-FORCE argument for the
remainder that uses E-ID-BAND/MID-ID at the instance (not L_s transfer), for
example by isolating a forced nonzero `E_s` in the middle block using the
small-`A` structure (`A = G-k in [1,q-1]`) together with the proved
front/middle identities; or an exact obstruction showing which additional
identity would suffice. (iii) Only after a remainder argument: revisit the
middle window / `c = 3` as separate open problems.

**Branch and commit.** `research/506-s51-o3force-20261224`, based on
`origin/optimal-noisy`; this note and its verifier are committed there
(signed commit, `Co-authored-by` per AGENTS.md).
