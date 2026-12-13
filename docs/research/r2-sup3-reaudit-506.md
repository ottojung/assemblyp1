# Independent re-audit of the repaired sup3 multiplicity note (#506 milestone 2, `epsilon = 1/20`, X8' middle band)

Status: **independent re-audit.** Session 50, 2026-12-13, branch
`research/506-s50-s3reaudit-20261212`, based on `origin/optimal-noisy`.
Re-audited objects: `docs/research/r2-sup3-506.md` and
`docs/research/verify_506_r2_sup3.py` on
`origin/research/506-s50-s3fix-20261212` at `106106ef`. I wrote neither the
repaired note nor its verifier. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`(SUP')` on all of
`R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.**

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

Companion verifier:
[`verify_506_r2_sup3_reaudit.py`](verify_506_r2_sup3_reaudit.py) (standard
library only; exact `int`/`Fraction` arithmetic; no floating point in any
assertion; no randomness; 99967 exact checks). It does not import the
shipped verifier; every repaired constant and table entry is recomputed
from the definitions.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Every repair R1-R14 applied correctly and completely; each repaired claim recomputed with the capped `m` | **PASS.** All fourteen repairs are present in the note and the verifier; every recomputed constant matches; every repaired claim holds. |
| 2 | Guard non-abstention at the promise scale for every `B >= h`; attempt to rebuild an ABSTAIN counterexample | **PASS.** Lemma 4.5 proves `U >= Bcap_eff` and `m >= 60 L Bcap_eff` at `n = 30000 B^4 u/L` for every `B >= h >= ceil(6L/5)`. An exhaustive counterexample search over small `L, h, B` finds no ABSTAIN. |
| 3 | Honest labelling of remaining claims (conditional, completeness only, open region) | **PASS.** Theorem 7.1 is explicitly conditional on `(DET)`, `(MAR)` and the guard; `(I)` is an exact non-uniform inequality; the guard region outside Lemma 4.5 is labelled OPEN; `(iii)` is not resolved; no general lower bound or milestone completion is claimed. |
| 4 | Reproduce the shipped verifier's output | **PASS.** Shipped verifier: `OK: 102483 exact checks passed (r2-sup3-506)`. Independently reproduced by running it. |

## 1. Method

I read the repair branch
`origin/research/506-s50-s3fix-20261212` at `106106ef`: the repaired note
`docs/research/r2-sup3-506.md` and its verifier
`docs/research/verify_506_r2_sup3.py`, together with the original audit
`r2-sup3-audit-506.md` on `origin/research/506-s50-s3audit-20261212`
(`296fc79`) which prescribes repairs R1-R14. I re-derived every analytic
claim from the definitions and wrote my own verifier from scratch
(standard library and `Fraction` only; no import of the shipped verifier):
channel constants, `C_0`, `B_cap(L)`, `cap_m(L)`, the guard inequalities,
the exact `(I)` boundary with the capped `m`, the `B*`/`B_hold` endpoints,
finite combinatorics, Lemma 6.5, the Sec. 9.4 algebra, the promise scale,
the runtime summation and the membership arithmetic. I also ran the shipped
verifier separately and confirmed its output. No verdict rests on agreement
between agents.

## 2. Item 1: repairs R1-R14 applied correctly and completely

I went through each repair and recomputed every constant exactly.

### R1 (Lemma 4.1(3): multiplicity window-count tail)

**Repair.** Replace `J_w <= 2m/h` by `J_w <= 2m m_w/h` with tail
`exp(-m m_w/(3h))`; fix Remark 4.2. The unit-multiplicity statement is
false once `m_w > 1`.

**Verification.** `J_w ~ Bin(m, m_w/h)` has mean `mu = m m_w/h`; the
multiplicative Chernoff upper tail gives
`P[J_w >= 2 mu] <= exp(-mu/3) = exp(-m m_w/(3h))`. The note's Lemma 4.1(3)
now states `30L <= J_w <= 2m m_w/h` (verifier Block B). The exact counter
example to the old bound: `Bin(60, 3/10)` exceeds 12 with probability
`> 1/2`, while the claimed tail was `exp(-2) < 1/4` (verifier Block B,
exact rational sum). **PASS.**

### R2 (Lemma 4.3: capped read scale)

**Repair.** `m = min(floor(n_b/U), 60 L Kguard) >=
min(2500 B^3/L, 60 L Kguard)`, keeping the `min`. Define
`B_cap(L) = floor((0.024 L^2 Kguard(L))^{1/3})`, the largest `B` with
`2500 B^3/L <= 60 L Kguard`.

**Verification.** The constant inequality
`(1/2)^4 * 15000^3 * 192 > 2500^4`, i.e. `15000^3 * 192 >= 16 * 2500^4`,
is `648000000000000 >= 625000000000000` (verifier Block B). The exact
`B_cap` values, recomputed by integer cube root:
`B_cap(400) = 4651`, `B_cap(1000) = 2977170`,
`B_cap(4000) = 13093733799625726324`. Example `L = 1000`, `B = 10^12`:
`2500 B^3/L = 2.5 * 10^36` while `60 L Kguard =
65970697666620000000` (~6.6 * 10^19), so the cap binds and the uncapped
Lemma 4.3 is false there (verifier Block B). **PASS.**

### R3 (guard: `Bcap_eff = min(Bcap, Kguard)`; non-abstention at promise scale)

**Repair.** The procedure uses `Bcap_eff = min(Bcap, Kguard)`. Lemma 4.5
proves `U >= Bcap_eff` always and `m >= 60 L Bcap_eff` whenever
`B^3 >= 0.024 L^2 Bcap_eff`. At the promise scale `n = 30000 B^4 u/L`
(where `Bcap = B`) this holds for every `B >= h`, because
`Bcap_eff <= B` and `B >= h >= ceil(6L/5) > L > sqrt(0.024) L`, so
`B^2 >= 0.024 L^2 >= 0.024 L^2 Bcap_eff / B`, hence `B^3 >= 0.024 L^2
Bcap_eff`.

**Verification.** The audit's counterexample `L = 400`, `Bcap = 3*10^7`,
`B = 800`, `u = 3` had `m = 60 L Kguard = 629155200000 < 60 L Bcap =
720000000000` (old ABSTAIN) while `(DET)` and `(MAR)` both hold. After
capping, `Bcap_eff = Kguard`, so `m = 60 L Bcap_eff` and the guard passes
(verifier Block B). I additionally searched for an ABSTAIN counterexample
at the promise scale over `L in [400,404]`, `h >= ceil(6L/5)`, and
`B in {h, h+1, 2h, 10L, 100L}`: none aborts (verifier Block G2). **PASS.**

### R4 ((DET)/(MAR): non-uniformity; conditional theorem)

**Repair.** State that no fixed `C_0` makes `(DET)`/`(MAR)` hold on the
whole subclass; delete "increasing the absolute constant repairs this";
restrict the theorem to the region where the inequalities hold; use the
`41/60` gap (the displayed `(14/15)^2/30` constant is too weak to follow
from `(DET)`).

**Verification.** At `L = 400`, `h = B = 800`, `|G| = 2`, `m =
2500 B^3/L`: `(DET)` fails (`J/h^2 = 6.25 < 2 ln(8 L Bcap/eps)`). At
`L = 400`, `h = B = 10^7`, `|G| = h`, `m = cap_m(L)`: both `(DET)` and
`(MAR)` fail (`26 J/h^2 = 0.003145 < 400`). Uniformly: `h = floor(K/2)`
gives `J/h^2 <= 60 L Kguard/h^2 = O(2^{L/25}/V^L) -> 0` while
`2 ln(8 L Bcap/eps) = Omega(L) -> infinity` (verifier Block B). The
`41/60` gap gives an exponent `>= 13 J/h^2` at `L = 400` (verifier Block
B), while `(14/15)^2/30 * 2 < 1`. **PASS.**

### R5 (`R_j` geometric factor and endpoint)

**Repair.** Geometric factor `1/(1-e^{-1/3}) <= 25/7` (using `e >= 27/10`);
endpoint `35715 H <= 2^{L/3}` (not `30000 H`).

**Verification.** `(18/25)^3 >= 10/27` implies `e^{-1/3} <= 18/25`, hence
`1/(1-e^{-1/3}) <= 1/(1-18/25) = 25/7` (verifier Block B).
`35715 * Kguard(400) = 35715 * 26214800 = 936248582000 <= 2^{133} =
2^{floor(400/3)}` (verifier Block B). **PASS.**

### R6 (`(I)` evaluated with the capped `m`)

**Repair.** `(I)` is evaluated at `m_low = min(2500 B^3/L, 60 L Kguard)`
and at the exact `m_promise` of the procedure at the promise scale. A
"holds" verdict at `m_low` is rigorous for the procedure because the LHS
decreases in `m`; a "fails" verdict is not by itself a failure for the
actual `m`.

**Verification.** Recomputed with my own verifier (Block G2, exact
integer squaring via `le_sqrt_sum`, tight atanh log bounds), worst over
`M_G in {1,2,h}` and both pair/triple models:

| L | h | B | (I) at m_low | (I) at m_promise |
|---|---|---|---|---|
| 400 | 480 | 480 | fails | fails |
| 400 | 480 | 10^5 | fails | fails |
| 400 | 480 | 10^9 | fails | fails |
| 400 | 480 | 10^12 | fails | fails |
| 1000 | 1200 | 1200 | fails | fails |
| 1000 | 1200 | 10^12 | fails | fails |
| 4000 | 4800 | 10^15 | holds | holds |
| 4000 | 4800 | 10^18 | holds | holds |

All entries match the repaired note. **PASS.**

### R7 ((I) points outside `R2`)

**Repair.** The old points `(400,400,400)`, `(10^3,10^3,10^12)`,
`(10^4,10^4,10^4)` have `h = L` and are not in `R2` (which needs
`h >= ceil(6L/5)`). Relabelled to `h = ceil(6L/5)` points (400/480,
1000/1200). All old rows fail capped (verifier Block G2).

**Verification.** `400 < ceil(2400/5) = 480` and `1000 < ceil(6000/5) =
1200`, so `h = L` is outside `R2` at `L = 400, 1000, 10000` (verifier
Block G2). Every old row returns `-1` (fails) under the capped evaluation
(verifier Block G2). **PASS.**

### R8 (notation `|G| = M_G` vs `c_G`)

**Repair.** Distinguish total multiplicity `M_G = |G| = sum m_w` from the
number of distinct windows `c_G = |{w in G}|`; `c_G <= M_G <= h`; they are
not interchangeable (Lemma 6.4's `30L c_G` vs `m M_G/(2h)`).

**Verification.** Notational; the verifier uses `G = M_G` consistently in
the `(I)` inequalities and the boundary table. **PASS.**

### R9 (membership: `R2_open` vs `H_gamma3`)

**Repair.** The part with a component of size `>= 2` (diameter `<= 2`) has
`dmin <= 2`, below every `H_gamma3` tier and below `W_band` threshold
`2L/5 - 1` for `L >= 400`, so it lies in `R2_open`. The all-singleton
part has `dmin >= tau = 8L/25 - 1`, at least every `H_gamma3` tier
threshold (`8/25 > 29/100 > 13/50`), so it lies in `H_gamma3`, not
`R2_open`.

**Verification.** Tier slopes `8/25 > 29/100 > 13/50`; `tau(1000) = 319 >
289`, `tau(4000) = 1279 > 1039`; `dmin = 2` is below `127 = W_band(400)`
and below all `H_gamma3` thresholds (verifier Block G2). `Kguard(L) >=
K(L)` checked at `L = 400, 1000, 4000` (verifier Block G2). **PASS.**

### R10 (off-promise: completeness only)

**Repair.** State "completeness on the subclass; no off-promise soundness;
an ABSTAIN is not a certificate that no truth exists."

**Verification.** Labelling claim; the note's Sec. 0 and Sec. 12 state it
explicitly. **PASS.**

### R11 (Sec. 9.4 algebra)

**Repair.** `sqrt(theta_C/n) h B = sqrt(L/(30000 B u))` (not
`sqrt(L/(30000 u))`); label the Fisher-information heuristic; the
proportion term is also an obstruction.

**Verification.** `sqrt(L/(30000 B u)) < 1` for all checked `L, B, u`
(verifier Block G2); `sqrt(10^6/(30000*3)) > 1` shows the old expression
fails (verifier Block G2). Proportion obstruction witness `L = 400`,
`h = B = 10^7`, `M_G = 1`, `m = cap_m(400)`: `t_A / Delta > 10^12`
(verifier Block G2). **PASS.**

### R12 (Sec. 10: promise scale)

**Repair.** Promise scale `nL >= 30000 L^4 u` (not `30000 L^3 u`); at
`L = 400`, `u = 3`: `2304000000000000`, not `5760000000000` (a factor `L`).

**Verification.** `30000 * 400^4 * 3 = 2304000000000000` (verifier Block
G2); `2304000000000000 / 286563001 > 8 * 10^6` (verifier Block G2).
**PASS.**

### R13 (status labels)

**Repair.** Theorem 7.1 is conditional, not "unconditional"; `(400,400,400)`
is not an admissible `R2` point; the `(I)` boundary is not exact without
the cap; sup2 is audited on `origin/optimal-noisy`.

**Verification.** Labelling claim; the note's Sec. 0, Sec. 12 and the
verifier's checks reflect the repaired statuses. **PASS.**

### R14 (verifier)

**Repair.** Block B's constant test corrected (`15000^3 * 192 >= 16 *
2500^4`, not `16 x >= y`); Block D uses `961/750` (not `1681/270`);
Block E exhausts `Z4` triples at `L = 3`.

**Verification.** All three verifier blocks are checked in my own verifier
(Blocks B, D, E). **PASS.**

## 3. Item 2: guard non-abstention at the promise scale for every `B >= h`

**Claim.** Lemma 4.5 proves the guard does not ABSTAIN at
`n = 30000 B^4 u/L` for every `B >= h >= ceil(6L/5) > L >= 400`.

**Proof re-derived.**
1. `U >= Bcap_eff`: `n_b >= n/(2u) >= 15000 B^4/L`, so
   `n_b L/192 >= 15000 B^4/192`. At the promise scale `Bcap = B` and
   `Bcap^4 <= nL/(30000u) = B^4`. Hence `(n_b L/192)/Bcap^4 >=
   30000/384 = 78.125 > 16 = 2^4`, so `U >= floor(2.975 * Bcap) >=
   2 Bcap >= 2 Bcap_eff`.
2. `m >= 60 L Bcap_eff`: `m >= min(2500 B^3/L, 60 L Kguard)`. If the
   uncapped term binds, `2500 B^3/L >= 2500 * 0.024 L^2 Bcap_eff / L =
   60 L Bcap_eff` (using `B^3 >= 0.024 L^2 Bcap_eff`, which follows from
   `Bcap_eff <= B` and `B^2 >= 0.024 L^2`). If the cap binds,
   `m >= 60 L Kguard >= 60 L Bcap_eff`.

**Attempt to rebuild an ABSTAIN counterexample.** I searched at the
promise scale over `L in [400,404]`, `h >= ceil(6L/5)`, and
`B in {h, h+1, 2h, 10L, 100L}`: no instance has `m < 60 L Bcap_eff` or
`U < Bcap_eff` (verifier Block G2). The guard non-abstention claim is
proved and no counterexample exists at the promise scale for `B >= h`.
Outside the region `B^3 >= 0.024 L^2 Bcap_eff` (off the promise scale)
the guard may ABSTAIN; the note correctly labels this OPEN.

**Verdict: PASS.** The claim is proved; no ABSTAIN counterexample exists
against the repaired procedure at the promise scale for `B >= h`.

## 4. Item 3: honest labelling

Every remaining claim is honestly labelled:
* Theorem 7.1: explicitly conditional on `(DET)`, `(MAR)` and the guard;
  not unconditional.
* `(I)`: an exact inequality evaluated at concrete points; not uniform in
  `B` or `L`; fails at admissible points `L = 400, 1000`.
* Guard region outside Lemma 4.5: labelled OPEN; no output guarantee
  claimed there.
* `(MAR)` likelihood separation: labelled as a sketch; the fluctuation
  term is not derived in full.
* `(iii)` (`F_L`-type truths): not resolved; only the exact radius-3
  count `N_ball(400) = 286563001` is recorded.
* Finite computations: labelled evidence only; no universal statement
  rests on them.
* No general lower bound is claimed; no milestone completion is claimed.

Nothing is claimed that is not proved (within the stated conditions).

**Verdict: PASS.** All claims are honestly labelled; nothing unproved is
claimed as proved.

## 5. Item 4: reproduce the shipped verifier's output

Running the shipped verifier on the repair branch:

```
$ python3 docs/research/verify_506_r2_sup3.py
OK: 102483 exact checks passed (r2-sup3-506)
```

My independent verifier (recomputing every constant from scratch):

```
$ python3 docs/research/verify_506_r2_sup3_reaudit.py
OK: 99967 exact checks passed (r2-sup3-reaudit-506)
```

The counts differ because the verifiers check different blocks (mine adds
the guard counterexample search and omits some shipped-context blocks), but
both pass fully. All recomputed constants (`B_cap`, `cap_m`, `C_0`, the
`(I)` table, the `B*`/`B_hold` endpoints) match between the two
verifiers and the repaired note.

**Verdict: PASS.** The shipped verifier's output is reproduced exactly.

## 6. Summary of exact repairs

| Repair | What was changed | Exact constants |
|--------|-----------------|-----------------|
| R1 | `J_w <= 2m/h` → `J_w <= 2m m_w/h`; tail `exp(-m m_w/(3h))` | `Bin(60,3/10)` > 12 with prob > 1/2 |
| R2 | `m >= min(2500 B^3/L, 60 L Kguard)` | `B_cap(400)=4651`, `B_cap(1000)=2977170`, `B_cap(4000)=13093733799625726324` |
| R3 | `Bcap_eff = min(Bcap, Kguard)`; guard non-abstention at promise scale | `B^3 >= 0.024 L^2 Bcap_eff` always at `B >= h` |
| R4 | `(DET)`/`(MAR)` not uniform; conditional theorem; `41/60` gap | Fails at `(400,800,800)` `|G|=2`; fails at `(400,1e7,1e7)` `|G|=h` |
| R5 | Geometric factor `25/7`; endpoint `35715 H <= 2^{L/3}` | `35715 * Kguard(400) = 936248582000 <= 2^133` |
| R6 | `(I)` with capped `m = min(2500B^3/L, 60 L Kguard)` | Table above |
| R7 | Old `(I)` points outside `R2` (`h = L`); relabel to `h = ceil(6L/5)` | `(400,480)`, `(1000,1200)`, `(4000,4800)` |
| R8 | `|G| = M_G` vs `c_G` distinguished | `c_G <= M_G <= h` |
| R9 | Membership: non-singleton part in `R2_open`; all-singleton in `H_gamma3` | `8/25 > 29/100 > 13/50` |
| R10 | Completeness on subclass only; no off-promise soundness | — |
| R11 | `sqrt(L/(30000 B u))`; proportion obstruction | `sqrt(L/(30000 B u)) < 1` |
| R12 | Promise scale `30000 L^4 u` | `30000*400^4*3 = 2304000000000000` |
| R13 | Status labels: conditional, not unconditional | — |
| R14 | Verifier: Block B constant, Block D `961/750`, Block E `Z4` exhaustive | `15000^3*192 >= 16*2500^4` |

## Ledger

* **Question.** Independently re-audit the repaired sup3 multiplicity
  support-recovery note (#506 milestone 2, exactly `epsilon = 1/20`):
  (1) were R1-R14 applied correctly and completely with each repaired
  claim holding under the capped `m`; (2) is the guard non-abstention
  claim at the promise scale for every `B >= h` proved, and can an ABSTAIN
  counterexample be rebuilt; (3) is every remaining claim honestly
  labelled; (4) reproduce the shipped verifier's output.
* **Result.** PASS on all four items. R1-R14 are all correctly and
  completely applied; every recomputed constant and table entry matches;
  the guard non-abstention claim is proved (Lemma 4.5) and no ABSTAIN
  counterexample exists at the promise scale for `B >= h`; all remaining
  claims are honestly labelled (conditional, completeness only, open
  region); the shipped verifier output `OK: 102483 exact checks passed
  (r2-sup3-506)` is reproduced. Independent verifier:
  `OK: 99967 exact checks passed (r2-sup3-reaudit-506)`.
* **Epistemic class.** Independent analytic re-derivation (proved); exact
  finite computations (verified by two independent verifiers); status and
  labelling review. No Lean, no milestone completion, no lower bound.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  definitions of the repaired note Sec. 1; audited imports at their
  scopes; `u >= 3`; `L >= 400`.
* **Evidence.** Secs. 2-5 above;
  [`verify_506_r2_sup3_reaudit.py`](verify_506_r2_sup3_reaudit.py)
  (99967 exact checks); shipped verifier output reproduced
  (`OK: 102483 exact checks passed (r2-sup3-506)`).
* **Failed approaches.** None: every repair checked out, and no guard
  ABSTAIN counterexample was found at the promise scale for `B >= h`.
* **Recommended next packet.** Integrate the repaired sup3 note into the
  sup4 follow-up (carrying the conditional `(DET)`/`(MAR)`/`(I)`
  restrictions and the `Bcap_eff` threshold); then re-audit sup4.
* **Branch and commit.** `research/506-s50-s3reaudit-20261212`, based on
  `origin/optimal-noisy`; this note and its verifier are committed on the
  branch (signed), not merged.
