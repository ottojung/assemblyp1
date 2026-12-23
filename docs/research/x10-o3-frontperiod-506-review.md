# Independent audit: x10-o3-frontperiod-506 (O3 `c = 2` at `d = q`: `S0 <= k`, and the exact lag data)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3FP-1 and
R-O3FP-2.** The audited target is [x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md)
and [verify_506_x10_o3_frontperiod.py](verify_506_x10_o3_frontperiod.py) on
branch `research/506-s50-o3frontperiod-20261223` at
`99dd639bc8cbb3dcc34227309b1f9a811652a85e`. This audit was carried on
`research/506-s50-o3frontperiodaudit-20261223`, based on the target branch
with `origin/optimal-noisy` merged in (already an ancestor of the target
tip). I did not write the target; I checked it from scratch. The scope lock
is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md): #506
milestone 2, exactly `eps = 1/20`, open leaf O3 (`X9'` on `R1`, gap-map
`E16`).

Commands run (all in the audit worktree):

- `python3 docs/research/verify_506_x10_o3_frontperiod.py` -> `OK
  x10-o3-frontperiod default 78982 {...} 2.2s 11.5MB`;
- `python3 docs/research/verify_506_x10_o3_frontperiod.py --mutate` -> `OK
  x10-o3-frontperiod mutate 7/7 ...`;
- `python3 docs/research/verify_506_x10_o3_frontperiod_audit.py` (written for
  this audit) -> `OK x10-o3-frontperiod audit 60480 checks 5.9s 11.6MB`.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The `k`-uniform lag bound after the front (or the sharpest partial result) is correctly proved, and the exact data `S0 = k-q+2` at `q = 12`, `rho = 2` is not presented as a theorem | **PASS with repair R-O3FP-1** (Theorem MID-LAG re-derived; the `W` display is stated on the wrong polynomial) |
| 2 | No `c = 2` closure claimed, no `c = 3` started, no refuted claim retried (`LIMIT-FORCE(1)`, unrestricted periodicity at `q = 8`, rotation at `q = 6`, the `q-1` route) | **PASS** |
| 3 | `O3`/`E16` remains OPEN, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 4 | Packet verifier pinned and non-vacuous, plus a small independent audit verifier | **PASS with repair R-O3FP-2** (the primitive-word count `4092` is wrong; it is `4020`) |

AUDIT-STATUS: <<Independent audit `o3frontperiodaudit-20261223` (2026-12-23), [x10-o3-frontperiod-506-review.md](x10-o3-frontperiod-506-review.md) (audit verifier [verify_506_x10_o3_frontperiod_audit.py](verify_506_x10_o3_frontperiod_audit.py), no code reuse, stdlib only, definitional pair-histogram engine, `OK` `60480` checks `5.9` s `11.6` MB): item 1 **PASS with repair** R-O3FP-1 (Theorem MID-LAG re-derived line by line from FRONT-ZERO, TAIL-SUPPORT, TAIL-POLY, ID-CUT and CUT-A-KERNEL at their audited scopes -- `T_k = T_s0 = L_s0 = -cut_k != 0` at a primitive union word -- and reproduced definitionally at `q = 12` on all `96` union words and exhaustively for `q <= 7`; the `W` display is stated on `P = w[:G]` instead of the `q`-periodic `p` and is repaired; Corollary MID-COVER-LAG re-derived from MID-LAG and the audited LIMIT-REDUCTION, with `E-FORCE` checked definitionally at the strict instance `(5,5,31,31,12,1)` where MID-COVER-S0 does not apply); item 2 **PASS** (no `c = 2` closure -- the middle window stays OPEN -- `c = 3` NOT STARTED, and `LIMIT-FORCE(1)`, unrestricted periodicity at `q = 8`, rotation closure at `q = 6` and the `q-1` route are recorded and unused; `EFORCE-ROTCLS` is applied only as the audited implication from the proved `E-FORCE`); item 3 **PASS** (`O3` and `E16` stay **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no Lean, axiom, `sorry` or `admit`; the branch changes only two research documents, one gap-map NOTE and one stdlib verifier); item 4 **PASS with repair** R-O3FP-2 (packet verifier rerun default `OK 78982` in `2.2` s `11.5` MB and `--mutate 7/7`; every block value is pinned in `PINS`, every failure is fatal through `check`/`main`, the argument test is exact membership and the checks are non-vacuous; `17` further mutations on copies: `10` caught, the `7` survivors being `5` check removals, `2` weaker true checks (`ck >= 0`, the `S0` cap `k-1`) and one valid `G`-shift; the primitive-word count `4092` in the note's block E description is wrong, it is `4020`, and is not pinned by the packet verifier -- corrected in the note and pinned in the audit verifier). `O3` stays **OPEN**, `E16` stays **OPEN**.>>

## 1. Item 1: Theorem MID-LAG re-derived

**Statement audited.** For `q >= 2`, `rho in [0,q)`, `k >= 2q+1`, `q ∤ k`:
`S0(q,rho,k) <= k`, where `S0` is the least `S` such that no primitive binary
`q`-periodic `p` has `L_s(p) = 0` for every `1 <= s <= S`, and `L_s` is the
`(G,d)`-free limit form of the `d = q` instance (`M-IND`, `L-IND`).

**The proof, re-derived.** Assume `p` primitive with `L_s(p) = 0` for
`1 <= s <= k`.

1. `k >= 2q+1` gives `k-q-1 >= q`, so the front range `1 <= s <= k-q-1`
   contains the full period `{1,...,q}`. Theorem FRONT-ZERO
   ([x10-o3-kuniform-506.md](x10-o3-kuniform-506.md) Sec. 3.2, audited
   R-O3KU) then gives `hat p` supported in `H_1 u H_2`, `H_i = locus(g_i)`.
   I re-derived FRONT-ZERO: `V = M_front W` has `hat V_j = M_j |hat p(j)|^2`
   with `M_j = (omega^k-1)(1-omega^(rho-k))`, which vanishes exactly on
   `H_1 u H_2`, and `|hat p(j)|^2 >= 0`.
2. Lemma TAIL-SUPPORT (same note, Sec. 4) gives that `T_s := [x^s]M_tail W`
   is supported on `H_2`, hence `g_2`-periodic. Re-derived:
   `hat T_j = M^tail_j |hat p(j)|^2` and `M^tail = x^(rho-k)(x^k-1)^2`
   vanishes on `H_1`, so the support lies in `H_2 \ H_1` up to zeros of
   `hat p`.
3. `s0 := k + ((rho-k) mod q) >= k` satisfies `s0 = rho (mod q)` and
   `s0 = k (mod g_2)`; indeed `g_2 | q` and `g_2 | k-rho`, so both `k` and
   `s0` are `rho` modulo `g_2`. Hence `T_k = T_s0`.
4. Theorem TAIL-POLY (audited `LIMIT-FORM`, `s >= k`) gives `T_s = L_s` at
   `s = k` and at `s = s0`; Theorem ID-CUT (audited R-O3PD) gives
   `L_s0 = -cut_k`; Lemma CUT-A-KERNEL (audited) gives `cut_k != 0` for
   primitive `p` with `q ∤ k`. (Elementarily: `cut_k = 0` forces
   `p_c = p_{c+k}` for all `c`, so `minperiod(p) | gcd(q,k)`, and primitivity
   forces `q | k`.)
5. So `L_k = T_k = T_s0 = L_s0 = -cut_k != 0`, contradicting `L_k = 0`. `[]`

Every import is used at its audited scope: FRONT-ZERO needs `k >= 2q+1`
(holds), TAIL-SUPPORT has no `k` condition, TAIL-POLY and ID-CUT need
`s >= k` (both `k` and `s0` are `>= k`), ID-CUT needs `s = rho (mod q)`
(`s0` is), CUT-A-KERNEL needs primitivity and `q ∤ k` (both assumed). No
`LIMIT-Z`, no refuted route and no new axiom is used. The conclusion
`S0 <= k` follows because `S0` is monotone in `S`: no primitive word vanishes
on `1..k`.

**Corollary FRONT-LAG** (`lag := first nonzero - (k-q) <= q`) is a
restatement of MID-LAG and is correctly labelled as such. The bound is
`k`-uniform in the sense that `C = q` does not depend on `k`; it is not a
bound `S0 <= B(q)` depending on `q` alone, which the merged Theorem
NO-UNIFORM refutes (`S0(12,2,54) = 44 > 2q = 24`, reproduced), so there is
no conflict: `S0 <= k` grows with `k`.

**Corollary MID-COVER-LAG** is re-derived: `S0 <= k` and `2k <= G-q` give
`LIMIT-FORCE(q,rho,k,k)` and `G >= S0+q+k`; `k <= L-q-1` gives
`S0 <= L-q-1`; the audited `d`-free LIMIT-REDUCTION gives `E-FORCE`, and
`EFORCE-ROTCLS` gives `ROT-CLS-(1)` (its side condition `L-q-1 >= 1` is
automatic since `L > 5(G+q)/6 >= 5q`). I checked `E-FORCE` definitionally at
the strict instance `(q,d,G,L,k,rho) = (5,5,31,31,12,1)` (all `30`
primitive words have a nonzero `E_s`, `s <= L-q-1 = 25`), where
`s0 = 16 > 14 = G-q-k`, so Theorem MID-COVER-S0 does not apply -- the claimed
strict gain is real.

**Data versus theorem.** The value `S0(12,2,k) = k-q+2` at `k = 30,42,54`
(`20,32,44`) is labelled COMPUTED exact in the header, the verdict table
(row 7), Sec. 3.1 ("data, not a theorem") and Sec. 4 ("is not used as one").
The observed pattern `lag max = g_2-2` is likewise labelled an observed
regularity and no constant lag bound is claimed. I independently recomputed
the exact `S0` by full definitional enumeration of all `4020` primitive words
at each `k`: the values are exactly `20, 32, 44`, the union census is `24`
per `k`, and `L_(k-q) = 0` in every union case. The `q = 20` family
(`p_1 + p_2`, `4`- and `10`-periodic, disjoint) has `120` primitive words,
`8` pairs, worst lag `8 = g_2-2` at `(rho,k) = (14,44)` and
`p = 00110011001001100110`, first nonzero `s = 32`, and
`T_k = T_s0 = -cut_k = -4`; a bound `lag <= g_2-3` fails there.

**Remark MID-START** (`L_(k-q) = 0` at a primitive union word) is correct;
its proof implicitly takes `G = k+k''` (then `G-k = k''` exactly and both
limit forms are in range), and `p' = rot(rev p)` has `-` the Fourier support
of `p`, which is preserved because `H_1`, `H_2` are closed under negation.
I checked the reflection equality, both limit forms and the support
preservation definitionally at one instance (`q = 5`, `rho = 2`, `k = 11`,
`k'' = 16`, `G = 27`).

**Repair R-O3FP-1.** The display in Sec. 1 read
`W(x) := P(x)P(x^-1) mod (x^q-1)` although `P = w[:G]` is defined two lines
above as a length-`G` word; with that `P` the parenthetical
`W_s = sum_c p_c p_{c+s}` is false (e.g. `q = 2`, `p = 11`, `G = 3` gives
`W = (5,4)` against `(2,2)`). The audited forms, the verifier and the proof
all use the `q`-periodic word. Corrected to
`W(x) := p(x)p(x^-1) mod (x^q-1)`. No theorem or count changes.

## 2. Item 2: no closure, no `c = 3`, no retried claim

- **No `c = 2` closure.** The note keeps the middle window
  `(G-2q+1)/2 < k < (G+2q-1)/2` at `d = q` OPEN (verdict row 11), as well as
  `E-FORCE` for `rho != 0` in general and `ROT-CLS-(1)` for `h >= 2d`
  (row 12), and says "`c = 2` not closed here" in the header and ledger. The
  new statements are a partial `S0` bound and a larger covered sub-range,
  not a closure.
- **No `c = 3`.** Verdict row 13 and the ledger: NOT STARTED. Nothing in
  the note or verifier concerns `c = 3`.
- **No retried claim.** I checked each recorded failure:
  - `LIMIT-FORCE(1)` (false, R-O3RZ-1): not used; MID-LAG uses
    `LIMIT-FORCE(q,rho,k,k)` only through the definition of `S0`.
  - unrestricted periodicity (refuted at `q = 8`, R-O3FS-5): only the
    restricted PERIOD (`s >= k`) is used, and only in the remark;
  - rotation closure at `q = 6`: the note applies `EFORCE-ROTCLS`, the
    audited implication `E-FORCE => ROT-CLS-(1)`, after proving `E-FORCE`;
    it does not assert the unconditional `ROT-CLS-(1)` that was refuted;
  - the `q-1` route (`NONORBIT-S0` refuted at `q = 12`): not used; the note
    even records that `S0 <= q-1` is false;
  - plain reversal and the set equality `Z_L(k) = Z_L(G-k)`: only the
    audited REFL bijection is used, and only in the remark;
  - `LIMIT-Z` is not assumed by any proof here.

## 3. Item 3: labels, noise rate, axioms

`O3` and `E16` stay **OPEN** in the verdict table, the ledger and the
gap-map NOTE, which upgrades no label; no leaf is upgraded and milestone 2
is not claimed complete. The scope is exactly `eps = 1/20` (header, ledger,
scope lock); no other noise rate appears. The branch changes only
`docs/research/m2-gap-map-506.md` (a NOTE), the note and one standard-library
Python verifier -- no Lean file -- and neither the note nor the verifier
contains a new `axiom`, `sorry` or `admit`.

## 4. Item 4: the verifiers

### 4.1 Packet verifier rerun

Default `OK 78982` checks in `2.2` s, `11.5` MB peak, `--mutate 7/7` -- far
below `1.5` GB and `20` minutes. Every block value is compared with `PINS`
(`A_naive`, `A_band`, `B_front`, `B_tail`, `C_words`, `C_pairs`, `D_maxlag`,
`D_minlag`, `E_S0`, `F_words`, `F_pairs`, `F_worst`, `H_cover`); a failure
raises `CheckError`, which `main` does not catch, so the exit status is
nonzero; all decisions are exact integer equalities; the argument test is
`"--mutate" in argv` (exact membership, no substring test); and the `--mutate`
path returns `1` when a mutation survives. The checks are non-vacuous: block
`C` runs the theorem on the `96` genuine primitive union words at `q = 12`
(the least `q` with any, per the chain census), block `E` enumerates all
`4020` primitive words with a cap that raises on a survivor, and block `F`
attains its pinned worst lag at `q = 20`.

### 4.2 Mutations of the packet verifier (on copies)

`17` further mutations, `10` caught: `D_maxlag` pin `4 -> 5`, `E_S0` pin
`44 -> 45`, `C` `T_s0` sign flipped, `C` tail period with `g_1` instead of
`g_2`, `C` primitivity filter dropped, `F` worst lag not updated, `H`
condition `<=` to `<`, `A` naive engine off by one, `B` front range widened
by one, `F` gcd-pair filter dropped. The `7` survivors are all check
removals or weakenings (`ck > 0` to `>= 0`, `S0` cap `k` to `k-1`, the
`T_s0` check removed, the `E_S0` pin check removed, the survivor at the cap
masked, the `H` subset check removed) or a valid `G`-shift (`least_G` plus
one period, which is legitimate by `G`-independence), i.e. the same pattern
as the rest of the chain: value-changing pins are caught, only removals or
weakenings survive.

### 4.3 Repair R-O3FP-2 (the primitive-word count)

The note's block-`E` description said "full enumeration of the `4092`
primitive words". The exact count of primitive `12`-periodic binary words is
`4020 = 4096 - 64 - 16 + 4` (`-` the words of period dividing `6`, `-` those
of period dividing `4`, `+` those of period dividing `2`), which is what
`exact_S0` actually enumerates. The packet verifier counts them (`seen`) but
does not pin the count, so the error was invisible to it. Corrected to
`4020` in the note; the independent audit verifier pins `4020` for each of
the three `k`.

### 4.4 Independent audit verifier

[verify_506_x10_o3_frontperiod_audit.py](verify_506_x10_o3_frontperiod_audit.py)
is written from scratch for this audit (no code shared with the packet
verifier; standard library only; exact integers; no randomness; no floating
point in any decision; `OK 60480` checks in `5.9` s and `11.6` MB, far below
`20` min and `1.5` GB). Its engine is the definitional two-arc `E_s` built
from `S = w+v+z`, `T = w+w` and pair-histogram circular `#11` counts,
cross-checked against a per-lag membership count and a direct double loop.
It independently checks:

- AU1: the two engines against the direct circular `#11` double loop;
- AU2: the front and tail polynomial forms against the definitional `E_s`
  at `q <= 5`, every word, every `rho`, `k in [q+2, 2q+2]`;
- AU3: Theorem MID-LAG exhaustively at `q <= 7` (every `rho`, every
  `k in [2q+1, 3q]` with `q ∤ k`, every primitive word): no counterexample;
  the non-orbit primitive union census is `0`, but `g_2 = q` pairs do have
  primitive union words, so the scan is not vacuous;
- AU4: the exact `S0(12,2,k)` by full definitional enumeration of the
  `4020` primitive words at `k = 30, 42, 54` (the union filter is the
  definitional first period itself, not the polynomial `V`), giving
  `20, 32, 44`, with `24` union words per `k`, `L_(k-q) = 0`, and a
  survivor at the cap treated as a failure;
- AU5: the `q = 12` lag table: `24` words per survivor pair, min lag `1`,
  max lag `g_2-2` (`2,4,4,2`), `96` words in total, and `0` words at the
  three pinned zero pairs;
- AU6: the `q = 20` family (`120` words, `8` pairs, worst lag `8`), with
  the witness word, `cut_k = 4`, `T_k = T_s0 = -cut_k`, and the failure of
  `lag <= g_2-3`;
- AU7: the cover counts `8803/2300/1078/1078/6503`, the inclusion
  `s0 <= G-q-k => 2k <= G-q`, the `1222` strict instances (each with
  `delta > 0` and `2k <= G-q < 2k+delta`), and admissibility;
- AU8: the `W`-ambiguity witness `(5,2,3,1)` (`L_1 = -2` vs `-1` at equal
  `W = (2,1,0,0,1)`) and the middle failure of ID-CUT at `(2,1,3,1)`
  (`L_1 = 0` against `-cut_k = -2`);
- AU9: the audited limit identities at small `q`: PERIOD, TAIL-POLY,
  ID-CUT and TAIL-SUPPORT;
- AU10: sharpness witnesses: `g_2` (not `g_1`) is needed for the tail
  period, the front form fails one step past its range, CUT-A-KERNEL needs
  primitivity, and the theorem is non-vacuous at `q = 12`;
- AU11: the MID-START reflection step with `G = k+k''` and the support
  preservation;
- AU12: `E-FORCE` definitionally at the strict MID-COVER-LAG instance
  `(5,5,31,31,12,1)` where MID-COVER-S0 does not apply.

## 5. Repairs made

- **R-O3FP-1 (2026-12-23, expository, [x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) Sec. 1).**
  The `W` display is stated on the `q`-periodic word `p`, not on the
  length-`G` prefix `P = w[:G]`; with `P` the parenthetical `W_s` identity is
  false. No theorem or count changes.
- **R-O3FP-2 (2026-12-23, verification, [x10-o3-frontperiod-506.md](x10-o3-frontperiod-506.md) Sec. 5 block E).**
  "`4092` primitive words" is corrected to `4020`; the packet verifier does
  not pin the count and the audit verifier pins it.

## 6. Residual risk and what is not claimed

The main remaining judgement is the word "sharpest": Theorem MID-LAG
(`S0 <= k`) is the strongest `S0` bound proved so far, but no optimality is
claimed and the data only suggests `S0 <= k-q+g_2-2`. A constant lag bound,
a middle-range identity, `E-FORCE` for `rho != 0` in general and
`ROT-CLS-(1)` for `h >= 2d` stay OPEN; the middle window is untouched. The
packet verifier does not pin the primitive-word count, the `S0` cap or the
`H` subset implication (all checked by the audit verifier except the cap);
its remaining checks are exact. No `c = 2` closure, no `c = 3`, no leaf
upgrade and no milestone completion is claimed.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3FP-1, R-O3FP-2 (the `W` display is stated on the `q`-periodic word; the primitive-word count is corrected from `4092` to `4020`; Theorem MID-LAG, Corollary MID-COVER-LAG and the exact lag data at `q = 12` and `q = 20` are independently reproduced; O3/E16 remain OPEN).**
