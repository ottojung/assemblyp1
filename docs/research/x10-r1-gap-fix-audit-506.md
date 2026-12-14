# Independent audit of the Lemma GAP repair (x10-r1-gap-fix-506.md, #506 milestone 2)

Audited note: [x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) on branch
`research/506-s50-r1gapfix-20261214` at `ed841bd4` (on top of
`research/506-s50-r1sound-20261214` at `126f11e8` and its audit
`a5969fbf`). The author of this audit wrote none of the audited note.
Audit branch: `research/506-s50-r1gapfixaudit-20261214`, based on
`ed841bd4` with `origin/optimal-noisy` merged in.
Independent checker: [verify_506_x10_r1_gap_fix_audit.py](verify_506_x10_r1_gap_fix_audit.py)
(written from the definitions; shares no code with the branch verifier).

Scope lock honored: exactly `eps = 1/20` symmetric substitution, the
`h = L` slice `B = L` of the primitive circular singleton own-length
L-spectrum fibre class, branching allowed, common read length `L`, no
general lower bound and no milestone completion claimed. `H_SUM` is not
closed by this audit; leaf O3 stays OPEN.

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| Lemma GAP-R (the statement, all three cases) | **PASS** | `gap_J >= (3/5)/b_max` for every competitor, every `b`, every anchor `x` in scope. I re-derived every case from the definitions; the arithmetic is exact in all three cases. |
| "The merged Lemma GAP proof is invalid" | **PASS** | Confirmed: the `/b_J` step needs `pairsum_J <= 6`, which is not established; the average bound `pairsum_J/b_J <= 6` gives only the crude bound. |
| Theorem B-stat (`u = 3`, anchor `9`) | **PASS with repair** | Gap input restored by GAP-R: `(3/5)/b <= (3/5)/b_max <= min_j gap_j`. |
| Lemma BSTAT-X / Theorem ASM-COND (general anchor) | **PASS with repair** | The general-anchor gap step is exactly GAP-R's `x`-uniform statement. |
| Theorem BST-GEN (earlier audit: **FAIL as stated**) | **PASS with repair** | The earlier FAIL was a correct verdict on the proof it examined; with GAP-R the all-`b` tail stands. The earlier FAIL stays in the history below. |
| Theorem PSK* (on its sub-range) | **PASS with repair** | `g = (3/5)/b_max` restored; the upper gap `(10/3)g` uses only `pairsum_J <= 12`, which is valid. |
| Theorem BRANCH-CHI `(P-complete)` | **PASS with repair** | Via BST-GEN; now conditional only on `H_SUM` (the `O(nL)` class-sum computation). |
| `(10/3)g` upper gap in PSK* | **PASS** | Independent re-derivation: `pairsum_J <= 12` is all it uses. |
| Branch verifier census (`verify_506_x10_r1_gap_fix.py`) | **PASS as evidence** | Re-ran: 1,411,179 exact checks pass. It is finite evidence, not a proof for all `L`. |

No item of this packet is FAIL. Two small repairs are applied: an
additive audit remark on the `N_3` identification (Section 6) and a
filename fix in the repair note's table.

## 1. History kept as written

- [x10-r1-sound-audit-506.md](x10-r1-sound-audit-506.md) §2.2, verdict
  **Theorem BST-GEN FAIL as stated**: the imported Lemma GAP's
  derivation turned `pairsum_J/b_J <= 6` into a `-6 y0 d0^2/b_J` term,
  which needs the unproved sum bound `pairsum_J <= 6`. That verdict was
  correct for the proof it examined and is unchanged.
- [x10-r1-psk-fix-audit-506.md](x10-r1-psk-fix-audit-506.md) item 17,
  "Lemma GAP at general anchor `x`", **PASS with repair** (citation
  scope): the bounded note proves Lemma GAP at anchor `9`, and the
  general-anchor version was only an adaptation record. That verdict is
  unchanged; GAP-R now backs the adaptation with a proof.
- [x10-r1-bounded-audit-506.md](x10-r1-bounded-audit-506.md) accepted
  Theorem B-stat with repairs R-B1–R-B8; it did not detect the `/b_J`
  step. The later sound audit did.

This audit is not a re-audit of those notes; it audits the repair and
re-checks only the items that consumed the old Lemma GAP.

## 2. Where the objects are defined

All citations are merged notes on `origin/optimal-noisy`.

| Object | Definition | Source |
|---|---|---|
| `N_pair(d)` | number of ordered `C`-pairs of the truth at directed cyclic distance `d`, `N_pair(d) = #{c in C_S : c+d in C_S}` | [x10-cand3rest-506.md](x10-cand3rest-506.md) §3; [x10-r1-argmax-506.md](x10-r1-argmax-506.md) §2 |
| `sum_d N_pair(d)` | `= |C_S|(|C_S|-1)` (so `= 6` for three `C`'s) | [x10-cand3rest-506.md](x10-cand3rest-506.md) §3 |
| `C_S`, cyclic gaps | `C_S = {0, x, x+a0}`, gaps `(x, a0, c0)`, `c0 = L-x-a0` | [x10-r1-sound-506.md](x10-r1-sound-506.md) §0 |
| `A_x`, partition | `A_x = Z_L \ {0,-x}`, `M = ceil((L-2)/b)` consecutive classes, `b_max <= b`, `b_min >= b_max - 1`, `b_min >= b_max/2` for `b_max >= 2` | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §2 (audited R-B) |
| `P(a)`, `pairsum_J`, `X_J`, `J*`, `b_*` | `P(a) = N_pair(a) + N_pair(x+a)`; `pairsum_J = sum_{a in J} P(a)`; `X_J = S_J/|J|`; `J*` contains `a0`; `b_* = |J*|` | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §2; [x10-r1-sound-506.md](x10-r1-sound-506.md) §2.1 |
| `gap_J` | `E X_{J*} - E X_J = y0 d0^2 (pairsum_{J*}/b_* - pairsum_J/b_J) + d0^3 (N_3(J*)/b_* - N_3(J)/b_J)` | [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §2 |
| `N_3(a)`, `N_3(J)` | anchored triple count; `N_3(g) <= 1`, `= 1` iff `g` is a rotation of `S` | [x10-cand3rest-506.md](x10-cand3rest-506.md) §4.2 Lemma 4.3 |
| `P(a) <= 6`, `N_pair <= 2` | bounded pair-sum corollary | [x10-cand3rest-506.md](x10-cand3rest-506.md) §4.1 Corollary 4.2 |
| constants | `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`, `d0 = 14/15`, `B0 = 2000`, `L1 = 5000` | [x10-r1-sound-506.md](x10-r1-sound-506.md) §0 |

Setting: `h = L = B`, `S in R1 (3C)` primitive `A`-else with three `C`'s,
small gap `x in [1,B0]`, `a0, c0 > B0`, `L > L1` (hence `L > 2x`).

## 3. Hand re-derivation of Lemma GAP-R

**Two exact facts.**

(i) `sum_{d in Z_L} N_pair(d) = 6` (three `C` positions, `3*2` ordered
pairs). Hence for every `T subset Z_L`, writing `S(T) = sum_{t in T} N_pair(t)`,
`S(T) <= 6`, and by inclusion-exclusion of the nonnegative counts
`pairsum_J = S(J) + S(J+x) = S(J u (J+x)) + S(J cap (J+x)) <= 6 + S(J cap (J+x))`.

(ii) `pairsum_{J*} >= P(a0) >= 2`. Since `C_S = {0, x, x+a0}`:
`a0 = (x+a0)-x`, `x = x-0`, `x+a0 = (x+a0)-0` are all directed
`C`-differences, so `N_pair(a0) >= 1` and `N_pair(x+a0) >= 1`. `a0 in A_x`
(`a0 != 0`, and `a0 = -x` would give `c0 = 0`), so `a0 in J*` and
`pairsum_{J*} >= P(a0)`.

Also `N_pair(d) <= 2` for every `d` (Corollary 4.2: `N_pair(t) = 3` would
make `C_S + t = C_S`, a nontrivial period, contradicting primitivity).

**Identification used by the gap formula.** `N_3(a0) = 1` and
`N_3(a) = 0` for `a in A_x \ {a0}`. By Lemma 4.3 this is the claim that
`O = {0, x, x+a}` is a translate of `C_S` iff `a = a0`. The translates of
`C_S` are `C_S`, `C_S - x`, `C_S - x - a0`. `O = C_S` gives `a = a0`.
`O = C_S - x = {-x, 0, a0}` forces (`0 in O`) either `a0 = x` or
`x = L/2` (if `x = a0`) or `x = -x` (if `x` is matched with `-x`);
`O = C_S - x - a0 = {-x-a0, -a0, 0}` forces `c0 = x` or `2x+a0 = L`
(i.e. `c0 = x`). All are excluded in scope because `a0, c0 > B0 >= x`
and `L > L1 = 5000 > 2 B0`. Outside the separation they do occur: the
psk-fix audit records `L = 4`, `C_S = {0,1,2}`, `x = a0 = 1` with a
mirror competitor and `gap_J = 0`; my checker [B] records 730 such
degenerate cases for small `L`. The separation is therefore
load-bearing, and the merged notes rely on it (Section 6).

**Case `b_max <= 2`.** `P(a) <= 6` for every `a in A_x` (Corollary 4.2 at
the three distinct offsets `{0,x,x+a}`), so `pairsum_J/b_J <= 6`. Dropping
`pairsum_{J*}/b_* >= 0` and using `1/b_* >= 1/b_max`,

```
gap_J >= d0^3/b_max - 6 y0 d0^2.
b_max = 1: 98/135 >= 3/5;   b_max = 2: 1078/3375 >= 3/10.
```

The crude bound satisfies `>= (3/5)/b_max` exactly when
`d0^3 - 6 y0 d0^2 b_max >= 3/5`, i.e. `b_max <= 719/294` (so `b_max <= 2`),
and is positive exactly when `b_max <= 9`; this is why the case split
starts at `b_max = 3`.

**Case `b_max = 3`.** `|J| <= 3`, so for `x != 0` the set
`J cap (J+x)` has at most `|J| - 1 <= 2` elements; with `N_pair <= 2`,
`S(J cap (J+x)) <= 4`, so `pairsum_J <= 10`. The balanced partition gives
`b_min >= b_max - 1 = 2`, so `pairsum_J/b_J <= 10/2 = 5`, and
`pairsum_{J*}/b_* >= 2/b_max = 2/3`. Hence

```
gap_J >= y0 d0^2 (2/3 - 5) + d0^3/3 = (d0^3 - 13 y0 d0^2)/3
      = 8428/40500 >= 1/5 = (3/5)/3.
```

**Case `b_max >= 4`.** `pairsum_J = S(J) + S(J+x) <= 12`, and
`b_J >= b_min >= b_max - 1`, so

```
gap_J >= (d0^3 + 2 y0 d0^2)/b_max - 12 y0 d0^2/(b_max - 1).
```

The claim `>= (3/5)/b_max` is equivalent to
`d0^3 + 2 y0 d0^2 - 12 y0 d0^2 b_max/(b_max - 1) >= 3/5`. At `b_max = 4`
the left side is `2842/3375 - 784/3375 = 686/1125 >= 3/5` (the gap bound
is `343/2250 >= 3/20`), and `b_max/(b_max-1) = 1 + 1/(b_max-1)` is
decreasing, so the inequality improves with `b_max`. The relative margin
is smallest exactly at `b_max = 4` (`686/675`); the absolute slack tends
to `0` as `b_max -> infinity` but its ratio to `(3/5)/b_max` grows, so the
finite check up to `20000` plus monotonicity covers every `b_max >= 4`.

**Boundary cases.**

- `b_max = 2`: `b_min` is `1` or `2`; the crude bound does not use
  `b_min`, so both are covered. The `b_max = 3` argument does **not**
  extend: with `|J| <= 2` it gives only `pairsum_J <= 8` and
  `pairsum_J/b_J <= 8`, hence a negative gap bound. The split at `3` is
  necessary, not cosmetic.
- `b_max = 3`: `b_min` is `2` or `3`; the proof uses only `b_min >= 2`.
- `b_max = 4`: `b_min` is `3` or `4`; the proof uses `b_min >= b_max - 1`
  and is tight at `(4,3)`.

The checker [E] realizes `(b_max,b_min) = (2,1),(2,2),(3,2),(3,3),(4,3),(4,4)`
and checks each instance by the case that owns it.

## 4. Are the load-bearing facts proved, for every `b`, `x`, `L`?

| Fact | Proved? | Where | Scope check |
|---|---|---|---|
| `sum N_pair = 6` | yes, count of ordered pairs | cand3rest §3 | any truth with `|C_S| = 3` |
| `P(a) <= 6` | yes | cand3rest §4.1 Corollary 4.2 | any primitive `A`-else truth, any `a` with `{0,x,x+a}` distinct, i.e. `a in A_x` |
| `N_pair(d) <= 2` | yes | same proof | primitivity |
| `N_pair(a0), N_pair(x+a0) >= 1` | yes, `C_S` translates | this note §3(ii) | any anchor |
| `b_min >= b_max - 1`, `b_max <= b` | yes | bounded §2 (audited R-B) | balanced partition |
| `N_3(a) = 1 iff a = a0` on `A_x` | yes (Lemma 4.3 + translate list) | cand3rest §4.2 + this audit §3 | needs `x < a0, c0` and `L > 2x`, both in scope |
| `|J cap (J+x)| <= 2` for `|J| <= 3` | yes, elementary | this audit §3 | `x != 0 mod L` |

Nothing here is census-only: the three case bounds use only these facts
and exact arithmetic, so they hold for every `b`, every anchor
`x in [1,B0]` and every `L > L1`, not just for the checked census.

## 5. Exact arithmetic (my checker [A])

`y0 = 1/60`, `d0 = 14/15`, `d0^2 = 196/225`, `d0^3 = 2744/3375`.
For `b_max = 1..20000`:

- crude: `d0^3 - 6 y0 d0^2 b_max >= 3/5` iff `b_max <= 2`; positive iff
  `b_max <= 9`; values `98/135` (`b_max=1`), `1078/3375` (`b_max=2`).
- `b_max = 3`: `(d0^3 - 13 y0 d0^2)/3 = 8428/40500`, and
  `8428/40500 - 1/5 = 82/10125 > 0`.
- `b_max >= 4`: the pair-mass inequality holds for every checked
  `b_max`; at `b_max = 4` it equals `343/2250`, and
  `343/2250 - 3/20 = 11/4500 > 0`.

The thinnest absolute margin of the whole proof is at `b_max = 4`
(`11/4500`); it is small but positive and exact.

## 6. Independent checker and independent census

[verify_506_x10_r1_gap_fix_audit.py](verify_506_x10_r1_gap_fix_audit.py)
was written from the definitions above and shares no code with
`verify_506_x10_r1_gap_fix.py` (different partition convention: larger
classes last instead of interleaved). It passes 882,695 exact checks:

- [A] arithmetic for `b_max = 1..20000` (Section 5).
- [B0] brute-force `E[F_a]` for `L = 4..8` against the imported mean
  formula `E[F_a] = L y0^3 + 9 y0^2 d0 + y0 d0^2 N_pair(x) + y0 d0^2 P(a) + d0^3 N_3(a)`,
  so the coefficients entering `gap_J` are checked independently.
- [B] 7110 primitive small-`L` three-`C` truths: `sum N_pair = 6`,
  `N_pair <= 2`, `P(a) <= 6`, `N_3 <= 1`, and `N_3(a) = 1 iff a = a0`
  under `x < a0, c0`, `2x < L`; 730 degenerate cases recorded outside
  the separation.
- [C] exhaustive small-`L` GAP-R (`L = 7..22`, every `b` with `M >= 2`,
  every competitor), with the exact gap including both `N_3` terms,
  against `(3/5)/b_max` and against each case bound separately.
- [D] an independent large-`L` census in the actual setting
  (`L in {2029, 4337, 5006, 10009}`, `x in {1,3,13,1999}`,
  `a0 in {2001, 4999}`, `b in {2,3,4,5,7,9,10,17,33,100,999}`), same
  checks. 6551 class-rich instances in total.
- [E] boundary sizes `(2,1),(2,2),(3,2),(3,3),(4,3),(4,4)` all realized.
- [F] 789 instances where some class carries `pairsum_J > 6`, confirming
  that the merged proof's intermediate sum bound is genuinely false.

The census is finite evidence and nothing more; the proof of Section 3
is what covers all `L`.

## 7. Branch verifiers re-run

| Verifier | Result |
|---|---|
| `verify_506_x10_r1_gap_fix.py` | 1,411,179 exact checks pass (544 class-rich instances; 10 instances where the merged proof's `pairsum_J <= 6` fails) |
| `verify_506_m2_gap_map.py` | 631 checks pass |
| `verify_506_x10_r1_sound_audit.py` (older audit) | passes; it still reports its old conclusion, which is about the old proof, not about GAP-R |

## 8. Downstream trace: every merged result that used the old Lemma GAP

Each row states the exact statement the result stands with.

1. **Theorem B-stat** ([x10-r1-bounded-506.md](x10-r1-bounded-506.md)
   §0.1, `u = 3`): *for every `L >= L0(b)`, `n = n0`, `B = L`, anchor
   `9` gratis, every bounded-`GROW(b)` estimator with exact normalized
   class sums and exact in-class refinement outputs the spike lag with
   probability `>= 7/8` on every `R1 (3C)` truth with small gap `9`, at
   gate `2*10^15 b^2`.* It uses `gamma = (3/5)/b <= min_j gap_j`; GAP-R
   gives `gap_j >= (3/5)/b_max >= (3/5)/b`. **Stands** (the other
   machinery was audited in R-B1–R-B8).
2. **Lemma BSTAT-X** ([x10-r1-fast-506.md](x10-r1-fast-506.md) §3.4):
   *general anchor `x in [1,B0]`, `C_s' = 4*10^7 b^2`, `n0'`, success
   `>= 1 - 11/256`, gate `8*10^15 b^2 N*`.* Its gap step is exactly
   GAP-R at general `x`. **Stands.**
3. **Theorem ASM-COND** (fast note): conditional on the exact class-sum
   hypothesis `H_SUM`; it consumes BSTAT-X. **Stands** (still
   conditional on `H_SUM`).
4. **Theorem BST-GEN** ([x10-r1-sound-506.md](x10-r1-sound-506.md) §0.1):
   *for every integer `b >= 1`, `u >= 3`, `x in [1,B0]`, `L > L1`,
   `n0 = ceil(10^7 b^2 L (u + ln L))`, every bounded-`GROW(b)` estimator
   with exact sums and refinement outputs the spike lag with probability
   `>= 1 - 2^-u`, and `n0 <= 2*10^15 b^2 N*(L,L,2^-u)`.* GAP-R is the
   missing input. **Stands** (Section 9).
5. **Theorem PSK\*** ([x10-r1-pass-506.md](x10-r1-pass-506.md) §4.3, on
   its explicit sub-range `L >= 10^8`, `L >= 432000 C_W`,
   `n >= 22224 L b^2`, `p n b_min L >= 216000*10^4`,
   `L >= 2^64 C C_W/b`, `ln(C C_W/b) <= 60`): *no HT thinning sketch is
   `(P-complete)` on `R1` at `(B,u) = (L,3)` with `N_A <= C N*`; in the
   sub-range `n >= b L^2/(11354204160000 C_W) - b L/52565760`.* Its
   margin is `g = (3/5)/b_max` (GAP-R) and its upper gap is
   `(10/3) g`. **Stands on the sub-range.**
6. **Theorem BRANCH-CHI** ([x10-r1-sound-506.md](x10-r1-sound-506.md)
   §0.2): `(P-sound)` unconditional at `C_0 = 2^203`; `(P-complete)`
   for `H_q = {S in R1 (3C) : |S| = L}`, every `B >= |S|`,
   `n >= N_q = c_q N*(B,L,2^-u)`, `c_q = max{2^203, 2*10^15 b^2}`.
   With BST-GEN restored, `(P-complete)` is again **conditional only on
   `H_SUM`** (the `O(nL)` exact bounded class sums), not on BST-GEN.
7. **The `(10/3) g` upper gap** (PSK\*): `gap_J <= y0 d0^2 * 12/|J*| + d0^3/|J*| <= 3332/(3375 b_min) <= 1/b_min <= 2/b_max = (10/3) g`.
   It uses only `pairsum_J <= 12` (valid: `S(J) + S(J+x) <= 6 + 6`) and
   `b_max/b_min <= 2`. **PASS.**

The m2 gap map ([m2-gap-map-506.md](m2-gap-map-506.md) leaf O3) records
the same conclusion: no leaf changes status, `H_SUM` remains open, O3
stays OPEN.

## 9. Re-audit of the earlier FAIL item (Theorem BST-GEN)

The earlier audit's FAIL had one cause: `gap_J >= (3/5)/b` was not
established for every fixed `b`. I re-checked the rest of the BST-GEN
proof at the point where the gap enters
([x10-r1-sound-506.md](x10-r1-sound-506.md) §2.3–2.5):

- Bernstein with `sigma^2 = 2000L`, `M = 2L`, `t = gap_J >= 3/(5b)`:
  exponent `>= n (9/(25b^2)) / (2L(2000 + 2/5)) = 3n/(33340 b^2 L)`;
- union over `M-1 <= L` classes and `<= L` refinement lags;
- at `n0 = 10^7 b^2 L (u+ln L)` the exponent is `>= 899(u+ln L)`, and
  `899(u+ln L) - (u ln2 + ln(4L)) > 0` for `u >= 3`, `L > 5000`
  (`ln2 < 7/10`, `lnL > 69/100`);
- gate `n0 <= (4/3) 10^7 b^2 L(u+lnL) <= 2*10^15 b^2 N*` by
  `N* >= 10^-8 L(u+ln L)`.

With GAP-R each of these steps has its hypothesis. I found no other
gap in the argument. Verdict: the earlier **FAIL as stated** stays in
the history as a verdict on the old proof; Theorem BST-GEN now
**PASSes with repair**.

## 10. Repairs applied (signed commits on this branch)

- R-G1: in [x10-r1-gap-fix-506.md](x10-r1-gap-fix-506.md) §3, an
  additive audit remark: the gap formula's `N_3` identification needs
  the scope separation `x < a0, c0` and `L > 2x` (true here since
  `x <= B0 < a0, c0` and `L > L1 > 2B0`), and fails outside it (the
  psk-fix audit's mirror example; my checker's 730 degenerate cases).
- R-G2: the same note's §1 table linked text
  `x10-r1-sound-audit-506.py` corrected to
  `verify_506_x10_r1_sound_audit.py` (the target was already correct).

Not repaired (not a small edit): closing `H_SUM`, the `O(nL)` exact
bounded class-sum computation, remains the one open hypothesis of the
BRANCH-CHI `(P-complete)` half.

## 11. Ledger

- **Question:** independent audit of the Lemma GAP repair
  (`x10-r1-gap-fix-506.md`, Lemma GAP-R) for #506 milestone 2 at exactly
  `eps = 1/20`, before merging into `optimal-noisy`.
- **Result:** Lemma GAP-R **PASS** for every `b` and every anchor `x`
  (crude `b_max <= 2`, overlap `8428/40500 >= 1/5` at `b_max = 3`,
  pair-mass at `b_max >= 4`, tightest at `b_max = 4` with margin
  `11/4500`). The merged proof's `/b_J` step is confirmed invalid. The
  consumers stand with the repair: B-stat (`u=3`), BSTAT-X/ASM-COND,
  BST-GEN (earlier FAIL kept in history, now PASS with repair), PSK\*
  on its sub-range, and BRANCH-CHI `(P-complete)` conditional only on
  `H_SUM`. The `(10/3)g` upper gap is valid. No FAIL in this packet.
- **Epistemic class:** research audit. The audited note is a research
  note; the repair is an elementary proof over the imported audited
  facts, checked exactly on a finite census. Not a Lean/kernel check.
- **Assumptions:** #506 scope lock; exactly `eps = 1/20`; `h = L = B`,
  `R1 (3C)`, `x in [1,B0]`, `a0, c0 > B0`, `L > L1`; imported audited
  facts at their stated scope; `H_SUM` where stated; word-RAM model.
- **Evidence:** hand re-derivation (Section 3);
  `verify_506_x10_r1_gap_fix_audit.py` (882,695 exact checks,
  independent census); re-run of `verify_506_x10_r1_gap_fix.py`
  (1,411,179), `verify_506_m2_gap_map.py` (631),
  `verify_506_x10_r1_sound_audit.py`; `git merge-tree` into
  `origin/optimal-noisy` clean; `python3 scripts/check-research-docs.py`
  passes.
- **Failed approaches:** none abandoned. The census could not be made
  a proof for all `L`; the case proof is what covers all `L`.
- **Recommended next packet:** `H_SUM` (exact `O(nL)` bounded class
  sums), the only remaining hypothesis of the BRANCH-CHI
  `(P-complete)` half; then a merge of `r1gapfix` into `optimal-noisy`
  once this audit is reviewed.
- **Branch and commit:** `research/506-s50-r1gapfixaudit-20261214`,
  based on `ed841bd4` (`r1gapfix`) with `origin/optimal-noisy` merged;
  signed commits (Otto Jung, GPG `-S`), co-authored by the managed
  audit agent identity. Pushed to `origin`; no merge into `main`; no
  GitHub post.
