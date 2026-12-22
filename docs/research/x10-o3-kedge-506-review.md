# Independent audit of `x10-o3-kedge-506.md` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-22, PASS with repairs R-O3KE-1 to
R-O3KE-4 and caveat R-O3KE-5.** The audited packet is
[x10-o3-kedge-506.md](x10-o3-kedge-506.md) on
`origin/research/506-s50-o3kedge-20261222` (tip `68570d2f`, after the
narrowing commit `68570d2f` and the merge `a8c58741` of
`origin/optimal-noisy`), with its exact verifier
[verify_506_x10_o3_kedge.py](verify_506_x10_o3_kedge.py) and the O3 gap-map
update. This audit was written on
`research/506-s50-o3kedgeaudit-20261222`, based on the packet branch with
`origin/optimal-noisy` (`fe45a2b0`) merged in (already contained by
`a8c58741`). The independent verifier is
[verify_506_x10_o3_kedge_audit.py](verify_506_x10_o3_kedge_audit.py),
written from scratch with **no code shared** with the packet verifier
(standard library only, exact integer arithmetic, no randomness, no
floating point in any decision).

The audit uses the imported results at their audited scopes:
`TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX,
Theorem D-ZERO as the full `D`-system (R-O3SY-1), Theorem LOCUS-ZERO and
Corollary CLAIM-S-BAND (R-O3BD-1). `ID-CUT`, `LIMIT-Z`, `E-FORCE`,
`ROT-CLS-(1)` and D-IND are not used by the packet and are not used here.
The scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) is
unchanged: exactly `eps = 1/20`, `c = 2`, `5m < 6L`, unknown length
`h >= L >= 2`, branching allowed, the estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.

Documents consulted before starting, in their repaired forms (full text for
the packets imported here, their repair sections and the gap-map
`AUDIT-STATUS` summaries for the rest): the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O3
and E16 entries of [m2-gap-map-506.md](m2-gap-map-506.md) with all their
`AUDIT-STATUS` paragraphs;
[x10-o3-band-506.md](x10-o3-band-506.md) with
[x10-o3-band-506-review.md](x10-o3-band-506-review.md) (R-O3BD-1..5);
[x10-o3-kg-506.md](x10-o3-kg-506.md) with
[x10-o3-kg-506-review.md](x10-o3-kg-506-review.md) (R-O3KG-1..8);
[x10-o3-ed-506.md](x10-o3-ed-506.md) with
[x10-o3-ed-506-review.md](x10-o3-ed-506-review.md) (R-O3ED-1..4);
[x10-o3-period-506.md](x10-o3-period-506.md) with
[x10-o3-period-506-review.md](x10-o3-period-506-review.md) (R-O3PR-1..4);
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) with
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); [x10-o3-idcut-506.md](x10-o3-idcut-506.md) with
[x10-o3-idcut-506-review.md](x10-o3-idcut-506-review.md) (R-O3IC-1..3);
[x10-o3-sym-506.md](x10-o3-sym-506.md) with
[x10-o3-sym-506-review.md](x10-o3-sym-506-review.md) (R-O3SY-1..2);
[x10-o3-s0bound-506.md](x10-o3-s0bound-506.md) with
[x10-o3-s0bound-506-review.md](x10-o3-s0bound-506-review.md)
(R-O3SB-1..6); and the earlier O3 notes and reviews through their repair
notes and the gap-map `AUDIT-STATUS` paragraphs. **All repairs stay in
force.**

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | Lemma START-VANISH: statement and proof line by line, all `p` | **PASS with repair** R-O3KE-1 |
| 2 | Lemma TAIL-VANISH: statement and proof line by line, stratum, `q \| k` | **PASS** |
| 3 | Lemma CROSS: statement and proof line by line | **PASS with repair** R-O3KE-2 |
| 4 | Theorem K-EDGE: assembly exactly the three lemmas, every hypothesis, exact conclusion | **PASS** |
| 5 | Corollary CLAIM-S-QK: follows, and what it claims for Claim S | **PASS** |
| 6 | The narrowing in `68570d2f`: an overclaim removed, nothing else changed | **PASS** |
| 7 | Every exact computation: verifier rerun, meaningful part recomputed independently | **PASS** |
| 8 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS** |
| 9 | Scope: O3 OPEN, E16 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 10 | The verifier: pins, fatal failures, exact parsing, non-vacuity, at least 10 further mutations | **PASS with repairs** R-O3KE-3, R-O3KE-4, R-O3KE-5 |
| 11 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<Independent audit `o3kedgeaudit-20261222` (2026-12-22), [x10-o3-kedge-506-review.md](x10-o3-kedge-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_kedge_audit.py](verify_506_x10_o3_kedge_audit.py), no shared code, standard library only, `OK` `419815` checks default, `12/12` own mutations, `12.9` MB peak): item 1 **PASS with repair** R-O3KE-1 (START-VANISH re-derived line by line and recomputed exhaustively over `p` at `58236` split checks; the statement was missing `q | d` -- false as stated at `q=2, d=1, G=3, k=2, p=(0,1), s=1` where the start sum is `2` -- and is narrowed, which loses nothing since `q | d` in the setting); item 2 **PASS** (TAIL-VANISH re-derived: the tail slip `b_{m-r} = -Delta_{-r}`, the wrap `w_{m-r+s} = p_{rho+s-r} - [r<=s] Delta_{s-r}`, the partial-sum cancellation and the full-period sum with `F_q(s-rho) + F_q(-s) = 0`; the stratum hypothesis is unused but harmless); item 3 **PASS with repair** R-O3KE-2 (CROSS re-derived: `Q_TS` empty, `Q_ST` empty for `s <= K`, and at `s = K+q` the range `j in [d-q,d)` with `Q_ST = -cut_rho`; the written `b_{j+s} = e_{j+K}` has an out-of-range index when `j+K >= G`, the correct position is `e_{j+s-d}`, and the value `-Delta_j` is unchanged); item 4 **PASS** (the assembly uses exactly START+TAIL+CROSS, no block-split case is missing, all hypotheses `q >= 2`, `d = q D0`, `G >= 1`, `q | k`, `k < G` are used, and the conclusion is exact: `D_s = 0` for `1 <= s <= K` and `D_{K+q} = -cut_rho`, verified definitionally at `58236` lags including `k = q` and `G < 5d`); item 5 **PASS** (CLAIM-S-QK follows: `K` is in the `E`-system range, `E_K = -cut_rho`, then `minperiod | g_12` and D-ZERO gives `b = 0`; it claims only the `g_1 = q` case of Claim S, with `k = q` imported from CLAIM-S-BAND; `232` `E`-zero words at `k >= 2q` and `264` at `k = q` all satisfy the conclusion); item 6 **PASS** (the narrowing `68570d2f` changes only three description lines -- `d in {q,2q}` for the lemma blocks, `d in {q,2q,3q}` for the theorem block, three `G` per `d` in Block F -- and each matches the verifier); item 7 **PASS** (packet verifier rerun: default `OK (1134235 checks)` in `11` s, `--deep` `OK (2599632 checks)` in `26` s, `--mutate` `9/9` in `13` s, `12.7` MB peak; the independent verifier recomputes `419815` checks in its own families, including `G < d`, `k = q`, all lags `s <= K+q`, the two pinned `D` prefixes, D-ZERO on the full `D`-system and LOCUS-ZERO); item 8 **PASS** (every import is used at its audited scope in repaired form -- TWO-ARC-CLASS, C2-FORM/C2-DEFECT, the E-system, Lemma E-FIX, Theorem D-ZERO as the full `D`-system, Theorem LOCUS-ZERO, CLAIM-S-BAND -- and no removed claim is reintroduced: `LIMIT-FORCE(1)` is not used, rotation arguments are recorded as refuted at `q = 6`, `ID-CUT`/`LIMIT-Z`/`D-IND` are not used); item 9 **PASS** (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no axiom, `sorry` or `admit`); item 10 **PASS with repairs** R-O3KE-3, R-O3KE-4, R-O3KE-5 (pins literal and asserted, every block failure fatal through `check`/`main`, arguments parsed by exact list membership, non-vacuous; of `20` further mutations `15` are detected and the survivors are explained -- the widened `E` range and `cut` without the square are equivalent, and Block B's instances are degenerate for the slip sign, so a sign flip survives there; the status line counted two lemmas instead of three and Block G's `k = G-q` edge case does not exist, both narrowed); item 11 **PASS** (the O3 paragraph is accurate, labelled `UNAUDITED`, and upgrades no label -- `O3` and `E16` stay OPEN -- and this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

## 1. Item 1: Lemma START-VANISH (PASS with repair R-O3KE-1)

**What is claimed.** For `q >= 2`, `d >= 1`, `G >= 1`, `k >= q` with
`k < G`, `1 <= s <= K+q` and every binary `q`-periodic `p`,
`Lin_SS + Q_SS = 0`.

**Line-by-line check.** With `m = G+d` and `w` the length-`m` prefix of
`p`, for `j < d` one has `w_{j+s} = p_{j+s}` (no wrap: `j+s <= d-1+K+q <
m`) and `w_{j-s} = p_{j-s} + [j<s] Delta_{j-s}` (the wrapped index is
`m+j-s`, whose residue mod `q` is `rho+j-s`). Hence

```
Lin_SS = sum_j Delta_j (p_{j-s}+p_{j+s}) + sum_{j<s} Delta_j Delta_{j-s}.
```

For `s < d` the substitution `j' = j-s+d` turns the wrap sum into
`sum_{j'=d-s}^{d-1} Delta_{j'} Delta_{j'+s}`, which combines with
`Q_SS = sum_{j<d-s} Delta_j Delta_{j+s}` to `R_D(s) := sum_{j<d}
Delta_j Delta_{j+s}`; for `s >= d` the wrap sum is `R_D(-s) = R_D(s)`
and `Q_SS = 0`. With `R(t) := sum_{j<d} p_j p_{j+t}` and
`F(a) := sum_{j<d} Delta_j p_{j-a} = R(a+rho) - R(a)`, the remaining sum
is `F(s) + F(-s-rho) = R(s+rho) - R(s) + R(s) - R(s+rho) = 0` by evenness
of `R`. Exact.

**The repair.** The proof uses `p` `d`-periodic (`Delta_{a+d} = Delta_a`,
`R_D` d-periodic, the reindexing), which needs `q | d`. The statement had
`d >= 1`. It is false without `q | d`: `q = 2`, `d = 1`, `G = 3`, `k = 2`,
`p = (0,1)`, `s = 1` gives `Lin_SS + Q_SS = 2`. In the setting `q | d` is
automatic (`q` is the minimal period of `u` of length `d`), so the
hypothesis is now `d` a positive multiple of `q` and nothing is lost.
The identity with that hypothesis is checked for every `p` at
`58236` lags in the audit verifier (`START`, all `s <= K+q`, including
`G < d` and `G < 5d`).

## 2. Item 2: Lemma TAIL-VANISH (PASS)

**What is claimed.** For `q >= 2`, `d` a positive multiple of `q`,
`G >= 1`, `k` a positive multiple of `q` with `k < G`, `1 <= s <= K+q`
and `p` on the stratum `locus(g_1)`, `Lin_TT + Q_TT = 0`.

**Line-by-line check.** For `1 <= r <= k`, `j = m-r` is in the tail and
`b_{m-r} = e_{G-r} = -Delta_{G-r-rho} = -Delta_{-r}`. Since `r+s <=
k+K+q = G+q <= m`, the indices `m-r-s` and `m-r+s` (mod `m`) give

```
w_{m-r-s} = p_{rho-r-s},
w_{m-r+s} = p_{rho+s-r} - [r<=s] Delta_{s-r},
```

the second because for `r <= s` the index wraps to `s-r` and
`p_{rho+s-r} - Delta_{s-r} = p_{s-r}`. Therefore

```
Lin_TT = -sum_{r=1}^k Delta_{-r}(p_{rho-r-s}+p_{rho+s-r})
         + sum_{r=1}^{min(s,k)} Delta_{-r} Delta_{s-r},
Q_TT   = sum_{r=s+1}^k Delta_{-r} Delta_{s-r},
```

and the partial sums cancel:
`Lin_TT + Q_TT = -sum_{r=1}^k Delta_{-r}(p_{rho-r-s}+p_{s-r})`. The
summand is `q`-periodic in `r` and `k` is a multiple of `q`, so this is
`(k/q)` times `sum_{j mod q} Delta_j(p_{rho+j-s}+p_{s+j}) =
F_q(s-rho) + F_q(-s) = [R_q(s)-R_q(s-rho)] + [R_q(s-rho)-R_q(s)] = 0`.
Exact.

**Remark.** The stratum hypothesis is not used: every tail position is
`>= K`, where `e_x = -Delta_{x-rho}` holds for every `p`. The statement is
therefore weaker than the truth, which is harmless. The audit verifier
checks `TAIL` for every `p` at `58236` lags.

## 3. Item 3: Lemma CROSS (PASS with repair R-O3KE-2)

**What is claimed.** For `q >= 2`, `d` a positive multiple of `q`,
`G >= 1`, `k` a positive multiple of `q`, `k < G`, `p` on the stratum:
`Q_ST = Q_TS = 0` for `1 <= s <= K`, and `Q_ST = -cut_rho`, `Q_TS = 0`
at `s = K+q`.

**Line-by-line check.** `Q_TS` is empty because `j in T` gives
`j >= m-k = d+K > d`, so `j+s < d` is impossible. `Q_ST` needs `j < d`
and `m-k <= j+s < m`, i.e. `j >= m-k-s`. For `s <= K`,
`m-k-s >= m-k-K = d`, so no `j < d` survives. For `s = K+q`,
`m-k-s = d-q`, so `j in [d-q,d)`, and
`b_{j+s} = e_{j+s-d} = -Delta_{j+s-d-rho} = -Delta_j` because `q | d`
and `K = G-k ≡ rho (mod q)`. Then `Q_ST = -sum_{j=d-q}^{d-1} Delta_j^2 =
-cut_rho`, since `q` consecutive `j` run through a full period of
`Delta^2`. Exact.

**The repair.** The proof wrote `b_{j+s} = e_{j+K}`. The actual position
is `e_{j+s-d}`, and `j+K` can exceed `G-1` (for example `q = 2`, `d = 4`,
`G = 21`, `k = 2`, `j = 2` has `j+K = G`), where `e` is not defined. The
two indices differ by a multiple of `q`, so the value `-Delta_j` and the
conclusion are unchanged; the sentence is corrected in the note.

## 4. Item 4: Theorem K-EDGE (PASS)

**What is claimed.** For `q >= 2`, `D0 >= 1`, `d = q D0`, `G >= 1`,
`k` a positive multiple of `q` with `k < G`, `rho = G mod q`,
`K = G-k` and every binary `q`-periodic `p`:
`D_s = 0` for `1 <= s <= K` and `D_{K+q} = -cut_rho`.

**Assembly.** The block split
`D_s = Lin_SS + Lin_TT + Q_SS + Q_TT + Q_ST + Q_TS` is a bookkeeping
identity: `b` is supported on `[0,d) u [m-k,m)` and every pair
`j < j+s < m` of `Q_s` falls in exactly one block pair. START-VANISH kills
`Lin_SS + Q_SS`, TAIL-VANISH kills `Lin_TT + Q_TT` for `s <= K+q`, and
CROSS supplies the cross terms. At `q | k` the stratum `locus(g_1)` is
`locus(q)`, the whole cube, so both lemmas apply to every `p`. For
`1 <= s <= K` all four pieces vanish and the cross sums are empty, giving
(a); for `s = K+q` all four pieces vanish and `Q_ST = -cut_rho`, giving
(b). There is no missing case: the split covers every `s` in the claimed
range, `K >= 1` because `k < G`, and `K+q < m` because `k >= q`. Every
hypothesis is used (`q >= 2` for the indices mod `q`, `d = q D0` for
`q | d`, `k` a multiple of `q` for TAIL and `K ≡ rho`, `k < G` for the
nonempty prefix, `G >= 1` for the setting). The conclusion is exact, not
an inequality.

**Independent confirmation.** The audit verifier recomputes
`D` definitionally and checks every lag `1 <= s <= K+q` at `58236`
theorem lags, including `k = q`, `G < d`, `G < 5d` and `rho = 0`; a
separate `KEDGEQ` block covers `k = q` for `q <= 5` and a sample at
`q = 6,7,8` (`115917` lags). The `d = q` case matches the original
Conjecture K-EDGE of the band note, which required `k >= 2q` and the
stratum; here the theorem is stronger (all `d`, all multiples `k`, every
`p`). The proof does not use `G > 5d`, as the note says.

## 5. Item 5: Corollary CLAIM-S-QK (PASS)

**What is claimed.** For `q >= 2`, `d = q D0`, `G > 5d`, `k` a multiple
of `q` with `2q <= k < G`, and `p` binary `q`-periodic `E`-zero
(`E_s = 0` for `1 <= s <= G-q-1`): `cut_rho = 0` and `b = 0`.
Consequently `Z_G = locus(g_12)` at `L = G` for `q | k`.

**Check.** `K = G-k` satisfies `1 <= K <= G-q-1` because `k >= 2q`, so
`E_K` is one of the vanishing forms. Theorem K-EDGE gives
`E_K = D_{K+q}-D_K = -cut_rho`, so `cut_rho = 0`. Then `p` is
`rho`-periodic, so `minperiod(p) | gcd(q,rho) = gcd(q,G) = gcd(q,k,G) =
g_12` (the middle equality uses `q | k`), and Theorem D-ZERO at its
audited full-`D` scope gives `b = 0`. The last sentence is
`LOCUS-ZERO` (`locus(g_12) <= Z_G`) plus the just-proved
`Z_G <= locus(g_12)`. For `k = q` the same conclusion is the audited
Corollary CLAIM-S-BAND, whose hypotheses hold because
`G > 5d >= 5q > 3q-1 = 2k+q-1`.

**What it claims for Claim S.** Only the `g_1 = q` case (the stratum is
the whole cube). The `1 < g_1 < q` case is explicitly left OPEN, and no
claim is made for `q ∤ k`. The audit verifier scans the consequence:
`232` `E`-zero words at `k >= 2q` and `264` at `k = q`, every one with
`cut_rho = 0` and `b = 0`.

**Every claim of the note's Result and every row of its verdict table.**

| note row | audit |
|---|---|
| 1 START-VANISH | PASS with R-O3KE-1 (Sec. 1) |
| 2 TAIL-VANISH | PASS (Sec. 2) |
| 3 CROSS | PASS with R-O3KE-2 (Sec. 3) |
| 4 Theorem K-EDGE | PASS (Sec. 4) |
| 5 Conjecture K-EDGE at `d = q` | PASS: the special case `D0 = 1` of Theorem K-EDGE, matching the band note's statement (Sec. 4) |
| 6 CLAIM-S-QK | PASS (Sec. 5) |
| 7 `k = q` case of Claim S | PASS: imported CLAIM-S-BAND at its audited scope, spot-checked in `COROKQ` (Secs. 5, 8) |
| 8 `g_1 < q` part of Claim S | correctly OPEN, unchanged (Sec. 5) |
| 9 `Z-G-LOCUS` at `L = G` for `q ∤ k` | correctly OPEN, unchanged |
| 10 `Z-UNION` for `L < G`, the `L < G` symmetry | correctly OPEN, unchanged |
| 11 `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for `h >= 2d` | correctly OPEN, unchanged |
| 12 `c = 3` | correctly NOT STARTED |
| 13 O3 / E16 / leaves | correctly UNCHANGED, O3 OPEN (Sec. 9) |

The ledger's Question, Epistemic class and Assumptions are accurate; its
Result is accurate after R-O3KE-1..4; its Evidence counts match the
verifier; its Failed approaches are the chain's recorded list, none
retried; the Recommended next packet is the correct one for the proved
subcase. The Branch-and-commit line carries the stale base reference
remarked in Sec. 9.

## 6. Item 6: the narrowing in `68570d2f` (PASS)

`git show 68570d2f` changes exactly three lines of
[x10-o3-kedge-506.md](x10-o3-kedge-506.md), all descriptions of scanned
families:

- "`d in {q,2q,3q}`" for all scans becomes "`d in {q,2q}` for the lemma
  blocks and `d in {q,2q,3q}` for the theorem block" -- matching
  `_lemma_family` (`(q, 2*q)`) and `_theorem_family` (`(q, 2*q, 3*q)`);
- "two `G` per `d`" for Block F becomes "three `G` per `d`" -- matching
  `block_F`'s three `G` values.

The first removes an overclaim (the lemma blocks never scanned `3q`), the
second corrects an underclaim. Nothing else changed: the diff is three
insertions and three deletions, no statement, pin or proof is touched.
The narrowed text is accurate.

## 7. Item 7: every exact computation (PASS)

**Packet verifier rerun** in this worktree:

| mode | result | measured time | measured peak |
|---|---|---|---|
| default | `OK (1134235 checks)` | 11.1 s | 12.7 MB |
| `--deep` | `OK (2599632 checks)` | 25.8 s | 12.7 MB |
| `--mutate` | `OK` (`9/9` caught) | 12.8 s | 12.7 MB |

The pinned per-block counts `A 492`, `B 200`, `C 159912`, `D 159912`,
`E 812307`, `F 570`, `G 842` and the total are the note's. The times in
the note are environment-dependent and differ here; the counts do not.

**Independent recomputation.** The audit verifier
[verify_506_x10_o3_kedge_audit.py](verify_506_x10_o3_kedge_audit.py) uses
its own engines (`ones_at_lag` on the `2m`-circle for the definitional
count, a direct truncated sum for `C2-DEFECT`, direct block sums for the
split) and different families from the packet:

| block | count | what it checks |
|---|---|---|
| DEF | 27132 | `C2-DEFECT` vs the definitional pair count, `q <= 4`, `d in {q,2q,3q}`, `G in {d+1,5d+1,7d+2}`, every `k` in `{q,2q,G-1}`, every `p`, every `s` |
| SLIP | 35260 | `b = Delta ++ e`, `e` on `[K,G)`, and the non-degenerate slip sign |
| START | 58236 | START-VANISH, every `p`, every `s <= K+q` |
| TAIL | 58236 | TAIL-VANISH, every `p`, every `s <= K+q` |
| CROSS | 58236 | `Q_ST`, `Q_TS` at every `s <= K+q` |
| KEDGE | 58236 | Theorem K-EDGE definitionally, every `p`, every `s <= K+q` |
| KEDGEQ | 115917 | `k = q` for `q <= 5`, plus a sample at `q = 6,7,8` |
| CORO | 232 | `E`-zero words at `k >= 2q` have `cut_rho = 0`, `b = 0` |
| COROKQ | 264 | the same at `k = q` (CLAIM-S-BAND spot check) |
| DZERO | 1008 | full `D`-system `<=> b = 0 <=> minperiod | gcd(q,k,G)` |
| LOCUS | 7056 | `locus(g_12) <= Z_G` |
| ARRAYS | 2 | the two pinned `D` prefixes |
| total | 419815 | |

Every count is pinned; `--mutate` detects `12/12` deliberately corrupted
checks. Default run about 10 s, peak 12.9 MB, far below 1.5 GB and the
20-minute budget.

## 8. Item 8: imports (PASS)

Every imported statement is used at its audited scope, in repaired form:

- `TWO-ARC-CLASS` and `C2-FORM`: the normal form of Sec. 1 (`S = X A`,
  `T = X X`, `m`, `d`, `G`, `u`, `w`, `p`, `q | d`).
- `C2-DEFECT`: the formula of Sec. 1, independently checked in `DEF`.
- The `E`-system: `E_s = D_{s+q}-D_s` for `1 <= s <= G-q-1`, used at
  `s = K` in the corollary (and `K` is in range there).
- Lemma E-FIX: `b = Delta ++ e`, checked in `SLIP`.
- Theorem D-ZERO (R-O3SY-1): **the full `D`-system** `1 <= s <= m`, not
  the restricted `s <= G-1`; the note states it that way, and `DZERO`
  checks the equivalence on small instances.
- Theorem LOCUS-ZERO: `locus(g_12) <= Z_L`, checked in `LOCUS`.
- Corollary CLAIM-S-BAND (R-O3BD-1): used for `k = q`, with
  `G >= 2k+q-1` automatic; spot-checked in `COROKQ`.

**No removed claim is reintroduced.** The note does not use `ID-CUT`
(in either disputed reading), `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` or
D-IND. `LIMIT-FORCE(1)` appears only in the failed-approaches ledger as
false, and rotation arguments only as refuted at `q = 6`. The `D`-system
is the full one, not the restricted reading repaired by R-O3SY-1.

## 9. Item 9: scope (PASS)

Exactly `eps = 1/20` and the `c = 2` normal form with `5m < 6L`; no other
noise rate or general lower bound is claimed. `O3` stays **OPEN**
(gap-map E16 label `OPEN`), `E16` stays **OPEN**, no leaf is upgraded and
milestone 2 is not complete. The note proves a subcase of `Claim S` and of
`Z-G-LOCUS` at `L = G`, and says so. There is no Lean file in the packet
diff, and no `axiom`, `sorry` or `admit`: the changes are two research
documents, a Python verifier and a gap-map paragraph.

A provenance remark (not a repair): the status line says the branch is
based on `origin/optimal-noisy` (`dc74b3f8`); the branch also contains the
later `origin/optimal-noisy` tip `fe45a2b0` through the merge `a8c58741`.
This is a stale base reference, not a mathematical claim.

## 10. Item 10: the verifier (PASS with repairs R-O3KE-3, R-O3KE-4, R-O3KE-5)

**Structure.** Standard library only, exact integers, no randomness, no
floating point in any decision. Arguments are parsed by exact list
membership (`"--deep" in argv`, `"--mutate" in argv`), not by substring;
an unknown flag is silently ignored (minor, as in earlier O3 verifiers).
Every count is compared with `==` against `PINS`/`DEEP_PINS` for every
block and the total; `check` raises `CheckError`, no block catches it,
and `main` propagates, so every block failure is fatal. The checks are
non-vacuous: all pins are positive and the independent engine reproduces
the identities.

**Further mutations.** I mutated temporary copies of the packet verifier
(never the committed file): `20` runs, `15` detected. The survivors are
all explained:

| mutation | level | outcome |
|---|---|---|
| `C` drops `Q_SS` | statement | caught |
| `D` tail quadratic range shifted | statement | caught |
| `E` edge sign (`-cr` to `cr`) | statement | caught |
| `E` prefix range loses `s = K` | statement | caught (pin) |
| `E` cross lower bound strict | statement | caught |
| `A` lag range loses `s = m-1` | range | caught (pin) |
| tested lags `K` shifted to `K-1` | range | caught (pin) |
| lemma family `d = 2q` dropped | range | caught (pin) |
| `F` `E` range widened by one | range | survived (equivalent: no `E`-zero word has `E_{G-q} != 0` in the family) |
| `cut` without the square | statement | survived (equivalent on binary) |
| `stratum` weakened (first to `cut(p,q)`) | statement | caught only by a `NameError`; replaced by `return True`, caught in `B` |
| `D` definitional uses `n = m` | statement | caught |
| `D` formula quadratic index one long | statement | caught |
| a pinned `D` entry changed | pin | caught |
| Block B slip sign flipped | statement | **survived** (every Block B instance has `Delta = 0`) |
| `no_stratum` witness made a stratum word | mutation block | survived in default mode (not run); with `--mutate` caught |
| `C` linear term uses `b` shifted | statement | caught |

The Block B survivor is the only substantive one (R-O3KE-5): the pinned
instances are degenerate for the slip sign, so the packet verifier does
not test `e = -Delta_{x-rho}` with a nonzero `Delta`. The audit verifier's
`SLIP` block does (`q = 4`, `G = 22`, `rho = 2`, non-constant words).

**Note-level repairs.** R-O3KE-3: the status line said "two new proved
lemmas"; there are three (START-VANISH, TAIL-VANISH, CROSS). R-O3KE-4:
the Block G bullet claimed the `k = G-q` (`K = q`) edge case, but no
listed instance has `K = q`; the bullet is narrowed.

## 11. Item 11: the gap-map update (PASS)

The O3 paragraph for this packet is accurate: it reproduces the packet's
figures (`1134235` checks, `2599632` deep, `9/9` mutations, `12.6` MB), it
is labelled `UNAUDITED`, and it upgrades no label: `O3` stays **OPEN**
and `E16` stays **OPEN**. It correctly calls K-EDGE `COMPUTED exact`-then-
proved-here and says the `g_1 < q` part of Claim S and `Z-G-LOCUS` for
`q ∤ k` stay OPEN. The E16 tree entry remains `OPEN`. My `AUDIT-STATUS` is
appended to the O3 entry; no existing paragraph is changed.

## 12. Repairs

- **R-O3KE-1** (Sec. 3, Lemma START-VANISH). The statement had `d >= 1`;
  the proof needs `q | d`, and the lemma is false without it
  (`q=2, d=1, G=3, k=2, p=(0,1), s=1`: `Lin_SS + Q_SS = 2`). Narrowed to
  `d` a positive multiple of `q`; automatic in the setting.
- **R-O3KE-2** (Sec. 5, Lemma CROSS proof). `b_{j+s} = e_{j+K}` is
  corrected to `b_{j+s} = e_{j+s-d}`; `j+K` need not lie in `[0,G)`.
  The value `-Delta_j` is unchanged.
- **R-O3KE-3** (Status line). "two new proved lemmas" corrected to
  "three new proved lemmas".
- **R-O3KE-4** (Sec. 8, Block G). The claimed `k = G-q` (`K = q`) edge
  case is not in the verifier; the bullet is narrowed. The audit verifier
  covers `k = q` and `K = q`.
- **R-O3KE-5** (Verifier caveat, no note edit needed). Block B's five
  instances all have `Delta = 0`, so a slip-sign flip survives; the audit
  verifier's `SLIP` block tests a non-degenerate instance.

None of the repairs weakens a proved theorem or a finite count: R-O3KE-1
only adds a hypothesis that holds in the setting, R-O3KE-2 keeps the same
conclusion, R-O3KE-3 and R-O3KE-4 correct descriptions.

## Epistemic summary

**Proved (analytical, in the audited packet).** START-VANISH,
TAIL-VANISH, CROSS, Theorem K-EDGE and Corollary CLAIM-S-QK. The audit
re-derives each line and finds no gap beyond R-O3KE-1 and R-O3KE-2.

**Imported, audited at stated scope.** `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Theorem D-ZERO (full
`D`-system), Theorem LOCUS-ZERO, Corollary CLAIM-S-BAND.

**Computed exact (complete only for the stated ranges).** The packet's
scans and pinned arrays, and the audit verifier's `419815` checks in its
own families. No counterexample to K-EDGE was found.

**Open.** The `g_1 < q` part of Claim S, `Z-G-LOCUS` at `L = G` for
`q ∤ k`, `Z-UNION` for `L < G`, `E-FORCE` for `rho != 0`,
`ROT-CLS-(1)` for `h >= 2d`, and `c = 3`. `O3` and `E16` stay **OPEN**.

## Ledger

**Question.** #506 milestone 2, exactly `eps = 1/20`, open leaf O3
(`X9'` on the near-full band `R1`, gap-map entry E16), `c = 2` at
`L = G`: is Conjecture K-EDGE at `d = q` (`D_K = 0`,
`D_{K+q} = -cut_rho` on the stratum) proved, does the proof extend to
`d > q`, and what exactly remains?

**Result.** PASS with repairs R-O3KE-1 to R-O3KE-4 and caveat
R-O3KE-5. Theorem K-EDGE is correct: for every `q >= 2`, `d = q D0`,
`G >= 1`, positive multiple `k` of `q` with `k < G` and every binary
`q`-periodic `p`, `D_s = 0` for `1 <= s <= K` and `D_{K+q} = -cut_rho`.
The block split is complete, START/TAIL/CROSS are correct, and
Corollary CLAIM-S-QK follows and covers only the `g_1 = q` case of
Claim S. One lemma statement was missing `q | d`, one proof index was
out of range, the status line undercounted the lemmas, and one verifier
edge case did not exist; all four are repaired. `O3` stays **OPEN**,
`E16` stays **OPEN**, no leaf is upgraded, and milestone 2 is not
complete.

**Epistemic class.** Analytical audit with an independent exact
computation and four text repairs (plus one verifier caveat). No new
theorem.

**Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `c = 2`
normal form with `5m < 6L`; `L = G`; binary alphabet in the finite
sections; exact arithmetic; the audited imports at their audited scope;
`q | d` in the repaired START-VANISH.

**Evidence.** The line-by-line re-derivations above; the packet verifier
rerun in all three modes; the independent verifier
[verify_506_x10_o3_kedge_audit.py](verify_506_x10_o3_kedge_audit.py)
(`OK` `419815` checks, `12/12` own mutations, `12.9` MB peak, about
`10` s); the `20` further mutations of the packet verifier; the
counterexample to the unrepaired START-VANISH.

**Failed approaches.** None new. The packet's recorded obstructions stay
in force and none is retried; `LIMIT-FORCE(1)`, rotation arguments at
`q = 6`, plain reversal/form permutations, `ID-CUT`, `LIMIT-Z` and
D-IND are not used.

**Recommended next packet.** (i) The `g_1 < q` part of Claim S: the same
block split with the tail sums no longer full periods of `Delta` on the
smaller stratum, or a proof that the partial tail sum vanishes there.
(ii) `Z-G-LOCUS` at `L = G` for `q ∤ k`. (iii) `E-FORCE` for
`rho != 0`, `ROT-CLS-(1)` for `h >= 2d`. (iv) Only then `c = 3`.

**Branch and commit.** `research/506-s50-o3kedgeaudit-20261222`, based on
`origin/research/506-s50-o3kedge-20261222` (`68570d2f`) with
`origin/optimal-noisy` (`fe45a2b0`) contained; this review, the audit
verifier, the note repairs and the gap-map `AUDIT-STATUS` are committed
there (signed commit, `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3KE-1..R-O3KE-4 (`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete)**
