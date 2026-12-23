# O5 at `B = L`: exact repair of the close-overlap mass lemmas (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, entry E23)

Status: **research note. The two lemmas that failed item 1 of the O5 close-overlap mass audit are repaired exactly: the union over the 16 anchor offsets is replaced by the exact staircase equality, and the close-origin counts by their exact values. The corrected mass-replaced bound is recomputed; the correction makes it worse, not better, and it does not close the order-3 window. Unaudited, not Lean-checked; O5 stays OPEN and no milestone is completed. No general lower bound is claimed.**

Session 51, 2026-12-23, branch `research/506-s50-o5massfix-20261223`, based on `origin/optimal-noisy`. This packet answers item 1 (**FAIL**) of the independent audit of the O5 close-overlap mass packet. The audited material is **not merged** into `optimal-noisy` and is used only as context, never as a premise: `x10-o5-massbound-506.md` and its review `x10-o5-massbound-506-review.md` on branch `origin/research/506-s50-o5massboundaudit-20261223` at `0405b095cfe80df9726b46e51e68bf9317fd8875`. That audit records **R-O5MB-1** (Lemma 2.2 bounds the union over the 16 anchor offsets by its largest single term; at `c = 100` the exact `P[O_c] = 0.008114490742530204 > mu* = 0.007721520502662556`) and **R-O5MB-2** (`|N(x) union N(y)| <= 60` is false: `91` at distance `30`). Both are repaired here (Sections 2 and 3), and the sharpest per-origin mass and the constant a closing argument would need are derived (Sections 4 and 5). Exactly `eps = 1/20`; slice `B = L`; no other noise rate is considered.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING` (exactly one `C`, at `p`), with `Z[v] = S[(p+v) mod L]` circular, origin `d`, hit `O_d` = "there is `j in [0,15]` with `read[d+u] = Z[u]` for all `u in [-j, 15-j]`", hit window `W(d) = [d-15, d+15]` (31 positions), `N(x) = {y : cyc(x,y) <= 30}`, `Near = {1 <= cyc(d,0) <= 30}`, `Far` its complement:

* **(a) Lemma 2.2 repaired exactly (Theorem 2.2).** For any set `D` of origins, conditioned on a fixed realisation of their hit windows, and `c` outside them,
  ```
      P[O_c | W(D)] = P(r_- + r_+ >= 16),
  ```
  where `r_-` and `r_+` are the agreement run lengths to the left and to the right of `c` (caps `15` and `16`) for independent per-position match probabilities `q_c(u)` (`q = 1` or `0` on fixed positions, `kappa(Z[c+u], Z[u])` elsewhere). This is an **equality**, hence the sharpest possible per-origin mass; the failed note used `max_j prod_j`, which bounds only the largest single term of the union. At `F1_140`, `c = 100` (`mu* = 0.007721520502662556`) the exact value is `0.008114490742530204`, ratio `1.050892857142857`.
* **(b) Lemma 2.3 repaired (Theorem 3.1, Corollary 3.2).** For `x != y` with cyclic distance `t <= 60`, `|N(x) union N(y)| = 61 + t`; for close pairs (`t <= 30`) this is at most `91`, and `91` occurs at `(100,130)`. The far count is `X_{b,c} <= 89`: exact maximum `89` at `(100,130)` and `(309,339)`, minimum `30` at `(31,32)`, mean `138575/1941 = 71.393611540443...` over the `9705` close far pairs. The T2 and T3 counts are at most `60` and `59` (exact maxima at `(30,370)` and `(370,340)`).
* **(c) Sharp per-origin mass in the close-overlap geometry (Theorem 4.1).** `P[O_c | W(D)] <= kappa_C(c)` always; when `c` is far from the unique `C`, `kappa_C(c) = 1/60`, and this is attained (all-`A` word, close far pair `(60,84)`, fourth origin `100`). With no conditioning, the worst far-origin value over `SING` is `M_16 = p_loc/57 = 0.013512660879659473`, attained on the all-`A` word.
* **(d) Corrected mass-replaced bound at `F1_140` (Section 5).** With `M = 1/60` and the repaired counts,
  ```
      T2 <= 0.007666209111569749,   T3 <= 0.07188958613567196,
      T4 <= 0.136436550288035563,   T1 = 0.000011299202894421,
      S_3 - Triple_far <= 0.21600364473817169,   S_3 <= 0.22226520766780003.
  ```
  This is worse than the failed packet's `0.172281859845` (as the audit predicted: every corrected per-origin mass is at least `mu*`), and better than the merged audited count bound `S_3 <= 5.735236596196`. It does **not** close the window (`S_3 < 0.068582396570...` would be needed).
* **(e) The constant that would be needed (Section 5.3).** The T4 close-mass term alone is `0.088333269699307839`, already above the window budget `0.0623208336411372 = 0.0685823965707656 - 0.006261562929628340`. Discarding every disjoint part, a closing argument of this shape would need an `X`-weighted per-origin mass of at most `0.020052036287205380` (using only `X >= 30`), `0.011182703986839298` at the exact mean count, `0.009411981613077438` if every pair carried `X = 89`, and `0.011758656327580273` for T4 alone. The sharp context-free mass is `1/60 = 0.016666666666666666`. So at the exact mean (and for T4 alone) the requirement is strictly below the sharp bound, while the fully optimistic `X >= 30` bracket does not exclude `1/60`; deciding the remaining range needs the exact `X`-weighted pair mass, i.e. exact joints. At `F1_140` the exact `S_3` is already below the window (external computation `0.066372967749...`, independently reproduced by the audit of the failed packet; **not** a premise here), but that is one word.
* **(f) Sample budget.** The window `S_3 < S_2 - K_req` is a per-origin probability inequality that does not depend on the sample constant `C` in `C N*`; a larger budget does not change it. The shortfall above is a factor `>= 1.2` (up to `1.77` at `X = 89`) in the mass, not in the confidence.

**Not proved.** A uniform upper bound on `S_3`; the window uniformly; `K > K_req` on the band; `Q <= (7/30-s)/2`; `Psi_0 > s` on `RES'''`; `RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is claimed. O5 stays **OPEN**.

## 1. Setting and imports

Exactly `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `s = sqrt(ln2/(2L))`, `L >= 400`, slice `B = L`, `S in SING`. In `Z`-coordinates the truth has its unique `C` at `0`. The main word is `F1_140 = A C A^140 G T^257` (`L = 400`, singleton `C` at `p = 1`), so `Z = C A^140 G T^257 A`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 + audit | imported audited |
| (I-Z) | `Z`-coordinate product law; disjoint-window independence | x10-o5-mass-506 + audit | imported audited |
| (I-O3C) | `S_2 = 0.321530983717791` exact; window end | x10-o5-order3c-506 + audit (R-O5O3C-1--4) | imported audited |
| (I-OK) | alternating expansion, signs, `Q` conversion | x10-o5-orderk-506 + audit (R-O5O5-1--3) | imported audited |
| (I-O4) | `Triple_far`, `FFCLOSE_sum`, `S_far`, `FFFAR_sum` exact far DP | x10-o5-order4-506 + audit (R-O5O4-1--5) | imported audited |
| (I-S3UB) | window `[Triple_far, S_2-K_req)`, two-point obstruction | x10-o5-s3ub-506 + audit (R-O5S3-1--2) | imported audited |
| (I-S3N) | decomposition `S_3-Triple_far = T1+T2+T3+T4`; `NNSUM`, `NFCLOSE`, `T2_disjoint`, `T1` | x10-o5-s3near-506 + audit (R-O5S3N-1--3) | imported audited |

No unaudited statement is used as a premise. The audited displays are used at their recorded precision, and every strict conclusion is rechecked under `+-1e-9` perturbation of all imported displays.

## 2. The union over the anchor offsets (repair of R-O5MB-1)

Let `D` be a set of origins whose hit windows are fixed to a realised value `W(D) = union_{d in D} W(d)`. Here `W(D)` is the union of the **fixed alignment windows**: a hit at `d` fixes one of its 16 alignment windows `[d-j, d-j+15]`, 16 positions, not the whole 31-position span `[d-15, d+15]` of Section 0, and each fixed position carries its forced letter. (The notation `W(d)` is overloaded with the span of Section 0; only the fixed positions enter below.) For `c` and `u in [-15,15]` put
```
    q_c(u) = 1                 if c+u in W(D) and the fixed letter equals Z[u],
             0                 if c+u in W(D) and the fixed letter differs,
             kappa(Z[c+u], Z[u])   otherwise.
```
The `q_c(u)` are the conditional probabilities that `read[c+u] = Z[u]`, and they are independent over `u`.

**Theorem 2.2 (exact union over the anchor offsets; proved here).** *For `c` outside `W(D)`,*
```
    P[O_c | W(D)] = P(r_- + r_+ >= 16),
```
*where `r_- = max{0 <= r <= 15 : read[c-k] = Z[-k] for k = 1..r}` and `r_+ = max{0 <= r <= 16 : read[c+k] = Z[k] for k = 0..r-1}`.*

*Proof.* `O_c` is the union over `j in [0,15]` of the events `M_j = {read[c+u] = Z[u] for u in [-j, 15-j]}`. Every interval `[-j, 15-j]` contains `0`, so `O_c` implies `read[c] = Z[0] = C`. If `read[c] = C`, the agreements around `c` form the maximal run `[-r_-, r_+ - 1]`, and `M_j` holds iff `[-j, 15-j]` is contained in it, i.e. iff `j <= r_-` and `15-j <= r_+ - 1`, i.e. iff `16 - r_+ <= j <= r_-`. Such a `j` exists in `[0,15]` iff `max(0, 16-r_+) <= min(15, r_-)`, which is exactly `r_- + r_+ >= 16` (if `r_+ = 16` the left side is `0`; otherwise both caps are inactive). `[]`

The right-hand probability is evaluated exactly by independence:
```
    P(r_- = i) = (prod_{u=-1}^{-i} q(u)) (1 - q(-i-1))   for 0 <= i <= 14,
    P(r_- = 15) = prod_{u=-1}^{-15} q(u),
    P(r_+ - 1 = j) = (prod_{u=0}^{j} q(u)) (1 - q(j+1))   for 0 <= j <= 14,
    P(r_+ - 1 = 15) = prod_{u=0}^{15} q(u),
```
and `P(r_- + r_+ >= 16) = sum_{i+j >= 15} P(r_- = i) P(r_+ - 1 = j)`.

**Corollary 2.3 (correct union bound).** *`P[O_c | W(D)] <= min(1, sum_{j=0}^{15} prod_{u=-j}^{15-j} q_c(u))`.*

*Proof.* `O_c` is the union of the `M_j`, so its probability is at most the sum of the `prod` terms. `[]`

**Corollary 2.4 (the `C` cap).** *`P[O_c | W(D)] <= kappa_C(c)` with `kappa_C(c) = 19/20` if `Z[c] = C` and `1/60` otherwise; in particular, for `c` far from the unique `C`, `P[O_c | W(D)] <= 1/60`.*

*Proof.* `O_c` implies `read[c] = C`; the probability of that is `q_c(0) = kappa_C(c)` (or `0`/`1` on a fixed position). `[]`

**Proposition 2.5 (`mu*` is not an upper bound; repairs R-O5MB-1).** *At `F1_140`, `c = 100`, `D = empty`:*
```
    mu* = max_j prod_{u=-j}^{15-j} kappa(Z[100+u], Z[u]) = 0.007721520502662556,
    P[O_100] = 0.008114490742530204,
    P[O_100]/mu* = 1.050892857142857 > 1.
```
*Proof.* `Z[100+u] = A` for `u in [-15,15]`, so every factor is `19/20` except at `u = 0` where it is `kappa(A,C) = 1/60`; hence `j = 0` and `j = 1` give `mu*` (for `j >= 2` the window reaches `Z(-2) = T`, another factor `1/60`, so the term is smaller), and the maximum is `mu*`. The exact union is the staircase of Theorem 2.2, computed in the verifier. `[]`

The failed note's Lemma 2.1 (window rigidity) is consistent with Theorem 2.2: at `F1_140` the left run is `r_- = 1 + t` when the left neighbour is `A` (`t` the `T`-run ending at `c-2`) and the right run is `r_+ = 1 + rho`, so `r_- + r_+ >= 16` is `rho >= 15` or (`a >= 1` and `rho + t >= 14`).

## 3. Close-origin counts (repair of R-O5MB-2)

**Theorem 3.1 (exact two-interval count; proved here).** *For `x != y` with `t = cyc(x,y) <= 60`,*
```
    |N(x) union N(y)| = 61 + t,
```
*and for `t >= 61` the two sets are disjoint and the size is `122`.*

*Proof.* `N(x)` is the circular interval `[x-30, x+30]` of `61` origins. Two such intervals at distance `t <= 60` overlap and their union is an interval of `61 + t` origins. `[]`

**Corollary 3.2 (close far count).** *For `b,c` far and close (`1 <= cyc(b,c) <= 30`),*
```
    |N(b) union N(c)| <= 91,
    X_{b,c} := |(N(b) union N(c)) cap Far \ {b,c}| <= 89,
```
*with the exact statistics over the `9705` close far pairs: max `89` (at `(100,130)` and `(309,339)`), min `30` (at `(31,32)`), mean `71.393611540443...`.*

The `T2` count (far `c` close to a near pair) is at most `60`, and the `T3` count (far `c != b` close to a near origin `a` or a far `b` close to `a`) is at most `59`; both maxima are exact (`(30,370)` and `(370,340)`). The failed note's uniform `60` for T4 regressed the audited R-O5S3N-1; the exact per-pair count is `X_{b,c}`.

## 4. The sharp per-origin mass

**Theorem 4.1 (sharp mass; proved here).** *Let `c` be outside `W(D)`. Then `P[O_c | W(D)] <= kappa_C(c)`, and for `c` far from the unique `C` this is `1/60`, attained.*

*Proof.* The bound is Corollary 2.4. For attainment take the all-`A` word (`C` at `0`), the close far pair `(60,84)` and `d = 100`, and condition on the alignment windows `M_0(84) = [84,99]` and `M_15(60) = [45,60]` (a hit fixes one of the 16 alignment windows, not the whole 31-position window). `[84,99]` matches `Z` at all 15 positions `[85,99]`, so `r_- >= 15`, and `P[O_100 | M_0(84) M_15(60)] = P(read[100] = C) = 1/60`. `[]`

**Proposition 4.2 (sharp unconditioned far mass).** *With `D = empty` and `c` far,*
```
    P[O_c] <= M_16 := (1/60) P(r_- + r_+ >= 16 at q = 19/20) = p_loc/57 = 0.013512660879659473,
```
*and `M_16` is attained on the all-`A` word at any far origin.*

*Proof.* `q(0) = 1/60` and `q(u) <= 19/20`; the staircase is monotone in each `q(u)` (raising one `q(u)` is a coupling that can only turn disagreements into agreements, and the union event is increasing in the agreement indicators). On the all-`A` word every other factor is exactly `19/20`. The closed form is `M_16 = (1/60)(7/4)(19/20)^15 = p_loc/57`. `[]`

At `F1_140` the exact values are: `P[O_0] = p_loc = 0.770221670140589`; max over `c != 0` of `P[O_c]` is `0.008115914570811786` at `c = 2`; max over far `c` is `0.008114490742530204`, attained at every far `c` in `[31,125]` (in particular at `c = 100` and `c = 125`: for all these `c` the window `[c-15,c+15]` lies in the `A`-run, so the value is the same); min over far `c` is `7/12538266255360000000000000000 = 5.58...e-28`; mean over far `c` is `0.002382810183397795`.

## 5. Corrected mass-replaced bound and the required constant

### 5.1 The corrected table

With the audited decomposition `S_3 - Triple_far = T1 + T2 + T3 + T4` (I-S3N) and the repaired mass `1/60`:
```
    T2 <= T2_disjoint + NNSUM * 60 * (1/60),
    T3 <= Sigma0_near (FFFAR_sum + FFCLOSE_sum) + NFCLOSE S_far + NFCLOSE * 60 * (1/60),
    T4 <= p_loc FFCLOSE_sum S_far + p_loc FFCLOSE_sum * 89 * (1/60).
```
The first "mass" term of each line is the only one affected by the repair (`60 * (1/60) = 1`). The per-origin factor `1/60` is justified for every close origin: if `c` is outside the fixed windows, `P[O_c | W(D)] <= kappa_C(c) = 1/60` (Corollary 2.4, since `c` far means `Z[c] != C`); if `c` lies inside a fixed alignment window of an origin `d != c`, the fixed letter at `c` is `Z[c-d]`, which is not `C` (the unique `C` of `Z` is at `0`), so `P[O_c | W(D)] = 0 <= 1/60`. Hence each of the `60` (or `X_{b,c}`) close origins contributes at most `P_3/60`, and the replacements `60*(1/60)` and `89*(1/60)` are valid. All table entries are **truncations** of the exact values, so the exact value is less than `10^-17` above its display; every strict conclusion below is robust at `+-1e-9`. Using the audited displays `NNSUM = 0.004772077715`, `NFCLOSE = 0.017251918822`, `FFCLOSE_sum = 0.077316078224`, `S_far = 0.807772652171`, `Sigma0_near = 0.168674284541`, `T2_disjoint = 0.002894131396569749`, `T1 = 0.000011299202894421`, `FFFAR_sum = 0.163989460451`, `Triple_far = 0.006261562929628340`:

| term | corrected value |
|---|---:|
| `T1` | `0.000011299202894421` |
| `T2` | `0.007666209111569749` |
| `T3` | `0.07188958613567196` |
| `T4` | `0.136436550288035563` |
| `S_3 - Triple_far` | `0.21600364473817169` |
| `S_3` | `0.22226520766780003` |

The T4 entry splits into the exact disjoint part `p_loc FFCLOSE_sum S_far = 0.048103280588727724` and the close-mass part `(89/60) p_loc FFCLOSE_sum = 0.088333269699307839`.

### 5.2 What the repair does

The corrected bound is `0.22226520766780003`, i.e. **worse** than the failed packet's `0.172281859845` (every repaired mass is at least `mu*`), and much better than the merged audited count bound `S_3 <= 5.735236596196`. The window needs `S_3 < 0.068582396570...`; the shortfall is a factor of about `3.2`.

### 5.3 The constant that would be needed

Even with all disjoint parts discarded (`D = 0`), a closing argument of this shape would need a per-origin mass `M` with `M * W < budget`, where `W = 60 NNSUM + 60 NFCLOSE + sum_{b<c} P[O_0 O_b O_c] X_{b,c}` is the mass weight. Since `P[O_0 O_b O_c] = p_loc P[O_b O_c]`, `sum_{b<c} P[O_b O_c] = FFCLOSE_sum` and `30 <= X_{b,c} <= 89`:
```
    W in [3.107955359172293378, 6.621435974178470356],
    M needed <= 0.020052036287205380   (X >= 30, rigorous)
              = 0.011182703986839298 (if the X-weighted mean is the unweighted mean 71.393611540443...)
              = 0.009411981613077438 (if X = 89 throughout)
              = 0.011758656327580273 (T4 close-mass alone).
```
The sharp context-free mass is `1/60 = 0.016666666666666666`: above the mean-count and T4-only thresholds, below the fully optimistic `X >= 30` one. The exact `X`-weighted pair mass (an exact joint quantity not computed here) decides between them. What is established: unless the weighted count sits near its minimum `30`, the required mass is strictly below the sharp uniform bound, and since `1/60` is attained no uniform-mass proof can go below it. This is a statement about this decomposition, not a lower bound on `S_3`.

### 5.4 The exact route at `F1_140`

A cyclic trace DP over the read automaton (external to this note, `x10-o5-massbound-506.md` §4) reports the exact `S_3 = 0.066372967749...` at `F1_140`, below the window end `0.068582396570...`; the audit of that packet independently reproduced the value while failing its item 1. So the window is decided at `F1_140` by exact computation, but the computation is word-specific and gives no uniform bound over `B >= L` or over `RES'''`. It is cited here with its provenance and is not used as a premise.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o5_massfix.py` (standard library only, exact `Fraction`/integer arithmetic, no numpy, no randomness, one process, about `4` s, peak memory well under `1.5` GB):

* `[0]` word, channel and `Z`-coordinate conventions;
* `[E]` exhaustive validation of the union/run identity and of the staircase probability against the literal definition, on short words and all reads, with a caught threshold mutation;
* `[U]` exact staircase at `F1_140`: `P[O_0] = p_loc` (audited fraction), `P[O_100]` and its ratio to `mu*`, the union bound at `c = 100` (its maximum term is `mu*` and its sum is below `16 mu*`, since the offsets `j >= 2` reach `Z(-2) = T`), exact far max/min/mean;
* `[C]` exact counts: `91`, `X_{b,c}` max/min/mean, T2 `60`, T3 `59`, `9705` pairs;
* `[M]` sharpness: `M_16 = p_loc/57` and attainment of `1/60`;
* `[T]` the corrected table, the window budgets, the required constants and a `+-1e-9` robustness pass;
* `[P]` note pins by exact decimal strings and semantic mutations.

## 7. Honesty

**Proved here:** Theorem 2.2, Corollaries 2.3-2.4, Proposition 2.5, Theorem 3.1, Corollary 3.2, Theorem 4.1, Proposition 4.2, and the table of Section 5.1 from the audited displays.

**Computed exact:** the `F1_140` staircase values, the counts and their witnesses, `M_16`, the corrected table and the required constants.

**Imported audited:** the Section 1 table.

**Context, not used:** the failed mass packet and its audit (not merged), and the trace-DP `S_3` cited in Section 5.4.

**Open:** a uniform upper bound on `S_3`; the window uniformly; `K > K_req` on the band; `Q <= (7/30-s)/2`; `Psi_0 > s` on `RES'''`; `RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)` on `U \ E_16`; `B > L`; composition into `X10'`. O5 stays **OPEN**; no milestone is completed.

## Ledger

- **Question.** Repair the failed mass bound of the O5 close-overlap packet: Lemma 2.2's union-over-offsets step and Lemma 2.3's count (R-O5MB-1, R-O5MB-2), or prove them false and produce a corrected structural bound, with the sharpest correct upper bound on the close-overlap 4-way hit probability and the constant that closing the `S_3` near-involved window would need.
- **Result.** Lemma 2.2 is repaired to an exact equality: `P[O_c | W(D)] = P(r_- + r_+ >= 16)` (Theorem 2.2), with correct corollaries `min(1, sum_j prod_j)` and `kappa_C(c)`. Lemma 2.3 is repaired: `|N(x) union N(y)| = 61 + cyc(x,y) <= 91` for close pairs and `X_{b,c} <= 89` (exact max `89`, min `30`, mean `71.393611540443...`). The sharp close-overlap mass is `1/60` in the far geometry (attained), `M_16 = p_loc/57` without conditioning. The corrected mass-replaced bound is `S_3 <= 0.22226520766780003`, worse than the failed `0.172281859845` and far from the window `0.068582396570...`. Closing would need an `X`-weighted mass of at most `0.020052036287205380` (rigorous bracket) and `0.011182703986839298` if the `X`-weighted mean equals the unweighted mean count `71.393611540443...` (the weighted mean is not determined by the record), below the sharp `1/60` in the latter case; so a uniform-mass proof is at best marginal and realistically needs exact joints.
- **Epistemic class.** Proved structural lemmas from the literal read law plus exact finite computation at `F1_140`; unaudited; not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; #506 scope lock; slice `B = L`; `L >= 400`; `S in SING`; Definition P/V; Section 1 imports in repaired/audited form.
- **Evidence.** Sections 2-5; `verify_506_x10_o5_massfix.py`.
- **Failed approaches.** Bounding the offset union by its largest term (R-O5MB-1, refuted exactly); a uniform count `60` for the T4 close origins (R-O5MB-2, exact max `89`); improving the constant `mu*` (the exact mass is larger, not smaller); closing the window with any uniform mass `>= 1/60` under this decomposition.
- **Recommended next packet.** Exact multi-origin joints for the close terms (a restructured moment/trace DP that accumulates `X`-weighted pair masses), or a different decomposition that does not overcount close pairs; alternatively extend the exact trace DP to a certified family of words and study the margin.
- **Branch and commit.** `research/506-s50-o5massfix-20261223`, based on `origin/optimal-noisy`; signed commits per `AGENTS.md`.
