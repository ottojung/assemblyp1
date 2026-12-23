# Independent audit: x10-o5-massfix-506 (O5 close-overlap mass repairs, `B = L`, `eps = 1/20`)

Status: **independent audit research note; every packet item passes after
the repairs R-O5MF-1--R-O5MF-6 (applied on this audit branch). No closure is
claimed, no general lower bound is proved, the universal O5 statement stays
OPEN, and it is not Lean-checked. O5 stays OPEN.**

Session 51, 2026-12-23, branch `research/506-s50-o5massfixaudit-20261223`,
based on `origin/research/506-s50-o5massfix-20261223` at
`22d513902f9c4b6de965fdb2ab2999dfe7b12a81` (note
[x10-o5-massfix-506.md](x10-o5-massfix-506.md), verifier
[verify_506_x10_o5_massfix.py](verify_506_x10_o5_massfix.py)), with
`origin/optimal-noisy` merged first (already an ancestor of the target tip, so
the merge is a no-op). Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2) at the slice `B = L` of the `X10'` branch; the estimator is blind
to `h` and `B`, the target is `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, and no `B > L` claim is made or audited here.

Context read first on `origin/optimal-noisy`: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O5/E23
section of [m2-gap-map-506.md](m2-gap-map-506.md) (E23 OPEN); the target note
and verifier; [x10-o5-s3near-506.md](x10-o5-s3near-506.md) with
[x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md) (R-O5S3N-1..3);
[x10-o5-s3ub-506.md](x10-o5-s3ub-506.md) with
[x10-o5-s3ub-506-review.md](x10-o5-s3ub-506-review.md) (R-O5S3-1..2);
[x10-o5-order3c-506.md](x10-o5-order3c-506.md) with
[x10-o5-order3c-506-review.md](x10-o5-order3c-506-review.md)
(R-O5O3C-1..4); [x10-o5-order4-506.md](x10-o5-order4-506.md) with
[x10-o5-order4-506-review.md](x10-o5-order4-506-review.md) (R-O5O4-1..5);
[x10-o5-orderk-506.md](x10-o5-orderk-506.md) with
[x10-o5-orderk-506-review.md](x10-o5-orderk-506-review.md) (R-O5O5-1..3);
[x10-o5-mass-506.md](x10-o5-mass-506.md) with
[x10-o5-mass-review-506.md](x10-o5-mass-review-506.md). The unmerged
`x10-o5-massbound-506.md` and its FAIL audit `x10-o5-massbound-506-review.md`
(branch `origin/research/506-s50-o5massboundaudit-20261223` at `0405b095`,
R-O5MB-1/R-O5MB-2) were read from that branch as context only; they are not
merged into `optimal-noisy` and are not linked here. Only repaired/audited
forms are used as imports, and this audit re-opens no imported statement.

Independent verifier (this audit):
[verify_506_x10_o5_massfix_audit.py](verify_506_x10_o5_massfix_audit.py) (my
own code, no shared code, no repository module imported, Python standard
library only, no numpy, exact `Fraction`/integer arithmetic, no randomness,
one process). Result: `OK: x10-o5-massfix audit: 176 checks passed`, about
`0.4` s, `16` MB peak memory (well under `1.5` GB). It checks the
union/run identity exhaustively on short circular words, the conditional
staircase against direct enumeration of every read under fixed-letter
conditioning, the `F1_140` per-origin values by **two** independent exact
formulas (the run-length sum and inclusion-exclusion over the 16 offset
events grouped by `(min,max)`), the close-origin counts and statistics, the
sharp masses, the corrected table and the document pins.

Target verifier rerun: `python3 docs/research/verify_506_x10_o5_massfix.py`
=> `ALL CHECKS PASSED (1017 checks)`, `3.4 s` before the repairs; `ALL CHECKS
PASSED (1018 checks)`, `3.3 s` after R-O5MF-3. It imports only `fractions`,
`pathlib`, `itertools`, `re`; numpy is not involved.

## 0. Verdicts

AUDIT-STATUS: <<Independent audit `o5massfixaudit-20261223` (2026-12-23), [x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) §0. Verdicts: item 1 **PASS with repair** R-O5MF-1 (the fixed set `W(D)` of Theorem 2.2 is the union of the fixed alignment windows, not the 31-position span of Section 0; the equality `P[O_c | W(D)] = P(r_- + r_+ >= 16)` and the corollaries `min(1, sum_j prod_j)` and `kappa_C(c)` are correct); item 2 **PASS** (`|N(x) union N(y)| = 61 + cyc(x,y)`, `X <= 89` with exact max 89, min 30, mean 138575/1941, the attained sharp mass 1/60 and `M_16 = p_loc/57` are independently reproduced); item 3 **PASS with repairs** R-O5MF-2 (the close-origin mass factor 1/60 also needs the case where `c` lies inside a fixed alignment window: the fixed letter is then not `C`, so the probability is 0), R-O5MF-5 (the 0.011182... threshold assumes the `X`-weighted mean equals the unweighted mean, which the record does not determine; only `X >= 30` is rigorous) and R-O5MF-6 (the table displays are truncations; all strict conclusions are robust at 1e-9); the corrected `S_3 <= 0.22226520766780003` and the window end 0.068582396570... are reproduced exactly and do not close the window; item 4 **PASS** (O5/E23 stay OPEN, exactly eps = 1/20, no numpy, no axiom/sorry/admit); item 5 **PASS with repairs** R-O5MF-3 (the packet verifier's `prods` used the wrong anchor alignment `Z(s)` instead of `Z(s-j)`: its `sum_j prod_j = 16 mu*` is false for the actual `M_j`, whose sum is below `16 mu*` although its maximum is `mu*`; the verifier and the note's Proposition 2.5 proof sentence are repaired, 1018 checks) and R-O5MF-4 (the far maximum is attained on every far `c` in `[31,125]`, not only at 100 and 125). Independent verifier `verify_506_x10_o5_massfix_audit.py` (my own code, stdlib only, no repository module imported, 176 checks, 0 failed, 0.4 s): the union/run identity exhaustively, the conditional staircase against direct enumeration, and every exact `F1_140` value by two independent formulas (run sum and inclusion-exclusion) are reproduced. O5 stays **OPEN**; no milestone or lower bound is claimed.>>

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | Repaired Lemma 2.2 exact equality and the corollaries `min(1, sum_j prod_j)`, `kappa_C(c)` | **PASS with repair R-O5MF-1** |
| 2 | Repaired Lemma 2.3 counts, `X_{b,c} <= 89`, sharp mass `1/60`, `M_16 = p_loc/57` | **PASS** |
| 3 | Corrected `S_3 <= 0.22226520766780003`, window `0.068582396570...`, required-mass thresholds | **PASS with repairs R-O5MF-2, R-O5MF-5, R-O5MF-6** |
| 4 | O5/E23 OPEN, no upgrade, exactly `eps = 1/20`, no numpy, no axiom/sorry/admit | **PASS** |
| 5 | Verifier reruns with pinned checks; independent audit verifier | **PASS with repairs R-O5MF-3, R-O5MF-4** |

### Item 1: the exact union over the anchor offsets (PASS with repair R-O5MF-1)

The proof of Theorem 2.2 is correct. `O_c` is `union_{j=0}^{15} M_j` with
`M_j = {read[c+u] = Z[u] : u in [-j, 15-j]}`, every `M_j` contains `u = 0`, so
`O_c` forces `read[c] = Z[0] = C`; given that, the agreements around `c` are
the maximal run `[-r_-, r_+-1]`, and `M_j` holds iff `[-j, 15-j]` lies in it,
i.e. `j <= r_-` and `j >= 16 - r_+`, which has an integer solution in
`[0,15]` exactly when `r_- + r_+ >= 16` (the caps `r_- <= 15`, `r_+ <= 16` are
inactive in that equivalence). The evaluation by the independent factors
`P(r_- = i)`, `P(r_+ - 1 = j)` is the exact convolution.

Independently checked: the union/run identity on every read of every circular
word of length 5 and 6 over two letters at `w = 2, 3` (`[A]`, with the
mutation `w -> w-1` caught), and the conditional probability identity against
direct enumeration of all reads on `AABABBA` for four fixed-letter
conditionings and `w = 2, 3` (`[B]`). My `[C]` reproduces `P[O_100]` by both
the run sum and the inclusion-exclusion formula, exactly the Fraction
`1526124681847463510519645953/188073993830400000000000000000`, and
`p_loc = (7/4)(19/20)^16`.

- **R-O5MF-1 (notation of `W(D)`; applied).** Section 0 defines
  `W(d) = [d-15, d+15]` (31 positions), while Theorem 2.2 uses `W(D)` as a set
  of positions with fixed letters and `q_c(u) = 1/0` "if `c+u in W(D)` and the
  fixed letter equals/ differs from `Z[u]`". A hit fixes one of the 16
  alignment windows `[d-j, d-j+15]` (16 positions), not the whole 31-position
  span, so the second reading is the only one under which `q_c` is defined.
  Section 2 now says so explicitly. The equality itself is unaffected (it is
  a statement about fixed letters on any set of positions).

Corollary 2.3 (`P <= min(1, sum_j prod_j)`) and Corollary 2.4
(`P <= kappa_C(c) = 19/20` if `Z[c] = C`, `1/60` otherwise, for `c` outside
the fixed positions) are correct: the first is the union bound, the second is
`O_c => read[c] = C`. Proposition 2.5 is also correct: at `F1_140`,
`c = 100`, every factor is `19/20` except `u = 0`, so every offset term is
`mu*` and the maximum is `mu*` (see also item 5: the offsets `j >= 2` are
*smaller*, because they reach `Z(-2) = T`).

### Item 2: close-origin counts and sharp masses (PASS)

Independently reproduced exactly: `N(x)` is the circular interval
`[x-30, x+30]` of 61 origins, so two intervals at distance `t <= 60` have
union `61 + t` (checked on every close pair, not only the far ones), the
maximum `91` is `N(100) union N(130) = [70,160]`, and `X_{b,c} <= 61 + t - 2
<= 89`; over the 9705 close far pairs the exact maximum is 89 (at `(100,130)`
and `(309,339)`), the minimum 30 (at `(31,32)`) and the mean
`138575/1941 = 71.393611540443...`. The T2 close count has exact maximum 60
at `(30,370)` and the T3 count exact maximum 59 at `(370,340)` (930 near-far
close pairs). The sharp mass is also reproduced: `M_16` with `q(0) = 1/60`
and `q(u) = 19/20` equals `p_loc/57` exactly by both formulas (and is below
`1/60`), and conditioning on the two disjoint alignment windows
`M_0(84) = [84,99]`, `M_15(60) = [45,60]` at the all-`A` word gives
`r_- = 15` and `P[O_100 | W] = P(read[100] = C) = 1/60`, so `1/60` is
attained.

### Item 3: corrected table and required masses (PASS with repairs R-O5MF-2, R-O5MF-5, R-O5MF-6)

Independently recomputed from the audited displays: `T2 =
0.007666209111569749...`, `T3 = 0.07188958613567196...`, `T4` disjoint
`0.048103280588727724...`, `T4` mass `0.088333269699307839...`, total
`0.21600364473817169...` and `S_3 <= 0.22226520766780003...`. The window end
`0.0685823965707656` is exactly `S_2 - 0.2529485871470254`, i.e. the upper
end of the R-O5S3N-2 bracket `S_2 - K_req in [0.0685823965707651,
0.0685823965707656]`; the conservative R-O5S3-1 form is
`S_2 - 0.2529485873560845 = 0.0685823963617065`. The budget
`0.0623208336411372...` and the required masses `0.020052036287205380`
(`X >= 30`), `0.009411981613077438` (`X = 89`), `0.011182703986839298`
(unweighted mean) and `0.011758656327580273` (T4 mass alone) are all
reproduced, with `M_89 < M_mean < M_T4 < 1/60 < M_UB`. The corrected bound
does not close the window, and the T4 mass term alone already exceeds the
budget. Repairs:

- **R-O5MF-2 (mass factor at close origins; applied).** The table replaces
  the close-origin count factor by `60*(1/60)` (T2, T3) and `89*(1/60)`
  (T4). Corollary 2.4 bounds `P[O_c | W(D)]` by `1/60` only for `c` outside
  the fixed set; for `c` inside a fixed alignment window of an origin
  `d != c` the fixed letter at `c` is `Z[c-d]`, which is not `C` (the unique
  `C` of `Z` is at 0), so `P[O_c | W(D)] = 0`. The note now states this
  case, which is needed for the replacement to be valid for all 60 (or
  `X_{b,c}`) close origins. The numerical table is unchanged.
- **R-O5MF-5 (weighted mean; applied).** `W = 60 NNSUM + 60 NFCLOSE +
  sum P[O_0 O_b O_c] X_{b,c}` lies in the rigorous bracket
  `[3.107955359172293378, 6.621435974178470356]` because `30 <= X <= 89`.
  The threshold `0.011182703986839298` is what the requirement would be at
  the **unweighted** mean `138575/1941`; the `X`-weighted mean is not
  determined by the record. The note and its ledger now say so; only the
  `X >= 30` threshold is rigorous.
- **R-O5MF-6 (truncated displays; applied).** Every entry of the table is a
  truncation of the exact value, so the exact value can be up to `10^-17`
  above its display (for an upper bound, the display is the optimistic
  side by that amount). A sentence in Section 5.1 now records the
  convention; every strict conclusion is unaffected (margins `>= 2.2e-3`,
  and the note's `+-1e-9` robustness pass).

### Item 4: status, scope and hygiene (PASS)

O5/E23 stays OPEN: the note repeats "O5 stays **OPEN**", "no milestone is
completed" and "no general lower bound is claimed" in status, result,
honesty and ledger, and does not touch the gap-map label. Exactly
`eps = 1/20` is stated throughout and no other noise rate appears. The
branch changes only `docs/research/x10-o5-massfix-506.md` and
`docs/research/verify_506_x10_o5_massfix.py` (no Lean file, no
`AssemblyP1` change), so no axiom, `sorry` or `admit` is introduced, and the
verifier imports no numpy (only `fractions`, `pathlib`, `itertools`, `re`).

### Item 5: verifiers (PASS with repairs R-O5MF-3, R-O5MF-4)

Target verifier reruns as `ALL CHECKS PASSED (1017 checks)` in 3.4 s (1018
after R-O5MF-3). Its exact checks are pinned and non-vacuous: the `p_loc`
fraction and closed form, the exhaustive union/run comparison with a caught
mutation, the exact `P[O_100]` fraction, the ratio fraction, the far
max/min/mean fractions, the count witnesses and the table pins. Two repairs:

- **R-O5MF-3 (anchor alignment in `prods`; applied to the verifier, Section 6
  and the Proposition 2.5 proof of the note).** The packet verifier computed
  `prod_s K(Z(d-j+s), Z(s))`, which is the pattern `Z[0..15]` at the window
  `[d-j, d-j+15]`; the offset-`j` event of Theorem 2.2 is
  `M_j = {read[c+u] = Z[u] : u in [-j, 15-j]}`, whose probability is
  `prod_{u=-j}^{15-j} K(Z(d+u), Z(u))`. The two differ for `j >= 1`. With the
  correct alignment the maximum term is still `mu*` (at `j = 0, 1`), but the
  sum is **not** `16 mu*`: it is about `0.015581`, because for `j >= 2` the
  window reaches `Z(-2) = T`, a second mismatch. The repaired verifier
  checks the maximum, the two attaining offsets, `sum < 16 mu*` and the
  strict union bound. The note's Proposition 2.5, a `max`, was correct, but
  its proof sentence "hence every `j` gives `mu*`" was not: for `j >= 2` the
  term is smaller. The sentence is corrected to say that `j = 0, 1` attain
  `mu*` and the maximum is `mu*`.
- **R-O5MF-4 (far maximizers; applied to the note).** `P[O_c]` is constant
  on the far origins `c in [31,125]` (the window `[c-15, c+15]` lies in the
  `A`-run, so only `Z(u)` matters), so the maximum `0.008114490742530204` is
  attained at all 95 of them, not only at `c = 100` and `c = 125`. Section 4
  now says so.

Independent audit verifier: [verify_506_x10_o5_massfix_audit.py](verify_506_x10_o5_massfix_audit.py),
my own code, no shared code, stdlib only, 176 checks, 0 failed, 0.4 s.

## Recorded observations (not repairs)

- The packet verifier's `[E]` probability-form test includes `ABBA` at
  `w = 3`, where the 5 window positions are not distinct mod 4; the
  independence assumption behind `run_prob` is then not the enumerated law.
  The test passes, but it does not validate the formula in general; my
  exhaustive `[B]` uses only lengths `>= 2w-1`.
- The `[P]` pins `"91"`, `"89"`, `"59"`, `"30"` are substring pins; the
  exact witnesses are pinned in `[C]` (`Xmap[(100,130)] == 89`, etc.).
- The window end depends on the last digits of the imported `P` display;
  the note consistently uses the larger (conservative) end
  `0.0685823965707656` for its budgets and the smaller R-O5S3-1 value only
  for the non-emptiness check.

## Recorded limitations of this audit

The imported exact sums (`NNSUM`, `NFCLOSE`, `FFCLOSE_sum`, `S_far`,
`Sigma0_near`, `T2_disjoint`, `T1`, `FFFAR_sum`, `Triple_far`, `S_2`,
`K_req`) are not recomputed here from the read model; they are audited
imports (I-S3N, I-O3C, I-O4) and this audit checks only their arithmetic use
and internal consistency. The trace-DP `S_3 = 0.066372967749...` of Section
5.4 is context only and is not reproduced here.

## Files

- [x10-o5-massfix-506.md](x10-o5-massfix-506.md) (R-O5MF-1, R-O5MF-2,
  R-O5MF-3, R-O5MF-4, R-O5MF-5, R-O5MF-6 applied)
- [verify_506_x10_o5_massfix.py](verify_506_x10_o5_massfix.py) (R-O5MF-3
  applied)
- [verify_506_x10_o5_massfix_audit.py](verify_506_x10_o5_massfix_audit.py)
  (independent audit verifier, 176 checks)
- [x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) (this review)
- [m2-gap-map-506.md](m2-gap-map-506.md) (E23 audit status appended; O5
  remains OPEN)

## Required checks

- `python3 docs/research/verify_506_x10_o5_massfix.py` => `ALL CHECKS PASSED (1018 checks)`
- `python3 docs/research/verify_506_x10_o5_massfix_audit.py` => `OK: x10-o5-massfix audit: 176 checks passed`
- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5MF-1..R-O5MF-6 (all applied on this audit branch). The repaired union equality, the exact close counts, the sharp masses and the corrected mass-replaced table are independently reproduced; one packet-verifier check used the wrong anchor alignment and one note sentence listed only two of the 95 far maximizers, both corrected without changing any bound, and O5 remains OPEN (E23).**
