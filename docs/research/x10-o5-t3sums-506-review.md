# Independent audit: x10-o5-t3sums-506 (O5 T3 chain sums, B=L, eps=1/20)

Status: **independent audit research note, PASS with repairs per item (R-O5T3-1
applied on this audit branch); no closure is claimed, no general lower bound is
proved, the universal O5 statement stays OPEN, and it is not Lean-checked. O5
stays OPEN.**

Session 51, 2026-12-23, branch `research/506-s50-o5t3sumsaudit-20261223`, based
on `origin/research/506-s50-o5t3sums-20261223` at
`1f7e3a4e85e4bc4315ccf2d28f03a15c093f9d40` (note
[x10-o5-t3sums-506.md](x10-o5-t3sums-506.md), verifier
[verify_506_x10_o5_t3sums.py](verify_506_x10_o5_t3sums.py)), with
`origin/optimal-noisy` merged first. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. The scope is the one of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2) at the slice `B = L` of the `X10'` branch; the estimator is blind
to `h` and `B`, the target is `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`, and no `B > L` claim is made or audited here.

Context read first on `origin/optimal-noisy`: the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the O5/E23
section of [m2-gap-map-506.md](m2-gap-map-506.md) (E23 OPEN); the target note
and verifier; [x10-o5-joint3-506.md](x10-o5-joint3-506.md) with
[x10-o5-joint3-506-review.md](x10-o5-joint3-506-review.md) (R-O5J3-1..5);
[x10-o5-jointlaw-506.md](x10-o5-jointlaw-506.md) with
[x10-o5-jointlaw-506-review.md](x10-o5-jointlaw-506-review.md) (R-O5JL-1..8);
[x10-o5-massfix-506.md](x10-o5-massfix-506.md) with
[x10-o5-massfix-506-review.md](x10-o5-massfix-506-review.md) (R-O5MF-1..6); and
[x10-o5-joints-506.md](x10-o5-joints-506.md) with
[x10-o5-joints-506-review.md](x10-o5-joints-506-review.md) (R-O5JT-1..2). Only
repaired/audited forms are used as imports, and this audit re-opens no
imported statement.

Independent verifier (this audit):
[verify_506_x10_o5_t3sums_audit.py](verify_506_x10_o5_t3sums_audit.py) (my own
code, no shared code, no repository module imported, Python standard library
only, no numpy, exact `Fraction`/integer arithmetic, no randomness, one
process). Result: `OK: x10-o5-t3sums audit: 68 checks passed` (about 5.8
minutes, peak memory a few tens of MB). It contains two engines written from the
definitions: a run engine for a single origin (`O_sigma` iff some `w`-run of
read positions agrees with the shifted truth `Z[v - sigma]`, no automaton) and
a trie/failure engine over the `w` rotations with a per-origin hit mask for
arbitrary origin sets. Both are validated against exhaustive enumeration of
every read on a short SING word (`AACGTTACA`, `w = 2`, all reads enumerated,
single/pair/triple/quad origins, and the single-anchor moment DP). It then
independently recomputes the `F1_140` record and the chain sums, checks
`T3 = sum_a [P(0,a) F(a) + H(a)]`, verifies `H(1)` by a direct 4-origin sum over
the 338 pairs meeting `N(1)`, checks the window decision and the exact
`S_3` bracket, and pins the repaired note values.

Target verifier rerun after the repair:
`python3 docs/research/verify_506_x10_o5_t3sums.py` => `396 checks, 0 failed`
(`OK`, about 6.6 min, 152 MB peak RSS, as recorded before this audit's
note repair).

## 0. Verdicts

| Item | Claim audited | Verdict |
|---|---|---|
| 1 | Exact T3 chain identity / batched moment DP / pair enumeration | **PASS with repair R-O5T3-1** |
| 2 | S_3 < Window decision at F1_140 only; no uniform/closure claim | **PASS** |
| 3 | Imports at audited scope; stdlib only; no numpy; no new axiom/sorry/admit | **PASS** |
| 4 | Exactly eps = 1/20, B = L only; goal unchanged | **PASS** |

### Item 1: exact T3 chain identity / batching / pair enumeration (PASS with repair R-O5T3-1)

The chain identity is correct at the real parameters (`L = 400`, `w = 16`,
`R = 30`, so far origins have cyclic distance >= 31 from `0` and from `a` when
outside `N(a)`, hence the read windows of `(0,a)` and of a far pair outside
`N(a)` are disjoint and the factorization `P[O_0 O_a O_b O_c] = P(0,a) P2(b,c)`
holds by the audited independence-on-disjoint-sets property (I-Z)). The
moment identity `H(a) = E[1_{O_0 O_a}(C(k,2) + k m_nc + k m_far)]` and the
exact far factorization `E[1 k m_far] = E[1 k] S_m_far` are the same
disjoint-window argument (for `cyc(c,a) >= 61`, `c`'s 31-position window is
disjoint from the union of `0`'s and `a`'s windows and the `k/m_nc` windows).
The bivariate moment DP is the standard pending-mask/AC automaton DP used in the
packet verifier and validated in [A] by exhaustive enumeration on short words.

The independent verifier reproduces exactly (same `Fraction` values):
`p_loc = (19/20)^16*7/4 = 0.770221670140589971...`, `S_far = 0.807772652171853`,
`S_near = 0.247397900402255`, `Sigma0 = 0.790838285790941`,
`Sigma0_near = 0.168674284541243`, `NNSUM = 0.004772077715322`,
`NFCLOSE = 0.017251918822457` (930 pairs), `FFFAR_sum = 0.163989460451466`,
`FFCLOSE_sum = 0.077316078223672` (9705 pairs), `T1 = 0.000011299202894421`,
`Triple_far = 0.006261562929628`, `T2_disjoint = 0.002894131396570`,
`T2_ub = 0.005026827563237`, `T4 = 0.019376637889487`,
`T3_term1 = 0.027022205860813`, `H_sum = 0.010199018699047`,
`T3 = 0.037221224559859137`, `S_3` lower `0.065764855978438875`, `S_3` upper
`0.067897552145106262`. The direct 4-origin check gives `H(1) = 0.000018912454458130`
and confirms the pair count 338 for `H(1)`. All 60 near origins are processed
and all `H(a) > 0`.

- **R-O5T3-1 (DP count; 2026-12-23).** The note stated "`30` DPs replace the
  `930` per-pair DPs" (Theorem 2.3 summary and Section 5). There are `60` near
  origins (`a in {1..30} union {370..399}`), and the verifier computes one
  bivariate moment DP per near origin (`60` entries). The independent audit
  verifier also processes `60` `H(a)` terms. Repaired in the note to `60` DPs.
  The arithmetic/performance claim remains conservative (`60` DPs is still far
  cheaper than `930` per-pair DPs and within budget).

### Item 2: S_3 < Window decision at F1_140 only (PASS)

The decision is exact at the recorded values: `S_3 <= 0.067897552145106262 <
0.0685823965707651 <= Window`, margin `0.000684844425658838 > 0`. The note
states this is at `F1_140` only, uses the imported window lower end, and
explicitly says "no uniform bound over `B >= L` or over `RES'''` is proved;
O5 stays OPEN; no milestone is completed". The context trace-DP value
`0.066372967749` is inside the computed bracket and is labeled context only.
No closure or lower-bound claim is made.

### Item 3: imports / scope / hygiene (PASS)

All imports are audited/repaired forms cited in Section 1 (I-PV, I-Z, I-JL,
I-O3C, I-S3UB, I-S3N, I-MF, I-JT, I-J3). The packet adds no Lean file and no
axiom/sorry/admit. Both verifiers are Python standard library only (`math`,
`fractions`, `decimal`, `itertools`, `collections`, `os`, `sys`, `time`,
`resource` in the packet verifier) with no numpy and no randomness.

### Item 4: eps and goal (PASS)

The note/verifier state exactly `eps = 1/20` throughout (`K(a,a)=19/20`,
`K(a,b)=1/60`, `60` per position). The slice is `B = L` only; `B > L` and
uniform statements are explicitly left open. The #506 goal statement is not
changed.

## Files

- [x10-o5-t3sums-506.md](x10-o5-t3sums-506.md) (R-O5T3-1 applied)
- [verify_506_x10_o5_t3sums.py](verify_506_x10_o5_t3sums.py) (target verifier, rerun OK)
- [verify_506_x10_o5_t3sums_audit.py](verify_506_x10_o5_t3sums_audit.py) (independent audit verifier, 68 checks)
- [x10-o5-t3sums-506-review.md](x10-o5-t3sums-506-review.md) (this review)
- [m2-gap-map-506.md](m2-gap-map-506.md) (E23 audit status appended; O5 remains OPEN)

## Required checks

- `python3 docs/research/verify_506_x10_o5_t3sums.py` => `396 checks, 0 failed` (`OK`, ~6.6 min, 152 MB)
- `python3 docs/research/verify_506_x10_o5_t3sums_audit.py` => `68 checks, 0 failed` (`OK`, ~5.8 min)
- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed`

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5T3-1 (applied on this audit branch). The T3 chain identity, the batched moment DP, the exact F1_140 values, and the window decision are independently reproduced; the DP-count typo is corrected; O5 remains OPEN (E23) and no milestone is completed.**
