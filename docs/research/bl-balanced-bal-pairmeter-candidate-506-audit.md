# Audit: BAL all-subsets pair-meter budget obstruction note (bl-balanced-bal-pairmeter-candidate-506)

Status: **independent audit note; PASS with one minor repair noted; no closure claim.**
Issue #506 milestone 2, exactly `epsilon = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
Branch `research/506-s51-bl-balanced-bal-meter5-audit-20261231`, based on
`origin/optimal-noisy`.

Audited target: commit `eaff289d4` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_bal_meter5_506`
(note `docs/research/bl-balanced-bal-pairmeter-candidate-506.md`, verifier
`docs/research/verify_506_bl_balanced_bal_pairmeter_candidate.py`).

Cited/imported sources checked at audited scope:
[bal-meter-pair-506.md](bal-meter-pair-506.md) (pair meter/mean identity/cost),
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) (BAL combined-pair
budget obstruction; route-A lower-bound form),
[bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md)
(algebraic balance obstruction, different mechanism),
[bl-balanced-meters-bal-two-506.md](bl-balanced-meters-bal-two-506.md) (synthesis),
[bl-balanced-mapv3-status-506.md](bl-balanced-mapv3-status-506.md) (status; BAL open),
[bal-meter-506.md](bal-meter-506.md) (Lemma PM / Proposition BAL-PM/BAL-OB, imported),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock).

## 0. Verdict

| # | Check | Verdict |
|---|---|---|
| 1 | Scope lock (epsilon=1/20, primitive circular singleton, unknown h>=L>=2, n iid reads length L, no h/B to estimator, N_A <= C N*(B,L,delta), O(nL) word-RAM) matches #506 M2 | **PASS** |
| 2 | BAL witness arithmetic (L,h,p,m, tail structure as imported, f/n/delta counts, budget) is internally consistent | **PASS** |
| 3 | Lemma CPU partition of unity / complement identity is correct | **PASS** |
| 4 | Lemma ULB formula is algebraically correct as a lower bound on the proxy Bernstein sufficient count's variance term (sufficient count >= variance term; 3*V2/m is the Lemma-PM/CMB variance upper-bound proxy; range term nonnegative) | **PASS** (scope-limited; see §3) |
| 5 | Lemma BLIND (delta_Q==0 => mean n_Q/p, no length signal) is correct | **PASS** |
| 6 | Exhaustive 2^16 subset computation: max |delta_Q|=52, zero-delta count/identity, best nonzero-delta subset Q*=Sigma^2\{AA,CC}, V2(Q*)=1.0403400438619326, ratio 9848.27 (m) / 9828.57 (L), AC+CA ratio 10536.52 | **PASS** |
| 7 | Original verifier passes default and `--mutate` (7/7) | **PASS** |
| 8 | No M2/BAL closure claim; obstruction scoped to this certificate family only | **PASS** |

**Overall verdict: PASS.** The obstruction claim is defensible at the stated
scope. One minor prose arithmetic inconsistency is noted (R-BALPM-1); it does
not change the obstruction, ratios, or scope.

## 1. Independent recomputation

Independent stdlib recomputation (audit verifier, no shared code with original)
confirms:

- `m = p*floor((L-1)/p)=998`, budget `c_B*h^4/L = 11,904,761.904761905`.
- pair deltas `AA=CC=+26`, `AC=CA=-26`, others 0; `sum f = h`, `sum n = p`.
- partition of unity `sum_{a,b} M(a,y1)M(b,y2)=1` for all 16 symbol pairs.
- exhaustive over all 65536 subsets: `max |delta_Q|=52`, 24576 zero-delta
  subsets, 40960 nonzero-delta subsets.
- every zero-delta subset satisfies `p*f_Q == n_Q*h` and `f_Q/h == n_Q/p`.
- best (smallest-ratio) nonzero-delta subset is
  `Q* = Sigma^2 \ {AA,CC}` (14 pairs), `delta=-52`,
  `V2(Q*) = 1.0403400438619326`,
  `Bcert_m(Q*) = 54*V2*ln(8192)*h^4/(m*delta^2) = 117,241,314,010.93`,
  `Bcert_L(Q*) = 54*V2*ln(8192)*h^4/(L*delta^2) = 117,006,831,382.91`,
  ratios `9848.2704` (m) and `9828.5738` (L) over budget.
- `AC+CA`: `V2=1.1130441254945858`, `delta=-52`, ratio `10536.5160` (m).
- global min `V2` over nonzero-delta subsets is `1.0198396542130885`
  (attained at 15-pair complements missing one of AA/CC and containing the
  other, delta +/-26), giving threshold `|delta| >= 5104.191`.
- threshold at `Q*` is `5155.237`.

## 2. Original verifier

Ran in audited worktree:
`python3 -I docs/research/verify_506_bl_balanced_bal_pairmeter_candidate.py`
-> `OK: 7 blocks passed`.
`python3 -I docs/research/verify_506_bl_balanced_bal_pairmeter_candidate.py --mutate`
-> `OK: --mutate caught 7 block mutations`.

## 3. Findings

### R-BALPM-1 (minor, prose arithmetic inconsistency)

The note states (Proposition BAL-ALLQ item 3/4):
`Bcert_m(Q*)=117,262,272,845` and `Bcert_L(Q*)=117,027,207,284`.
The formula stated in the same note gives
`Bcert_m(Q*) = 54*1.0403400438619326*ln(8192)*5000^4/(998*52^2) = 117,241,314,010.93`
and `Bcert_L(Q*) = 117,006,831,382.91`. The ratios in the note (9848.27 and
9828.57) are correct and match the formula/computation. The original verifier
pins the ratios and V2 (and checks `b_m > 1.17e11`) but does not pin the
absolute b_m/b_l numbers, so it does not catch this transcription error.

Impact: none on the obstruction. The obstruction is ratio-based and the ratio
is correct. Repair recommendation: correct the two absolute numbers in the
note (or state them as ~1.17241e11 / ~1.17007e11 consistent with ratios).

### R-BALPM-2 (minor, prose factor)

In Lemma ULB the note says "When `n_Q==0` (route A), `delta_Q=p*f_Q` and this
is exactly the route-A precision `f_Q/(3h^2)`." The margin is
`|delta_Q|/(3h^2)=p*f_Q/(3h^2)`; for `p=2` this is `2*f_Q/(3h^2)`, not
`f_Q/(3h^2)`. The formula used everywhere is the `delta_Q` form, so the
obstruction and all computed numbers are unaffected. Repair recommendation:
write `p*f_Q/(3h^2)`.


### Scope note (not a defect)

The note's "lower bound on Lemma-PM/Lemma-CMB Bernstein sufficient count" is
correctly read as: the proxy-based Bernstein sufficient count is >= its
variance term >= 117M. The variance proxy `3*V2(Q)/m` is the imported
Lemma-PM/CMB upper bound (so the proxy sufficient count is itself a sufficient
certificate count). This is an obstruction to that certificate/proxy family,
not a universal lower bound on all possible Bernstein certificates with a
tighter variance bound. The note's scope text already states this
("obstruction to this certificate family only"; remaining gap includes
non-Bernstein/non-pointwise certificates). No repair needed.

## 4. Audit verifier

Independent audit verifier:
`docs/research/verify_506_bl_balanced_bal_pairmeter_candidate_audit.py`.
It independently recomputes witness arithmetic, partition of unity, exhaustive
all-subsets obstruction, best/min-V2 candidates, AC+CA comparison, zero-delta
blindness, and the R-BALPM-1 numeric check. `--mutate` exits 1 if any mutation
is not caught.

## 5. Conclusion

PASS. The all-subsets pair-indicator-average Bernstein-certificate obstruction
on the BAL witness is mathematically/arithmeticly defensible at the stated
scope. No BAL closure, no XREP-RM closure, no M2 closure.
