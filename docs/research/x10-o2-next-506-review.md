# Independent audit of O2 next-step (full-read branch exploration after sub-read obstruction) (#506 milestone 2, E13, exactly epsilon = 1/20)

Status: **independent audit note.** Session 51, 2026-12-23, branch
`research/506-s50-o2nextaudit-20261223`, based on `origin/optimal-noisy`.
Exactly `epsilon = 1/20` symmetric substitution throughout. No Lean, no
manuscript change, no milestone completion. **`O2` stays OPEN; no leaf is
upgraded; milestone 2 is not claimed complete.**

This audit is independent in the sense that every finite claim was
recomputed by a separate checker
([verify_506_x10_o2_next_audit.py](verify_506_x10_o2_next_audit.py),
written for this audit, sharing no code with
[verify_506_x10_o2_window2.py](verify_506_x10_o2_window2.py) or
[verify_506_x10_o2_constant.py](verify_506_x10_o2_constant.py)) and the
relevant analytical statements were re-derived from the cited notes.
Agreement between a worker and an audit does not promote a claim to a
stronger epistemic class.

Notes read (accepted state): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope lock), the `O2`/`E13` entry of [m2-gap-map-506.md](m2-gap-map-506.md),
[r2-pos-506.md](r2-pos-506.md) with [r2-pos-506-review.md](r2-pos-506-review.md),
[x10-o2-window2-506.md](x10-o2-window2-506.md) with
[x10-o2-window2-506-review.md](x10-o2-window2-506-review.md),
[x10-o1-share-506.md](x10-o1-share-506.md), and [x10-o2-constant-506.md](x10-o2-constant-506.md).
Where a note and its audit disagree, the audited (repaired) statement is used.

Companion checker: [verify_506_x10_o2_next_audit.py](verify_506_x10_o2_next_audit.py)
(standard library only; exact `int`/`Fraction`; certified rational intervals
with explicit remainder bounds for irrational constants; no floating point in
any decision; no randomness; no shared code with the audited verifiers;
`54` exact checks pass).

## 0. Verdicts

AUDIT-STATUS (this audit, for E13 / O2 next-step): **PASS with repairs R-O2NX-1..9** (applied on this audit branch). O2 stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

Gap-map note: E13 in [m2-gap-map-506.md](m2-gap-map-506.md) already carries the
r2-pos audit AUDIT-STATUS (`R-O2P-1..9`, [r2-pos-506-review.md](r2-pos-506-review.md)).
This audit does not replace that entry; it adds an independent next-step audit record.

| # | Item | Verdict | Repairs |
|---|---|---|---|
| 1 | Certified constant brackets (alpha, phi*, mu0, ln2, c*) and window endpoints | **PASS with repairs** | R-O2NX-2 |
| 2 | Pair arithmetic: TV = 49/22500, n_3 >= 190 at u=3, N*(B=1200,L=400,u=3) > 10^5, and Remark 3.2 inequality | **PASS** | -- |
| 3 | Sub-read obstruction scope: excludes only sub-read interfaces; full-read is outside it | **PASS** | R-O2NX-1 |
| 4 | Exact cluster/index counts (L=400, p=6 cluster; near-index count 2(L-3)+1 = 795) | **PASS** | R-O2NX-8 |
| 5 | Gap-map structure: O2 stays OPEN in gap map; no leaf upgraded | **PASS** | R-O2NX-5, R-O2NX-6 |
| 6 | Verifier discipline: exact int/Fraction, certified intervals, no float/randomness, pinned check count, mutation checks | **PASS** | R-O2NX-3, R-O2NX-7, R-O2NX-9 |
| 7 | Scope: O2 OPEN, no leaf upgraded, milestone 2 not complete, exactly epsilon = 1/20, no axiom/sorry/admit | **PASS** | R-O2NX-4 |

No item FAILs.

## 1. Constants and window

- alpha = log_4(20/19) is certified in (37/1000, 1/27) by integer-power bounds.
- phi* = alpha^alpha (1-alpha)^(1-alpha) is certified in (0.853, 0.854).
- mu0 is pinned by the sign of (1+mu)e^{-mu} - 1/2 at 167834/100000 and 167835/100000.
- ln2 is certified in (0.693, 0.694).
- c* = log_4((1-alpha)/alpha) is certified in (47/20, 12/5) using the -CSTAR interval form (R-O2NX-2).
- Window endpoints: phi*/mu0 > 0.508 and phi*/ln2 < 1.232.

## 2. Pair arithmetic (r2-pos / O2 context)

For the pair S,T at L=400, h=1200 (TV = 49/22500):
- TV is exact: 49/22500.
- Two-point test at u=3 gives n_3 >= 190 (certified via 2*3*ln2/TV^2 > 189).
- N*(B=1200,L=400,u=3) lower bound > 10^5 (with c_B = 1/52500).
- The pair does not obstruct at 3 N* (n_u lower bound < 3 c_B h^4 u/L at u=3, h=1200, L=400).
- Exact rational inequality from Remark 3.2: 3543750000/12005 < 2073600/7.

## 3. Sub-read obstruction / full-read branch

The sub-read obstruction excludes only sub-read interfaces; the full-read branch is outside it.
No full-read branch is constructed by this audit. O2 remains OPEN.

## 4. Exact cluster/index counts

- Exact cluster count at L=400, p=6: 48204694267564097/1278278045691904 (> 37).
- Near indices: 2(L-3)+1 = 795, not 2(L-2) = 796.
- Separated count at (L,h)=(400,1200): (h-2L)//L = 1; window blocks h//L = 3.

## 5. Repairs R-O2NX-1..9

| Repair | Description |
|---|---|
| R-O2NX-1 | Sub-read obstruction scope stated explicitly: full-read interfaces are outside the sub-read obstruction; no full-read branch claimed. |
| R-O2NX-2 | CSTAR/c* interval check uses `-CSTAR_HI`/`-CSTAR_LO` form (`47/20 < -CSTAR_HI and -CSTAR_LO < 12/5`), matching existing audit pattern. |
| R-O2NX-3 | All arithmetic is exact `int`/`Fraction`; no floating point in any decision. |
| R-O2NX-4 | Scope statement made explicit: O2 OPEN, no leaf upgraded, milestone 2 not claimed complete. |
| R-O2NX-5 | Gap-map structure check confirms O2 remains OPEN (E13 unchanged as OPEN). |
| R-O2NX-6 | Full-read branch noted as separate open obligation; no merge into sub-read exclusion. |
| R-O2NX-7 | Mutation checks require named failures on semantically changed inputs (alpha/phi/mu/ln2/power/window/cluster/posterior). |
| R-O2NX-8 | Exact cluster/index counts recomputed by the independent verifier. |
| R-O2NX-9 | Check count pinned (54) and reported by the verifier. |

## 6. Scope

- O2 (E13, X8' middle-band branch R2) remains **OPEN**.
- No leaf is upgraded.
- Milestone 2 is not claimed complete.
- Exactly `epsilon = 1/20` only.
- No axiom/sorry/admit introduced.
- No withdrawn claim reintroduced.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2NX-1..9**
