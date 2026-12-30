# Audit: B=L balanced (3,3) explicit block-base family (exactly `epsilon = 1/20`)

**Audit target:** `research/506-s51-bl-balanced-33-family-20261229` at commit
`9fe2313757394d0d63c405a9932ca563d4792d45` (`Add B=L balanced (3,3) explicit block-base family note (#506)`), adding
[bl-balanced-33-family-506.md](bl-balanced-33-family-506.md) and
[verify_506_bl_balanced_33_family.py](verify_506_bl_balanced_33_family.py).

**Audit branch:** `audit/506-s51-bl-balanced-33-family-20261229` (based on the
target branch / audited commit).

**Scope lock (read before audit):** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2 only). Exactly `epsilon = 1/20`, primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length `L`,
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`
including preprocessing and output. No other noise rates, no closure claim, no
general lower bound.

## Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `git rev-parse FETCH_HEAD` = `9fe2313757394d0d63c405a9932ca563d4792d45`; `git show --name-only` shows only the two claimed files (`docs/research/bl-balanced-33-family-506.md`, `docs/research/verify_506_bl_balanced_33_family.py`). |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_bl_balanced_33_family.py` => `[C] m=2 L=8 hits=4 shapes=1 max_beta=0.04775965178745140...`; `m=18 L=72 hits=68 shapes=9 max_beta=0.04698865820694461...`; `m=20 L=80 hits=76 shapes=10 max_beta=0.04698865820694461...`; `m=60 L=240 hits=236 shapes=30 max_beta=0.04698865820694461...`; `TOTAL=59519 / FAMILY_MEMBERS=6596 / MAX_BETA=0.047759651787451403503546266150381561656495686563721515472451509337509123105961900 / OK`, exit 0. |
| Mutation fails | PASS | `python3 -I docs/research/verify_506_bl_balanced_33_family.py --mutate` => `TOTAL=59520 / FAMILY_MEMBERS=6596 / MAX_BETA=0.047759651787451403503546266150381561656495686563721515472451509337509123105961900 / MUTATION FAIL (1 bad cases): E: MUT: forced failure`, exit 1. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed` (exit 0). |
| Scope lock `epsilon=1/20` | PASS | Note states exactly `epsilon=1/20` in status/header context, conventions/assumptions, and references scope lock. No other noise rates. |
| No closure / no general lower bound | PASS | Status says "no witness found in this family; no nonexistence/closure claim"; Section 4 says "No proof of C-e2, BAL-BL-SEP, O1 closure, or milestone 2 closure. No general lower bound, no other noise rates, no Lean-checked statement."; ledger repeats "not nonexistence and not closure". |
| O1 / `L_cp` caveat | PASS | Section 0 imported fact states "a non-`SEP*` pair alone is not O1 residual membership; O1 still requires `L > L_cp(C,k)` and the residual-menu / singleton-fibre context" (with [bl-balanced-residual-506.md](bl-balanced-residual-506.md)). Section 4 also excludes O1 closure. No O1-membership claim is made. |
| Construction `B_m` / `D(B_m,1)=4` | PASS | `B_m = A^m C^m G^m T^m` is balanced (`n_a=n_c=n_g=n_t=m=L/4`) and verifier checks primitivity for sampled m in [B] and for every enumerated m in [C]. The boundary-difference argument is correct: `rot_1(B_m)` differs from `B_m` exactly at `T={m-1,2m-1,3m-1,4m-1}` (the four block boundaries), so `D(B_m,1)=4`. Verifier confirms `D(a,1)=4` for `m=2..6,18,20,25,30,40,50,60`. |
| Exhaustive fixed-base/shift enumeration | PASS | Verifier enumerates the D/shift decomposition for fixed `(a,delta)=(B_m,1)`, `D=4`, `e1=e2=3`: it iterates `tsize`, `k_eq_b = D+e1-e2-tsize = 4-tsize`, `outside=e1-tsize`, all choices of `Tin ⊂ T`, `Teq ⊂ Tin`, `Tout ⊂ nonT`, and all valid letter assignments for `Tneq_only` (2 choices, differing from both `a_i,b_i`) and `Tout` (3 choices, differing from `a_i=b_i`); this is the complete partition of all `S` with `mm(a,S)=3, mm(b,S)=3`. It then filters by balance, actual Hamming distances (redundant sanity), and global profile prefix `(3,3)` over all rotations of `a` (so `a,b` realize the minimum distance 3). This is exhaustive for the stated fixed-base/shift problem. |
| (2,2,4) 48-candidate / 0-balanced claim | PASS | Independent sanity check (same decomposition) at `L=72,m=18,tsize=3,k_eq_b=1,outside=0` gives `candidates 48 balanced 0`, matching the note. Consistent with verifier finding only `(k,s,D)=(1,0,4)` among balanced profile-prefix-(3,3) hits. |
| Phi boundary arithmetic / imported facts | PASS (boundary checked) | Verifier confirms `Phi(68,3,3) <= 0.40`, `Phi(72,3,3) > 0.40`, `Phi(80,3,3) > 0.40` and `f`/`ln(1/f)` anchors. The note's "first Phi-uncertified at L=72" is consistent with the checked 68/72 boundary (among multiples of 4; the verifier checks the boundary points, not every L<=68). Feasible-structure set `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` is used as an imported 23struct fact and asserted for every hit. |
| Profile/beta/count claims | PASS | Count is `L-4` per checked `m` (total 6596 = 4*sum_{m=2}^{6}(m-1) + 4*sum_{m=18}^{60}(m-1) = 60 + 6536). Max beta overall `0.0477596517874514035...` at `L=8`; max for checked `L>=72` is `0.0469886582069446112...` at `L=72` (and same leading value at `L=80,240` per reported maxima). Every hit checked balanced, primitive, non-rotation (`canonical(S)!=canonical(a)`), profile prefix `(3,3)`, profile sum `3L^2/4`, `D=4`, feasible `(k,s,D)`, `beta < 0.40`. |
| Determinism / stdlib-only | PASS | Imports only `itertools`, `sys`, `collections.Counter`, `decimal` (stdlib). No randomness. `--mutate` supported and exits 1. |
| Omitted-range transparency | PASS | The note/checker cover `m=2..6,18..60` (`L=8..24,72..240`), explicitly skipping `m=7..17` (`L=28..68`) and explaining the checked range covers the Phi-uncertified `(3,3)` range from `L=72` upward through `L=240`. This is clearly stated, not hidden. |

## Repairs

None.

## Notes (non-repair)

- The note's notation `n_a(S)=n_a(g)=L/4` (Section 0) is informal shorthand; the intended meaning is full 4-letter balance (`n_A=n_C=n_G=n_T=L/4`), which the verifier enforces via `balanced()`. Not misleading in context.
- The verifier does not explicitly report the `(2,2,4)` 48-candidate/0-balanced count; the note's claim was independently sanity-checked (see checklist).
- The `L-4` count and `(2,2,4)` balance obstruction are correctly labeled as finite observations / not proved generally.

## Verdict

**PASS.**

The audited commit's construction, exhaustive fixed-base/shift enumeration, profile/beta/count claims, and scope caveats are consistent with the verifier and with an independent decomposition sanity check. The note keeps the required `epsilon=1/20` scope lock, includes the O1/`L_cp` residual-membership caveat, and makes no closure / no general-lower-bound / no nonexistence claim.

## Ledger

**Question:** Independent audit of `research/506-s51-bl-balanced-33-family-20261229`
commit `9fe2313757394d0d63c405a9932ca563d4792d45`.

**Result:** PASS. Verifier `OK` (`TOTAL=59519 / FAMILY_MEMBERS=6596 / MAX_BETA=0.047759651787451403503546266150381561656495686563721515472451509337509123105961900`, exit 0), `--mutate` fails (exit 1, `MUTATION FAIL ... E: MUT: forced failure`), `python3 scripts/check-research-docs.py` passes. Construction (`B_m`, `D(B_m,1)=4`), exhaustive D/shift fixed-base/shift enumeration, (2,2,4) 48-candidate/0-balanced sanity check, Phi boundary anchors, profile/beta/count claims, and scope caveats all confirmed.

**Epistemic class:** audit (independent reproduction of verifier/mutation/docs checks + source-level claim review + small decomposition sanity check). No new mathematical claim.

**Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L`, `4|L`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced equal-composition pairs.

**Evidence:** commands above; [verify_506_bl_balanced_33_family.py](verify_506_bl_balanced_33_family.py);
[bl-balanced-33-family-506.md](bl-balanced-33-family-506.md); independent Python sanity check confirming 48 `(2,2,4)` candidates / 0 balanced at `L=72`.

**Failed approaches:** none (audit packet).

**Recommended next packet:** per the note's own recommendation, either (a) a second explicit `(3,3)` family at `L>=72` using a different `D=4`/`D=6` structured base to test whether any realization crosses `beta>0.40`, or (b) a symbolic proof/disproof of the observed `L-4` count and `(2,2,4)` balance-block for the `B_m,delta=1` family; main milestone-2 priority remains per scope lock.

**Branch:** `audit/506-s51-bl-balanced-33-family-20261229`
**Commit:** (this commit)
