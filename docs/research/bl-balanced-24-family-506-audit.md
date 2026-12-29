# Audit: B=L balanced (2,4) Phi-boundary family attempt (exactly `epsilon = 1/20`)

**Audit target:** `research/506-s51-bl-balanced-24-family-20261229` at commit
`10368b7b37b8ec4f8a9af73ac8d61357069bf925` (`Add B=L balanced (2,4) Phi-boundary family attempt (#506)`), adding
[bl-balanced-24-family-506.md](bl-balanced-24-family-506.md) and
[verify_506_bl_balanced_24_family.py](verify_506_bl_balanced_24_family.py).

**Audit branch:** `research/506-s51-bl-balanced-24-family-audit-20261229` (based
on the target branch / FETCH_HEAD at the audited commit).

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
| Target commit verified | PASS | `git rev-parse FETCH_HEAD` = `10368b7b37b8ec4f8a9af73ac8d61357069bf925`; `git show --name-only` shows only the two claimed files. |
| Verifier runs | PASS | `python3 -I docs/research/verify_506_bl_balanced_24_family.py` => `OK (17555 checks)`. |
| Mutation fails | PASS | `python3 -I docs/research/verify_506_bl_balanced_24_family.py --mutate` => `FAIL (17556 checks, 1 failures)` / `MUTATION forced failure`, exit 1. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` => `research documentation integrity checks passed` (before and after R-001 repair). |
| Scope lock `epsilon=1/20` | PASS | Note states exactly `epsilon=1/20` in header, conventions, assumptions, and references scope lock. No other noise rates. |
| No closure / no general lower bound | PASS | Explicitly states "no witness; no milestone 2 closure claim", "No general lower bound, no closure claim for milestone 2", and "not Lean-checked". |
| O1 / `L_cp` / residual-membership caveat | PASS | Section 4 states "No O1 / `L_cp` / residual-membership claim; non-`SEP*` alone is not residual membership." |
| Phi boundary arithmetic (2,4) | PASS | `U_24(L)=f^2+f^4+Phi(L,2,4)` values at `L=192/196/200` match verifier (and formula gives `f^2 + m*f^4` up to negligible `f^L` tail). First Phi-uncertified is `L=196` (`U_24(196)=0.4044743454859817 > 0.40`, `U_24(192)=0.39787735586995354 <= 0.40`). |
| Ideal 4k-pattern threshold | PASS | `B_24^ideal(m)=f^2+(m-1)f^4` is monotone in `m`; `m=49` (`L=196`) gives `0.39787735586995354 < 0.40`, `m=50` (`L=200`) gives `0.4044743454859817 > 0.40`. Correctly framed as a lower-bound/threshold calculation, not realizability. |
| S_m-transposition obstruction (T-partner case) | PASS with repair R-001 | The proved case is correct: for `S_m[t]=='T'` (`t=2` or `t=4k`), `t=2` gives non-primitive `P_m`; `t=4k` gives `Delta(g)={2,4k}` and `e_{4k}=2` by the same symmetric-difference/intersection argument as Proposition 2 of `bl-balanced-d2next-family-506.md`. The note, however, overclaimed "every primitive transposition of `S_m` at `(0,t)`..." while proving only the `T`-partner branch. Swaps with `S_m[t] in {A,G}` (e.g. `m=5`, `t=1,G` or `t=3,A`) produce a 3-point deviation set and `e_{4k}=[2,5,5,...]` (not a 4k distance-2 hit), so they are not covered by the proof and do not fall into the proved (2,2) 4k-pattern argument. R-001 restricts the claim to the proved `T`-partner case. |
| Explicit witnesses | PASS | L=20, L=196, L=200 witnesses are hardcoded in verifier and checked for length, primitivity, balance, profile prefix (`(2,4,...)`), exact distance-2/4 shift positions (L=196: `[0]` / `[48,120]`; L=200: `[0]` / `[76,120]`), and beta values (`0.09548754338116898`, `0.11906354108577644`, `0.11959936081519205`), all < 0.40. |
| Finite search claim matches code | PASS | Search 1: random balanced primitive `S`, random transpositions, `L in {20,40,60,80,100}`, 2000 trials each, deterministic seed `50624401`; checks for `(e1,e2)=(2,4)` and `beta>0.40` — matches note. Search 2: perturbed `P_50` / random transpositions at `L=200`, 4k filter (`e_0==2`, `e_{4k}>=4`), 120 outer x 10 inner, seed `50624403` — matches note. Both report no non-SEP* (2,4)/4k-hit. The note's qualitative observation "`beta <= 0.12` in the checked sample" is not asserted by verifier (verifier asserts `<=0.40` for (2,4) hits); this is descriptive, not a main claim. |
| No overclaim from finite search | PASS | Note labels search as finite evidence only and states it does not rule out a non-`SEP*` (2,4) witness. |
| Imported-fact attribution | NOTE (no repair) | The note attributes "first Phi-uncertified (2,4) length is L=196" as imported from `bl-balanced-fullprofile-polar-506.md`. That source states "e.g. (2,4) at L >= 200" (a looser example, not a first-uncertified claim). The L=196 value is correct by the Phi formula/verifier and is consistent with the source's formula; the attribution is slightly imprecise but the mathematical fact is right. |

## Repairs

- **R-001 (applied, note only):** Restricted the Section 2 S_m-transposition
  obstruction to the proved `S_m[t]=='T'` (two-point-deviation) branch. The
  original text claimed every primitive transposition of `S_m` at `(0,t)` lies
  in the `(2,2)` 4k-pattern family, but the proof only handled `T` partners.
  `A/G` partners were not covered (and give a 3-point deviation / `e_{4k}=5`
  in a checked example, so they do not support the stated 4k-(2,2) argument).
  The ledger's already-specific `swap(S_m,0,4k)` statement was left unchanged.

## Verdict

**PASS with repairs (R-001).**

The audited commit's mathematical/numerical content is sound for its stated
scope: Phi boundary and ideal 4k-pattern arithmetic are correct and reproduced;
explicit (2,4) SEP* witnesses are valid; the finite search is deterministic and
matches the note; and the note keeps the required scope lock, no-closure, and
O1/`L_cp`/residual-membership caveats. R-001 repairs one overbroad wording in
the obstruction claim (proof covered only the `T`-partner branch).

## Ledger

**Question:** Independent audit of `research/506-s51-bl-balanced-24-family-20261229`
commit `10368b7b37b8ec4f8a9af73ac8d61357069bf925`.

**Result:** PASS with repairs (R-001). Verifier `OK (17555 checks)`, mutate
fails (exit 1), research-doc checks pass. Phi/threshold arithmetic, explicit
witnesses, and finite-search reproduction confirmed. One proof-scope wording
issue repaired: S_m obstruction claim restricted to the proved `T`-partner
case (`A/G` swaps were outside the proof).

**Epistemic class:** audit (independent reproduction of verifier/mutation/docs
checks + source-level claim review). No new mathematical claim.

**Assumptions:** scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
exactly `epsilon=1/20`; `B=L` balanced equal-composition primitive pairs.

**Evidence:** commands above; [verify_506_bl_balanced_24_family.py](verify_506_bl_balanced_24_family.py);
[bl-balanced-24-family-506.md](bl-balanced-24-family-506.md); referenced
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md)
and [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md).

**Failed approaches:** none (audit packet).

**Recommended next packet:** if desired, extend the S_m obstruction to `A/G`
partner swaps (or prove/disprove they can yield a (2,4) 4k-profile) as a small
separate note; main milestone-2 priority remains per scope lock.

**Branch:** `research/506-s51-bl-balanced-24-family-audit-20261229`
**Commit:** (this commit)
