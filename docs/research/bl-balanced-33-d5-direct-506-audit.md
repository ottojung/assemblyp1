# Audit: `B = L` balanced `(3,3)` direct `D=5` `(1,1,5)` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).** Session 51,
2026-12-30, branch `research/506-s51-bl-balanced-33-d5-direct-audit-20261229`,
based on target commit `20e4422657a937ce34302b1c2aab72da0d325a15`
(`research/506-s51-bl-balanced-33-d5-direct-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `20e44226`):
- `docs/research/bl-balanced-33-d5-direct-506.md`
- `docs/research/verify_506_bl_balanced_33_d5_direct.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_d5_direct.py`
  -> `OK (32790 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_d5_direct.py --mutate`
  -> `MUTATION FAIL (1 bad cases): B: MUT: forced failure`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported numbers:
`L=72` unique `(1,1,5)` pairs 6, unique D=5 base/shift sources expanded 2,
rand 0, local 0, max beta `0.047759651787451403503546266867602879127325955811391958272767593318375588107142028`;
`L=76/80/88/92/96` unique pairs 0, unique D=5 base/shift sources 0, rand 0,
local 0, max beta `None`;
`L=84` unique pairs 27, unique D=5 base/shift sources 9, rand 0, local 0,
max beta `0.050055771718937928435639025845903601237777566851557061863929633735416021088724228`
(profile prefix `[3,3,5,5,49,49,49,49,51,51,...]`, structure `(1,1,5)`, `D=5`,
shift reported as 63 in verifier output). Global max beta
`0.050055771718937928435639025845903601237777566851557061863929633735416021088724228 < 0.40`
at `L=84`; `TOTAL_HITS 33`.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `20e4422657a937ce34302b1c2aab72da0d325a15` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (32790 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (1 bad cases): B: MUT: forced failure`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `B=L` for named `L in {72,76,80,84,88,92,96}`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Status says "no nonexistence/closure claim"; section 2 says "No non-`SEP*` `(3,3)` `(1,1,5)` witness was found in this searched range"; section 4 disclaims nonexistence, exhaustiveness over all balanced length-`L` words / all D=5 bases, true-maximum claim, C-e2/BAL-BL-SEP/O1/milestone-2 closure, general lower bound, other noise rates, Lean. |
| O1/L_cp caveat | PASS | Section 0 states "a non-`SEP*` pair alone is not O1 residual membership; O1 still requires `L > L_cp(C,k)` and the residual-menu / singleton-fibre context" (with residual-map reference). Section 4 disclaims O1 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| Direct `(1,1,5)` construction/characterization | PASS (audited) | 23struct specialization is correct: for `(e1,e2)=(3,3)`, `tsize=e1-k+s=3`, `outside=k-s=0`, `k_eq_b=tsize-s=2`, `target=D+e1-e2=5=tsize+k_eq_b`. (`=>`) `outside=0` gives `M1 subset T`; `tsize=|M1|=3` gives `M1=R` a 3-subset of `T`; `k_eq_b=2` gives exactly two positions of `R` with `S[i]=b[i]`; the remaining `p in R` has `S[p]!=a[p]` and `S[p]!=b[p]` while `a[p]!=b[p]`, so `S[p]` is one of the two fourth letters. (`<=`) gives `M1=R`, `M2={p} union (T\\R)`, size `1+(5-3)=3`, `M1 cap M2={p}`, `a[p]!=b[p]`, hence `ham(a,S)=ham(b,S)=3`, `(k,s,D)=(1,1,5)`. Candidate count `C(5,3)*3*2=60` per D=5 base/shift is correct. |
| D=5 cycle-partition claim | PASS | D=5 is the sum of cyclic change counts over `gcd(L,h)` residue cycles; a nonconstant 4-letter cycle may contribute an odd change count (example `A,B,C` gives 3). Partitions of 5 into parts >=2 are exactly `(5)` and `(3,2)`. The structured generators cover these two families. |
| Profile/structure/balance checks | PASS | `direct_115_for_pair` enforces D=5, enumerates all `C(5,3)*3*2` candidates, filters by balance/primitivity/non-rotation/profile prefix `(3,3)`. `verify_hit` rechecks lengths, balance/primitivity of both words, non-rotation (canonical inequality), `ham(a,S)==ham(b,S)==3`, profile prefix `(3,3)`, profile sum `3L^2/4`, exact `D=5` and structure `(1,1,5)`, beta>0. Canonical-pair dedupe applied. |
| Small-`L` sanity | PASS (with cited cross-reference) | `L=8` exhaustive over all 2496 balanced primitive words and all D=5 shifts: 144 unique canonical `(1,1,5)`-realizable pairs, every hit verified; max beta `0.047759651787451403503546266867602879127325955811391958272767593318375588107142028 < 0.40`. The note's contextual "144 of 384 `(3,3)` canonical pairs" uses the imported L72/L84 sanity total 384; the verifier does not recompute the total `(3,3)` count. This is correctly labeled as known context/small-`L`. |
| Search ranges/claims | PASS | Ranges named and match output: `L in {72,76,80,84,88,92,96}`, deterministic seeds `5063300+L`, structured `(5)/(3,2)` D=5 bases plus random D=5 discovery (`800` random bases tested per `L`) and local D=5 transposition walk (`1500` steps). Note does not claim exhaustive D=5 base coverage or true maximum. |
| Comparison with full L84 search | PASS | Note reports L84 full targeted search found 4306 unique `(1,1,5)` pairs with same max beta `0.05005577171893793`; this matches `docs/research/bl-balanced-33-l84-search-506.md` (4306 for `(1,1,5)`, max beta `0.05005577171893793`, profile prefix `[3,3,5,5,36,36,36,36,37,37,...]`, `D=5`, `(k,s)=(1,1)`). Framed as consistency evidence only, not completeness. |
| Phi thresholds | PASS (recomputed) | Verifier checks `Phi(68,3,3)<=0.40` and `Phi(72/76/80/84,3,3)>0.40`. Independently recomputed here: `Phi(68,3,3)=0.3935122643907526 <= 0.40`, `Phi(72,3,3)=0.416660044231332 > 0.40`, `Phi(76,3,3)=0.43980782434786647 > 0.40`, `Phi(80,3,3)=0.46295560454304663 > 0.40`, `Phi(84,3,3)=0.48610338476064036 > 0.40`. |
| Determinism / stdlib-only | PASS | Fixed per-`L` seeds, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None.

## 3. Non-blocking observations

- The note's random/local D=5 discovery counts are 0 for all searched `L`; the reported hits come from structured `(5)/(3,2)` cycle-pattern bases in this budget. The note states this limitation clearly.
- The script's local D=5 walk evaluates `min_h ham(s,rot_h s)` at accepted steps (`O(L^2)` per accepted step, small fixed budget); this is cheap and deterministic.
- The L=8 sanity uses the imported total `(3,3)` count 384 only as contextual comparison; the script itself exhaustively checks the direct `(1,1,5)` side and its 144-pair count.
- The mutation guard is a single forced failure (`B`); it confirms the fail-closed path but is not a broad mutation suite.

## 4. Verdict

**PASS.**

The direct `(1,1,5)` characterization is mathematically correct, the D=5-only
targeted search is reproducible as stated, the reported ranges/counts/profile/
max-beta values match the verifier output, and the note keeps the required
scope/epistemic caveats (targeted range only, no nonexistence, no
C-e2/BAL-BL-SEP/O1/milestone closure, O1 requires `L > L_cp` and
residual-menu/singleton-fibre context, `epsilon=1/20` scope lock).

## Ledger

**Question:** Is the `20e44226` direct `B=L` balanced `(3,3)` D=5 `(1,1,5)`
construction/search note/script for #506 (M2, exactly `epsilon=1/20`)
reproducible and correctly scoped?

**Result:** PASS. Verifier and mutation guard run as expected; reported search
ranges/counts/structures/max-beta match observed output. The direct-construction
equivalence is correct. The note makes no false exhaustiveness/nonexistence/
closure claim and retains the O1/L_cp residual-menu caveat and `epsilon=1/20`
scope lock.

**Epistemic class:** independent audit of a proved direct-construction
equivalence plus finite targeted computational search note/script
(exact integer profile/balance checks; Decimal beta). Not a proof of
nonexistence, not O1 closure, not milestone 2 closure, not Lean-checked.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L>=72`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs; 23struct feasible `(k,s,D)` table imported as
stated.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_d5_direct.py`
-> `OK (32790 checks)` (L=8 144 unique `(1,1,5)` canonical pairs; L=72/76/80/84/88/92/96
unique 6/0/0/27/0/0/0, uniq D=5 base/shift sources 2/0/0/9/0/0/0, rand/local 0;
global max beta 0.050055771718937928435639025845903601237777566851557061863929633735416021088724228 at L=84, profile prefix `[3,3,5,5,49,49,49,49,51,51,...]`);
`python3 -I docs/research/verify_506_bl_balanced_33_d5_direct.py --mutate`
-> `MUTATION FAIL (1 bad cases): B: MUT: forced failure` (exit 1);
`python3 scripts/check-research-docs.py` -> pass; independent Phi recomputation
gave `Phi(68,3,3)=0.3935122643907526`, `Phi(72,3,3)=0.416660044231332`,
`Phi(76,3,3)=0.43980782434786647`, `Phi(80,3,3)=0.46295560454304663`,
`Phi(84,3,3)=0.48610338476064036`.

**Failed approaches / limitations:** No exhaustive balanced-pair or exhaustive
D=5-base search; structured D=5 families and random/local budgets are named
and finite (and random/local discovery found no D=5 bases in this budget).
No non-`SEP*` witness found in the searched range; this is not nonexistence.

**Recommended next packet:** (a) widen D=5 base coverage for `L=76` (first
Phi-uncertified `(3,3)` length) by increasing structured `(5)/(3,2)` sampling
and/or adding an explicit parametric D=5 balanced family, keeping the direct
`(1,1,5)` realizer exact; or (b) attempt an explicit D=5 balanced family at
large `L` whose `(1,1,5)` balance/profile constraints can be analyzed
`m`-independently.

**Branch:** `research/506-s51-bl-balanced-33-d5-direct-audit-20261229`
**Commit:** (this audit note)
