# Audit: `B = L` balanced `(3,3)` targeted `D=6` `(0,0,6)` search at `L=100` (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS).** Session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-33-d6-l100-audit-20261229`, based on target
commit `c20a1736eb71036d1064f1c80aafac043bb37932`
(`research/506-s51-bl-balanced-33-d6-l100-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `c20a1736`):
- `docs/research/bl-balanced-33-d6-l100-506.md`
- `docs/research/verify_506_bl_balanced_33_d6_l100.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_d6_l100.py`
  -> `OK (107571 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_d6_l100.py --mutate`
  -> `MUTATION FAIL (2 bad cases): B: MUT: forced failure; F: MUT: forced failure`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported numbers:
`L=8` D=6 base/shift checked 4800, unique `(0,0,6)` pairs 384;
`L=100` unique `(0,0,6)=2`, `sources={'random_tested': 1000, 'd6_222': 25, 'd6_42': 10, 'd6_6': 1}`,
max beta `0.046988658597310051595989346335331752640450212534249261042065700315472646158307660 < 0.40`,
max-info profile prefix `[3, 3, 6, 7, 10, 11, 14, 15, 18, 18, 19, 19]`, `D=6`.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `c20a1736eb71036d1064f1c80aafac043bb37932` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (107571 checks)`, exit 0. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases): B: MUT: forced failure; F: MUT: forced failure` (matches note). |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; verifier uses `f=(sqrt(57)+1)/30` (epsilon=1/20 model constant), checked as `0.2849944812...`, `ln(1/f)>=1.255`; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently (`B=L=100`, `4|L`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`, balanced equal-composition). |
| No false exhaustiveness/nonexistence/closure claim | PASS | Status/header state "no non-`SEP*` witness found in the searched range; no nonexistence/closure claim". Section 5 disclaims witness/nonexistence, exhaustive D=6 base or length-100 word search, true-maximum claim, C-e2/BAL-BL-SEP/O1/milestone-2 closure, other `(e1,e2)`/structures/lengths, general lower bound, other noise rates, Lean. |
| O1/L_cp caveat | PASS | Section 0 states "a non-`SEP*` pair alone is not O1 residual membership; O1 still requires `L > L_cp(C,k)` and the residual-menu / singleton-fibre context" (with residual-map reference). Section 5 disclaims O1 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed in section 5 and ledger. |
| Direct `(0,0,6)` construction/characterization | PASS (audited) | For `D_a(delta)=6`, `T={i:a[i]!=b[i]}`, choosing 3-subset `R subset T` and setting `S[i]=b[i]` on `R`, else `a[i]`, gives `M1=R`, `M2=T\R`, disjoint size 3, hence `ham(a,S)=ham(b,S)=3`, `(k,s,D)=(0,0,6)`. Code implements this (`direct_006_for_pair`) and `verify_hit` rechecks balance/primitivity/non-rotation, `ham(a,S)==ham(b,S)==3`, profile prefix `(3,3)`, profile sum `3L^2/4`, exact structure `(0,0,6)`, `D=6`, and `beta>0`. |
| D=6 / cycle-pattern structural claim | PASS | `L=100=4*25` divisor classes `(1,100),(2,50),(4,25),(5,20),(10,10),(20,5),(25,4),(50,2),(100,1)` are correct. Even-change D=6 partitions `(2,2,2),(4,2),(6)` are the only even partitions of 6; `(3,3)` impossible as a 3-change cycle (cycle changes are even). Generators enforce `ham(a,rot(a,delta))==6`; structured builders only emit D=6 bases. |
| Profile/structure/balance checks | PASS | `verify_hit` checks lengths, balance/primitivity of both words, canonical non-rotation, direct hams 3/3, profile prefix `(3,3)`, profile sum `3L^2/4`, `D==6`, structure `(0,0,6)`, beta>0. Canonical-pair dedupe applied. |
| Small-`L` sanity | PASS (with imported total) | `L=8` exhaustive over all balanced primitive bases and D=6 shifts: 4800 D=6 base/shift pairs checked, 384 unique canonical `(0,0,6)`-realizable pairs, every raw hit verified. Verifier enforces `258 <= count <= 384`; the note's "384 <= 384 total (3,3) pairs" uses the imported L72/L84 sanity total 384 (not recomputed by this verifier) and is scoped as a small-`L` phenomenon not claimed for larger `L`. |
| Search ranges/claims | PASS | Ranges match output: deterministic seed `5063500` (`5063400+L`), 1000 random balanced primitive bases tested (no D=6 base/shift found), 800-step local D-reducing transposition walk (no D=6 base/shift source found), structured D=6 families with `per_d=200` giving 25/10/1 base/shift sources for `(2,2,2)/(4,2)/(6)` (total 36). Note does not claim exhaustive D=6 base coverage. |
| Phi thresholds / constants | PASS (recomputed) | Independently recomputed: `Phi(68,3,3)=0.3935122643907526 <= 0.40`, `Phi(72,3,3)=0.4166600442313320 > 0.40`, `Phi(96,3,3)=0.5555467254367446 > 0.40`, `Phi(100,3,3)=0.5786945056632133 > 0.40`, matching note claims and verifier checks. |
| Determinism / stdlib-only | PASS | Fixed seed, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

None required.

Non-blocking observations (not repairs):
- The ledger line `Commit: (this commit)` is a placeholder in the target note;
  this audit records the actual audited commit hash.
- The L=8 remark that "all (3,3) pairs at L=8 admit at least one (0,0,6)
  realization" relies on the imported total `(3,3)` count 384 (L72/L84 sanity);
  the verifier checks the direct (0,0,6) side and enforces `258 <= count <= 384`.
  The remark is appropriately scoped to small `L`.
- `random_tested` counts random bases examined (1000), while
  `d6_222/d6_42/d6_6` count D=6 base/shift sources passed to `add_base`;
  the note's labels match this distinction.
- The local search emits D=6 candidates only when encountered during the walk;
  absence of `local_d6` means no D=6 base/shift was found in that 800-step walk
  (a budget limitation, stated by the note).

## 3. Verdict

**PASS.**

The direct `(0,0,6)` construction is mathematically correct for fixed
`(a,delta)` with `D_a(delta)=6`, the verifier reproduces the reported
`L=100` search counts/profile/max-beta exactly, and the note keeps the
required scope/epistemic caveats (targeted named range only, no
nonexistence, no C-e2/BAL-BL-SEP/O1/milestone-2 closure, O1 requires
`L > L_cp(C,k)` plus residual-menu/singleton-fibre context, exactly
`epsilon=1/20` scope lock, no general lower bound).

## Ledger

**Question:** Is the `c20a1736` `B=L` balanced `(3,3)` D=6 `(0,0,6)` targeted
search note/script at `L=100` for #506 (M2, exactly `epsilon=1/20`)
reproducible and correctly scoped?

**Result:** PASS. Verifier and mutation guard run as expected; reported
L=100 counts/sources/profile/max-beta match observed output. The direct
`(0,0,6)` construction is correct and per-hit checks are enforced. The note
makes no false exhaustiveness/nonexistence/closure claim and retains the
O1/L_cp residual-menu caveat and `epsilon=1/20` scope lock.

**Epistemic class:** independent audit of a proved direct-construction
equivalence use plus finite targeted computational search note/script
(exact integer profile/balance checks; Decimal beta). Not a proof of
nonexistence, not O1 closure, not milestone 2 closure, not Lean-checked.

**Assumptions:** scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon=1/20`; `B=L=100`, `4|L`; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h>=L>=2`; balanced
equal-composition pairs; 23struct/D6-direct imported facts as cited.

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_d6_l100.py`
-> `OK (107571 checks)` (L=8 384 unique, 4800 D=6 base/shift pairs checked;
L=100 unique 2, sources random_tested=1000,d6_222=25,d6_42=10,d6_6=1,
max beta 0.046988658597310051595989346335331752640450212534249261042065700315472646158307660,
profile prefix [3,3,6,7,10,11,14,15,18,18,19,19], D=6);
`--mutate` -> `MUTATION FAIL (2 bad cases): B: MUT: forced failure; F: MUT: forced failure`;
`python3 scripts/check-research-docs.py` -> passed.

**Failed approaches / limitations:** This is an audit, not a new search.
Coverage limitations of the target remain: random/local D=6 discovery found no
D=6 base/shift source in the stated budget; structured D=6 families are
incomplete over all D=6 bases; no exhaustive D=6 base enumeration and no
exhaustive length-100 word search; observed max beta is coverage-limited.

**Recommended next packet:** (a) widen D=6 base coverage for `L=100` by
exhaustive enumeration of balanced D=6 `(2,2,2)` bases over divisor classes
with the direct `(0,0,6)` realizer exact; or (b) targeted D=6 `(0,0,6)` search
at `L=104` to extend the 72..100 D=6 series.

**Branch:** `research/506-s51-bl-balanced-33-d6-l100-audit-20261229`
**Commit:** (this audit commit)
