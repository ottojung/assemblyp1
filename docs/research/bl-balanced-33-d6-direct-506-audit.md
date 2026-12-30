# Audit: `B = L` balanced `(3,3)` direct `D=6` `(0,0,6)` search (exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51,
2026-12-30, branch `research/506-s51-bl-balanced-33-d6-direct-audit-20261229`,
based on target commit `7391b80d7da1778fa1e81231bc6621db25fb5106`
(`research/506-s51-bl-balanced-33-d6-direct-20261229`). Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Target and commands run

Target files (from `7391b80`):
- `docs/research/bl-balanced-33-d6-direct-506.md`
- `docs/research/verify_506_bl_balanced_33_d6_direct.py`

Commands run in this worktree:
- `python3 -I docs/research/verify_506_bl_balanced_33_d6_direct.py`
  -> `OK (108162 checks)`, exit 0.
- `python3 -I docs/research/verify_506_bl_balanced_33_d6_direct.py --mutate`
  -> `MUTATION FAIL (2 bad cases): B: MUT: forced failure; G: MUT: forced failure`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`, exit 0.

Observed output matched the note's reported numbers: `L=8` D=6 base/shift
checked 4800, unique `(0,0,6)` pairs 384; `L=72/76/80/84/88/92/96` unique
`(0,0,6)` = `24/0/2/10/0/0/7` (total 43), random bases tested 800 per `L`,
D=6 structured base/shift sources `(2,2,2)/(4,2)/(6)` =
`28/2/8, 29/1/0, 24/4/0, 32/9/0, 14/3/0, 15/0/0, 24/5/0`; global max beta
`0.047759651787451403503562744882308370747369675566787401997423123027235413324420812 < 0.40`
at `L=72`, profile prefix `[3,3,6,6,7,7,8,8,44,44,44,44,...]`, structure
`(0,0,6)`, `D=6`.

## 1. Checklist

| Check | Result | Notes |
|---|---|---|
| Target commit verified | PASS | `7391b80d7da1778fa1e81231bc6621db25fb5106` fetched and audited. |
| Verifier runs (`-I`) | PASS | `OK (108162 checks)`. |
| `--mutate` supported/fails | PASS | Exit 1, `MUTATION FAIL (2 bad cases): B: MUT: forced failure; G: MUT: forced failure`. |
| `check-research-docs.py` | PASS | Passed. |
| Scope lock `epsilon=1/20` | PASS | Stated in title/body/ledger/assumptions; no other noise rates. |
| `B=L`, balanced, primitive, singleton own-length fibre, unknown length context | PASS | Stated consistently; search is at `B=L` for named `L in {72,76,80,84,88,92,96}`, balanced primitive circular words. |
| No false exhaustiveness/nonexistence/closure claim | PASS | Status says "no nonexistence/closure claim"; section 2 says "No non-`SEP*` `(3,3)` `(0,0,6)` witness was found in this searched range"; section 4 disclaims nonexistence, exhaustiveness over all balanced length-`L` words / all D=6 bases, true-maximum claim, C-e2/BAL-BL-SEP/O1/milestone-2 closure, general lower bound, other noise rates, Lean. |
| O1/L_cp caveat | PASS | Section 0 states "a non-`SEP*` pair alone is not O1 residual membership; O1 still requires `L > L_cp(C,k)` and the residual-menu / singleton-fibre context" (with residual-map reference). Section 4 disclaims O1 closure. |
| No general lower bound / no milestone completion claim | PASS | Explicitly disclaimed. |
| Direct `(0,0,6)` construction/characterization | PASS (audited) | The 23struct specialization is correct: for `(e1,e2)=(3,3)`, `target=D+e1-e2=D=tsize+k_eq_b`, `outside=e1-tsize`; for `(k,s,D)=(0,0,6)` this gives `k_eq_b=tsize`, `D=6=2*tsize`, hence `tsize=3`, `k_eq_b=3`, `outside=0`, so `M1` is a 3-subset of `T` with `S=b` on `M1` and `S=a` elsewhere. Converse gives disjoint mismatch sets of size 3. The code implements exactly this (`direct_006_for_pair`: `R` a 3-subset of `T`, `S[i]=b[i]` on `R` else `a[i]`) and rechecks `ham(a,S)==3`, `ham(b,S)==3`, profile prefix `(3,3)`, profile sum `3L^2/4`, and exact structure `(0,0,6)`. |
| D=6 / cycle-pattern structural claim | PASS | Note states D=6 cycle partitions into even parts `(2,2,2),(4,2),(6)` and excludes `(3,3)` because each cycle contributes an even number of cyclic changes; code includes `structured_d6_33_bases` as a documented no-op with the same reason. Generators enforce `ham(a,rot(a,delta))==6`. |
| Profile/structure/balance checks | PASS | `verify_hit` checks lengths, balance/primitivity of both words, non-rotation (canonical inequality), `ham(a,S)==ham(b,S)==3`, profile prefix `(3,3)`, profile sum `3L^2/4`, exact `D=6` and structure `(0,0,6)`, beta>0. Canonical-pair dedupe applied. |
| Small-`L` sanity | PASS (with cited cross-reference) | `L=8` exhaustive over all balanced primitive bases and all D=6 shifts: 4800 D=6 base/shift pairs checked, 384 unique canonical `(0,0,6)`-realizable pairs, every hit verified. The note's claim that every `(3,3)` pair at `L=8` admits a `(0,0,6)` realization relies on the imported L72/L84 sanity total 384; the verifier does not recompute total `(3,3)` pairs but enforces `258 <= count <= 384`. This is correctly labeled as imported/small-L and not generalized. |
| Search ranges/claims | PASS | Ranges named and match output: `L in {72,76,80,84,88,92,96}`, 800 random bases tested per `L`, local D=6 transposition walk (600 steps), structured D=6 families `(2,2,2)/(4,2)/(6)` with named per-`L` budgets. Note does not claim exhaustive D=6 base coverage. |
| Comparison with L72/L84 full searches | PASS | Note reports narrower coverage / subset counts (24/10 vs 126/28) and lower global max beta than L72 full-search max; framed as coverage limitation, not stronger bound. Consistent with "D=6-only direct search is narrower". |
| Phi thresholds | PASS (recomputed) | Verifier computes `Phi(68,3,3)<=0.40` and `Phi(72/76/80/84,3,3)>0.40` by the same formula; independently recomputed here as `Phi(68,3,3)=0.3935122643907526 <= 0.40`, `Phi(72,3,3)=0.416660044231332 > 0.40`, `Phi(76,3,3)=0.4398078240719113 > 0.40`, `Phi(80,3,3)=0.46295560454304663 > 0.40`, `Phi(84,3,3)=0.4861033847606404 > 0.40`. |
| Determinism / stdlib-only | PASS | Fixed per-`L` seeds `5063300+L`, stdlib only, `python3 -I` compatible. |
| No `sorry/admit/axiom` introduced | PASS | Python/note only. |

## 2. Repairs

- **R-1 (minor doc inconsistency, not blocking).** The ledger evidence line
  reports `--mutate` as `MUTATION FAIL (1 bad cases): B: MUT: forced failure`,
  but section 5 and the actual verifier output report
  `MUTATION FAIL (2 bad cases): B: MUT: forced failure; G: MUT: forced failure`.
  Repair: update the ledger mutation string to `2 bad cases` including `G`.

## 3. Non-blocking observations

- `structured_d6_33_bases` is intentionally a no-op and is not called in the
  note's source counts; the note correctly explains why `(3,3)` cycle partition
  is impossible for D=6. Keeping the function is harmless documentation.
- The verifier's `random_tested` source counts random bases examined (800 per
  `L`), while `d6_222/d6_42/d6_6` count D=6 base/shift pairs that passed
  structured generation and entered `add_base`; this matches the note's table
  labels ("random bases tested" vs "D=6 base/shift sources").
- The local D=6 search can emit duplicate `(a,h)` candidates before
  canonical-pair dedupe; dedupe is correctly applied.
- The L=8 sanity relies on the imported total `(3,3)` count 384 (L72/L84
  sanity) for the "every (3,3) pair admits a (0,0,6) realization" remark; the
  script itself only bounds/counts the direct (0,0,6) side. The remark is
  appropriately scoped as a small-`L` phenomenon.
- The mutation path runs the full search before exiting nonzero; inefficient
  but not incorrect.

## 4. Verdict

**PASS with repairs (R-1 minor doc inconsistency only).**

The direct `(0,0,6)` characterization is mathematically correct, the D=6-only
targeted search is reproducible as stated, the reported counts/profile/max-beta
values match the verifier output, and the note keeps the required scope/epistemic
caveats (targeted range only, no nonexistence, no O1/BAL-BL-SEP/milestone
closure, O1 requires `L > L_cp` and residual-menu/singleton-fibre context,
`epsilon=1/20` scope lock). R-1 is a non-blocking ledger typo (mutation bad-case
count) and does not affect the scientific result.

## Ledger

**Question:** Is the `7391b80` direct `B=L` balanced `(3,3)` D=6 `(0,0,6)`
construction/search note/script for #506 (M2, exactly `epsilon=1/20`)
reproducible and correctly scoped?

**Result:** PASS with repairs (R-1). Verifier and mutation guard run as
expected; reported search ranges/counts/structures/max-beta match observed
output. The direct-construction equivalence is correct. The note makes no
false exhaustiveness/nonexistence/closure claim and retains the O1/L_cp
residual-menu caveat and `epsilon=1/20` scope lock. R-1: ledger mutation
count should be 2 bad cases (B,G), not 1.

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

**Evidence:** `python3 -I docs/research/verify_506_bl_balanced_33_d6_direct.py`
-> `OK (108162 checks)` (L=8 384 unique; L=72/76/80/84/88/92/96 unique
24/0/2/10/0/0/7; global max beta 0.047759651787451403503562744882308370747369675566787401997423123027235413324420812 at L=72);
`python3 -I docs/research/verify_506_bl_balanced_33_d6_direct.py --mutate`
-> `MUTATION FAIL (2 bad cases): B: MUT: forced failure; G: MUT: forced failure` (exit 1);
`python3 scripts/check-research-docs.py` -> pass; independent Phi recomputation
gave `Phi(68,3,3)=0.3935122643907526`, `Phi(72,3,3)=0.416660044231332`,
`Phi(76,3,3)=0.4398078240719113`, `Phi(80,3,3)=0.46295560454304663`,
`Phi(84,3,3)=0.4861033847606404`.

**Failed approaches / limitations:** No exhaustive balanced-pair or exhaustive
D=6-base search; structured D=6 families and random/local budgets are named
and finite (narrower than L72/L84 full searches). No non-`SEP*` witness
found in the searched range; this is not nonexistence.

**Recommended next packet:** (a) widen D=6 base coverage for `L=76` by
exhaustive enumeration of balanced D=6 `(2,2,2)` bases for all divisor
classes with the direct `(0,0,6)` realizer exact; or (b) attempt an explicit
parametric D=6 balanced family at large `L` whose `(0,0,6)` balance/profile
constraints can be analyzed `m`-independently.

**Branch:** `research/506-s51-bl-balanced-33-d6-direct-audit-20261229`
**Commit:** (this audit note)

