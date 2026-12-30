# Audit: balanced `(2,4)` direct `D=6 (0,0,6)` search (506)

Status: **independent audit note (PASS)**.
Date: 2026-12-29.
Auditor: session-51 audit worktree (fresh context).
Target: `research/506-s51-bl-balanced-24-d6-direct-20261229` at
`aa094fe58e53f249ae62d4611838624cdb5fa320` ("506: S51 balanced (2,4) direct D=6 search").
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 0. Setup / integrity

- `git fetch origin research/506-s51-bl-balanced-24-d6-direct-20261229` fetched
  the target branch.
- `git rev-parse FETCH_HEAD` = `aa094fe58e53f249ae62d4611838624cdb5fa320`
  (matches requested commit exactly).
- Audit branch created from `FETCH_HEAD`:
  `research/506-s51-bl-balanced-24-d6-direct-audit-20261229`.
- Audited files:
  - `docs/research/bl-balanced-24-d6-direct-506.md`
  - `docs/research/verify_506_bl_balanced_24_d6_direct.py`

## 1. Commands run

| Command | Result |
|---|---|
| `python3 -I docs/research/verify_506_bl_balanced_24_d6_direct.py` | `TOTAL=77660`, `OK (77660 checks)`, exit 0 |
| `python3 -I docs/research/verify_506_bl_balanced_24_d6_direct.py --mutate` | `TOTAL=77661`, `FAILS=1` (`MUTATION FAIL: Phi(196,2,4) was treated as certified`), exit 1 |
| `python3 scripts/check-research-docs.py` | `research documentation integrity checks passed`, exit 0 |

Verifier output (key lines):
- `B_49: L=196 hits=384 d4_shifts=388 structs=[(1, 0, 4), (2, 2, 4)] max_beta=0.094503452095`
- `B_50: L=200 hits=392 d4_shifts=396 structs=[(1, 0, 4), (2, 2, 4)] max_beta=0.094503452095`
- `gm_49: L=196 hits=2256 d4_shifts=4512 structs=[(1, 0, 4)] max_beta=0.119063541086`
- `gm_50: L=200 hits=2352 d4_shifts=4704 structs=[(1, 0, 4)] max_beta=0.119599360815`
- `Sm_49: L=196 hits=2256 d4_shifts=4512 structs=[(1, 0, 4)] max_beta=0.119063541086`
- `Sm_50: L=200 hits=2352 d4_shifts=4704 structs=[(1, 0, 4)] max_beta=0.119599360815`
- `random L=196: bases=8 hits=0 d4_shifts=0 structs=[] max_beta=0.000000000000 example_d6=False`
- `random L=200: bases=6 hits=0 d4_shifts=0 structs=[] max_beta=0.000000000000 example_d6=False`
- `constructive_d6_found=False`; `d_attempt L=196: bases=12 hits=0 d4_shifts=0`; `d_attempt L=200: bases=10 hits=0 d4_shifts=0`

## 2. Checklist

| Check | Result | Evidence |
|---|---|---|
| Target commit audited | PASS | `aa094fe58e53f249ae62d4611838624cdb5fa320` fetched and branched from |
| Scope lock (`epsilon=1/20` only, `B=L`, primitive circular singleton own-length L-spectrum fibre, unknown `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads, common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*` form, no other rates/extensions/leading-constant claims) | PASS | Note header cites scope lock; states `exactly epsilon = 1/20`, `B=L`, `L>=4,4|L`, primitive circular length-`L` words, singleton own-length `L`-spectrum fibre, not rotations of each other; no forbidden scope extension |
| No closure claim | PASS | Status says "no witness found in searched range; no closure claim"; Sec. 3 lists "No closure of BAL-BL-SEP, O1/O2/O3, C-e2, or milestone 2"; ledger/result state negative-in-range only |
| O1/L_cp caveat / no unsupported O1 claim | PASS | Note makes no O1/L_cp construction claim and explicitly lists O1/O2/O3 as not closed (Sec. 3 / ledger) |
| Construction/claim correctness (transposition normalization) | PASS | For `e1=2` at shift 0, `S` differs from `g` at exactly two positions with different letters: a transposition. Scanning all such swaps over a fixed base is exhaustive for `(2,4)` pairs normalized to that base/shift. Note states limitation to normalized transposition model. |
| Distance formula | PASS | Verifier uses `d = D_g(r) - [g_{i+r}!=g_i] - [g_{j+r}!=g_j] + [g_{i+r}!=g_j] + [g_{j+r}!=g_i]` (`r!=0`), matching the single-swap delta. Internal consistency holds over 77659+ structural checks. |
| `(k,s,D)` structure formula | PASS | For `M1={i,j}`, `M2` = mismatch set at shift `r`, `k=|M1∩M2|`, `s=# {p in M1∩M2 : g_{p+r}!=g_p}`, code checks `D_g(r) == 6-2k+s` and membership in feasible set `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` for every distance-4 shift instance. All passed. |
| Feasible-structure table | PASS | Note's table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}` matches code's `feasible_24_structures()` and the `D=6-2k+s, 0<=s<=k<=2, 4<=D<=6` derivation. |
| `Phi`/`U_24` boundary values | PASS | Code checks `U_24(192)=0.39787735586995354 <= 0.40 < U_24(196)=0.4044743454859817`, and `U_24(200)=0.4110713351020099 > 0.40`; matches note. |
| Structured-base results match note | PASS | All six rows (`B_49,B_50,gm_49,gm_50,Sm_49,Sm_50`) match note table exactly (hits, d4 shifts, structs, max beta). |
| Random-base / targeted-D6 results match note | PASS | Random L=196: 8 bases, 0 hits; L=200: 6 bases, 0 hits. Targeted: 12 bases L=196 and 10 bases L=200, 0 hits. `constructive_d6_found=False`. Matches note. |
| "No D=6" claim scoped to searched range | PASS | Note states "no witness found in searched range" / "not over all balanced primitive pairs"; code enforces D=4 for structured-base d4 shifts and reports no D=6 example found. |
| Primitivity / non-rotation / balance guards | PASS | Code checks `is_balanced_comp` and `is_primitive` for bases; checks `is_primitive(S)` and excludes rotations of `g` for hits. Transposition preserves composition. |
| Mutation guard | PASS | `--mutate` flips the Phi boundary (`U_24(196)<=0.40`) and fails with exit 1. |
| Determinism / stdlib-only | PASS | Uses only `math`, `random`, `sys`; deterministic seeds (`5062461-5062464`); no network/filesystem input. |
| Research-doc integrity check | PASS | `python3 scripts/check-research-docs.py` passed. |

## 3. Minor observations (non-blocking)

- O-1 (non-repair): the note's phrase "s counts common mismatch positions whose
  rotated-`g` letters differ" is slightly informal; the code makes the meaning
  explicit as `g_{p+r} != g_p` at an intersection position (i.e. the position
  contributes to `D_g(r)` as well as to both mismatch sets), which is the
  quantity entering `D = |M1|+|M2|-2k+s = 6-2k+s`. No mathematical ambiguity in
  the code or formula.
- O-2 (non-repair): the mutation guard is a single sentinel (Phi boundary). The
  main structural invariants are protected by many internal assertions
  (`D_g(r)==Dformula`, feasibility, profile prefix/sum, primitivity/non-rotation).
  Adequate for this finite search note.
- O-3 (non-repair): `gm` and `Sm` give identical counts in the scanned range, as
  the note already observes; both are checked separately.

## 4. Repairs

None required. No R-... IDs assigned.

## 5. Verdict

**PASS.**

The audited note is within scope, makes no closure/O1/L_cp/general-lower-bound
claim, and its reported numbers match the deterministic verifier exactly. The
negative D=6 (0,0,6) finding is correctly scoped to the searched normalized
transposition range (named structured bases plus 36 deterministic random balanced
primitive bases across L=196/200 in the two scans).

## 6. Ledger

- Question: Is `aa094fe58e53f249ae62d4611838624cdb5fa320` (`bl-balanced-24-d6-direct-506.md`
  + verifier) a valid, scope-compliant finite direct-search note?
- Result: PASS. Verifier and mutation guard behaved as claimed; reported
  structured/random/D=6-search results match; no closure claim; scope lock and
  O1/L_cp non-claim caveats are respected.
- Epistemic class: audit of a finite computation / targeted-search note
  (negative in searched range). No new mathematical closure.
- Assumptions: scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
  audit runs on the fetched target commit in an isolated worktree.
- Evidence: commands in §1; checklist in §2; target files at `aa094fe`.
- Failed approaches: none (audit only; no repairs needed).
- Recommended next packet: per target note §4 - attempt an explicit D=6 (0,0,6)
  constraint construction (fix shift `r` with `D_g(r)=6` on a structured balanced
  base and solve for a disjoint swap realizing a distance-4 shift) or prove a
  structural obstruction for disjoint-mismatch `(2,4)` realizations on balanced
  bases.
- Branch: `research/506-s51-bl-balanced-24-d6-direct-audit-20261229`
- Commit: (this audit commit)
