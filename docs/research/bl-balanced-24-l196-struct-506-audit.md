# Independent audit of the balanced (2,4) L>=196 D=4/5/6 structural note (#506 milestone 2)

Status: **independent audit**, session 51, 2026-12-29, branch
`research/506-s51-bl-balanced-24-l196-struct-audit-20261229`, based on
`origin/research/506-s51-bl-balanced-24-l196-struct-20261229` at
`8cd5ffdf5777ca32125fc432070ec4d70445f947` (verified by
`git rev-parse FETCH_HEAD` after
`git fetch origin research/506-s51-bl-balanced-24-l196-struct-20261229`).
The audited objects are
`docs/research/bl-balanced-24-l196-struct-506.md` (279 lines) and
`docs/research/verify_506_bl_balanced_24_l196_struct.py` (643 lines), as
added by `8cd5ffdf`. I did not write the audited note and I did not edit
the audited branch. Exactly `epsilon = 1/20` symmetric substitution; no
other noise rate. No Lean; no manuscript change; no milestone completion
is claimed here (the audited note claims none either).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2: exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Context read on `origin/optimal-noisy` / audited branch base:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[bl-balanced-23struct-506.md](bl-balanced-23struct-506.md),
[bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md),
[bl-balanced-24-family-506.md](bl-balanced-24-family-506.md),
[bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md),
[bl-balanced-fullprofile-polar-506.md](bl-balanced-fullprofile-polar-506.md),
[bl-balanced-d2next-506.md](bl-balanced-d2next-506.md). The audited note's
imports match these accepted notes.

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | (2,4) intersection table / D=4,5,6 structural constraints | **PASS** (Sec. 1): formula `D=e1+e2-2k+s=6-2k+s`, `0<=s<=k<=2`, floor `D>=4` gives exactly `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`; excluded cases correct. |
| 2 | Cycle-partition extension for D=4/5/6 and DNA/binary alphabet note | **PASS** (Sec. 2): partitions into parts >=2 are `{(4),(2,2)}`, `{(5),(3,2)}`, `{(6),(4,2),(3,3),(2,2,2)}`; DNA D=5 witness `TTAGTTGT`, h=1 gives one 5-change cycle (independently rechecked); binary even-cycle sanity is correct. |
| 3 | Balance+composition consequences stated as necessary, not excluding | **PASS** (Sec. 3): the note correctly labels the run-contribution equations as necessary and does not claim they exclude any listed partition; D=4 (2,2) satisfiable is consistent with imported 23struct/family evidence. |
| 4 | No closure claim / no nonexistence claim | **PASS** (Sec. 4): status, §4, §5, and ledger explicitly state no witness, no nonexistence/closure claim, no BAL-BL-SEP/O1/O2/O3/C-e2/milestone-2 closure, no general lower bound, no other noise rates. |
| 5 | O1/L_cp caveat | **PASS** (Sec. 4): §4 states "O1/`L_cp` residual obligations remain separate"; §5 and ledger repeat the non-closure of O1/O2/O3 and O1 residual obligations; consistent with scope lock's O1 definition. |
| 6 | Scope lock epsilon=1/20 and model constraints | **PASS** (Sec. 5): note states exactly `epsilon=1/20`, `B=L>=4`, `4|L`, balanced equal-composition primitive pairs, unknown length, estimator gets neither h nor B (via imported conventions), no other noise rates / no general lower bound. |
| 7 | Verifier and research-docs checks | **PASS** (Sec. 6): original verifier `OK (43585028 checks)`, `--mutate` exits 1 with the stated D=5 DNA-parity mutation message; `python3 scripts/check-research-docs.py` passes. |

Overall verdict: **PASS**. No fatal error, no false closure claim, no scope
violation found. Findings F1-F3 are minor expository/citation issues and do
not change any mathematical conclusion.

## 1. D=4/5/6 structural constraints for (2,4)

Independently re-derived:

- `e1+e2=6`, `0 <= s <= k <= min(e1,e2)=2`,
  `D = e1+e2-2k+s = 6-2k+s` (same intersection formula as
  [bl-balanced-23struct-506.md](bl-balanced-23struct-506.md) §1).
- Enumeration: `(0,0,6),(1,0,4),(1,1,5),(2,0,2),(2,1,3),(2,2,4)`.
- Balanced floor `D>=4` excludes `(2,0,2),(2,1,3)`. Triangle `D<=6` is
  satisfied by all remaining rows. The surviving set is exactly
  `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`.

This matches the note's §1 table and the verifier's `[B]` algebraic table
(`FEASIBLE_24`). The note's statement "same as (3,3) because e1+e2=6 and
min(e1,e2)=2" (in the 24-l200-search note) is also consistent; the audited
note correctly gives the (2,4) derivation directly.

The local structural descriptions are consistent: for e1=2 the closest
alignment is a size-2 mismatch set; in an equal-composition balanced pair a
Hamming-2 mismatch is a transposition (imported from
[bl-balanced-24-family-506.md](bl-balanced-24-family-506.md) §0 context;
the composition argument is standard and is used only as interpretation, not
as a hidden new proof obligation).

## 2. Cycle-partition extension and D=5 DNA witness

Partitions of D into integers >=2 are exactly as stated:
- D=4: `(4),(2,2)`.
- D=5: `(5),(3,2)`.
- D=6: `(6),(4,2),(3,3),(2,2,2)`.
The verifier checks this by exhaustive partition enumeration.

The D=5 DNA witness was independently rechecked:

```
w = TTAGTTGT, L=8, h=1
D = 5
cycle [0,1,2,3,4,5,6,7] values [T,T,A,G,T,T,G,T] changes 5
```

This refutes "D=5 parity-forbidden over DNA" and is the right mutation
target. The note correctly limits the claim: odd cycle-change counts are
realizable over alphabets of size >=3; the binary evenness obstruction is a
separate true statement over a binary alphabet and is not used as a DNA
obstruction.

The verifier also constructs a `(3,2)` D=5 witness at `L=8,h=2` and sanity
checks binary-cycle evenness on 200 sampled binary cycles for each of
`m in {5,7,8,9,13}`. These are finite supporting checks; the general binary
evenness reason is sketched in text and is mathematically straightforward.

## 3. Balance+composition consequences

The note's balance equations are necessary conditions: constant cycles
contribute multiples of `m_c=L/d` to one letter count, 2-change cycles
contribute `(r,m_c-r)`, etc., and totals must equal `L/4` for balanced
words. The note does not claim these equations exclude any of the listed
partitions for balanced primitive DNA words; it explicitly says "This is a
necessary modular/integer constraint. It does **not** by itself exclude any
of the partitions ..." That is the right epistemic boundary.

The verifier's `[D]` checks the 2-change two-run structure and the
`D=4,(2,2)` balance decomposition on exhaustive balanced words at `L=8`
and sampled balanced words at `L=12,16,20` (60 per length). It checks
structural consistency, not exclusion.

## 4. No closure / O1/L_cp caveats

No closure claim is made. The status line says "no witness; no
nonexistence/closure claim". §4 says "This is a structural summary, not a
closure argument". §5 says "No non-`SEP*` (2,4) witness found", "No proof
that no balanced (2,4) non-`SEP*` pair exists at `L>=196`", "No closure of
BAL-BL-SEP, O1/O2/O3, C-e2, or milestone 2", "No general lower bound, no
other noise rates, no Lean-checked statement". The ledger repeats the same
boundary.

O1/L_cp is preserved as a separate obligation: §4 states "O1/`L_cp`
residual obligations remain separate"; ledger states "O1/`L_cp` residual
obligations remain separate" and "No O1/`L_cp` resolution". This is
consistent with the scope lock and with
[bl-balanced-residual-506.md](bl-balanced-residual-506.md) as imported by
the referenced notes.

The 4k-threshold discussion is also non-closing: it correctly distinguishes
the `Phi`/4k lower-bound threshold from realizability ("realizability
still open", "realizability open").

## 5. Scope lock

The note complies with the scope lock:
- exactly `epsilon = 1/20` (stated repeatedly);
- primitive circular singleton own-length `L`-spectrum fibre truths,
  unknown length `h>=L>=2`, `B=L`, balanced equal-composition;
- no other noise rates, no fixed-L extension claim, no general lower
  bound, no milestone completion claim;
- no Lean claim, no manuscript change.

No forbidden claim (general lower bound, other noise rates, milestone
completion) appears.

## 6. Verifier reproduction

Commands run in the audited worktree (this audit branch, detached content
identical to `8cd5ffdf` for the audited files):

```bash
python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py
#  A: 6 checks
#  B: 43533413 checks
#  C: 19330 checks
#  D: 32247 checks
#  E: 25 checks
#  F: 7 checks
# OK (43585028 checks)

python3 -I docs/research/verify_506_bl_balanced_24_l196_struct.py --mutate
# MUTATION FAIL (1 bad case): D=5 was treated as parity-forbidden over DNA alphabet
# exit 1

python3 scripts/check-research-docs.py
# research documentation integrity checks passed
```

Independent spot checks (exact arithmetic / direct evaluation) confirmed:
- (2,4) feasible table `{(0,0,6),(1,0,4),(1,1,5),(2,2,4)}`;
- `Phi(192,2,4)=0.39787735586995360257216512921315428427797816135680005613460621932379493727886518`;
- `Phi(196,2,4)=0.40447434548598176791754650066403267829959241959318601192730409764740590949282682`;
- `Phi(200,2,4)=0.41107133510200993326292787211491107232120667782957196772000197597101688170678847`;
- `f^2+48*f^4 = Phi(192,2,4)` to the checked precision; `f^2+49*f^4 = Phi(196,2,4)` to the checked precision (tail terms are astronomically small but included in Phi);
- `D(TTAGTTGT, rot_1)=5` with one 5-change cycle.

## 7. Minor findings (non-fatal)

- **F1 (citation label, minor).** The note cites
  `bl-balanced-d2next-506.md, Lemma 1` for the balanced floor
  `D_w(h)>=4`. The 23struct note uses the same label, but the d2next note
  does not visibly label that statement as "Lemma 1". The imported fact is
  correct and present in d2next; only the label is informal.
- **F2 (notation ambiguity, minor).** §5 says "No proof that `D=5` or
  `D=4`-via-`(2,2)` is unrealizable..." The token `(2,2)` is ambiguous:
  elsewhere it denotes the cycle partition `(2,2)` of D=4, while the
  intersection row with D=4 is written `(2,2,4)`. Context suggests an
  intersection-row meaning, but the notation should be disambiguated in a
  follow-up edit.
- **F3 (ledger placeholder, minor).** The audited note's ledger line
  `Commit: (this commit)` was left as a placeholder in the committed note.
  Harmless, but less precise than naming `8cd5ffdf`.

No repair was applied to the audited note on this audit branch.

## 8. Recommended next action

Audit verdict is PASS. The note is safe to keep as a small structural
research note. A follow-up editorial patch could disambiguate F2 and
resolve F1/F3, but no mathematical correction is required.

## Ledger

**Question:** Is `8cd5ffdf` (`docs/research/bl-balanced-24-l196-struct-506.md`
and `docs/research/verify_506_bl_balanced_24_l196_struct.py`) mathematically
and scope-wise sound as a small (2,4) L>=196 D=4/5/6 structural note?

**Result:** PASS. The (2,4) `(k,s,D)` table is correct; the D=4/5/6
cycle-partition extension is correct; the D=5 DNA realizability witness is
correct and the binary-vs-DNA parity caveat is stated in the right
direction; balance/composition constraints are presented as necessary and
non-excluding; no closure/nonexistence claim is made; O1/L_cp residual
obligations remain explicitly separate; scope lock (epsilon=1/20 only) is
respected. Original verifier passes (`OK (43585028 checks)`), mutation
fails as stated, and `scripts/check-research-docs.py` passes.

**Epistemic class:** [proved] for the intersection formula/table and
cycle-partition enumeration; [proved/witnessed] for the D=5 DNA example and
binary-cycle evenness sanity; [finite evidence] for sampled structural
searches in the verifier; [judgement] for the overall audit verdict and
minor findings.

**Assumptions:** scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`epsilon=1/20`; `B=L>=4`, `4|L`; balanced equal-composition primitive
pairs; imported balanced-floor/triangle/Phi/family facts as cited.

**Evidence:** commands reproduced in Sec. 6; independent arithmetic/spot
checks in Sec. 6; audited files at `8cd5ffdf5777ca32125fc432070ec4d70445f947`.

**Failed approaches:** none needed; no repair was required.

**Recommended next packet:** [judgement] if this line continues, target an
explicit balanced (2,4) realization/obstruction for the unobserved rows
`(1,1,5)` or `(2,2,4)`, or a proof-level argument separating those rows;
keep O1/L_cp and L>=200 4k-threshold realizability separate.

**Branch:** `research/506-s51-bl-balanced-24-l196-struct-audit-20261229`
**Commit:** (this audit commit)
