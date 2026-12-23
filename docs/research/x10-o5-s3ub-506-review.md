# Independent audit: x10-o5-s3ub-506 (O5 S3 upper-bound obstruction, B=L, eps=1/20)

Audit target (as given): branch `origin/research/506-s50-o5s3ub-20261223` at
`d6cf4132aa90e643c569d4c1bdd8e38e43e17e37` (note
`docs/research/x10-o5-s3ub-506.md`, verifier
`docs/research/verify_506_x10_o5_s3ub.py`). Scope lock read first:
`docs/research/joint-input-linear-goal-506.md` (exactly `eps = 1/20`, B=L
slice, unknown `h >= L >= 2`, `N_A <= C N*` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`). O5/E23 gap-map entry read
(`docs/research/m2-gap-map-506.md`, E23 OPEN). Also read: `x10-o5-orderk-506.md`
+ review (R-O5O5-1..3), `x10-o5-gate-506.md` + review (R-GATE-1),
`x10-o5-resprime-506.md` + review, and cited fs/order3/near-far/order4/order3c
context as needed. Repaired/audited forms used only.

Independent verifier (this audit): `docs/research/verify_506_x10_o5_s3ub_audit.py`
(my own code, no code reuse, Python stdlib only, 369 checks, 0 failed, <1s).
It independently checks p_loc/ln2/s(400) brackets, the K_req formula bracket
from the note's stated P/Sigma0/s, window arithmetic, the alternating/Bonferroni
identities on rational atom models, the Q/B_k window equivalence, the
moment-freedom witnesses and range, imported Triple_far/pair_far display
consistency, K_req-vs-W_full gap consistency, note pins, and absence of the
old wrong bracket from the main note text.

Target verifier rerun: `python3 docs/research/verify_506_x10_o5_s3ub.py` =>
`71 checks, 0 failures, OK` (after R-O5S3-1; the verifier's own logic is
stdlib/Fraction but it loads `verify_506_x10_o5_fs.py`/`verify_506_x10_o5_order3.py`
with numpy-import stripping, so it has an execution dependency on those module
files and their parseability).

## 0. Verdicts

1. **Window computation (a): S_3 window [Triple_far, S_2-K_req) correctly derived from imported audited values; arithmetic/signs/endpoints.** **PASS (after R-O5S3-1).** The logical derivation is correct: odd `k=3` gives `Q <= B_3 = P - p_loc + Sigma0 - S_2 + S_3` (I-OK Thm 2.1 / Lemma 2.2), hence `Q < Q_box` is certified by `A_3 > K_req` iff `S_3 < S_2 - K_req` (Lemma 2.1 in the note). Endpoints/signs are right. The arithmetic `S_2 - K_req` was wrong in the original by ~`2.1e-10` because the K_req bracket was not the formula value (see R-O5S3-1); repaired to the formula-derived self-consistent bracket `0.2529485873560844 <= K_req <= 0.2529485873560845`, giving `S_2-K_req in [0.0685823963617065, 0.0685823963617066]`. The imported `Triple_far = 0.006261562929628...` lower bound is below the window end; window is nonempty (width ~0.062321). No audited S_3 upper bound/value is claimed.

2. **Obstruction lemma (b): two-point/marginal obstruction mathematically correct.** **PASS.** Lemma 3.1 is correct. On support `{0,1,2,3}` the constraints `sum p_i=1`, `sum i p_i=EN`, `sum C(i,2)p_i=EC2` give the unique affine solution `p_2=EC2-3p_3`, `p_1=EN-2*EC2+3p_3`, `p_0=1-EN+EC2-p_3`, `EC3=p_3`. Feasibility reduces to `p_3 in [max(0,(2*EC2-EN)/3), min(EC2/3, 1-EN+EC2)] = [0, EC2/3]` for the F1_140 values (`EN=1.026767...`, `EC2=0.417453...`). The three displayed witnesses (`p_3=0`, `12/100`, `EC2/3`) are non-negative, sum to 1, and have identical `S_1=Sigma0`, `S_2` but `S_3 = p_loc*p_3` equal to `0`, `0.092426600416...` (above window end `0.068582396361...`), and `S_2/3 = 0.107176994572...` respectively. This implies no S_3 upper bound from two-point data alone and gives the stated above/below-window examples. Corollary 3.2 follows.

3. **Frontier/witness claim (c): "no above-gate witness found" correctly scoped as imported audited (I-QS) and not overstated as exhaustive proof.** **PASS.** The note states "imported audited (I-QS) ... no word with Q at or above (7/30-s)/2 in its tested family; closest 0.004093 below the gate at Y105" and "This packet adds no new witness." It does not claim an exhaustive proof.

4. **Status/option classification (d): option (b) delivered; S_3 remains undetermined; O5 remains OPEN; no milestone/lower bound claimed.** **PASS.** The note clearly labels option (b) as the decisive delivered step, states S_3 is undetermined by the record (window open), and repeats "O5 stays **OPEN**" / "no general lower bound is claimed" / "no milestone is completed" in status, body, honesty, and ledger.

5. **Scope/hygiene: exactly epsilon=1/20, B=L slice stated, no label upgrade, no new axiom/sorry/admit, no merged theorem contradicted.** **PASS.** `eps=1/20` and `B=L` are stated throughout; no other noise rate considered. No `axiom`/`sorry`/`admit`/`native_decide` introduced. No theorem is contradicted; the note only records an obstruction to the S_3 upper-bound route.

6. **Verifier: rerun passes; pinned/non-vacuous checks.** **PASS with repairs R-O5S3-1, R-O5S3-2.** Target verifier reran as `71 checks, 0 failures, OK`. Checks are mostly pinned/non-vacuous (exact rational equalities, strict inequalities, mutation anchor). R-O5S3-1 fixed the wrong hard-coded K_req/window values in the verifier to match the repaired note. R-O5S3-2: the verifier header claims "Standard library only" but it loads `verify_506_x10_o5_fs.py` / `verify_506_x10_o5_order3.py` via source exec after stripping numpy imports; its own logic is stdlib but execution depends on those local modules being parseable (and the stripping hack is a coupling). This is the same pattern as R-O5O5-1. The independent audit verifier avoids this (no code reuse, stdlib only).

## Repairs made

- **R-O5S3-1 (K_req bracket provenance/arithmetic, 2026-12-23).** Replaced the
  misattributed "imported bracket (I-O3C)" `0.2529485871470254 <= K_req <=
  0.2529485871470259` (not present in I-O3C/orderk and inconsistent with the
  note's stated `P,Sigma0,p_loc,s(400)` formula by ~`2.1e-10`, a rounded-`P`
  artifact) with the formula-derived self-consistent bracket
  `0.2529485873560844 <= K_req <= 0.2529485873560845` (consistent with the
  imported I-O3C/I-OK gap `K_req - W_full = 0.246581820809...` at rounded-`P`
  display precision). Window end moved from `0.068582396570...` to
  `0.068582396361...` (delta `2.1e-10`, negligible vs width `0.0623`).
  Obstruction conclusion unchanged. Applied to note and target verifier.
- **R-O5S3-2 (verifier dependency claim, 2026-12-23, recorded).** Target
  verifier header says "Standard library only" but depends on loading local
  `verify_506_x10_o5_fs.py`/`verify_506_x10_o5_order3.py` (numpy stripped by
  source rewrite). Not mathematically material; recorded; independent audit
  verifier is stdlib-only with no code reuse.

## Files

- `docs/research/x10-o5-s3ub-506.md` (R-O5S3-1 repair + dated repair note)
- `docs/research/verify_506_x10_o5_s3ub.py` (R-O5S3-1 value update)
- `docs/research/verify_506_x10_o5_s3ub_audit.py` (independent audit verifier)
- `docs/research/x10-o5-s3ub-506-review.md` (this review)
- `docs/research/m2-gap-map-506.md` (E23 audit-status appended; O5 remains OPEN)

## Required checks

- `python3 docs/research/verify_506_m2_gap_map.py` => `OK`
- `python3 scripts/check-research-docs.py` => `All checks passed.`

Overall for merge into `optimal-noisy`: **PASS with repairs R-O5S3-1..R-O5S3-2 (R-O5S3-1 applied to note/verifier; R-O5S3-2 recorded). The S_3 window derivation, two-point moment-freedom obstruction, and OPEN/no-milestone status are mathematically correct after repair; O5 remains OPEN (E23).**
