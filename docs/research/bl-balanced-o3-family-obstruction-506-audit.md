# Audit: O3 centred-pattern family obstruction (#506 M2, exactly `epsilon=1/20`)

Status: **independent audit note; PASS (defensible at stated scope).** 2026-12-30.
No M2 closure, no general lower bound, no new mathematical claim.

Audited commit: `c9e9c598583f3de86af7082a25e356b910b5c7a0` (worktree
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_o3_family_506`,
cherry-picked into this audit branch for local verification).

Audited artifacts:
- [bl-balanced-o3-family-obstruction-506.md](bl-balanced-o3-family-obstruction-506.md)
- [verify_506_bl_balanced_o3_family_obstruction.py](verify_506_bl_balanced_o3_family_obstruction.py)

Independent audit verifier:
- [verify_506_bl_balanced_o3_family_obstruction_audit.py](verify_506_bl_balanced_o3_family_obstruction_audit.py)

Scope lock (audited as stated): exactly `epsilon=1/20`; primitive circular
singleton own-length-`L` spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B>=L`, `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`. No other noise rates.

## Checks performed

1. **Original verifier run (source commit/worktree).**
   `python3 -I docs/research/verify_506_bl_balanced_o3_family_obstruction.py`
   passed (`OK` on W/O/C/L). `--mutate` exited 1 and reported
   `OK: --mutate caught 4/4 blocks`.

2. **Independent recomputation (no shared code).** The audit verifier
   reconstructs `O3a` (seed 50661, `h=7000,L=1000`, variant columns
   `100,450,800`, near-copy anchors `2000,3500,5000`) and the stranger
   modification `O3a*` from the note's deterministic rule. It independently
   confirms:
   - `O3a,O3a*` primitive, `h=7000`, `F*=F` (edit range `999..1711` does not touch
     `F=S[0,999)`); exactly 26 changed positions, matching the note's list
     (position 999 already equals `F[94]`).
   - `c_{O3a}(F)=c_{O3a*}(F)=1`.
   - Named near-copy windows at `2000,3500,5000` differ from `F` only at
     `100,450,800` respectively, each has cyclic count 1, and each has the stated
     cyclic advance at its variant column.
   - `min_{0 <= s <= lambda-k_S} c(F[s:s+k_S]) = 3` for both (`k_S=39`).
   - Centred pattern `P` (blocks `F[94,107),F[444,457),F[794,807)`, offsets
     `0,350,700` from base 94) covers the variant columns `100,450,800`.
   - `c_{O3a}(P)=1` (anchor 94 in pattern coordinates = window start 0).
   - `c_{O3a*}(P)=2` with pattern-coordinate anchors `94,999` (window starts
     `0,905`).
   - Stranger window `S*[905:1904)` matches `P`, differs from `F` at 708
     positions, and agrees with `F` at `100,450,800`.

3. **Mathematical/scope audit.**
   - Lemma O3-FAM-OBS (1): follows from T3-CERT(3) as imported — a near-copy
     differing from `F` only at `a_j` cannot satisfy a pattern that fixes
     `(a_j,F[a_j])`. The audit verifier also checks the direct mismatch.
   - Lemma O3-FAM-OBS (2): is exactly the `C2` equality condition
     (`c_S(P) >= c_S(F)`, equality iff no extra anchor matches `P`); the O3-type
     definition constrains only the named near-copies, so a stranger anchor is
     not excluded by definition. This is a correct logical boundary.
   - Lemma O3-FAM-OBS (3): the finite witness `O3a*` satisfies the stated
     O3-type window properties and breaks certification by the centred pattern;
     this is a valid obstruction to "centred-column pattern is an unconditional
     O3-type family certificate".
   - The note correctly does **not** claim `O3a* in C_506(1000)`, does **not**
     claim M2 closure, does **not** claim a general lower bound, and does **not**
     claim no other three-block pattern certifies `O3a*`. The named
     `Centred3(O3)` family is explicitly marked semantic/conditional.

4. **Arithmetic.** `k_S=39`, blocks `13,13,13`, `d1=363`, `d2=713`,
   `lambda-d2+1=287 <= L`, `C(963,3)=148,379,361`, `C(962,2)=462,241`.

5. **Doc hygiene.** `python3 scripts/check-research-docs.py` passes (see run log
   in commit message / local run).

## Defects / notes (non-blocking)

- **Doc link defect (minor):** the note references
  `bl-balanced-o3-witness-cert-506.md` as "merged O3 witness certificate note",
  but that filename is absent in this tree. The original verifier's link block
  does not check this reference. This does not affect the mathematical claim; it
  should be repaired when the intended witness-cert note is present/renamed.
- **Notation (minor):** "stranger anchor 905" is used informally for the window
  start; the precise pattern-coordinate anchor is `999` (equivalently window
  start `905`), which the note states explicitly in parentheses. No mathematical
  ambiguity.

## Verdict

**PASS (defensible).** The audited obstruction is mathematically coherent and
independently recomputed: the centred-column three-block pattern excludes the
named O3 near-copies but is not an unconditional O3-type family certificate, as
witnessed by `O3a*`. The note's scope boundaries are explicit and preserved.
This audit does not claim M2 closure and does not claim any general lower bound.
