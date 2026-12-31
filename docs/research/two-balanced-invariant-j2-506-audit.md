# Independent audit: two-balanced-invariant-j2-506 (commit 26d19afcf) (#506 M2)

**Date:** 2026-12-31
**Audit target:** commit `26d19afcf` (`Add J2 (A,CGT) balanced-invariant obstruction note+verifier (#506 M2)`) in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_fam3_506` (branch source worktree).
Audited files:
- `docs/research/two-balanced-invariant-j2-506.md`
- `docs/research/verify_506_two_balanced_invariant_j2.py`

**Scope lock (from note/goal):** exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching permitted; `n` iid
uniform-start oriented reads of common length `L`; estimator receives neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. Milestone 2 only. No closure claim.

## 0. Verdict

**PASS (defensible).** The algebraic J2 (A,CGT) balanced-invariant
characterization, the explicit obstruction witness, the informative
complement statement, and the scoped non-claims are mathematically consistent
and supported by the checked evidence. No M2 closure claim is made.

Minor non-blocking finding recorded below (R-J2-AUD-1).

## 1. Checks performed

- Confirmed target commit content (`git show --name-only/stat 26d19afcf`):
  adds only the named note and verifier (497 insertions).
- Read the audited note and verifier in full.
- Read cited context notes on `origin/optimal-noisy`:
  [two-meter-506.md](two-meter-506.md) and
  [two-multirun-meter-cert-506.md](two-multirun-meter-cert-506.md) for WM
  notation/formulas and the imported TWO witness values.
- Independently recomputed the key algebra:
  - basis vectors satisfy `A_{v,1}=v0+vA==0`, `A_{v,2}=3*v0+vC+vG+vT==0`;
  - general invariant solution `(a,-a,b,c,-3a-b-c)` is an integer combination of
    the stated basis (`p=-c, q=b+c`), so basis spans the invariant lattice;
  - `D_{C-G}=f_C-f_G`, `D_{C-T}=f_C-f_T`,
    `D_A=h-f_A-3*f_T=f_C+f_G-2*f_T`, and graph-side WM(1) identity
    `D_v = v0*C_res + sum v_b F_b^{all,res}` match for the witness decomposition;
  - equivalence `(D_{C-G},D_{C-T},D_A)==(0,0,0) <=> f_C==f_G==f_T` holds.
- Independently recomputed witness `S_bal = A^300 + (CTGA)^15 + (CGT)^60 + (GACT)^15`:
  `h=600`, `f=(330,90,90,90)`, maximal A/CGT blocks >= `L'=99` are
  `[0,300)` and `[360,540)`, `Nbad_geom = Nbad_pattern = 316`.
- Independently recomputed WM mean collapse:
  `E Z_v = q0*sum_b v_b - (K-q0)*v_0` for all three basis weights on `S_bal`.
- Independently recomputed informative sibling (single-letter mutation
  `S_bal[300]: C -> A`): `f=(331,89,90,90)`, `D_{C-G}=D_{C-T}=D_A=-1`, means
  differ from balanced collapse, and `L'*Vsp = 36533/11880000 <= 4 = D^2*Vsig`
  for `v^(C-G)` at `L'=99`.
- Independently recomputed imported TWO witness (Random(50657),
  `A^4500+R1+(CGT)^400+R2`, `h=6000`): `f=(4561,471,491,477)`,
  `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8`; WM(5) margins match the note:
  `L'*Vsp(C-G)=963223/29970000 <= 1600`, `L'*Vsp(A)=5457541/374625000 <= 1024`.
- Ran audited verifier and mutation check.
- Ran independent audit verifier (self-contained, no import of audited
  verifier) including a truly exhaustive small-range equivalence check.
- Ran `python3 scripts/check-research-docs.py`.

## 2. Claim audit

| Claim | Result | Notes |
| --- | --- | --- |
| Scope lock / no-closure framing | PASS | Matches #506 M2 scope; note states "No closure claim..." throughout. |
| J2 shape / invariant basis | PASS | `A_{v,1},A_{v,2}` equations and basis membership/span verified independently. |
| Lemma J2-BAL algebra | PASS | WM(1)/(2) specialization and equivalence (a)<=>(b)<=>(c) verified. |
| S_bal witness counts/blocks/Nbad | PASS | `f=(330,90,90,90)`, blocks `[0,300)`,`[360,540)`, `Nbad=316` by geometry and pattern. |
| Mean collapse on S_bal | PASS | All basis means equal `q0*sum v_b - (K-q0)*v_0`. |
| Informative sibling | PASS | Mutation gives `D_v=-1` for basis and WM(5) passes for `v^(C-G)`. |
| Imported TWO values | PASS | Counts and `D_v`/WM(5) margins match `two-meter-506.md` values. |
| Verifier `--mutate` behavior | PASS | Exits 1 with `FAILED: MUTATION injected`. |
| Link targets | PASS | Referenced local research notes exist. |

## 3. Minor finding (non-blocking)

- **R-J2-AUD-1 (wording only):** `two-balanced-invariant-j2-506.md` says
  "finite/exhaustive checks in verifier [A], [E]" and the verifier comment in
  `check_E` says "Exhaustive small integer check...". The implementation is a
  300-sample random sanity check (deterministic seed), not an exhaustive
  enumeration. This does not affect correctness: Lemma J2-BAL is proved
  algebraically in the note, and the equivalence is additionally checked by
  the independent audit verifier over a truly exhaustive small bounded range.

No repair applied to the audited note/verifier (audit-only packet; source is
the named commit in the other worktree).

## 4. Scope / decomposition note

The witness is described as J2 (A,CGT) shape. Its explicit decomposition is
`A^300 + (CTGA)^15 + (CGT)^60 + (GACT)^15`: two named winding classes (A, CGT)
plus residual blocks CTGA/GACT (period 4, counted in `C/F_b^{all}` residual).
This is consistent with the WM algebra and with the same decomposition
convention used by `two-meter-506.md` (named run classes + residual). The
note's Nbad claim is explicitly over maximal A/CGT run blocks only, which is
the relevant geometric quantity for that decomposition. No closure claim.

## 5. Evidence

- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_fam3_506 && python3 -I docs/research/verify_506_two_balanced_invariant_j2.py`
  -> `two-balanced-invariant-j2-506: OK (1256 checks)`, exit 0.
- `cd /mnt/slow-drive/workspace/assemblyp1-session51-20261223/blbalanced_two_meter_fam3_506 && python3 -I docs/research/verify_506_two_balanced_invariant_j2.py --mutate`
  -> `AssertionError: FAILED: MUTATION injected`, exit 1.
- `python3 -I docs/research/verify_506_two_balanced_invariant_j2_audit.py`
  -> `two-balanced-invariant-j2-506-audit: OK (40450 checks)`, exit 0.
- `python3 -I docs/research/verify_506_two_balanced_invariant_j2_audit.py --mutate`
  -> `AssertionError: FAILED: MUTATION injected`, exit 1.
- `python3 scripts/check-research-docs.py`
  -> `research documentation integrity checks passed`.

## 6. Residual risks / next packet

- No `G_S`-computable test/certificate for the J2-BAL complement (`D_v!=0`
  and/or WM(5)) is provided or claimed; this remains below M2 closure.
- The S_bal witness is an algebraic/decomposition witness, not claimed to be a
  singleton own-length `L`-spectrum fibre witness for fixed `L`.
- Recommended next packet: a `G_S`-computable certificate/test for the J2
  complement (or an obstruction) on singleton fibres, kept below M2 closure.

## 7. Ledger

**Question.** Is commit `26d19afcf` (J2 (A,CGT) balanced-invariant
obstruction note+verifier) mathematically defensible at #506 M2 scope?

**Result.** PASS (defensible). Algebra, witness counts/blocks/Nbad, mean
collapse, informative sibling, and imported TWO values all check out;
verifiers pass and mutation detection exits 1. One minor non-blocking wording
finding (R-J2-AUD-1: "exhaustive" vs random sample in check_E).

**Epistemic class.** Independent audit record (algebraic re-derivation +
exact finite recomputation + source cross-check). No theorem closure, no M2
closure.

**Assumptions.** Scope lock in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
`origin/optimal-noisy` as merged source; WM notation imported from
[two-meter-506.md](two-meter-506.md).

**Evidence.** This note; independent audit verifier
[verify_506_two_balanced_invariant_j2_audit.py](verify_506_two_balanced_invariant_j2_audit.py);
audited source commit `26d19afcf`; commands in §5.

**Failed approaches.** None needed; no repair required.

**Recommended next packet.** `G_S`-computable J2 complement certificate/test
(or obstruction) on singleton fibres, below M2 closure.
