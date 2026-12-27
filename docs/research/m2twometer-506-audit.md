# Audit: TWO weighted multi-run WM certificate witness/obstruction (#506 M2)

**Verdict: FAIL (factual witness/block-decomposition errors; verifier checks wrong blocks).**

**Target.** `origin/research/506-s51-m2twometer-20261226` at `e59f445d`
("Add TWO weighted multi-run WM certificate witness/obstruction (#506 M2)").
Audited on branch `research/506-s51-m2twometeraudit-20261226` based on
`origin/optimal-noisy`.

**Scope lock (unchanged).** Exactly epsilon = 1/20 symmetric substitution,
primitive circular singleton own-length L-spectrum fibre truths of unknown
length `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads
of common length L, estimator receives neither h nor B, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only the M2 question stated by the note is in scope. No other noise rates, no
general lower bound, no milestone-2 closure claim.

## Inputs read

- `docs/research/joint-input-linear-goal-506.md` (scope lock).
- Target note: `docs/research/two-multirun-meter-cert-506.md` (e59f445d).
- Target verifier: `docs/research/verify_506_two_multirun_meter_cert.py` (e59f445d).
- Merged context on `origin/optimal-noisy`: `docs/research/two-meter-506.md`,
  `docs/research/xreprm-remaining-506.md`,
  `docs/research/medium-and-dominant-runs-506.md` (and their review/audit
  companions present on the branch).
- `HANDOVER.md` was requested by the packet but is not present in the worktree
  or on the target branch (`git show origin/research/506-s51-m2twometer-20261226:HANDOVER.md`
  fails).

## Mechanical checks

- `python3 -I docs/research/verify_506_two_multirun_meter_cert.py` on the
  target-branch tree: PASS (`OK: 292 checks passed (5 blocks: A B C D L)`).
- `python3 -I docs/research/verify_506_two_multirun_meter_cert.py --mutate`:
  fails as expected (`MUTATION: FAILED: WM(1) identity`, exit 1).
- `python3 scripts/check-research-docs.py` on the target-branch tree: PASS
  (`research documentation integrity checks passed`).
- Merge-clean: `e59f445d` is a single commit directly on top of
  `origin/optimal-noisy` (`git merge-base --is-ancestor origin/optimal-noisy
  origin/research/506-s51-m2twometer-20261226` true; no extra files beyond the
  note+verifier).

## Findings

### F1 (factual, material to the witness): CGT run block is misidentified

The note states the TWO main run blocks are `A-run [0,4500)` and `CGT-run
[4650,5850)` (lengths 4500, 1200), giving
`Nbad_geom = 6000 - (4500-999+1) - (1200-999+1) = 2296`, and reports "exactly
one length-999 window is CGT-periodic but not contained in the main CGT run
block (an accidental periodic window outside the listed run blocks)".

For the actual `S_TWO = A^4500 + R1 + (CGT)^400 + R2`, `R1,R2 = Random(50657)`
as in the verifier, position 4649 is `T` and positions 4650..5849 are the
placed CGT word. The maximal CGT-periodic match containing the placed CGT run is
`[4649,5850)` (length 1201): phase 2 at 4649 gives `T,C,G,...,T` over
4649..5849, while 4648 is `C` (not `G`) and 5850 is `G` (not `C`). Therefore
the listed CGT block `[4650,5850)` is not maximal.

Consequences (recomputed):
- Correct maximal blocks for `S_TWO`: `[0,4500)` and `[4649,5850)`.
- Correct `Nbad_geom(S_TWO,L') = 6000 - (4500-999+1) - (1201-999+1) = 2295`.
- With correct blocks there is no geometric/pattern difference: the start-4649
  window is CGT-periodic and is contained in the corrected maximal CGT block.
  The note's "accidental periodic window" is an artifact of the wrong block
  boundary, not a property of the realized run decomposition.

The verifier hardcodes `[(0,4500),(4650,1200)]` and therefore checks the wrong
decomposition and the wrong `Nbad_geom` value.

### F2 (factual, material to the layout claim): S2/S3 maximal blocks differ

The note claims `S2 = A^4500 + R1+R2 + (CGT)^400` and
`S3 = A^4500 + (CGT)^400 + R1+R2` have "the same `(h,f_b,D_v,Vsig)` and the
same `Nbad_geom = 2296` (Lemma WMC(2))". The `h,f_b,D_v,Vsig` equalities hold
(rearrangement). The `Nbad_geom = 2296` claim does not hold for maximal run
blocks:

- `S2` actual maximal CGT block is `[4796,6000)` length 1204 (extends left by 4
  chars into the adjacent random residual); correct `Nbad_geom = 2292` and
  pattern-bad count is 2292.
- `S3` actual maximal CGT block is `[4500,5702)` length 1202 (extends right by 2
  chars); correct `Nbad_geom = 2294` and pattern-bad count is 2294.

The verifier hardcodes `[(0,4500),(4800,1200)]` / `[(0,4500),(4500,1200)]`
(placed strings, not maximal run blocks), so it passes while certifying the
wrong statement. Lemma WMC(2) is also misapplied here: it requires the multiset
of run-block lengths to be fixed, but reordering can change maximal-block
boundaries when adjacent residual letters happen to continue the periodic word.

### F3 (factual, small): S_frag block boundary off by one

The note/verifier use A-run pieces `(0,500),(501,3999)` and CGT block
`(4650,1200)` for `S_frag`. Recomputed maximal blocks are
`(0,500),(501,4000),(4649,1201)` (the swapped-in `A` at 4500 extends the right
A piece by one; the CGT boundary is the same off-by-one as F1). Correct
`Nbad_geom(S_frag)=2795` (pattern-bad 2795), not 2797. The qualitative
obstruction direction remains: 2795 > 2295 and the Vsp values are computed from
the string and are correct (`L'*Vsp(S_frag)=1097443/29970000`,
`L'*Vsp(S_TWO)=963223/29970000`).

### F4 (clarity): Nbad naming is slightly compressed

The note introduces `Nbad_geom` and then uses `Nbad(S,L')` (imported WM notion)
and "pattern-based bad-window count" in nearby lines. After F1 is repaired, the
note should state explicitly whether the reported count is the WM bad-window
count (maximal-match/outside-periodic-window count) or the geometric block
count; in this witness they are equal once blocks are maximal.

## Non-findings / checks that passed

- Scope lock is copied faithfully and the note stays inside M2.
- No theorem/closure claim is made; status is "Exact small checked step ... No
  closure claim for milestone 2".
- Epistemic labels are mostly clear (proved algebraically / numerical witness /
  explicit obstruction witness / information-theoretic determination stated as
  non-algorithmic).
- The WMC(1) containment bound and the WMC(3) WM-margin sufficient condition
  are algebraically plausible given the imported WM(4) hypothesis shape.
- The Vsp / D_v / f_b / letter-count computations match the verifier's exact
  Fraction/integer checks.
- The obstruction direction is real (same f_b/D_v, different maximal layout,
  larger Nbad_geom and larger Vsp) even though the specific block numbers are
  off.
- Local link targets named by the verifier exist on the target branch.
- No `sorry/admit/axiom` issue (Python/md only).

## Required repairs

1. Recompute and correct the maximal run-block decomposition for `S_TWO`, `S2`,
   `S3`, and `S_frag` (do not hardcode placed-string blocks; either compute
   maximal periodic blocks in the verifier or state the maximal-block criterion
   and test it).
2. Update `Nbad_geom`/pattern-bad numbers and the "accidental periodic window"
   text. If the intended witness is "geom bound can be conservative because a
   periodic window lies outside a chosen non-maximal block list", say that
   explicitly; if the intended object is maximal run blocks, then report
   equality on this witness.
3. Reconcile Lemma WMC(2) with the S2/S3 example: either keep WMC(2) as a
   conditional statement about fixed block multisets and use a different
   placement example that preserves maximal blocks, or weaken the S2/S3 claim to
   "same placed periodic-string multiset but maximal-block decomposition may
   change at boundaries".
4. Make the verifier check the corrected maximal-block claims (and keep
   `--mutate` meaningful).
5. Keep the M2 no-closure/scope-lock language unchanged.

## Verdict

**FAIL.** The target branch is merge-clean and its verifier passes, but the
verifier and note encode an incorrect run-block decomposition for the TWO
witness. The numerical Vsp/D_v evidence is directionally useful, but the
Nbad_geom witness and the "accidental periodic window / layout reorder preserves
Nbad_geom" claims are not correct as written.
