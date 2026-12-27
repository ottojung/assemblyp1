# Audit: repair of TWO weighted multi-run meter certificate witness/obstruction (#506 M2)

**Verdict: PASS (repairs verified; no new theorem/closure claim).**

**Target.** `origin/research/506-s51-m2twometerrepair-20261226` at `735b680a`
("Repair TWO multirun meter maximal-block witness (#506 M2)"), repairing
`e59f445d` after FAIL audit `8847ec55` (note `docs/research/m2twometer-506-audit.md` on
`origin/research/506-s51-m2twometeraudit-20261226`, commit `8847ec55`).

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
- Prior FAIL audit: `origin/research/506-s51-m2twometeraudit-20261226`:
  `docs/research/m2twometer-506-audit.md` (8847ec55, findings F1-F4).
- Target repair note: `docs/research/two-multirun-meter-cert-506.md` (735b680a).
- Target repair verifier: `docs/research/verify_506_two_multirun_meter_cert.py` (735b680a).
- Merged context on `origin/optimal-noisy`: `docs/research/two-meter-506.md`,
  `docs/research/xreprm-remaining-506.md`,
  `docs/research/medium-and-dominant-runs-506.md`.
- `HANDOVER.md` was requested by the packet but is not present in this
  worktree, on `origin/optimal-noisy`, or on the target repair branch
  (`git show ...:HANDOVER.md` fails on both branches).

## Mechanical checks

- `python3 -I docs/research/verify_506_two_multirun_meter_cert.py` on the
  target-branch tree: PASS (`OK: 298 checks passed (5 blocks: A B C D L)`).
- `python3 -I docs/research/verify_506_two_multirun_meter_cert.py --mutate`:
  fails as expected (`MUTATION: FAILED: WM(1) identity`, exit 1).
- `python3 scripts/check-research-docs.py` on the target-branch tree: PASS
  (`research documentation integrity checks passed`).
- Merge status: `735b680a` is a single repair commit on top of the original
  `e59f445d`, which was based on `329c25f7` (then `origin/optimal-noisy` tip).
  Current `origin/optimal-noisy` has advanced to `ac0fa28d`; the repair branch
  is therefore stale relative to current optimal-noisy but content-merge-clean:
  `git diff --name-only origin/optimal-noisy...origin/research/506-s51-m2twometerrepair-20261226`
  reports only the two new files
  (`docs/research/two-multirun-meter-cert-506.md`,
  `docs/research/verify_506_two_multirun_meter_cert.py`).

## Prior FAIL findings: repair status

### F1 (CGT run block misidentified / Nbad_geom / accidental periodic window) -- FIXED

Independently recomputed for `S_TWO` (`Random(50657)`, `h=6000`, `L'=999`):
`S[4648]='C'`, `S[4649]='T'`, `S[4650]='C'`, `S[5849]='T'`, `S[5850]='G'`.
The CGT phase-0 continuation extends left by exactly one character: 4649 gives
`CGT[(-1) mod 3]='T'` but 4648 would require `'G'` and is `'C'`; right boundary
stops at 5850 (`'G'`, not `'C'`). The maximal CGT block containing the placed
run is therefore `[4649,5850)` (length 1201), not `[4650,5850)`. The maximal
A block is `[0,4500)`.

`Nbad_geom = 6000 - (4500-999+1) - (1201-999+1) = 6000 - 3502 - 203 = 2295`.
An independent window scan gives pattern-bad count 2295 with no
geometric/pattern difference for maximal blocks (0 windows). The repair note
and verifier now report `[4649,5850)`, `Nbad_geom=2295`, and "no accidental
periodic window outside the maximal blocks", which is correct.

### F2 (S2/S3 maximal blocks differ) -- FIXED

Independently recomputed maximal blocks:
`S2 = A^4500 + R1+R2 + (CGT)^400` has maximal A `[0,4500)` and maximal CGT
`[4796,6000)` (length 1204), `Nbad_geom=2292` (pattern bad 2292).
`S3 = A^4500 + (CGT)^400 + R1+R2` has maximal A `[0,4500)` and maximal CGT
`[4500,5702)` (length 1202), `Nbad_geom=2294` (pattern bad 2294). The same
placed periodic strings and same `f_b/D_v` are preserved, but maximal CGT
boundaries differ because adjacent residual letters continue the periodic word.
The repair note states this boundary effect explicitly and reconciles it with
WMC(2): the run-block-length hypothesis is the maximal-block multiset. This
correctly fixes the F2 overclaim.

### F3 (S_frag block boundary off by one) -- FIXED

For `S_frag` (swap `S[500]='A'` with `S[4500]='C'`), independently recomputed
maximal blocks are A `[501,4001)` i.e. `(501,4000)` and CGT `[4649,5850)`
(length 1201), giving `Nbad_geom = 2795` and pattern bad 2795. The note/verifier
now report 2795 (not 2797). The obstruction direction remains valid:
`Nbad_geom(S_frag)=2795 > 2295=Nbad_geom(S_TWO)` while `f_b` and `D_v` are
unchanged.

### F4 (Nbad naming compressed) -- ADEQUATELY FIXED

The note now defines `Nbad_geom` explicitly, states WMC(1) equality
`Nbad(S,L') = Nbad_geom(S,L')` for maximal blocks, and reports "pattern-based
bad-window count is also 2295 (equality for maximal blocks...)". The remaining
uses of `Nbad` are as the imported WM symbol, which is consistent with WMC(1).

## Non-findings / checks that passed

- Scope lock is copied faithfully; status/ledger state "No closure claim for
  milestone 2" / "No M2 closure claim"; no other noise rates, no general lower
  bound, no new branch in Theorem RM, no `c_RM` change.
- Verifier [A]-[D],[L] are deterministic (fixed seeds / exact arithmetic),
  check the repaired maximal-block decomposition, and include a `--mutate` hook
  that fails.
- Independent recomputation matches all repaired numbers (block boundaries,
  Nbad_geom, pattern-bad counts, S2/S3/S_frag values).
- Vsp / D_v / f_b computations remain consistent with the source
  `two-meter-506.md` notation (`Vsig` as squared L1 weight size; `mu = sum_b v_b f_b/h`;
  winding-invariant `D_v` used only after `A_{v,j}=0` checks).
- WMC(3) bound `Vsp <= D_v^2/h^2 + 4*Vsig(v)*Nbad_geom/h` matches WM(4) in
  `two-meter-506.md` and is algebraically justified by the good/bad split.
- The note is explicit that WMC(4) is information-theoretic (no `O(nL)`
  certification algorithm) and that the obstruction does not prove impossibility
  of a `G_S`-based certificate.
- Link targets named by the note/verifier exist on the target branch
  (`two-meter-506.md`, `xreprm-remaining-506.md`, `medium-and-dominant-runs-506.md`,
  `joint-input-linear-goal-506.md`, local note/verifier).

## Residual notes (non-blocking)

- WMC labels "finite checks in verifier [A]-[D]" but [A] checks the WM(1)
  algebraic identity on random small decompositions, not a direct cyclic
  maximal-block/geometric WMC(1) implementation; the witness/obstruction blocks
  [B]-[D] do check the concrete maximal-block claims. This is a small label
  compression, not a mathematical error.
- The WMC definition states "contiguous cyclic interval" (mathematically right
  for circular genomes), while the verifier's maximal-block finder is linear;
  the audited witness has no wrap-around block, so this does not affect the
  checked claims.
- `Dv` helper in the verifier is unused (dead code, harmless).
- The repair branch is content-merge-clean against current `origin/optimal-noisy`
  (only the two note/verifier files) but is based on an older optimal-noisy
  commit (`329c25f7`) rather than current tip (`ac0fa28d`).

## Verdict

**PASS.** The repair correctly fixes FAIL findings F1-F4: maximal CGT/A blocks
and `Nbad_geom`/pattern counts are recomputed correctly (independently
confirmed), the spurious accidental-periodic-window claim is removed, the S2/S3
boundary-sensitivity case is reconciled with WMC(2), and the verifier now checks
maximal blocks. Scope lock and no-closure language remain intact. No new
theorem/closure claim.
