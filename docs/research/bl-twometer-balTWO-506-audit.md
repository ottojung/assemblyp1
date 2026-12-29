# Independent audit: bl-twometer-balTWO-506 (BAL pair meter, TWO weighted meter, HIGH-P; #506 M2)

**Target (audited).** Saved branch `origin/packet-m2-balTWO-506` at
`bf0b2ebb6183ba83663aea96c2245fe182e8fe5a`
(`M2 #506: add BAL pair meter and TWO weighted multi-run meter with HIGH-P instances for XREP-RM`),
target branch base `d49a4613`. Audited note:
[bl-twometer-balTWO-506.md](bl-twometer-balTWO-506.md); verifier:
[verify_506_bl_twometer_balTWO.py](verify_506_bl_twometer_balTWO.py).
Audit branch: `research/506-s51-btwometer-balTWO-audit-20261229`, based on the
target commit so the audit and repairs live in the required worktree.

**Scope lock (read).** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
exactly `epsilon = 1/20` symmetric substitution, primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`,
branching permitted, `n` iid uniform-start oriented reads of common length `L`,
the estimator receives neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
Only M2 at `epsilon = 1/20`; no other noise rates, no M2 closure claim.

## Checklist

1. **Mathematical correctness (observed/read form, conditions, model).**
   - **BAL pair meter, HIGH-P.** The imported Lemma PM winding identity
     `delta_q = p f_q - n_q h` and route-D conditions
     (`J=1`, `p <= h/4`, `delta_q != 0`, `m V_q <= delta_q^2`) are stated
     correctly; Lemma PM(3)'s winding-free determination of `delta_q` from
     `G_S` is now cited. For the HIGH-P witness (`L=1000`, `h=5100`,
     `random.Random(50642)`, `|P|=300`, `m=900`), all 16 pairs occur in `P`
     (`n_q >= 12`, min 12), all 16 winding signals are nonzero, and
     `m V_q <= delta_q^2` holds for every pair. The concrete pair `CC` has
     `f_CC=347`, `n_CC=29`, `delta_CC=-43800`; the Bernstein count
     `B_D(CC)=244896` is below the exact budget scale
     `c_B h^4/L = 12886097.142857...` at `c_B=1/52500`. Route D therefore
     yields the length via the winding, in the high-threshold picture
     [judgement]. The balanced-case obstruction (`delta_q=0` for all pairs)
     remains open for higher period/alphabet; no example is claimed here.
   - **TWO weighted meter.** The definitions of `Z_v`, `S_{v,s}`, `f_b`, `C`,
     `F_b^{all}`, `w_j` and the `epsilon=1/20` constants `K=19/20`, `q0=1/60`,
     `K-q0=14/15` now make the imported algebra self-contained. Lemma WM(1)-(4)
     and the mean/variance identities are correct. WM(5)'s margin is now the
     valid weak bound `|h^ - h| <= (1/3)/(1 - 1/(3h)) <= 2/5 < 1/2` for
     `h >= 2` (see R-BTWA-1). The TWO witness reconstructed with
     `random.Random(50657)` has `h=6000`, letter counts
     `(f_A,f_C,f_G,f_T)=(4561,471,491,477)`, winding-invariant equations
     `v_0+v_A=0`, `3v_0+v_C+v_G+v_T=0`, solution space
     `{(a,-a,b,c,-3a-b-c)}`, and nonzero concrete values
     `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8`. With `lcm(1,3)=3` and `L'=999`,
     there are 3704 good (fully inside a single long match) starts and
     `Nbad=2296` bad starts; exact Fraction variances satisfy the WM(5)
     sufficient condition for `v^(C-G)` (`L' Vsp ~= 0.03214 <= 1600`) and
     `v^(A)` (`L' Vsp ~= 0.014568 <= 1024`); the same condition also holds for
     `v^(C-T)` (`L' Vsp ~= 0.002857 <= 144`).
   - **HIGH-P classification.** The deterministic reconstruction matches
     `S,P,base`; `S in C_506(1000)`, `p_R(1000)=249`, `p_high(1000)=499`,
     period 300 in `(249,499]`, `dmin=149` attained at shift 300 (recomputed
     by cyclic-window Hamming distance), and `149 < tau_LW=223 < tier=289 <
     2L/5-1=399`. At the low threshold `J=0` and (R1) fails; at the high
     threshold `S in H_RR+`, `r7=True`, `J=1`, one class of period 300.
   - **Residual statement and scope.** Lemma RES Boolean decomposition
     `D_RM \ H_RM = R_struct union R_meter`, the split
     `R_meter = R_BAL union R_TWO`, and the HIGH-P low-threshold placement
     match [xreprm-remaining-506.md](xreprm-remaining-506.md) §6. No closure
     of BAL, TWO, HIGH-P, or M2 is claimed; the HIGH-P extension for the TWO
     meter is explicitly conditional/open (R-BTWA-4).
2. **Cost / O(nL) claims.** The note adds no proposer, changes no `c_RM` or
   family count, and imports the audited meters' cost shapes. The fixed-pair
   BAL route-D statistic and the fixed-weight TWO statistic use only observed
   reads; no unproved new runtime or certification claim is made. The note
   correctly leaves certification of nonzero `D_v`, spatial-variance/`Nbad`,
   and lcm conditions from `G_S` alone open for general TWO/HIGH-P cases.
3. **Verifier.** Before repair, the target verifier passed 49 checks but
   `--mutate` always failed its harness (block D was never mutated), and
   blocks B/C contained `ok(..., True, ...)` / hardcoded tautologies with no
   witness reconstruction or actual WM(5) check (R-BTWA-6, R-BTWA-7). After
   repair it passes 66 checks and catches 4/4 mutations with substantive
   exact-Fraction/reconstruction checks; see Evidence.
4. **Scope / claims.** After repairing the HIGH-P extension overclaim
   (R-BTWA-4), the note states only what is proved/imported/numerically
   checked and makes no M2 completion claim. Every claim carries a
   `[proved]`, `[numerical]`, or `[judgement]` label; no Lean proof is claimed.
5. **Documentation integrity.** After these repairs and this audit note,
   `python3 scripts/check-research-docs.py` passes and verifier block [D]
   resolves all local links.

## Repairs applied in this audit

- **R-BTWA-1 (moderate, WM(5) margin; inherited source issue).** The target
  note displayed `|h^ - h| <= 2|v_0|p_max/(5h) < 1/2` whenever
  `|v_0|p_max < h/4`. This does not follow from the stated hypotheses (e.g.
  `v_0=0` would force zero error); the displayed proof only obtains
  `|u| <= 1/(3h)` from the noise bound, giving the valid weak margin
  `(1/3)/(1-1/(3h)) <= 2/5 < 1/2` for `h >= 2`. Repaired the target note
  statement to the valid weak bound. The imported merged note
  [two-meter-506.md](two-meter-506.md) (lines 92-94 and 132-133) still carries
  the invalid strong display and an unsupported intermediate
  `|u| <= |v_0|p_max/(3h)`; it was not edited here (see inherited issue
  below).
- **R-BTWA-2 (moderate, good/bad window count).** The target note said
  "2296 of 6000 starts have windows fully inside a single run class
  (`Nbad=2296`)", conflating the good and bad counts. Corrected to 3704 good
  starts and `Nbad=2296`; the verifier now computes both and checks the
  partition.
- **R-BTWA-3 (low, citation and witness data).** The TWO witness was cited as
  `two-meter-506.md §2`; the concrete witness is in §3. Corrected the citation
  and added the seed `random.Random(50657)` and construction details needed to
  reconstruct `R1,R2` and check counts. (The earlier high-threshold stub for
  HIGH-P now also cites Propositions HI/HI′.)
- **R-BTWA-4 (moderate, unproved existence/overclaim).** The original
  HIGH-P extension/consequence claimed that concrete nonzero `D_v` weights
  "exist in the model" for HIGH-P instances with `J>=2` and that the meter is
  "algebraically available" there. The exhibit of nonzero `D_v` is only for
  the TWO witness (which has `J=2`, not HIGH-P), and the HIGH-P witness has
  `J=1`, so no general HIGH-P `J>=2` existence/certification is proved.
  Rewrote the extension and consequence as `[judgement/open]`, stating that
  only the algebraic form transfers and that existence/certification from
  `G_S` alone remains open. Also labelled the BAL consequence `[judgement]`
  and scoped it to the high-threshold picture.
- **R-BTWA-5 (low, stale family size/high-threshold cost).** §4 stated the
  high-threshold extension costs one extra branch (`k=45` instead of
  `k=44`), copied from an older periodic-run-counts count. The current merged
  fast family at `9b85b6e` has `k=46`
  ([list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §1.3),
  and the two XREP-RM branches have high-threshold versions `XREP-RMs+` and
  `XREP-RMm+` (Proposition HI′; map §1.2, §2.3), i.e. two unadded branches
  (`k=48` if both are added to the merged family; optional additions to the
  reduced `k=39` family give `k=41`). Repaired §4, §5 citations, and the
  ledger, and added the list-completeness-map-v2 source.
- **R-BTWA-6 (low/moderate, `--mutate` harness).** The original verifier
  expected four blocks `A B C D` to fail under `--mutate`, but only A, B, C
  contained mutations; block D never mutated, so `--mutate` always printed
  `MUTATION MISS` and exited 2. Added a block-D nonexistent-link mutation;
  `--mutate` now prints `MUTATION: 4/4 blocks caught` and exits 1.
- **R-BTWA-7 (moderate, verifier non-vacuity and coverage).** The original
  verifier had:
  - Block A: no checks for `m=900`, `p<=h/4`, route-D margin, `n_q>=12`,
    explicit `CC` values or exact budget, float variance arithmetic, and only
    a loose budget threshold;
  - Block B: `ok(..., True, ...)` for the solution-space dimension, hardcoded
    letter counts, no witness reconstruction or good/bad check, tautological
    `Nbad <= 6000`, and no actual spatial-variance/WM(5) check;
  - Block C: `ok(..., True, "dmin=149 ...")` and hardcoded `149 < ...`
    inequalities with no reconstruction or `dmin` computation.
  Repaired the verifier to use exact Fraction `V_q`/`Vsp`, deterministically
  reconstruct the HIGH-P and TWO witnesses, compute pair counts/deltas and
  route-D inequalities for all 16 pairs, compute exact WM(5) inequalities,
  compute `dmin=149` at shift 300 by cyclic windows and check the distance,
  and check all thresholds/constants exactly (49 -> 66 checks).
- **R-BTWA-8 (low, notation, cross-reference, metadata).** Defined `S_{v,s}`,
  `f_b`, `C`, `F_b^{all}`, `w_j` and the `epsilon=1/20` constants; clarified
  that `m V_q <= delta_q^2` was checked for all 16 pairs (not only `CC`);
  fixed the ledger's cross-reference "obstruction of §3" to §2 (balanced
  HIGH-P obstruction is in §2); updated §7's verifier description to match
  the repaired checks and `--mutate`; added the audit status link and updated
  the ledger branch/evidence metadata.

## Inherited source issue (not edited)

[two-meter-506.md](two-meter-506.md) §2 Lemma WM(5) (lines 92-94) still
displays the strong bound `|h^ - h| <= 2|v_0|p_max/(5h) < 1/2` whenever
`|v_0|p_max < h/4`, and its proof (lines 132-133) asserts
`|u| <= |v_0|p_max/(3h)` without a hypothesis linking `|D_v|` to
`|v_0|p_max`. The proof's valid weak bound is `|h^ - h| <= 2/5 < 1/2` for
`h >= 2` under the stated noise bound. The earlier review
[two-meter-506-review.md](two-meter-506-review.md) checked the reciprocal
algebra and noted only a `p`/`p_max` notation slip, not this invalid strong
display. Because that note is already merged and outside this repair target,
it was not edited; this audit records the inherited issue for a separate
source repair. No use of the strong bound is made in the repaired target note.

## Verdict

**PASS with repairs R-BTWA-1..R-BTWA-8 applied in this audit commit.**

After the repairs, the main claims are sound: the BAL pair meter's route-D
certification of the explicit HIGH-P witness at the stated budget (in the
high-threshold picture), the TWO weighted-meter algebra and verified
witness-specific nonzero `D_v`/WM(5) arithmetic, the HIGH-P witness
classification, and the exact residual decomposition with no closure claim.
The repaired verifier is non-vacuous (`66` checks, `4/4` mutations caught).
Residual mathematical work remains open (certifiable `D_v`/`Nbad` from `G_S`,
budget-feasible BAL pair meter, balanced high-period obstruction); no
milestone-2 completion is claimed.

## Evidence

- Target (before repair): `python3 -I docs/research/verify_506_bl_twometer_balTWO.py`
  -> `OK: 49 checks passed (4 blocks: A B C D)` (exit 0).
- Target (before repair): `python3 -I docs/research/verify_506_bl_twometer_balTWO.py --mutate`
  -> `MUTATION MISS: [('A', 'MUT: CC cost'), ('B', 'MUT: D_A'), ('C', 'MUT: always fails')]`
  (exit 2; block D unmutated).
- Repaired: `python3 -I docs/research/verify_506_bl_twometer_balTWO.py`
  -> `OK: 66 checks passed (4 blocks: A B C D)` (exit 0).
- Repaired: `python3 -I docs/research/verify_506_bl_twometer_balTWO.py --mutate`
  -> `MUTATION: 4/4 blocks caught` (exit 1 by design).
- Independent recomputation (separate from verifier assertions):
  - HIGH-P: `h=5100`, `|P|=300`, primitive `P`, `m=900`, min `n_q=12`,
    `f_CC=347`, `n_CC=29`, `delta_CC=-43800`, all 16 `delta_q != 0`,
    all 16 `m V_q <= delta_q^2`, max `m V_q` about `0.162`;
    `B_D(CC)=244896`, exact budget `F(1,52500)*5100^4/1000 =
    12886097.142857...`; `dmin=149` at shift 300; `tau_LW=223`, `tier=289`,
    `2L/5-1=399`; low threshold `J=0`, (R1) false; high threshold
    `member=True`, `r7=True`, `J=1`, class period 300.
  - TWO: seed 50657, `h=6000`, counts `(4561,471,491,477)`,
    `D_{C-G}=-20`, `D_{C-T}=-6`, `D_A=8`, `lcm(1,3)=3`, `L'=999`, good
    windows 3704, bad 2296; exact WM(5) checks hold for `v^(C-G)`
    (`L' Vsp ~= 0.03214 <= 1600`), `v^(A)` (`L' Vsp ~= 0.014568 <= 1024`),
    and `v^(C-T)` (`L' Vsp ~= 0.002857 <= 144`).
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`
  (exit 0), after adding this audit note and repairing links.

## Ledger

- **Question.** Independent audit of the saved target branch
  `packet-m2-balTWO-506` at `bf0b2ebb`:
  [bl-twometer-balTWO-506.md](bl-twometer-balTWO-506.md) and
  [verify_506_bl_twometer_balTWO.py](verify_506_bl_twometer_balTWO.py), for the
  #506 M2 BAL/TWO/HIGH-P synthesis scope, with no closure claim.
- **Result.** PASS with repairs R-BTWA-1..R-BTWA-8: repaired WM(5) weak
  margin, good/bad count 3704/2296, TWO witness citation/seed, HIGH-P
  extension overclaim, stale family-size citation, broken `--mutate`
  harness, verifier non-vacuity/coverage, and documentation metadata.
  Confirmed BAL HIGH-P route-D certification at budget, TWO witness
  arithmetic/WM(5), HIGH-P classification, and exact residual decomposition.
  Recorded the inherited WM(5) strong-bound display issue in merged
  `two-meter-506.md` without editing that note. No M2 closure claim.
- **Epistemic class.** Independent audit + exact finite verifier rerun +
  repairs; imported proved lemmas and existing witness arithmetic; no new
  closure proof.
- **Assumptions.** #506 M2 scope lock; cited audited source notes
  (`medium-and-dominant-runs-506`, `bal-meter-506`, `two-meter-506`,
  `highp-witness-506`, `periodic-run-counts-506`, `bal-highp-506`,
  `xreprm-remaining-506`, `list-completeness-map-v2-506`) at their stated
  scope.
- **Evidence.** Original verifier 49 checks/exit 0 and broken mutate/exit 2;
  repaired verifier 66 checks/exit 0 and mutate 4/4/exit 1; independent exact
  arithmetic above; docs checker exit 0.
- **Failed approaches.** None to the main claims; the original verifier's
  `--mutate` harness was structurally broken and its vacuous/hardcoded checks
  were replaced. No counterexample found to the stated finite witnesses or
  algebra after repair.
- **Recommended next packet.** (a) Repair the inherited WM(5) display in
  `two-meter-506.md` separately with an explicit sufficient hypothesis for any
  strong `|v_0|p_max` margin; (b) budget-feasible BAL pair/combined-pair
  statistic or proof that the rare-pair route cannot meet `c_B h^4/L`;
  (c) certifiable nonzero `D_v`/`Nbad`/lcm criteria from `G_S` for the TWO
  meter including HIGH-P `J>=2`; (d) prove or construct a balanced
  high-period truth. All remain below M2 closure.
- **Branch and commit.**
  `research/506-s51-btwometer-balTWO-audit-20261229`, based on target commit
  `bf0b2ebb` (base `d49a4613`); repairs and this audit are in the audit
  commit on this branch.
