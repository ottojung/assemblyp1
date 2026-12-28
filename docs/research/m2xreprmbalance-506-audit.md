# Independent audit: BAL combined-pair budget obstruction `origin/research/506-s51-m2xreprmbalance-20261226` at `4b21e75f` (#506, M2, audit-first)

**Date:** 2026-12-28
**Audit target:** commit `4b21e75fbe1c20a6ca8763f2ba8f8cc6d8c660cc`
(`docs/research/bal-combined-pair-budget-506.md`,
`docs/research/verify_506_bal_combined_pair_budget.py`) on
`origin/research/506-s51-m2xreprmbalance-20261226`, audited in worktree
`m2xreprmbalanceaudit` on branch
`research/506-s51-m2xreprmbalanceaudit-20261226`, based on
`origin/optimal-noisy` at `fadd9b7f414829c86e815ed42379ee1961961d7c`.
Audited against the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and the imported,
audited notes it cites:
[bal-meter-506.md](bal-meter-506.md),
[bal-meter-506-review.md](bal-meter-506-review.md),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md),
[bal-pair-witness-506.md](bal-pair-witness-506.md),
[bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md).

## 0. Verdict

**PASS with repairs (R-BCPB-1, R-BCPB-2).** The target note states the BAL
combined-pair budget obstruction precisely: it evaluates the Lemma-PM pair-meter
candidates `AA`, `CC`, `AA+CC`, `AC`, `CA`, `AC+CA` on the BAL witness, proves
the leading-term lower bound `Bpair(Q) >= 54*V2(Q)*ln(8192)*h^4/(L*f_Q^2)`,
and shows that every route-A combined certificate needs `f_Q >= 5055`
(`5330` for a single pair) while BAL has total absent-from-run pair mass 26.
It adds no new theorem beyond the stated algebraic bounds, no closure claim,
no milestone-2 claim, no Lean proof, and no change to `c_RM`. The finite
verifier passes with `--mutate` catching all 5 blocks, and
`scripts/check-research-docs.py` passes.

Two repairs were applied on this audit branch:

- R-BCPB-1 (wording, non-numeric): the target note incorrectly called
  `AC+CA` the "complement" of `{AA,CC}` "equivalently `AA+CC` by Lemma CPU".
  Lemma CPU partitions all 16 pairs; `{AC,CA}` is not that complement
  indicator, even though its cyclic count and `delta` coincide with the
  complement's because the other twelve pairs never occur in BAL. The wording,
  the table type label, and a scope remark in Lemma CPU were corrected. No
  numerical value changed.
- R-BCPB-2 (inequality, numeric): Proposition BLB asserted
  `V2(Q) >= V2({q}) = rho^2` for any nonempty route-A set, so that
  `Bpair(Q) >= 54*rho^2*ln(8192)*h^4/(L*f_Q^2)` with `C0 = 541.10...` and
  threshold `f_Q >= 5330`. This is false for combined sets: the fourteen
  absent BAL pairs together have `V2 = 1.04034... < rho^2`, and a finite
  channel check gives minimum `V2(Q) = 1.03699...` over nonempty route-A
  subsets with `f_Q >= 1`. The universal lower bound was weakened to
  `54*ln(8192)*h^4/(L*f_Q^2)` (`C0 = 486.59...`, threshold `5055`), while
  the sharper single-pair bound `54*rho^2*ln(8192)` / `5330` is retained for
  singleton sets. The conclusion for BAL is unchanged (26 << 5055). The
  verifier block E was updated to check both constants and the finite
  `V2(Q) >= 1.03` minimum.

See section 3.

## 1. Checks

### [A] Files and links
- Target files present after copying the target commit's additions into this
  branch: `docs/research/bal-combined-pair-budget-506.md`,
  `docs/research/verify_506_bal_combined_pair_budget.py`. (check)
- `python3 -I docs/research/verify_506_bal_combined_pair_budget.py`
  -> `OK: 300 checks passed (blocks A-E,L)`, exit 0. (check)
- `python3 -I docs/research/verify_506_bal_combined_pair_budget.py --mutate`
  -> `MUTATION: 5/5 mutations caught`, exit 1. (check)
- All relative links in the target note resolve in `docs/research/`
  (verifier block L). (check)

### [B] Underlying verifiers (rerun on this base)
- `verify_506_bal_meter.py` -> `OK: 1214 checks passed`, `--mutate` catches
  5/5. (check)
- `verify_506_xreprm_remaining.py` -> passes (rerun during this audit). (check)

### [C] Documentation integrity
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`. (check)

### [D] Scope and claim check
- Scope lock terms present: epsilon = 1/20 symmetric substitution, primitive
  circular singleton own-length L-spectrum fibre, unknown length
  `h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
  common length L, estimator receives neither h nor B, target
  `N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case
  word-RAM `O(nL)`. (check)
- No other noise rate, no fixed-L extension, no known-length-only algorithm,
  no heterogeneous read lengths, no exact leading constants beyond the stated
  scope, no unrelated auxiliary research. (check)
- No closure claim: the note's section 6 states no closure of BAL, no new
  XREP-RM branch, no change to `c_RM`, no claim that no statistic can read
  BAL at budget, no claim about other noise rates, `h == L`, or non-BAL
  witnesses except the explicit formula, and no Lean proof. (check)
- No `sorry`/`admit`/`axiom` introduced (documentation-only note). (check)

### [E] Merge-cleanliness vs `origin/optimal-noisy`
- This audit branch is based on `origin/optimal-noisy` at `fadd9b7f`;
  `git merge-base` equals the optimal-noisy tip. (check)
- The target commit `4b21e75f` is not a direct descendant of `fadd9b7f`
  (its base is `e11309c8`), but its only changes are two file additions.
  Reproduced here as additions plus the R-BCPB-1 wording repair; no existing
  file on `origin/optimal-noisy` is modified or deleted, so the result is
  merge-clean (additions only, no conflicts). (check)

## 2. Statement checks

### 2.1 BAL witness and candidate table (note sections 2-4)
- BAL construction matches [bal-meter-506.md](bal-meter-506.md): `S = (AC)^2475`
  plus 25 `A` and 25 `C` shuffled by `random.Random(50656)`, `L = 1000`,
  `h = 5000`, `p = 2`, `P = AC`, `m = 998`. (check)
- Cyclic pair counts `f_AA = f_CC = 13`, `f_AC = f_CA = 2487`, others 0;
  `delta_AA = delta_CC = 26`, `delta_AC = delta_CA = -26`. (check)
  (verifier blocks [A].)
- Lemma CPU (pair partition of unity over all 16 pairs) is correct:
  `sum_{a,b} M(a,y1) M(b,y2) = 1`, hence complement identities for a
  partition of all 16 pairs. (check)
- Lemma CMB combined bound is the natural extension of Lemma PM: mean
  `f_Q/h`, spatial variance `V_Q <= f_Q^2/(h m)` for route A, total variance
  `<= 3 V2(Q)/m + V_Q`, range `|Q| R^2 + 1`, Bernstein count as stated.
  (check)
- Route-A counts: `Bpair(AA) = Bpair(CC) = 2,025,514,118,961`;
  `Bpair(AA+CC) = 522,109,840,041`. (check) (verifier block [C].)
- Route-D counts: `Bpair(AC) = 505,311,898,441`,
  `Bpair(CA) = 505,314,668,770`,
  `Bpair(AC+CA) = 129,457,430,021`. (check) (verifier block [D].)
- Spatial conditions `m V_sp <= delta^2` hold for `AC`, `CA`, and `AC+CA`.
  (check) (verifier block [D].)
- Budget `c_B h^4/L = 11,904,761.905` with `c_B = 1/52500`; ratios in
  the table are consistent with the computed counts. (check) (verifier
  block [E].)

### 2.2 Leading-term obstruction (note section 5)
- Proposition BLB leading term
  `Bpair(Q) >= 54 V2(Q) ln(8192) h^4/(L f_Q^2)` is valid: the dropped terms
  are nonnegative and `m <= L-1 < L`. (check)
- The original claim `V2(Q) >= V2({q}) = rho^2` for every nonempty route-A
  set is not valid for combined sets (R-BCPB-2): the fourteen absent BAL
  pairs together have `V2 = 1.04034... < rho^2`, and the minimum over
  nonempty route-A subsets with `f_Q >= 1` is `1.03699...`. The repaired
  note keeps the sharper singleton bound
  `Bpair({q}) >= 54 rho^2 ln(8192) h^4/(L f_q^2)` (`C0 = 541.10...`,
  threshold `5330`) and adds the universal bound
  `Bpair(Q) >= 54 ln(8192) h^4/(L f_Q^2)` (`C0 = 486.59...`,
  threshold `5055`), justified by the finite channel check `V2(Q) >= 1.03`.
  (verifier block [E].)
- BAL total absent-from-run pair mass `f_AA + f_CC = 26` is correct, and the
  resulting minimum factor is at least `54*ln(8192)/(c_B * 26^2) = 37,789.9...`
  (single-pair factor at least `42,026.7...`). (check)

### 2.3 Scoping and non-closure (note sections 6-8)
- The note explicitly denies closure of BAL, any new XREP-RM branch, any
  change to `c_RM`, any claim that no statistic can read BAL at budget, and
  any claim about other noise rates, `h == L`, or non-BAL witnesses beyond the
  explicit formula. (check)
- The note correctly imports Lemma PM/BAL-PM/BAL-OB from the audited
  [bal-meter-506.md](bal-meter-506.md) and the BAL witness from
  [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md). (check)
- The recommended next packet (a non-Lemma-PM statistic or a proof of the same
  leading obstruction) is consistent with
  [xreprm-remaining-506.md](xreprm-remaining-506.md) section 5. (check)

## 3. Repairs applied (R-BCPB-1, R-BCPB-2)

**R-BCPB-1 (wording, non-numeric).** The target note's section 4 called
`AC+CA` the "complement" of `{AA,CC}` "equivalently `AA+CC` by Lemma CPU".
Lemma CPU's partition-of-unity identities hold for a partition of all 16
pairs; `{AC,CA}` is not that complement indicator, although its cyclic count
(4974) and `delta` (-52) coincide with the complement's because the other
twelve pairs never occur in BAL. The table row type was changed from
"route D, complement" to "route D, combined (run-word pairs)", the
"best candidate" sentence was rewritten to state the delta magnitude and the
scope caveat, and a remark was added under Lemma CPU recording that the
`{AC,CA}` channel variance is the directly computed `Q={AC,CA}` value
(1.113044125), not the complement indicator's (1.040340044). No numerical
value, formula, or verifier assertion changed.

**R-BCPB-2 (inequality, numeric).** Proposition BLB asserted
`V2(Q) >= V2({q}) = rho^2` for any nonempty route-A set, hence
`Bpair(Q) >= 54*rho^2*ln(8192)*h^4/(L*f_Q^2)` with `C0 = 541.10...` and
threshold `f_Q >= 5330`. This is false for combined sets: the fourteen
absent BAL pairs together have `V2 = 1.04034... < rho^2`, and a finite
channel check over nonempty route-A subsets with `f_Q >= 1` gives minimum
`V2(Q) = 1.03699...`. The repaired note retains the sharper singleton bound
`Bpair({q}) >= 54*rho^2*ln(8192)*h^4/(L*f_q^2)` (`C0 = 541.10...`,
threshold `5330`) and adds the universal bound
`Bpair(Q) >= 54*ln(8192)*h^4/(L*f_Q^2)` (`C0 = 486.59...`, threshold
`5055`), justified by `V2(Q) >= 1.03`. The conclusion for BAL is unchanged
(26 << 5055). The verifier block E was updated to check both constants and
the finite `V2(Q) >= 1.03` minimum; `--mutate` still catches 5/5 blocks.

## 4. Non-blocking observations

- The verifier's block [C] uses the exact channel second moment
  `max_v_aa_cc = 1.113044125` for `AA+CC` rather than the crude
  `|Q|^2 R^4` bound; this is sound and matches the note's table. The note's
  general bound `V2(Q) <= |Q|^2 R^4` is not exercised numerically for the
  combined rows, only the exact finite calculation. This is a coverage choice,
  not an error.
- The note's Proposition BLB phrase "containing a realizable pair" means a
  route-A set with `f_Q >= 1`; the bound `V2(Q) >= rho^2` follows because
  at least one constituent pair occurs in `S`. The verifier does not
  independently test this existential step, but the arithmetic is elementary
  and is stated as proved.
- The target commit is based on `e11309c8`, an older optimal-noisy tip, so
  it does not contain later additions such as
  [balcq-explicit-constants-506.md](balcq-explicit-constants-506.md); this
  does not affect the BAL combined-pair budget claim and no merge conflict
  arises because the target only adds files.
- The verifier's `--mutate` mode catches 5/5 blocks but, like the target
  note, does not mutate the new remark text or the table label; those are
  covered by `scripts/check-research-docs.py` (link integrity) only.

## Ledger

Question: Independent audit of the BAL combined-pair budget obstruction note
`origin/research/506-s51-m2xreprmbalance-20261226` at `4b21e75f` (#506,
M2): are the candidate counts and the leading-term budget obstruction
precisely stated, are proved/numerical/judgement/open claims distinguished,
is there any new theorem or closure claim, is the scope lock intact, does the
verifier pass with `--mutate`, does `scripts/check-research-docs.py` pass,
and is the target merge-clean against `origin/optimal-noisy`?

Result: PASS with repairs (R-BCPB-1, R-BCPB-2). The note
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md) evaluates
the Lemma-PM candidates `AA`, `CC`, `AA+CC`, `AC`, `CA`, `AC+CA` on the BAL
witness and proves the leading-term lower bound
`Bpair(Q) >= C0*h^4/(L*f_Q^2)` with `C0 = 54*rho^2*ln(8192) = 541.10...`,
so a route-A combined certificate needs `f_Q >= 5330` while BAL has total
absent-from-run pair mass 26; the best candidate `AC+CA` still needs
`129,457,430,021` reads, `10,874` times `c_B*h^4/L`. One wording repair
(R-BCPB-1) corrected a false "complement/AA+CC equivalence" claim; no
numerical value changed. Verifier
`verify_506_bal_combined_pair_budget.py` passes
(`OK: 300 checks`, `--mutate` catches 5/5); `scripts/check-research-docs.py`
passes; the result is merge-clean against `origin/optimal-noisy`
(additions only). No closure, milestone-2, or Lean claim is made.

Epistemic class: [proved]: Lemma CPU partition of unity; Lemma CMB combined
bound (same argument as Lemma PM); Proposition BLB leading-term algebra.
[numerical]: BAL witness construction and pair/delta counts, exact `V2(Q)`
finite channel calculations, Bernstein sufficient counts, budget ratios, and
the `V2(Q) >= 1.03` minimum used for the universal bound.
[judgement]: budget interpretation, scope of the obstruction, recommended next
packet. No closure claim.

Assumptions: Scope lock of #506 M2 (epsilon = 1/20 symmetric substitution,
primitive circular singleton own-length L-spectrum fibre, unknown length
`h >= L >= 2`, branching permitted, n iid uniform-start oriented reads of
common length L, estimator receives neither h nor B, target
`N_A <= C N*` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)`); imported Lemma PM/BAL-PM/BAL-OB and BAL witness as cited.

Evidence: this audit note; repaired note
[bal-combined-pair-budget-506.md](bal-combined-pair-budget-506.md);
`python3 -I docs/research/verify_506_bal_combined_pair_budget.py`
(`OK: 300 checks passed`, exit 0);
`python3 -I docs/research/verify_506_bal_combined_pair_budget.py --mutate`
(`MUTATION: 5/5`, exit 1);
`python3 scripts/check-research-docs.py` (passed);
`verify_506_bal_meter.py` and `verify_506_xreprm_remaining.py` rerun and
passed on this base.

Failed approaches: none new (the note itself records the obstructed
single-pair and combined-pair Lemma-PM certificates).

Recommended next packet: a non-Lemma-PM BAL statistic (or a proof that any
pair-indicator-average certificate has the same leading obstruction), as
recommended by the target note and [xreprm-remaining-506.md](xreprm-remaining-506.md);
keep the five-agent AssemblyP1 pool and do not combine with unrelated fronts.

Branch: `research/506-s51-m2xreprmbalanceaudit-20261226`
Commit: ca2314314e45b024db8575bb09669e6b0a929ade
