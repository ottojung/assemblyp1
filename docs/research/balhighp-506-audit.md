# Independent audit: BAL/TWO meters + HIGH-P packet `origin/research/506-s51-balhighp-20261226` at `3fbfa102` (#506, M2, audit-first)

**Date:** 2026-12-27
**Audit target:** commit `3fbfa1023572c102af4f24c24c0588c921c16f57`
(`docs/research/bal-highp-packet-20261226.md`,
`docs/research/verify_506_bal_highp_packet.py`,
`PACKET-506-s51-balhighp-20261226-ledger.md`) on
`origin/research/506-s51-balhighp-20261226`, audited in worktree
`balhighpaudit2` on branch `research/506-s51-balhighpaudit2-20261226`,
based on `origin/optimal-noisy` at `78b63e2ab30f5c4c8306f2b9040eafc99fdb3d68`.
Audited against the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and the imported,
audited notes it cites:
[bal-highp-506.md](bal-highp-506.md),
[bal-highp-506-review.md](bal-highp-506-review.md),
[bal-two-meters-506.md](bal-two-meters-506.md),
[bal-two-meters-506-review.md](bal-two-meters-506-review.md),
[bal-highp-synth-506.md](bal-highp-synth-506.md),
[bal-highp-synth-506-review.md](bal-highp-synth-506-review.md),
[bal-meter-506.md](bal-meter-506.md),
[two-meter-506.md](two-meter-506.md),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[highp-witness-506.md](highp-witness-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md).

## 0. Verdict

**PASS (no repairs needed).** The packet note restates the audited BAL pair-meter
and TWO weighted multi-run-meter results and the HIGH-P case precisely, adds no
new theorem, construction, proposer, family-size count, change to `c_RM`, Lean
proof, or milestone-2 completion claim, keeps the scope lock (epsilon = 1/20
only), and its finite verifier passes with `--mutate` failing every block. The
target commit is merge-clean against `origin/optimal-noisy` (additions only, no
conflicts). Non-blocking observations are listed in section 4.

## 1. Checks

### [A] Files and links
- Target files present after cherry-pick of `3fbfa102`: `docs/research/bal-highp-packet-20261226.md`,
  `docs/research/verify_506_bal_highp_packet.py`,
  `PACKET-506-s51-balhighp-20261226-ledger.md`. (check)
- `python3 -I docs/research/verify_506_bal_highp_packet.py`
  -> `OK: 48 checks passed (blocks A B C)`, exit 0. (check)
- `python3 -I docs/research/verify_506_bal_highp_packet.py --mutate`
  -> all 3 mutations caught, exit 1. (check)
- All relative links in the packet note resolve in `docs/research/` (verifier block C). (check)

### [B] Underlying verifiers (rerun on this base)
- `verify_506_bal_highp.py` -> `OK: 27 checks passed`. (check)
- `verify_506_bal_two_meters.py` -> `OK: 347 checks passed`. (check)
- `verify_506_bal_highp_synth.py` -> `OK: 347 checks passed`. (check)

### [C] Documentation integrity
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. (check)

### [D] Scope and claim check
- Scope lock terms present: epsilon = 1/20 symmetric substitution, primitive
  circular singleton own-length L-spectrum fibre, unknown length `h >= L >= 2`,
  branching permitted, n iid uniform-start oriented reads of common length L,
  estimator receives neither h nor B, target `N_A <= C N*` uniformly in
  `B >= L`, `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. (check)
- No other noise rate, no fixed-L extension, no known-length-only algorithm, no
  heterogeneous read lengths, no exact leading constants, no unrelated auxiliary
  research. (check)
- No closure claim: the note's section 3 lists no closure of BAL, TWO, SHADOW,
  SAMECTX, (R5), (R6+), `h = L`, or high-period instances; no XREP-RM branch
  added; no milestone-2 completion claim. (check)
- No `sorry`/`admit`/`axiom` introduced (documentation-only packet). (check)

### [E] Merge-cleanliness vs `origin/optimal-noisy`
- Target commit `3fbfa102` is a direct descendant of `origin/optimal-noisy`
  (`78b63e2a`); `git merge-base` equals the optimal-noisy tip. (check)
- `git merge-tree` between `origin/optimal-noisy` and this audit branch shows
  only file additions (the packet note, its verifier, and the packet ledger),
  no conflicts or modifications to existing files. (check)

## 2. Statement checks

### 2.1 BAL pair meter (section 2.1 of the packet note)
- Matches [bal-meter-506.md](bal-meter-506.md) and
  [bal-two-meters-506.md](bal-two-meters-506.md): Lemma PM (`Z_q`, `r = 2`,
  mean `f_q/h`, variance `<= 3 rho^2/m + V_q`, graph identity
  `f_q = F_q + sum_j n_{j,q} w_j`, J = 1 identity
  `delta_q = p f_q - n_q h = p sum_s d_{q,s}`); route A for pairs absent
  from every run word; route D for J = 1, `delta_q != 0`,
  `p <= h/4` (or `p < h/2`), `m V_q <= delta_q^2`, margin
  `|h^ - h| <= 4p/11` (or `2p/5`). (check)
- BAL witness: `(AC)^2475 + 25 A + 25 C` shuffled (`Random(50656)`),
  `L = 1000`, `h = 5000`, `J = 1`, `P_1 = AC`, `Omega = 57.1 > 23`;
  single-letter meters fail (`delta_A = delta_C = 0`); `AA`/`CC` absent
  (`n_AA = n_CC = 0`, `delta_AA = delta_CC = 26`), so route A applies in
  principle; `Bpair(AA) = 2,025,514,118,961 ~ 2.03 x 10^12` above the
  `c_B h^4/L` budget. (check) (verified by `verify_506_bal_two_meters.py` block [B])
- BAL remains in `R_meter` (`R_BAL`); no XREP-RM branch added. (check)
- Proposition BAL-OB restated correctly: J = 1, p = 2 over `{a,b}` forces
  `S = (ab)^{h/2}`; larger alphabet/period/J >= 2 remain possible. (check)

### 2.2 TWO weighted multi-run meter (section 2.2)
- Matches [two-meter-506.md](two-meter-506.md) and
  [bal-two-meters-506.md](bal-two-meters-506.md): Lemma WM winding-invariant
  decomposition `v_0 h + sum_b v_b f_b = D_v + sum_j A_{v,j} w_j`, mean/
  variance form, common-period cancellation when `L'` is a common multiple of
  the periods, reciprocal margin `|h^ - h| <= 4 |v_0| p_max / 11` when
  `|v_0| p_max < h/4`; Proposition WM-COST cost shape
  `O(Vsig(v) H^4 / L)`. (check)
- TWO witness: `A^4500 + R1 + (CGT)^400 + R2`, `|R1| = |R2| = 150`,
  `Random(50657)`, `h = 6000`, `J = 2`, `p_1 = 1`, `p_2 = 3`;
  equations `v_0 + v_A = 0`, `3 v_0 + v_C + v_G + v_T = 0` with solution
  space `{(a, -a, b, c, -3a - b - c)}`; `D_{C-G} = -20`,
  `D_{C-T} = -6`, `D_A = 8` (all nonzero); `L' = 999`,
  `Nbad = 2296` of 6000 starts; WM(5) passes for `v^(C-G)` and `v^(A)`. (check)
  (verified by `verify_506_bal_two_meters.py` block [C])
- O-TWO-LCM (`lcm(101, 103) = 10403`) and O-TWO-BAL (all `D_v = 0`) remain
  open; certification of `D_v != 0`/`Nbad` from `G_S` is not proved. (check)
- TWO remains in `R_meter` (`R_TWO`). (check)

### 2.3 HIGH-P (section 2.3)
- Matches [highp-witness-506.md](highp-witness-506.md) and
  [periodic-run-counts-506.md](periodic-run-counts-506.md) section 8: `L = 1000`,
  `h = 5100`, `rng = random.Random(50642)`, 4000 base letters, `P` first
  primitive word of length 300,
  `S = base[:2000] + P^inf[0,1100) + base[2000:]`; `P` primitive,
  `S in C_506(1000)`, `p_R(1000) = 249 < 300 <= 499 = floor((L-1)/2)`,
  `dmin = 149`, low threshold `J = 0` with (R1) failing, high threshold
  member of `H_RR+` with `J = 1`, one class of period 300. (check)
  (verified by `verify_506_bal_two_meters.py` block [H] and
  `verify_506_bal_highp.py`)
- Under the BAL pair meter, `P` contains every contiguous pair
  (`n_q >= 12` for all 16), so route A never applies; every pair has
  `delta_q != 0` and satisfies `m V_q <= delta_q^2` with `m = 900`, so
  route D applies to all 16 pairs. (check)
- Cheapest pair `CC` (`|delta_CC| = 43800`) needs `B_D(CC) = 244896`
  reads, below `c_B h^4/L = 12886097.14` (with `c_B >= 1/52500`). (check)
  (verifier block B)
- Residual obstruction: balanced case (all `delta_q = 0`), ruled out by
  Proposition BAL-OB only for `p = 2` two-letter genomes; for `p = 300`
  over four letters it remains open. (check)

### 2.4 Exact residual (section 2.4)
- Lemma RES restated correctly:
  `D_RM(L) \ H_RM(L) = R_struct(L) U R_meter(L)`, with
  `R_struct` (SHADOW, SAMECTX, HIGH-P at low threshold, open side
  conditions (R5)/(R6+); MED excluded because listed by XREP-RM branches
  `s`/`m`) and `R_meter = R_BAL U R_TWO`. (check)
  (verified by `verify_506_bal_two_meters.py` block [A] and
  `verify_506_bal_highp_synth.py` block [A])

## 3. Repairs needed

None. All finite and arithmetic claims are verified by the packet verifier
and the underlying verifiers; epistemic labels are consistent with the
imported audited notes; no unsupported closure, milestone, or lower-bound
claim is made; the open balanced obstruction is honestly stated as a
judgement. The scope lock is intact.

## 4. Non-blocking observations

- The packet verifier's block B checks the headline arithmetic
  (`B_D(CC) = 244896 <= 12886097.14`, `300 <= 5100 // 4`,
  `4 * 300 // 11 < 300 / 2`) but not the per-pair facts
  (`n_q >= 12`, `delta_q != 0`, `m V_q <= delta_q^2`); those are covered
  by `verify_506_bal_highp.py` (blocks A/B) and
  `verify_506_bal_two_meters.py` (block H), which pass on this base. This is
  a coverage split, not an error.
- The packet note describes its verifier as checking blocks [A]/[B]/[C] and
  lists the key identity for [B]; the two additional route-D constant checks
  in block B are consistent with the note's stated constants.
- `v^(C-T)` also satisfies the WM(5) sufficient condition, as recorded in
  `bal-two-meters-506-review.md` section 5; the packet note only claims WM(5) for
  `v^(C-G)` and `v^(A)`, matching its sources. No repair needed.

## Ledger

Question: Independent audit of the BAL/TWO-meter and HIGH-P packet
`origin/research/506-s51-balhighp-20261226` at `3fbfa102` (#506, M2,
audit-first): are the meters precisely stated, is any new theorem/closure
claim made, is the scope lock intact, does the verifier pass, and is the
target merge-clean against `origin/optimal-noisy`?

Result: PASS (no repairs needed). The packet note
[bal-highp-packet-20261226.md](bal-highp-packet-20261226.md) restates
Lemma PM (BAL pair meter) and Lemma WM (TWO weighted multi-run meter) and
the HIGH-P case faithfully, with no new theorem, construction, proposer,
family-size count, change to `c_RM`, Lean proof, or milestone-2 completion
claim. Verifier `verify_506_bal_highp_packet.py` passes (`OK: 48 checks`,
`--mutate` fails all 3 blocks); underlying verifiers
`verify_506_bal_highp.py` (27), `verify_506_bal_two_meters.py` (347), and
`verify_506_bal_highp_synth.py` (347) pass; `scripts/check-research-docs.py`
passes. The target is merge-clean against `origin/optimal-noisy` (additions
only, no conflicts). The open balanced obstruction (p = 300 over four
letters) is honestly left open.

Epistemic class: [proved]: Lemma RES Boolean decomposition, Lemma
PM/BAL-OB, Lemma WM/O-TWO-LCM/O-TWO-BAL algebra, Proposition HI
classification of HIGH-P (imported from audited notes). [numerical]: BAL/
TWO/HIGH-P witness arithmetic and finite checks, including
`B_D(CC) = 244896 <= 12886097.14`. [judgement]: budget interpretation,
non-coverage remarks, open balanced obstruction. No closure claim.

Assumptions: Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of
[bal-highp-506.md](bal-highp-506.md),
[bal-two-meters-506.md](bal-two-meters-506.md),
[bal-highp-synth-506.md](bal-highp-synth-506.md),
[bal-meter-506.md](bal-meter-506.md),
[two-meter-506.md](two-meter-506.md),
[medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md),
[highp-witness-506.md](highp-witness-506.md),
[xreprm-remaining-506.md](xreprm-remaining-506.md).

Evidence: `verify_506_bal_highp_packet.py` (`OK: 48`, `--mutate` 3/3);
`verify_506_bal_highp.py` (`OK: 27`);
`verify_506_bal_two_meters.py` (`OK: 347`);
`verify_506_bal_highp_synth.py` (`OK: 347`);
`scripts/check-research-docs.py` (passed); `git merge-tree` (additions only,
no conflicts); independent statement comparison in section 2.

Failed approaches: No new construction attempted; this audit records
verification of the packet note rather than adding a construction. No repair
was required.

Recommended next packet: (a) A budget-feasible BAL pair/combined-pair
statistic with explicit certifiability (or a proof that the rare-pair route
cannot meet `c_B h^4/L`); (b) a certifiable-`D_v`/`Nbad`-from-`G_S`
criterion for the TWO weighted meter under explicit hypotheses; (c) prove
or construct a balanced high-period truth (all `delta_q = 0`) or prove it
impossible. Each remains below M2 closure. Do not combine with unrelated
fronts.

Branch and commit: `research/506-s51-balhighpaudit2-20261226`, commit
(this commit)
