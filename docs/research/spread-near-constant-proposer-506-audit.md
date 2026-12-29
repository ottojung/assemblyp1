# Audit: saved spread-near-constant proposer branch (#506, h=L)

Audit target (saved branch): `origin/research/spread-near-constant-proposer-506` at
`dcd9b4b01ad99b97b6df173ef5411df5f460046e` ("Research handover (#506): spread
near-constant proposer at h = L, unaudited, unmerged").
Scope lock (unchanged): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
— exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre truth of unknown length `h >= L >= 2`, branching allowed, `n` iid
uniform-start oriented reads of common length `L`, estimator gets neither `h`
nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output. No other noise rates, no closure claim.

Files on the saved branch:
- `docs/research/spread-near-constant-proposer-506.md`
- `docs/research/verify_506_spread_near_constant_proposer.py`

Context read (as requested): `docs/research/joint-input-linear-goal-506.md`;
the target note/verifier on the saved branch; existing optimal-noisy review
artifacts for the same note
(`docs/research/spread-near-constant-proposer-506-review.md`,
`docs/research/spread-near-constant-proposer-506-fix-audit.md`,
`docs/research/verify_506_spread_near_constant_proposer_audit.py`); and the
repaired note/verifier currently on `origin/optimal-noisy`. No `HANDOVER.md`
file exists in this worktree or on the saved branch.

## Verdict

**PASS with repairs (repairs already applied on `origin/optimal-noisy`; saved branch itself is pre-repair and must not be merged forward).**

No theorem-breaking flaw was found in the saved branch's core mathematical
claims (Theorems SNC/COP, Lemmas RC/BIS/NZ/MULT/VB/B/U, Proposition COP-RUNS,
and the chi-quadratic identity underlying Proposition QS) at the stated scope.
The saved branch has the small but real repair items already recorded as
R-SNC-1..R-SNC-8 in the existing review; those repairs are present on
`origin/optimal-noisy` (commit `64fa1548e43b...` and subsequent audit commits).
This audit does not apply further code/note repairs because applying the
saved-branch pre-repair version would regress optimal-noisy.

## Merge-clean / integration status

- `git merge-base origin/optimal-noisy origin/research/spread-near-constant-proposer-506`
  is `dcd9b4b0` (the saved-branch tip). The saved branch is an ancestor of
  `origin/optimal-noisy`, not ahead of it.
- Merging the saved branch into `origin/optimal-noisy` is therefore a no-op;
  cherry-picking its commit would regress the repaired note/verifier already on
  optimal-noisy. **Not merge-clean as a forward integration source.**
- `origin/optimal-noisy` already contains the same two files in repaired form
  plus review/fix-audit/audit-verifier artifacts. The saved branch should be
  treated as the original unaudited handover record, not as the merge candidate.

## Checks run

Saved branch verifier (extracted from `dcd9b4b0`, run unchanged):

- `python3 -I /tmp/opencode/snc-audit/verify_506_spread_near_constant_proposer.py`
  — PASS (exit 0). Final lines:
  - `[D] reads/(L(u+lnL)) <= 44.10 (N), 263.62 (COP); AC calls/(L(u+lnL)) <= 209.47 (N), 3923.30 (COP)`
  - `[D] read constants c_N(Lambda) = 2.1e+10 Lambda, c_COP(Lambda) = 3.93e+11 Lambda`
  - `[L] simulation {'f2': (True, 38496, 115889), 'f3': (True, 38496, 115889)} ; undersampled wrong lags {1: 296, 2: 174, 4: 152, 8: 116, 64: 0}`
- `python3 -I /tmp/opencode/snc-audit/verify_506_spread_near_constant_proposer.py --mutate`
  — FAIL as expected (exit 1):
  - `FAIL: [D] (mutated) gamma >= 4 ln2 K for K1N`
  - `FAIL: [E] RC-N fails on AAACC (a=C)`

Optimal-noisy current verifiers (repaired line) for context:

- `python3 -I docs/research/verify_506_spread_near_constant_proposer.py` — PASS.
- `python3 -I docs/research/verify_506_spread_near_constant_proposer.py --mutate` — FAIL as expected (same two checks).
- `python3 -I docs/research/verify_506_spread_near_constant_proposer_audit.py` — PASS
  (`repaired_ceilings_hold? True`, actual sups reads 44.1545/263.9532, calls 209.7340/3928.2377).

## Findings (saved branch at dcd9b4b0)

1. **Scope lock / no closure claim — PASS.** The note is explicitly scoped to
   exact `epsilon = 1/20`, `h = L`, unknown length, iid uniform-start oriented
   reads of common length `L`, no `h`/`B` input, worst-case `O(nL)`. It states
   "No leaf label is changed... and milestone 2 is not claimed" and
   "milestone 2 is still open" / uniform `O(nL)` question open. Theorems SNC/COP
   are raw-complete only on `H_N(L) ∩ {lambda(L) <= Lambda}` /
   `H_COP(L) ∩ {lambda(L) <= Lambda}` with explicit constants/failure
   probability; no general lower bound and no milestone-2 completion claim.

2. **Claims labelled by epistemic class — PASS with repair (R-SNC-1/R-SNC-2).**
   The note uses `[proved]`, `[numerical]`, `[judgement]`, `[imported: source]`
   labels consistently and includes a ledger separating proved/numerical/
   judgement/imported evidence. Two labelling/claim-scope repairs are needed on
   the saved branch (already fixed on optimal-noisy):
   - R-SNC-1: map-v2-only imports (`list-completeness-map-v2-506.md`) are cited
     by file name but some downstream family/witness claims (`k=48`/`41` minimal,
     SPREAD/Proposition-SPREAD row memberships, §9 witness/map-change text) are
     not marked as unaudited/unmerged-in-this-worktree. Merged v1 supports
     `C_LO(k)=1.75e13*k` and LC-K for `k<=128`, but not the v2-only family/witness
     claims.
   - R-SNC-2: Proposition QS is titled/body-stated as "every translation-invariant
     quadratic statistic" but the proof is for the chi-quadratic class
     `Q_K(Y)=sum_{j!=j'} K(j'-j) chi_j chi_{j'}`. The fixed-letter form
     `Q^C_K` has larger total SNR (`19668992/(3481 L) ~ 5650.7/L`) on a two-`C`
     defect word, so the universal wording is false; the chi-quadratic consequence
     direction is unchanged. The saved branch should restrict QS to the
     chi-quadratic class and record the counterexample.

3. **Arithmetic / constants — PASS with small repairs (R-SNC-3/R-SNC-4/R-SNC-5/R-SNC-6).**
   The load-bearing constants/checks are sound:
   - Batch constants `K/gamma/s` and Q bounds match Lemma B / verifier [D].
   - `c_N = 2.1e10*Lambda`, `c_COP = 3.93e11*Lambda` follow from X5(3) and the
     read/call ceilings; unchanged by the ceiling tightening.
   - Hoeffding background coefficient `0.2421` is safe (exact coefficient 0.245,
     one-sided, 3 letters) — no change needed (R-SNC-7).
   - Lemma RC/NZ/MULT/COP-RUNS/QS identity checks pass in the verifier.
   Repairs needed on saved branch (already fixed on optimal-noisy):
   - R-SNC-3: ratio ceilings `44.1/209.48/263.62/3923.30` come from a sparse
     grid; exhaustive `L=400..65536` plus `2^k+1` plus analytic tail gives actual
     sups 44.1545/209.7340/263.9532/3928.2377. Use safe ceilings
     `44.16/209.74/263.96/3928.24`.
   - R-SNC-4: §6 says "B1 stage needs `m1 = 6 L(u+b+4) <= 44.1 L(u+ln L)`" but
     44.1 is the total `m1+m2` ratio; B1 alone is <=11.04.
   - R-SNC-5: "exactly on the length cap of Corollary SNC" is loose; should be
     "up to the same length-cap scale / under the same cap condition".
   - R-SNC-6: §7 reports "60 of 60 trials" but the verifier performs 20/20,
     20/20, 20/20, and 3/3.

4. **Verifier — PASS.** The saved-branch verifier is stdlib-only, runs with
   `python3 -I`, passes default, and fails under `--mutate` on two load-bearing
   checks (`K1N` gamma and RC-N reconstruction). It covers exact moments/
   identities, exact unbiasedness/variance enumeration (868 cases), Lemma B
   constants, RC brute force, UD/3-deck/NZ, MULT/COP-RUNS, members, QS identity,
   and a full-threshold simulation at `L=401`. The sparse ratio grid is the
   R-SNC-3 source; the repaired verifier on optimal-noisy fixes this.

5. **Status / handover hygiene — PASS with repair (R-SNC-8).** The saved branch
   is honestly marked "NOT merged into optimal-noisy. Audit state: unaudited...
   none of it is independently checked." This is correct for the saved branch.
   The repaired optimal-noisy copy correctly updates status to record
   R-SNC-1..R-SNC-8 and the need for an independent post-repair audit.

## Evidence / reproduction pointers

- Saved branch: `origin/research/spread-near-constant-proposer-506` @ `dcd9b4b0`.
- Existing review/fix-audit on optimal-noisy:
  `docs/research/spread-near-constant-proposer-506-review.md`,
  `docs/research/spread-near-constant-proposer-506-fix-audit.md`.
- Repaired note/verifier/audit verifier on optimal-noisy:
  `docs/research/spread-near-constant-proposer-506.md`,
  `docs/research/verify_506_spread_near_constant_proposer.py`,
  `docs/research/verify_506_spread_near_constant_proposer_audit.py`.

## Bottom line

The saved branch is a useful original handover record with a passing verifier,
but it is pre-repair and already superseded on `origin/optimal-noisy` by the
R-SNC-1..R-SNC-8-repaired version plus review/fix-audit. Do not merge the saved
branch forward; use the repaired optimal-noisy line. No milestone-2 closure is
claimed.
