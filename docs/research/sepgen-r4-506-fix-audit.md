# Independent audit: sepgen R-SEPG-4 fix (R-SEPG4A-1..5)

**Audit target.** `origin/research/506-s51-sepgenr4fix-20261225` at `60ddee5a53f1f3db3b7bcbf43386fd2c65b055ba` (fix commit on top of `f95c489d4` / `origin/research/506-s51-sepgenr4-20261225`), audited by OpenCode iceman-free on 2026-12-25 in an isolated worktree (`research/506-s51-sepgenr4fixaudit-20261225`, based on the target; `origin/optimal-noisy` merged in for this audit; merge-tree into `origin/optimal-noisy` clean, no conflict markers).

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no fixed-`L` closure, no general lower bound or milestone completion.

**Read (from scratch).** `/mnt/slow-drive/workspace/assemblyp1-session51-20261223/HANDOVER.md`; `docs/research/joint-input-linear-goal-506.md`; `docs/research/sepgen-r4-506-review.md` (R-SEPG4A-1..5); target `docs/research/sepgen-r4-506.md` and `docs/research/verify_506_sepgen_r4.py`; compared constants/definitions against `docs/research/sepgen-506.md` / `docs/research/verify_506_sepgen.py` and the original review context.

**Rerun (this audit).**
- `python3 -I docs/research/verify_506_sepgen_r4.py` -> `OK sepgen-r4: 150725 checks; exhaustive L=31..50000; worst p_cmp*L=0.000266 at L=35; analytic tail L>=50000; D-monotone sanity; vacuous L<=30.` (exit 0).
- `python3 -I docs/research/verify_506_sepgen_r4.py --mutate` -> `OK sepgen-r4 mutate: 4/4 caught` (`tight_bound`, `ec_coeff`, `ew_need`, `limit_20000`), exit 0.
- `python3 -I docs/research/verify_506_sepgen.py` -> `OK sepgen: 40582 checks; worst p_cmp L=0.000266 at L=35; ...` (exit 0, regression check; no sepgen code changed).

## Item 1 — R-SEPG4A-1..5 actually applied

**Verdict: PASS.**

- **R-SEPG4A-1 (low, false `tau_0(L) >= 24`): applied.** The note no longer claims `tau_0(L) >= 24` for `L<=30`. It states per-`L` vacuity `tau_0(L) > 3L^2/(4(L-1))` with finite boundary `L=30: 24 > 2700/116 = 23.276...`; `L=31: 24 < 2883/120 = 24.025...` (last vacuous case). The proof uses the same per-`L` averaging argument. The verifier `check_small_L_vacuous()` checks every `L=2..30` and the boundary. Independently confirmed: `tau_0(29)=23` (so the old global claim was false) while `tau_0(29)=23 > 3*29^2/(4*28)=22.527...` still holds.

- **R-SEPG4A-2 (moderate, D>=D0 true-Chernoff overclaim): applied.** The Proposition is narrowed to the binding case `D0=tau_0(L)` only: `p_cmp(L,D0) <= 1/(1000 L)`. The "More precisely" line separates the two certificates honestly (finite range: true Chernoff `Ec+Ew`; analytic tail `L>=50000`: Bernstein upper bound `Ec+Ew_B`). A Remark gives the uniform-in-`D>=D0` extension only as the monotone Bernstein upper bound `p_cmp(L,D) <= exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))`, and explicitly states "the true heterogeneous Chernoff exponent `Ew` is not claimed monotone in `D` here (it is sanity-checked on sampled `D>D0` by the verifier)". §3/§4.4/§7 are consistent with this narrowing.

- **R-SEPG4A-3 (moderate, 20001..40134 analytic gap): applied.** The exhaustive certificate is extended to `31 <= L <= 50000` (49970 values, verifier output confirms). The analytic tail is moved to `L >= 50000`, where the Bernstein coefficient argument is sufficient: `D/L <= g(50000)=0.02392 <= 0.024`, so `Ew_B >= 2.434*ln(4L+4) >= 2.434*ln L + 3.374`; budget is `2*ln L + 7.601`; gap `0.434*ln(50000)=4.696 > 4.227`. The intermediate range `20001..49999` is explicitly covered by the exhaustive certificate, not by the coarse coefficient argument. The envelope monotonicity is argued analytically (`ln(cL)/L` derivative negative for `cL>e`, hence `g` decreasing on `[20000,∞)`), not by a geometric grid.

- **R-SEPG4A-4 (low, range/count inconsistency): applied.** The note is consistent: §2/§4.3/§5/Ledger all state exhaustive `31<=L<=50000` (49970 values) and analytic tail `L>=50000`. No stale `19999/10000/9970` ranges remain. The verifier prints `exhaustive L=31..50000` and `analytic tail L>=50000`.

- **R-SEPG4A-5 (low, verifier coverage): applied.** Verifier requires `limit >= 50000` and includes a `limit_20000` mutation (caught). `--mutate` catches 4/4 (`tight_bound`, `ec_coeff`, `ew_need`, `limit_20000`). The dead `limit_small` branch is absent. The exhaustive loop genuinely covers every integer `31..50000` (not sampled).

## Item 2 — Verifier rerun and coverage/soundness

**Verdict: PASS.**

- Rerun reproduced the claimed result: 150725 checks, exhaustive `L=31..50000`, worst `p_cmp*L=0.000266` at `L=35`, analytic tail `L>=50000`, D-monotone sanity, vacuous `L<=30`.
- `--mutate` caught 4/4, including the new range-regression mutation `limit_20000`.
- **Soundness.** The finite certificate is exhaustive over all integers in `31..50000` (`range(31, limit+1)`, 49970 values) and evaluates the same true-Chernoff bound as `sepgen-506`/`verify_506_sepgen.py` (KL correct tail + explicit-`s0` Chernoff wrong tail) at `D=tau_0(L)`. The analytic tail is an algebraic proof: `g(L)` decreasing gives `D/L<=0.024` for all `L>=50000`; KL second-derivative lower bound gives `Ec >= 2.14*ln(4L+4)`; Bernstein gives `Ew_B >= 2.434*ln(4L+4)` and the coefficient gap closes for all `L>=50000` since `ln(L)` is increasing. The analytic checks in code are sanity samples (not the proof) and are consistent with the proof. No unsampled integer gap remains: `31..50000` is exhaustive and `>=50000` is analytic.

## Item 3 — Closure airtight for every `L>=2` in scope, no overclaim

**Verdict: PASS.**

- **`L<=30`:** vacuously closed by the per-`L` averaging argument (and finite check). Correct.
- **`31<=L<=50000`:** closed by exhaustive true-Chernoff finite certificate at `D0=tau_0(L)`. Correct.
- **`L>=50000`:** closed by analytic KL/Bernstein proof at `D0=tau_0(L)`: `exp(-Ec) <= 1/(2000L)` and `L*exp(-Ew_B) <= 1/(2000L)`, hence `p_cmp(L,D0) <= exp(-Ec)+L*exp(-Ew_B) <= 1/(1000L)`. This is a valid upper bound on the wrong-tail probability (Bernstein) and on the correct-tail probability (KL/Chernoff). Correct.
- **D>=D0 extension:** only claimed as Bernstein monotone upper bound, with true-Chernoff `Ew` monotonicity explicitly not claimed. The sepgen theorem uses only `D(S,s)>=tau_0(L)` (binding case), which is covered. No overclaim.
- **No overclaim of milestone 2 / other leaves.** The note states it closes R-SEPG-4 only, does not close milestone 2, does not change leaf labels, does not prove raw completeness at `tau_*` or below `tau_0`, and keeps scope `epsilon=1/20, B=L, h=L` explicit.

## Item 4 — Scope/labels honest; no milestone 2 claim

**Verdict: PASS.**

Scope lock restated (`epsilon=1/20`, `B=L`, `h=L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`). No leaf label changed. No milestone-2 claim. No other noise rates, no general lower bound, no `B>h`/heterogeneous-length claim. No new axiom/sorry/admit. Existing sepgen verifier unchanged and still passes.

## R-SEPG4B repairs

None required. R-SEPG4A-1..5 are applied and I found no remaining wrong statement requiring narrowing.

Overall for merge into `optimal-noisy`: **PASS**. R-SEPG4A-1..5 are applied: the false `tau_0(L)>=24` vacuity text is fixed, the proposition is narrowed to the binding `D0=tau_0(L)` case with the `D>=D0` extension stated only as a Bernstein monotone upper bound (true-Chernoff `Ew` monotonicity not claimed), the 20001..40134 analytic gap is closed by extending the exhaustive certificate to `31<=L<=50000` and proving the Bernstein coefficient tail for `L>=50000`, and range/count/verifier-mutation inconsistencies are repaired. I reran `python3 -I docs/research/verify_506_sepgen_r4.py` (OK, 150725 checks, exhaustive `31..50000`, worst `p_cmp*L=0.000266` at `L=35`) and `--mutate` (4/4 caught). The R-SEPG-4 closure is airtight for every `L>=2` in scope at the binding separation used by sepgen, with no milestone-2 claim.
