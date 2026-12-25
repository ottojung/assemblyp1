# Independent audit: R-SEPG-4 sepgen per-comparison closure (sepgen-r4-506)

**Audit target.** `origin/research/506-s51-sepgenr4-20261225` at `f62e36ca638d84965173a6752ed79ff74738e2cd` (content commit `f95c489d4`, note `docs/research/sepgen-r4-506.md`, verifier `docs/research/verify_506_sepgen_r4.py`), audited by OpenCode iceman-free on 2026-12-25 in an isolated worktree (`research/506-s51-sepgenr4audit-20261225`, based on the target; `origin/optimal-noisy` already an ancestor, merge-tree clean).

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md` (#506 milestone 2): exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`. No other noise rates, no fixed-`L` closure, no general lower bound or milestone completion.

**Read (from scratch).** `HANDOVER.md`; `joint-input-linear-goal-506.md`; `sepgen-506.md` and `sepgen-506-review.md` (R-SEPG-4 gap); target `sepgen-r4-506.md` and `verify_506_sepgen_r4.py`; R-V2-1 context in `list-completeness-map-v2-506-review.md` (on `origin/research/list-completeness-map-v2-506`). Original sepgen verifier `docs/research/verify_506_sepgen.py` inspected for constant/definition consistency.

## Item 1 — R-SEPG-4 closure argument for every `L>=2` (D-monotonicity, analytic tail/Bernstein, finite certificate, constants)

**Verdict: PASS with repairs (R-SEPG4A-1, R-SEPG4A-2, R-SEPG4A-3, R-SEPG4A-4).**

- **Constants.** Match sepgen: `p0 = 29/300`, `lambda = 14/15` (`lambda^2=196/225`, `lambda^4=38416/50625`), `q1 = 871/900 = p0 + lambda^2`, `T_th = p0*L + lambda^2*D/2`, `tau_0(L) = ceil(sqrt(L ln(4L+4) / 0.4355)) + ceil(ln(8L) / 1.255)`. Verified against `sepgen-506.md` §1/§4.3 and both verifiers.

- **L <= 30 vacuity.** Correct in substance. For each `L=2..30`, `tau_0(L) > 3L^2/(4(L-1)) >= max_{|S|=L} min_{s!=0} D(S,s)` (averaging bound `sum_{s!=0} D(S,s)=L^2-sum n_a^2 <= 3L^2/4`). Independently checked by computation: the inequality holds for every `L=2..30` and fails at `L=31` (`tau_0(30)=24 > 2700/116=23.2759...`, `tau_0(31)=24 < 2883/120=24.025`). The verifier checks the same condition.
  - **R-SEPG4A-1 (low, proof text).** The note states "`tau_0(L) >= 24 > 23.276 >= 3L^2/(4(L-1))` for `L<=30`", but `tau_0(29)=23` (and smaller for smaller `L`), so `tau_0(L) >= 24` is false. The per-`L` vacuity is still true. Narrow by replacing this sentence with: "for `L<=30`, `tau_0(L) > 3L^2/(4(L-1))` (finite check; boundary `L=30: 24 > 2700/116`, `L=31: 24 < 2883/120`)."

- **Correct tail / Ec.** Correct. `Sc(0) ~ Bin(L,p0)`, Chernoff/KL gives `Pr(Sc(0) >= T_th) <= exp(-Ec)`, `Ec(L,D)=L*KL(p0+eps_D||p0)`, `eps_D=lambda^2*D/(2L)`. The KL second-derivative lower bound `KL(p0+eps||p0) >= eps^2/(2*(p0+eps)*(1-p0))` is valid (for `x in [p0,p0+eps]`, `x(1-x) <= (p0+eps)(1-p0)`). Numeric coefficient: `2.14*ln(4L+4)` is reproduced (`0.758835/(8*0.1128*0.90333)/0.4355 = 2.137...`). This gives `Ec >= ln(2000*L)` comfortably for all `L>=20000`.

- **D-monotonicity (correct tail).** Correct. `eps_D` is strictly increasing in `D`; `KL(p0+eps||p0)` is strictly increasing for `eps>0` by the positive derivative stated. Hence `Ec(L,D) >= Ec(L,D0)`.

- **D-monotonicity (wrong tail).** The Bernstein *bound* monotonicity is proved: `Ew_B(L,D)=Cc*D^2/(A*L+Bcoeff*D)`, `f'(D)=D*(2A*L+Bcoeff*D)/(A*L+Bcoeff*D)^2 > 0`. The arithmetic for `A,Bcoeff,Cc` is correct (`A=7859/45000=0.174644...`, `Bcoeff=196/675-5684/50625=0.178094...`, `Cc=9604/50625=0.189709...`). This proves monotonicity of the Bernstein upper bound `exp(-Ec)+L*exp(-Ew_B)`, not of the true Chernoff exponent `Ew`.
  - **R-SEPG4A-2 (moderate, theorem/notation).** The Proposition states `p_cmp(L,D) <= exp(-Ec(L,D)) + L*exp(-Ew(L,D)) <= 1/(1000 L)` for every `D >= tau_0(L)`, where `Ew` is the true Chernoff exponent (as in sepgen §4.3 / the verifier). The proof establishes (a) Ec monotonicity in `D` (proved), (b) Bernstein `Ew_B` monotonicity in `D` (proved), and (c) the bound at `D0=tau_0(L)`. It does **not** prove true-Chernoff `Ew(L,D) >= Ew(L,D0)` for `D>D0`; §7 correctly admits this. Therefore the quantified-over-`D` theorem statement is overclaimed for the `Ew` form. The note itself says "the theorem's stated use needs only `D(S)>=tau_0(L)` and is covered" (§7). Narrow the Proposition to the binding case `D=tau_0(L)` (which is what sepgen uses), or state the `D>=D0` extension as: `p_cmp(L,D) <= exp(-Ec(L,D0)) + L*exp(-Ew_B(L,D0))` (a valid monotone upper bound) / mark the true-`Ew` monotonicity as sampled only. Also make §4.4 explicit that it uses Bernstein for the wrong tail (`Pr(Sc(s) <= E-delta) <= exp(-Ew_B)`) rather than the identity `exp(-Ew) <= exp(-Ew_B)`.

- **Analytic tail, Ec half.** Sound for `L>=20000` given `D/L <= 0.037`. The envelope `D/L <= sqrt(ln(4L+4)/(0.4355*L)) + (2+ln(8L)/1.255)/L` evaluates to `0.03658` at `L=20000`; both terms are decreasing for `L>=20000` (since `ln(cL)/L` decreases for `L>e/c`), so the envelope is decreasing, not merely "decreasing on a geometric grid to 10^7" as the note states. The note should state the monotonicity argument (R-SEPG4A-3).

- **Analytic tail, Ew_B half.** The Bernstein arithmetic is correct and the bound is numerically true, but the written proof does not cover every `L>=20000`.
  - **R-SEPG4A-3 (moderate, proof gap).** Section 4.3 gives `Ew_B >= 2.403*ln(4L+4) = 3.331 + 2.403*ln(L+1)`, while the needed budget is `2*ln(L)+ln(2000)=2*ln(L)+7.601`. The coefficient gap closes only for `0.403*ln(L) >= 4.27`, i.e. `L >= 40135`. For `20001 <= L <= 40134` the note gives only the boundary value at `20000` and four sample margins ("margin grows for larger L"), which is not a proof. The verifier exhausts `31..20000` and samples `20000,50000,10^5,10^6,10^7`; it does not certify `20001..40134`. Independent computation confirms the Bernstein margin is nevertheless positive on `20000..50000` (minimum `0.503` at `L=20048`; at `L=50000` margin `1.045` and the coefficient argument is already sufficient since `0.403*ln(50000)=4.36 >= 4.27`). Repair (narrowing, no new claim): extend the exhaustive finite certificate to `L<=50000` (or `L<=41000`) and state the analytic Bernstein tail for `L>=50000` (where the coefficient argument applies); alternatively add a proved monotonicity argument for the margin. The note should also replace "decreases on a geometric grid to 10^7" by the analytic decreasing-envelope argument.

- **Range/count inconsistency.** 
  - **R-SEPG4A-4 (low, consistency).** The note is internally inconsistent: §2/§5 header say exhaustive `31<=L<=19999` and analytic `L>=20000`; §5 body says `31..20000` and "9970 values checked" (actual count for `31..20000` is `19970`); §4.3 says "The verifier uses the exhaustive range `31..10000` and the analytic certificate at/above `10000`" which is false. The verifier actually checks `31..20000` inclusive and prints `exhaustive L=31..20000`. Repair: make the range and count consistent everywhere (and, per R-SEPG4A-3, preferably move the exhaustive bound to `50000`).

## Item 2 — Verifier rerun and soundness

**Verdict: PASS with repairs (R-SEPG4A-3, R-SEPG4A-4, R-SEPG4A-5).**

- **Rerun (target code):** `python3 -I docs/research/verify_506_sepgen_r4.py` -> `OK sepgen-r4: 70085 checks; exhaustive L=31..20000; worst p_cmp*L=0.000266 at L=35; analytic tail L>=20000; D-monotone sanity; vacuous L<=30.` (exit 0).
- **Rerun --mutate:** `OK sepgen-r4 mutate: 3/3 caught` (`tight_bound`, `ec_coeff`, `ew_need`), exit 0.

- **Soundness notes.** The exhaustive loop genuinely checks every integer `L` in `31..20000` (`range(31, limit+1)`, 19970 values) against the true Chernoff `p_cmp_true` (the same formula as `sepgen-506`/`verify_506_sepgen.py`: KL correct tail, explicit-`s0` Chernoff wrong tail). The worst point is pinned (`L=35`, ratio `0.000266`). The analytic-tail function checks D/L envelope on `10000..20000` and geometric samples, then checks Ec/Ew_B inequalities at sampled `L` values and the combined half-budgets at sampled `L` values. It does not constitute a proof for unsampled `L>20000` (see R-SEPG4A-3), but the mathematical bound does hold there.
  - **R-SEPG4A-5 (low, verifier coverage).** The mutation list omits the dead `limit_small` branch and does not stress the range/count claim or the monotonicity/vacuity branches; also the analytic check samples rather than exhausting the post-20000 gap. This does not invalidate the checked finite certificate, but the verifier should be tightened together with R-SEPG4A-3 (extend exhaustive range to `50000` and/or add a mutation that would miss the gap).

## Item 3 — Closes stated R-SEPG-4 gap without overclaiming (scope h=L/B=L/epsilon=1/20)

**Verdict: PASS with repairs (R-SEPG4A-2, R-SEPG4A-3).**

The note correctly targets R-SEPG-4 as recorded in `sepgen-506-review.md` and the v2 map review (R-V2-1): it supplies D-monotonicity argument + analytic tail + exhaustive finite certificate, replacing the previous "checked on grid / not proved for every L" status. The core mathematical fact is right: `p_cmp(L,tau_0(L)) <= 1/(1000*L)` holds for every `L>=31` (exhaustively for `31..20000`, and numerically/analytically beyond; with R-SEPG4A-3 repaired this becomes a clean proof), and `L<=30` is vacuous. This closes the stated R-SEPG-4 gap for the binding separation `D=tau_0(L)` that sepgen/NPOW0 use.

It does not overclaim milestone 2, does not change leaf labels, and keeps scope `epsilon=1/20, B=L, h=L` explicit. The only overclaim is the theorem's quantification over all `D>=tau_0(L)` for the true-Chernoff-Ew form (R-SEPG4A-2), which §7 partially narrows but the Proposition text still states.

## Item 4 — Scope/labels honest; no milestone 2 claim

**Verdict: PASS.**

Scope lock is restated (`epsilon=1/20`, `B=L`, `h=L`, primitive circular singleton own-length `L`-spectrum fibre, unknown `h`). No leaf label is changed. Milestone 2 is explicitly not claimed. No new axiom/sorry/admit. No other noise rates, no general lower bound, no `B>h`/heterogeneous-length claim. The note correctly frames itself as closing R-SEPG-4 only.

## Repairs (narrowing only)

- **R-SEPG4A-1 (low):** fix the false intermediate claim `tau_0(L) >= 24` for `L<=30`; keep the per-`L` vacuity check.
- **R-SEPG4A-2 (moderate):** narrow the Proposition/§4.4 to the binding `D=tau_0(L)` (or to the Bernstein-bound form) for the `D>=D0` extension; do not claim true-Chernoff-Ew monotonicity in `D`.
- **R-SEPG4A-3 (moderate):** close the 20001..40134 analytic-tail gap by extending the exhaustive certificate to `L<=50000` (and analytic tail to `L>=50000`, where the coefficient argument is sufficient) or by adding a proved margin-monotonicity argument; replace the geometric-grid envelope wording with the analytic decreasing-envelope argument.
- **R-SEPG4A-4 (low):** make the exhaustive range/count consistent across §2/§4.3/§5 and verifier output (actual count is 19970 for `31..20000`).
- **R-SEPG4A-5 (low):** tighten verifier mutations/coverage together with R-SEPG4A-3.

Overall for merge into `optimal-noisy`: **PASS with repairs** (R-SEPG4A-1..R-SEPG4A-5). The core R-SEPG-4 closure is mathematically right at the binding separation `D=tau_0(L)`: `L<=30` is vacuous and for `L>=31` the true-Chernoff bound `p_cmp(L,tau_0(L)) <= exp(-Ec)+L*exp(-Ew) <= 1/(1000L)` is exhaustively certified for `31<=L<=20000` (verifier rerun OK; `--mutate` 3/3). The analytic-tail prose has a real but fixable gap on `20001..40134` and a few consistency/notation errors; extending the exhaustive range to `50000` (where the Bernstein coefficient already suffices) would make the "every `L>=2`" proof fully airtight without changing scope or claims.
