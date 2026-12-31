# M2 fail-closed status: non-empty U(a)/U(b) open sets (#506, exactly `epsilon = 1/20`)

Status: **fail-closed bookkeeping snapshot; no new theorem, no closure claim, no label change.** Session 51, 2026-12-31, branch `research/506-m2-status-failclosed-20261231`, based on `origin/optimal-noisy` at `6950bc2d8` (HEAD). This note lists exactly which `U(a)`/`U(b)` open sets remain non-empty (or open / not excluded) per current merged evidence. It does not re-prove or re-audit cited results. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

## 0. Fail-closed rule

- A regime/open set is "empty" here only when current merged evidence gives an explicit covering proof/citation for that regime.
- A regime/open set is "nonempty" only when current merged evidence names an explicit proved/numerical witness family/member inside it.
- A regime/open set is "open" when current merged evidence does not cover it but also does not supply an explicit named witness in that exact residual; it is treated as not closed.
- `U(b)` is a contest residual dependent on `(n, delta, k, C)` and is reported as not excluded / obstruction-shaped, not as a constructed counterexample.
- No entry below is a closure claim.

## 1. Definitions (imported)

- `U(a)` is the set of truths in `C_506(L)` that lie in no home class of the reduced family `F_min` (list-completeness open set, part (a)). [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3]
- `U(b) = U(b)(n, delta)` is the set of listed truths (`S in C_506 \ U(a)`) not resolved at family size `k`, read count `n` and confidence `delta` by the sufficient conditions of Theorem LO-F(3) / Proposition LO-CP (contest open set, part (b)). Resolution depends on `n` and `(n_2, delta)`. [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) Theorem LO-F]
- Family/constant context (imported, not re-derived): merged fast family `k = 46` at `9b85b6e`; reduced family `F_min` has `k = 39`; `C >= 18 x 2^4140 + 1` when `SHORT` is present; `R(k) = 4.02/ln 2 + 42 + 6 log2 k`; `L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)`. [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §§1.1, 1.3, 2.3, 4]

## 2. Current merged evidence boundary

Baseline status notes: [m2-uab-status-506.md](m2-uab-status-506.md) (base `e5986b8a`) and [m2-uab-refresh2-506.md](m2-uab-refresh2-506.md) (base `46e53b4b`, covering merges through 748 as no-label-change bookkeeping). [imported]

Post-refresh2 merged evidence inspected at HEAD `6950bc2d8` includes balanced/high-period and near-twin/O3 meter/certificate/audit notes (e.g. [bl-balanced-band-endpattern-506.md](bl-balanced-band-endpattern-506.md), [two-block-certificates-506.md](two-block-certificates-506.md), [bl-balanced-spread-nearperiodic-fftcert-506.md](bl-balanced-spread-nearperiodic-fftcert-506.md), [bl-balanced-spread-nearconstant-audit-506.md](bl-balanced-spread-nearconstant-audit-506.md), [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md), [bl-balanced-neartwin-contest-residual-506.md](bl-balanced-neartwin-contest-residual-506.md), [bl-neartwin-g02-sdpi3-506.md](bl-neartwin-g02-sdpi3-506.md), [bl-balanced-sepgen-proofhygiene-506.md](bl-balanced-sepgen-proofhygiene-506.md), [bl-balanced-o3-witness-cert-506.md](bl-balanced-o3-witness-cert-506.md), [bl-balanced-o3-family-obstruction-506.md](bl-balanced-o3-family-obstruction-506.md), [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md), [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md)). These are evidence/obstruction/witness/certificate bookkeeping notes and do not claim milestone 2 closure; none is used here to mark any `U(a)`/`U(b)` set empty.

## 3. U(a): exact open/non-empty sets (imported, fail-closed)

The regime partition and residual equalities are imported from [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3 (audited PASS with repairs R-V2-1..R-V2-10, R-MV2R-1, R-MV2-1; [review](list-completeness-map-v2-506-review.md)). "Listed/open/nonempty" is relative to the named home classes in that map.

| Regime | U(a) status (fail-closed) | Exactly what remains non-empty/open (imported) | Citations |
| --- | --- | --- | --- |
| `L < 400` | **empty** | none (`SHORT` covers `h < K4`, `G*` covers `h >= K4`). | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.1; [short-read-shared-verify-506.md](short-read-shared-verify-506.md); [dense-long-read-sound-506.md](dense-long-read-sound-506.md) |
| `R4` (`h >= K4`) | **empty** | none (`G*`). | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.1; [dense-long-read-sound-506.md](dense-long-read-sound-506.md) |
| `h = L`, `L >= 400` (`R0`) | **nonempty** (proved witness family remains) | `U(a) ∩ R0 = P_L \ (H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c})`. Absorptions used by v2: `BRA_Q ∩ P_L`, `BALC_Q ∩ {h=L}`, class (A)`∩{h=L}`, sepgen class lie in `H_NP0`. Proved nonempty/open witness family: `SPREAD2` / Proposition SPREAD (prime `L > 4^9`, spread equal defects, gaps `>= klog(L)`). Judgement-level open families remain (spread near-constant with fewer than `d_FM(L)` defects in every `klog(L)`-window, COP near powers with isolated defects, odd-length near squares with spread differences). Two-run words and `S_GP` are listed. | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.2; [near-power-proposer-506.md](near-power-proposer-506.md); [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md); [almost-constant-proposer-506.md](almost-constant-proposer-506.md) |
| `L < h < 2L` (band), `L >= 400` | **open (no explicit member on record)** | `U(a) ∩ band = {S in C_506 : L < h < 2L, dmin(S) < tau_W(L)} \ (H_NP(L,16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm)`. Absorptions by v2: `H_SR,H_LM,H_XR,H_XR',H_RR,H_LW∩band,W_R1,W_band`, class (A), `BALC_1`, `D1`. No explicit band truth at `L >= 400` outside every row is on record (v2 judgement). | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.3; [m2-gap-map-506.md](m2-gap-map-506.md) |
| `2L <= h < K`, `L >= 400` (long range) | **nonempty by named witnesses** (membership numerical in cited notes) | `U(a) ∩ {2L <= h < K} = {S in C_506 : 2L <= h < K, dmin(S) < min(tau_LW(L,h), tier(L))} \ (H_RMs ∪ H_RMm)`. Named witnesses (all `L=1000` in cited notes): `SHADOW` (shadowed medium match / (R3M),(R1)), `SAMECTX` ((R1)), `BAL` ((L*), (R4), no absent letter), `TWO` ((L*), (R4), every letter used by run word), `O2` mosaic ((KR),(R1), `dmin=81 < tau_LW=223`), `HIGH-P` (high-period, (R1) at threshold `p_R(1000)=249`; open in `F_min`, listed by `+` instances). `O1/MED/MED3/DOM/DOM2/DOM4/M1-M3/X1-X4/RUN/LWSEP examples` are listed by named branches. | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4; [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md); [periodic-run-counts-506.md](periodic-run-counts-506.md); [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md); [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md) |
| `R3` (`K <= h < K4`), `L >= 400` | **open (no named open witness on record)** | `U(a) ∩ R3 = (R3 ∩ C_506) \ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm)`, contained in `Res400 ∪ {truths needing Q > 19}`. Large-`Q` tail can be shrunk by taking larger fixed `Q7` (costs one unit) but no fixed `Q7` removes it. No named open witness in `R3` on record (v2 judgement). | [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.5; [x7-q3-506.md](x7-q3-506.md); [x7-residual-506.md](x7-residual-506.md) |

**U(a) non-empty/open summary (fail-closed):** nonempty by proved witness family: `h=L`, `L>=400`. Nonempty by named numerical witnesses: `2L <= h < K`, `L>=400`. Open (not closed, no explicit named witness on record): `L < h < 2L`, `L>=400`; `R3`, `L>=400`. Empty by current merged evidence: `L < 400`; `R4`.

## 4. U(b): contest residual sets not excluded (imported, fail-closed)

`U(b)` is nontrivial only above the cheap-phase size threshold and is not excluded. [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4; [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)]

- **Cheap phase settled (imported):** every listed truth with `|S| <= L_cp(C,k)` is resolved by the cheap phase alone. `U(b)` can occur only for listed truths with `|S| > L_cp(C,k)`. [imported: [length-ordered-tournament-506.md](length-ordered-tournament-506.md) Theorem LO-F(3)(d) / LO-CP; v2 map §4]
- **Residual location (imported):** a listed truth is in `U(b)` only if `|S| > L_cp(C,k)` and Family I or Family II holds. No member of either residual family is known beyond the fixed sizes settled by the cheap phase; the residual is obstruction-shaped, not a constructed family. [imported: [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)]

| U(b) residual family | Status (fail-closed) | What remains non-empty/not excluded (imported) | Citations |
| --- | --- | --- | --- |
| Family I (`B=L` log-close rivals) | **not excluded / obstruction-shaped** | Possible only when `S in P_L`, `|S|=L > L_cp(C,k)`, `S` not `tau_*(L)`-separated, some non-rotation rival `g` not SEP* (`beta^ > 0.405`, hence `beta(g,S) > 0.40`), LO-F guards `4^L (L+1) > n`, no `B'>L` with `n >= C N*(B',L,delta)`. For every such rival, `d(g,S) < d_log(L) := ln(L/0.40)/1.255` and both words have a nonzero shift with self-distance `< tau_*(L)`. No constructed member is known; recent balanced/log-close notes add search/family/obstruction evidence only. | [bl-contest-residual-506.md](bl-contest-residual-506.md); [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md); [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md); [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md) |
| Family II (`B>L` near-twin residual) | **not excluded / obstruction-shaped** | For a near-twin `g` of truth `S` in the residual class (R1)-(R3), Theorem R gives necessary conditions: `g0 = gcd(|S|,|g|) < sqrt(L/5.5 x 10^8)` and both quotients `> sqrt(5.5 x 10^8 L)` (so `g0=1` whenever `L < 2.2 x 10^9`); first differing level `k(S,g) <= g0`; wide separating set (`N = L-k+1 > L(1-2 x 10^-9)`) and huge spread (`beta(f_*) > 2.09 x 10^7`) with all menu scores failing; all but at most `g0` distinct `L`-windows carry nonzero `D`; low short-range complexity when `k>=2`. No constructed member is known; recent near-twin notes add evidence/narrowing only. | [near-twin-residual-506.md](near-twin-residual-506.md); [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md); [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md); [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md); [bl-neartwin-g02-sdpi3-506.md](bl-neartwin-g02-sdpi3-506.md) |

## 5. Conservative conclusion (fail-closed)

- `U(a)` is nonempty as currently stated (proved witness family at `h=L`; named long-range witnesses with numerical membership in cited notes). [imported: v2 map §§3.2, 3.4, 3.6]
- `U(a)` also has open regimes with no explicit named witness on record (`L < h < 2L`; `R3`), which remain not closed.
- `U(b)` is not excluded and lies beyond the cheap-phase threshold; it is obstruction-shaped, not a constructed counterexample. [imported: v2 map §4; contest-residuals-beyond-506.md]
- Therefore milestone 2 is not claimed closed by this note or by the cited merged evidence. Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`. [imported: v2 map §5]

## 6. Evidence / verifier

This note adds no new mathematical claim. The mechanical verifier [verify_506_m2_status_failclosed.py](verify_506_m2_status_failclosed.py) checks that cited files exist and key quoted identifiers/status phrases appear. It does not check the mathematics.

Run:

```bash
python3 -I docs/research/verify_506_m2_status_failclosed.py
python3 scripts/check-research-docs.py
```

## References

- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)
- [m2-gap-map-506.md](m2-gap-map-506.md)
- [m2-uab-status-506.md](m2-uab-status-506.md)
- [m2-uab-refresh2-506.md](m2-uab-refresh2-506.md)
- [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [short-read-shared-verify-506.md](short-read-shared-verify-506.md)
- [dense-long-read-sound-506.md](dense-long-read-sound-506.md)
- [near-power-proposer-506.md](near-power-proposer-506.md)
- [full-length-marker-proposer-506.md](full-length-marker-proposer-506.md)
- [almost-constant-proposer-506.md](almost-constant-proposer-506.md)
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
- [periodic-run-counts-506.md](periodic-run-counts-506.md)
- [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md)
- [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md)
- [x7-q3-506.md](x7-q3-506.md)
- [x7-residual-506.md](x7-residual-506.md)
- [bl-balanced-band-endpattern-506.md](bl-balanced-band-endpattern-506.md)
- [two-block-certificates-506.md](two-block-certificates-506.md)
- [bl-balanced-spread-nearperiodic-fftcert-506.md](bl-balanced-spread-nearperiodic-fftcert-506.md)
- [bl-balanced-spread-nearconstant-audit-506.md](bl-balanced-spread-nearconstant-audit-506.md)
- [bl-balanced-logclose-contest-residual-506.md](bl-balanced-logclose-contest-residual-506.md)
- [bl-balanced-neartwin-contest-residual-506.md](bl-balanced-neartwin-contest-residual-506.md)
- [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md)
- [bl-neartwin-g02-sdpi3-506.md](bl-neartwin-g02-sdpi3-506.md)
- [bl-balanced-sepgen-proofhygiene-506.md](bl-balanced-sepgen-proofhygiene-506.md)
- [bl-balanced-o3-witness-cert-506.md](bl-balanced-o3-witness-cert-506.md)
- [bl-balanced-o3-family-obstruction-506.md](bl-balanced-o3-family-obstruction-506.md)
- [two-weighted-multirun-meter-candidate-506.md](two-weighted-multirun-meter-candidate-506.md)
- [bl-balanced-highp-meter-506.md](bl-balanced-highp-meter-506.md)
