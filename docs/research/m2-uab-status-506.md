# M2 U(a)/U(b) status snapshot (#506, exactly `epsilon = 1/20`)

Status: **conservative bookkeeping note; no new theorem, no closure claim, no label change.** Session 51, 2026-12-29, branch `research/506-s51-m2-uab-status-20261229`, based on `origin/optimal-noisy` at `e5986b8a`. It lists what remains in `U(a)` and `U(b)` as of current merged evidence, with explicit citations. It does not re-prove or re-audit the cited results. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

## 1. Definitions (imported)

- `U(a)` is the set of truths in `C_506(L)` that lie in no home class of the reduced family `F_min` (list-completeness open set, part (a)). [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3]
- `U(b) = U(b)(n, delta)` is the set of listed truths (`S in C_506 \ U(a)`) not resolved at family size `k`, read count `n` and confidence `delta` by the sufficient conditions of Theorem LO-F(3) / Proposition LO-CP (contest open set, part (b)). Resolution depends on `n` and `(n_2, delta)`. [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4; [length-ordered-tournament-506.md](length-ordered-tournament-506.md) Theorem LO-F]
- Family/constant context (imported, not re-derived here): merged fast family `k = 46` (46 merged at `9b85b6e`), reduced family `F_min` has `k = 39`; `C >= 18 x 2^4140 + 1` when `SHORT` is present; `R(k) = 4.02/ln 2 + 42 + 6 log2 k`. [imported: [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §§1.1, 1.3, 2.3]

## 2. What remains in `U(a)` (imported from current merged evidence)

The regime-by-regime equalities below are imported from [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3 (audited PASS with repairs R-V2-1..R-V2-10, R-MV2R-1, R-MV2-1; see [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)). "Listed" / "open" here means listed / not listed by the named home classes in that map; no truth is known on which the whole family fails.

| Regime | Status of `U(a)` | What remains / named witnesses (all imported) |
| --- | --- | --- |
| `L < 400` | empty | `SHORT` on `h < K4`, `G*` on `h >= K4`. [imported: v2 map §3.1] |
| `R4` (`h >= K4`) | empty | `G*`. [imported: v2 map §3.1] |
| `h = L`, `L >= 400` | **nonempty** (proved member family) | `U(a) ∩ R0 = P_L \ (H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c})`. Absorptions used: `BRA_Q ∩ P_L`, `BALC_Q ∩ {h=L}`, class (A)`∩{h=L}`, sepgen class lie in `H_NP0` (per v2 map §3.2). Proved open member family: `SPREAD2` / Proposition SPREAD (prime `L > 4^9`, spread equal defects, gaps `>= klog(L)`); also open in judgement: spread near-constant words with fewer than `d_FM(L)` defects in every `klog(L)`-window, COP near powers with isolated defects, odd-length near squares with spread differences. Two-run words and `S_GP` are listed (Propositions TR, GP-LM in v2 map). [imported: v2 map §3.2, §2.2] |
| `L < h < 2L` (band), `L >= 400` | **open (no explicit member on record)** | `U(a) ∩ band = {S in C_506 : L < h < 2L, dmin(S) < tau_W(L)} \ (H_NP(L,16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm)`. Absorptions: `H_SR,H_LM,H_XR,H_XR',H_RR,H_LW∩band,W_R1,W_band`, class (A), `BALC_1`, `D1` (per v2 map §3.3). No explicit band truth at `L >= 400` outside every row is on record (v2 map states this as judgement). [imported: v2 map §3.3] |
| `2L <= h < K`, `L >= 400` | **nonempty by named witnesses (membership numerical in cited notes)** | `U(a) ∩ {2L <= h < K} = {S in C_506 : 2L <= h < K, dmin(S) < min(tau_LW(L,h), tier(L))} \ (H_RMs ∪ H_RMm)`. Named witnesses (all `L=1000` in cited notes): `SHADOW` (shadowed medium match / (R3M),(R1)), `SAMECTX` ((R1)), `BAL` ((L*), (R4), no absent letter), `TWO` ((L*), (R4), every letter used by run word), `O2` mosaic ((KR),(R1), `dmin=81 < tau_LW=223`), `HIGH-P` (high-period, (R1) at threshold `p_R(1000)=249`; open in `F_min`, listed by `+` instances). `O1/MED/MED3/DOM/DOM2/DOM4/M1-M3/X1-X4/RUN/LWSEP examples` listed by named branches. [imported: v2 map §3.4; [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md); [periodic-run-counts-506.md](periodic-run-counts-506.md); [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md); [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md)] |
| `R3` (`K <= h < K4`), `L >= 400` | **open (no named open witness on record)** | `U(a) ∩ R3 = (R3 ∩ C_506) \ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm)`, contained in `Res400 ∪ {truths needing Q > 19}`. The large-`Q` tail can be shrunk by taking larger fixed `Q7` (costs one unit) but no fixed `Q7` removes it. No named open witness in `R3` on record (v2 map judgement). [imported: v2 map §3.5; [x7-q3-506.md](x7-q3-506.md)] |

Balanced/high-period named-witness context (imported, no closure): [bal-highp-506.md](bal-highp-506.md), [bal-meter-506.md](bal-meter-506.md), [two-meter-506.md](two-meter-506.md), [bal-two-meters-506.md](bal-two-meters-506.md), and [highp-contest-residual-506.md](highp-contest-residual-506.md) record meter/contest analysis for `BAL`/`TWO`/`HIGH-P` witnesses; they do not remove `BAL`, `TWO`, or `HIGH-P` from `U(a) ∩ {2L <= h < K}` in `F_min` and do not claim milestone 2 closure.

## 3. What remains in `U(b)` (imported from current merged evidence)

`U(b)` is nontrivial only above the cheap-phase size threshold and is not excluded. [imported: v2 map §4]

- **Cheap phase settled (imported):** every listed truth with `|S| <= L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)` is resolved by the cheap phase alone (LO-CP / Theorem LO-F(3)(d)); at `|S|=L` this is `L <= L_cp(C,k)`. At the family constant this is `|S| <= 2^4137.857` (`k=39`) / `2^4137.831` (`k=46`); at `C_LO(k)` it is `8.58 x 10^12` (`k=39`) / `9.95 x 10^12` (`k=46`). [imported: v2 map §4; [length-ordered-tournament-506.md](length-ordered-tournament-506.md)]
- **Residual location (imported):** a listed truth is in `U(b)` only if `|S| > L_cp(C,k)` and one of the two residual families below holds. No member of either residual family is known beyond the fixed sizes settled by the cheap phase; the residual is obstruction-shaped, not a constructed family. [imported: v2 map §4; [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)]

### 3.1 Family I — `B = L` log-close rivals (imported)

For `S in P_L`, `|S|=L`, `n >= C N*(L,L,delta)`, membership in the `B=L` residual implies: `L > L_cp(C,k)`; `S` not `tau_*(L)`-separated; some length-`L` non-rotation rival `g` is not SEP* (`beta^ > 0.405`, hence `beta(g,S) > 0.40`); and LO-F guards `4^L (L+1) > n`, no `B'>L` with `n >= C N*(B',L,delta)`. For every such rival, `d(g,S) < d_log(L) := ln(L/0.40)/1.255` and both words have a nonzero shift with self-distance `< tau_*(L)`. [imported: [bl-contest-residual-506.md](bl-contest-residual-506.md) Proposition (B=L residual boundary); [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) Lemma S; v2 map §4]

Recent exact refinement (imported, no closure): [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md) packages the two closest alignments of a non-SEP* `B=L` pair into a near-period orbit constraint (`D_g(delta) <= e_(1)+e_(2) < tau_*(L)`, subadditivity/Lipschitz along the orbit). It does not exhibit or exclude a Family I member.

### 3.2 Family II — `B > L` near-twin residual (imported)

For a near-twin `g` of truth `S` in the residual class (R1)-(R3), Theorem R gives necessary conditions: `g0 = gcd(|S|,|g|) < sqrt(L/5.5 x 10^8)` and both quotients `> sqrt(5.5 x 10^8 L)` (so `g0=1` whenever `L < 2.2 x 10^9`); first differing level `k(S,g) <= g0`; wide separating set (`N = L-k+1 > L(1-2 x 10^-9)`) and huge spread (`beta(f_*) > 2.09 x 10^7`, more precisely `> 2.1 x 10^7 g0^2 (1-2 x 10^-9)-1`) with all menu scores failing; all but at most `g0` distinct `L`-windows carry nonzero `D`; low short-range complexity when `k>=2`. [imported: [near-twin-residual-506.md](near-twin-residual-506.md) Theorem R; [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md) Theorem 5; v2 map §4; [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)]

Balanced/high-period contest context (imported, no closure): [highp-contest-residual-506.md](highp-contest-residual-506.md) and related review/audit files analyze contest-side high-period/balanced cases; they do not claim the near-twin residual is empty.

## 4. Conservative conclusion

- `U(a)` is nonempty as currently stated (proved witness family at `h=L`; named long-range witnesses with numerical membership in cited notes). [imported: v2 map §§3.2, 3.4, 3.6]
- `U(b)` is not excluded and lies beyond the cheap-phase threshold; it is an obstruction-shaped residual, not a constructed counterexample. [imported: v2 map §4; contest-residuals-beyond-506.md]
- Therefore milestone 2 is not claimed closed by this note or by the cited merged evidence. Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`. [imported: v2 map §5]

## 5. Evidence / verifier

This note adds no new mathematical claim. The mechanical verifier [verify_506_m2_uab_status.py](verify_506_m2_uab_status.py) checks that cited files exist, key cited identifiers/section anchors appear, and key status phrases used here occur in the cited source notes. It does not check the mathematics.

Run:

```bash
python3 -I docs/research/verify_506_m2_uab_status.py
python3 scripts/check-research-docs.py
```

## 6. Recommended next packet

Bookkeeping only: keep this status note synchronized when a merged note changes `U(a)`/`U(b)` boundaries or retires/adds a witness; do not promote any residual obstruction to a closure claim without a proof.

## References

- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)
- [m2-gap-map-506.md](m2-gap-map-506.md)
- [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md)
- [periodic-run-counts-506.md](periodic-run-counts-506.md)
- [long-genome-marker-proposer-506.md](long-genome-marker-proposer-506.md)
- [long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md)
- [x7-q3-506.md](x7-q3-506.md)
- [bal-highp-506.md](bal-highp-506.md)
- [bal-meter-506.md](bal-meter-506.md)
- [two-meter-506.md](two-meter-506.md)
- [bal-two-meters-506.md](bal-two-meters-506.md)
- [highp-contest-residual-506.md](highp-contest-residual-506.md)
