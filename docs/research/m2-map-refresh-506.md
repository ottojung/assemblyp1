# M2 U(a)/U(b) map refresh (bookkeeping only, #506, exactly `epsilon = 1/20`)

Status: **conservative bookkeeping refresh; no new theorem, no closure claim, no label change.** Session 51, 2026-12-29, branch `research/506-s51-m2-map-refresh-20261229`, based on `origin/optimal-noisy` at `a3a6caa9`. This note records which notes merged after the [m2-uab-status-506.md](m2-uab-status-506.md) base (`e5986b8a`, merge 730) affect U(a)/U(b) bookkeeping/text only (default: no label changes). It does not re-prove or re-audit cited results. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only).

## 1. Newly merged notes considered (session 51, post-U(a)/U(b)-status base)

The following merged notes are after the m2-uab-status base `e5986b8a` (merges 731, 732, 734–736; merge 733 is the status note itself). Audits are cited where present.

| Merge | Note | U(a)/U(b) bookkeeping effect | Label change? |
| --- | --- | --- | --- |
| 731 (`e438f8b5`) | [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md) ([audit](bl-neartwin-g02-obstruction-506-audit.md)) | Family II (`B>L`, `g0>=2`) narrowing only: general A-count projection lemma and sharp narrowing for the g0=2 two-block family; minimal counterexample candidate shape isolated; no general g0>=2 obstruction proved. No U(a) change; no U(b) boundary/resolution change. | No (default). |
| 732 (`1d8ff153`) | [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md) ([audit](bl-neartwin-g02-chicontract-506-audit.md)) | Family II evidence only: explicit finite-case constant-factor lower bounds on `D_B(q_S,q_g)/D_B(p_S,p_g)` for g0=2 two-block family; no large-`L`/large-`B` constant-factor proof; no closure claim. No U(a)/U(b) boundary change. | No (default). |
| 734 (`77edfda8`) | [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md) ([audit](bl-balanced-33-l72-search-506-audit.md)) | B=L balanced-residual search evidence only (`(3,3)`, `L=72`, `D=4/5/6` target); no non-`SEP*` witness found in searched range; no nonexistence/closure claim. No U(a)/U(b) boundary change. | No (default). |
| 735 (`4ca55000`) | [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md) ([audit](bl-balanced-23-l60-search-506-audit.md)) | B=L balanced-residual search evidence only (`(2,3)`, `L=60`, `D=4/D=5` target); no `(2,3)` candidate / no non-`SEP*` witness in range; no nonexistence/closure claim. No U(a)/U(b) boundary change. | No (default). |
| 736 (`a3a6caa9`) | [bl-neartwin-g02-ratio-scan-506.md](bl-neartwin-g02-ratio-scan-506.md) ([audit](bl-neartwin-g02-ratio-scan-506-audit.md)) | Family II evidence only: ratio scan for `D_B(q_S,q_g)/D_B(p_S,p_g)` on explicit larger-`L` g0=2 two-block members; no large-`L` theorem; no closure claim. No U(a)/U(b) boundary change. | No (default). |

Conservative conclusion: none of the listed notes mechanically force a U(a)/U(b) label change in [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) or [m2-uab-status-506.md](m2-uab-status-506.md). They add narrowing/evidence around existing residual families (Family II g0=2 near-twin; B=L balanced non-`SEP*` search space), not a resolved boundary.

## 2. Exact remaining open items (unchanged, imported)

The remaining open items are exactly as recorded in [m2-uab-status-506.md](m2-uab-status-506.md) §2–§3 and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §§3–4. This refresh does not add or remove an item.

### U(a) (list completeness, part a)
- `L < 400`: empty (`SHORT` on `h < K4`, `G*` on `h >= K4`). [imported: v2 map §3.1]
- `R4` (`h >= K4`): empty (`G*`). [imported: v2 map §3.1]
- `h = L`, `L >= 400`: **nonempty** (proved member family). Open set is `P_L \ (H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c})`; proved open member family `SPREAD2` / Proposition SPREAD; other judgement-level open families as in v2 map §3.2. [imported: v2 map §3.2]
- `L < h < 2L` (band), `L >= 400`: **open (no explicit member on record)**. `U(a) ∩ band = {S in C_506 : L < h < 2L, dmin(S) < tau_W(L)} \ (H_NP(L,16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm)`. [imported: v2 map §3.3]
- `2L <= h < K`, `L >= 400`: **nonempty by named witnesses (membership numerical in cited notes)**. `U(a) ∩ {2L <= h < K} = {S in C_506 : 2L <= h < K, dmin(S) < min(tau_LW(L,h), tier(L))} \ (H_RMs ∪ H_RMm)`. Named witnesses: `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (`HIGH-P` open in `F_min`, listed by `+` instances). [imported: v2 map §3.4]
- `R3` (`K <= h < K4`), `L >= 400`: **open (no named open witness on record)**. `U(a) ∩ R3 = (R3 ∩ C_506) \ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm) ⊆ Res400 ∪ {truths needing Q > 19}`. [imported: v2 map §3.5]

### U(b) (contest/listed-truth resolution, part b)
- Cheap phase settled for `|S| <= L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)` (Theorem LO-F(3)(d) / LO-CP). [imported: v2 map §4; length-ordered-tournament-506.md]
- Residual is obstruction-shaped (no constructed member beyond cheap-phase sizes). [imported: v2 map §4; contest-residuals-beyond-506.md]
- Family I (`B=L` log-close rivals): `L > L_cp(C,k)`, not `tau_*(L)`-separated, some non-rotation rival `g` not SEP* (`beta^ > 0.405`, `beta(g,S) > 0.40`), menu/LO-F guards fail, `d(g,S) < d_log(L)`, and a near-period orbit constraint for the two closest alignments. [imported: bl-contest-residual-506.md; bl-logclose-orbit-506.md; tournament-bl-logsep-506.md]
- Family II (`B>L` near-twin): Theorem R necessary conditions (gcd/quotient bounds, first differing level, wide separating set, huge spread `beta(f_*) > 2.09 x 10^7`, all menu scores failing, low short-range complexity when `k>=2`). [imported: near-twin-residual-506.md; uniform-near-twin-contest-506.md; contest-residuals-beyond-506.md]

The five notes in §1 add evidence/narrowing inside Family II (g0=2) and balanced B=L search space; they do not close Family I, Family II, or any U(a) item.

## 3. Conservative conclusion

- No U(a)/U(b) label change is forced by the newly merged notes listed here.
- `U(a)` remains nonempty as currently stated; `U(b)` remains an obstruction-shaped residual beyond the cheap-phase threshold.
- Milestone 2 is not claimed closed. Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`. [imported: v2 map §5; m2-uab-status-506.md]

## 4. Evidence / verifier

Mechanical only (no mathematics checked). The verifier [verify_506_m2_map_refresh.py](verify_506_m2_map_refresh.py) checks that cited files exist and key quoted identifiers/status phrases appear.

```bash
python3 -I docs/research/verify_506_m2_map_refresh.py
python3 scripts/check-research-docs.py
```

## References

- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [m2-uab-status-506.md](m2-uab-status-506.md)
- [m2-gap-map-506.md](m2-gap-map-506.md)
- [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [bl-neartwin-g02-obstruction-506.md](bl-neartwin-g02-obstruction-506.md)
- [bl-neartwin-g02-obstruction-506-audit.md](bl-neartwin-g02-obstruction-506-audit.md)
- [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md)
- [bl-neartwin-g02-chicontract-506-audit.md](bl-neartwin-g02-chicontract-506-audit.md)
- [bl-balanced-33-l72-search-506.md](bl-balanced-33-l72-search-506.md)
- [bl-balanced-33-l72-search-506-audit.md](bl-balanced-33-l72-search-506-audit.md)
- [bl-balanced-23-l60-search-506.md](bl-balanced-23-l60-search-506.md)
- [bl-balanced-23-l60-search-506-audit.md](bl-balanced-23-l60-search-506-audit.md)
- [bl-neartwin-g02-ratio-scan-506.md](bl-neartwin-g02-ratio-scan-506.md)
- [bl-neartwin-g02-ratio-scan-506-audit.md](bl-neartwin-g02-ratio-scan-506-audit.md)
