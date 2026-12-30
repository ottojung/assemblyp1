# M2 U(a)/U(b) refresh 2 (bookkeeping only, #506, exactly `epsilon = 1/20`)

Status: **conservative bookkeeping refresh; no new theorem, no closure claim, no label change.** Session 51, 2026-12-30, branch `research/506-s51-m2-uab-refresh2-20261229`, based on `origin/optimal-noisy` at `46e53b4b`. This note summarizes current `U(a)`/`U(b)` status after recent merged balanced/near-twin notes merged after the [m2-map-refresh-506.md](m2-map-refresh-506.md) base (`a3a6caa9`, merge 736). It does not re-prove or re-audit cited results. Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 only: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`).

## 1. Base and scope

- Previous U(a)/U(b) status snapshot: [m2-uab-status-506.md](m2-uab-status-506.md) (base `e5986b8a`, merge 730). [imported]
- Previous map refresh: [m2-map-refresh-506.md](m2-map-refresh-506.md) (base `a3a6caa9`, merge 736), covering merges 731–736 and recording no U(a)/U(b) label change. [imported]
- This refresh considers balanced/near-twin notes merged after `a3a6caa9` up to `46e53b4b` (merges 737–748, excluding the map-refresh bookkeeping merge 740). It is bookkeeping only (default: no label changes).

## 2. Newly merged balanced/near-twin notes considered (post-map-refresh)

| Merge | Note | U(a)/U(b) bookkeeping effect | Label change? |
| --- | --- | --- | --- |
| 737 (`150b7a45`) | [bl-balanced-23-witness-l72-506.md](bl-balanced-23-witness-l72-506.md) ([repair audit](bl-balanced-23-witness-l72-repair-506-audit.md)) | `B=L` balanced `(2,3)` explicit transposition witnesses at `L=72,80,96` in feasible `D=4/D=5` structure; no non-`SEP*` witness in searched range. Family I search-space evidence only; no nonexistence/closure claim. | No (default). |
| 738 (`34c4b9b0`) | [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md) ([audit](bl-balanced-24-l200-search-506-audit.md)) | `B=L` balanced `(2,4)` first Phi-uncertified range (`L>=196`) targeted search; no non-`SEP*` witness found in searched range. Family I search-space evidence only. | No (default). |
| 739 (`37cc55ff`) | [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md) ([audit](bl-balanced-24-family-506-audit.md)) | `B=L` balanced `(2,4)` Phi boundary / ideal 4k-pattern threshold / `S_m`-transposition obstruction for a natural family; no witness. Family I narrowing/evidence only. | No (default). |
| 741/743 (`bf51b554`, `90dff001`) | [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md) ([audit](bl-balanced-24-l200-construct-506-audit.md), [audit2](bl-balanced-24-l200-construct-506-audit2.md)) | Explicit realizable balanced `(2,4)` `D`-constraint family at `L>=196` plus bounded non-`SEP*` search; no non-`SEP*` witness in bounded search. Family I evidence only; no closure claim. | No (default). |
| 742 (`2858443e`) | [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md) ([audit](bl-balanced-33-l80-search-506-audit.md)) | `B=L` balanced `(3,3)` targeted `L=80` search; no non-`SEP*` witness in searched range. Family I search-space evidence only. | No (default). |
| 744 (`4e702878`) | [bl-balanced-33-family-506.md](bl-balanced-33-family-506.md) ([audit](bl-balanced-33-family-506-audit.md)) | Explicit parametric balanced `(3,3)` block-base family / obstruction at `L>=72`; no witness in this family. Family I narrowing/evidence only. | No (default). |
| 745 (`9f88cb84`) | [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md) ([audit](bl-neartwin-g02-fourier-506-audit.md)) | `B>L` near-twin `g0=2` two-block family Fourier/eigenbasis lower bound attempt; same `L^2/B^4` scaling as A-count bound, no constant-factor ratio bound in `B`, no closure claim. Family II evidence only. | No (default). |
| 746 (`4f163903`) | [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md) ([audit2](bl-balanced-23-d4-direct-506-audit2.md)) | `B=L` balanced `(2,3)` direct `D=4` `(1,1,4)` structural search at `L=60` and sampled `L=72`; no `(2,3)` candidate / no non-`SEP*` witness in range. Family I search-space evidence only. | No (default). |
| 747 (`570eb846`) | [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md) ([audit](bl-balanced-24-family2-506-audit.md)) | Second explicit balanced `(2,4)` block-base boundary-swap family at `L>=196`, with finite-checked profile formula and family-specific obstruction; no witness. Family I evidence only. | No (default). |
| 748 (`46e53b4b`) | [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md) ([audit](bl-neartwin-g02-channel2-506-audit.md)) | `B>L` near-twin `g0=2` two-block family second channel-aware (Fourier/L2 spectral) bound; count-projection obstruction recorded; no closure claim. Family II evidence only. | No (default). |

Conservative reading: all listed notes are balanced-residual (`B=L`, Family I) search/family/obstruction evidence or near-twin (`B>L`, Family II, `g0=2`) evidence/narrowing. None constructs a non-`SEP*` residual witness, none proves nonexistence/closure, and none changes a U(a) regime label or a U(b) boundary/resolution condition.

## 3. Current U(a) status (unchanged, imported)

The regime-by-regime U(a) status remains exactly as recorded in [m2-uab-status-506.md](m2-uab-status-506.md) §2 and [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3. No note in §2 changes any row.

| Regime | Status of `U(a)` | What remains (imported) |
| --- | --- | --- |
| `L < 400` | empty | `SHORT` on `h < K4`, `G*` on `h >= K4`. [imported: v2 map §3.1] |
| `R4` (`h >= K4`) | empty | `G*`. [imported: v2 map §3.1] |
| `h = L`, `L >= 400` | **nonempty** (proved member family) | `U(a) ∩ R0 = P_L \ (H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c})`. Proved open member family: `SPREAD2` / Proposition SPREAD; other judgement-level open families remain as in v2 map §3.2. [imported: v2 map §3.2] |
| `L < h < 2L` (band), `L >= 400` | **open (no explicit member on record)** | `U(a) ∩ band = {S in C_506 : L < h < 2L, dmin(S) < tau_W(L)} \ (H_NP(L,16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm)`. No explicit band truth at `L >= 400` outside every row is on record. [imported: v2 map §3.3] |
| `2L <= h < K`, `L >= 400` | **nonempty by named witnesses (membership numerical in cited notes)** | `U(a) ∩ {2L <= h < K} = {S in C_506 : 2L <= h < K, dmin(S) < min(tau_LW(L,h), tier(L))} \ (H_RMs ∪ H_RMm)`. Named witnesses: `SHADOW`, `SAMECTX`, `BAL`, `TWO`, `O2`, `HIGH-P` (`HIGH-P` open in `F_min`, listed by `+` instances). [imported: v2 map §3.4] |
| `R3` (`K <= h < K4`), `L >= 400` | **open (no named open witness on record)** | `U(a) ∩ R3 = (R3 ∩ C_506) \ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm) ⊆ Res400 ∪ {truths needing Q > 19}`. [imported: v2 map §3.5] |

## 4. Current U(b) status (unchanged, imported)

`U(b)` is the contest open set for listed truths (depends on `n` and `(n_2, delta)`). No note in §2 changes a U(b) boundary or resolution condition.

- **Cheap phase settled (imported):** every listed truth with `|S| <= L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)` is resolved by the cheap phase alone (Theorem LO-F(3)(d) / LO-CP). [imported: v2 map §4; [length-ordered-tournament-506.md](length-ordered-tournament-506.md)]
- **Residual location (imported):** a listed truth is in `U(b)` only if `|S| > L_cp(C,k)` and Family I or Family II holds. No member of either residual family is known beyond the fixed sizes settled by the cheap phase; the residual is obstruction-shaped, not a constructed family. [imported: v2 map §4; [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)]
- **Family I (`B=L` log-close rivals, imported):** `L > L_cp(C,k)`, not `tau_*(L)`-separated, some non-rotation rival `g` not SEP* (`beta^ > 0.405`, `beta(g,S) > 0.40`), menu/LO-F guards fail, `d(g,S) < d_log(L)`, and a near-period orbit constraint for the two closest alignments. [imported: [bl-contest-residual-506.md](bl-contest-residual-506.md); [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md); [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)]
- **Family II (`B>L` near-twin, imported):** Theorem R necessary conditions (gcd/quotient bounds, first differing level, wide separating set, huge spread `beta(f_*) > 2.09 x 10^7`, all menu scores failing, low short-range complexity when `k>=2`). [imported: [near-twin-residual-506.md](near-twin-residual-506.md); [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)]

The balanced notes in §2 add Family I search/family/obstruction evidence (including explicit $(2,3),(2,4),(3,3)$ families/searches with no non-`SEP*` witness found in the stated ranges). The near-twin g0=2 Fourier/channel notes add Family II evidence (explicit lower-bound/scaling/obstruction calculations; no constant-factor or closure result). Neither family is closed by these notes.

## 5. Conservative conclusion

- No U(a)/U(b) label change is forced by the newly merged balanced/near-twin notes listed here.
- `U(a)` remains nonempty as currently stated; `U(b)` remains an obstruction-shaped residual beyond the cheap-phase threshold.
- Milestone 2 is not claimed closed. Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`. [imported: v2 map §5; m2-uab-status-506.md]

## 6. Evidence / verifier

Mechanical only (no mathematics checked). The verifier [verify_506_m2_uab_refresh2.py](verify_506_m2_uab_refresh2.py) checks that cited files exist and key quoted identifiers/status phrases appear.

```bash
python3 -I docs/research/verify_506_m2_uab_refresh2.py
python3 scripts/check-research-docs.py
```

## References

- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
- [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md)
- [m2-uab-status-506.md](m2-uab-status-506.md)
- [m2-map-refresh-506.md](m2-map-refresh-506.md)
- [m2-gap-map-506.md](m2-gap-map-506.md)
- [length-ordered-tournament-506.md](length-ordered-tournament-506.md)
- [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md)
- [bl-contest-residual-506.md](bl-contest-residual-506.md)
- [near-twin-residual-506.md](near-twin-residual-506.md)
- [uniform-near-twin-contest-506.md](uniform-near-twin-contest-506.md)
- [bl-logclose-orbit-506.md](bl-logclose-orbit-506.md)
- [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md)
- [bl-balanced-23-witness-l72-506.md](bl-balanced-23-witness-l72-506.md)
- [bl-balanced-23-witness-l72-repair-506-audit.md](bl-balanced-23-witness-l72-repair-506-audit.md)
- [bl-balanced-24-l200-search-506.md](bl-balanced-24-l200-search-506.md)
- [bl-balanced-24-l200-search-506-audit.md](bl-balanced-24-l200-search-506-audit.md)
- [bl-balanced-24-family-506.md](bl-balanced-24-family-506.md)
- [bl-balanced-24-family-506-audit.md](bl-balanced-24-family-506-audit.md)
- [bl-balanced-24-l200-construct-506.md](bl-balanced-24-l200-construct-506.md)
- [bl-balanced-24-l200-construct-506-audit.md](bl-balanced-24-l200-construct-506-audit.md)
- [bl-balanced-24-l200-construct-506-audit2.md](bl-balanced-24-l200-construct-506-audit2.md)
- [bl-balanced-33-l80-search-506.md](bl-balanced-33-l80-search-506.md)
- [bl-balanced-33-l80-search-506-audit.md](bl-balanced-33-l80-search-506-audit.md)
- [bl-balanced-33-family-506.md](bl-balanced-33-family-506.md)
- [bl-balanced-33-family-506-audit.md](bl-balanced-33-family-506-audit.md)
- [bl-neartwin-g02-fourier-506.md](bl-neartwin-g02-fourier-506.md)
- [bl-neartwin-g02-fourier-506-audit.md](bl-neartwin-g02-fourier-506-audit.md)
- [bl-balanced-23-d4-direct-506.md](bl-balanced-23-d4-direct-506.md)
- [bl-balanced-23-d4-direct-506-audit2.md](bl-balanced-23-d4-direct-506-audit2.md)
- [bl-balanced-24-family2-506.md](bl-balanced-24-family2-506.md)
- [bl-balanced-24-family2-506-audit.md](bl-balanced-24-family2-506-audit.md)
- [bl-neartwin-g02-channel2-506.md](bl-neartwin-g02-channel2-506.md)
- [bl-neartwin-g02-channel2-506-audit.md](bl-neartwin-g02-channel2-506-audit.md)
