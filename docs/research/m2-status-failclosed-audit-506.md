# Independent audit: M2 fail-closed status note (#506, exactly `epsilon = 1/20`)

Status: **independent audit note; no new theorem; no M2 closure claim.** Session 51, 2026-12-31, branch `audit/506-s51-m2-status-failclosed-20261231`, based on `origin/optimal-noisy` at `6950bc2d8` (`origin/optimal-noisy` tip at audit time; later than the requested base `3fc2ac915a`). Audited packet: commit `1ce0a28cc7b3bff05d1fdabbf3e744d9cc0ee8ff` (`origin/research/506-m2-status-failclosed-20261231`, message `hygiene: M2 fail-closed status (#506 M2)`). This audit does not merge, does not change labels, and does not claim milestone 2 closure.

## 0. Scope lock

The audited note is within the #506 milestone-2 scope lock: exactly `epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`. It makes no other-noise-rate, fixed-L-extension, known-length-only, heterogeneous-read-length, practical-engineering, exact-leading-constant, or unrelated-auxiliary claim. It does not claim a general lower bound or milestone completion. [checked against [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)]

## 1. Packet contents and commit hygiene

Packet adds exactly two files:
- `docs/research/m2-status-failclosed-506.md`
- `docs/research/verify_506_m2_status_failclosed.py`

Commit metadata checked: author `Otto Jung <otto.jung@vauplace.com>`, committer `Otto Jung <otto.jung@vauplace.com>`, GPG signature present and valid (`U`, key `1BEDDF96D7B1BA2B`), co-author trailer `Co-authored-by: Iceman Free (OpenCode) <noreply@opencode.ai>`. The commit is based on `6950bc2d8` (`origin/optimal-noisy`) and is an ancestor-descendant of that base as expected.

## 2. Verifier run

Executed the packet verifier against the packet files on a clean `origin/optimal-noisy` worktree:

```bash
python3 -I docs/research/verify_506_m2_status_failclosed.py
# OK: 101 checks passed
python3 -I docs/research/verify_506_m2_status_failclosed.py --mutate
# FAIL: 2 checks failed / 101 total (expected mutation failure)
```

The verifier is mechanical (presence/marker/file checks only) and states that limitation explicitly; this matches its behavior. It does not check mathematical correctness.

## 3. U(a) cross-check against merged evidence

Compared the note's U(a) rows against [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3/§3.6 (audited; review [list-completeness-map-v2-506-review.md](list-completeness-map-v2-506-review.md)).

| Note claim | Source check | Result |
| --- | --- | --- |
| `L < 400` empty; `R4` empty | v2 §3.1: `U(a) ∩ {L < 400} = ∅` (`SHORT` on `h < K4`, `G*` on `h >= K4`) and `U(a) ∩ R4 = ∅` (`G*`) | match |
| `h=L, L>=400` nonempty by proved witness family; formula `U(a) ∩ R0 = P_L \ (H_NP0 ∪ H_FM ∪ H_V ∪ H_ACAG^bal ∪ A_dag ∪ H_R1 ∪ {k* <= 15} ∪ E_16 ∪ E_9 ∪ Fold ∪ {a^{L-1} c})` | v2 §3.2 gives same formula and same absorptions (`BRA_Q ∩ P_L`, `BALC_Q ∩ {h=L}`, class (A)`∩{h=L}`, sepgen class lie in `H_NP0`); names `SPREAD2` / Proposition SPREAD (prime `L>4^9`, spread equal defects, gaps `>= klog(L)`) as open/proved | match |
| band `L < h < 2L` open, no explicit member on record; formula `U(a) ∩ band = {S in C_506 : L < h < 2L, dmin(S) < tau_W(L)} \ (H_NP(L,16) ∪ H_MR ∪ H_GEM ∪ BALC_{2..6} ∪ H_gamma3 ∪ H_RMs ∪ H_RMm)` | v2 §3.3 gives same formula and states "No explicit band truth at `L >= 400` outside every row is on record [judgement]" | match |
| `2L <= h < K` nonempty by named numerical witnesses; formula with `min(tau_LW(L,h), tier(L))` minus `H_RMs ∪ H_RMm`; witnesses SHADOW/SAMECTX/BAL/TWO/O2/HIGH-P | v2 §3.4 gives same formula and same witness rows/statuses (`SHADOW` (R3M,R1), `SAMECTX` (R1), `BAL` (L*,R4), `TWO` (L*,R4), `O2` (KR,R1, `dmin=81 < tau_LW=223`), `HIGH-P` (R1 at `p_R(1000)=249`, open in `F_min`, listed by `+` instances)); membership numerical in cited notes | match |
| `R3` open, no named open witness on record; formula `(R3 ∩ C_506) \ (H7^{<=19} ∪ arms ∪ H_LAP ∪ H_LW ∪ H_RMs ∪ H_RMm) ⊆ Res400 ∪ {truths needing Q > 19}` | v2 §3.5 gives same formula and states "No named open witness in `R3` is on record" | match |
| summary nonempty/open/empty split | v2 §3.6: nonempty at `h=L` (proved) and at `2L <= h < K` (numerical membership); whether nonempty in band and in `R3` not known [judgement] | match |

## 4. U(b) cross-check against merged evidence

Compared the note's U(b) claims against [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §4, [contest-residuals-beyond-506.md](contest-residuals-beyond-506.md), [bl-contest-residual-506.md](bl-contest-residual-506.md), and [near-twin-residual-506.md](near-twin-residual-506.md).

| Note claim | Source check | Result |
| --- | --- | --- |
| cheap phase settles every listed truth with `|S| <= L_cp(C,k)`; `L_cp(C,k) := (1 - 10^-6)(1 - 1/C) * C / R(k)` | contest-residuals-beyond §1 / v2 §4 / bl-contest-residual §2.1 give same threshold/formula | match |
| `U(b)` nontrivial only above cheap-phase threshold; obstruction-shaped, not constructed | v2 §4 and contest-residuals-beyond §§2-3 state residual is obstruction-shaped; no member known beyond fixed sizes settled by cheap phase | match |
| Family I (`B=L` log-close rivals): `S in P_L`, `|S|=L > L_cp(C,k)`, not `tau_*(L)`-separated, some non-rotation rival not SEP* (`beta^ > 0.405`, hence `beta(g,S) > 0.40`), LO-F guards `4^L (L+1) > n`, no `B'>L` with `n >= C N*(B',L,delta)`; every such rival has `d(g,S) < d_log(L) := ln(L/0.40)/1.255` and both words have a nonzero shift with self-distance `< tau_*(L)` | bl-contest-residual Proposition (a)-(d) / contest-residuals-beyond §2.1 give the same conjunction and Lemma S consequences | match |
| Family II (`B>L` near-twin residual): Theorem R necessary conditions (tiny gcd, quotients, first difference `k(S,g) <= g0`, wide separating set `N = L-k+1 > L(1-2 x 10^-9)`, huge spread with every menu score failing, all but at most `g0` distinct `L`-windows carry nonzero `D`, low short-range complexity when `k>=2`) | near-twin-residual Theorem R / contest-residuals-beyond §2.2 give these conditions | match (minor omission noted below) |

Minor fidelity note (non-blocking, conservative): the packet summarizes Family II spread as `beta(f_*) > 2.09 x 10^7` but omits Theorem R's `g0^2` factor (`beta(f_*) > 2.1 x 10^7 g0^2 (1 - 2 x 10^-9) - 1`, hence `>= 2.09 x 10^7`). This is weaker than the source (an understatement of the obstruction), not an overclaim, and the source is cited.

## 5. No-closure / overclaim check

The note explicitly states: "fail-closed bookkeeping snapshot; no new theorem, no closure claim, no label change"; "No entry below is a closure claim."; "This note adds no new mathematical claim."; "milestone 2 is not claimed closed by this note or by the cited merged evidence."; and "Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`." It does not assert U(a)/U(b) empty except where source proofs/citations support emptiness (`L < 400`, `R4`). It does not promote numerical witnesses to closure. No scope-lock violation or closure/overclaim found.

## 6. Evidence boundary note

The packet's "Current merged evidence boundary" lists post-refresh2 notes present at `6950bc2d8` and labels them evidence/obstruction/witness/certificate bookkeeping notes that do not claim closure. The cited files exist on the base and sampled status lines are non-closure (e.g. m2-uab-status / m2-uab-refresh2 / bl-balanced-logclose-contest-residual / bl-balanced-neartwin-contest-residual / bl-balanced-highp-meter). This audit did not re-audit those downstream notes' mathematics; it checked the packet's use of them as non-closing evidence.

## 7. Verdict

**PASS (audit).** The packet is within #506 M2 scope, its verifier passes, its cited U(a)/U(b) open/closed/non-empty/not-excluded classifications match the cited merged evidence, and it makes no closure/overclaim. Minor non-blocking fidelity omission noted in §4 (Family II spread `g0^2` factor omitted in summary; conservative).

## 8. Evidence / commands

```bash
git log -1 --oneline 1ce0a28cc
git log -1 --format='author=%an <%ae>%ncommitter=%cn <%ce>%n%G? %GK' 1ce0a28cc
python3 -I docs/research/verify_506_m2_status_failclosed.py   # on packet files
python3 -I docs/research/verify_506_m2_status_failclosed.py --mutate
python3 -I docs/research/verify_506_m2_status_failclosed_audit.py
python3 scripts/check-research-docs.py
```
