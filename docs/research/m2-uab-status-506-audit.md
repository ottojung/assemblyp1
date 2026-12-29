# Audit: M2 U(a)/U(b) status snapshot (#506)

Audit target: `a4eb705d1abadd1d6bdf2d9b5bd99be1c0c1de0a` (`research/506-s51-m2-uab-status-20261229`, "Add M2 U(a)/U(b) status snapshot for #506").
Audited files: [m2-uab-status-506.md](m2-uab-status-506.md), [verify_506_m2_uab_status.py](verify_506_m2_uab_status.py).
Audit branch: `research/506-s51-m2-uab-status-audit-20261229` (based on the target commit).
Scope lock (rechecked): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) milestone 2 only, exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)` for `n >= 1`.

## Checklist

| Check | Result | Evidence |
| --- | --- | --- |
| Target commit / branch setup | PASS | `git fetch origin research/506-s51-m2-uab-status-20261229` fetched `a4eb705...`; audit branch created from `FETCH_HEAD`. |
| Claimed files present | PASS | Commit adds only `docs/research/m2-uab-status-506.md` and `docs/research/verify_506_m2_uab_status.py`. |
| Verifier run | PASS | `python3 -I docs/research/verify_506_m2_uab_status.py` -> `OK: 65 checks passed`. |
| Verifier mutation mode | PASS | `python3 -I docs/research/verify_506_m2_uab_status.py --mutate` -> `FAIL: 1 checks failed / 65 total` (expected `Proposition SPREAD` mutation), exit 1. |
| Research-doc integrity | PASS | `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`. |
| Cited local files/identifiers exist | PASS | Verifier confirms all 22 cited local files exist; key identifiers/labels found in cited sources (`U(a)`, `U(b)`, `Proposition SPREAD`, `Theorem M2-C`, `F_min`, `R(k)`, `Family I/II`, `Theorem R`, `L_cp(C,k)`, `B=L residual boundary`, `Lemma S`, `d_log(L)`, `tau_*(L)`, `Theorem LO-F`, `D_g(delta)`, `Lipschitz`). |
| Scope lock epsilon=1/20 | PASS | Note states "exactly `epsilon = 1/20`" throughout and cites the scope lock; no other noise rate is proposed. |
| No label changes / closure claims | PASS | Note states "no new theorem, no closure claim, no label change", "milestone 2 is not claimed closed by this note or by the cited merged evidence", "Theorem M2-C remains conditional on `S notin U(a) ∪ U(b)(n, delta)`"; recommended next packet is bookkeeping only. |
| U(a)/U(b) definitions match v2 map | PASS | `U(a)` = truths in `C_506(L)` in no home class of reduced family `F_min` (v2 §3); `U(b)=U(b)(n,delta)` = listed truths not resolved by LO-F(3)/LO-CP sufficient conditions (v2 §4, LO-F). Conservative. |
| Family/constant context | PASS (minor traceability note) | `k=46` merged at `9b85b6e`, `F_min` `k=39`, `R(k)=4.02/ln 2 + 42 + 6 log2 k`, `C >= 18 x 2^4140 + 1` match v2 map lines 32/89/175/297. The `SHORT` qualifier is conservative. Numeric cheap-phase values `2^4137.857` (`k=39`) and `2^4137.831` (`k=46`) match formula/log2 check; `9.95 x 10^12` at `C_LO(46)=8.05 x 10^14` matches. `8.58 x 10^12` at `C_LO(39)` is arithmetically consistent with the stated formula but `C_LO(39)` is not numerically stated in the cited v2/LO-F notes (R-001). |
| Regime table matches v2 map conservatively | PASS | `L<400`/`R4` empty, `h=L,L>=400` nonempty (SPREAD2/Proposition SPREAD), band open/no explicit member, `2L<=h<K` named witnesses (`SHADOW,SAMECTX,BAL,TWO,O2,HIGH-P`) with cited details (`O2` `dmin=81 < tau_LW=223`; `HIGH-P` `p_R(1000)=249`, open in `F_min`, listed by `+` instances), `R3` open/no named witness. All match v2 map §§3.1-3.5. |
| Family I/II residual claims match cited notes | PASS | Family I matches bl-contest-residual/contest-residuals-beyond (log-close/log-near-periodic, `beta^>0.405`, `beta(g,S)>0.40`, `d_log(L)=ln(L/0.40)/1.255`, LO-F guards). Family II matches near-twin-residual/contest-residuals-beyond (gcd/quotient bounds, `k(S,g)<=g0`, `N=L-k+1 > L(1-2x10^-9)`, `beta(f_*)` bound, all-but-`g0` windows). Both described as obstruction-shaped/necessary conditions, no constructed member claimed. |
| Balanced/high-period context | PASS | Cites bal-highp/bal-meter/two-meter/bal-two-meters/highp-contest-residual and states they do not remove `BAL/TWO/HIGH-P` from `U(a)` in `F_min` and do not claim milestone 2 closure; consistent with note titles/roles. |
| No overclaim / epistemic hygiene | PASS | Note labels claims as imported, separates "proved member family" / "named witnesses (membership numerical in cited notes)" / "open in judgement" / "obstruction-shaped, not a constructed family". No general lower bound or milestone completion claimed. |

## Repairs

- **R-001 (minor, traceability):** Section 1 gives `L_cp` at `C_LO(k)` as `8.58 x 10^12` (`k=39`) / `9.95 x 10^12` (`k=46)`. The `k=46` value is directly supported by `C_LO(46)=8.05 x 10^14` (v2 map line 600) and the stated formula; the `k=39` value is arithmetically consistent but `C_LO(39)` is not numerically stated in the cited v2/LO-F notes. Either cite the source of `C_LO(39)` or mark this pair as formula-derived.
- **R-002 (minor, formatting):** Section 2, `h=L` row has a stray code-span backtick in `` class (A)`∩{h=L}` `` (renders oddly). Meaning is unchanged and matches v2 map §3.2.

No mathematical repair required.

## Verdict

**PASS with repairs (R-001, R-002 minor).**

The status snapshot is conservative, scope-locked to milestone 2 / `epsilon=1/20`, and contains no new theorem, no closure claim, and no label change. Cited files/identifiers exist; the mechanical verifier passes and its mutation mode fails as expected; `check-research-docs.py` passes. Status claims match the cited merged notes conservatively.

## Ledger

- Question: Is `docs/research/m2-uab-status-506.md` (commit `a4eb705d1abadd1d6bdf2d9b5bd99be1c0c1de0a`) a conservative, scope-locked status snapshot of what remains in `U(a)`/`U(b)` as of current merged evidence?
- Result: Yes, with two minor non-mathematical repair notes (R-001 traceability for `C_LO(39)` numeric, R-002 formatting).
- Epistemic class: audit of bookkeeping/status claims against cited merged notes; no new mathematical claim.
- Assumptions: Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); milestone 2 only; `epsilon=1/20`; audited note is a snapshot, not a proof.
- Evidence: `python3 -I docs/research/verify_506_m2_uab_status.py` (OK 65), `--mutate` (expected FAIL 1/65), `python3 scripts/check-research-docs.py` (pass); manual cross-check of regime/witness/residual claims against `list-completeness-map-v2-506.md`, `contest-residuals-beyond-506.md`, `bl-contest-residual-506.md`, `near-twin-residual-506.md`, `bl-logclose-orbit-506.md`, `length-ordered-tournament-506.md`.
- Failed approaches: none (audit packet).
- Recommended next packet: bookkeeping only; apply R-001/R-002 if the status note is touched again; keep snapshot synchronized when merged notes change `U(a)`/`U(b)` boundaries.
- Branch/commit: `research/506-s51-m2-uab-status-audit-20261229` / (this commit).
