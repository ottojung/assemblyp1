# Independent audit: sepgen-npow0-percmp-506 (commit 5c6a69bd4, #506 M2)

**Audit target.** `5c6a69bd4ff0e33cdd6ae143161428e98884f6df`
(`research/506-s51-sepgen-rsepg4-20261230` in
`/mnt/slow-drive/workspace/assemblyp1-session51-20261223/sepgen_rsepg4_506`),
audited by Iceman Free (OpenCode) on 2026-12-30 in an isolated worktree
(`research/506-s51-sepgen-rsepg4-audit-20261230`, based on
`origin/optimal-noisy`).

**Scope lock (re-read).** `docs/research/joint-input-linear-goal-506.md`:
exactly `epsilon = 1/20`, `B = L`, primitive circular singleton own-length
`L`-spectrum fibre, unknown `h = L`, common read length `L`. No other noise
rates, no `B > h`, no heterogeneous lengths, no milestone-2 closure.

**Packet claim (under audit).** Proof-hygiene packaging note
`docs/research/sepgen-npow0-percmp-506.md` plus
`docs/research/verify_506_sepgen_npow0_percmp.py`: for every `L>=31` and
`D>=tau_0(L)`, `p_cmp(L,D) <= p_cmp(L,tau_0(L)) <= 1/(1000*L)`, with `L<=30`
vacuous; cites the R-SEPG-4 chain (r4 binding certificate + r4close
global-maximum extension) as the proof source. No new theorem, no M2 closure.

## Checks performed

- Read commit `5c6a69bd4` (`git show --name-only --stat` and full diff).
- Re-read source statements on `origin/optimal-noisy`:
  `docs/research/sepgen-506.md` (§1/§4.3 constants and per-comparison bound),
  `docs/research/sepgen-r4-506.md` (binding case / vacuity / analytic tail),
  `docs/research/sepgen-r4close-506.md` (global-maximum extension),
  `docs/research/near-power-proposer-506.md` (Theorem NP0 / §5 alignment
  event uses `Pr[Bad_i] <= 1/(1000 L)`, `D(S,g) >= tau_0(L)`, `L>=31`),
  and audits `sepgen-r4-506-review.md`, `sepgen-r4close-506-audit.md`.
- Recomputed constants independently: `p0 = 1-((19/20)^2+3*(1/60)^2)=29/300`,
  `lambda=14/15`, `lambda^2=196/225`, `q1=p0+lambda^2=871/900`; `tau_0`
  formula matches sepgen-506.md/r4/r4close.
- Confirmed vacuity boundary: `tau_0(30)=24 > 2700/116` but
  `tau_0(31)=24 < 2883/120`, and averaging bound
  `min_{s!=0}D(S,s) <= 3L^2/(4(L-1))` matches the cited argument.
- Confirmed NPOW0 source need matches packaged statement:
  near-power-proposer-506.md line 197 states
  `Pr[Bad_i] <= 1/(1000 L)` for `L >= 31` at `D=tau_0` and invokes
  monotonicity/coupling for larger `D`; the packaging note correctly records
  the stronger proved global-maximum form and does not edit NPOW0.
- Ran packaged verifier in source worktree:
  `python3 -I docs/research/verify_506_sepgen_npow0_percmp.py` -> PASS
  (`worst p_cmp*L=0.000265327 at L=35`; exhaustive binding 31..50000;
  global max-at-D0 exhaustive D for 31..400 (56959 checks); Region-II
  `B(L)<=p_cmp(L,D0)` checked 31..50000; citations present).
- Packaged verifier originally had no `--mutate` mode (minor hygiene gap, fixed:
  added `--mutate` with exit 1 when all injected mutations are caught, exit 2
  on escape).
- Ran cited source verifiers on `origin/optimal-noisy`:
  `python3 -I docs/research/verify_506_sepgen_r4.py` -> PASS (150725 checks,
  worst `p_cmp*L=0.000266` at `L=35`, exhaustive 31..50000);
  `--mutate` -> 4/4 caught.
  `python3 -I docs/research/verify_506_sepgen_r4close.py` -> PASS
  (1830707 checks; max-at-D0 `L=31..2000`; `B<=p0` and binding `L<=50000`);
  `--mutate` -> 5/5 caught.
- Independent audit verifier:
  `python3 -I docs/research/verify_506_sepgen_npow0_percmp_audit.py --target-repo /mnt/slow-drive/workspace/assemblyp1-session51-20261223/sepgen_rsepg4_506`
  -> PASS (binding 31..50000 worst `p_cmp*L=0.000265945` at `L=35`;
  global max-at-D0 all D for 31..2000, 1726600 checks; Region-II
  `B(L)<=p_cmp(L,D0)` for 31..50000; citations present; packaged-note range
  mismatch recorded). `--mutate` -> 4/4 caught.
- Original audit state (pre-fix): mutate exited 0 and audit exited 0 while
  recording the range mismatch; the consistency check asserted the mismatch
  existed rather than failing on it.
- Post-fix recheck (this worktree): packaged verifier + audit verifier PASS;
  packaged `--mutate` 5/5 caught (exit 1); audit `--mutate` 5/5 caught
  (exit 1, includes range-mismatch mutation); `check-research-docs.py` PASS.
- `python3 scripts/check-research-docs.py` -> PASS.

## Finding R-SEPG-NPOW0-1 (minor, documentation mismatch) — RESOLVED

The packaging note originally stated "global-max certificate for sampled/exhaustive
ranges (`31<=L<=2000` all `D`, ...)" as a packaged-verifier claim, but the
packaged verifier's actual default all-`D` exhaustive check was `31<=L<=400`
(56959 checks), while `31..2000` all-`D` was performed by the cited
`verify_506_sepgen_r4close.py` (which passes). The mismatch did not affect the
mathematical bound, which is supported by the cited r4/r4close proof chain and
was rechecked by the cited r4close verifier and this audit's independent
31..2000 all-`D` check.

**Resolution:** the note now states the packaged verifier's compact all-`D`
range explicitly (`31<=L<=400`) and cites `verify_506_sepgen_r4close.py` for
the `31<=L<=2000` all-`D` certificate. The audit consistency check now fails if
the note overstates the packaged verifier range, and the audit mutate includes a
range-mismatch mutation (5/5 caught). Math unchanged.

## Verdict

**PASS (minor doc mismatch resolved).** The packaged constants, vacuity
boundary, per-comparison formula, and bound statement match the cited
sepgen/NPOW0 sources. The R-SEPG-4 proof chain cited by the note supports the
stated bound for the #506 `epsilon=1/20, B=L, h=L` scope, and the independent
recheck confirms the binding bound and global-max-at-D0 behavior on the stated
ranges. No M2 closure claim. No leaf/label change.

## Non-claims / scope

- No milestone-2 closure claim.
- No claim beyond `epsilon=1/20`, `B=L`, `h=L`, common read length `L`.
- No claim that true Chernoff `Ew` is monotone in `D` (global maximum is the
  proved statement, per r4close).
- The near-power note's "numerical beyond L=2000" wording remains stale
  relative to the cited closure chain; this audit does not edit it.
