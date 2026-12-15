# Cleanup of the author's full-read verifier (#506 milestone 2, gap-map leaf `O2`, exactly `epsilon = 1/20`)

Status: **research cleanup note.** Session 50, 2026-12-15, branch
`research/506-s50-r2fullclean-20261215`, based on `origin/optimal-noisy` at
`fea3fd86`. Cleaned: the companion verifier
[verify_506_r2_full.py](verify_506_r2_full.py) of
[r2-full-506.md](r2-full-506.md) and the companion-check paragraphs of
that note. Exactly `epsilon = 1/20` symmetric substitution throughout; no
other noise rate is considered. No Lean, no manuscript change, no
milestone completion. **`(SUP')` on `R2_open`, `(PSOUND)`, `X8'`, `O2` and
milestone 2 remain open.** No mathematical claim is changed: the edits
replace withdrawn arithmetic by the audited corrected arithmetic and make
the script check the note's displayed numbers.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`,
including preprocessing and output).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The author's verifier prints only corrected, audited values | **DONE.** Block A prints the corrected frontier `190/333/485`; Block D prints `n_win >= 1.1314e11` at `L = 400` and `n_win/N_ub >= 6.7500e6` at `L = 1000`. |
| 2 | The verifier exits nonzero on any mismatch with the note's displayed numbers | **DONE.** One aggregate check reads `r2-full-506.md` and fails if any computed displayed number is absent (tested negatively: changing `190` to `191` in a scratch copy gives exit code 1). |
| 3 | The note's text and the verifier agree exactly | **DONE.** Sec. 6 of the note describes the corrected checks; the withdrawn-value disclosure is removed because there is nothing left to disclose. |
| 4 | Check count | **UNCHANGED at 101**, so audit repair `R8` and the re-audit's count remain accurate. |
| 5 | Gap-map entry | **UNCHANGED.** Its quoted text did not change; `python3 docs/research/verify_506_m2_gap_map.py` prints `OK: 737 gap-map checks passed`. |

## 1. The residual, and what was changed

The re-audit [r2-full-reaudit-506.md](r2-full-reaudit-506.md) Sec. 3
recorded one residual: the author's verifier still contained the withdrawn
`(u-1) ln 2` frontier arithmetic in Block A and the pre-repair numerator in
Block D, and printed those values. This note resolves that residual.

The two executable uses of the withdrawn form were:

1. **Block A frontier.** The loop over `(3, 636), (4, 954), (5, 1272)`
   checked `n >= (u-1) ln 2 / (-ln(1-TV))`. The bracket arithmetic was
   correct on its own terms but was fed into the false `TV <= 1-A^n` step
   (audit `R1`). It is replaced by the corrected condition
   `n D_B >= Lambda_u`, `Lambda_u = -ln(2 sqrt(eps(1-eps)))`,
   `eps = 2^-u`: the script brackets `Lambda_u` by exact integer square
   root and rigorous fixed-point `ln` brackets, computes
   `U = -ln(1-TV)` and the least `n` with `n U >= Lambda_u`, and checks
   `(n-1) U < Lambda_u <= n U`. It prints
   `frontier: n >= 190 (u=3), 333 (u=4), 485 (u=5)`.
2. **Block D numerator.** `n_win = 4 ln 2 / KL_hi` is the pre-repair
   numerator (`2 (u-1) ln 2` at `u = 3`). It is replaced by
   `n_win = 2 Lambda_3 / KL_hi` (from `D_B <= KL/2` and
   `n D_B >= Lambda_u`). At `L = 400` the script now checks
   `1.1 x 10^11 <= n_win < 1.2 x 10^11` and
   `n_win / 880000 > 1.28 x 10^5`; at `L = 1000` it checks
   `n_win / (4 h^4 (h+3)) >= 6.7 x 10^6` with `h = 3000`.

Nothing else in either block was recomputed or weakened. The withdrawn
numbers `636/954/1272` are gone from the script entirely: the note does
not cite them, so there is no labelled "withdrawn" line to keep (the
withdrawals are documented in the audit and re-audit notes).

## 2. Further agreement tightenings (no count change)

* the two exact-window `KL` brackets are checked against the note's
  displayed brackets `(7.30, 7.31) x 10^-12` and
  `(1.2587, 1.2588) x 10^-25`;
* at `L = 400` the minimum nonzero shift mismatch of `v` is checked to be
  exactly `272` (the note's displayed value, instead of only `>= 14`); at
  `L = 1000` only `>= 14` is claimed and checked;
* the small-instance `H^2` bracket is checked to lie in
  `(0.197, 0.1971)` (the note's `~ 0.19706`), and the Block E check now
  also verifies `n_K > 10^27`, not only `n_K/N_ub > 4 x 10^11`;
* one aggregate check normalizes the note's whitespace and requires every
  number the script computes and the note displays to occur verbatim:
  `1197`, `49/22500`, `196/225`, `392/75`, `rank R = 2`,
  `9.8830... x 10^-13`, `n >= 190/333/485 (u = 3/4/5)` and
  `189/332/484 U < Lambda_u < 190/333/485 U`, `(7.30, 7.31) x 10^-12`,
  `1.2587 x 10^-25`, `272`, `98/675`, `0.4809`, `0.19706`, `0.10373`,
  `10^27`, `1.1 x 10^11`, `1.28 x 10^5`, `6.7 x 10^6`, `880000`,
  `9.73 x 10^17`.

The count stays `101` because the thirteen old frontier checks became seven
corrected ones (one `-ln(1-TV) > TV` check and two per `u`), Block D gained
five checks (two bracket display checks, corrected constants and the
`(Upoly)` value), and the one aggregate check makes the net change zero:
`-6 + 5 + 1 = 0`.

## 3. Verification

All commands were run from the repository root of this worktree.

* `python3 docs/research/verify_506_r2_full.py` --
  `all 101 exact checks passed` (about 20 s, standard library only).
* Negative test: with `n >= 190 (u = 3)` replaced by `n >= 191 (u = 3)` in
  a scratch copy of the note, the script exits with code `1` and
  `FAIL: the note displays every number this verifier computes; missing
  from the note: ['n >= 190 (u = 3)']`.
* `python3 docs/research/verify_506_r2_full_audit.py` --
  `all 70 exact checks passed` (unchanged script, still passes on the
  edited note).
* `python3 docs/research/verify_506_r2_full_reaudit.py` --
  `all 113 exact checks passed` (unchanged script, still passes on the
  edited note).
* `python3 docs/research/verify_506_m2_gap_map.py` --
  `OK: 737 gap-map checks passed`.
* `python3 scripts/check-research-docs.py` --
  `research documentation integrity checks passed`.
* Sorry/admit/axiom grep:
  `grep -rnE '^[[:space:]]*(axiom|sorry|admit)\b|:=[[:space:]]*(sorry|admit)\b|\bby[[:space:]]+(sorry|admit)\b|\bexact[[:space:]]+(sorry|admit)\b' AssemblyP1/ --include=*.lean`
  matches only prose inside comments (five lines); no `sorry`, `admit` or
  `axiom` occurs in code position. No Lean file is changed by this packet.

## 4. Open concerns

None found. The edited statements remain the audited ones
(`n D_B >= Lambda_u`; frontier `190/333/485`; exact-window constants
`>= 1.1 x 10^11`, `> 1.28 x 10^5`, `>= 6.7 x 10^6`). The historical audit
notes [r2-full-audit-506.md](r2-full-audit-506.md) and
[r2-full-reaudit-506.md](r2-full-reaudit-506.md) are left as written: their
statements about the verifier's printed values describe the tree at their
own commits; `R8`'s count `101` is still the current count.

## Ledger

**Question.** Can the last executable uses of the withdrawn `(u-1) ln 2`
necessary condition and of the pre-repair `n_win` numerator be removed from
the author's verifier [verify_506_r2_full.py](verify_506_r2_full.py), so that
it prints only the corrected audited values and exits nonzero on any
disagreement with the note's displayed numbers, without changing any
mathematical claim?

**Result.** Yes. Block A now brackets `Lambda_u` exactly and derives/prints
the corrected frontier `190/333/485`; Block D uses `2 Lambda_3 / KL_hi` and
checks `n_win >= 1.1 x 10^11`, `< 1.2 x 10^11`, suboptimality
`> 1.28 x 10^5` and the `L = 1000` forced constant `>= 6.7 x 10^6`. One
aggregate check reads the note and fails on any missing displayed number
(negatively tested). The check count is unchanged at `101`; the gap-map
entry is unchanged and its verifier prints `OK: 737 gap-map checks passed`.

**Epistemic class.** Engineering/documentation cleanup of a finite verifier;
the mathematical content is the audited content of
[r2-full-506.md](r2-full-506.md) and is not re-claimed here. The exact
computations are re-run; no new mathematical claim is made.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
the audited corrected statements of the note (`n D_B >= Lambda_u`,
Definition V/P, `(Upoly)` at its audited scope).

**Evidence.** The commands of Sec. 3: the author's verifier (101 checks), the
two unchanged audit checkers (70 and 113 checks), the gap-map verifier
(737 checks), `scripts/check-research-docs.py`, and the sorry/admit/axiom
grep.

**Failed approaches.** None: the change is mechanical. Keeping the old
arithmetic as a labelled "withdrawn" line was rejected because the note does
not cite the withdrawn values; keeping a different check count was rejected
because it would invalidate the audit's `R8` record.

**Recommended next packet.** As recorded by the re-audit: (a) a lower bound
on `D_B(S,T)` sharper than `TV^2/2` to improve the frontier; (b) a
general-`L` upper bound on the exact-window per-read `KL` to turn the
uniformity-in-`L` estimate into a theorem or refute it; or (c) the positive
`(SUP')`/`(PSOUND)` direction on `R2_open`.

**Branch and commit.** `research/506-s50-r2fullclean-20261215`, based on
`origin/optimal-noisy` at `fea3fd86`; see git log for the tip commit.
