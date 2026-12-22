# Independent review of q60: the `B = L` sample-size capstone, and the `u - 3` localization of the `6 <= u` obstruction (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R-Q60-1..3** (documentation and verifier repairs
on this branch; no Lean statement was narrowed).

Reviewer: independent review packet for
`research/506-s50-leanq60-20261222` at `1e6b532b` (module and registration
`a1c60371`, note/verifier/E43 `7a8b746d`, merge `4a1849e0`), on branch
`research/506-s50-leanq60chk-20261222`, based on `origin/optimal-noisy`
(merged `a873b406`).  Exactly `epsilon = 1/20`; no other noise rate is
considered.  No milestone completion, `(GUARD)`, Theorem SG/SP or general
lower bound is claimed.

Scope under review (only these; q41-q59 are reviewed and merged, and were
not re-reviewed except where q60 reads them):

- [`AssemblyP1/Noisy5BLGuardCapstone.lean`](../../AssemblyP1/Noisy5BLGuardCapstone.lean) (new module)
- its import and registration in [`AssemblyP1.lean`](../../AssemblyP1.lean)
- [`lean-506-guard-q60-506.md`](lean-506-guard-q60-506.md)
- [`verify_506_guard_q60.py`](verify_506_guard_q60.py)
- the E43 entry of [`m2-gap-map-506.md`](m2-gap-map-506.md)

What I did independently: cloned the repository, merged `origin/optimal-noisy`
(already an ancestor of the packet tip), copied the `.lake` prefix from
`/home/lubko/ap1-506/check` (build and config; `packages` symlinked
read-only), rebuilt `Noisy5BLGuardCapstone` and the root `AssemblyP1`,
reran `#print axioms` for both new theorems and for the registration, read
every new statement and the source statements it consumes, checked the
localization steps against the sources including `#print` of the proof
terms, reran all verifiers, and ran 26 further mutations in
[`verify_506_guard_q60_review.py`](verify_506_guard_q60_review.py).

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. New module(s) and registrations; statements intended; axioms | **PASS** |
| 2. `e43_guardSampleSize_general` is the capstone at `B = L` with the exact total `C` | **PASS** |
| 3. Localization of the `6 <= u` obstruction to the `(V)`/`(UM)` stage at `u - 3` | **PASS with repairs R-Q60-1** |
| 4. What is proved vs not; `B > L` not proved; E43 stays OPEN | **PASS** |
| 5. Hypotheses; width and overflow | **PASS** |
| 6. Note, gap map and verifier; 10+ further mutations | **PASS with repairs R-Q60-2, R-Q60-3** |
| 7. Failed-approach record | **PASS** |
| 8. Root build | **PASS** |

## 1. The new module and its registrations

The packet adds one 95-line module, `AssemblyP1/Noisy5BLGuardCapstone.lean`,
with one import, two theorems and no definition; it is imported once at
`AssemblyP1.lean:90` and registered once at `AssemblyP1.lean:2510`.

Each endpoint's statement is the intended one:

- `e43_guardSampleSize_general`: the general-`delta` capstone at the explicit
  sample size (Section 2 below).
- `vumFits_at_u34_of_gateSmall_any`: `AssemblyP1/Noisy5BLGuardRAM23.lean`'s
  `vumFits_at_u34_of_gateSmall` with its `6 <= u` binder removed, i.e.
  `gateSmall L (u + 34) n = true` and `2 <= L` give
  `VumFits n L (u + 34) r g` for every `u`.  It is a diagnostic, not part of
  the runtime chain, and it is not registered.

Rebuild and axioms (this worktree, `LEAN_NUM_THREADS=1`, `LAKE_JOBS=1`,
foreground, memory checked before each invocation):

- `lake build AssemblyP1.Noisy5BLGuardCapstone`: **Build completed
  successfully (9440 jobs)**.  Two invocations were killed by the session
  backend (`SIGKILL`); the `oom_kill` counter of the cgroup stayed at 29
  throughout, so these were not out-of-memory kills, and Lake resumed.
- A probe importing the module with `#print axioms` for
  `e43_guardSampleSize_general` and `vumFits_at_u34_of_gateSmall_any`:
  both report exactly `[propext, Classical.choice, Quot.sound]`.
- `lake build AssemblyP1` (the root, with the registration): **Build
  completed successfully (10107 jobs)**; the registration line prints only
  `[propext, Classical.choice, Quot.sound]`.

The job counts match the note (9440 and 10107).  **Verdict: PASS.**

## 2. `e43_guardSampleSize_general`

**Is it exactly the capstone at the explicit `B = L` sample size?**  Yes.
Its proof is the single application

```
e43_global_runsW_all_general hL2 le_rfl hδ0 hδ8
  (feasible5_sampleSize hL2 hδ0 (le_of_lt hδ8)) hn g rr
```

so `le_rfl` unifies `B` with `L`, and the `Feasible5 B L N δ` argument
unifies `N` with `sampleSize L δ`.  The conclusion is the capstone's
conclusion verbatim: the same `guardState n L u` with
`u = Nat.ceil (Real.log (1 / δ) / Real.log 2) + 2`, the same correct-output
`psiOK` expression built from
`gateFacts_of_feasible_sample_general ... .hn0`, and the same total
`K <= 803843 * (n * L + 1)`.  The constant `803843` is the total of
`e43_global_runsW_all_layout` (`AssemblyP1/Noisy5BLGuardLayout.lean:118`),
and `2^205` is the chain's sample-size exponent
(`e43_global_runsW_all_general`).  No `Feasible5`, `L <= B` or `6 <= u`
binder appears.

**Does it assume what it claims?**  No.  What is left is `2 <= L`,
`0 < delta`, `delta < 1/8` and the design choice
`n >= 2^205 sampleSize L delta`.  The strict `delta < 1/8` is what yields
`u >= 6` (`3 < log2(1/delta)`), and it is not removable for this theorem:
at `delta = 1/8`, `u = 5` and the chain is not proved below `6 <= u`
(Section 3).  The theorem is not vacuous: for example `L = 2`,
`delta = 1/4`, `n = 2^205 * sampleSize 2 (1/4)` satisfies the hypotheses.
The sample-size choice remains an algorithm-design hypothesis, as the note
says.  **Verdict: PASS.**

## 3. The localization of the `6 <= u` obstruction

Each step of Section 2 of the note was checked against the sources:

1. `AssemblyP1/Noisy5BLGuardRAM11.lean` `umSmallStage_runs` (line 472)
   takes `hu : 6 <= u`, sets `hu3 : 3 <= u - 3 := by omega`, and calls
   `vumPre_runs` and `vumLoop_runs` at exponent `u - 3` (with
   `hfits' : VumFits n L (u - 3) r g := VumFits_mono (by omega) hfits`).
2. `AssemblyP1/Noisy5BLGuardRAM2.lean` `vumPre_runs` (line 1865) and
   `vumLoop_runs` (line 1695), and the `vumBody_inv` lemmas they use
   (`vumBody_inv`, line 1647), take `hu : 3 <= u`.  The `(UM)` test at
   exponent `u - 3` is the `UMsmall` test at `u` by
   `umOK_sub_three`/`umConjOK_sub_three` (`AssemblyP1/Noisy5BLGuardRAM11.lean`),
   both proved with `hu : 3 <= u`.
3. Exponent arithmetic: `u = 3, 4, 5` gives `u - 3 = 0, 1, 2`, and
   `3 <= u - 3` fails exactly there.  A grep over the guard modules finds
   `u - 3` only in `Noisy5BLGuardRAM11.lean` (plus the exponent-splitting
   helpers in `Noisy5BLGuardQ4`/`Q6`), so no other stage lowers the
   exponent.
4. Width is not the obstruction: `VumFits_mono` gives `VumFits n L (u - 3)`
   from `VumFits n L u`, so only the operational `Runs` derivation is
   missing below exponent `3`.
5. `AssemblyP1/Noisy5BLGuardRAM23.lean` `vumFits_at_u34_of_gateSmall`
   takes `6 <= u`, but the inequality its proof needs is `34 <= u + 34`,
   which holds for every `u`; the new `vumFits_at_u34_of_gateSmall_any`
   proves exactly that.  The old proof term happens to mention `hu` (the
   `omega` auxiliary `_proof_1_1` has type `6 <= u -> not 34 <= u + 34 ->
   False`), so "inert" is a mathematical statement about the fact, not a
   syntactic one about the old term.
6. `AssemblyP1/Noisy5BLGuardRAM19.lean` `afterQ_runs`: the note originally
   said it "never uses" `hu`.  That is not what the proof term shows
   (R-Q60-1): `#print afterQ_runs` passes `hu` to
   `afterQ_runs._proof_1_1` and `._proof_1_5`, whose types end in
   `... -> not 3 <= u -> False`, i.e. `hu` is used only to derive `3 <= u`
   for `qCode_runs`/`afterVum_runs`.  So the binder is wider than needed,
   not unused.

The conclusion is unaffected by R-Q60-1: for `u = 3, 4, 5` we still have
`3 <= u`, so only the `u - 3` stage breaks.  I verified the "one place"
thesis as "no other lowered-exponent stage exists", not as a full
binder-elimination proof across the chain: I did not try to replace every
`6 <= u` by `3 <= u`, so I can confirm the named obstruction but not that
every other binder can be dropped.  **Verdict: PASS with repairs R-Q60-1.**

## 4. What is proved vs not

Both claimed endpoints build and their axioms are the three standard ones.
`B > L` feasible-`N` existence is not proved: the only `B > L` results are
lower bounds (`AssemblyP1/Noisy5AdjacentLower.lean` `feasible5_lower`,
`Nstar5_lower`), and the note and ledger say so.  E43 is still labelled
`OPEN` in the gap map.  No endpoint is claimed that does not build, and no
milestone completion is claimed.  **Verdict: PASS.**

## 5. Hypotheses; width and overflow

**Hypotheses.**  Each hypothesis of `e43_guardSampleSize_general` is used:
`hL2` by `feasible5_sampleSize` and the layout, `hδ0` by the logarithms,
`hδ8` (strict) by `u >= 6`, and `hn` is the sample-size choice.  None is
vacuous (Section 2).  No hypothesis is stronger than the capstone needs
except in the direction the note already records (the chain's `6 <= u`).

**Width and overflow.**  The machine width is `width n L = 16 * W n L` with
`W n L = wordBits n L = log2 (n L + L + 2) + 8 >= 35`, and
`Pw n L = 2 ^ (W n L)`.

- Memory addresses at the constructed layout: the largest is the top of
  the genome region, `gbW n L u + L <= Pw n L ^ 5 < 2 ^ (width n L)`
  (`AssemblyP1/Noisy5BLGuardRAM30.lean` `gbW_lt_width`,
  `gbW_add_le_pw5`); the `(BND)` table needs `bndBaseW + 2 * GB L <= Pw^4`,
  the `(Q)` and genome-copy tables `<= Pw^2`.
- The setup value `B2 = 2 * 56 ^ (L - 1)` satisfies `B2 <= Pw n L ^ 3`
  (`AssemblyP1/Noisy5BLGuardCost.lean:785`).
- The largest arithmetic intermediate is the `(V)` denominator product
  guarded by `VumFits.hd5`: for `x <= Pw n L ^ 6`,
  `x * x * (5 * n) <= Pw n L ^ 14 < 2 ^ (width n L)`
  (`AssemblyP1/Noisy5BLGuardRAM2.lean:462-467`), and `hRHSv` is at most
  `Pw n L ^ 12` (same file, line 432).  Since `width = 16 W`,
  the largest exponent `14` leaves at least `2 W >= 70` bits of headroom
  below the machine word, and every other bound leaves more.

**Verdict: PASS.**

## 6. Note, gap map and verifier

**Verifier rerun.**  Before any repair: `python3 docs/research/verify_506_guard_q60.py`
prints `OK: 51 checks, 24 mutations rejected`;
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 1567 gap-map checks passed`; `python3 scripts/check-research-docs.py`
prints `research documentation integrity checks passed`.

**Pins by parsed statement.**  The module's declarations are parsed from
the comment-stripped source and compared as exact normalized statements,
with a set-equality completeness check and a duplicate-name check; the
source statements `feasible5_sampleSize`, `e43_global_runsW_all_general`
and the `sampleSize` definition are pinned exactly; the registration is a
line-anchored regex; the E43 entry is parsed into fields.  This is
statement pinning, not name or substring matching, for the Lean side.

**Mutations.**  The 24 built-in mutations are real (I re-ran them).  I wrote
26 further mutations in
[`verify_506_guard_q60_review.py`](verify_506_guard_q60_review.py),
including statement-level ones: output register, cost shape, `2^206`,
exponent `+3`, dropped `delta` bound, `n`/`L` swapped in `guardState`,
read-family arity, genome length, proof no longer using `le_rfl`, an
appended duplicate theorem, `Feasible5` at `B = L + 1`, `N` replaced by `n`,
`2^205 * N < n`, `sampleSize` constant, a duplicated import, a trailing
space in the registration, `LABEL: PROVED`, a shortened `AUDIT-STATUS`, a
duplicated `STATUS`, `u - 2`, a renamed stage, a renamed ledger heading and
more.  Initially 25 of 26 were rejected; two gaps were found:

- **R-Q60-2** The ledger heading check was a substring check: renaming
  `## Ledger` to `## Ledger notes` survived.  Repaired: the heading must be
  an exact `^## Ledger$` line.
- **R-Q60-3** The declaration-completeness check missed `instance`,
  `structure`, `class`, `inductive`, `abbrev` and `example` (all appended
  `instance ...` survived).  Repaired: those keywords are now rejected in
  the module.

After the repairs the review script prints `OK` (26/26 rejected), and the
packet verifier's own suite is now `OK: 52 checks, 26 mutations rejected`.
The E43 entry has exactly one `AUDIT`, one `AUDIT-STATUS`, one `NOTE` and
one `STATUS` line; the q60 review's pair replaced the q59 pair (no
duplicates), the `NOTE`/`STATUS` are the q60 note's, and the label is still
`OPEN`.  **Verdict: PASS with repairs R-Q60-2, R-Q60-3.**

## 7. Failed-approach record

The note records that extending the chain below `6 <= u` by dropping inert
binders was not attempted, because each theorem on the path would have to be
re-proved and the `u - 3 < 3` stage needs the `(V)`/`(UM)` development redone
at exponents `0, 1, 2`.  That is accurate, with the one correction R-Q60-1
(`afterQ_runs` is not unused).  It also records three backend `SIGKILL`s with
no increase of `oom_kill`; my own run reproduced that pattern (two kills, no
`oom_kill` increase), so the record is consistent with the evidence, and no
approach was abandoned for a mathematical reason.  **Verdict: PASS.**

## 8. Root build

`lake build AssemblyP1` was run single-threaded and in the foreground after
checking free memory, against the copied prefix with `packages` symlinked:
**Build completed successfully (10107 jobs)**.  No out-of-memory kill
(`oom_kill` stayed at 29).  The root build therefore succeeds here.  It is
also clean to merge into `origin/optimal-noisy`: `git merge-tree
--write-tree origin/optimal-noisy HEAD` exits 0.

**Verdict: PASS.**

## Repairs

- **R-Q60-1** (documentation) `lean-506-guard-q60-506.md` Section 2: the
  bullet on `afterQ_runs` said it "never uses" `hu : 6 <= u`.  It now says
  that `hu` is used only to derive `3 <= u` (via the `omega` auxiliaries
  `afterQ_runs._proof_1_1`/`._proof_1_5`), so the binder is wider than
  needed, not unused; the lead sentence was adjusted from "inert" to
  "weaker than they look".  The trivial line number `473` was corrected to
  `472`.
- **R-Q60-2** (verifier) `verify_506_guard_q60.py`: the `## Ledger`
  heading is checked as an exact line, and a mutation renaming it was
  added.
- **R-Q60-3** (verifier) `verify_506_guard_q60.py`: the module
  completeness check now also rejects `instance`, `structure`, `class`,
  `inductive`, `abbrev` and `example`, and a mutation appending an
  `instance` was added.

The `AUDIT`/`AUDIT-STATUS` pair of the E43 entry is this review's; the q60
note's `NOTE`/`STATUS` are kept.  No Lean statement was changed or
narrowed.

## Overall

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q60-1..3, E43 stays OPEN**
