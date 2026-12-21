# Review of q52: the scratch-cell store phase and setup (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq52-20261221` at `d646509b`** (based on `3141fb87`,
merged with `5cc61a48`; re-merged here with the current
`origin/optimal-noisy` `a8d890e8`) on
`research/506-s50-leanq52chk-20261221`.  It reviews
[Noisy5BLGuardRAM47.lean](../../AssemblyP1/Noisy5BLGuardRAM47.lean), its five
registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q52-506.md](lean-506-guard-q52-506.md), the verifier
[verify_506_guard_q52.py](verify_506_guard_q52.py) and the updated E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md).  q41-q51 are already reviewed and
merged (the q51 review was PASS with repairs R-Q51-1..4, merged as 395) and
are not re-reviewed here except where q52 depends on them.  Exactly
`epsilon = 1/20`; no other noise rate is considered.  No milestone completion,
`(GUARD)`, Theorem SG/SP or general lower bound is claimed.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. What is proved vs not | **PASS** |
| 3. Cost arithmetic | **PASS** |
| 4. Hypotheses | **PASS** (observations O1-O3, no repair) |
| 5. Width and overflow | **PASS** |
| 6. Note, gap map and verifier | **PASS with repairs** R-Q52-1, R-Q52-2, R-Q52-3 |
| 7. Failed-approach record | **PASS** (not independently verifiable, Section 7) |
| 8. Root build | **PASS** (built here, `10098` jobs) |

Repairs applied on this review branch:

* **R-Q52-1.** The E43 gap-map entry still cited the q51 review in `AUDIT` and
  carried its `AUDIT-STATUS`, while its `NOTE` and `STATUS` were already the
  q52 ones.  `AUDIT` now cites this review's Overall section and
  `AUDIT-STATUS` quotes its verdict; `NOTE` and `STATUS` are unchanged.
* **R-Q52-2.** `verify_506_guard_q52.py` did not pin the E43 `AUDIT` and
  `AUDIT-STATUS` lines: a mutation re-pointing `AUDIT` to another note, or
  weakening `AUDIT-STATUS` to `PASS`, survived.  Both lines are now pinned
  exactly, with two regression mutations.
* **R-Q52-3.** The verifier only required a heading starting `## 3.` in the
  note, so renaming Section 3 survived.  It now requires `## 3. E43`, with a
  regression mutation.
* **R-Q52-4.** The module docstring said "the `B2` cell `SBw n L + 6` ... is
  written later by `b2Code`".  `b2Code` writes the **low** cell
  `cellB2 = 2` (`b2Code_runs`: `memVal t 2 = 2 * 56 ^ (L - 1)`), and no bundle
  field uses `SBw n L + 6`.  The two docstrings of the module were corrected
  (comments only; no statement changed).
* **R-Q52-5.** The note's Section 1 listed `qBaseW` and `gBaseW` as fields of
  `LayoutW`; they are definitions.  The width fields are `hqbW` and `hgW`.
* **R-Q52-6.** The Ledger's "Epistemic class" still said "Not reviewed in this
  packet"; it now points to this review.

No Lean statement was found wrong, so none was narrowed.

## 1. The new module and registrations

Rebuilt in this session against the copied `/home/lubko/ap1-506/check`
prefix (which stops at `Noisy5BLGuardRAM21`): `Noisy5BLGuardRAM22`..`46` in
dependency order and then `Noisy5BLGuardRAM47` (10-11 s), in batches of at
most five modules, `LEAN_NUM_THREADS=1`, `LAKE_JOBS=1`, memory checked before
each build (12.7-12.9 GB available, no swap).  The five registered endpoints
are exactly the declarations the note lists, in the order
`cells_exec`, `cells_runs`, `prep_runs`, `scratch_runs`, `setup_runs`.
`#print axioms` was re-run twice: by loading the module (`lake env lean` on a
probe file) and through the root build (`AssemblyP1.lean:2436-2440`).

| endpoint | axioms |
|---|---|
| `cells_exec` | `[propext, Classical.choice, Quot.sound]` |
| `cells_runs` | `[propext, Classical.choice, Quot.sound]` |
| `prep_runs` | `[propext, Classical.choice, Quot.sound]` |
| `scratch_runs` | `[propext, Classical.choice, Quot.sound]` |
| `setup_runs` | `[propext, Classical.choice, Quot.sound]` |

Each statement was read against its purpose.  `setup_runs` concludes exactly
the `GuardIn20W0` instance that `e43_global_runsW`
([Noisy5BLGuardRAM45.lean](../../AssemblyP1/Noisy5BLGuardRAM45.lean):1062)
consumes, with `B2 = 2 * 56 ^ (L - 1)`, `rb = rbW`, `gb = gbW`, `cb = cbW`,
`gBase = gBaseW`, `qbase = qBaseW`, `bndBase = bndBaseW`, the same `g` and
`rr`.  `scratch_runs` writes exactly the fourteen cells of `offsets` and
frames the rest; it does not claim the two prepared cells.  `prep_runs` is
the two-instruction load of `u`.  `cells_exec`/`cells_runs` are the store
engine with an explicit `done` set.  No endpoint claims more than its proof
delivers.

**Verdict: PASS.**

## 2. What is proved vs not

The three packet targets:

1. **The scratch-cell store phase on `powCode_runs`: mostly done.**
   `setupCode = powCode; prepCode; flat specs` and `setup_runs` rebuilds
   `GuardIn20W0` from `GuardIn20Pre`.  The store phase covers fourteen of the
   sixteen pinned high cells; the `bndBase` cell `SBw n L + 8` and the `bT`
   cell `SBw n L + 11` remain prepared inputs of `GuardIn20Pre`.  The note's
   Section 0 says exactly this.
2. **Dropping `hCnt`/`hGMem` from the reduced bundle: not done.**
   `GuardIn20Pre` and `GuardIn20W0` still carry both.  The note says "Not
   done" and names the early passes (`zeroAll_reduced_runs`,
   `letterAcc_reduced_runs`, `guardIn20W_frame_of`, `e43_global_runsW`) that
   would need reproving; all four exist in `Noisy5BLGuardRAM45`.
3. **The `B2` word fit: not discharged.**  It stays a hypothesis of
   `e43_global_runsW`; `b2_fit_fails` and `b2_fit_fails_gated`
   (`Noisy5BLGuardRAM46`) show it can fail even under the gate, and
   `b2_lt_width` (`Noisy5BLGuardRAM15`) only covers `L <= 17`.

`hAcc`/`hQTab` are absent from `GuardIn20W0` (it extends `GuardInW0`, which
has neither field) and the note's STATUS says so.  E43 stays **OPEN**: no
theorem in this packet bounds the whole guard uniformly in `B`, and the `B2`
fit is exactly the gap that `b2_fit_fails_gated` shows cannot be closed in
general.  The note claims no milestone completion.

**Verdict: PASS.**

## 3. Cost arithmetic

Every count was recounted, by hand, by an independent Python parse of the
program bodies, and by kernel `decide` on the lengths:

* `valCode` lengths for the fourteen offsets are
  `1,10,3,3,3,2,1,2,2,3,4,1,1,1` (sum `37`); `addrCode` is `2` instructions and
  `flat` adds one store per specification, so
  `(flat specs).length = 14 * (2 + 1) + 37 = 79`, and
  `2 * 79 + 1 = 159` for `scratch_runs`.
* `prepCode` is `[.imm rK 1, .load rU rK]`, `2` instructions, cost
  `2 * 2 + 1 = 5`.
* `setup_runs`'s `Runs.seq` cost is
  `1 + (11 * Nat.log 2 (n * L + L + 2) + 36) + (1 + 5 + 159)`, which is
  `11 * Nat.log 2 (n * L + L + 2) + 202`; both halves of the nesting
  (`Runs.seq` adds `1 + j + k`) were checked against the statement.

Kernel-checked examples in this session: `(flat specs).length = 79`,
`offsets.length = 14`, `offsets.Nodup`, `(cellCode 0).length = 3`,
`(cellCode 1).length = 12`, `(cellCode 13).length = 6`.  The later
inherited cost figures in the STATUS quote (`b2Code` `6L+11`,
`letterAcc_reduced_runs` `16(nL)+136n+105`,
`qTabCode` `(16L+136)n+96GQ u+55`, `powCode` `11 log + 36`, `C = 803542`)
match the statements in `Noisy5BLGuardRAM41`, `45` and `46`.

**Verdict: PASS.**

## 4. Hypotheses

* `setup_runs` assumes exactly `GateFacts n L u`, `2 <= L` and
  `GuardIn20Pre`; nothing else.  `scratch_runs` assumes exactly `GateFacts`,
  `2 <= L` and a state satisfying `Src`.
* `Src` names the four source registers explicitly (`rN = 0`, `rL = 1`,
  `rU = 3`, `rSB = 16`) with their values, and `prep_runs` establishes it from
  the low input cells.  `GuardIn20Pre` names every prepared cell or region.
* **Observations, not repairs.**
  - **O1.** `cells_exec`/`cells_runs` carry `hbase1 : ∀ k ∈ specs.map
    Prod.fst, 1 ≠ base + k`, which is threaded through the induction but
    never consumed.  It is discharged in `scratch_runs` (`SBw >= 17`), so no
    endpoint is weakened.  Removing it would change the pinned statements
    for no gain.
  - **O2.** `prep_runs` takes the full `LayoutW` but uses only `huW` (and
    `one_lt_pow_width`); `LayoutW` is the ambient assumption of the whole
    development, so this is not a real strengthening.
  - **O3.** `GuardIn20Pre` is inhabited in principle but no formal witness is
    given.  All required addresses are pairwise distinct by the `LayoutW`
    disjointness fields (low cells `0,1,3,4` below `SBw`; `SBw + 8, SBw + 11`
    inside the scratch range; `[rb, rb + nL + L)`, `[gb, gb + L)`,
    `[gBase, gBase + L)` and `[cb, cb + 4)` disjoint by `hBndDisjR`,
    `hDisjG`, `hg_SB`, `hnL12_SB`), and every required value fits a word
    (`huW`, `hnW`, `hLW`, `hRbW`, `hGbW`, `hgW`, `hbndW`, `hbTW`, DNA values
    `< 4`, counts `<= L`), so a memory function can be defined piecewise.
    This is an informal argument; it is not kernel-checked.

**Verdict: PASS.**

## 5. Width and overflow

Under `LayoutW n L u` every intermediate of the store phase is bounded
before it is written, all below `2 ^ width n L`:

| intermediate | bound |
|---|---|
| address `SBw n L + k`, `k <= 16` | `SBw_add_lt_width` (`hPw2W`), largest at `k = 16` |
| `n * L`, `n * L + 4`, `n * L + 8`, `n * L + 16` | `hNLW`, `hnL4W`, `hnL8W`, `hqbW` |
| `6 * u`, `GQ u`, `9 * GQ u`, `qbase + 9 GQ u` | `hQw` (`six_u_lt`, `GQ_lt`, `nine_GQ_lt`) |
| `u + 2` | `hu2W` |
| `2 * L`, `gBase + 2 * L` | `hGw` (`two_L_lt`) |
| `gBaseW n L u` | `hgW` |
| `3481 * L`, `59 * L` | `h3481W`, `h59W` |
| `3136 * (n * L) = bDen n L` | `hbDenW` |
| `16 * (L - 1) = GB L` | `hGBW` |
| `17`, `1`, `0`, `L` | `hCbW`/`lt_pow_width`, `hLW` |

The largest **address** is `SBw n L + 16 < 2 ^ width n L`.  The largest
**value** written is at most `max (gBaseW n L u) (3481 * L) (bDen n L)` (every
other written value is dominated by one of them: `qBase <= gBase`,
`u + 2 <= GQ u <= gBase`, `GB <= 3481 L`, `59 L <= 3481 L`, `L <= 3481 L`),
and each of the three is `< 2 ^ width n L` by `hgW`, `h3481W`, `hbDenW`.
No intermediate can overflow.

**Verdict: PASS.**

## 6. Note, gap map and verifier

`python3 docs/research/verify_506_guard_q52.py` prints
`OK: 109 checks, 22 mutations rejected`; `python3
docs/research/verify_506_m2_gap_map.py` prints `OK`; `python3
scripts/check-research-docs.py` prints `research documentation integrity
checks passed`.

The q52 verifier really parses: it strips comments, normalises whitespace and
compares SHA-256 hashes of whole declarations (binders and type up to the
proof for theorems, the whole body for definitions), with a completeness
check over the declaration set and a duplicate-name check.  It is not a
substring match, and it is not name-only: changing a binder, hypothesis or
conclusion changes the hash.  I tried **18 further mutations** of my own
(statement-level ones included: `two_L_lt`'s conclusion weakened,
`haddrW` made non-strict, `hk32` widened, `GuardIn20Pre.hU` made to read
another cell, a `done` hypothesis weakened, `cellValue 3`, `valCode 5`,
`offsets`, the `36` in the setup cost, registration order, a registration
re-pointed at another theorem, a new unpinned declaration, a duplicate name,
the Section 3 heading, the note STATUS, the gap-map `AUDIT` and
`AUDIT-STATUS`).  Before the repairs 14 of 18 were rejected; after the
repairs **17 of 18**.  The single survivor is a cost figure in the note's
prose: the verifier pins the note's STATUS and a few markers, not all of its
prose.  That is a documented limitation, not a claim it makes.

The E43 entry now has exactly one `AUDIT` (this review, `§Overall`), one
`AUDIT-STATUS` (its verdict), one `NOTE` (the q52 note, Section 3) and one
`STATUS` (the note's STATUS, label still `OPEN`).

**Verdict: PASS with repairs R-Q52-1..3.**

## 7. Failed-approach record

The Ledger records (a) elaboration exhaustion from `execBlock (prepCode.take
i)` prefix states, (b) `bndBase` attempts that unfolded `SBw = Pw^2` and
burned `Nat.log` reduction steps, then heartbeat exhaustion in the register
frame chains, and (c) two harness kills of the first prefix rebuild.  These
are process claims that the repository cannot reproduce.  They are
consistent with the sources: the final `prep_runs` uses no prefix states;
`valCode 8` exists (14 instructions, using `rT`, `rY`, `rW`) but there is no
`val_bndBase` theorem and cell `8` is not in `offsets`; and a whole-chain
build in this session was also killed once (`SIGKILL`), after which
module-by-module builds succeeded.  Nothing in the sources contradicts the
record, but I cannot independently verify the claimed causes.

**Verdict: PASS** (not independently verifiable).

## 8. Root build

`lake build AssemblyP1` (single-threaded, foreground, memory checked before:
about 4 GB free, 13 GB available, no swap) completed with **`10098` jobs**
against the copied prefix, and its `#print axioms` lines confirm the five
`RAM47` axiom sets above.  The only warning is the pre-existing
unused-variable warning of `Noisy5BLGuardRAM43`; `Noisy5BLGuardRAM47` is
warning-free.  So the root build **is** possible here, and is stronger than
the packet note's "not attempted" expectation.

**Verdict: PASS.**

## Ledger

- **Question.** Are the q52 packet's store phase, its `hCnt`/`hGMem` status
  and its `B2` status as claimed, and are its module, registrations, costs,
  hypotheses, width bounds, note, gap-map entry and verifier sound?
- **Result.** The five registered endpoints build (root build included) and
  report only `[propext, Classical.choice, Quot.sound]`; the store phase
  covers fourteen of sixteen high cells and `setup_runs` reassembles
  `GuardIn20W0`; `hCnt`/`hGMem` are not dropped and the `B2` fit is not
  discharged; E43 stays OPEN.  Six documentation/verifier repairs, no Lean
  statement changed.
- **Epistemic class.** Independent review plus kernel-checked Lean (rebuilt
  here) and a re-run of the packet's finite verifier with extra mutations.
  The non-vacuity argument for `GuardIn20Pre` (O3) is informal.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock of
  [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
  copied build prefix from `/home/lubko/ap1-506/check`.
- **Evidence.** The rebuilt library, the axiom output, the two verifiers,
  `scripts/check-research-docs.py`, and 18 extra mutations.
- **Failed approaches.** A single whole-chain `lake build` was killed
  (`SIGKILL`) in this session; batches of at most five modules under
  `LAKE_JOBS=1` succeeded.
- **Recommended next packet.** Compute the `bndBase` cell with checkpointed
  register frames, add a `ceilLog2` loop for the `bT` cell, then try to drop
  `hCnt`/`hGMem` by reproving the early passes from a smaller bundle, and
  keep the `B2` fit restricted to `L <= 17`.
- **Branch and commit.**
  `research/506-s50-leanq52chk-20261221`, based on
  `origin/research/506-s50-leanq52-20261221` (`d646509b`) merged with
  `origin/optimal-noisy` (`a8d890e8`).

## Overall

The q52 packet is sound.  The store-phase engine, the preparation, the
fourteen concrete cells and the reassembly of `GuardIn20W0` are
kernel-checked; the cost arithmetic is exact (`79` instructions, `159` steps,
`11 log + 202` for the setup); every intermediate fits `width n L`; and the
note states plainly what is not done (`hCnt`/`hGMem`, cells `8` and `11`, the
`B2` fit), with E43 left OPEN.  The repairs are documentation (the gap-map
`AUDIT`, a wrong `B2` cell in two Lean docstrings, two field names, a stale
"not reviewed") and verifier hardening (pinning the gap-map `AUDIT`/
`AUDIT-STATUS` and the note's Section 3 heading); no Lean statement was
changed.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q52-1..6, E43 stays OPEN**
