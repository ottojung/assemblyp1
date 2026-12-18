# Independent Lean review of the per-read `fhatInt` accumulation (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (documentation and verifier; no Lean
statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q23_review_instance.lean](verify_506_guard_q23_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq23chk-20261217`, based on
`origin/research/506-s50-leanq23-20261217` (tip `74e50ee6`) with
`origin/optimal-noisy` (`d3c0f038`) merged in (already an ancestor of the
tip).  `git merge-tree` of this branch into `origin/optimal-noisy` reports
no conflict.  Reviewed packet: `AssemblyP1/Noisy5BLGuardRAM13.lean`, its
thirteen registrations in `AssemblyP1.lean` (lines 2082-2094),
[docs/research/lean-506-guard-q23-506.md](lean-506-guard-q23-506.md),
[docs/research/verify_506_guard_q23.py](verify_506_guard_q23.py) and the
updated E43 gap-map entry.  The q22 half of the branch
(`Noisy5BLGuardRAM12.lean`) is not re-reviewed here; its review
[lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md) is
read only where q23 depends on it.  Exactly `epsilon = 1/20`; no other
noise rate is considered.  No milestone completion, `(GUARD)`, Theorem
SG/SP, whole-guard runtime theorem or general lower bound is claimed, and
E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).  This review changes no goal and considers no other noise rate.

Accepted predecessors read first: the q17 packet
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md), the q18 packet
[lean-506-guard-q18-506.md](lean-506-guard-q18-506.md), the q19 packet
[lean-506-guard-q19-506.md](lean-506-guard-q19-506.md), the q20 packet
[lean-506-guard-q20-506.md](lean-506-guard-q20-506.md), the q21 packet
[lean-506-guard-q21-506.md](lean-506-guard-q21-506.md) and the q22 packet
[lean-506-guard-q22-506.md](lean-506-guard-q22-506.md) with its review
[lean-506-guard-q22-review-506.md](lean-506-guard-q22-review-506.md).
The clean operational model is `AssemblyP1/CleanRAMMachine.lean` (`Code`,
`Runs`, `Instr`, `Bin`); `Runs` has no oracle constructor and every
primitive, `seq` dispatch, loop test and empty-tail `skip` is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) The per-read `fhatInt` stage: `(rAccP : Z) - rAccN` is literally `fhatInt`, with the sliding `(L-1)`-window, match counts, `59^m`, parity split, window start `p < L`, cyclic genome indexing and no off-by-one | **PASS** | Section 1: `fhatInt = ∑ i, tInt w (r i) hL`, `tInt = zInt 0 + zInt 1`, `zInt w Y hL x = ∏ j : Fin (L-1), mInt (w j) (Y (linPos hL x j))` (`Noisy5BLGuardExact.lean:701-726`); `winPairs = [(Y (linPos hL x j), w j)]_{j<L-1}` (`Noisy5BLGuardRAM13.lean:40-42`), `zInt_eq_pairsProd` and `zInt_eq_pos_sub_neg` connect the two; `winBody` walks `j = 0..L-2` with genome index `(p+j) % L` and read offset `x+j`, and `winSplit` adds `zPos`/`zNeg` of the final match count; `fhatStage_runs` closes with `fhatLSum_eq`/`fhatLSum_ofFn` (`:1474-1506`). |
| (2) The cost `n (56 L + 22) + 11` (at most `78 n L + 11`), recomputed from the program | **PASS** | Section 2: `block k = 2k+1`, `seq = 1+a+b`, `loop rJ body` from `j` iterations `= j(1+body)+1` (`CleanRAMMachine.lean:99-114`); `winBody = 27`, `winLoop = 28(L-1-k)+1`, `winSetup = 15`, `winSplit = 17`, `winStage = 28L+7`, `readBody = 56L+21`, `readLoop = i(56L+22)+1`, `fhatCode = 1 + 9 + (n(56L+22)+1) = n(56L+22)+11`; `56L+22 <= 78L` for `L >= 2`, so `K <= 78 n L + 11`. |
| (3) Word fits: every intermediate word is proved below `2^width` under the gate and `L <= 17`; the largest intermediate and its bound | **PASS** | Section 3: the eight fields of `FhFits` are exactly the bounds used by `winBody`/`winSplit`/`readTail`; the dominant intermediates are the accumulators, bounded by `fits.hacc = n (2*59^(L-1)) + 2*59^(L-1) < 2^width`, and the power product `59^L < 2^width` (`h59L`); `59^L` is larger for `n <= 28` and `fits.hacc` for `n >= 29`.  Addresses are bounded by `hGenW`/`hReadW`, all other words by `L` or `59`.  `fhFits_of_gate` derives everything from the gate, `2 <= L`, `3 <= u`, `L <= 17`. |
| (4) Genuineness: a real `Runs` derivation, no oracle, no unmodelled instruction, no cost-free step; the prepared inputs are listed and the note/gap map say so | **PASS with repairs R1** | Section 4: the programs use only `imm`, `mov`, `bin` (`add`, `sub`, `mul`, `mod`, `eq`) and `load`; no `store`, `readBit`, `branch`, no oracle constructor, every step charged.  Prepared: the flat read and genome regions, the constants `L, 1, 2, 58`, the bases `rb, gb`, `n`, the window start `p` and the candidate window `wv`; downstream still prepared: `countSmall`, `B2`, `d`, `suppSmall`.  R1 makes the note's list exact and adds the prepared inputs to its `STATUS` and to the E43 quote. |
| (5) Hypotheses of the new endpoints: not stronger than needed, not vacuous; a kernel-checked instance file inhabits the main endpoint | **PASS** | Section 5: [verify_506_guard_q23_review_instance.lean](verify_506_guard_q23_review_instance.lean) builds a concrete state at `(n, L) = (220000000, 2)`, `u = 7` (the gate exactly saturated), all-zero reads/genome and zero memory, and inhabits every hypothesis of `fhatStage_runs`; it compiles with `lake env lean` and reports only `[propext, Classical.choice, Quot.sound]`.  Three hypotheses are redundant but satisfiable: `winSetup_spec`'s `_hp`, `fhatLSum_ofFn`'s `hL`, and `fhatStage_cost_le`'s `hL` (only `1 <= L` is needed). |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; all thirteen endpoints use only the three standard axioms; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: module `9384` jobs (built `Noisy5BLGuardRAM13` in 54 s), `AssemblyP1` `10064` jobs; 11 endpoints report `[propext, Classical.choice, Quot.sound]` and `pairsPow_eq_pow_match`/`fhatStage_cost_le` report `[propext, Quot.sound]`; no forbidden declaration token; `paper/test-proof-links.py` (12 tests) and `scripts/check-headlines.py` (133 headline statements, 52 MainResults signatures) pass. |
| (7) The note and gap map: E43 stays OPEN; `countSmall`, `d`, the support loop, the `smallLinOK` bit, the `(S)` assembly and the whole-guard assembly are labelled not done; nothing is claimed beyond what is proved | **PASS with repairs R1/R3** | Section 7: E43 keeps `LABEL: OPEN`, a `STATUS` beginning "E43 stays OPEN" and a `NOTE` to the q23 note; the note's table marks `(1)` PARTIAL with `fhatInt` DONE and `countSmall`/`d` NOT refined, and `(2)`-`(4)` NOT DONE; the note's title says "part 2" and it claims no milestone completion.  R1/R3 update the note's status, prepared-input list and `STATUS`, and the E43 `AUDIT`/`AUDIT-STATUS`; no claim is added. |
| (8) The verifier: rerun; exact parsing, not substring matching; not vacuous (at least 10 mutations, including statement-level ones) | **PASS with repairs R2** | Section 8: the packet verifier reruns `OK: 295020 checks passed (15 mutations rejected)` before R2; it parses instruction lists, code trees, theorem declarations and the registration list exactly.  An independent probe of 17 mutations caught 16 and let one escape (the statement of the auxiliary `zInt_eq_pairsProd`).  R2 pins eleven auxiliary declarations and adds four mutations; it now reports `OK: 442547 checks passed (19 mutations rejected)` and the probe catches 17/17. |

## 1. `fhatInt` is literally the accumulated signed window product (item 1)

**The source definition.**
`fhatInt w r hL = ∑ i : Fin n, tInt w (r i) hL`
(`Noisy5BLGuardExact.lean:724-725`), `tInt w Y hL = zInt w Y hL 0 + zInt w Y hL 1`
(line 711-712), and
`zInt w Y hL x = ∏ j : Fin (L-1), mInt (w j) (Y (linPos hL x j))`
(lines 701-702) with `mInt a y = if a = y then 59 else -1` (line 380).
`linPos hL x j = ⟨x.val + j.val, _⟩` (`Noisy5BLGuardQ7.lean:80-82`), so the
`x`-th window is the linear block of positions `x, ..., x+L-2` of the
length-`L` read.  `smallLinOK` uses exactly this integer through
`smallOK`-`diffSmall` (`Noisy5BLGuardExact.lean:836-838, 745-750`), and
`psiOK`'s `(S)` slot is `smallConjOK (u + 34)` whose third conjunct is that
`smallLinOK` (lines 850-852, 873-879).  So the quantity refined here is
the one the guard tests, not a look-alike.

**The machine's pair list is the same window.**
`winPairs w Y hL x = List.ofFn (fun j : Fin (L-1) => (Y (linPos hL x j), w j))`
(`Noisy5BLGuardRAM13.lean:40-42`), with `winPairs_length = L-1` and
`winPairs_getElem` (lines 44-54).  The pair order is read letter first,
candidate second, while `zInt` has `mInt (w j) (Y ...)`; this is harmless
because `mInt` tests equality, and the kernel proves it:
`zInt_eq_pairsProd` (lines 152-159) rewrites `zInt` into
`pairsProd (winPairs ...)` through `mInt_eq_val`.  `pairsProd` multiplies
`59` on a match and `-1` otherwise; `pairsProd_eq_signed` gives
`pairsProd l = 59^m (-1)^(l.length - m)` with `m = pairsMatch l`, and
`zInt_eq_pos_sub_neg` (lines 204-210) gives
`zInt = zPos L m - zNeg L m`, where `zPos L m = if (L-1-m) % 2 = 0 then 59^m else 0`
and `zNeg` is its complement (lines 186-191).  `pow_mul_neg_one` and
`pos_neg_words` (lines 194-217) are the arithmetic bridge.

**The machine walk has no off-by-one.**
`winBody` (lines 390-403) is the thirteen-instruction comparison: it loads
the candidate letter at `gb + rQ`, the read letter at `rPtr + rOff`,
compares them (`rT`), adds `rT` to `rM`, forms `rF = 58*rT + 1` (that is
`59` on a match, `1` otherwise, `match_factor`), multiplies `rFp`, and then
advances `rQ := (rQ+1) % L`, `rOff := rOff+1`, `rJ := rJ-1`.
`WinInv` (lines 372-385) states `rOff = x + k`, `rQ = (p+k) % L`,
`rJ = (L-1)-k`, `rM = pairsMatch ((winPairs ...).take k)` and
`rFp = pairsPow ((winPairs ...).take k)`; `winPairs_take_succ` proves
`take (k+1) = take k ++ [pair k]`, and `winBody_runs` re-establishes the
invariant at `k+1` for `k < L-1`.  Since `p < L` the genome index
`(p+k) % L` is the cyclic window `nodeWindow hL g p k` (`nodeWindow_apply`),
and since `x <= 1` and `k <= L-2` the read index `x+k` is at most `L-1`,
i.e. inside the read.  After `L-1` iterations `winLoop_runs` reaches
`k = L-1`, where `take (L-1)` is the full list.

**The split and the accumulation.**
`winSetup` sets `rM = 0`, `rFp = 1`, `rOff = xo`, `rQ = p`, `rJ = L-1`;
`winSplit` computes `rK = L-1-m`, `rPar = rK % 2`,
`rTmp2 = (1-rPar)*f`, `rFp = f*rPar` and adds them to `rAccP`, `rAccN`;
`winSplit_runs` proves the additions are exactly `zPos L m` and `zNeg L m`
(lines 804-876).  `readPos`/`readNeg` are the per-read sums over `x = 0,1`
and `posLSum`/`negLSum` their list sums (lines 998-1012).  `RdInv` keeps
`rAccP = posLSum` and `rAccN = negLSum` of the processed prefix
(lines 1200-1208), and `readLoop_runs` reaches `i = 0` (lines 1389-1415).
`fhatLSum_eq` proves `fhatLSum = posLSum - negLSum` and `fhatLSum_ofFn`
proves `fhatLSum (List.ofFn rr) = fhatInt` (lines 1088-1104), which is
exactly the final rewrite of `fhatStage_runs` (lines 1503-1506).

Verdict: **PASS**.  The identity is `(rAccP : Z) - rAccN = fhatInt w r hL`
for the same `fhatInt` that `smallLinOK` consumes, with the window bounds
`j < L-1`, read index `x+j < L` and cyclic genome index `(p+k) % L`
matching the definitions.

## 2. The cost (item 2)

`Runs` charges every constructor: `block k = 2k+1` (`block_runs`),
`seq = 1 + a + b`, `loop` from `j` iterations `= j(1+body) + 1`
(`CleanRAMMachine.lean:99-114`).  From the parsed programs:

| Piece | Length | Cost |
|---|---|---|
| `winBody` | 13 | `27 = 2*13+1` |
| `winLoop` from `k` | - | `(L-1-k)(1+27) + 1 = 28(L-1-k) + 1` |
| `winSetup` | 7 | `15 = 2*7+1` |
| `winSplit` | 8 | `17 = 2*8+1` |
| `winStage` | - | `1 + 15 + (1 + (28(L-1)+1) + 17) = 28L + 7` |
| `readBody` | - | `1 + (28L+7) + (1 + (28L+7) + 5) = 56L + 21` |
| `readLoop` from `i` | - | `i(1 + (56L+21)) + 1 = i(56L+22) + 1` |
| `initBlock` | 4 | `9 = 2*4+1` |
| `fhatCode` | - | `1 + 9 + (n(56L+22) + 1) = n(56L+22) + 11` |

The last line matches `fhatStage_runs`'s `K = n * (56 * L + 22) + 11`
(`Noisy5BLGuardRAM13.lean:1473`), and `fhatStage_cost_le` proves
`K <= 78 n L + 11` from `56L + 22 <= 78L` (true for `L >= 2`, lines
1510-1516).  The verifier independently recomputes every identity for
`2 <= L <= 17`, `0 <= k < L`, `0 <= i <= n <= 64`.

Verdict: **PASS**.

## 3. Word fits (item 3)

`FhFits n L` (lines 290-298) bundles `35 <= W`, `L < 2^width`,
`1 < 2^width`, `4 <= 2^width`, `59^(L-1) < 2^width`, `59 < 2^width`,
`59^L < 2^width` and `n (2*59^(L-1)) + 2*59^(L-1) < 2^width`;
`fhFits_of_gate` derives all eight from the gate, `2 <= L`, `3 <= u` and
`L <= 17` (lines 329-347), using `pow59_le_pw`, `pw_pow_lt_width`,
`add_le_pw_succ` and `le_pw_of_le` from `Noisy5BLGuardCost`.

The operations are covered one by one:

* addresses: `gb + (p+k) % L < gb + L <= 2^width` (`hGenW`, used at
  lines 481-493) and `rb + i L + (x+k) < rb + n L + L <= 2^width`
  (`hReadW`, lines 500-510); `readTail` needs `rb + (n-i)L + L < 2^width`
  (lines 1330-1336, from `hReadW`), and the pointer itself stays below it;
* loaded letters are `< 4 <= 2^width` (lines 489-490, 507-508);
* `rM <= L-1`, so `rM + 1 <= L < 2^width` (lines 520-532);
* `rF <= 59 < 2^width`, then `rFp * rF <= 59^(L-1) * 59 = 59^L < 2^width`
  (lines 537-570, `h59m`);
* `rQ <= L-1`, `rOff <= L`, `rJ < L` are all below `2^width`;
* `winSplit`: `(1-par) f <= 59^(L-1)`, `f par <= 59^(L-1)`, and the adds are
  guarded by `accP + 59^(L-1) < 2^width`, `accN + 59^(L-1) < 2^width`
  (lines 828-869), which `readBody_runs` re-derives from `fits.hacc`
  (lines 1260-1273, 1281-1311).

**The largest intermediate.**  The two dominant bounds are the power
product and the accumulators.  Each read adds at most `2*59^(L-1)` to each
accumulator (because `readPos`, `readNeg <= 2*59^(L-1)`, lines 1035-1047),
and a window add needs one more `59^(L-1)`, so the largest accumulator
value is at most `(2n+1)*59^(L-1) - 1`, covered by
`fits.hacc = (2n+2)*59^(L-1) < 2^width`; the largest power product is
`59^L = 59*59^(L-1) < 2^width` (`h59L`).  Which is larger depends on `n`:
`59^L <= fits.hacc` exactly when `59 <= 2n+2`, i.e. `n >= 29`, so for
`n <= 28` the largest intermediate is the power `59^L`, and for `n >= 29`
it is the accumulator, bounded by `fits.hacc`.  Every other intermediate
is at most `L` (counters, offsets, indices), `59` (the factor), or an
address bounded by `hReadW`/`hGenW`.  Numerically at `L = 17`:
`59^17 = 1271991467017507741703714391419` and
`59^16 = 21559177407076402401757871041`, so `fits.hacc = (2n+2) * 59^16`;
at the instance `n = 220000000` this is `440000002 * 59^16`, the largest
intermediate, and it is far below `2^width` (`width = 576`, proved as
`width_eq` in the instance file).

Verdict: **PASS**.

## 4. Genuineness and prepared inputs (item 4)

`Runs` is an inductive over `skip`, `prim`, `seq`, `branch`, `loop`
(`CleanRAMMachine.lean:99-114`) with no oracle constructor, and every
derivation in the module is built from those constructors
(`Runs.done`, `Runs.more`, `Runs.seq`, `block_runs`).  The five instruction
lists contain only `imm`, `mov`, `bin` (`add`, `sub`, `mul`, `mod`, `eq`)
and `load`:

* `winBody`: `bin`/`load`/`bin`/... (13 instructions, lines 390-403);
* `winSetup`: `imm`, `imm`, `imm`, `mov`, `mov`, `mov`, `bin` (720-727);
* `winSplit`: eight `bin` (789-797);
* `readTail`: `bin`, `bin` (1186);
* `initBlock`: `mov`, `mov`, `imm`, `imm` (1418).

No `store`, no `readBit`, no `branch`: every memory region is read-only, and
every instruction and every loop/sequence dispatch is charged by `Runs`.
The note says this (Section 1.5: "it uses `imm`, `mov`, `bin` and `load`
only, never `store` or `readBit`, so every input region is read-only").

**Prepared rather than computed.**  For `fhatStage_runs` these are:

1. the flat read region `ReadsFlat st rb rr` and the flat genome region
   `GenomeFlat st gb g` (input data in memory);
2. the register constants `L`, `1`, `2`, `58`, the bases `rb`, `gb`, the
   number of reads `n`, and the window start `p < L`;
3. the candidate window `wv = nodeWindow g p` (its equality is a
   hypothesis; it is not computed from `g` by the program);
4. the base register facts `rP = p`, `rN = n`, `rRb = rb`;
5. the word fits `FhFits n L`, which in the intended use are derived from
   the gate by `fhFits_of_gate`, not assumed arbitrarily.

Downstream, still prepared: `countSmall`, `B2 = 2*56^(L-1)`, `d` and
`suppSmall` (the loop over the support is not built).

**Repair R1.**  The note's prepared-input paragraph listed only the
downstream four.  It now lists all of the above, and its `STATUS` (and the
E43 quote) says that the stage takes the flat regions, the constants, the
bases, `n`, `p` and `wv` as prepared inputs.

Verdict: **PASS with repairs R1**.

## 5. Hypotheses of the new endpoints (item 5)

[verify_506_guard_q23_review_instance.lean](verify_506_guard_q23_review_instance.lean)
constructs one concrete state and applies `fhatStage_runs`:

* `(n, L) = (220000000, 2)`, `u = 7`, so
  `gate 2 7 220000000 = decide (10^7 * 2 * (7 + 1 + 3) <= 220000000)` is
  true, exactly saturated (the same scale as the q21/q22 review
  instances);
* the genome `G` and all reads `R` are the all-zero words, and the memory
  is `fun _ => 0`, so `ReadsFlat` and `GenomeFlat` hold (both sides are
  `encode _ 0 = 0`);
* the register file holds `L = 2`, `1`, `2`, `58`, `gb = 0`, `rb = 2`,
  `p = 0`, `n = 220000000`; each value is proved to fit in a word from the
  gate facts and `Pw < 2^width`;
* `fits` is `fhFits_of_gate`, `hGenW`/`hReadW` follow from `fits.h4` and
  `fits.hacc`.

The conclusion is
`∃ t K, Runs fhatCode st t K ∧ K = N * (56 * LL + 22) + 11 ∧ ((regVal t rAccP : Z) - regVal t rAccN) = fhatInt Wv R hL2`
and `fhatStage_le` instantiates the cost bound.  `fhatInt`, `nodeWindow`
and `R` are kept symbolic: no `Finset` card and no `List.ofFn` is
evaluated.  The file is checked with `lake env lean` (it is not imported by
the library) and both endpoints report only
`[propext, Classical.choice, Quot.sound]`.  Because `fhatStage_runs`'
proof uses `winBody_runs`, `winLoop_runs`, `winSetup_spec`, `winSplit_runs`,
`winStage_runs`, `readBody_runs` and `readLoop_runs`, inhabiting its
hypotheses also exercises the hypothesis chain of those endpoints.

**Not stronger than needed.**  Three hypotheses are redundant but
satisfiable: `winSetup_spec`'s `_hp : p < L` is unused
(`Noisy5BLGuardRAM13.lean:731-740`), `fhatLSum_ofFn`'s `hL` is unused
(lines 1100-1104), and `fhatStage_cost_le`'s `hL : 2 <= L` is stronger
than needed (the proof only needs `1 <= L`, lines 1510-1516).  These are
harmless weakenings, not vacuity.  The remaining hypotheses are used by
their proofs (the verifier pins the exact statements, and the kernel
checks the proofs).

Verdict: **PASS**.

## 6. Build and axioms (item 6)

Environment: the toolchain of `lean-toolchain`, the Mathlib cache from
`/home/lubko/ap1-506/check` (`.lake/packages` symlinked read-only,
`.lake/build` and `.lake/config` copied), `LEAN_NUM_THREADS=2`, one build at
a time.

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM13`: `9384` jobs,
  `Noisy5BLGuardRAM13` built in 54 s.
* `lake build --wfail AssemblyP1`: `10064` jobs, completed successfully.
* All thirteen `#print axioms` lines (registrations at
  `AssemblyP1.lean:2082-2094`): eleven report
  `[propext, Classical.choice, Quot.sound]`, and
  `pairsPow_eq_pow_match` and `fhatStage_cost_le` report
  `[propext, Quot.sound]` - all subsets of the allowed three.
* No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`,
  `extern`, `implemented_by` or `opaque` in the module (grep and the
  verifier).
* `python3 paper/test-proof-links.py`: 12 tests, OK.
* `python3 scripts/check-headlines.py`: 133 headline statements, 52
  MainResults signatures, all linked.

Verdict: **PASS**.

## 7. The note and the gap map (item 7)

E43 in `docs/research/m2-gap-map-506.md` keeps `LABEL: OPEN`, its
`STATUS` begins "E43 stays OPEN" and its `NOTE` cites the q23 note §2.
Runtime.  The note's result table marks `(1)` **PARTIAL** - `fhatInt`
**DONE**, `countSmall` and `d` **NOT refined** - and `(2)` `smallLinOK`
over `suppSmall`, `(3)` the `(S)` assembly and `(4)` the whole-guard
assembly **NOT DONE**; the note states "E43 remains OPEN" in its header and
claims no milestone completion, `(GUARD)`, Theorem SG/SP, whole-guard
runtime theorem or general lower bound.  The module's docstring claims only
the `fhatInt` accumulation.  Nothing in the packet claims the support
enumeration, the `smallLinOK` bit or the `(S)` assembly.

**Repair R3.**  The E43 `AUDIT` now cites this review's §Verdict and the
`AUDIT-STATUS` quotes its overall verdict; the `STATUS` is the updated
q23 `STATUS` (prepared inputs listed, see R1).  `E43` stays `OPEN`.

Verdict: **PASS with repairs R1/R3**.

## 8. The verifier (item 8)

`docs/research/verify_506_guard_q23.py` is standard-library only and runs
deterministically.  It does not restate the Lean programs by substring
search:

* `parse_instr_list` extracts the bracketed instruction list of each named
  `def ... : List Instr` and turns it into opcode/operand tuples;
* `parse_code_tree` tokenises and recursively parses the `Code` expression
  of `winLoop`, `winStage0`, `winStage1`, `readBody` and `fhatCode`;
* `theorem_signature` extracts the full binder list and type up to the
  first `:=` and normalises whitespace, so a statement is compared
  verbatim, not by substring;
* `parse_registers` resolves the aliases and the block check verifies
  pairwise distinctness of the registers used together;
* costs are recomputed from the parsed programs (`block k = 2k+1`,
  `seq = 1+a+b`, `loop = j(1+body)+1`) for every `2 <= L <= 17`,
  `0 <= k < L`, `0 <= i <= n <= 64`;
* the registration list in `AssemblyP1.lean` is compared as an exact
  ordered list;
* the mutation suite applies each mutation and requires `verify_text` to
  reject it.

Rerun after R1/R3: `OK: 442547 checks passed (19 mutations rejected)`;
before R2: `OK: 295020 checks passed (15 mutations rejected)`.

**Independent mutation probe (review evidence).**  Seventeen further
mutations were applied on top of the packet: eight statement-level ones
(`winStage`'s `zPos -> zNeg`, `fhatStage`'s `fhatInt -> fhatInt + 1` and
`K -> K + 1`, `readLoop`'s `RdInv ... 0 -> 1` and `i <= n -> i < n`,
`winSplit`'s `rM = m -> m + 1`, `fhatLSum_ofFn`'s `- 1`, `zInt_eq_pairsProd`'s
second window `x -> 0`), five program-level ones (a dropped `winSplit`
instruction, `winSetup`'s `rQ <- rJ`, `readTail`'s `rTwo`, `initBlock`'s
`rPtr <- rN`, a duplicated `winBody` instruction), one register alias
(`rAccP -> rAccN`, caught as a collision), one code tree (`winStage0` at
`xo = 1`) and two registration-list ones (an extra and a dropped
`#print axioms`).  Before R2, 16 of 17 were caught and `zInt_eq_pairsProd`'s
statement escaped, because the verifier pinned only the thirteen registered
endpoints.

**Repair R2.**  The verifier now also pins eleven auxiliary declarations
(`winPairs_length`, `pairsProd_eq_signed`, `pairsMatch_winPairs`,
`zInt_eq_pairsProd`, `nodeWindow_apply`, `pos_neg_words`,
`tInt_eq_readPos_sub` and the four block length lemmas) and adds four
mutations for them.  After R2 the same probe catches 17/17.

**Residual limits** (documented, not defects of the claims): the
parameterised `def winStage (xo)` is not parsed as a code tree (only
`winStage0`/`winStage1` are), and the field definitions of the structures
`FhFits`, `WinIn`, `WinInv`, `RdInv` are not pinned textually - the kernel
proofs check their use.  The verifier checks no proof term.

Verdict: **PASS with repairs R2**.

## Repairs

* **R1** (`docs/research/lean-506-guard-q23-506.md`): the header status
  cites this review; the prepared-input paragraph lists the flat regions,
  the constants, the bases, `n`, `p` and `wv`; the `STATUS` and the E43
  quote say the stage starts from prepared inputs; the verifier section
  describes the auxiliary pins and the nineteen-mutation suite; the ledger
  names the review and the instance file.
* **R2** (`docs/research/verify_506_guard_q23.py`): eleven auxiliary
  declarations pinned exactly, four mutations added, `theorem_signature`
  drops the leading `:`; `OK: 442547 checks passed (19 mutations rejected)`.
* **R3** (`docs/research/m2-gap-map-506.md`, E43): the `STATUS` is the
  updated q23 quote; `AUDIT` cites this review's §Verdict and
  `AUDIT-STATUS` quotes its verdict.  E43 stays `OPEN`.

No Lean statement or proof was changed.

## Verdict

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (documentation and verifier; no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.
