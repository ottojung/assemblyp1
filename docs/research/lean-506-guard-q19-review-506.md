# Independent Lean review of the `lagCount` scan of the `(BND)` table build (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **PASS with repairs R1-R3** (verifier and documentation only; no
Lean statement changes) plus one new kernel-checked evidence file,
[verify_506_guard_q19_review_instance.lean](verify_506_guard_q19_review_instance.lean).
Session 50, 2026-12-17, review branch
`research/506-s50-leanq19chk-20261217`, based on
`origin/research/506-s50-leanq19-20261217` (tip `90431d85`) with
`origin/optimal-noisy` (tip `e4b925df`, which already contains the q18
review `bcfecd32`) merged in. `git merge-tree` of this branch into
`origin/optimal-noisy` reports no conflict. Reviewed
packet: `AssemblyP1/Noisy5BLGuardRAM9.lean`, its seven registrations in
`AssemblyP1.lean` (lines 2037-2043), `docs/research/lean-506-guard-q19-506.md`,
`docs/research/verify_506_guard_q19.py` and the updated E43 gap-map entry.
The q18 half (`Noisy5BLGuardRAM8.lean`) is not re-reviewed here; the q18
review [lean-506-guard-q18-review-506.md](lean-506-guard-q18-review-506.md)
(PASS with repairs R1-R3) is read only where q19 depends on it. Exactly
`epsilon = 1/20`; no other noise rate is considered. No milestone
completion, `(GUARD)`, Theorem SG/SP, whole-guard runtime theorem or
general lower bound is claimed, and E43 remains OPEN.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). This review changes no goal and considers no other noise rate.

Accepted predecessors read first: the q17 packet
[lean-506-guard-q17-506.md](lean-506-guard-q17-506.md) and its
[review](lean-506-guard-q17-review-506.md) (PASS with repairs R1-R4), and
the q18 packet [lean-506-guard-q18-506.md](lean-506-guard-q18-506.md) and
its [review](lean-506-guard-q18-review-506.md). The clean operational model
is `AssemblyP1/CleanRAMMachine.lean` (`Code`, `Runs`, `Instr`, `Bin`);
`Runs` has no oracle constructor and every primitive, `seq` dispatch and
loop test is charged.

## Verdicts

| Packet item | Verdict | Evidence |
|---|---|---|
| (1) `lagInd` (7 instructions, 15 steps): a genuine `Runs` derivation; the product is exactly the indicator `lagCount` counts | **PASS** | Section 1: `block_runs` gives `2 * 7 + 1 = 15`; the seven instructions are only `Instr.bin` and `Instr.load` (no `branch`, no `readBit`, no oracle, no free step); both load addresses fit by `haddr`; `ind_val_eq` at `k < L` shows the product is the `lagP` indicator, and `lagP_eq` shows `lagP` is the `lagCount` predicate. |
| (2) `lagInc` (5 instructions, 11 steps) and `lagStep` (27 steps): counter add, `p` advance, `q` recomputed with one add and one mod, remaining-count decrement; the mod is exact in range | **PASS** | Section 2: `11 = 2 * 5 + 1`; the counter add is `c + cm <= L < 2^w`, the `p` advance `k + 1 <= L < 2^w`, the `q` add `k + 1 + t <= 2L < 2^w`, and `mod_exact` is exact for every divisor (so the one `mod` is exactly `(k+1+t) % L`); the decrement `L - k - 1 = L - (k+1)` never saturates because `k < L`. `lagStep` is `27 = 1 + 15 + 11` and re-establishes every `LagInv` field. |
| (3) `lagLoop_runs` (28 j + 1), `lagScan_runs` (28 L + 1 from the start state) and `lagPref_eq_lagCount`: the invariant says what is needed, the final counter is the `lagCount` of the (BND) predicate | **PASS** | Section 3: induction on the remaining positions, `(1 + 27) j + 1`; the start state is `LagInv` at `j = L` (`p = 0`, `q = t % L`, counter `0`); `lagPref L = lagCount` by `Finset.card_filter`, `Finset.sum_fin_eq_sum_range` and `lagP_eq`. `BTabMem` stores exactly `lagCount hL g (s+1) b a` at `base + 2j + 1`, which is this statement at `aa := b`, `bb := a`, `t := s+1`. |
| (4) `lagScan_cost_le` (28 L + 1 <= 28 n L + 1 under the gate) | **PASS** | Section 4: the lemma needs `1 <= L` and `L <= n`; the prepared inputs give `L >= 2` and, from `gate_eq_true_iff`, `L <= 10^7 * L * (u + ceilLog2 L + 3) <= n`. The arithmetic is `L <= n * L` for `n >= 1`. |
| (5) Hypotheses not stronger than needed and not vacuous | **PASS** | Section 5: each hypothesis is either the flat-region placement assumption or a word fit that follows from the gate; new [verify_506_guard_q19_review_instance.lean](verify_506_guard_q19_review_instance.lean) inhabits all of them at `(n, L, t, gb) = (3, 2, 1, 0)` and applies `lagScan_runs`. |
| (6) Build and axioms: `lake build --wfail` clean for the module and for `AssemblyP1`; the seven endpoints use only the three standard axioms; no `sorry`/`admit`/new axiom; proof-link and headline checkers pass | **PASS** | Section 6: 9380 and 10060 jobs completed; the six `Runs`/`lagCount` endpoints report exactly `[propext, Classical.choice, Quot.sound]` and `lagScan_cost_le` only `[propext, Quot.sound]`; no forbidden declaration; `paper/test-proof-links.py` (12 tests), `scripts/check-headlines.py` (133 headlines, 52 MainResults signatures) and `scripts/check-research-docs.py` pass. |
| (7) The note and gap map: E43 stays OPEN; the driver, the table writes, `BTabMem`, the `(S)` branch and the assembly are labelled not done; nothing is claimed beyond one coordinate's `lagCount` word | **PASS with repairs R2** | Section 7: E43 keeps `LABEL: OPEN` and a `STATUS` beginning "E43 stays OPEN"; the note's table, Section 2 and the ledger mark the same pieces NOT DONE. R2: Section 2 said one coordinate costs `42 n + 28 L + 3` where the two refined loops sum to `+ 2` (no driver dispatch is refined); the endpoint sentence said each endpoint reports the three axioms where `lagScan_cost_le` reports `[propext, Quot.sound]`; Section 3 and the evidence line described the old verifier and its old count; the status and ledger said "no independent review" and did not cite this review. |
| (8) The verifier: rerun; the checks test the stated claims and are not vacuous | **PASS with repairs R1** | Section 8: rerun gives `OK: 778103 checks passed`; mutation testing shows the original verifier catches only 2 of 29 mutations (the 15-step prefix and the 27-step body), because the programs, costs and statements are restated in Python instead of parsed. R1 repairs it: it now parses the exact opcode/operand sequences, the code trees, the `Runs` costs, the invariant fields, the scan start registers and the conclusion; `OK: 778056 checks passed`, and all 29 mutations (plus a register-collision mutation in q18's table) are caught. |

## 1. `lagInd_runs` (item 1)

`lagInd` is the seven-instruction block

```
.bin .add rAdr rGb rP; .load rTmp rAdr; .bin .eq rT1 rTmp rA;
.bin .add rAdr rGb rQ; .load rTmp2 rAdr; .bin .eq rT2 rTmp2 rB;
.bin .mul rC rT1 rT2
```

and `lagInd_runs` returns `Runs (block lagInd) st (execBlock lagInd st) 15`
with the two indicators and their product. The `Runs` derivation is
`block_runs`, whose cost is `2 * length + 1 = 15` and which is an induction
using only `Runs.prim`, `Runs.seq` and `Runs.skip`. Every instruction is a
constructor of `Instr` (`bin` with `add`, `eq`, `mul`, and `load`), so there
is no hidden oracle, no instruction outside the model and no cost-free
step. The register scope is q18's table (`lagAdr = 18`, `rP = 19`,
`rQ = 20`, `rT1 = 14`, `rT2 = 15`, `rC = 16`, ...) plus q17's `rT = 5`;
all sixteen registers the scan uses are pairwise distinct, and the
verifier now checks that in Lean's resolution order.

The two loads are at `gb + k` and `gb + q` with `q = (k + t) % L < L`;
`haddr : gb + L <= 2^w` gives both addresses below `2^w`, and the letters
are below `4 <= 2^w`. `GenomeFlat` supplies the two memory contents. The
product is `(if g k = aa then 1 else 0) * (if g q = bb then 1 else 0)`;
`ind_val_eq hL0 g aa bb t k hk` proves it equals
`(if lagP hL0 g aa bb t k then 1 else 0)`, and `lagP_eq` at `k < L` proves
`lagP` is `g ⟨k⟩ = aa ∧ g (cycIdx L hL (k+t)) = bb`, exactly the filter
predicate of `lagCount`.

## 2. `lagInc_runs` and `lagStep` (item 2)

`lagInc` is

```
.bin .add rCnt rCnt rC; .bin .add rP rP rOne; .bin .add rTmp rP rT;
.bin .mod rQ rTmp rL; .bin .sub rJ rJ rOne
```

with `Runs ... 11 = 2 * 5 + 1` from `block_runs`. **Range.** The counter add
fits because `c <= k < L < 2^w` and `cm <= 1`; the `p` advance because
`k + 1 <= L < 2^w`; the `q` add because `t <= L` and `k + 1 <= L` give
`k + 1 + t <= 2L < 2^w`. The `mod` is `CleanRAMArithmetic.mod`, and
`mod_exact` states `(mod a b).val = a.val % b.val` for **all** words,
including `b = 0` (then `Nat.mod_zero`), so the `q` recomputation is exact
and no wrap-around is left unaccounted; in `lagStep` the divisor is
`rL = L` anyway. The decrement is the machine's saturated `sub`, but
`L - k >= 1`, so `(L - k) - 1 = L - (k + 1)` in `Nat` and `bin_sub_val`'s
`omega` step discharges it; no saturation is used.

`lagStep` composes the two blocks: `Runs.seq` charges one dispatch, so the
body is `27 = 1 + 15 + 11`. It derives `k = L - j < L`, feeds the actual
bounds (`lagPref_le`, `ind_mul_le_one`), transports the unchanged memory
(`memSafeCode_block`, `Runs.mem_eq`) and rebuilds `LagInv` at `j - 1` with
`lagPref_succ` and `ind_val_eq`.

## 3. `lagLoop_runs`, `lagScan_runs` and `lagPref_eq_lagCount` (item 3)

`LagInv` at `j` positions remaining carries `j <= L`, `rJ = j`,
`rP = L - j`, `rQ = (L - j + t) % L`, `rCnt = lagPref ... (L - j)`, the
fixed register facts (`rL`, `rGb`, `rA`, `rB`, `rOne`, `rT`) and
`GenomeFlat`. That is exactly what the body reads, and nothing more.

The induction proves, for every `j'` and state satisfying the invariant,
`Runs lagLoop s s' K` with `K = 28 j' + 1` and the full `lagCount` in the
counter: the base is `Runs.done` (cost 1, counter `lagPref L = lagCount`),
the step is `Runs.more` (1) plus the 27-step body plus `28 j + 1`,
i.e. `28 (j+1) + 1`. From the start registers (`p = 0`, `q = t % L`,
`j = L`, counter 0) this is `28 L + 1` steps.

`lagPref_eq_lagCount` is the bridge to the `(BND)` predicate: `lagPref L`
is the range sum of the indicator of `lagP`, `Finset.card_filter` turns the
filtered cardinality of `lagCount` into the same sum over `Fin L`, and
`Finset.sum_fin_eq_sum_range` plus `lagP_eq` identify the summands. So the
counter is the number `bndAbs` multiplies by `3136 n`: `BTabMem` stores
`lagCount hL g (s+1) b a` at `base + 2j + 1`, `bndLoad` loads it into
`rLag`, and `bndAbs` computes `Nat.dist xp (3136 n lag + c)`.

One dependency worth recording for the next packet: q18's `xiLoop` uses
`rI = 5`, which is q17's `rT` (the lag `t`). A driver that runs the xi loop
before the lag scan must re-establish `rT = t` (e.g. from `rS`); the q19
scan itself only reads `rT`, so this is not a defect here, but it is an
obligation of the driver that is not yet refined.

## 4. `lagScan_cost_le` (item 4)

```
theorem lagScan_cost_le {n L : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n) :
    28 * L + 1 ≤ 28 * n * L + 1
```

The hypotheses are weaker than the prepared inputs: the goal has `L >= 2`,
and the gate `10^7 * L * (u + ceilLog2 L + 3) <= n` gives `L <= n` because
`1 <= 10^7 * (u + ceilLog2 L + 3)`. The proof is `L = 1 * L <= n * L`.
It is a trivial arithmetic lemma, but it is exactly the statement the
`O(nL)` accounting needs, and it is stated for the actual gate, not a
stronger one.

## 5. Hypotheses (item 5)

Each hypothesis of `lagScan_runs` and where it comes from:

* `0 < L`: given (`L >= 2` at the call sites).
* `GenomeFlat st gb g`: the flat genome region, the analogue of
  `ReadsFlat`; `gb + L <= 2^w`: the region placement, giving both load
  addresses below `2^w` (the same kind of assumption as q17/q18's
  `base + 2 GB < 2^width` and `rb + nL + L < 2^w`).
* `4 <= 2^w`, `L < 2^w`, `2 L < 2^w`: word fits. With `w = width n L`,
  `L <= nL <= Pw = 2^W` and `W >= 35` under the gate, so all three are
  immediate; they are hypotheses because this stage is stated for an
  arbitrary width `w`.
* `t <= L`: the call site has `t = s + 1` with `s : Fin (L - 1)`.
* The start registers `rL = L`, `rGb = gb`, `rA = aa`, `rB = bb`,
  `rOne = 1`, `rT = t`, `rP = 0`, `rQ = t % L`, `rJ = L`, counter `0`:
  exactly the initial state of the scan; none is derivable inside the
  theorem, and each is a register assignment the driver performs.

**Non-vacuity.** New
[verify_506_guard_q19_review_instance.lean](verify_506_guard_q19_review_instance.lean)
at `(n, L, t, gb) = (3, 2, 1, 0)`, the all-zero genome and memory,
`aa = bb = 0`, word width `width 3 2 = 176`: it proves the register values
of `st`, `GenomeFlat st 0 G`, all five side conditions, collects the
seventeen hypotheses in `lagScan_hypotheses`, and applies `lagScan_runs` in
`lagScan_conclusion`. `#print axioms` reports only
`[propext, Classical.choice, Quot.sound]` for both.

No hypothesis is vacuous (the instance inhabits all of them), and none is
stronger than what the call site has, except that the word fits are stated
separately rather than derived from the gate; that is a packaging choice,
not a strengthening.

## 6. Build and axioms (item 6)

With the local `.lake` (build copied from the shared checkout, packages
symlinked, `LEAN_NUM_THREADS=2`, one build at a time):

* `lake build --wfail AssemblyP1.Noisy5BLGuardRAM9`: completed (9380 jobs).
* `lake build --wfail AssemblyP1`: completed (10060 jobs).

`#print axioms` of the seven registrations in `AssemblyP1.lean`
(lines 2037-2043):

```
lagInd_runs        [propext, Classical.choice, Quot.sound]
lagInc_runs        [propext, Classical.choice, Quot.sound]
lagStep            [propext, Classical.choice, Quot.sound]
lagLoop_runs       [propext, Classical.choice, Quot.sound]
lagScan_runs       [propext, Classical.choice, Quot.sound]
lagPref_eq_lagCount [propext, Classical.choice, Quot.sound]
lagScan_cost_le    [propext, Quot.sound]
```

`lagScan_cost_le` uses a subset of the three. A grep of the module for
`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `extern`,
`implemented_by` and `opaque` is empty (the verifier checks all nine).
`paper/test-proof-links.py` passes (12 tests), `scripts/check-headlines.py`
passes (133 headline statements, 52 MainResults signatures, all linked)
and `python3 scripts/check-research-docs.py` passes.

## 7. The note and the gap map (item 7)

E43 keeps `LABEL: OPEN`, a `NOTE` citing
[lean-506-guard-q19-506.md](lean-506-guard-q19-506.md) §2. Runtime and a
`STATUS` beginning "E43 stays OPEN". The note's table marks the driver over
the `16(L-1)` coordinates, the table writes, `BTabMem`, the `(S)` branch and
the short-circuit assembly NOT DONE; Section 2 and the ledger repeat it.
Nothing is claimed beyond one coordinate's `lagCount` word: no driver, no
table write, no `BTabMem`, no `(S)` bit, no assembly, no whole-guard
runtime, no general lower bound.

Repairs R2 in the note:

* Section 2 now says the two refined loops cost `42 n + 28 L + 2` (it said
  `+ 3`; the extra step is a driver dispatch that is not refined) and that
  a sequencing driver would add at least one dispatch.
* The endpoint sentence now says the endpoints use only axioms among the
  three and records that `lagScan_cost_le` reports `[propext, Quot.sound]`.
* Section 3 describes the repaired verifier (the exact programs, code
  trees, `Runs` costs, invariant fields, start registers and conclusion)
  and the mutation evidence, and the evidence line has the new count
  `778056` instead of `778103`.
* The status block and the ledger's epistemic class now cite this review
  instead of "no independent review"; the branch line records the review
  branch and its merge of `origin/optimal-noisy`.

The E43 entry itself is updated in R3: its `AUDIT` cites this review and
its `AUDIT-STATUS` records the verdict below, replacing the q18 audit quote
(the entry format allows one `AUDIT`/`AUDIT-STATUS` field; the q18 quote
remains on `origin/optimal-noisy` and in the merged history).

## 8. The verifier (item 8)

Rerunning the packet verifier on the packet source gives
`OK: 778103 checks passed`. What it actually checked: the register tables of
the q18 and q17 modules (indices below 32, distinct within each module), the
absence of `sorry`/`admit`/`axiom`, the instruction **counts** 7 and 5 with
each mentioned register defined, the block costs from the counts, the body
cost `27` and the 15-step prefix by substring, and the exhaustive position
and prefix mathematics.

**Weaknesses found by mutation.** A scratch harness copies the module and
its two register sources into a scratch tree, applies one textual mutation
and reruns the verifier. Of 29 mutations the original verifier caught only
two (the 15-step prefix and the 27-step body): it missed every opcode and
operand change in `lagInd`/`lagInc` (`add rP -> rQ`, `eq -> lt`,
`mul rT2 -> rT1`, `load rTmp -> rT1`, `mod -> div`, `add rT -> rL`,
`sub rOne -> rP`, `add rOne -> rT`, `mod rL -> rOne`, `load rAdr -> rQ`),
the 11-step cost, the loop and scan costs, every `LagInv` field change, the
`lagP` index changes, the start registers `q`, `j`, `p`, the
`28 L + 1 <= 28 n L + 1` statement, the `lagBody`/`lagLoop` trees, and the
`lagPref` range. The causes: the instruction lists were only counted (the
opcodes and operands were restated in Python, not compared); the `Runs`
costs were only checked for two substrings; the loop cost was only Python
arithmetic; and the invariant, `lagP` and `lagPref` definitions were never
tied to the text.

**Repair R1.** The verifier now (a) resolves the register scope as Lean
does (q18's table, q17 only for names q18 lacks) and checks the q19
registers are pairwise distinct, the constants are never written and no
forbidden declaration occurs; (b) parses the exact opcode/operand sequence
of `lagInd` and `lagInc` and compares it with the intended program, checks
only `bin`/`load` instructions, and parses the `lagBody` and `lagLoop` code
trees; (c) checks the `Runs` costs stated in the module against the parsed
lengths (`15`, `11`, `27`, `28 j + 1`, `28 L + 1`) and the gate inequality;
(d) parses `LagInv`'s fields and `lagScan_runs`' start registers and
conclusion and compares them exactly; (e) still ties `lagP`, `lagPref` and
`lagCount` textually to their definitions and repeats the exhaustive checks.

The repaired verifier reports

```
OK: 778056 checks passed
```

and catches all 29 mutations; it also catches a mutation of q18's register
table that sets `rQ = 2 = rOne`, which the original could not see.

**Limits.** It checks no proof term and no `Runs` derivation; the
`lake build` covers the Lean statements. The exhaustive part recomputes the
mathematics in Python and is tied to the Lean definitions only textually.

## Repairs

* **R1** (`docs/research/verify_506_guard_q19.py`): parse the register
  scope, the exact programs, the code trees, the `Runs` costs, the
  invariant fields, the start registers and the conclusion instead of
  restating them; keep the exhaustive mathematics. Mutation evidence in
  Section 8.
* **R2** (`docs/research/lean-506-guard-q19-506.md`): the `+ 3` per
  coordinate corrected to `+ 2`; the endpoint axiom sentence refined for
  `lagScan_cost_le`; Section 3 and the evidence line updated to the
  repaired verifier and its count; the status and epistemic class cite
  this review; the branch line records the merge of `origin/optimal-noisy`.
* **R3** (`docs/research/m2-gap-map-506.md`, E43): the `AUDIT` cites this
  review and the `AUDIT-STATUS` records its verdict; the entry stays
  `LABEL: OPEN`.
* New evidence: `docs/research/verify_506_guard_q19_review_instance.lean`
  (Section 5).

No Lean statement was changed. One observation that is not a defect:
`lagInc_runs` does not take `0 < L`; it does not need it, since `hk : k < L`
already forces `L > 0` and the `mod` is exact even at divisor zero.

## Verdict

Every packet item passes after the repairs. The indicator block is a
genuine 15-step `Runs` derivation whose product is exactly the `lagCount`
indicator; the counter block is exact in range with the one `mod` recomputing `q`
exactly and the decrement never saturating; the body re-establishes an
invariant that carries the prefix-count recurrence and the loop leaves
`lagCount` in the counter in `28 j + 1` steps, `28 L + 1` from the start
state, so it composes with the reviewed q17 `BTabMem`/`bndAbs` blocks; the
gate inequality is the prepared one; the hypotheses are all inhabited by a
kernel-checked instance; the build is clean and the seven endpoints use
only the standard axioms; the note and gap map keep E43 OPEN and mark the
unfinished pieces; and the verifier now checks the programs, costs and
statements it claims to check. E43 stays OPEN: the coordinate driver over
all `16(L-1)` coordinates, the table writes, `BTabMem`, the `(S)` branch
and the short-circuit assembly of `psiOK` are not refined.

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R3 (verifier and documentation only, no Lean statement changes); every packet item passes after the repairs, and E43 stays OPEN.
