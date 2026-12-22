# Review of q55: the `B2` word fit, `L <= 97` (width) and `L <= 135` (gate) (#506 milestone 3, exactly `epsilon = 1/20`, E43)

Status: **independent review of the packet branch
`research/506-s50-leanq55-20261222` at `0ec74ab2`** (based on
`origin/optimal-noisy` `53422dbf`, merged with `72aecf9c`) on
`research/506-s50-leanq55chk-20261222`. It reviews
[Noisy5BLGuardRAM51.lean](../../AssemblyP1/Noisy5BLGuardRAM51.lean), its ten
registrations in [AssemblyP1.lean](../../AssemblyP1.lean), the note
[lean-506-guard-q55-506.md](lean-506-guard-q55-506.md), the verifier
[verify_506_guard_q55.py](verify_506_guard_q55.py) and the E43 entry of
[m2-gap-map-506.md](m2-gap-map-506.md). q41-q54 and all earlier stages are
already reviewed and merged (the q54 review was PASS with repairs
R-Q54-1..2, merged as 413) and are not re-reviewed here except where q55
depends on them. Exactly `epsilon = 1/20`; no other noise rate is
considered. No milestone completion, `(GUARD)`, Theorem SG/SP or general
lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 3). This review changes no goal.

## 0. Verdicts

| Item | Verdict |
|---|---|
| 1. The new module and registrations | **PASS** |
| 2. The `B2` fit cannot be avoided | **PASS** |
| 3. The bounds `L <= 97` (width) and `L <= 135` (gate), exact at `136` | **PASS** |
| 4. `e43_global_runsW_cond` (`C = 803542`), wider branches `803843` | **PASS** |
| 5. What is proved vs not (`hCnt`/`hGMem`, `hAcc`/`hQTab`/`B2`, E43) | **PASS** |
| 6. The claimed cost arithmetic | **PASS** |
| 7. Hypotheses, width and overflow | **PASS** (observations O1-O2, no repair) |
| 8. The note, gap map and verifier | **PASS with repairs** R-Q55-1, R-Q55-2 |
| 9. Failed-approach record | **PASS** |
| 10. The root build | **PASS** (built here, `10102` jobs) |

Repairs applied on this review branch:

* **R-Q55-1.** The packet verifier pins the note by markers, not by a
  whole-text hash, and my mutation of the note's prose `sharp at L = 98` to
  `sharp at L = 97` (first occurrence, in the item (1b) table row) survived
  it.  Two exact pins were added to `verify_506_guard_q55.py`: the note must
  contain ``sharp at `L = 98` (`b2Fits_98_1369568_fails`)`` and ``fails at
  `L = 136` with the gate-minimal `n = 19040000000` ``.  The mutation is now
  rejected; the packet verifier prints `OK: 108 checks, 28 mutations
  rejected`.
* **R-Q55-2.** The E43 gap-map entry still cited the q54 review in
  `AUDIT` and carried its `AUDIT-STATUS`, because no q55 review existed
  when the packet was written.  `AUDIT` now cites this review's Overall
  section and `AUDIT-STATUS` quotes its verdict; `NOTE` and `STATUS` are
  unchanged.  `verify_506_guard_q55.py` pins the two new lines (its
  `REVIEW_VERDICT`, its two audit checks and its two audit mutations are
  re-pointed), and the note's Section 4 sentence that said "no q55 review
  exists yet" and its Ledger now point at this review.

No Lean statement was found wrong, so none was narrowed.  Observations O1
(the intrinsic argument is a necessary condition, not a sufficient one) and
O2 (the `GateFacts` hypothesis is not needed by the gate branch) are
recorded, not repaired.

## 1. The new module and registrations

`Noisy5BLGuardRAM51` (292 lines, 18 declarations) is imported by
`AssemblyP1.lean` (line 85) and its ten endpoints appear in the
`#print axioms` list (lines 2463-2472) in exactly the order of the note and
of the verifier's `REG_51`: `b2_lt_width97`, `b2Fits_98_1369568_fails`,
`b2_lt_width_gate135`, `gate135_sharp`, `diffSmall_den_eq`,
`den_lt_width_implies_b2Fits`, `e43_global_runsW_cond`,
`e43_global_runsW_of_fit`, `e43_global_runsW_small97`,
`e43_global_runsW_gate135`.

Rebuilt in this session against the copied `/home/lubko/ap1-506/check`
prefix (at `51f45589`): `Noisy5BLGuardRAM22`..`51` in dependency order, one
Lake invocation per module with `LEAN_NUM_THREADS=1 LAKE_JOBS=1`, checking
free memory before each.  A first attempt that built `RAM51` in one
invocation without `LAKE_JOBS=1` was `SIGKILL`ed (many modules in parallel);
the module-by-module retry succeeded, and no partial olean was left behind.
`#print axioms` on the ten endpoints (my own file, `lake env lean`) reports:

| Endpoint | Axioms |
|---|---|
| `b2_lt_width97` | `propext`, `Classical.choice`, `Quot.sound` |
| `b2Fits_98_1369568_fails` | `propext` |
| `b2_lt_width_gate135` | `propext`, `Classical.choice`, `Quot.sound` |
| `gate135_sharp` | `propext` |
| `diffSmall_den_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `den_lt_width_implies_b2Fits` | `propext`, `Quot.sound` |
| `e43_global_runsW_cond` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_global_runsW_of_fit` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_global_runsW_small97` | `propext`, `Classical.choice`, `Quot.sound` |
| `e43_global_runsW_gate135` | `propext`, `Classical.choice`, `Quot.sound` |

Every list is a subset of `[propext, Classical.choice, Quot.sound]`.  Each
statement is the intended one: the two branch theorems conclude exactly
`B2Fits n L` from the width (`35 <= W n L`, `L <= 97`) or from the gate
(`gate L u n = true`, `2 <= L`, `3 <= u`, `L <= 135`); the two sharpness
witnesses are the exact negations at `(1369568, 98)` and
`(19040000000, 136)` (the second conjoined with the gate); the denominator
identity is the exact `diffSmall` denominator; the conditional theorem is
`e43_global_runsW1` with `(hfit : B2Fits n L)` named; the three branches
conclude `Runs (.seq setupCode49 (globalCode n L))` with
`K <= 803843 * (n L + 1)`.

**Verdict: PASS.**

## 2. The `B2` fit cannot be avoided

The argument is exact where it is made:

* `diffSmall`'s denominator is *by definition* `L * n * (2 * 56 ^ (L - 1))`
  (`Noisy5BLGuardExact.lean:743`), so `diffSmall_den_eq` is `rfl`: it is not
  an estimate, there is no other denominator for this statistic.
* `den_lt_width_implies_b2Fits` uses only `2 * 56 ^ (L - 1) <= L * n *
  (2 * 56 ^ (L - 1))` for `n, L >= 1`: any word that holds the denominator
  holds `B2`.  So a `56 ^ (L - 1)` loop bound cannot help - the loop bound
  is how the same value is computed, and the value itself must fit.
* The note states the scope of this honestly: "Only a different statistic or
  multi-word arithmetic would [avoid it], and neither is in this guard."

Observation O1: this is a *necessary* condition, not a sufficient one.  The
exact integer test compares `num ^ 2 * t.den` with `t.num * den ^ 2`, whose
intermediates are larger than `den`; the packet proves that the denominator
forces `B2`, not that `B2` fits the whole test.  That is what the note claims
("the fit is a property of the statistic"), and the general fit is still
left as a hypothesis, so nothing is overstated.

**Verdict: PASS.**

## 3. The bounds `L <= 97` and `L <= 135`, exact at `136`

Recomputed exactly with Python integers (and kernel-checked by the module):

* `b2_97_lt`: `2 * 56 ^ 96` has `559` bits, so it is `< 2 ^ 560`.
* `b2_lt_width97`: `35 <= W n L` gives `width = 16 * W >= 560`; for
  `L <= 97`, `B2 = 2 * 56 ^ (L - 1) <= 2 * 56 ^ 96 < 2 ^ 560 <= 2 ^ width`.
* Sharpness: at `L = 98`, `n = 1369568`, `n L + L + 2 = 134217764` is in
  `[2 ^ 27, 2 ^ 28)`, so `W = 35` and `width = 560`; `2 * 56 ^ 97` has `565`
  bits, so the fit fails.  `L <= 97` cannot be extended from `35 <= W`
  alone.
* `b2_130_lt`: `2 * 56 ^ 129` has `751` bits `< 752 = 16 * 47`.
* `b2_135_lt`: `2 * 56 ^ 134` has `780` bits `< 784 = 16 * 49`.
* Gate branch, `98 <= L <= 130`: `n >= 10 ^ 7 L (u + ceilLog2 L + 3)
  >= 7 * 10 ^ 7 L` (as `u >= 3`, `ceilLog2 L >= 1`), so
  `n L >= 7 * 10 ^ 7 * 98 ^ 2 = 672280000000 >= 2 ^ 39` and
  `width >= 16 * (39 + 8) = 752`.
* Gate branch, `131 <= L <= 135`: `ceilLog2 L >= 8`, so
  `n >= 14 * 10 ^ 7 L`, `n L >= 14 * 10 ^ 7 * 131 ^ 2 = 2402540000000
  >= 2 ^ 41` and `width >= 16 * 49 = 784`.
* Exactness: `gate 136 3 19040000000 = true` is decided, `width` there is
  `784` and `2 * 56 ^ 135` has `785` bits, so the fit fails at the
  gate-minimal `n = 10 ^ 7 * 136 * (3 + 8 + 3) = 19040000000`.  No branch
  `L <= K` with `K >= 136` follows from the gate.
* The finite threshold computation (`u = 3`, minimal `n`) gives `135`:
  the fit holds for every `L <= 135` and fails at `136`.

**Verdict: PASS.**

## 4. `e43_global_runsW_cond` and the wider branches

`C = 803542` is exactly the constant of `e43_global_runsW1`
(`Noisy5BLGuardRAM50`, q54-audited): `e43_global_runsW_cond` is that
theorem with `(hfit : B2Fits n L)` named, and its conclusion is
`K <= 803542 * (n * L + 1)`.

The branches add the setup.  `setup_runs50` gives the exact step count
`1 + (11 * log2 (n L + L + 2) + 36) + (1 + 5 + (1 + (10 * ceilLog2 (16 L)
+ 31) + (2 * (flat specs48).length + 1)))`, and `(flat specs48).length =
96`.  With `n L >= 17` (from `GateFacts`), `log2 (n L + L + 2) <=
4 (n L + 1)` and `ceilLog2 (16 L) <= 16 (n L + 1)`, so the sum is at most
`204 (n L + 1) + 268 <= 300 (n L + 1)`.  `Runs.seq` composes as
`1 + setup + global`, hence at most `803542 (n L + 1) + 300 (n L + 1) =
803842 (n L + 1) <= 803843 (n L + 1)`.  The note's decomposition
"`803542` plus the setup's `300` and one" is exact arithmetic; `803843` is
a valid (slightly loose) bound, matching `e43_global_runsW_small1`.

**Verdict: PASS.**

## 5. What is proved vs not

* Every one of the ten endpoints is claimed and builds; nothing is claimed
  that does not build.
* `hCnt`/`hGMem` stay dropped: `GuardIn20W1` extends `GuardInW1`, and
  neither structure has those fields (they live only in the older
  `GuardIn20W0` and in internal lemmas of `Noisy5BLGuardRAM50`).  The note's
  item (3) is exact.
* `hAcc`/`hQTab`: the accept-side bounds (`hAcc4Out`, `hAcc8Out`, `hAccW`)
  and `hQOut` are still disjunctive fields of `GuardIn20W1`, as after q54;
  they are not derived by this packet.
* `B2`: it is an explicit *value* parameter `2 * 56 ^ (L - 1)` of
  `GuardIn20W1`, and `B2Fits n L` is an additional hypothesis of the
  conditional theorem.  `Noisy5BLGuardRAM46.b2_fit_fails_gated` already
  showed it false for gate-admissible parameters, and `gate135_sharp`
  locates the exact gate boundary.
* E43 stays `OPEN`: the general fit is not discharged, and no exact E43
  theorem is proved.  The gap-map label is still `OPEN`.

**Verdict: PASS.**

## 6. The cost arithmetic

Recounted: `803542` (the q54 constant of `e43_global_runsW1`) and
`803843 = 803542 + 300 + 1` (the setup bound `300 (n L + 1)` plus the
`Runs.seq` step).  The numeric decisions are exact: `2 * 56 ^ 96 < 2 ^ 560`
(559 bits), `2 * 56 ^ 129 < 2 ^ 752` (751 bits), `2 * 56 ^ 134 < 2 ^ 784`
(780 bits), `2 * 56 ^ 97 > 2 ^ 560` (565 bits), `2 * 56 ^ 135 > 2 ^ 784`
(785 bits), `gate_min_n (136, 3) = 19040000000`, and the width exponent at
`(1369568, 98)` is exactly `35`.  No count is wrong.

**Verdict: PASS.**

## 7. Hypotheses, width and overflow

* Hypotheses are not stronger than needed: `b2_lt_width97` takes exactly
  `35 <= W n L` and `L <= 97`, and the two sharpness witnesses show both are
  exact for that argument; `b2_lt_width_gate135` takes the gate, `2 <= L`,
  `3 <= u` and `L <= 135`, each used (`2 <= L` for `ceilLog2 L >= 1`, `3 <=
  u` for the `7 * 10 ^ 7` and `14 * 10 ^ 7` products), and `L <= 135` is
  exact by `gate135_sharp`.  Observation O2: the gate branch does not take
  `GateFacts` - it only needs the gate inequality; `e43_global_runsW_cond`
  does take it, inherited from `e43_global_runsW1`, and uses it.
* Not vacuous: `gate 136 3 19040000000 = true` is proved, `B2Fits n L` is
  satisfiable (e.g. `L = 2`, `n` large), and the conditional theorem's
  hypotheses are those of an audited pipeline.  The sharpness points are
  outside the branches by construction - that is their purpose.
* Width and overflow: every value the module claims to fit is proved
  `< 2 ^ width n L` - the largest is `B2 = 2 * 56 ^ 134 < 2 ^ 784 =
  2 ^ width` at `L = 135` under the gate (and `2 * 56 ^ 96 < 2 ^ 560 <=
  2 ^ width` on the width branch).  The denominator `L * n * B2` is only
  *assumed* `< 2 ^ width` (the hypothesis of
  `den_lt_width_implies_b2Fits`); per O1 that is the exact content.  The
  literal numerals used in proof terms (`2 ^ 784`, `56 ^ 135`,
  `10 ^ 7 * 136 * 14`) are arbitrary-precision `Nat`, not machine words.
  No intermediate in a claimed machine computation exceeds the machine
  width.

**Verdict: PASS** (observations O1-O2, no repair).

## 8. The note, gap map and verifier

The packet verifier pins the declarations by *parsed statement*: it strips
comments, parses each declaration with a regular expression, normalises the
binder-and-type text up to the proof, and compares SHA-256 hashes; the ten
registered endpoints are additionally pinned to their exact normalised
statements (`EXPECT_SIG`), the registration list is parsed line by line,
and a completeness check rejects any declaration keyword outside a pinned
declaration.  It is not name or substring matching.  Rerun here:
`OK: 108 checks, 28 mutations rejected` (after R-Q55-1; 106 before).
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK: 1498 gap-map
checks passed` and `python3 scripts/check-research-docs.py` prints
`research documentation integrity checks passed`.

Further independent mutations ([verify_506_guard_q55_review.py](verify_506_guard_q55_review.py),
a separate harness importing the verifier and editing the real sources,
committed with this review): 17 tried, 16 rejected at first, 1 survivor,
now 17 rejected after R-Q55-1.  Rejected, among others: `35 -> 34` in
`b2_lt_width97`; its conclusion re-pointed to `B2Fits n (L + 1)`; a dropped
`(hL : 2 <= L)` in `b2_lt_width_gate135`; `u = 3 -> 4` in `gate135_sharp`;
`56 ^ (L - 1) -> 56 ^ L` in the denominator hypothesis; the semantically
equal but textually different `L * n -> n * L` in `diffSmall_den_eq`;
`B2Fits n L -> B2Fits L n`; `n * L + 1 -> n * L + 2`; `L <= 97 -> L < 97`;
`L <= 135 -> L <= 130`; `56 ^ 129 -> 56 ^ 128`; reversed `n <= n'`; `56 ^ 96
-> 56 ^ 97`; `↔ -> →` in `b2Fits_iff`; a registration name changed; and the
gap-map label `OPEN -> CONDITIONAL`.  The survivor is the note's prose
`sharp at L = 98` (first occurrence), which is why R-Q55-1 pins it: the
note is pinned by markers and its `STATUS`, not by a whole-text hash, the
same limitation the q53 and q54 reviews recorded.

**Verdict: PASS with repairs R-Q55-1, R-Q55-2.**

## 9. Failed-approach record

The five entries are Lean-proof engineering, not mathematical claims:
(a) two prefix builds killed by the harness and retried, (b) the `45`
boundary (`2 ^ 11 = 2048 > 45 ^ 2 = 2025`, and `2 ^ 11 <= 45 ^ 2 + 45 + 2 =
2092` - both correct), (c) the `n = L = 54` sharpness claim (`W 54 54 = 19
< 35`, confirmed; the sharp point `(1369568, 98)` has `W = 35`, confirmed),
(d) a deep-reduction elaboration failure fixed by `pow_two_le_of_le`, (e)
`nlinarith` hitting the recursion limit on `10 ^ 7` products.  I can
confirm (a)'s symptom - my own first `RAM51` build was `SIGKILL`ed and the
module-by-module retry succeeded - and (b) and (c) numerically.  (d) and
(e) are plausible engineering records that I cannot independently verify.
None is used as evidence in a proof.

**Verdict: PASS.**

## 10. The root build

Built here against the prefix copied from `/home/lubko/ap1-506/check`
(`51f45589`): `LEAN_NUM_THREADS=1 LAKE_JOBS=1 lake build` in the foreground,
memory checked first (12.9 GB available; the file system had 9.9 GB free
with the copied `.lake` of about 1.1 GB in place).  Only `RAM47`-`RAM51`
were stale relative to the prefix, and after rebuilding them the root build
completed with `10102` jobs in 22 s, exactly the job count the note reports.
The ten `RAM51` `#print axioms` lines print in the root build with the
axioms above.  `lake env lean -DwarningAsError=true` on
`Noisy5BLGuardRAM51.lean` succeeds (warning-free); `RAM43` still has its
pre-existing unused-variable warning, so a `--wfail` root build would fail
only on it, as the note says.

**Verdict: PASS.**

## Ledger

- **Question.** Is the q55 packet sound: the `B2` fit intrinsic to the
  statistic, proved for `L <= 97` (width) and `L <= 135` (gate, exact at
  `136`), with the conditional theorem `e43_global_runsW_cond`
  (`C = 803542`) and the wider branches (`C = 803843`)?
- **Result.** Yes at the claimed scope, with two documentation/verifier
  repairs.  All ten endpoints build and report only axioms among
  `[propext, Classical.choice, Quot.sound]`; the arithmetic is exact; the
  root build is `10102` jobs; E43 stays OPEN.
- **Epistemic class.** Independent review with an independent rebuild and
  kernel check, exact recomputation of every numeric claim, and a mutation
  search of the packet verifier.  The finite gate-threshold computation
  stays finite evidence, as the note says.
- **Assumptions.** Exactly `epsilon = 1/20`; the scope lock; the q41-q54
  results as reviewed and merged; in the assembled statements `GateFacts n
  L u` and `gate L u n = true`; `B2Fits n L` is still an assumption of the
  general conditional theorem.
- **Evidence.** [Noisy5BLGuardRAM51.lean](../../AssemblyP1/Noisy5BLGuardRAM51.lean),
  the registrations in [AssemblyP1.lean](../../AssemblyP1.lean) (lines
  2463-2472), [verify_506_guard_q55.py](verify_506_guard_q55.py),
  [verify_506_guard_q55_review.py](verify_506_guard_q55_review.py),
  [m2-gap-map-506.md](m2-gap-map-506.md) entry E43,
  `python3 docs/research/verify_506_m2_gap_map.py`,
  `python3 scripts/check-research-docs.py`, and the root build of
  AssemblyP1.
- **Failed approaches.** (a) The first `RAM51` build in one Lake invocation
  without `LAKE_JOBS=1` was `SIGKILL`ed; the module-by-module build with
  `LAKE_JOBS=1` succeeded.  (b) My first extra-mutation harness loaded the
  verifier from `/tmp` instead of the repository and crashed with
  `FileNotFoundError`; the path was corrected.  (c) One extra mutation
  (the note's prose sharpness point) survived the packet verifier; it is
  now pinned (R-Q55-1).  Inherited from the packet: its Section 9.
- **Recommended next packet.** None from me on this branch: the next useful
  step is the one the note already names - keep `B2Fits` as the conditional
  hypothesis of E43, or change the arithmetic (multi-word or modular) so the
  statistic no longer needs `56 ^ (L - 1)` in one word.
- **Branch and commit.** `research/506-s50-leanq55chk-20261222`, based on
  `origin/research/506-s50-leanq55-20261222` (`0ec74ab2`) merged with
  `origin/optimal-noisy` (`72aecf9c`).

## Overall

The q55 packet is sound and does exactly what it targets.  The `B2` word
fit is named and proved for `L <= 97` from the width alone (sharp at
`L = 98`, `n = 1369568`) and for `L <= 135` under the gate (exact at
`L = 136`, `u = 3`, `n = 19040000000`); the exact denominator identity shows
the fit is intrinsic to the statistic, so no `56 ^ (L - 1)` loop bound
avoids it; and the global theorem is stated with the fit as an explicit
hypothesis (`C = 803542`) or on the wider branches (`C = 803843`).  The
module builds, the root build is `10102` jobs, and every endpoint's axioms
are a subset of `[propext, Classical.choice, Quot.sound]`.  The costs
recount exactly, the largest value proved to fit the machine word is
`2 * 56 ^ 134 < 2 ^ 784`, and E43 stays OPEN because the general `B2` fit is
not discharged.  The repairs are documentation and verifier pins (a
surviving prose mutation, the E43 `AUDIT`/`AUDIT-STATUS` still citing q54);
no Lean statement was changed.

Overall for merge into `optimal-noisy`: **PASS with repairs R-Q55-1..2, E43 stays OPEN**
