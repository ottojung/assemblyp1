# Independent audit of the shared certificate verifier and selector composition (#506, milestone 2)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-vsaudit-20261212`, based on `origin/optimal-noisy`. The
audited packet is `shared-verify-composition-506.md` together with
`verify_506_shared_verify_composition.py` at commit `62c0b7f` of
`research/506-s49-vshared-20261212`, including the repaired
`dense-long-read-sound-506.md` and its verifier at the same commit. I did
not write the audited note. Exactly `epsilon = 1/20`; no Lean; no
manuscript change; no milestone completion is claimed here. The audited
branch is not on my branch, so it is cited by name and commit rather than
linked.

Context on `origin/optimal-noisy` (newest tip pulled during the audit:
`763a5167`): [composition3-promise-506.md](composition3-promise-506.md)
with [composition3-audit-506.md](composition3-audit-506.md),
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md),
and each audited branch note the composition cites with its audit
([r1-length-composite-506.md](r1-length-composite-506.md),
[r2-length-composite-506.md](r2-length-composite-506.md),
[r2-gamma-band-506.md](r2-gamma-band-506.md),
[r2-low-distance-506.md](r2-low-distance-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md),
[alignment-promise-check-506.md](alignment-promise-check-506.md),
[full-read-blocks-506.md](full-read-blocks-506.md),
[full-read-dispatch-506.md](full-read-dispatch-506.md),
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md),
[near-periodic-decline-506.md](near-periodic-decline-506.md)). The scope
lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite check:
[`verify_506_shared_verify_composition_audit.py`](verify_506_shared_verify_composition_audit.py)
(standard library only, exact integers and `Fraction`s, no floating point,
no Monte Carlo; it imports no shipped verifier). It prints
`shared-verify-composition audit checks passed (43501 exact checks)`.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The dense `R4` repairs, each applied correctly and nothing new claimed | **PASS with one caveat**: repairs 1-4, 6, 7 are applied correctly; repair 5's corrected inequality and direction are right, but its replacement `D^2 L` witness is not established as written (Sec. 1.5); the note says "six" repairs while the audit lists seven |
| 2 | `VERIFY_u` fixed, deterministic, worst-case `O(nL)` on every input, per tag and for the shared core; Definition P/V acceptance and rejection | **PASS**: the ten tag checks and the `(g,c)` core are each `O(nL)` under the shared envelope; the `(P-complete)`/`(P-sound)` transfer is correct; the verifier is (deliberately) not sound by itself |
| 3 | The non-fitting branches; what is uncovered at `L < 400`; honesty | **PASS with a wording caveat**: the `Omega(D)` argument is about the specified verifiers, not about the predicate or every possible tag; the `L < 400` statement is honest (`G*` covers `R4` at every `L >= 2`, `R0`-`R3` only conditionally) |
| 4 | The composition theorem, `C = 2 x 10^15`, `C_BL = 3 x 10^14`, the constants, `t >= 3` | **PASS with minor caveats**: every constant recomputes; `t >= 3` is automatic from `delta <= 1/8`; the `N_A <= C N*` integer-ceiling step is unaddressed; the V-branch source's `5/4` step is loose but its `c_q = 2 x 10^12` is true |
| 5 | The conditional all-truth completion: exact and complete list of open obligations | **PASS with a minor incompleteness**: `X7'`-`X10'` plus the `R2` band is exact; Theorem 4.6's inline near-periodic list omits the `R2` concentration/bias control that the decline note and the same note's Sec. 5 record |
| 6 | Verifier: runs, exact where claimed, Monte Carlo labelled | **PASS with a minor note**: both verifiers run and pass; the Monte Carlo blocks are labelled; a few steps in blocks labelled exact use `math.log`/`math.ceil` on floats |
| 7 | Merge safety | **PASS**: clean `git merge-tree` into the current tip; no merge commits in `origin/optimal-noisy..62c0b7f` |

No fatal error was found in the audited note. The caveats are local or
wording-level; none changes the composition's conclusion.

## 1. Item 1: the dense `R4` repairs

The audit [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
Sec. 9 lists seven repairs (its verdict rows group them as six under items
3 and 5 plus one minor). I compared the pre-repair note on
`origin/optimal-noisy` (`b4810fe`) with the repaired note at `62c0b7f`
commit `dff8e52`, and re-derived each arithmetic claim in my exact block D.

1. **Mesh exponent. APPLIED and correct.** Step 4 now rounds at `2^{-a0}`
   with `a0 = ceil(log2(10^4 n2 D))`, separate from the Bernstein exponent
   `a = u + 2L + 8`. My block D checks `2^a0 >= 10^4 n2 D`, minimality of
   `a0`, `sqrt(D) 2^{-a0} <= 1/(10^4 n2)`, and the audit's counterexample
   `2^{u+2L+8} < 10^4 n2 D` at `u = 3, L = 2, n2 = 10^6`. `a0 = O(log n)`
   follows from `D <= n/4`.
2. **`N* >= 1`. APPLIED and correct.** The proof gives two rotation
   classes in `C_506` (`A^{L-1}C`, `A^{L-1}G`), so a read-free estimator
   has error at least `1/2 > 1/8`. My block E re-checks primitivity,
   distinctness and the singleton fibre for `L = 2..6`.
3. **`B = L`. APPLIED and correct.** The reconstructible prefix is the
   singleton `{h}`, `#553`'s per-pair bound is vacuous, and the row-sum
   certificate is trivial. The note now says this explicitly.
4. **Sparse `c`. APPLIED and correct.** The verifier takes `c` as a sparse
   list (support at most `|g|`), so no `4^L` vector is materialised. The
   wording is now "accepts every emitted pair", not "exactly".
5. **`F*` work witness. PARTIALLY correct.** The factor-16 correction and
   the direction are right: `K <= 2L V^{L/2}` gives
   `4^L/K^4 >= (4/V^2)^L/(16 L^4)`, and `nL >= C_U 64^4 K^4 u` gives
   `D/(nL) <= D/(C_U 64^4 K^4 u)`, with `D/(nL) = 1/(4L)` at `n = 4D`. My
   block F checks both exactly. The **replacement** witness, however, says
   "on a dense truth `h <= U` the verifier is reached" at `n = 4D`. This
   does not hold: `R4 = {h >= K4}`, and at `n = 4D`
   `K4^4 >= D K L` while `U^4 <= 4DL/(C_U u)`, so
   `K4^4/U^4 >= 6144 K > 1`; my block F verifies `K4 > U` for every
   `L = 2..100` (at `u = 3`, the best case for `U`). Hence no truth of
   `R4` at `n = 4D` has `h <= U`, and the claimed guard-passing witness is
   not established. The divergence conclusion itself is unaffected: the
   `C0(L)` divergence is independent (the audit says so explicitly), and
   the `D^2 L` verifier term is sourced from `short-read-long-genome-506.md`
   Sec. 3.3. The witness needs a different `n` (large enough that
   `U >= K4`) or a different argument.
6. **`L >= 2` in the verdict table and ledger. APPLIED.** Row 1 and the
   ledger question now say every `L >= 2`.
7. **Minor: `O(L)` bits and `K >= 6L/5`. APPLIED.** The powers are stated
   to have `O(L)` bits, and the dense verifier's block A now checks
   `5K >= 6L` for `L <= 6` directly and `V^7 >= (6/5)^2` for the
   monotonicity step. My block H independently checks `5K >= 6L` for
   `L = 2..120`.

**Nothing new claimed.** The repaired note keeps its two theorems and the
same `C0 = 2^42`; the changes are the repairs above plus supporting text.
The only count discrepancy is that the status line says "All six repairs"
while the audit's Sec. 9 lists seven (the seventh is the audit's "minor").
All seven are in fact applied.

## 2. Item 2: `VERIFY_u`

### 2.1 Work per tag and for the core

The envelope (step 1) rejects before any payload is read, using saturated
length fields, so a certificate whose declared `|g|` exceeds
`n + L + 1` costs `O(1)`. On `n >= L`, `(n+L+1)L <= 3nL` (my block C).
The shared core is `O(|g| L) = O(nL)` by sliding the `L`-window over `g`.
For the tag checks:

| tag | check | work | source check |
|---|---|---|---|
| 0 `STRUCT` | core only | `O(|g| L)` | Lemma 2.1 |
| 1 `R1` | block test | `O(nL)` | header first (`J <= min(Bcap,Kguard)`), `J^2 L <= Bcap^2 L <= nL` |
| 2 `R2-A` | block test | `O(nL)` | same, `Bcap` constant 1000, dynamic `Bcap(n,L,u)` |
| 3 `R2-B` | block test | `O(nL)` | same, constant 4000 |
| 4 `R2-C` | block test | `O(nL)` | same, constant 30000 |
| 5 `R2-D` | tiered block test | `O(nL)` | same, piecewise constant |
| 6 `NP` | one-defect structure | `O(L)` | uses only `n`; `L <= n` |
| 7 `ACAG` | spectrum parse, pair vector, balance, uniqueness | `O(nL)` | all steps `O(nL)` |
| 8 `EULER` | unique realization | `O(nL)` | spectrum `O(nL)`, enumeration work-guarded |
| 9 `ALIGN` | spectrum match, R1 rigidity | `O(nL)` | input-independent bound for every `n >= 1` |

I re-derived the `J^2 L` bound because it is the one place where a fixed
cap would break `O(nL)`: for tags 1-5, `Bcap` is the dynamic
`max{L, max{b : c b^4 u <= nL}}` (`c` one of 1000, 4000, 30000, 10^8), so
`Bcap^4 <= nL/c`, hence `Bcap^2 <= sqrt(nL)` and, since `L <= n`,
`J^2 L <= Bcap^2 L <= L sqrt(nL) <= nL`. The header check `J <= Bcap`
precedes the `J^2 L` loop in each note (e.g. `r1-length-composite` Sec. 3.4,
`r2-length-composite` Sec. 3.4, `r2-gamma-band` Sec. 3.1). The note's
display `Bcap^4 <= nL/u` implies the same bound. The `m'` simulated reads
cost `m' L <= n` (guarded), and all count fields are header-checked.

Theorem 2.2 is therefore correct, with the caveat that it is a transfer
from the audited branch work sections rather than a fresh bit-level
accounting. Word-RAM bit costs of the `O(L)`-bit powers fit `O(nL)`:
with `L <= n` and word size `Theta(log(nL))`, an `O(L)`-bit operation is
`O(L^2/log^2(nL)) <= O(nL)` word operations, and only `O(log L)` of them
are needed.

### 2.2 Acceptance and rejection (Definition P/V)

- Theorem 3.1: an emitted certificate carries the branch's fixed tag and
  `c = spectrum(g)`, so the core accepts, and the branch's own verifier
  accepts by its `(P-complete)` clause. Correct.
- Corollary 3.2: `(P-complete)` and `(P-sound)` transfer because the
  output event and the accepted-certificate event coincide for that
  branch's tag. Correct.
- The "otherwise" direction is stated correctly: rejection of malformed
  certificates or non-emission, not rejection of wrong words.
  `VERIFY_u` is not sound (tag 0 accepts every spectrum-consistent
  `(g,c)`, including a wrong `g`), exactly as Definition V allows. Each
  branch keeps its own `(P-sound)` clause.
- The finite verifier only exercises the core (`STRUCT`) on small cases;
  tags 1-9 are not exercised. Their acceptance/rejection is the branch
  notes' audited verifier behaviour, not re-checked here.

## 3. Item 3: non-fitting branches and `L < 400`

**`F*` and the short-read branch.** Both specified verifiers evaluate the
coordinate test `|N_y - n q_g(y)| <= A sqrt(n q_g(y)) + A^2` over every
`y in {A,C,G,T}^L`; the short-read branch's code takes
`max_y` over all `D` words. `4^L > L^2` at `n = L` (my block I), so those
implementations are not `O(nL)`-uniform. The caveat is that the
predicate itself is decided by the at most `n` observed words: when
`N_y = 0` the inequality holds automatically since the right side is
non-negative. So the `Omega(D)` statement is about the specified
all-window loop, not about the predicate; an `O(nL)` tag carrying the same
coordinate test is not excluded by the argument (the real obstruction is
computing `q_g`, which the note also flags as `O(D^2 L)` or `O(D |g| L)`).
The note hedges this ("as specified", "no shortcut is proved", "not a
lower bound against all possible verifiers"), but the verdict-table
phrase "do not fit any `O(nL)`-uniform tag" is stronger than what is
proved; "their specified verifiers do not fit" is the supported
statement.

**`L < 400` coverage.** `G*` covers `R4` at every `L >= 2` (dense note
Theorems 5.1/6.1; the audit confirms `F*` is no longer needed for `X6'`).
`W_R1` and `H_gamma3` are empty below `L = 400`, so at `L < 400` the
unconditional composition covers exactly `R4`. The short-read branch's
home classes `R0`-`R3` at `L < 400` are not covered by this composition
because its verifier does not fit; they remain conditional on
`X7'`-`X10'`. The note says exactly this in Sec. 5, and the audit's
statement that the short-read branch is itself `O(nL)` with
`C0 = 2^4096` is not contradicted: the issue is the shared verifier, not
the branch. **Honest as stated.**

## 4. Item 4: the composition theorem

### 4.1 Constants

All recompute exactly (my block A):

- `125 * 1.4 x 10^13 = 1.75 x 10^15 <= 2 x 10^15 = C`;
- `(4/3) G / c_B = (4/3) 10^9 * 52500 = 7 x 10^13 <= C`;
- `4 G_= / c_= = 4 * 10^5 * 10^8 = 4 x 10^13 <= C`;
- `125 * 2^42 = 5.5 x 10^14 <= C`; `10^8 <= C`; `1 <= C`;
- `C_BL = 3 x 10^14 = 125 * 2.4 x 10^12`, and it covers
  `125 * 2 x 10^12` and `4 x 10^13`.

The branch table's `C_0` and `c_q` match the cited notes at the quoted
statements (`G*`: dense `C0 = 2^42`; `B_R1*`: `10^8`, `215040000`;
`B_gamma3`: `10^13`, `1.4 x 10^13`). The `G' <= 10^9` envelope holds for
`B_gamma2` (30000) and `B_gamma3` (10^8) since `(u+1)/ti <= 8/3` for
`ti >= 3`, `s <= 4`. `G_= = 10^5` covers the `B = L` coefficients
(14000, 24000, 3150) because `t + ln L <= ti + b`.

### 4.2 `t >= 3`

`0 < delta <= 1/8` gives `t = log2(1/delta) >= 3` exactly (my block B), so
there is no `t < 3` case in scope; the note's assumption is honest rather
than an exclusion. `ti = ceil(max(3,t)) = ceil(t)` and
`ti <= (4/3)t` for `t >= 3`.

### 4.3 Minor points

- **Integer ceiling.** `N*` is an infimum over real `n`, while `N_A` is a
  least integer read count. The theorem proves error `<= delta` for every
  `n >= C N*`, hence `N_A <= ceil(C N*) <= C N* + 1`. Since `N* >= 1`
  (dense repair 2), this gives `N_A <= (C+1) N*`, not literally
  `N_A <= C N*`. The note does not mention the rounding; the constant is
  unaffected at the level of "absolute constant", but the stated equality
  with `C` is exact only up to the `+1`.
- **V-branch `c_q`.** The alignment note justifies
  `c_V = 2 x 10^12` by `14000 * (5/4) * 10^8 = 1.75 x 10^12`, i.e. by
  `u+1+ln L <= (5/4)(u+ln L)`. That step fails at `u = 3, L = 2`
  (`4+ln 2 > (5/4)(3+ln 2)`; my block G). The needed inequality is only
  `u + ln L >= 7/3`, which holds (`u >= 3`, `ln L >= ln 2 > 2/3`), so
  `14000(u+1+ln L) <= 20000(u+ln L)` is true and `c_V = 2 x 10^12`
  stands. The source's displayed sufficient condition is loose, not the
  constant.
- **Corollary 4.5 coverage.** At `B = L`, `H_V` contains only the
  `L <= 9` part: its other part is `(H) cap R1`, and `R1` forces
  `h > L`. The corollary is correct, but at `B = L` the V branch
  contributes only for `L <= 9`; the substantive `B = L` coverage is
  ACAG's (`L >= 1600`). The note's "partial result on `R0`" framing is
  honest, but the sentence "the fitting ones are the V-branch (full
  `B=L` class)" should not be read as V covering `H_V` at `B = L`.

## 5. Item 5: the conditional completion

`X6'` is discharged by the dense note (subject to item 1), so the open
set from composition3 Sec. 7.1 is `X7'`-`X10'`. The note adds the `R2`
band below `H_gamma3` (`R2 \ H_gamma3 = R2_open`) and the near-periodic
pieces. The `R2` band is exact: `H_gamma3` is a subset of `R2`, and
`B_gamma3` covers only `H_gamma3`.

The near-periodic sublist is **not complete in Theorem 4.6**: it names
the marginal band and the high-frequency total `>= 2` case, while
[near-periodic-decline-506.md](near-periodic-decline-506.md) Sec. 4 also
lists the `R2` concentration/bias control under selection (the total
`>= 2` case is itself "part of R2") and full `(P-sound)` for the route.
The same note's Sec. 5 records the full list ("the marginal band, the
high-frequency total `>= 2` case, the `R2` concentration/bias control, and
full `(P-sound)`"), so the omission is in the theorem's inline
parenthetical, not in the note's overall honesty. One more small point:
`H_q` as defined in Sec. 3.0 does not by itself force `h = L`, so
"`H_q subset R0`" relies on the near-periodic branch being a `B = L`
branch; that context should be stated.

With those repairs the list `X7'`-`X10'`, the `R2` band, and the
near-periodic pieces is exact and complete for the conditional statement,
which is explicitly conditional and claims none of them.

## 6. Item 6: verifiers

Both scripts run on Python 3 and pass:

- `verify_506_shared_verify_composition.py`: `block A`-`H` pass,
  `shared-verify composition checks passed (208096 checks)`;
- `verify_506_dense_long_read_sound.py`: `block A`-`J` pass,
  `dense-long-read soundness checks passed (58803 checks)`.

Exact blocks use integers and `Fraction`s; block H of the shared verifier
and block G of the dense verifier are labelled Monte Carlo corroboration.
Minor: the shared verifier's block B uses `math.ceil` and its block C
uses `math.log`, and the dense verifier's block C uses `math.log`
(`b <= 3 ln L`); these are float evaluations inside blocks described as
exact. The underlying inequalities are true and can be checked exactly
(`2^b <= L^3`); my audit script avoids floating point entirely. The
dense verifier's docstring also says "blocks A-F and H-K" while the
blocks are `A`-`J`.

## 7. Item 7: merge safety

At the newest fetched tip `origin/optimal-noisy = 763a5167`:

- `git merge-tree --write-tree origin/optimal-noisy 62c0b7f` exits `0`
  (clean merge);
- `git rev-list --merges origin/optimal-noisy..62c0b7f` is empty, and the
  range contains six non-merge commits (`dff8e52` through `62c0b7f`);
- the branch changes only four files
  (`dense-long-read-sound-506.md`, `shared-verify-composition-506.md`
  and their verifiers), disjoint from the commits added to
  `origin/optimal-noisy` since the merge base `b4810fe`;
- `main` is an ancestor of `origin/optimal-noisy`, and the branch
  introduces no merge of `main`.

The audited branch was not edited by this audit.

## 8. What this audit does not do

It does not re-audit the branch notes it relies on, does not re-derive
their statistical proofs line by line, does not formalize anything in
Lean, and does not claim milestone 2 or any lower bound. The analytical
claims of the audited note that are not finite arithmetic are checked by
re-reading and re-derivation, not by machine.

## Ledger

* **Question.** Are the dense `R4` repairs applied correctly, is
  `VERIFY_u` one fixed deterministic `O(nL)` verifier with the required
  acceptance behaviour, which branches do not fit, and does the rebuilt
  selector composition give `N_A <= C N*` with the stated absolute
  constants on `R4 u W_R1 u H_gamma3` (and `C_BL` at `B = L`),
  conditionally on the named open obligations?
* **Result.** Yes to the central claims, with local caveats. All seven
  repairs are applied; repair 5's replacement witness is not established
  (`K4 > U` at `n = 4D`), though the corrected inequality and the
  divergence conclusion stand. `VERIFY_u` is fixed, deterministic and
  `O(nL)` per tag and for the core, and the `(P-complete)`/`(P-sound)`
  transfer is correct. `F*` and the short-read branch do not fit the
  shared verifier as specified; `G*` covers `R4` at all `L >= 2` and
  `R0`-`R3` below 400 stay conditional. The constants
  `C = 2 x 10^15`, `C_BL = 3 x 10^14` recompute exactly, and `t >= 3` is
  automatic. Minor unaddressed points: the `+1` integer ceiling in
  `N_A <= C N*`, the loose `5/4` step in the V-branch constant (the
  constant is true), and the missing near-periodic `R2` item in
  Theorem 4.6's inline list.
* **Epistemic class.** Independent audit: re-derived arithmetic, exact
  finite checks, documentary cross-checks against audited sources. No new
  estimator, no Lean, no lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  oriented uniform-start common-length reads; primitive circular truths
  with singleton own-length spectrum fibre; `N*` with a comparator that
  knows `B` but not `h`; Definition P with Definition V; the audited
  branch statements at their quoted scopes.
* **Evidence.** The audited note and verifiers at `62c0b7f`; the audit
  records and branch notes at `origin/optimal-noisy = 763a5167`; the
  re-derivations of Secs. 1-7; `verify_506_shared_verify_composition_audit.py`
  (43501 exact checks); the merge-tree and merge-commit checks of Sec. 7.
* **Failed approaches.** Treating the all-window loop as a lower bound on
  the coordinate-test predicate (only observed words can fail it).
  Assuming `K4 <= U` at `n = 4D` for the dense `F*` witness. Using the
  source's `5/4` step at `u = 3, L = 2`. Reading "six repairs" as the
  audit's full list. Reading Corollary 4.5 as V covering `H_V` at
  `B = L`.
* **Recommended next packet.** (i) Repair or drop the `D^2 L` witness in
  the dense note and re-audit the repaired lines. (ii) Add the
  near-periodic `R2` concentration/bias obligation to Theorem 4.6's list.
  (iii) Address the `N_A <= C N*` integer ceiling explicitly.
  (iv) `X7'`/`X9'`/`X10'` branch work with certificates fitting the
  shared verifier.
* **Branch and commit.** `research/506-s49-vsaudit-20261212`, based on
  `origin/optimal-noisy` (`ba6a9cd6` at creation; newest tip
  `763a5167` checked for merge safety); this note and its verifier are
  committed on it (signed).
