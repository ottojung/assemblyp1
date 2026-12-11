# Independent audit of the end-to-end composition note (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-compaudit-20261211`. The auditor wrote neither the audited
note nor any of the sources it cites. The audited object is
`docs/research/composition-506.md` together with
`docs/research/verify_506_composition.py` at commit `237dd25` of
`origin/research/506-s49-compose-20261211`. The audited branch was not
edited. Every source cited by the note was read on `origin/optimal-noisy`
at `56da509`, with its audit where one exists. This audit settles no
milestone, supplies no estimator, proves no lower bound, and makes no Lean
claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly
`epsilon = 1/20` symmetric substitution).

Companion finite verifier:
[`verify_506_composition_audit.py`](verify_506_composition_audit.py)
(standard library only; exact integer and rational arithmetic). It is an
independent re-implementation: it does not import the audited composition
verifier or any branch verifier.

## 0. Verdicts

| Item | Question | Verdict |
|---|---|---|
| 1 | Target `T` is exactly the #506 5% target of the goal note | **PASS with stated repairs** (comparator's knowledge; `N*` upper-bound wording) |
| 2 | `X1`-`X5` are proved as cited and the re-derived steps are correct | **PASS with stated repairs** (integer-exponent dispatch; full-read gate; minor citations) |
| 3 | Theorem 3.1 follows from `X1`-`X10` | **PASS with stated repairs** (constant bookkeeping; branch-count cap; the theorem itself is valid) |
| 4 | `X6`-`X10` statuses are accurate against the audited notes | **PASS with stated repairs** (`X10` omits an independently audited `O(nL)` `B=L` decoder) |
| 5 | Ranking of the open lemmas by blocked width is sensible | **PASS with stated qualifications** (the proxy is applied inconsistently to `R4`; the order is still a sensible heuristic) |

The audited note's own verifier passes unchanged:
`python3 docs/research/verify_506_composition.py` prints
`OK: 214803 composition checks passed` (run as a consistency check only).

## 1. The target `T`

### 1.1 What matches the goal exactly

The following parts of `T` agree with
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):

* the benchmark class `C_506(L)`: primitive circular DNA words of unknown
  length `h >= L >= 2` with a singleton own-length `L`-spectrum fibre,
  branching allowed;
* exactly `epsilon = 1/20` symmetric substitution, oriented reads, `n` iid
  uniform starts, common read length `L`;
* the estimator is length-blind: it receives neither `h` nor `B`;
* both quantifiers: one estimator for every `L >= 2`, every `B >= L`, every
  `0 < delta <= 1/8`, every truth with `|S| <= B`, and every
  `n >= C N*(B,L,delta)`;
* `O(N*)` reads (a constant multiple, not a sharper rate);
* worst-case word-RAM `O(nL)` for `n >= 1`, `O(nL+L)` at `n = 0`, with
  words of `Theta(log(nL+2))` bits, including preprocessing, guards,
  confidence decoding and output.

These are the scope-lock requirements, and the note keeps them.

### 1.2 Repair 1: the comparator may not know `h`

Section 1.2 defines `N*` as "the same supremum/infimum without the
length-blindness and runtime restrictions (the comparator may know `B, h`
and `delta` and has unbounded computation)". The goal note allows the
randomized competitor to know `B`; it does not give it `h`. Section 1.1 of
the same note says "The comparator in `N*` may know `B`", so the `h` is an
internal slip as well.

Corrected statement:

> `N*(B,L,delta)` is the infimum over (possibly randomized, computationally
> unrestricted) estimators that may depend on `B, L, delta`, of the
> supremum over truths `S in C_506` with `|S| <= B` of the error
> probability. The comparator may know `B`, not `h`.

Why this is not cosmetic: the adjacent-length lower bound `X5(2)` is proved
from two truths of different lengths, `A^{B-2}C` and `A^{B-1}C`. An
estimator told `h` can tell the two apart with no reads at all. Thus the
lower bound `c_B B^4 t/L` is a statement about the `h`-unknown minimax
problem, and `X5(2)` would not be available under the literal
`h`-known definition. The target is harder (or at least different) under
the slip, but the proof of `X5(2)` does not support it.

### 1.3 Repair 2: `B > L` is not settled uniformly

Section 1.4 says "The two boundary scales `B > L` and `B = L` are settled
to constant factors" and then records the uniform `B > L` upper bound as
open. The accurate statement is:

* `B = L`: `N*(L,L,delta) = Theta(L(t+ln L))` uniformly in `L`, proved both
  ways and audited;
* `B > L`: for each fixed `L`, `N*(B,L,delta) = Theta_L(B^4 t/L)` from the
  recorded lower bound and the dense-split upper bound; the constants are
  not uniform in `L`, and a uniform-in-`L` upper bound is open.

This is exactly what `nstar-scale-506.md` §5 records. It does not affect
`T`, because `X5` only needs the lower bound at `B > L` and the two-sided
bound at `B = L`.

### 1.4 Verdict

**PASS with stated repairs 1-2.** The mathematical target is the #506
target; the repairs are to the definition of the comparator and to one
sentence of the yardstick summary.

## 2. `X1`-`X5` and the steps the note re-derives

### 2.1 `X1` (dispatch): the integer-exponent mismatch

The core statement is sound and is the audited one: under
`n >= C N*(B,L,t)`, if `B > L` then the ceiling `U` is at least `B`, and if
`U < L` then `B = L`. The audit of `coverage-selector-audit-506.md` §6.1
confirms this, and confirms the repair the composition note quotes: the
dense `C N*` branches cannot be paid from the lower bound `c_B B^4 t/L`;
they are affordable directly at the true ceiling `B`.

There is one unstated factor. The algorithm of §2.2 computes

```
U = max{u : G u^4 ti <= nL},   ti = ceil(max(3,t)),
```

while `X1` is stated with the real `t`:

```
U = max{u : G u^4 t <= nL}.
```

Since `ti >= t`, `U_ti <= U_t`. The implication `n >= G B^4 t/L => U >= B`
is true for `U_t`, but not for `U_ti`. A concrete instance (checked in the
companion script):

```
L = 2, B = 3, G = 1, t = 31/10, ti = 4, n = 126.
n >= G B^4 t / L = 125.55, but G B^4 ti = 324 > nL = 252,
so U_ti = 2 < B = 3, while U_t = 3.
```

The repair is one of:

* require `C c_B >= (4/3) G` (then `n >= G B^4 ti/L`), or
* compute `U` with any integer exponent at most `t` (for example
  `floor(t)` saturated at 3) rather than `ti`.

The same factor is needed for the gates `U >= K4` and `U >= K`. With the
repair, `U_ti >= B >= h` and the gating argument is correct. This is a
repair to the note's proof, not to the dispatch idea. (The audited
verifier's toy uses `B = 10 < L = 100`; it illustrates the implication
`N*(B) <= n` does not give `N*(U) <= n`, and is not a benchmark instance.)

### 2.2 `X2` (confidence conversion, union bound, `N*` stability)

The three parts are correct:

* (a) `ti = ceil(t)` gives `2^-ti <= 2^-t` and, for `t >= 3`,
  `ti <= t+1 <= 4t/3`;
* (b) `k 2^-(t+s) <= 2^-t` when `2^s >= k`, and `(t+s)/t <= 7/3` for
  `t >= 3`, `s <= 4`;
* (c) five independent runs at `N*(B,L,t)` and a majority vote fail with
  probability at most `binom(5,3) 2^{-3t} = 10 * 2^{-3t} <= 2^{-(t+2)}` for
  `t >= 3`; iterating gives `N*(B,L,t+s) <= 5^{ceil(s/2)} N*(B,L,t)`.
  Since `s <= 4` in the composition, `5^{ceil(s/2)} <= 25`.

Two small remarks. The majority proof is written for an attained
`N*(B,L,t)`; if one insists on the infimum, take an estimator at
`N* + eta` and let `eta -> 0`, which changes no constant. The note's
verifier block `[4]` prints `N*(t+2)<=5N*(t)` but only checks the
arithmetic ingredients, not the minimax statement; that is a label on a
finite check, not a proof claim.

### 2.3 `X3` (certified selector)

The statement is correct from Definition 3.1. The audited repair is used:
the branch scale is evaluated at exponent `t+s`, not `t`
(`coverage-selector-audit-506.md` §6.2). The work bound `O(|F| nL)` is
`O(nL)` for a fixed family. This lemma supplies no certified branch.

### 2.4 `X4` (regime partition)

The five sets partition `{h : h >= L}` by the ordering
`L < 6L/5 <= K < K4`. The ordering `K >= 6L/5 > L` is
`selector-composition-506.md` Lemma 3.1, audited PASS in the coverage
audit §3; `K4 >= 64K > K` is by definition. The boundary conventions are
correct, including the `L = 5` coincidence `K = 6 = 6L/5`, where `R2` is
empty and `h = 6` lies in `R3`. The companion script re-checks the
partition and the boundaries for `L = 2..300`.

### 2.5 `X5` (the `N*` yardstick)

Items 1-4 are correct as stated, with the following evidence labels:

* item 1 (monotonicity in `B`) is immediate from the growing truth class;
* item 2 (`B > L` lower bound) is `bounded-defect-all-lengths-506.md` §7.
  Its derivation is for `delta = 2^-t`, but with
  `t = log2(1/delta)` the binary-testing step reads
  `n KL >= ln(1/(4 delta)) = (t-2) ln 2 >= (t/3) ln 2` for `t >= 3`, so the
  real-`t` form holds with an absolute constant. The Lean companion
  `noisy5-channel-algebra-lower-506.md` is kernel-checked for finitely
  supported `Feasible5` comparators at `B > L`; its packaged
  `Nstar5_lower` form is conditional on an existence proof, and the
  composition's §7 records that correctly while `X5`'s citation does not;
* item 3 (`B = L` sandwich) is `full-read-nstar-sharp-506.md` §0, audited
  PASS in `full-read-nstar-sharp-audit-506.md` §0 for the single-strand
  oriented read law. The audit's double-strand caveat is outside the scope
  lock, which fixes oriented reads;
* item 4 follows: `b = ceil(log2 L)` satisfies `2^b < L^2` hence
  `b <= 3 ln L`, and `N*(B,L) >= N*(L,L) >= 10^{-8} L(t+ln L)`.

The uniform-in-`L` upper bound `N*(B,L) <= C B^4 t/L` for `B > L` is indeed
open and is not needed, as the note says.

### 2.6 Verdict

**PASS with stated repairs** (the `ti`/`t` dispatch factor and the
full-read gate; see §3). All five lemmas are supported by the audited
sources at the corrected statements.

## 3. Theorem 3.1

### 3.1 Does it follow?

Yes, with the repairs below. The structure is sound:

* by `X4`, `h` lies in exactly one regime, and the corresponding `Xi`
  supplies a certified branch whose `H_q` contains `S`;
* by the choice of `C`, the branch's sample scale is at most `n`;
* by the dispatch, the branch is scheduled;
* by the selector `X3` and the union bound, the total error is at most
  `delta`;
* the work is a fixed number of `O(nL)` calls plus `O(nL)` dispatch and
  output.

There is no circularity with `N*`: `N*` is an external minimax quantity,
the branch scales are assumed to be `c N*` by `X6`-`X10`, and the dispatch
uses only the lower bound `c_B B^4 t/L`.

### 3.2 Repairs

1. **Full-read gate.** The proof says "at `B = L` the full-read family
   always runs" and attributes this to `X1`. `X1` says nothing about the
   gate `n >= G_= L(ti+b)` of §2.2. The gate follows from `X5(4)` and
   `ti <= 4t/3`: `L(ti+b) <= (4/3) L(t+b) <= (4/c_=) N*`, so
   `C c_= >= 4 G_=` suffices. This must be added to the choice of `C`.
2. **The constant `C`.** The proof displays only
   `C >= 25 * (4/3) * c_q`. It must also satisfy `C c_B >= (4/3) G`
   (§2.1), `C c_= >= 4 G_=` (item 1), and the selector's exponent overhead.
   The assertion "A single absolute `C` therefore exists" is true, but the
   displayed lower bound is incomplete.
3. **Branch count.** The proof uses `k <= 16`. The pseudocode has at most
   six top-level calls, but `FULLREAD` and `NEARFULL` are families whose
   sub-branches are not enumerated, so `k <= 16` is an asserted design cap,
   not derived from §2.2. This is not fatal: for any fixed `k` the union
   bound gives an absolute `(t+s)/t` and an absolute `5^{ceil(s/2)}`, so
   only the numbers `7/3` and `25` would change. The note should either
   enumerate the calls or state the cap as a design invariant.
4. **Work.** The accounting in §2.4 is correct under the guards
   `n >= L`: `K` costs `O(L^2)` word operations (`O(nL)`), `U` costs
   `O(log n)` saturated `O(1)`-word operations, a fixed number of branches
   and verifications cost `O(nL)`, and the output costs `O(n+L)`.
   One consistency point: `X10`'s supporting list includes `O(nL log L)`
   decoders (two-defect pair counts, pair-class decoding). Definition 3.1
   requires the scheduled branch itself to be `O(nL)`, so those cannot be
   the `X10` branch; they are supporting results only. The note labels
   them as such, but the distinction should be explicit.

### 3.3 Verdict

**PASS with stated repairs.** The implication `X1-X10 => T` is valid; the
constant is absolute; the work is `O(nL)`; the displayed proof needs the
bookkeeping repairs above.

## 4. Statuses of `X6`-`X10`

The statuses are accurate in kind against the audited sources:

* **`X6` (dense, `R4`).** Correctness on `H_q` for `h >= K4` from the
  audited `#551`/`#553` dense-prefix notes; `#553` is audited PASS
  conditional on the audited `#550`/`#551` results. All-input soundness is
  **OPEN**: the prefix certificate controls risk for hypotheses in the
  reconstructible prefix, and no argument was found that a spurious
  certificate cannot verify outside the dense class. This status is
  accurate.
* **`X7` (dense intermediate, `R3`).** `(D)+(A)-(E)` at
  `C_Q h^4 t/L`, deterministic, `O_Q(nL+L)`, from
  `monotone-lap-certificate-506.md`, independently audited PASS. The
  complement and a selector certificate are **OPEN**. Accurate.
* **`X8` (middle band, `R2`).** `W_band` (`L >= 400`,
  `WinSep(2/5 - 1/L)`) at `192 B^4 t/L` in `O(nL)`, from
  `middle-band3-clustering-chernoff-506.md` Theorem 6.1, audited PASS with
  repairs. The composition records the two repairs that matter for the
  positive (amplification with `g = t` or the sharper per-copy failure;
  `q2` rate `0.09803...`). The audit also fails Remark 3.4a and the covering
  formula `(r+1)L - rh`; neither is used by the `X8` positive, and the
  composition's "residual and certification OPEN" covers the consequence.
  Accurate.
* **`X9` (near-full, `R1`).** Several audited subclasses are listed, the
  `(C)` branch is correctly marked unaudited, and no selector is claimed.
  Accurate. Minor omissions: the `separated-alignment-506.md` §3 candidate
  list (coverage row P8) and the sparse-lag/bounded-defect branches (which
  the pseudocode schedules and §2.3 mentions) are not repeated in the `X9`
  list.
* **`X10` (`h=L`).** Every listed item matches its audited scope, including
  the rejected `h>L` clause of the pair-count theorem, the rejected
  deterministic length test, the corrected Bernstein coefficients
  `101.591 L`/`197.608 L`, the audited pinning theorem for block words, and
  the rejected Cramer-Rao floor. All-input certificate soundness is
  **OPEN**. Accurate, but incomplete:

### 4.1 A proved result the note missed

`linear-time-full-read-decoder-506.md` and its audit
`linear-time-full-read-decoder-audit-506.md` are on `origin/optimal-noisy`
(the tip `56da509` points the note at the audit). The audit's verdicts
`A1`-`A5` are **PASS**. The note proves (Theorem A):

> at `n = ceil(14000 L(t+ln L))`, a deterministic length-blind estimator
> runs in worst-case `O(nL)` word-RAM time and `O(L)` words and, with
> probability `>= 1-delta`, recovers every exact cyclic `k`-mer count,
> `k = min(9,L)`. It decodes every primitive truth when `L <= 9`, and every
> `k`-mer-rigid truth for any `L`.

Since `14000 L(t+ln L) <= 15000 L(t+ln L)` and
`N*(L,L) >= 10^{-8} L(t+ln L)`, this is a competitive `O(nL)` `B=L`
branch on a genuinely broad subclass, and it belongs in `X10`'s list.
The composition's sentence "No `O(nL)` decoder is known for all primitive
length-`L` words" remains true; "the missing piece is an `O(nL)` algorithm
at that scale" should read "an `O(nL)` algorithm for all primitive words at
that scale", since such algorithms are known on the rigid subclass and for
`L <= 9`.

The same note also proves fixed-placement pair counts in `O(nL)` time at
`O(L^2(t+log L))` reads (Proposition C, audited PASS with repairs). That
is not at the sharp scale, but it is another `O(nL)` positive.

### 4.2 Verdict

**PASS with stated repairs.** No status claims more than its audit supports,
and no audited negative is upgraded. The `X10` subclass list omits the
audited linear-time `B=L` k-mer decoder.

## 5. The ranking

The width counts in §6.1 are exact for `L = 30` and `L = 100`
(`R0 = 1`, `R1 = 5/19`, `R2 = 31/1303`, `R3 = 219340/21867594310228968`),
and the order `R3 > R2 > R1 > R0` by finite width is clear.

Two qualifications:

1. **The proxy is applied inconsistently at `R4`.** The stated criterion is
   the width on which no *certified* `O(nL)` branch covers the truth. No
   branch in the repository is certified in the sense of Definition 3.1,
   so `R4` has infinite blocked width and `X6` would rank first, not last.
   The table instead counts "correct on a subclass" as coverage for `R4`
   ("DENSEPREFIX (on subclass)") while ranking the other regimes by their
   open residuals. The note labels the ranking a proxy that "counts
   lengths, not truths or hardness" and adds the alternative
   boundary-criticality order, in which `X10` is first; so this is a
   qualification of a heuristic, not a mathematical error.
2. **`K4 - K`.** The claim `K4-K ~ (DKL)^{1/4}` holds only when the fourth
   root dominates `64K`, which first happens at `L = 18` (checked in the
   companion script). For `2 <= L < 18`, `K4 = 64K` and `K4-K = 63K`.

**Verdict: PASS with stated qualifications.** As a prioritization heuristic
(`R3` first, then `R2`, `R1`, the sharp `R0` boundary, and the largely
proved `R4`), the ranking is sensible.

## 6. What this audit did not do

* It did not re-audit the proofs of the cited notes; it used the audits'
  corrected statements and checked the composition's use of them.
* It did not attempt a Lean formalization.
* It did not supply, improve or disprove any branch of `X6`-`X10`.
* It makes no claim of milestone completion or of a general lower bound.

## 7. Finite verifier

`python3 docs/research/verify_506_composition_audit.py` checks, with exact
integer/rational arithmetic:

1. `K` minimality, `K > L`, `5K >= 6L`, `K < K4`, the partition and every
   boundary for `L = 2..300`;
2. the dispatch implication at an integer exponent over a grid;
3. the `ti`/`t` counterexample `L=2, B=3, t=31/10, n=126` and the `4/3`
   repair;
4. `ceil(t) <= 4t/3`, the union bound for `k <= 16`, the overhead `7/3`,
   `5^{ceil(s/2)} <= 25`, and the five-run majority arithmetic;
5. `2^b < L^2`, `B^4 >= L^4`, `B^4/L >= L^3`, and the `15000` rounding;
6. `K4` against both defining conditions, its minimality, and the `L = 18`
   crossing where the fourth root first dominates `64K`;
7. the ranking widths;
8. finite instances of the omitted `B=L` decoder: at `h=L` the `L`-mer
   multiset determines the rotation class for all DNA words `L <= 5`, and
   the fixed-width block obstruction for `k <= 4`.

Recorded output 2026-12-11:

```
[1] regime thresholds and partition
[2] dispatch at an integer exponent
[3] real-t / integer-t mismatch and the 4/3 repair
[4] confidence conversion, union bound, amplification
[5] X5 sample-scale comparisons
[6] K4 versus 64K and the fourth-root condition
[7] ranking width counts
[8] omitted B=L k-mer decoder: finite instances
OK: 15920 composition-audit checks passed
```

The computations are evidence for the finite instances only; the
unbounded statements are the arguments above.

## 8. Ledger

**Question.** Is the end-to-end composition note correct: is `T` the #506
5% target, are `X1`-`X5` proved, does Theorem 3.1 follow from `X1`-`X10`,
are the `X6`-`X10` statuses accurate, and is the ranking sensible?

**Result.** The composition is sound in structure and its central
reduction is valid, with stated repairs. `T` matches the goal except that
§1.2 lets the comparator know `h` (the goal and §1.1 say `B`); if taken
literally, the adjacent-length lower bound `X5(2)` would fail, so the
definition must be read as the goal's. The algorithm's dispatch uses
`ti = ceil(t)` while `X1` is stated with `t`, requiring a `4/3` factor in
`C` (concrete counterexample `L=2, B=3, t=31/10, n=126`); the full-read
gate needs `X5(4)` and `C c_= >= 4G_=`, not `X1`; and the displayed
constant in Theorem 3.1 is incomplete though an absolute constant exists.
The branch-count cap `k <= 16` is asserted rather than derived. The
`X6`-`X10` statuses are honest: nothing is overclaimed and the audited
negatives are respected, but `X10` misses the audited `O(nL)` `B=L`
`k`-mer decoder (all truths `L <= 9`, all rigid truths) of
`linear-time-full-read-decoder-506.md` Theorem A. The ranking is a
sensible heuristic, though the "certified" criterion, applied literally,
would put the infinite `R4` first.

**Epistemic class.** Independent audit of an analytical composition note:
proof re-derivation, source/status reconciliation, and exact finite
arithmetic. The finite checks are evidence only. No Lean, no new estimator,
no lower bound, no milestone.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; `t >= 3`; the audited
sources at their stated scopes and the audits' corrected statements;
`N*` as in the goal note (comparator knows `B`, not `h`).

**Evidence.** `composition-506.md` and `verify_506_composition.py` at
`237dd25`; the audited sources on `origin/optimal-noisy` at `56da509`,
in particular `coverage-selector-audit-506.md`,
`full-read-nstar-sharp-audit-506.md`, `middle-band3-audit-506.md`,
`session49-decoder-pinning-audit-506.md`,
`linear-time-full-read-decoder-audit-506.md`,
`full-read-degeneracy-audit-506.md` and `nstar3-audit-506.md`; and
`verify_506_composition_audit.py`.

**Failed approaches.** Reading the `h`-known parenthetical as harmless: it
would invalidate the two-length lower bound. Deriving the `B>L` branch
affordability from the lower bound for dense `C N*` branches: already
refuted by the coverage audit's toy. Treating the full-read gate as part
of `X1`: it is a separate `X5`-scale condition. Taking `k <= 16` from the
pseudocode: the sub-branch families are not enumerated. Treating the
ranking's width proxy as a literal certified-width count: it would rank
`R4` first.

**Recommended next packet.** Repair the composition note: fix the `N*`
comparator sentence, state the `ti` dispatch factor and the full-read gate,
include the linear-time `B=L` decoder in `X10`, and enumerate or cap the
branch count explicitly. Then continue the milestone-2 front: a certified
`B=L` branch for the high-ambiguity core at `O(L(t+b))`, or an all-input
soundness argument for one existing branch.

**Branch and commit.** `research/506-s49-compaudit-20261211`; this note and
its verifier are committed on that branch.
