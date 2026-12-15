# Independent re-audit of the R-B1-R-B4 repairs in the branch-scale `H_SUM^eta` note (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent re-audit; overall PASS with three textual repairs
(R-R1-R-R3).** The four audit repairs are substantively correct: the
`M`-range of Theorem M-CONST is exactly `L <= Kb+2` (not `L <= (K+1)b`) and
the bound is explicitly `K`-parameterized, not the uniform `H_SUM`; the
`G` periodicity/magnitude repair, the `H_SUM` wording repair and the
upper-bound repair are verified. Three residual imprecisions are repaired
here: the `M+1` class-boundary count of Theorem BOUNDARY fails when the
hole lies strictly between two classes (R-R1), the replication accounting
of Corollary SANDWICH-CORR is short one factor `w = Theta(log L)` in
word-RAM units (R-R2), and two magnitudes in `§1.1` were stale (R-R3).
None changes a theorem, a constant or a conclusion; `H_SUM^eta`
computability remains **open** and no milestone is complete.

Session 50, 2026-12-15, branch `research/506-s50-hsumbranchreaudit-20261215`,
based on `origin/research/506-s50-hsumbranchaudit-20261215` at `d17ce7ed`
(the repair commit is `0806a84a`), with `origin/optimal-noisy`
(`bc56a343`) merged in (already an ancestor). The re-audited note is
[x10-r1-hsum-branch-506.md](x10-r1-hsum-branch-506.md) at `d17ce7ed`; the
audit is [x10-r1-hsum-branch-audit-506.md](x10-r1-hsum-branch-audit-506.md)
at the same commit; the original result was `e076c96` on
`origin/research/506-s50-hsumbranch-20261215`. **I wrote none of the
audited note, the audit, or the repairs.** Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion, no general lower bound.

The scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)`
for `n >= 1` including preprocessing and output).

Companion verifier of this re-audit:
[verify_506_x10_r1_hsum_branch_reaudit.py](verify_506_x10_r1_hsum_branch_reaudit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction
arithmetic; no randomness; no floating point in any decision; shares no
code with the note's or the audit's verifier). Recorded output:

```
[A] BOUNDARY OK; hole-inside corrections 5632; hole-between instances 2928; shared-boundary instances 10832
[B] M-CONST OK; 4108 counterexamples to 'L<=(K+1)b => M<=K' with L<=100; first (1, 3, 6, 2)
[C] SANDWICH rounding OK
[D] BLOCK-SUM counts OK; ML > L log2 L in 2554 cases, ML < L log2 L in 16920 cases
[E] partition facts OK
[F] magnitudes OK
[G] replication accounting OK (4 superlinear instances)
ALL PASS: 2366331 exact checks
```

## 1. Verdicts per item

| Item | What was checked | Verdict |
|---|---|---|
| (1) M-CONST statement, range and downstream sentences | `M = ceil((L-2)/b)`; `M <= K` iff `L <= Kb+2` iff `bK >= L-2`; `M <= K+1` and `(M+1)L <= (K+2)L` on `L <= (K+1)b`; exact counterexamples; every sentence that used the old range or the word "uniform"; gap map | **PASS** |
| (2) BOUNDARY text and hole correction | (i)-(iii) on exhaustive/patterned instances, both placements; hole inside a class and hole strictly between classes; `M+1` boundary count; Remark 2.1 | **PASS with repair R-R1** |
| (3) R-B2 wording, R-B4 wording, `BLOCK-SUM(b)` statement | rounding constant and exact recovery; `Theta(B0 n0)` factor; replication accounting in word-RAM units; both displayed bounds are upper bounds; precise problem statement and its two reductions | **PASS with repair R-R2** (R-B4 and `BLOCK-SUM` PASS) |
| (4) `G` periodicity, `2L^2`, bits accounting | exact defect `G(s+L)-G(s) = \|u\| sum v`; `G <= 3L^2` on the used range; `R <= L`; the `G > 2L^2` witness; `§1.1` magnitudes | **PASS with repair R-R3** |
| (5) claims of `H_SUM` or a closure | every occurrence of `H_SUM`, "milestone", "complete", "closed" in the note | **PASS** |

## 2. Item (1): Theorem M-CONST - PASS

**The repaired statement is correct.** `M = ceil((L-2)/b)`, and

```
M <= K  <=>  (L-2)/b <= K  <=>  L-2 <= Kb  <=>  L <= Kb+2  <=>  bK >= L-2,
```

for `K >= 1`, `b >= 1`. My checker [B] enumerates `L = 2..100`,
`b = 1..L+4`, `K = 1..L+2` and verifies the equivalence, the implication
`L <= (K+1)b => M <= K+1`, the cost bounds `(M+1)L <= (K+1)L` when
`M <= K` and `(M+1)L <= (K+2)L` on `L <= (K+1)b`. It finds 4,108 triples
`(K,b,L)` with `L <= (K+1)b` but `M > K` (for `L <= 100`), the first being
`(K,b,L,M) = (1,3,6,2)`; the audit's second example `(1,5,10,2)` is
present too. Every such triple satisfies `L > Kb+2`, so the exact range is
never wider than `Kb+2`.

**Downstream sentences.** I read every occurrence of the old range or of
the word "uniform" in the note: the verdict row, Theorem M-CONST and its
proof, Remark 4.1, the `BLOCK-SUM` table row `M = O(1)`, `§7` [D] and the
ledger. All of them now state `L <= Kb+2` for `M <= K`, the `M <= K+1` /
`(K+2)L` bound on the larger range, and explicitly that the constant is
`O(K)` with `K ~ L/b` and that the uniform `H_SUM(b,B0)` is **not**
established. No sentence still calls the bound uniform or proves `H_SUM`.
The audit note's own claims about [D] are accurate: I read
`verify_506_x10_r1_hsum_branch.py` `check_D`, which tests
`K in {1,2,3,4,10}` at `b = ceil((L-2)/K)` (the boundary of the exact
range `L <= Kb+2`) and never `L <= (K+1)b`.

**Gap map.** [m2-gap-map-506.md](m2-gap-map-506.md) does not cite the
branch note or `M-CONST`; its four `H_SUM` occurrences are the conditional
`R1 (3C)`/BRANCH-CHI statements (`O3`), which say that `H_SUM` is open. The
audit did not touch it and no downstream edit is needed.

## 3. Item (2): Theorem BOUNDARY - PASS with repair R-R1

**The identities are correct.** My checker [A] takes every read for
`L = 3..7` and four patterned reads for `L = 8,9,10`, every
`x in [1,L-1]`, `b in {1,2,3,5,L}` and both balanced placements (larger
classes first and last), and verifies (i) `R(s) = G(s+1)-G(s)`,
(iii) `S_J = sum_{a in J} R(x+a)` and (ii)
`S_J = G(x+a_k+1) - G(x+a_1) - [a_1 <= L-x <= a_k] R(0)` exactly. It also
verifies `R(s+L) = R(s)`, `G <= 3L^2` on `s <= x+L`, `R <= L`, and the
exact defect `G(s+L)-G(s) = |u| sum v` (Section 5).

**The hole correction.** The bracket `[a_1 <= L-x <= a_k]` is exact in
both configurations: when the hole lies inside a class the interval
`[a_1,a_k]` contains it and the class gets the correction (5,632
corrections in my instances); when the hole lies strictly between two
classes neither neighbouring class has it in its interval and neither
gets a correction (2,928 such instances). Both pass.

**The R-B1 boundary-count clarification is inexact.** The audit added
"The `M+1` arguments are `x+f_1` and `x+l_j+1` for `j = 1..M`". The `M`
class starts and `M` class ends give `M+1` distinct arguments when
consecutive classes share a boundary (`x+f_j = x+l_{j-1}+1`), but `M+2`
when the hole lies strictly between classes `j-1` and `j`: then
`x+f_j = x+l_{j-1}+2` and the argument `x+f_j` is not in the audit's list.
Concretely (checked in [A]), `L=8`, `x=3`, `b=2`, `u=11111111`: the classes
are `{1,2}, {3,4}, {6,7}`, the hole is `5`, the listed arguments are
`{4,6,8,11}`, and `S_{J_3}` needs `G(9) = G(8) + R(0)` (both sides
checked exactly). Because `G(x+f_j) = G(x+l_{j-1}+1) + R(0)`, `M+1` scans
plus `R(0)` always suffice, and `R(0)` is inside the `O(L)` term; the
theorem's `(M+1)L + O(L)` cost is therefore unchanged.

**Repair R-R1** (`§2`, Remark 2.1): added the bridging clause
`G(x+f_j) = G(x+l_{j-1}+1) + R(0)` for the between-classes case, and
corrected Remark 2.1's "one point deleted from one block, the one meeting
the hole" to "the points `x` and `0` are deleted; `0` lies inside one
block when the hole is inside a class and on a boundary when it is between
classes".

## 4. Item (3): R-B2, R-B4 and `BLOCK-SUM(b)` - PASS with repair R-R2

**R-B2 wording.** "`H_SUM => H_SUM^eta`, and `H_SUM^eta` re-proves exact
`H_SUM` only with a `Theta(B0 n0(L,u))` time blow-up (not `H_SUM`
itself)" is the correct statement: exact sums have `eta = 0`, and the
equal-reads rounding recovers `k_J` because `|J| eta <= b * 3/(20b) =
3/20 < 1/2`. My checker [C] verifies `|J| eta <= 3/20` for `b <= 200`,
`s = |J| <= b`, and exact rounding `round(k + s*eps) = k` for
`b <= 30`, `s <= b`, `k <= 4b+2`, `eps = +/- 3/(20b)` (the error is on
`X~`, so `|J| X~ = k +/- |J| eta`). The `Theta(B0 n0) = Theta(b^2 L
(u+lnL))` factor is the ceiling arithmetic of `n0` (`B0` constant,
`L(u+lnL) >= 1`).

**The replication accounting is short a factor `w`.** The repaired
sentence concludes `sum_i m_i Lambda_i = O(L)` for a linear-time
reduction. In the note's own word-RAM model (`§1.1`: the input is `n`
reads of `L` bits, `Theta(nL/w)` words, `w = Theta(log(nL))`), a call's
instance is `m_i Lambda_i` bits, i.e. `m_i Lambda_i / w` words, so
materializing it costs at least `m_i Lambda_i / w` word operations; a
reduction running in `O(L)` word operations therefore has
`sum_i m_i Lambda_i = O(L w) = O(L log L)`, not `O(L)`. Hence
`sum_i Lambda_i^2 (u + ln Lambda_i) = O(L log L / b^2)` and
`sum_i Lambda_i^2 = O(L log L / (b^2 u))`. The qualitative conclusion is
unchanged and is checked independently in [G]: `m Lambda >=
10^7 b^2 Lambda^2 u` (since `ln Lambda >= 0`), so a single call at
`Lambda = L/2` already has more input bits than the generous bit-linear
budget `L log2 L` for `L = 10^2, 10^3, 10^4, 10^6`; the replication route
`Lambda = Theta(L)` is far outside linear cost. **Repair R-R2** (`§3.3`):
the factor is now `O(L w) = O(L log L)` with `w = Theta(log L)` recorded.

**R-B4.** The note now says that `O(ML)` and FFT `O(L log L)` are both
upper bounds, the better being `O(min(ML, L log L))`, and that neither is
a lower bound; the only trivial lower bound is the output size
`Omega(M) = Omega(L/b)` plus reading the input. My [D] confirms that
neither bound dominates: `ML > L log2 L` in 2,554 enumerated cases (small
`b`) and `ML < L log2 L` in 16,920 (large `b`); `M b >= L-2` gives the
output lower bound. No nontrivial lower bound is claimed anywhere in the
note. PASS.

**`BLOCK-SUM(b)` is still precise.** "Given `L`, `x in [1,B0]`, `b >= 1`
and a binary read `u` of length `L`, output all `M = ceil((L-2)/b)` class
sums `S_J` exactly in worst-case `O(L)` word-RAM time and `O(L)` extra
space." The two reductions (`BLOCK-SUM => H_SUM^eta`; `H_SUM^eta =>
BLOCK-SUM` at `O(n0 L)`) are exact up to the `n0` factor by Theorem
SANDWICH (ii). PASS.

## 5. Item (4): `G` periodicity, `2L^2` and the bits accounting - PASS with repair R-R3

**The R-B1 repairs are correct.** [A] verifies exactly:

- `R` is `L`-periodic and `G` is not: `G(s+L) - G(s) = |u| sum_t v_t`
  for every instance, with the witness `L=4`, `u=1111`, `x=1`:
  `G(0) = 6`, `G(4) = 22`, defect `16 = 4*4`;
- `G <= 3L^2` on `s <= x+L` (from `Q(q) <= 3L` for `q <= 3L`), and the
  old `2L^2` bound is false: `L=4`, `u=1111`, `x=3`, `s=7` gives
  `G = 34 > 32`;
- `R <= L`; `G` is used only at `s >= 0`.

`G <= 3L^2` and `R <= L` are `O(log L)` bits, a constant number of
`Theta(log(nL))` words for `n >= 1` ([F] checks `(3L^2).bit_length() <=
2 L.bit_length() + 2`), so the "constant number of words" repair is sound.

**The `§1.1` magnitudes were stale.** The model paragraph said "prefix
values up to `2L`, products `|J| * X~` up to `L`". On the used range
`Q(t+s) <= 3L` (`§2`), and `X_J <= L` with `|J| <= b` gives
`|J| X~ <= bL + 3/20 <= L^2`. Both remain polynomials in `nL`, so the
model conclusion is unchanged. **Repair R-R3** (`§1.1`): `2L -> 3L` and
"up to `L`" -> "up to `bL <= L^2`".

## 6. Item (5): no `H_SUM` or closure claim - PASS

I read every occurrence of `H_SUM`, "milestone", "complete", "closure" and
"closed" in the note. The only `H_SUM` statements are: `H_SUM => H_SUM^eta`
(`§1.2`), the verdict row and ledger saying `H_SUM^eta` re-proves exact
`H_SUM` only at a `Theta(B0 n0)` factor, `§4` saying M-CONST does not
establish the uniform `H_SUM`, and `§6` saying there is no EQUIV-strength
proof. "No milestone is complete" is in `§0` and the ledger, `§6` says
"no milestone completion". Nothing claims `H_SUM`, a closure, or
milestone completion. PASS.

## 7. Independent checker

[verify_506_x10_r1_hsum_branch_reaudit.py](verify_506_x10_r1_hsum_branch_reaudit.py)
(no shared code; exact integers/`Fraction`s; no floating point in any
decision; no randomness): **2,366,331 exact checks pass**.

- **[A]** BOUNDARY (i)-(iii) with hole inside and hole between classes,
  both placements; `R` periodicity; exact `G` defect; `G <= 3L^2`;
  `R <= L`; the `G > 2L^2` witness; the `L=8, x=3, b=2` between example.
- **[B]** `M`-range equivalences, the `(K+1)b` implication, cost bounds,
  and 4,108 counterexamples.
- **[C]** `|J| eta <= 3/20 < 1/2`, exact rounding recovery, `n0` ceiling
  arithmetic.
- **[D]** `BLOCK-SUM` counts, the output lower bound, both upper-bound
  regimes.
- **[E]** Partition facts for both placements (`M` classes, cover,
  `b_max <= b`, sizes differ by at most one, `b_min >= b_max/2`,
  at most one class meets the hole).
- **[F]** Word-RAM magnitudes and bit sizes.
- **[G]** `m Lambda` grows quadratically: replication at `Lambda = L/2` is
  outside a linear budget.

Re-run as context: `verify_506_x10_r1_hsum_branch.py` (170,617 checks) and
`verify_506_x10_r1_hsum_branch_audit.py` (450,508 checks) both pass; the
first confirms the note's recorded counts ([A]/[B] 6,144 instances, 23
hole instances, [E] 18,576).

## 8. Repairs applied (signed commits on this branch)

- **R-R1** (`x10-r1-hsum-branch-506.md` `§2`, Remark 2.1): the
  between-classes boundary `G(x+f_j) = G(x+l_{j-1}+1) + R(0)` (so `M+1`
  scans plus `R(0)` suffice), and the precise deleted points `x` and `0`.
- **R-R2** (`§3.3`): replication accounting in word-RAM units,
  `sum_i m_i Lambda_i = O(L w) = O(L log L)`, hence
  `O(L log L / b^2)` and `O(L log L / (b^2 u))`.
- **R-R3** (`§1.1`): prefix values `3L`, products `|J| * X~` up to
  `bL <= L^2`.

No repair was made to Theorem M-CONST, Remark 4.1, `§5` or the ledger:
they are correct as repaired by the audit.

## 9. Ledger

- **Question.** Focused independent re-audit of the repairs R-B1-R-B4 made
  by the audit `x10-r1-hsum-branch-audit-506.md` (`d17ce7ed`) to the
  branch-scale `H_SUM^eta` note `x10-r1-hsum-branch-506.md` at exactly
  `eps = 1/20` (#506 milestone 2), before merging into `optimal-noisy`:
  the repaired M-CONST statement and range and its downstream sentences,
  the repaired BOUNDARY text and hole correction, the R-B2/R-B4 wording
  and the `BLOCK-SUM(b)` statement, the `G` periodicity/`2L^2`/bits
  repairs, and the absence of `H_SUM` or closure claims.
- **Result.** M-CONST **PASS** (`M <= K` iff `L <= Kb+2`; no uniform claim
  remains; the gap map does not cite the note). BOUNDARY **PASS with
  repair R-R1** (identities and the hole bracket exact; the added `M+1`
  boundary list misses one start when the hole is between classes). R-B2/
  R-B4/`BLOCK-SUM` **PASS with repair R-R2** (the replication accounting
  is `O(L log L)`, not `O(L)`, in word-RAM units; R-B4 and the problem
  statement are correct). `G`/`2L^2`/bits **PASS with repair R-R3** (the
  periodicity defect, the `3L^2` bound and the witness are exact; `§1.1`
  magnitudes corrected). `H_SUM`/closure **PASS** (none claimed). The
  audit's four repairs are confirmed as necessary and correct in
  substance.
- **Epistemic class.** Research re-audit. The identities, ranges and
  counts are re-derived here from the definitions; the finite checks are
  verified-finite evidence for the listed instances only. No Lean/kernel
  check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`, `x in [1,B0]` with `x < L`, fixed `b`; word size
  `Theta(log(nL))`; the audited imports of the note at their scopes.
- **Evidence.** Hand re-derivations above;
  `verify_506_x10_r1_hsum_branch_reaudit.py` (2,366,331 independent exact
  checks); re-run of the note's verifier (170,617) and of the audit's
  verifier (450,508); `git merge-tree` into `origin/optimal-noisy` clean;
  `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** None material: the three repairs are local
  textual corrections. The only obstruction recorded is the one the note
  already records (`BLOCK-SUM(b)` at growing `M` is open, no lower bound).
- **Recommended next packet.** (a) `BLOCK-SUM(b)` at growing `M` as the
  note recommends; (b) a length-`h` accepting certificate for `B > L`;
  (c) `X9'` on `R1reg \ W_R1`. Merge the audited note into
  `optimal-noisy` once this re-audit is reviewed.
- **Branch and commit.** `research/506-s50-hsumbranchreaudit-20261215`,
  based on `d17ce7ed` with `origin/optimal-noisy` (`bc56a343`) merged in;
  signed commits (Otto Jung, GPG `-S`, co-authored by the managed agent
  identity); pushed to origin (verified with `git ls-remote`); no merge
  into `main`; no GitHub post.
