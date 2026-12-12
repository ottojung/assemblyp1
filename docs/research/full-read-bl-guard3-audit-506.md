# Independent audit of the `L < h < 2L` length-guard note guard3 (#506 milestone 2)

Status: **independent audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-g3audit-20261212`, based on the newest
`origin/optimal-noisy` at `2943c0b7` (pulled first; the audited branch is based
on its ancestor `f5e762c6`, 58 commits back). Audited packet:
`docs/research/full-read-bl-guard3-506.md` and
`docs/research/verify_506_full_read_bl_guard3.py` at `09539502` of
`origin/research/506-s49-guard3-20261212`, read out of the object store; the
audited branch is not edited. Exactly `epsilon = 1/20` symmetric substitution;
no other noise rate is considered. No Lean, no manuscript or slide change, no
merge, no GitHub post. This audit does not complete milestone 2, does not
discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Sources read and used at their accepted statements:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X5`, `X10'`);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(the shared `VERIFY_u`, tags 0-11);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemma 1.1, the `(GUARD)` statement, Theorem 2 polynomial `N*` bounds, the
refuted guard forms);
[full-read-bl-guard-506.md](full-read-bl-guard-506.md) with
[full-read-bl-guard-audit-506.md](full-read-bl-guard-audit-506.md) and
[full-read-bl-guard-reaudit-506.md](full-read-bl-guard-reaudit-506.md) (the
repaired dominant-run hypothesis `R >= h-9` and its `n0` concentration
hypothesis);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11, Theorem A,
Corollary V.1) with
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) and
[full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md)
(tag 11 full `(P-sound)` refuted);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7 full
`(P-sound)` refuted);
`docs/research/full-read-bl-guard2-506.md` at `2b72b616` of
`origin/research/506-s49-guard2-20261212` with
`docs/research/full-read-bl-guard2-audit-506.md` at `11209b18` of
`origin/research/506-s49-g2audit-20261212` and the in-progress repair in the
`research/506-s49-g2fix-20261212` worktree (branch tip still `2b72b616`; the
repair is an uncommitted working-tree change there);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`,
`C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_guard3_audit.py`](verify_506_full_read_bl_guard3_audit.py)
(standard library only; exact `Fraction`/integer arithmetic in every decision;
decimal printouts labelled NUMERIC; it imports nothing from the shipped
verifier). Recorded output is in Section 4.3.

Labels: **proved** (argument here), **imported** (proved in an accepted note
named), **verified finite** (exact bounded computation, evidence only unless it
is the whole content of a realisable witness), **finding** (audit
observation), **open**, **heuristic** (labelled scaling argument, not a
proof), **conjecture** (labelled, unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem G1 / Corollary 3.4 / Proposition 3.3: concentration constants, `O(nL)` cost, both clauses, exact exceptional class | **FAIL (exact gap)** in the linear-9 soundness margin (and the same gap in Proposition 3.3): the proof needs `N* >= L^4 u/52500`, while `X5(2)` gives `N* >= c_B B^4 u/L >= L^3 u/52500` at `B >= L`. Completeness, UM soundness, the `O(nL)` cost bound and the statement of `E_9` pass. No counterexample pair was found. |
| 2 | Proposition 5.1 (`S`, `T`, orders 1..71, first difference 72, both in `C_506`) and Proposition 5.2 (fixed-order barrier), with the growing-order and second-moment remarks labelled | **PASS** |
| 3 | Composition: tags 7, 8, 11 unchanged; `U_aud'''` and `C = 2^4149` unchanged; `(GUARD)` for `L < h < 2L` open; `X10'` open; guard2 imports unaffected by the guard2 audit findings | **PASS** (one status remark on the guard2 repair being uncommitted) |
| 4 | Shipped verifier, independent verifier, merge safety, merge-commit count | **PASS** (shipped `30 [ok]`, independent `24 [ok]`; `merge-tree` clean; `0` merge commits in the guard3 branch range) |

The only blocking defect is the linear-9 soundness margin of item 1. It is a
constant/algebra defect in the proof, not a refutation of the theorem: I did not
find a pair off `E_9` that the guard mishandles at a certified `n >= C N*`.

## 1. Theorem G1 and Corollary 3.4 (item 1)

### 1.1 What is claimed

`Psi_9` tests the order-1 (UM) means and the linear 9-mer frequencies on
`supp_9(g)`, with `Lambda_1 = 256`, `Lambda_9 = 10^4`, `C_G = 10^6`,
`C_0 = 2^40`. Completeness is claimed at `n >= C_G L(u + ln L)` for
`|S| = L`, `g` a rotation of `S`; weak-form soundness at
`n >= C_0 N*(B,L,2^-u)` for `S in C_506`, `L < |S| < 2L`, `B >= |S|`, off the
exceptional class `E_9`.

### 1.2 Exceptional class (PASS)

Definition 2.1 of the note says `E_9(S,g)` iff `L < |S| < 2L`, all order-1
frequencies agree, and all cyclic order-9 frequencies agree, over **every**
9-mer. This is exactly the set on which the means of all of `Psi_9`'s tested
coordinates agree. Indeed the guard tests only `w in supp_9(g)`; if the order-9
populations agree there, then
`sum_{w in supp_9(g)} c_9(w;S)/h = sum_{w in supp_9(g)} c_9(w;g)/L = 1`, so
`S` has no 9-mer mass outside `supp_9(g)` and the populations agree everywhere.
Conversely agreement everywhere implies agreement on the support. So off
`E_9` at least one **tested** coordinate has a nonzero gap, which is what
Lemma 3.2 needs. The class is stated exactly.

### 1.3 Completeness and the UM part (PASS)

UM: `xbar_a` is an average of `n` iid variables in `[0,1]` with variance
`<= 3/(10L)` (Lemma 3.1, whose proof I re-derived: hypergeometric variance
`<= L/4`, `19/400 + 49/225 <= 3/10`). With `tau_1^2 = 256u/(nL)` and
`n >= C_G L(u+lnL)`, Bernstein's exponent is at least `100u`; the union over
four letters is `<= 2^-u`.

Linear-9 completeness: under `g` a rotation of `S`, the variance is
`<= 200(F_w+1/L)` and the threshold is calibrated with the same `F_w`, so the
Bernstein exponent is
`>= 24(u+B_w)` with the checked inequalities
`(2 alpha^9/3)^2 (2 Lambda_9/C_G) <= 1` and
`Lambda_9/(2*200+1) >= 24`. The union over `supp_9(g)` uses
`sum_w F_w = 1` and gives `<= 2^-u`. I re-derived these and they hold.

Cost: counting windows is `O(nL)`; the `4^9` tensor sweep is `O(1)` in `L`
and is absorbed once `nL >= C_G 18^2 3 > 36*4^9`; the threshold compares are
`O(L)` per candidate. `O(nL)` holds. (A minor point: `B_w` takes
`O(log L)` word operations, not `O(1)`, but that is absorbed too.)

### 1.4 Linear-9 soundness: exact gap (FAIL)

The note's proof (Section 3.2) uses
`n >= C_0 N* >= C_0 c_B B^4 u/L` and then writes
`tau_w^2 <= Lambda_9*3u*52500/(C_0 L^4 u)` and
`< (1/(8L^2))^2`, and the shipped verifier checks
`Lambda_9*3*52500*64 < C_0`. Both use `n >= C_0 L^4 u/52500`. But
`X5(2)` is `N* >= c_B B^4 t/L` with `B > L`, so with `B >= |S| > L` and
`B^4 >= L^4` the conclusion is only

```
n >= C_0 c_B B^4 u/L >= C_0 L^3 u/52500,
```

one factor `L` short. Consequently the correct consequence of the note's own
ingredients is

```
tau_w^2 <= Lambda_9*3*52500/(C_0 L^3),      (gap/2)^2 >= 1/(64 L^4)
```

so `tau_w < gap/2` would need `Lambda_9*3*52500*64*L < C_0`, i.e.
`1.008*10^11 * L < 2^40`. This holds only for `L <= 10`: it **fails for every
`L >= 11`**, in particular at every `L >= 18` in Theorem G1. At `L = 18` the
left side exceeds `C_0` by the exact factor `221484375/134217728` (about
`1.65`), and the failure grows linearly in `L`. The verifier's
`[ok] Psi9 soundness: tau_w < gap/2 at C0 = 2^40` therefore checks a true
constant inequality that does not imply the displayed claim.

The same algebra affects **Proposition 3.3** (small `L`): with
`C_0 = 2^44`, `Lambda = 10^5` and `gap/2 >= lambda^16/(4L^2) >= 33/(400L^2)`,
the shipped check omits `L` and fails from `L = 8` on (`L = 17` is in the
proposition's range; there the left side exceeds the right by a factor about
`2.24`). It also propagates to **Corollary 3.4**.

This is an exact gap in the proof, not a counterexample: the actual gap
`|f_w - F_w|` for a concrete pair can be much larger than the universal
`1/(4L^2)`, and the minimax `N*` may well be larger than the lower bound used.
A bounded structured search (two-letter words, at most two runs of each
letter, `L = 18`, all `h < 2L` with exact order-1 equality, shipped in the
verifier's block [G]) gives maximum `4 tau_w^2 / gap_w^2 = 0.002321`, far below
`1`, so the universal gap is not attained in that family. But the theorem as
stated (absolute `C_0 = 2^40` for all `L`) is **not proved** by this argument,
and no repair is given in the note.

Possible repairs (none supplied): a gap lower bound that grows with `F_w`
(the threshold is large exactly when `F_w` is large), which would need a
relation between `F_w` and `gcd(L,h)`; or a `C_0` depending on `L`, which is
not the requested absolute-constant form; or a different statistic.

### 1.5 Corollary 3.4 (inherits the gap; one display repair)

Besides inheriting Section 1.4 through Theorem G1, the line
`N*(B,L,2^-u) <= 5 N*(B,L,delta)` by `X2'(c)` with shift 2 is only valid when
`u - t = 2` exactly. Here `u = ceil(log2(1/delta)) + 2`, so `u - t in [2,3)`
and `X2'(c)` gives `5^{ceil(s'/2)} = 25`, not `5`. Since
`C = 10^15 >= 25 C_0`, the corollary's conclusion survives with `25`; the
display should say so. The completeness side (`C >= 2*10^8 C_G`,
`N* >= 10^-8 L(t+lnL)`) is fine.

## 2. Proposition 5.1 and Proposition 5.2 (item 2)

### 2.1 The displayed pair (PASS)

With `L = 400`, `h = 600`,
`S = A^150 C^120 A^80 C^110 A^70 C^70`,
`T = A^80 C^120 A^120 C^80`, my independent verifier (own string/counter code)
reproduces:

- `|S| = 600`, `|T| = 400`;
- `T` primitive (400 distinct rotations);
- all 600 cyclic 399-mers of `S` distinct, and `S` primitive, hence `S` has a
  singleton own-length `400`-spectrum fibre (`S in C_506(400)`);
- `c_j(S)*400 = c_j(T)*600` for every window at every order `j = 1..71`, and
  order 72 is the **first** order at which some window differs (the window
  `A C^70 A` has count 1 in `S` and 0 in `T`).

The counting proof in the note is also correct: every run is at least 70, so a
window of length `<= 71` meets at most one run boundary; pure counts are
`300-3(j-1)` vs `200-2(j-1)` (equal after normalisation by 600 vs 400) and each
directed boundary type occurs 3 vs 2 times. At order 72 the full run `C^70`
plus both neighbouring `A`s fits.

`E_9(S,T)` holds because order 1 and order 9 are within the agreement range,
and `Psi_9` accepts `T` under `S` with probability `>= 1-2^-u` at
`n >= C_G L(u+ln L)` by the completeness concentration (means agree for every
tested window). That refutation is valid.

### 2.2 The fixed-order barrier (PASS, exactly delimited)

Proposition 5.2 proves: for every fixed `k` there are `L, h` with
`L < h < 2L`, `S in C_506(L)` of length `h`, `T in C_506(L)` of length `L`,
agreeing at every order `<= k`. Hence any threshold guard that depends only on
empirical **linear** frequencies of orders `<= k` and is complete under `T`
(threshold `tau(n) -> 0`) also accepts `T` under `S` with probability tending
to 1. That is exactly the proved statement, and the note's remark says it does
not refute higher-order, second-moment or likelihood guards and is not a
word-RAM lower bound.

I re-checked the `k = 3` instance (`L = 22`, `h = 33`): orders 1..3 agree,
21-mers distinct, both words primitive. The general family
`d = 2k+5`, `L = 2d`, `h = 3d` satisfies `L < h < 2L`, and the
`(L-1)`-window signature argument is correct (the window length `4k+9`
exceeds twice the longest run `2k+10`, so it contains a full run, and the
letter-plus-length pairs are distinct).

### 2.3 Labels (PASS)

Section 6.2 is headed "heuristic, not a proof" and its conclusion is labelled
heuristic. Section 6.3 is labelled evidence and its route is explicitly open.
The Result bullet repeats both labels. The second-moment numbers are exact:
my verifier reproduces mean `180.32` under both words and exact variances
`754.400933...` (`S`) and `15.0576` (`T`). No heuristic is promoted to a proof.

## 3. Composition consequences (item 3)

### 3.1 Status statements (PASS)

The note says `(GUARD)` for `L < h < 2L` is **OPEN** (Sections 0, 6.1, 9), that
`X10'` remains open even with `(GUARD)` (Section 7), and that tags 7, 8, 11 are
**not** upgraded. That matches the accepted notes:
[full-read-length-guard-506.md](full-read-length-guard-506.md) (the `(GUARD)`
statement), [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) and
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
(tag 11 full `(P-sound)` refuted), and
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7 full
`(P-sound)` refuted). The tag-8 refutation is imported from the anchor
soundness audit and the `h = 2L` doubled family. Nothing open is called
proved.

`U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2` and
`C = 2^4149` match [x9-word-soundness-506.md](x9-word-soundness-506.md)
Theorem 6.1; the note changes neither. The conditional table `(P-sound)` at
`5 max(C_0^{slice}, C_0^g)` is explicitly conditional.

### 3.2 What the note imports from guard2 (PASS, with one status remark)

- **guard2 Theorem A** is quoted with `C(1/8) = 5.0308...`. The guard2 audit
  found the earlier display used the smaller `ln(1/(2 delta))/D_B` bound; the
  valid constants are `C_s = 3.3539...` and `C_ML = 5.0308...` (the ML
  argument). `5.0308` is the valid `C_ML`, and the theorem also needs the pair
  distinct (guard3 uses it only as an information statement). **Not affected.**
- **guard2 Proposition 3.2** (the `h >= 2L` variance guard, `C_G = C_0 = 2^28`)
  is quoted. The guard2 audit found Lemma 3.1(2) and 3.1(4) false as stated
  (`L = 2` fourth-moment display `16.9766 > 16`; `Var(X) >= Var(clean)` false)
  but re-derived the margin and found the proposition's final statement
  surviving. The repair is in progress and is currently an **uncommitted
  working-tree change** in the `research/506-s49-g2fix-20261212` worktree; the
  branch tip is still `2b72b616`. Guard3 uses it only in the Section 6.1
  combination remark, not for a tag upgrade, so no guard3 conclusion rests on
  the un-repaired lemmas.
- **guard2 Lemma 2.3** (cyclic-spectrum blindness) is not among the guard2
  audit's findings and is unaffected.

## 4. Verifiers, merge safety, merge commits (item 4)

### 4.1 Shipped verifier

`python3 verify_506_full_read_bl_guard3.py` at `09539502` runs in about
`0.12 s` and prints the 30 `[ok]` lines recorded in the note's Section 8
(including `NUMERIC clean A9-count var under S = 754.400933 (mean 180.320000)`
and `... under T = 15.057600`). It ends `OK: all guard3 checks passed`. It
reproduces the recorded output exactly. As noted in Section 1.4, its
`[ok] Psi9 soundness: tau_w < gap/2 at C0 = 2^40` checks a constant
inequality, not the claimed implication.

### 4.2 Independent verifier

[`verify_506_full_read_bl_guard3_audit.py`](verify_506_full_read_bl_guard3_audit.py)
imports nothing from the shipped verifier. It inverts `K` by exact
Gauss-Jordan, recomputes the E_9 witness with its own cyclic-window code,
checks the first differing order is 72, recomputes the second-moment
variances, the `k = 3` instance, the composition constants, and the exact
factor-`L` gap of Section 1.4, and a bounded structured search at `L = 18`
(evidence only). It prints 24 `[ok]` lines and ends
`OK: all independent guard3-audit checks passed`.

### 4.3 Recorded output (independent verifier)

```
[ok] K rows sum to 1
[ok] M = K^{-1}: diagonal 59/56, off-diagonal -1/56
[ok] E[M^2|match] = 3307/3136, E[M^2|mismatch] = 59/3136
[ok] alpha^9 < 17/10, alpha^18 < 3, alpha^32 < 6; lambda^9 > 1/2, ^16 > 33/100, ^32 > 1/10
[ok] ln 2 in (0.693147, 0.693148); 1/ln2 < 73/50
[ok] E_9 pair: |S| = 600 = 3L/2, |T| = L = 400
[ok] T primitive
[ok] S: all 600 cyclic 399-mers distinct and S primitive => S in C_506(400)
[ok] orders 1..71 agree (c_j(S)*L == c_j(T)*h); first differing order is 72
[ok] order 72 witness A C^70 A: 1 in S, 0 in T
[ok] n >= C0 c_B B^4 u/L and B >= L gives n >= C0 L^3 u/52500 (not L^4)
[ok] linear-9 soundness margin FAILS at L = 18: LAM9*3*52500*64*L > C0 (ratio 221484375/134217728)
[ok] shipped check LAM9*3*52500*64 < C0 holds only without the factor L
[ok] UM soundness: LAM1*52500*3600 < 49*C0 (the L cancels in tau_1^2)
[ok] small-L Prop 3.3 margin FAILS at L = 17: LAMs*3*52500*160000*L > 1089*C0s
[ok] completeness margins: linear Bernstein term and exponent >= 24(u+B_w) hold
[ok] UM completeness exponent >= 100u
[ok] gate: 36*4^9 <= C_G*18^2*3
[ok] (F_w + 1/L)(u + B_w) <= 3u pieces
[ok] packet constant 10^15 dominates 25*C0 and 2*10^8*CG (the shift-3 form)
    NUMERIC clean A9 count under S: mean 180.320000 var 754.400933
    NUMERIC clean A9 count under T: mean 180.320000 var 15.057600
[ok] second-moment evidence: equal means 180.32, distinct exact variances
[ok] k=3 instance: orders 1..3 agree, 21-mers distinct, both primitive
[ok] 125*2^40 < 2^4148 < 2^4149 (U_aud''' and C = 2^4149 untouched)
    NUMERIC L=18 structured max 4*tau^2/gap^2 = 0.002321
[ok] bounded structured search at L = 18: max 4*tau^2/gap^2 < 1/100
OK: all independent guard3-audit checks passed
```

### 4.4 Merge safety and merge commits

`git merge-tree --write-tree origin/optimal-noisy
origin/research/506-s49-guard3-20261212` exits `0` (clean tree
`0ca50157d6f464bae1d671827a366532298fd36e`, no conflict output). The guard2
and g2audit branches also merge cleanly into the newest `origin/optimal-noisy`
in this check.

Merge commits: `0` in `f5e762c6..origin/research/506-s49-guard3-20261212`
(the branch adds one commit, `09539502`, no merge), `0` in
`origin/optimal-noisy..origin/research/506-s49-guard3-20261212`, and `0` in
`origin/optimal-noisy..HEAD` on this audit branch. The reverse range
`origin/research/506-s49-guard3-20261212..origin/optimal-noisy` contains 17
merge commits, all part of `origin/optimal-noisy`'s own history after
`f5e762c6`, not of the guard3 branch.

## 5. Findings

- **F1 (blocking, item 1).** The linear-9 soundness margin uses
  `n >= C_0 L^4 u/52500`; `X5(2)` gives only `n >= C_0 L^3 u/52500` at
  `B >= L`. The claimed `tau_w < gap/2` fails for every `L >= 11` under the
  note's own Lemma 3.2 gap `1/(4L^2)`. The same gap affects Proposition 3.3
  from `L = 8`. The shipped verifier's check omits the factor `L`.
  No counterexample pair was found; this is a proof gap, not a refutation.
- **F2 (minor, item 1).** Corollary 3.4's `X2'(c)` shift factor is `25`, not
  `5`, for non-integer `t = log2(1/delta)`; `C = 10^15` still absorbs it.
- **F3 (minor, item 1).** `B_w` costs `O(log L)` word operations, not `O(1)`;
  absorbed by the gate.
- **F4 (status, item 3).** The guard2 repair is uncommitted in the g2fix
  worktree; the branch tip is `2b72b616`. Guard3 does not depend on the
  repaired lemmas for any tag conclusion.
- **F5 (PASS).** The E_9 witness, the first differing order 72, the `C_506`
  memberships, the fixed-order barrier and all heuristic/evidence labels
  reproduce.
- **F6 (PASS).** Merge is clean and the guard3 branch range has no merge
  commits.

## Limitations

- This audit re-derives the concentration constants and the finite witness; it
  does not re-prove the imported `X5`, Lemma 1.1, or the branch soundness of
  tags 7, 8, 11.
- The factor-`L` finding shows the proof does not establish Theorem G1 at
  absolute `C_0 = 2^40`; it does not show the theorem is false. Deciding that
  needs either a realisable pair with a certified `n >= C N*` (which needs an
  upper bound on `N*`, open as `X5(5)`) or a new gap lower bound.
- No Lean, no milestone claim, no lower bound.

## Ledger

- **Question.** Does the guard3 note's Theorem G1 / Corollary 3.4 (UM +
  linear-9 threshold guard, `O(nL)`, `C_G = 10^6`, `C_0 = 2^40`, packet
  `C = 10^15`, `L >= 18`) really satisfy completeness and weak-form soundness
  off the exceptional class `E_9`, does Proposition 3.3 cover `L <= 17`, are
  Propositions 5.1-5.2 and the fixed-order barrier correct, and are the
  composition consequences stated without upgrading anything open?
- **Result.** **Item 1 FAIL (exact gap); items 2-4 PASS.** The linear-9
  soundness margin needs `N* >= L^4 u/52500` but `X5(2)` gives
  `L^3 u/52500` at `B >= L`, so `tau_w < gap/2` fails for all `L >= 11`
  (and Proposition 3.3 from `L = 8`). Completeness, UM soundness, `O(nL)` and
  `E_9` are correct. The `E_9` witness (`L = 400`, `h = 600`) agrees at orders
  1..71 and first differs at 72; both words are in `C_506`; the fixed-order
  barrier is exactly as stated. Tags 7, 8, 11 are unchanged and
  `(GUARD)`, `X10'` remain open; `U_aud'''` and `C = 2^4149` are unchanged.
- **Epistemic class.** Independent audit with an exact algebraic finding and
  exact finite verification; no new theorem, no refutation, no lower bound.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; Definition P with
  Definition V; audited `X5` items 1-4 and Lemma 1.1; guard2 Theorem A and
  Proposition 3.2 at their audited/repaired statements; the audited tag-7/8/11
  refutations.
- **Evidence.** Sections 1-4; `verify_506_full_read_bl_guard3_audit.py`
  (24 exact checks) plus the shipped verifier's 30 checks; `git merge-tree`
  clean; 0 merge commits in the guard3 branch range.
- **Failed approaches.** Trying to certify an actual counterexample pair:
  `N*` has no proved upper bound for `B > L` (`X5(5)` open), so a failure at
  the lower-bound scale `C_0 L^3 u/52500` does not contradict the theorem.
  The bounded structured search at `L = 18` found no pair with
  `tau_w > gap_w/2` (maximum `4 tau^2/gap^2 = 0.002321`), so the universal gap
  `1/(4L^2)` is not attained there.
- **Recommended next packet.** Repair Theorem G1 by proving a gap lower bound
  that grows with `F_w` (relating `F_w` to `gcd(L,h)` and the run structure),
  or by a statistic with `O(1/L)` variance at the `N*` scale; re-audit
  Proposition 3.3 and Corollary 3.4 afterwards. Independent of that, the
  second-moment route of the note's Section 6.3 and the strong-form
  `4^L`-uniformity question remain the concrete open fronts.
- **Branch and commit.** `research/506-s49-g3audit-20261212`, based on
  `origin/optimal-noisy` at `2943c0b7`; this note and
  `verify_506_full_read_bl_guard3_audit.py` are committed on it (signed) and
  pushed to origin. Not merged.
