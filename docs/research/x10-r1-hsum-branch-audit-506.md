# Independent audit of the branch-scale `H_SUM^eta` note (x10-r1-hsum-branch-506.md, #506 milestone 2, exactly `eps = 1/20`)

Audited note: [`x10-r1-hsum-branch-506.md`](x10-r1-hsum-branch-506.md) on
branch `research/506-s50-hsumbranch-20261215` at `e076c96`, with
`origin/optimal-noisy` (`bc56a343`) merged in. The author of this audit
wrote none of the audited note.
Audit branch: `research/506-s50-hsumbranchaudit-20261215`, based on
`e076c96` with `origin/optimal-noisy` merged in.
Independent checker:
[`verify_506_x10_r1_hsum_branch_audit.py`](verify_506_x10_r1_hsum_branch_audit.py)
(450,508 exact checks, written from the definitions; shares no code with
`verify_506_x10_r1_hsum_branch.py`).

Scope lock honored: exactly `eps = 1/20`, the `h = L = B` slice of
`R1 (3C)`, common read length `L`, estimator gets neither `h` nor `B`,
worst-case word-RAM `O(nL)`. No general lower bound and no milestone
completion is claimed; `H_SUM^eta` computability remains open.

## 0. Verdicts

| Item | Verdict | Summary |
|---|---|---|
| (1) Merged definitions and imports | **PASS** | `H_SUM`, `H_SUM^eta` (branch scale, R-H1), class sums, `F_a`, `A_x`, `b`, `B0 = 2000`, `n0 = ceil(10^7 b^2 L (u+lnL))` agree with the merged `hsum`/`hsum-eta` notes and their audits. Every import is used at its audited scope (two are context only). |
| (2) Theorem BOUNDARY | **PASS with repair R-B1** | Identities (i)-(iii) re-derived and brute-forced independently, including the hole correction, both partition placements and the cyclic wrap. Two auxiliary claims are false as written: `G` is not `L`-periodic, and `G <= 2L^2` fails (witness `L=4, u=1111, x=3, s=7`: `G=34`). Repaired to `R` periodic, `G(s+L)=G(s)+|u| sum v`, `G <= 3L^2`. |
| (3) Theorem SANDWICH | **PASS with repair R-B2** | Both directions, the rounding `|J| eta <= 3/20 < 1/2`, and the `Theta(B0 n0)` factor are correct. The shorthand "`H_SUM^eta => H_SUM`" and the words/bits sentence in the replication obstruction are repaired; `H_SUM` itself is not proved. |
| (4) Corollary SANDWICH-CORR and the route limitation | **PASS** | The quadratic bound `O(b^2 L^2 (u+lnL))` is correct; "not EQUIV-strength" is stated only as a limitation of this route, with the reverse explicitly left open. |
| (5) Theorem M-CONST | **FAIL as written -> PASS with repair R-B3** | The `(M+1)L + O(L)` count is correct. The claimed range `L <= (K+1)b` for `M <= K` is false (`K=1, b=3, L=6` gives `M=2`); the exact range is `L <= Kb+2`. The claim that this proves the uniform hypothesis `H_SUM` is also an overclaim: the constant is `O(K)` with `K ~ L/b`, not `(b,B0)`-only. |
| (6) `BLOCK-SUM(b)` and the claimed bracket | **PASS with repair R-B4** | The problem statement is precise and its equivalence to the packet's question is exact up to the `n0` factor. `b=1` EQUIV, `M=O(1)` linear, `O(ML)` and FFT `O(L log L)` are correct. `O(L^2/b)` and `O(L log L)` are **both upper bounds**, not a bracket; no nontrivial lower bound is known. |
| (7) Word-RAM model | **PASS with clarification** | Matches the scope lock: `w = Theta(log(nL))`, `n` reads of `L` bits, `O(L)` preprocessing, `M <= L` outputs, worst case. `G <= 3L^2` is a constant number of words under the "polynomial in nL fits a word" convention; the note says "one word", which is a convention, not a hidden cost. |
| (8) Companion verifier | **PASS (coverage gap noted)** | `verify_506_x10_r1_hsum_branch.py` passes 170,617 exact checks. It does not test `G`'s periodicity/magnitude or the `L <= (K+1)b` range, which is why (2) and (5) survived it. |

One load-bearing overclaim was found, in item (5): the `M`-range and the
uniformity of the `H_SUM` conclusion. It is repaired on this branch
(R-B3). The central reductions (BOUNDARY, SANDWICH, the `BLOCK-SUM`
identification) are sound. `H_SUM^eta` computability is still open; no
milestone is complete.

## 1. Item (1): merged definitions and imports - PASS

The definitions match the merged sources:

- **`H_SUM(b,B0)`** is quoted from [x10-r1-sound-506.md](x10-r1-sound-506.md)
  `§0.2`: every `L > L1`, `x in [1,B0]`, `b >= 1`, every input, all exact
  normalized class sums of the balanced bounded partition of `A_x` in
  worst-case `O(nL)` word-RAM, constant depending only on `(b,B0)`.
- **`H_SUM^eta(b,B0)`** is the branch-scale form of
  [x10-r1-hsum-506.md](x10-r1-hsum-506.md) `§1.3` after audit R-H1 in
  [x10-r1-hsum-audit-506.md](x10-r1-hsum-audit-506.md): `m = n0(L,u)`
  reads, `eta = 3/(20b)`, worst-case `O(mL)`, `O(L)` words, inputs
  `(reads, L, x, b)` only.
- **Class sums, `F_a`, `A_x`, `M`, `b`, `B0`, `n0`**: `A_x = Z_L \ {0,-x}`,
  `|A_x| = L-2`, `M = ceil((L-2)/b)` consecutive classes of size `<= b`,
  `F_a(u) = #{t : u_t = u_{t+x} = u_{t+x+a} = 1}`,
  `X_J = (1/m) sum_r (1/|J|) sum_{a in J} F_a`, `B0 = 2000`,
  `L1 = 5000`, `n0 = ceil(10^7 b^2 L (u+lnL))`. All match.

Import scope:

| Import | Where used | Scope check |
|---|---|---|
| (I-EQUIV) | `§3.3`, `§5` `b=1` row | Per fixed `b`, `B0`; forward `H_SUM =>` BIN-CORR used at `x=1`, one read. Correct. |
| (I-ETA) | `§0`, `§1.2`, `§6` | Only identifies BRANCH-CHI's single hypothesis (`eta = 3/(20b)`, same `n0`, gates, allocation). No proof of this note consumes more than the definition. Correct. |
| (I-PART) | `§2` (consecutiveness, at most one hole), `§3` (`|J| <= b`) | Balanced consecutive partition facts; anchor-independent (same construction for every `x`). Correct. |
| (I-KINDS) | `§5` FFT row | Per-read radix-2 FFT `Theta(L log L)` for the whole profile. Correct. |
| (I-GAPR) | `§1.2` context | Not used in any proved statement. No misuse. |
| (I-BUDGET) | `§1.2` context | Not used in any proved statement. No misuse. |

Being context-only is not a defect; no import is applied outside its
audited scope.

## 2. Item (2): Theorem BOUNDARY - PASS with repair R-B1

**Hand re-derivation.** `v_t = u_t u_{t+x}`, `R(s) = sum_t v_t u_{t+s}`,
`G(s) = sum_t v_t Q(t+s)` with `Q(q+1)-Q(q) = u_{q mod L}`.

- (i) `G(s+1)-G(s) = sum_t v_t u_{t+s} = R(s)`.
- (iii) `F_a = sum_t v_t u_{t+x+a} = R(x+a)`, so summing over `a in J`
  gives `S_J = sum_{a in J} R(x+a)`.
- (ii) Telescoping, `G(x+a_k+1)-G(x+a_1) = sum_{a=a_1}^{a_k} R(x+a)`.
  The lags in the integer interval `[a_1,a_k]` but not in `J` are exactly
  the holes of `A_x` lying there: `0` is excluded because `a_1 >= 1`, and
  `L-x` contributes `R(x+L-x) = R(L) = R(0)`. Classes are consecutive, so
  at most one class meets the hole, and only that class gets the
  correction.

**Independent brute force (checker [A]).** `L = 3..9`, every read for
`L <= 7` and deterministic patterned reads above, every `x in [1,L-1]`,
`b in {1,2,3,5,7,L}`, both balanced placements (larger classes first and
last): 33,164 class-sum comparisons, of which 7,292 are hole-straddling.
All of (i), (ii), (iii) pass, with `R` taken at un-reduced arguments
`x+a` (cyclic wrap) and `Q` extended by `Q(q+L) = Q(q)+|u|`. The audited
verifier's 23 hole instances come from its separate check with `L=6..9`,
`b in {1,2,3}`, larger-first placement only, counting `(L,x,b)`
instances that have at least one hole-straddling class; my 7,292 counts
individual hole-straddling class comparisons over a wider range and both
placements. The two counts measure different things.

**Defects found (auxiliary, not used in the proofs of (i)-(iii)).**

- `G` is **not** `L`-periodic. Exactly
  `G(s+L) = G(s) + |u| sum_t v_t` (e.g. `L=4`, `u=1111`, `x=1`:
  `G(0)=6`, `G(4)=22`, difference `16 = 4*4`). Only `R` is `L`-periodic.
- The magnitude `G(s) <= L * 2L = 2L^2` is false on the used range. A
  witness is `L=4`, `u=1111`, `x=3`, `b=1`, `J=[3]`, boundary
  `s = x+a_2+1 = 7`: `G(7) = 34 > 32`. The safe bound is `G <= 3L^2`
  (since `Q(q) <= 3L` for `q < 3L`).
- `G(s)` was displayed for `s in Z`, but `Q` is defined only for `q >= 0`.
  The theorem only uses `s >= 0`.

**Repair R-B1** (applied): the periodicity/magnitude paragraph, the
domain of `G`, `(i)` for `s >= 0`, Remark 2.1 ("`G` is periodic" removed),
and a clarification of the `M+1` boundary shorthand (`x+f_1` and
`x+l_j+1`). The identities (i)-(iii) themselves are unchanged and pass.

## 3. Item (3): Theorem SANDWICH - PASS with repair R-B2

**Both directions.**

- (i) `H_SUM => H_SUM^eta`: exact sums have error `0 <= eta`; `H_SUM`'s
  input is any tuple, in particular `m = n0`, and its `O(nL)` at `n = m`
  is `H_SUM^eta`'s `O(mL)`.
- (ii) `H_SUM^eta =>` exact class sums with a blow-up: feed `m = n0`
  copies of one read. Then
  `X_J = (1/m) sum_r (1/|J|) sum_{a in J} F_a = k_J/|J|` with `k_J` an
  integer, so `| |J| X~_J - k_J | <= |J| eta <= b * 3/(20b) = 3/20 < 1/2`
  and `k_J = round(|J| X~_J)`. One call is `O(n0 L)`; over `n` reads and
  `B0` anchors, `O(B0 n0 nL)`. Since
  `n0 = ceil(10^7 b^2 L (u+lnL)) = Theta(b^2 L (u+lnL))`, the factor is
  `Theta(B0 n0) = Theta(b^2 L (u+lnL))` (`B0` constant).

**Independent checks ([B]).** 41,526 exact `Fraction` rounding checks
(`|J| eta <= 3/20`, worst-case `+/- eta`, exact `round`), the `n0`
ceiling arithmetic for rational surrogates of `ln L`, the `Theta(B0 n0)`
factor bounds, and `1/2 < ln 2 < 7/10` by my own exact `atanh(1/3)`
series. All pass.

**Wording repaired (R-B2).** The note's shorthand
"`H_SUM => H_SUM^eta => H_SUM`" in the verdict, `§6` and the ledger could
be read as proving `H_SUM`; it is now "`H_SUM => H_SUM^eta`, and
`H_SUM^eta` re-proves exact `H_SUM` only at a `Theta(B0 n0)` time factor".
The replication obstruction's "writing it costs `Omega(m Lambda)`
words/bits" is now the precise accounting: the input is `m Lambda` bits,
the call's word-RAM budget is `O(m Lambda)` word operations, so a
linear-time reduction has `sum_i m_i Lambda_i = O(L)`, hence
`sum_i Lambda_i^2 (u+ln Lambda_i) = O(L/b^2)` and a fortiori
`sum_i Lambda_i^2 = O(L/(b^2 u))`.

**Route limitation.** The note correctly says "not shown EQUIV-strength
here", and `§3.3` explicitly says no counting obstruction beyond the
replication one is proved and whether another reduction exists is open.
I found no sentence claiming `H_SUM^eta` is *not* EQUIV-strength. The
`m=1` collapse of the universal-`m` variant (audit [G] of the hsum note)
is not available at `m=n0`, as the note says.

## 4. Item (4): Corollary SANDWICH-CORR - PASS

`H_SUM^eta =>` exact class sums at factor `B0 n0`; for one anchor
(`x=1`) the `B0` factor is not needed. The EQUIV forward encoding has
`Lambda = 3SL + O(b+L1) = O(L)` (`S = S(b)` fixed), so

```
O(n0(Lambda,u) * Lambda) = O(b^2 Lambda (u+ln Lambda) * Lambda)
                         = O(b^2 L^2 (u+lnL)).
```

This is a positive reduction: it shows `H_SUM^eta` suffices for BIN-CORR at
quadratic cost. It is not a lower bound and says nothing against a better
route; the note says exactly that. PASS.

## 5. Item (5): Theorem M-CONST - FAIL as written, PASS with repair R-B3

**What is correct.** Evaluating the `M+1` boundary values of `G`, each an
`O(L)` scan, plus `M` subtractions and at most one hole correction
`R(0)`, costs `(M+1)L + O(L)` word-RAM operations and `O(L)` extra
words. `M = ceil((L-2)/b)`. Hence `M = O(1)` gives `O(L)` per read. My
checker [C] confirms `M = ceil((L-2)/b)` on the partition and the count
shape.

**What is wrong.**

1. The range. The note says "for every `K >= 1` and every
   `b >= (L-2)/K` ... `H_SUM` holds at every `L <= (K+1)b`" and the
   proof says "`L <= (K+1)b` means `K >= (L-2)/b`". The latter is false.
   The exact equivalence is
   `M <= K  <=>  (L-2)/b <= K  <=>  L <= Kb + 2`,
   not `L <= (K+1)b`. Counterexample: `K=1`, `b=3`, `L=6` gives
   `M = ceil(4/3) = 2 > 1`, while `L = 6 = (K+1)b`. The same failure
   occurs at `K=1, b=5, L=10` (`M=2`). On `L <= (K+1)b` one only has
   `M <= K+1`, hence cost `(K+2)L + O(L) = O(K)L`.
2. Uniformity. `H_SUM(b,B0)` is one hypothesis whose constant may depend
   only on `(b,B0)`. M-CONST's constant is `O(K)` with `K ~ L/b`; it
   grows with `L/b`. So M-CONST does **not** prove `H_SUM(b,B0)` on any
   unbounded `L`-range. The correct statement is a `K`-parameterized
   family: for each fixed `K`, on `L <= Kb+2` the cost is `O(K)L`.
   The phrase "the open content is exactly `L/b -> infinity`" is a fair
   description of where `M` grows, but it must not be read as "`H_SUM`
   is proved for bounded `L/b`".

The audited verifier [D] tests `b = ceil((L-2)/K)`, which is the correct
range `L <= Kb+2`; it never tests the note's larger range, so it passes
despite the error. The note's commit message repeats the pre-repair
sentence; history is not rewritten, the note text is repaired.

**Repair R-B3** (applied): the theorem, its proof, Remark 4.1, the verdict
table and the ledger now state `L <= Kb+2` for `M <= K`, the correct
`M <= K+1` / `(K+2)L` bound on `L <= (K+1)b`, and explicitly that this is
not the uniform `H_SUM` hypothesis.

## 6. Item (6): `BLOCK-SUM(b)` and the claimed bracket - PASS with repair R-B4

**Problem statement.** "Given `L`, `x in [1,B0]`, `b >= 1`, a binary read
`u` of length `L`, output all `M = ceil((L-2)/b)` class sums `S_J`
exactly in worst-case `O(L)` word-RAM time and `O(L)` extra space."
Precise, and by BOUNDARY equivalent to the `M+1` boundary values of `G`
or the `M` block sums of `R` over the shifted classes.

**Equivalence to the packet's question.** `BLOCK-SUM(b) => H_SUM^eta`
(compute per read, average over `m = n0`). `H_SUM^eta => BLOCK-SUM(b)`
with `O(L)` relaxed to `O(n0 L)` (feed `n0` equal reads, round). Correct
up to the `n0` factor.

**Known rows.**

- `b=1`: `BLOCK-SUM(1)` is `H_SUM(1,B0)` per read (any `n` by running
  per read; `n=1` conversely), hence linear-time BIN-CORR by (I-EQUIV).
  Correct.
- `M=O(1)`: `O(L)` by M-CONST (constant `O(M)`). Correct.
- `O(ML) = O(L^2/b)` per read: BOUNDARY. Correct.
- `O(L log L)` per read: FFT, (I-KINDS) kind (ii). Correct.
- `O(L)` for `2 <= b << L`: open. Correct.

**The bracket is not a bracket.** `O(L^2/b)` and `O(L log L)` are both
*upper* bounds; the better is `O(min(ML, L log L))`. Neither is a lower
bound: at `b=2`, `ML ~ L^2/2` is much larger than `L log L`; at `b=L/2`,
`ML = 2L` is much smaller than `L log L`. The only trivial lower bound is
the output size `Omega(M) = Omega(L/b)` plus reading the input. My
checker [D] checks both regimes and the `M = O(1) <=> b >= (L-2)/K`
equivalence.

**Repair R-B4** (applied): `§5` and the ledger now say "upper bounds
`O(ML)` and FFT `O(L log L)`, no nontrivial lower bound" instead of
"open between".

## 7. Item (7): word-RAM model - PASS with clarification

`§1.1` states word size `w = Theta(log(nL))`, input `n` reads of `L` bits
(`nL` bits, `Theta(nL/w)` words), `O(L)` preprocessing words, output
`M <= L` words, worst-case bounds. This matches the scope lock's
`O(nL)` for `n >= 1` including preprocessing and output (the empty-input
`O(L)` clause is not used here).

Clarification: `G <= 3L^2` needs `2 log L + O(1)` bits. `w = Theta(log(nL))`
with an unspecified constant can accommodate it, and the note's model
says one word holds any polynomial in `nL`; a strict `w = log(nL)` reading
would need a constant number of words. Either way this is bounded-word
arithmetic, so no hidden time cost. The note says "one word" where
"a constant number of words" is the safe statement (covered by R-B1).
`H_SUM^eta`'s `O(mL)` at `m=n0` is exactly the scope budget `O(nL)` at
the branch scale. PASS.

## 8. Item (8): companion verifier - PASS, coverage gap noted

I ran `python3 docs/research/verify_506_x10_r1_hsum_branch.py`: all
170,617 exact checks pass, including 6,144 boundary/block instances,
18,445 rounding checks and 18,576 exact-Fraction reference checks. It is
finite evidence for its listed instances, as the note says.

Coverage gaps (why (2) and (5) survived it):

- no check of `G`'s periodicity or magnitude (it never compares
  `G(s+L)` to `G(s)`, and its `G_ext` is only used in differences);
- no check of the `L <= (K+1)b` range; [D] tests only
  `b = ceil((L-2)/K)`;
- [D]'s ratio check is a trivial inequality
  (`ratio_num > 112500*b*4`), and [F] uses `u+1` in place of `u+lnL`
  (a valid lower-bound proxy for `n0`, not the exact ceiling).

These are not false claims about the verifier, only limits of what it
proves. My independent checker covers the missing finite cases.

## 9. Independent checker

[`verify_506_x10_r1_hsum_branch_audit.py`](verify_506_x10_r1_hsum_branch_audit.py)
(standard library + `Fraction`, no shared code, no floating point in
decisions, no randomness): **450,508 exact checks pass**.

- **[A]** Boundary/block identities (33,164 class comparisons, 7,292
  hole-corrected; both placements), `R` periodicity, `G` non-periodicity
  with the exact defect `|u| sum v`, `G <= 3L^2` and witnesses with
  `G > 2L^2`.
- **[B]** `|J| eta <= 3/20 < 1/2`; 41,526 exact rounding checks;
  `n0` ceiling arithmetic; `Theta(B0 n0)` factor; exact `ln 2` brackets
  from the `atanh(1/3)` series.
- **[C]** `M = ceil((L-2)/b)`; `M <= K <=> L <= Kb+2`; the counterexample
  to `L <= (K+1)b`; `M <= K+1` and `(K+2)L` on that range; growth of the
  constant with `L/b`.
- **[D]** `BLOCK-SUM` counts; `M = O(1) <=> b >= (L-2)/K`; both displayed
  bounds are upper bounds in opposite regimes.
- **[E]** Partition facts (both placements), `|A_x| = L-2`,
  `b_max <= b`, sizes differ by at most one, `b_min >= b_max/2`, at most
  one class meets the hole.
- **[F]** Word-RAM magnitudes `Q <= 3L`, `G <= 3L^2`, `R <= L`, `M <= L`.

Re-run as context: `verify_506_x10_r1_hsum.py` 25,574 checks;
`verify_506_x10_r1_hsum_audit.py` 154,802 checks;
`verify_506_x10_r1_hsum_eta.py` 47 checks;
`verify_506_x10_r1_hsum_eta_audit.py` 85 checks. All pass.

## 10. Repairs applied (signed commit on this branch)

- **R-B1** (`x10-r1-hsum-branch-506.md` `§2`, Remark 2.1): `G` is not
  `L`-periodic (`G(s+L)=G(s)+|u| sum v`), `G <= 3L^2` instead of `2L^2`,
  `G` only at `s >= 0`, `(i)` for `s >= 0`, boundary shorthand clarified.
- **R-B2** (`§0`, `§3`, `§6`, ledger): `H_SUM^eta` re-proves exact
  `H_SUM` only at a `Theta(B0 n0)` factor; the replication obstruction is
  stated in word-operation units.
- **R-B3** (`§0`, `§4`, Remark 4.1, ledger): `M <= K` on `L <= Kb+2`
  (not `L <= (K+1)b`), `M <= K+1` / `(K+2)L` on the larger range, and the
  explicit statement that this is a `K`-parameterized bound, not the
  uniform `H_SUM` hypothesis.
- **R-B4** (`§5`, ledger): `O(ML)` and FFT `O(L log L)` are upper bounds,
  not a bracket; no nontrivial lower bound.

Not repaired (not a small edit, and not claimed): an `O(L)`-per-read
algorithm for `BLOCK-SUM(b)` with growing `M`; EQUIV-strength or its
negation for the branch-scale `H_SUM^eta`; `B > L` completeness; leaf O3
proper.

## 11. Ledger

- **Question.** Independent audit, before merging into `optimal-noisy`, of
  the #506 milestone-2 branch-scale `H_SUM^eta` note at exactly
  `eps = 1/20`: merged definitions and import scopes, Theorem BOUNDARY
  (hole correction, wrap), Theorem SANDWICH (both directions, rounding,
  time factor, route limitation), Theorem M-CONST (operation count,
  range), `BLOCK-SUM(b)` and its claimed bracket, and the word-RAM model.
- **Result.** Items (1), (4), (7) **PASS**; (2) **PASS with repair
  R-B1** (`G` periodicity/magnitude); (3) **PASS with repair R-B2**
  (sandwich wording, replication accounting); (5) **FAIL as written ->
  PASS with repair R-B3** (`M <= K` needs `L <= Kb+2`, and the bound is
  `K`-parameterized, not uniform `H_SUM`); (6) **PASS with repair R-B4**
  (two upper bounds, not a bracket); (8) **PASS with a coverage gap
  noted**. The BOUNDARY/SANDWICH reductions and the `BLOCK-SUM`
  identification are sound. `H_SUM^eta` computability remains **open**;
  no milestone completion.
- **Epistemic class.** Research audit. The identities, rounding and
  counting statements are re-derived here from the definitions; finite
  checks are verified-finite evidence for listed instances only. No
  Lean/kernel check.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; `R1 (3C)` at
  `h = L = B`, `L > L1`, `x in [1,B0]`, fixed `b`; word size
  `Theta(log(nL))`; per-fixed-`b` reading of `H_SUM`/`H_SUM^eta`; imports
  at their audited scopes (R-H1 branch-scale definition).
- **Evidence.** Hand re-derivations (`§§1-8`);
  `verify_506_x10_r1_hsum_branch_audit.py` (450,508 independent exact
  checks); re-run of `verify_506_x10_r1_hsum_branch.py` (170,617 checks)
  and of the four imported `hsum`/`hsum-eta` verifiers (25,574 + 154,802
  + 47 + 85 checks); `git merge-tree` into `origin/optimal-noisy` clean;
  `python3 scripts/check-research-docs.py` passes.
- **Failed approaches.** The audited note's `M <= K` on `L <= (K+1)b`
  (false: `K=1, b=3, L=6`), its `G` periodicity and `G <= 2L^2` (false),
  and its "open between `O(L^2/b)` and `O(L log L)`" (not a bracket).
  All are repaired; none of them was load-bearing for the BOUNDARY or
  SANDWICH identities. No `O(L)` algorithm for `BLOCK-SUM(b)` at growing
  `M` was found, and no lower bound.
- **Recommended next packet.** (a) `BLOCK-SUM(b)` at growing `M`: an
  `O(L)`-per-read algorithm, or a proof that it is EQUIV-strength for
  every fixed `b >= 2` (e.g. by recovering individual lags from several
  anchors), or a lower bound; (b) a length-`h` accepting certificate for
  `B > L`; (c) `X9'` on `R1reg \ W_R1`. Merge the audited note into
  `optimal-noisy` once this audit is reviewed.
- **Branch and commit.** `research/506-s50-hsumbranchaudit-20261215`,
  based on `e076c96` with `origin/optimal-noisy` merged in; signed
  commits (Otto Jung, GPG `-S`, co-authored by the managed audit agent
  identity); pushed to origin (verified with `git ls-remote`); no merge
  into `main`; no GitHub post.
