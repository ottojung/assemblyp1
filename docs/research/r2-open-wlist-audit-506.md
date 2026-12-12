# Independent audit of the `R2_open'` `W*` list note (#506 milestone 2, `X8'`, `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2wlaudit-20261212`, based on the newest
`origin/optimal-noisy` at `f5e762c6`. I wrote neither the audited note nor its
verifier. Audited objects: `docs/research/r2-open-wlist-506.md` and
`docs/research/verify_506_r2_open_wlist.py` at `835eca3d` on
`origin/research/506-s49-r2wlist-20261212` (commits `15177ad0`, `b6b19896`,
`1a2a1e37`, `835eca3d`, based on the older tip `55a9e051`). Exactly
`epsilon = 1/20` throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **Full `X8'` and milestone 2
remain open.**

Context read on `origin/optimal-noisy` at `f5e762c6`:
[r2-open-wstar-506.md](r2-open-wstar-506.md) with
[r2-open-wstar-audit-506.md](r2-open-wstar-audit-506.md) and
[r2-open-wstar-reaudit-506.md](r2-open-wstar-reaudit-506.md),
[composition-506.md](composition-506.md),
[composition2-promise-506.md](composition2-promise-506.md) (Definition P),
[composition3-promise-506.md](composition3-promise-506.md) (Definition V,
`X5`), [shared-verify-composition-506.md](shared-verify-composition-506.md)
(the shared `VERIFY_u`), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(the scope lock), and the audited imports
([r2-low-distance-closure-506.md](r2-low-distance-closure-506.md),
[r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md),
[r2-open-rivals-506.md](r2-open-rivals-506.md)).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The four small repairs (Sec. 5.1 comparable reduced lengths with ratio `2 lambda^4 (max/min)^2`; Prop. 6.1 on rotation classes; Block G full `l1 = 8/lcm`; Remark 4.1 restricted to non-rotation pairs), and where they live | **PASS**: each repair re-derives exactly (Sec. 2). The branch adds only two new files and does not edit `r2-open-wstar-506.md`; neither new file exists on the newest tip, and the merge is clean. One semantic duplication with the `W*` note and one stale premise sentence remain; the resolution is in Sec. 2.5 |
| 2 | The lag-pair projection `C >= lambda^4 D_d(a)^2/8`, the two-block consequence `C >= (lambda^4 L/72)(L/lcm^2)`, and the exhaustive ratios at `L = 2..7` | **PASS**: both re-derived (Sec. 3.1-3.2); my own exhaustive code reproduces `0.8429, 2.8732, 6.0719, 10.4787, 16.0811, 22.8752` at `L = 2..7` (Sec. 3.3) |
| 3 | Items 3 and 4 are not proved / not constructed; nothing open called proved; the obstructions accurate and not overstated as impossibility | **PASS with repair**: every status is `NOT DECIDED`/`NOT PROVED`/`NOT CONSTRUCTED`/`OPEN`, and no impossibility is claimed; both obstruction statements re-derive (Sec. 4). Repair: "every true window is observed `Omega(B^3)` times" must read "is the underlying window of `Omega(B^3)` reads"; exact-window observation is not what is proved, and noise correction is exactly the missing step |
| 4 | Run the shipped verifier; independent exact verifier; merge safety into the newest tip; merge-commit count | **PASS**: the shipped verifier runs and prints 165 checks (independently counted by tracing `check()`); my verifier runs 582 checks and imports nothing from it; `git merge-tree` exits `0` with tree `92e251e6e7574b478249287014cd4130b36ffd3f`; 0 merge commits in `origin/optimal-noisy..835eca3d` (4 commits) (Sec. 5) |

Headline: **the four repairs are correct, the lag-pair lemma and its
two-block consequence are correct, and the exhaustive ratios reproduce
exactly.** The two-block family is genuinely not at the lcm scale. The
remaining items are honestly open: `W*` is not pinned in general, the general
matching upper bound is not proved, and the list is not constructed. I found
one wording overstatement (exact-window observation) and no false theorem, no
false finite value and no impossibility claim.

## 1. Method

I read the audited note and verifier at `835eca3d`, the repaired `W*` note
with its audit and re-audit, Definition P and V, the shared `VERIFY_u`, and the
scope lock. I re-derived every analytic claim from the definitions and the
cited audited statements rather than from the audited arithmetic. I wrote the
independent verifier
[`verify_506_r2_open_wlist_audit.py`](verify_506_r2_open_wlist_audit.py)
(standard library only, no import of any shipped verifier, exact
`int`/`Fraction` except the labelled exhaustive Chernoff block), ran the
shipped verifier separately, and independently counted its `check()` calls
with `sys.settrace` instead of trusting the printed total. I tested the merge
with `git merge-tree`. No verdict rests on agreement between agents.

## 2. Item 1: the four repairs

The audited note states R1-R4 as repairs of the re-audit's residual findings
(`r2-open-wstar-reaudit-506.md` Sec. 4.1-4.3 and Sec. 6). Each is re-derived
here from the definitions.

### 2.1 R1: comparable reduced lengths

Statement: for a letter-matching pair, `a = h_S/g`, `b = h_T/g` coprime,
`H = g max(a,b)`, `lcm = g a b`, and the ratio of the closure bound
`2 lambda^4/lcm^2` to the lcm scale `g^2/H^4` is
`2 lambda^4 (max(a,b)/min(a,b))^2`; hence an lcm-scale pair needs
**comparable**, not bounded, reduced lengths.

Re-derivation: substitute `lcm = g a b` and `H = g max(a,b)`:
`(2 lambda^4/(g^2 a^2 b^2))/(g^2/(g^4 max(a,b)^4))
 = 2 lambda^4 max(a,b)^4/(a^2 b^2)
 = 2 lambda^4 (max(a,b)/min(a,b))^2`.
The closure bound used is Theorem 3.1 of the closure note at `m >= 2`:
`C >= (2lambda)^{2m}/(8 lcm^2) >= 2lambda^4/lcm^2` since `m >= 2` and
`4lambda^2 = 784/225 > 1`; the `F_L` case `a = 1` is closure Sec. 4.2. The
conclusion is correctly stated as a necessary condition, not a decision.
The `F_L` specialization (`a = 1`) is right, and the two-block family
(`a = L`, `b = 2L-1`, ratio tending to `8 lambda^4`) is the right witness that
"bounded" is too strong. My verifier checks the algebra for several coprime
pairs, `(1000,1001)`, `(1,1000)`, `gcd(L,2L-1) = 1`, the two-block ratio
`< 8 lambda^4`, and `a = 1, b = 2` at `8 lambda^4`.

### 2.2 R2: Proposition 6.1 on rotation classes

Statement: the corrected Proposition 6.1' works with a list of rotation
classes, so the union bound ranges over non-truth classes only.

Re-derivation: if `T = S_x` is a rotation, the window multiset is unchanged
and `q_T = q_S`; then `C(q_S,q_T) = 0` and `Pr[log(q_T/q_S) >= 0] = 1`, so the
Chernoff step gives no decay, and the equal-length lcm bound (closure
Corollary 3.2) is stated for `T` not a rotation. Quotienting the list by
rotations removes exactly these classes. In the proof, every remaining
class is non-rotation, and the length split is exhaustive: `|T| != 2L` gives
`|T| <= B` from the list definition, so the `F_L` mismatch bound
`c_W/(L B^2)` applies; letter matching is covered by `2lambda^4/h_T^2`;
`|T| = 2L` is covered by `98/(225(2L)^2)`. The arithmetic
`98/(225(2L)^2) >= c_W/(L B^2)` for `B >= 2L` and `c_W = 49/43200`, and
`2lambda^4 L >= c_W`, both check exactly. The proposition remains explicitly
conditional and is not Definition P.

### 2.3 R3: Block G full `l1`

Statement: for `F_L = A^{L-1} C G T A^{L-3} C` and
`T_L = A^L C G T A^{L-3} C`, the full letter `l1` distance is `8/lcm`, split
`4/lcm` for `A` and `4/lcm` for `C+G+T`.

Re-derivation: `lcm = 2L(2L+1)`, and
`A: (2L-4)/(2L) - (2L-3)/(2L+1) = -4/lcm`,
`C: 2/(2L) - 2/(2L+1) = 2/lcm`,
`G = T: 1/(2L) - 1/(2L+1) = 1/lcm`.
Sum of absolute values: `4+2+1+1 = 8`, and the `C+G+T` part is `4`. Correct.
The label `4/lcm` in the `W*` note understated it; this is a label repair, not
a change of any check.

### 2.4 R4: Remark 4.1 on non-rotation pairs

Statement: the equal-length two-point sandwich is asserted for non-rotation
pairs only.

Re-derivation: a rotation pair has `q_T = q_S`, hence `C = 0`, while the
displayed bound `(ln 2/30000)/(L(3+ln L))` is positive; the two-point bound
`N* >= c t/C(S,T)` is vacuous at `C = 0`. Restricting the quantifier is the
correct repair. The algebra `t/(t+ln L) >= 3/(3+ln L)` for `t >= 3` is
`(t-3) ln L >= 0`, which my verifier checks by cross-multiplication as well as
on a grid.

### 2.5 Where the repairs live, and merge consequences

The branch changes exactly two files, both added:
`docs/research/r2-open-wlist-506.md` and
`docs/research/verify_506_r2_open_wlist.py`. It does **not** edit
`r2-open-wstar-506.md`, and neither new file exists on the newest
`origin/optimal-noisy`; `git merge-tree --write-tree origin/optimal-noisy
835eca3d` exits `0` with tree `92e251e6e7574b478249287014cd4130b36ffd3f` and no
conflicts. So there is no textual merge conflict.

There is a **semantic** duplication to resolve after merging. The `W*` note on
the newest tip still carries the unrepaired sentences in its body: bounded
reduced lengths in Sec. 5.1, the `4/lcm` Block G label, and the
"every pair of length-`L` truths" quantifier of Remark 4.1 (its status line
already records the re-audit's scope slip, but the body is unchanged), and its
Proposition 6.1 does not quotient rotations. After the two notes coexist, a
reader sees the old and the corrected statements side by side. Resolution:
fold R1-R4 into `r2-open-wstar-506.md` in a later packet (or make the new note
explicitly supersede those four sentences). Also, the new note's premise
sentence that the `W*` note is "not on `origin/optimal-noisy`" is true at its
base `55a9e051` but false against the newest tip; update it when rebasing.

## 3. Item 2: the lag-pair projection and the two-block family

### 3.1 Lemma 3.2 re-derived

For letter-matching `S,T`, `1 <= d <= L-1`, `a` a letter,
`p_d^W(a,a) = Pr_{x uniform}(W_x = W_{x+d} = a)` and
`D_d(a) = p_d^S(a,a) - p_d^T(a,a)`:

```
Pr_{q_S}(y_0=a,y_d=a) - Pr_{q_T}(y_0=a,y_d=a) = lambda^2 D_d(a),
C(q_S,q_T) >= lambda^4 D_d(a)^2/8.
```

Projection: `K(a|c) = 1/60 + lambda 1[c=a]`, so for a window `c c'` at lag
`d`, the probability of `(y_0,y_d) = (a,a)` is
`sum_{c,c'} p_d(c,c') K(a|c) K(a|c')`
`= (1/60)^2 + (lambda/60) [freq_a + freq_a] + lambda^2 p_d(a,a)`.
Between `S` and `T` the constant and the frequency term cancel because the
letter frequencies agree (equivalently, `p_d^S - p_d^T` has zero row and
column sums), leaving `lambda^2 D_d(a)`. For the divergence: at `s = 1/2`,
`BC_{1/2}` for Bernoulli parameters `p,q` is `1 - H^2/2` with
`H^2 = (sqrt p - sqrt q)^2 + (sqrt(1-p) - sqrt(1-q))^2`, so
`C >= -log BC_{1/2} >= H^2/2`; and
`H^2 >= (sqrt p - sqrt q)^2 = (p-q)^2/(sqrt p + sqrt q)^2 >= (p-q)^2/4`.
Hence `C >= lambda^4 D_d(a)^2/8`. Correct.

### 3.2 Corollary 3.3 re-derived

For `S_L = A^L C^L` (`h_S = 2L`) and
`T_L = A^L C^L A^{L-1} C^{L-1}` (`h_T = 4L-2`), `g = 2` and
`lcm = 2L(2L-1)`. For `1 <= d <= L-1`, a run of `m` `A`s contributes
`max(m-d,0)` ordered same-letter pairs at lag `d`, so
`p_d^S = (L-d)/(2L)` and
`p_d^T = ((L-d)+(L-1-d))/(4L-2) = (2L-1-2d)/(4L-2)`. With common denominator
`2L(2L-1)` the difference is
`[(L-d)(2L-1) - L(2L-1-2d)]/(2L(2L-1)) = d/(2L(2L-1)) = d/lcm`.
At `d = floor(L/2) >= L/3` (true for `L >= 2`), Lemma 3.2 gives
`C >= lambda^4 d^2/(8 lcm^2) >= (lambda^4 L/72)(L/lcm^2)`. Finally
`L/lcm^2 = ((2L-1)/L)^2 L g^2/H^4 >= L g^2/H^4`, so also
`C = Omega(L g^2/H^4)`, and at `L >= 400` the factor `lambda^4 L/72 >= 4.21`
makes the separation `Omega(L)` above `L/lcm^2`. Correct.

### 3.3 Exhaustive ratios recomputed

I recomputed `C = sup_{0<s<1} -log BC_s(q_S,q_T)` over all `4^L` reads with
my own code: exact integer window sums
`57^L S_W(y) = sum_x 57^{L + eq_x - nA_x}` (verified equal to the exact
`Fraction` law for small instances), grouping by
`(#A, S_S, S_T)`, and a 60-digit `Decimal` ternary search for the maximizing
`s`. The results agree with the note's table:

| `L` | `C` (mine) | `C/(L/lcm^2)` (mine) | note |
|---|---|---|---|
| 2 | 0.011706570 | 0.8429 | 0.8429 |
| 3 | 0.009577336 | 2.8732 | 2.873 |
| 4 | 0.007744766 | 6.0719 | 6.072 |
| 5 | 0.006468358 | 10.4787 | 10.479 |
| 6 | 0.005537577 | 16.0811 | 16.081 |
| 7 | 0.004834158 | 22.8752 | 22.875 |

The packet's rounded values `0.84, 2.87, 6.07, 10.48, 16.08, 22.88` are
confirmed. The equal-frequency family also reproduces:
`(2, 0.027720891, 0.8871)`, `(3, 0.070296227, 3.3742)`,
`(4, 0.054064584, 3.4601)`, `(5, 0.042825409, 3.4260)`.
The `L = 2` value `0.8429 < 1` is no contradiction with the asymptotic claim:
Corollary 3.3's factor `lambda^4 L/72` is below one at small `L` and above one
from `L >= 95`; at `L >= 400` the lower bound is already `>= 4.21 L/lcm^2`.
The values are exhaustive but numeric (the exponent is transcendental), so
they remain evidence for the finite instances, not a proof of Corollary 3.3
(which is proved analytically).

## 4. Item 3: statuses and the obstructions

**Nothing open is called proved.** The verdict table gives
`TWO-BLOCK DECIDED, GENERAL OPEN`, `NOT PROVED`, `NOT CONSTRUCTED`, and
`X8' / milestone 2: OPEN`; the header says "partial result", "not
independently audited"; Sec. 7 lists the open items and says "This is an
obstruction, not an impossibility proof". The `L = 12` survivor is used only
against count matching, and the note explicitly says it "does not refute the
list route".

**(a) The `Theta(L^2)` window-count variance on clustered truths.** I
re-derived the exact identity
`Var_X(N_a(X)) = L f(1-f) + 2 sum_{d=1}^{L-1}(L-d)(p_d(a,a)-f^2)`, and checked
it against direct enumeration in my verifier. For `S = A^{h/2} C^{h/2}` and
`L <= h/2`, `p_d(A,A)-f^2 = 1/4 - d/h` on the relevant range, so the sum is
`Theta(L^2)`; for the two-block truth `A^L C^L` the exact value is
`(L^2+2)/12`. The note uses this only to say that the insertion-rival chain
with variance proxy `Theta(L^2)` gives `g^2 L^2/H^4`, a factor `L` above the
target `L g^2/H^4`, and that a different rival or a stability argument is
needed. That is an accurate obstruction, not an impossibility claim. (The
argument needs `h/L` bounded away from 1, which the note's `L <= h/2`
parenthetical states.)

**(b) The missing scale-free multiplicity recovery, noise union bound and
`VERIFY_u` certificate.** These are all genuinely missing. Lemma 5.1 only
turns an *exact* spectrum into a singleton: the total multiplicity gives `h`,
the singleton fibre gives uniqueness up to rotation, and Hierholzer recovers
the class in `O(h)`. The observed multiplicity vector is `(nL/h) m`, not `m`,
and `h` is not observed, so the scale and the primitive scale selection are
unproved; a scaled vector `c m` corresponds to `S^c`, but other Eulerian
circuits at scale `c` are not excluded. Reads are noisy, so a noise-correction
union bound over the `h` candidates is needed. And `VERIFY_u` assumes no
soundness (Definition V): the structural tag `0` accepts `(g, spectrum(g))`
without a `(P-sound)` proof, and tags `1`-`5` are the block branches whose home
classes (`W_R1`, `W_band`, `W_band^(7/20)`, `W_band^(8/25)`, `H_gamma3`) do
not contain `F_L` (shared-verify note, Sec. 3.0-3.1). So the branch is at most
`(P-complete)` even with a singleton list, exactly as the note says.

**Repair (wording).** In the short answer and Sec. 5.2, "every true window is
observed `Omega(B^3)` times" is not what the displayed count proves: each
window is the *underlying* window of `nL/h >= C c_B B^3 t` reads in
expectation, while a read equals that window exactly only with probability
`q_W(window)`, which can be exponentially small in `L`. The exact-window
multiplicity is precisely what noise correction would have to recover. The
note's own step 2 says noise correction is missing, so this is a wording
repair, not a claimed theorem.

**Not impossibility.** Both obstructions are stated as method limits with an
explicit "a different rival/statistic is needed" and "no such argument exists
in the accepted notes"; the `L = 12` survivor refutes a statistic-matching
method only.

## 5. Item 4: verifiers and merge safety

**Shipped verifier.** `python3 verify_506_r2_open_wlist.py` (sha256
`103594ae...d888ec`, identical to the file at `835eca3d`) runs in 13.4 s and
ends `OK: 165 exact checks passed (A-F, H and I exact; G exhaustive reads
with 60-digit Decimal Chernoff exponents, no sampling)`. Wrapping `check()`
with `sys.settrace` on a fresh run counts exactly 165 calls, so the printed
total is not merely asserted. Blocks A-F, H and I are exact `int`/`Fraction`;
block G enumerates all reads exactly but optimizes a transcendental exponent
in `Decimal`, and the note labels it evidence.

**My independent verifier.**
[`verify_506_r2_open_wlist_audit.py`](verify_506_r2_open_wlist_audit.py)
(standard library only, no import of any shipped verifier) runs 582 checks in
about 43 s. It re-derives: the channel constants and `E_q0 r^2 = 46327/855`;
the exact read law in `Fraction` and integer form, normalization and rotation
invariance; R1's ratio algebra; R2's rotation laws and the two covering
inequalities; R3's `8/lcm` split at `L = 12,400`; R4's positivity and the
`t`-algebra; the exhaustive two-block values at `L = 2..7` and equal-frequency
at `L = 2..5`; the window-variance identity by direct enumeration and
`(L^2+2)/12` for the two-block truth; the lag-pair projection identity, the
two-block `d/lcm` difference, and the Corollary 3.3 arithmetic, including that
the exact exhaustive `C` lies above both analytic bounds.

**Merge safety.** With the newest `origin/optimal-noisy` at
`f5e762c6`:

| fact | value |
|---|---|
| merge-base with `835eca3d` | `55a9e051` |
| commits in `origin/optimal-noisy..835eca3d` | 4 |
| merge commits in that range | 0 |
| `git merge-tree --write-tree` | exit 0, tree `92e251e6e7574b478249287014cd4130b36ffd3f` |
| files the branch changes | only the two added files, absent on the tip |

The four commits are authored and committed by
`Otto Jung <otto.jung@vauplace.com>`, signed with key `1BEDDF96D7B1BA2B`
(good signature, unknown trust), each carrying
`Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>`.

## 6. Findings

1. **PASS:** R1-R4 are correct; the ratio is
   `2 lambda^4 (max/min)^2`, the rotation quotient is necessary,
   `l1 = 8/lcm`, and the non-rotation quantifier is necessary.
2. **PASS:** Lemma 3.2 and Corollary 3.3 re-derive; the exhaustive two-block
   ratios at `L = 2..7` are reproduced exactly (to the displayed digits) by
   independent code.
3. **PASS with repair (wording):** the obstructions are accurate and not
   impossibility claims; "observed `Omega(B^3)` times" should be "the
   underlying window of `Omega(B^3)` reads".
4. **PASS:** the shipped verifier is exact where claimed and its 165 checks
   are independently counted; the merge into the newest tip is clean with no
   merge commits.
5. **Minor, merge-time:** the `W*` note's body still carries the four
   unrepaired statements, so the corrections live only in the new note; fold
   them into the `W*` note (or cross-reference explicitly). The new note's
   "not on `origin/optimal-noisy`" premise is stale against the newest tip.
6. **Minor, scope:** the two-block family's membership in `C_506` is not
   checked, so Corollary 3.3 is a statement about the separation of those
   two words, not about an admissible `W*` pair; the note does not claim
   otherwise.

## Ledger

* **Question.** Independent adversarial audit of the `R2_open'` `W*` list
  note at `835eca3d` on `research/506-s49-r2wlist-20261212`: are the four
  small repairs correct and where do they live; do the lag-pair projection
  and the two-block consequence re-derive and do the exhaustive ratios at
  `L = 2..7` reproduce; are items 3-4 honestly unproved/unconstructed with
  accurate, non-impossibility obstructions; do the shipped verifier, an
  independent verifier and the merge facts hold.
* **Result.** All four packet items pass; one wording repair ("observed
  `Omega(B^3)` times" means the underlying window of that many reads) and two
  merge-time/minor notes. The four repairs are correct; Lemma 3.2 and
  Corollary 3.3 are correct; the exhaustive ratios `0.8429, 2.8732, 6.0719,
  10.4787, 16.0811, 22.8752` reproduce; the shipped verifier's 165 checks are
  independently counted; the merge into the newest tip is clean with zero
  merge commits. `W*` general, the matching upper bound and the list remain
  open.
* **Epistemic class.** Independent audit: analytic re-derivations conditional
  on the audited imports at their scopes, exact finite computations in my own
  582-check verifier, a separate run of the shipped verifier, and git merge
  tests. Block G (both verifiers) is exhaustive enumeration with a
  high-precision numeric exponent: evidence, not proof. No Lean.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `C_506`, `R2`, `R2_open'` as quoted; the audited lcm theorem with
  cross-length `p_S != p_T`; the audited Bernstein/Chernoff lemmas; the `F_L`
  slice bounds; Definition P/V and the shared `VERIFY_u`; `X5(2)` with
  `c_B = 1/52500` and `X5(3)`.
* **Evidence.** Secs. 2-5;
  [`verify_506_r2_open_wlist_audit.py`](verify_506_r2_open_wlist_audit.py)
  (582 checks, block G numeric only); the shipped verifier run separately
  (165 checks, independently counted); the `git merge-tree` and
  `git rev-list` facts.
* **Failed approaches.** Trying to make the two-block family an admissible
  `W*` pair without checking `C_506` membership (not established); trying to
  read "observed `Omega(B^3)` times" as exact-window observations (false for
  large `L`, since exact reads have exponentially small probability);
  deriving an exact closed form for the Chernoff exponent (transcendental;
  used 60-digit `Decimal` ternary search instead).
* **Recommended next packet.** (i) Fold R1-R4 into
  `r2-open-wstar-506.md` so the tip has one version of each statement.
  (ii) Decide the equal-frequency family `a = 1, b = 2` (prove
  `C = Theta(L/lcm^2)`: a lower bound needs a statistic with `O(L)` variance,
  an upper bound an exact `chi2`/KL computation). (iii) Seek the stability
  argument turning a near-minimal pair into a sparse/structured truth, or a
  clustered pair with `C = o(L g^2/H^4)`. (iv) Work out the scale-free
  spectrum estimator, the noise-correction union bound and the `(P-sound)`
  certificate for the singleton list.
* **Branch and commit.** `research/506-s49-r2wlaudit-20261212`, based on
  `origin/optimal-noisy` at `f5e762c6`; this note and its verifier are
  committed on the branch (signed), not merged.
