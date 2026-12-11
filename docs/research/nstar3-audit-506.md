# Independent audit of the third N* separation note (#506)

Status: **independent audit**, session 49. The auditor wrote neither the
audited note nor its verifier. Audited source, fetched from
`origin/research/506-s49-nstar3-20261211` at `e89d97b`:

* `docs/research/nstar3-uniform-separation-506.md`, with
  `docs/research/verify_506_nstar3.py`.

Context read first: the accepted notes on `main` (`docs/research/*-506.md`),
`docs/research/nstar2-separation-506.md` and
`docs/research/nstar-audit-506.md` on `origin/optimal-noisy` (the
`nsaudit` material at `855561a`), and the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Scope is exactly the #506 lock: `epsilon = 1/20` symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths
with singleton own-length `L`-spectrum fibre, unknown length `L <= h <= B`,
`L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common
length `L`; the estimator receives neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, with
worst-case word-RAM `O(nL)`. No other noise rate is considered and no
milestone completion is claimed.

Finite verifier (independent code; it imports neither shipped verifier):

    python3 docs/research/verify_506_nstar3_audit.py

It ends with `OK` (about five seconds). All verdicts below are per claim.

## 0. Verdict summary

| # | Claim | Verdict |
| --- | --- | --- |
| 1 | `A^{h-2}BC` / `A^{h-2}CB` are in the #506 class and `KL = c_L/h^2 + O_L(h^-3)` | **PASS with stated repairs** (defect-window count; `c_L` identity extends to all `L`) |
| 2 | `c_L = (L-1)(v5^2 - beta^2)` for `L = 2..5` | **PASS**; in fact for every `L >= 2` (proof supplied in Sec. 1.3) |
| 3 | `k* = 2`: `KL >= 2 lambda^4/h'^2 >= 2 lambda^4 L/B^4` | **PASS with stated repair**: `2 lambda^4 = 1.517669...`, not `1.417` |
| 4 | Corrected all-`k*` bound `KL >= 2(2 lambda^L - (19/20)^L)^2/h'^2` | **FAIL as proved**; the `l1` step is false and the statement is not established (no counterexample found). The constant is positive only for `L <= 39` |
| 5 | Theorem B's proof is invalid for `k* >= 3` (counterexample `0000101`/`0001001`) | **PASS**; the counterexample is correct, and only `k* = 2` survives as proved |

Notation: `lambda = 14/15`,
`v5 = 45472/855`, `beta = 784/855`, `alpha = v5 - beta = 784/15`,
`Z_a(y) = K(y|a)/K(y|A) - 1` under the all-`A` read law `q_A`.

## 1. Claim 1: the transposition pair

### 1.1 Class membership

Let `S = A^{h-2}BC`, `T = A^{h-2}CB`, `h >= L >= 2`, with distinct
`A, B, C`.

* Primitivity: a proper power of a word of length `p | h` would repeat the
  single `B` and the single `C`; `S` and `T` have exactly one of each.
* Singleton own-length `L`-fibre: in the `L`-spectrum of `S` there is
  exactly one window beginning with `B`, namely `BC A^{L-2}`, and exactly
  one beginning with `C`, namely `CB A^{L-2}`; every other window begins
  with `A`. Any word `W` of length `h` with that spectrum therefore has one
  `B` and one `C`, the successor of `B` is `C`, the successor of `C` is
  `B`, and all other letters are `A`; so `W` is a rotation of `S`. The same
  holds for `T`. At `h = L` the spectrum is the multiset of the `h`
  rotations, and the conclusion is immediate; for `h > L` the argument
  above applies. This is a proof for all `h >= L`; the verifier also checks
  it exhaustively for `h <= 6`.

**PASS.** The note says "checked exhaustively for small h; the argument of
the nstar2 note applies"; the argument above is the independent version.

### 1.2 The scale `c_L/h^2`

Write `q_S = f_S/h`, `q_T = f_T/h`,
`f_W(y) = sum_x prod_i K(y_i | W_{x+i})`, and
`q_A(y) = prod_i K(y_i|A)`. Every window of `S` or `T` is `A^L` except
those meeting `B` or `C`, so

    f_W = h q_A + b_W,
    b_W = sum_{defect windows} (prod_i K(y_i|w_i) - q_A).

For `h >= L+1` the defect windows are local patterns and `b_W` does not
depend on `h`. Also `sum_y b_W(y) = 0` and `|b_W| <= 2L 57^L`. Since
`q_A(y) >= 60^{-L}`, for `h >= h0(L) := 4L 57^L 60^L` the ratios
`|b_W|/(h q_A)` are at most `1/2`, and the second-order Taylor expansion of
`(1+z) log((1+z)/(1+z'))` has an explicit `O_L(h^{-3})` remainder. The
constant term cancels because `sum_y (b_S - b_T) = 0`, and the `1/h` term is

    c_L = (1/2) sum_y (b_S(y) - b_T(y))^2 / q_A(y).

This is the note's Theorem 1 and the proof is sound. **PASS.**

*Repair (counting sentence).* The note says that of the `2L-2` windows
containing `B` or `C`, "exactly two" contain both. For adjacent `B, C` and
`h >= L+1` the correct counts are: `L` windows contain `B`, `L` contain
`C`, `L-1` contain both, and `L+1` distinct windows contain at least one.
At `h = L` all `h` windows contain both. The verifier checks these counts.
The bound on `b_W` and the conclusion are unaffected; only the prose count
is wrong.

### 1.3 The identity for `c_L`

For `h >= L+1`, the only windows that contribute to `b_S - b_T` are those
containing both `B` and `C`; single-defect windows cancel between `S` and
`T`, and the linear terms of the two-defect windows cancel by reindexing.
Hence, with `q_A` factored out,

    b_S - b_T = q_A sum_{j=0}^{L-2} W_j,
    W_j = Z_B(j) Z_C(j+1) - Z_C(j) Z_B(j+1).

Under `q_A` the `Z`'s at different positions are independent, with
`E Z_a^2 = v5` and `E Z_a Z_b = beta` (`a != b`). Therefore
`E[W_j^2] = 2(v5^2 - beta^2)`. For `j != j'`, `E[W_j W_{j'}] = 0`: for
`|j-j'| >= 2` the supports are disjoint and `E W_j = 0`; for
`|j-j'| = 1` every term of the product has a single unpaired `Z` at the
left or right position, whose mean is zero. Consequently

    c_L = (1/2) (L-1) * 2(v5^2 - beta^2) = (L-1)(v5^2 - beta^2)

for **every** `L >= 2`. The note asserts this only for `L = 2..5`; the
finite verifier confirms it exactly for `L = 2..6`, and the argument above
is the all-`L` extension. **PASS**, with the stated extension.

### 1.4 The finite table

The exact `L = 2` values are reproduced independently:
`h^2 KL = 589.7, 1275.0, 2082.3, 2579.7` at
`h = 256, 1024, 4096, 16384`, increasing and below
`c_2 = 2827.657`, within 15% at `h = 16384`. This is finite evidence that
the table approaches `c_2` from below; the `1/h^2` law itself is the proved
Theorem 1. The note's Remark 3.1 (the old `(log h)^2/h^2` reading was
pre-asymptotic) is correct as a finite-data remark.

## 2. Claim 2: the `k*`-marginal bounds

Setup as in the note: `S, T` distinct promised truths, `h < h' = m h`,
`m >= 1`, proportional compositions, `k*` the least `k <= L` with
`P_S^{(k)} != P_T^{(k)}`, and `D = P_T^{(k*)} - P_S^{(k*)}`. Then `D` has
zero one-coordinate marginals and total mass zero, and
`||D||_1 >= 2/h'` (the note's `hD` scaling sentence is the correct repair;
`hD = C_T/m - C_S` has entries in `(1/m) Z` and sum zero).

### 2.1 `k* = 2` is proved

For `k = 2`, zero one-coordinate marginals mean
`D in H tensor H`, `H = 1^perp`. On `H`, `K = lambda I` (because
`K = lambda I + (1-lambda) A` with `A = (1/4) 1 1^T`); hence
`K^{tensor 2} D = lambda^2 D`. Data processing and Pinsker give

    KL(q_S||q_T) >= (1/2) lambda^4 ||D||_1^2 >= 2 lambda^4/h'^2
                   >= 2 lambda^4 L/B^4,

using `h' <= B` and `B^2 >= L`. **PASS.**

*Arithmetic repair.* `2 lambda^4 = 76832/50625 = 1.517669...`. The note
prints `c = 2 lambda^4 = 1.417`; `1.417` is `2 lambda^5`. The inequality
with `1.417` is true but weaker. This repeats an error already corrected in
the `nsaudit` note.

### 2.3 The corrected all-`k*` bound: FAIL as proved

The note expands `K^{tensor k} = lambda^k I + R` and claims

    ||K^{tensor k} D||_1 >= (2 lambda^k - (19/20)^k) ||D||_1.  (*)

The expansion is `K = lambda I + (1-lambda) A`, so

    R = sum_{nonempty J} lambda^{k-|J|} (1-lambda)^{|J|} A_J,

where `A_J` is the averaging projection over the coordinates `J`. The
note's `R` display with an extra `(1/4)^{|J|}` together with an unnormalized
`Pi_J` is notationally inconsistent, but the real gap is the estimate
`||A_J D||_1 <= (1/4)^{|J|} ||D||_1`. It is false: for
`D = f(x,y) delta_0(z)` with `f` a nonzero `2 x 2` matrix and `J = {2}`,
`A_J D = (1/4) f(x,y) 1_z`, so `||A_J D||_1 = ||D||_1`, not
`||D||_1/4`. The verifier checks this exactly. The bound `(*)` is therefore
not proved.

What is valid is the cruder triangle estimate `||A_J D||_1 <= ||D||_1`,
which gives

    ||K^{tensor k} D||_1 >= (2 lambda^k - 1) ||D||_1.  (**)

This is positive only for `k <= 10`. The verifier checks `(**)` on an
explicit `k = 3` measure and checks the positivity threshold.

*Sign and positivity of the note's constant.*
`2 lambda^L - (19/20)^L = lambda^L (2 - (57/56)^L)`, which is positive exactly
for `L <= 39` (since `ln 2 / ln(57/56) = 39.16...`) and negative for
`L >= 40`. The note says only "absolute constant for `L <= 30`"; the range
is in fact `L <= 39`. More importantly, when the `l1` constant is negative,
the displayed squared KL bound does not follow from the `l1` bound by
Pinsker: a lower bound `||K^L D||_1 >= c ||D||_1` with `c < 0` does not
imply `||K^L D||_1 >= |c| ||D||_1`.

*Finite search.* An exact coordinate search over the 54-dimensional space
of `D` with zero one-coordinate marginals at `k = 3` found no ratio below
`0.7869` (the exact product-family example
`D = u tensor u tensor d`, `u = (3/4,-1/4,-1/4,-1/4)`,
`d = (1,1,1,-56)`, has ratio `0.78695`). This is above the claimed
`166039/216000 = 0.768699`. So this audit does **not** refute `(*)`; it
shows that the proof is invalid and that the statement remains open. It
also does not establish the KL bound (4.1) of the note, which is derived
from `(*)`.

**Verdict: FAIL as proved; statement open.** The `KL` bound (4.1) should
not be used until a correct `l1` argument or a direct KL argument is
supplied.

## 3. Claim 3: Theorem B at `k* >= 3`

### 3.1 The tensor identity needs all partial sums

`K^{tensor k} D = lambda^k D` holds iff every partial sum of `D` over a
nonempty subset `J` of coordinates vanishes: the `J`-term of the expansion
is a multiple of `A_J D`, and `A_J D` is supported on the partial sum over
`J`. Zero one-coordinate marginals control the partial sums whose
complement is a single coordinate (`|J| = k-1`) and the total sum
(`|J| = k`); for `|J| = 1` they control only the total sum of the
corresponding `(k-1)`-coordinate marginal, not the marginal itself. For
`k = 2` the intersection of the zero-marginal conditions is exactly
`H tensor H`, so the identity holds; for `k >= 3` it does not.

### 3.2 The counterexample

`S = 0000101`, `T = 0001001`, `h = h' = 7`, `L = 3`:

* the 2-window distributions are equal, so `k* = 3`;
* the 3-window distributions differ;
* `D = P_T - P_S` has zero one-coordinate marginals;
* the partial sum over the middle coordinate at `(w_0,w_2) = (0,0)` is
  `-1/7`;
* `K^{tensor 3} D != lambda^3 D` (the verifier checks a differing entry);
* the exact KLs are `0.3468` (`S -> T`) and `0.2224` (`T -> S`), so the
  larger is `0.347`, still above `2 lambda^6/49 = 0.0270`.

The pair has `m = 1` (equal lengths), whereas Theorem B states `m >= 2`.
But the proof step being refuted is the general lemma "zero one-coordinate
marginals imply `K^{tensor k*} D = lambda^{k*} D`", and the counterexample
satisfies exactly the hypotheses used for that step. The note does not
supply an additional `m >= 2` argument, so the proof is incomplete as
written. This is a proof-level failure, not a counterexample to the final
KL inequality.

**PASS.**

### 3.3 Comparison with the `nsaudit`

The `nsaudit` note (`nstar-audit-506.md`, Sec. 5) recorded Theorem B as
"PASS with stated repairs", verifying the `hD` scaling and the `2 lambda^4`
arithmetic, and accepted the tensor identity with the sentence that every
term containing a `1 1^T` factor contracts `D` over that coordinate and
vanishes. That sentence is valid for **one** rank-one factor; with several
factors it requires partial sums over non-contiguous subsets, which zero
one-coordinate marginals do not give. The `nsaudit` verdict is therefore
correct for `k* = 2` (and for the scaling repair) but too generous for
general `k*`. The `nstar3` note's criticism of the proof is correct.

### 3.4 What survives of Theorem B

* `k* = 2`: `KL >= 2 lambda^4/h'^2`, uniformly, with
  `2 lambda^4 = 1.517669...` (**proved**).
* The existence of `k*`, the `l1` bound `||D||_1 >= 2/h'`, data
  processing to the first `k*` coordinates, and Pinsker (**proved**).
* The general statement `KL >= 2 lambda^{2k*}/h'^2` for `k* >= 3`
  (**unproved**; not refuted as a KL statement).
* The corrected `l1` bound of the `nstar3` note (**not proved**, Sec. 2.3).

## 4. Dependencies and scope

The note imports the frequency pre-filter at `O(B^4 t/L)` reads. The
`nsaudit` found that the letter-frequency route to `|pi_hat - pi|_inf <=
1/(100 B^2)` costs `O(B^4 t)`, not `O(B^4 t/L)`, because the `nL` observed
letters are not independent. This audit does not re-open that finding; all
survivor statements here (including the `k*` bounds) are conditional on the
`1/(100 B^2)` pre-filter event. Theorem B itself is a pure KL statement
about a pair and is unaffected.

No claim here changes the #506 goal, considers another noise rate, or
asserts milestone 2 completion.

## 5. Evidence

`python3 docs/research/verify_506_nstar3_audit.py` checks, independently of
the shipped verifier:

* primitivity and singleton `L`-fibre for the transposition pair, `h <= 6`;
* the defect-window counts `L+1` (union) and `L-1` (intersection) for
  `h >= L+1`;
* `c_L = (L-1)(v5^2 - beta^2)` exactly for `L = 2..6`;
* the exact transposition `KL` table at `h = 256, 1024, 4096, 16384`,
  increasing `h^2 KL` and the 15% agreement at `h = 16384`;
* `K^{tensor 2} D = lambda^2 D` on a basis of `H tensor H`;
* the `0000101`/`0001001` counterexample (equal 2-windows, `k* = 3`,
  middle partial sum `-1/7`, `K^3 D != lambda^3 D`, exact `KL = 0.347`);
* the false `l1` step `||A_J D||_1 = ||D||_1` for `J = {2}`, and the valid
  triangle bound;
* `2 lambda^4 = 76832/50625`, `2 lambda^5 ~= 1.417`, and the sign of
  `2 lambda^L - (19/20)^L` (`positive iff L <= 39`).

These are finite checks of identities and small cases. The all-parameter
statements rest on the analytic arguments of Secs. 1 and 3.

## 6. Failed approaches and limitations

* Finding a counterexample to the corrected `l1` bound: coordinate search
  over the zero-marginal subspace at `k = 3` bottomed out at `0.7869`,
  above the claimed `0.7687`; this is evidence, not a proof.
* Reusing the shipped `nstar3` verifier: its `k3_failure` and `c_L` checks
  are correct, but its `corrected_l1` check only tests two favourable
  cases and does not test the proof step.
* Proving the corrected `l1` bound by the triangle inequality gives only
  `(**)`, positive for `k <= 10`.
* The `m >= 2` version of the Theorem B counterexample was not found in a
  small binary search; the `m = 1` counterexample already refutes the
  lemma used by the proof.

## Ledger

* **Question.** Independently audit the third N* separation note: the
  transposition scale, the `k*`-marginal bounds, and the claim that
  Theorem B's proof fails for `k* >= 3`.
* **Result.** The transposition pair is in the class and
  `KL = c_L/h^2 + O_L(h^-3)` with `c_L = (L-1)(v5^2 - beta^2)` for all
  `L`; the `k* = 2` bound is proved (constant `1.5177`, not `1.417`); the
  corrected all-`k*` `l1` bound is **not proved** (its key step is false;
  no counterexample found; constant positive only for `L <= 39`); Theorem
  B's general proof is invalid at `k* >= 3`, with a correct explicit
  counterexample, and only `k* = 2` survives as proved.
* **Epistemic class.** Independent analytical audit with exact finite
  verification; the corrected-`l1` statement is explicitly left open.
* **Assumptions.** `epsilon = 1/20` as above; primitive singleton-fibre
  truths; `L <= h <= B`, `L >= 2`; the note's pre-filter event as a
  conditional input.
* **Evidence.** `verify_506_nstar3_audit.py` (ends `OK`); exact read laws
  and the finite census checks; the `nstar2` and `nsaudit` notes as cited
  context.
* **Failed approaches.** The `1/4^{|J|}` `l1` estimate; the triangle bound
  beyond `k = 10`; the finite search for a counterexample to the corrected
  bound; a small `m >= 2` search for a Theorem B counterexample.
* **Recommended next packet.** Settle the corrected `l1`/KL bound at
  `k* >= 3` directly (a proof of `KL >= c/h^2` on survivor pairs, or an
  explicit promised pair with `KL = o(L/B^4)`), and replace the invalid
  tensor-identity step by a statement that is actually implied by the
  zero-marginal conditions.
* **Branch and commit.** `research/506-s49-ns3audit-20261211`; commit
  recorded in the branch history. The audited branch was not edited.
