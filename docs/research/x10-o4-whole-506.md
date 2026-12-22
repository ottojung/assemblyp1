# The whole-read certificate for `RES \ H_R1`: exact interface, the exact classification half, and the exact obstruction of the whole-read 10-mer threshold (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4, E22)

Status: **research note; partial and unaudited.** It works in the slice
`B = L` (`h = L`) of the `X10'` decoder remainder E22 of leaf O4, on the first
piece `RES \ H_R1`, and takes up the whole-read certificate recommended by
[x10-o4-resid-506.md](x10-o4-resid-506.md) after the fixed-order obstructions.
It (1) defines the certificate `WR` (tag `26` `WPS`) exactly, (2) proves its
deterministic classification half exactly (it accepts every `RES \ H_R1`
member as a word and rejects every truth outside the piece, in particular
every truth in `H_R1`; repair R-O4WH-2), and (3)
proves the exact obstruction of its whole-read `10`-mer threshold conjunct on
an explicit piece member: the exact false-match weight is
`38909342926931/1920000000000 = 20.2652... > 1/2`, so the threshold set
contains a false `10`-mer and the certificate rejects that truth with
probability at least `1 - exp(-n * 0.0036369...)` (repair R-O4WH-6). It also
proves the exact anagram invariance of the expected score at each shift and
records the exact inverse
channel amplification. It is **not** a closure: no read-side certificate of
the piece is proved, and O4 stays **OPEN**, E22 stays **OPEN**. Not
Lean-checked. Exactly `eps = 1/20` symmetric substitution; no other noise
rate is considered. No general lower bound and no milestone completion is
claimed.

Session 50, 2026-12-22, branch `research/506-s50-o4whole-20261222`, based on
`origin/optimal-noisy` (`62e0d12a`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works in the slice `B = L` (`h = L`) and touches only
the `B = L` decoder remainder E22 of leaf O4.

Companion exact verifier:
[verify_506_x10_o4_whole.py](verify_506_x10_o4_whole.py) (standard library
only; exact integers and `fractions.Fraction`; no randomness; no floating
point in any decision; `--long` widens the sampled scans; the semantic
mutation block runs by default).

Labels: **proved here** (argument from the literal read law and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force), **computed
exact** (exact bounded computation; evidence only for the displayed
instances), **computed float** (evidence only), **open**, **conjecture**
(labelled; none is used as a premise).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`alpha = 1/60`, `beta = 14/15`, `L >= 2`, and `C_506`, `H_10`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited). At `B = L` every truth has `h = L`, so
`C_506(L) = H_10(L)` is the set of primitive length-`L` words (I-SPEC).

* **The certificate (Section 2; defined here).** `WR` is tag `26` `WPS` of
  the shared verifier. Its payload is the candidate `g` and the sparse exact
  `9`-mer spectrum; `check_26` runs the shared envelope and core, rejects
  unless `g` is primitive of length `L` and `g in RES \ H_R1` (the exact
  class predicates of (I-DEF)), requires the payload spectrum to be both
  `D_9(g)` and the front-end estimate `Dhat` (I-FE), and requires the
  whole-read `10`-mer threshold set `F = {U : 2 N(U) >= n}` to be contained
  in the `10`-mers of `g`.
* **The classification half is exact (Theorem 2.1; proved here).** The
  deterministic conjunct is exactly `g in RES \ H_R1`: it accepts every
  member of the piece, rejects every word outside it (in particular every
  truth in `H_R1` and every truth outside `RES`; repair R-O4WH-2), and any
  accepted certificate has `g` in the
  piece. This is the one-sided statement proved in full.
* **Work (Theorem 2.2; proved here).** `check_26` is deterministic and
  worst-case `O(nL)` word-RAM on every input: the envelope rejects `n < L`
  first, and the exact membership is `O(L^2) <= O(nL)` there.
* **The whole-read `10`-mer threshold is not complete on the piece
  (Theorems 3.3-3.4; proved here, exact values).** Let `S` be the audited piece
  word of [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 at
  `L = 2000` (`C` at `{0,100,400,600}`, `G` at `+50`, `A` elsewhere) and
  `U = A^9 T`. Then `U` is not a `10`-mer of `S` and the exact false-match
  weight is
  `FW(S,U) = 38909342926931/1920000000000 = 20.265282...`; the per-read mean
  is `mu = FW` and the Bernstein exponent is
  `g(mu) = 1440152628585807918005078761/395974071571773440000000000000
  = 0.003636987...`. Hence `Pr[N(U) < n/2] <= exp(-n g(mu))`, which is
  `<= 2^-u` at `n >= L` for every `u <= 10` (using `ln 2 < 7/10`), and for
  `u = 3` already at `n >= 578`.
  So `check_26` rejects this piece member with probability at least
  `1 - 2^-u`, and no tag whose acceptance requires `F subset T_g` is
  `(P-complete)` on `RES \ H_R1`.
* **Anagram invariance of the expected score at each shift (Theorem 4.1;
  proved here).**
  For every truth `S` of length `h`, every length-`L` word `g`, every shift
  `r` and `score_g(r)` the `n`-read score of Section 4,
  `E[score_g(r)] = n ( L/60 + (14/15) (1/h) sum_a c_a(g) m_a(S) )`,
  independent of `r` (repair R-O4WH-1); at the slice `h = L`, every anagram
  of `S` has the same expected score as `S` at every shift, and over all `g`
  the maximum is `n ( L/60 + (14/15) max_a m_a(S) )` at a constant word on a
  most frequent
  letter. Hence no mean-based argument can separate a truth from an
  anagram, and the separation of anagram pairs (the `L = 2000` collision
  pair is one; repair R-O4WH-3) is a genuinely second-order question.
* **Inverse channel amplification (Section 5; exact linear algebra, method
  obstruction).** The one-coordinate inverse channel `M = K^{-1}` has
  `M 1 = 1` and `M v = (15/14) v` on sum-zero `v`; at order `k` the inverse
  estimate amplifies a coordinate's noise by exactly `(15/14)^k` in the
  `l2` operator norm. With `nL` noisy windows the noise floor of the exact
  order-`k` spectrum estimate is of order `(15/14)^k/sqrt(nL)`, so rounding
  it to the exact integers needs `nL` above `4 (15/14)^{2k}`: at `n = L^c`
  reads only orders `k <= (c+1) ln L / (2 ln(15/14)) = 5.02 (c+1) log2 L`
  are reachable. The amplification is exact; the noise-floor consequence is
  a labelled heuristic, not a lower bound.
* **What remains (Section 6).** A read-side certificate of the piece: an
  `O(nL)`-estimable separating statistic whose acceptance is sound for the
  candidate and complete on the piece. Order `k >= 4` separation of the
  piece is open (R-O4K, R-O4RS in force), the exact likelihood's `O(nL)`
  optimisation is open, and the recorded pair collisions obstruct every
  fixed order up to `3` and every fixed width up to `L/5`. O4 stays
  **OPEN**; E22 stays **OPEN**; milestone 2 is not complete; `(Info-Upper)`
  stays a **conjecture**.

## 1. Setting, imports and notation

At the slice `B = L` a truth has `h = L` and the read is a full noisy
rotation `Y = S_{x+R}`, `R` uniform in `Z_L`, each coordinate independently
through `K`. For a circular word `X` of length `N`: `m_a(X)` is the
multiplicity of letter `a`; `D_k(X)` is the multiplicity map of the cyclic
`k`-windows; `N_d(a,c;X) = #{i in Z_N : X_i = a, X_{i+d} = c}`;
`counts(X)` is the letter multiplicity vector; `T_X(e,f)` is the transition
multiset of `9`-mers (`x10-res` Definition `D13`), equal to `D10_X(e f[8])`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P (both clauses), Definition V, `C_506`, `H_10`, `N*`, monotonicity of `N*` in `B` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-SPEC) | at `h = L`, `C_506(L) = H_10(L)` = primitive length-`L` words | composition3 Section 1.1 | imported audited |
| (I-YARD) | `10^-8 L(t+ln L) <= N*(L,L,delta)`, `t = log2(1/delta)` | composition3 `X5(3)` | imported audited |
| (I-FE) | exact cyclic `9`-mer counts at exponent `v` for `n >= 14000 L(v+ln L)`, `O(nL)` work | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Theorem A1 + audit; [full-read-dispatch-506.md](full-read-dispatch-506.md) Theorem 2.1 | imported audited |
| (I-BERN) | one-sided Bernstein (general form): iid `X_t` with mean `mu`, variance `sigma^2` and `X_t - mu <= b`, `P[sum (X_t-mu) >= n delta] <= exp(-n delta^2/(2(sigma^2 + b delta/3)))` for `delta > 0`; the `[0,b]` form of Theorem 3.4 is its specialization at `sigma^2 <= b mu` and `delta = mu - 1/2` (repair R-O4WH-5) | [x10-shiftmass-506.md](x10-shiftmass-506.md) Section 1 + audit | imported audited (form) |
| (I-DEF) | `H_10`, `SING`, `SUPERLIN`, `A_dag`, `H_V`, `H_ACAG^bal`, `H_R1`, `R1mult`, `NP1-home`, `RES`, `VC`, `H_max` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + [reaudit](full-read-bl-anchor-reaudit-506.md); [x10-decoder-506.md](x10-decoder-506.md) Section 2 | imported audited |
| (I-PIECE) | `H_10 \ VC = (RES \ H_R1) u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)) u (NP1-home \ VC)` (disjoint union) | [x10-decoder-506.md](x10-decoder-506.md) Section 6.2 | imported audited |
| (I-SPLIT) | `RES \ H_R1 = H_T u R_res`; `out13` at tag `13` `(P-complete)` on `H_T` at `3x10^12 N*` and slice `(P-sound)` at `3x10^12` for every length-`L` truth | [x10-res-506.md](x10-res-506.md) Theorems R13-C, R13-S, Section 7 + [audit](x10-res-audit-506.md) (F1-F15) | imported audited |
| (I-SLICE-COLL) | at `L = 2000`, the piece word `S` (`C` at `{0,100,400,600}`, `G` at `+50`) is primitive, in `RES \ H_R1`, and has a distinct-class partner `S'` with identical `D_9`, `D_10`, counts and all-lag labelled pair counts | [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 + [review](x10-o4-slice-506-review.md) (R-O4SL-1--7) | imported audited |
| (I-ENV) | shared verifier envelope and core; extension tags keep saturated header caps before payload | [shared-verify-composition-506.md](shared-verify-composition-506.md) Section 2 + [audit](shared-verify-composition-audit-506.md) | imported audited |

No unaudited statement is used as a premise. The `SUPERLIN` component
readings (`REFL`, `C2odd`, `C3neq`) are the recorded interpretations (F11 of
the `x10-res` audit; remainder note R-3). Exactly `eps = 1/20`; no other
noise rate appears.

## 2. The certificate `WR` (tag `26` `WPS`), exactly

Tag `26` is free in the registry of the merged notes: the shared `VERIFY_u`
dispatches tags `0`-`9`; the extension registrations of the O4 line are `21`
([x10-o4-dec-506.md](x10-o4-dec-506.md)), `22`
([x10-o4-slice-506.md](x10-o4-slice-506.md)), `23`
([x10-o4-np1-506.md](x10-o4-np1-506.md), unaudited, R-O4NP-9), `24`
([x10-o4-ho-506.md](x10-o4-ho-506.md), unaudited) and `25`
([x10-o4-pcomp-506.md](x10-o4-pcomp-506.md)); `(I-REG)` of the ho note lists only
`0`-`20` plus `21`-`23` (repair R-O4WH-4). `WR` is an extension tag in the sense
of (I-ENV): it keeps the shared envelope and the shared `(g,c)` core and adds
the checks below after them.

**Definition 2.1 (payload).** `C = (26, g, c, payload)` with `g` a word,
`c` the shared length-`L` window multiset of `g`, and `payload` a sparse list
of distinct `9`-mers with positive multiplicities summing to `L`.

**Definition 2.2 (`check_26`).** After the shared envelope and core (with
saturated header caps first, rejecting unless `n >= L`, `L <= |g| <= n+L+1`):

1. **Caps.** Reject unless `L >= 400`, `|g| = L`, and the payload is a sparse
   list of distinct `9`-mers, entries `>= 1`, sum exactly `L`, every field
   `<= n+L+1`.
2. **Primitivity.** Reject if `g` is a nontrivial repetition (divisor test,
   `O(L^{3/2})`).
3. **Piece membership.** Reject unless `g in RES \ H_R1`, evaluated exactly
   from `g` with the class definitions of (I-DEF) (all of `H_10`, `SING`,
   `C2odd`, `C3neq`, `REFL` under its recorded reading, `A_dag`, `H_V`,
   `H_ACAG^bal`, `NP1-home`, `R1mult`).
4. **Spectrum.** Recompute `Dhat` from the reads by the deterministic (I-FE)
   estimator at exponent `u+1`; reject unless the expanded payload equals
   `Dhat` exactly and equals `D_9(g)` exactly.
5. **Whole-read `10`-mer threshold.** Count `N(U)` over every read and every
   position (`nL` increments, hash table); let `F = {U : 2 N(U) >= n}`;
   reject unless every `U in F` is a `10`-mer of `g` (`T_g(e,f) >= 1` for
   `e = U[0..8]`, `f = U[1..9]`).
6. Accept.

**Theorem 2.1 (classification half; proved here).** *For every length-`L`
word `g` the deterministic conjunct of step 3 holds if and only if
`g in RES \ H_R1`. Consequently (a) it accepts every member of the piece,
(b) it rejects every word outside the piece, in particular every truth in
`H_R1` and every truth outside `RES` (repair R-O4WH-2), and (c) every
accepted certificate has `g` in the
piece.*

*Proof.* Step 3 is by definition the membership predicate of the piece,
which is rotation invariant and decidable from `g` alone. (a)-(c) are the
same statement unfolded. `[]`

*Remark 2.3.* The piece membership is a word property; the reads are not
needed for it. That is why the classification half is exact and why the whole
difficulty of the certificate is on the read side: an accepted `g` must also
be the truth, and the read-side conjuncts are what must rule out a wrong `g`.

**Corollary 2.4 (the obstruction is exactly step 5; proved here).** *At
`n >= 14000 L(u+2+ln L)` and `L >= 400`, for every `S in RES \ H_R1` the
steps 1-4 of `check_26` accept `g = S` with probability at least
`1 - 2^{-(u+1)}`: the caps, the primitivity, the membership and the spectrum
equality all hold on the (I-FE) good event. Hence every failure of `WR` on
the piece at that gate is caused by the whole-read `10`-mer threshold of
step 5.*

*Proof.* (I-FE) at exponent `u+1` gives `Dhat = D_9(S)` with probability
`>= 1 - 2^{-(u+1)}`; `D_9(g) = Dhat` is then the payload equality. The other
conjuncts of steps 1-4 are deterministic and true for `S` in the piece. `[]`

**Theorem 2.2 (work; proved here).** *`check_26` is fixed, deterministic and
worst-case `O(nL)` word-RAM on every input, with an absolute constant.*

*Proof.* The envelope and cap checks are `O(L)` field reads after the
saturated `n < L` rejection. The shared core is `O(|g| L) = O(L^2) <= O(nL)`
for `n >= L`. Step 2 is `O(L^{3/2})`. Step 3 is `O(L^2)` on the membership
predicates of (I-DEF) (the `9`-mer hash is `O(L)`, the divisor-defect tests
`O(L tau(L)) <= O(L^{3/2})`, the pair-count and anchor tests `O(L^2)`, and
`L^2 <= nL`). Step 4 is one (I-FE) run, `O(nL)`, plus `O(4^9)` expansion.
Step 5 is `O(nL)` hash increments. `[]`

The certificate is length-blind (neither `h` nor `B` appears) and uses only
`n, L, u` and the reads.

## 3. The whole-read `10`-mer threshold is not complete on the piece

The `10`-mer threshold is the whole-read conjunct that the audited
transition decoder `out13` ([x10-res-506.md](x10-res-506.md) Section 4) uses
to turn the exact spectrum into a functional single cycle. On `H_T` every
`9`-mer is a singleton and Lemma 5.1 there gives `FW < 1/2` for every false
`10`-mer; on the repeated-`9`-mer part that lemma is false, and the next
theorem quantifies it on an explicit piece member.

**Definition 3.1.** For a length-`L` word `S` and a `10`-mer `U`,
`FW(S,U) = sum_{p in Z_L} prod_{i=0}^{9} K(S_{p+i}, U_i)`. It is the exact
per-read mean of the count `N(U)` (the noise weight of the `L` windows).

**Theorem 3.2 (multiplicity criterion; proved here).** *Let `e` be a `9`-mer
of `S` with multiplicity `m_e = D_9(S)(e)`, and let `c` be a letter with
`D10_S(e c) = 0`. Then*

```
FW(S, e c)  >=  (m_e) (19/20)^9 (1/60).
```

*More generally, for any `10`-mer `U`, `FW(S,U) >= (19/20)^9 (1/60)
(m_e - D10_S(e U_9))`. Hence `m_e (19/20)^9 (1/60) > 1/2` already at
`m_e >= 48` when some letter is not a successor of `e`, and at `m_e >= 64`
in general (choose `c` with `D10_S(e c) <= m_e/4`).*

*Proof.* `FW(S,U) = sum_p prod_i K(S_{p+i},U_i) >= sum_{p : S_{p..p+8} = e}
prod_i K(e_i, U_i)`. For such a `p` and `U = e c` the first nine factors are
`(19/20)^9` and the last is `K(S_{p+9}, c)`: it is `19/20` exactly on the
`D10_S(e c)` positions whose successor is `c`, and `1/60` on the other
`m_e - D10_S(e c)`. Hence the sum is
`(m_e - D10_S(e c)) (19/20)^9 (1/60) + D10_S(e c) (19/20)^10`
`>= (m_e - D10_S(e c)) (19/20)^9 (1/60)` (repair R-O4WH-8; the target wrote
`K(e_0, c)` for the last factor and a garbled position count). The numeric
threshold is `47 (19/20)^9 (1/60) < 1/2 < 48 (19/20)^9 (1/60)` (verified
exact; `(19/20)^9(1/60) = 322687697779/30720000000000 = 0.0105041...`). `[]`

**Theorem 3.3 (exact false-match weight at the piece instance; proved here,
computed exact).** *Let `L = 2000` and `S` be the piece word of
(I-SLICE-COLL), `S = A` elsewhere with `C` at `{0,100,400,600}` and `G` at
`{50,150,450,650}`, and `U = A^9 T`. Then `U` is not a `10`-mer of `S` and*

```
FW(S, U) = 38909342926931/1920000000000 = 20.265282...,
mu := FW(S,U) = 38909342926931/1920000000000 = 20.265282...,
g(mu) := (mu-1/2)^2 / (2 L mu + (2/3) L (mu-1/2))
       = 1440152628585807918005078761/395974071571773440000000000000
       = 0.003636987...,
L g(mu) = 7.273974...
```

*The exact data of `S` used: `counts(S) = (1992,4,4,0)`, `D_9(S)(A^9) =
1928`, the `9`-mer multiplicity histogram is `{4: 18, 1928: 1}` (19 distinct
`9`-mers), `D_10` has `21` distinct values with `A^9` mapping to `A` (1920),
`C` (4), `G` (4), and the `A`-run lengths are `49,49,49,249,49,149,49,1349`.*

*Proof.* The word is a piece member by (I-SLICE-COLL). For the exact value,
`FW` is a finite sum of `2000` products of `10` channel factors each, computed
exactly in the verifier (block `[C]`); the displayed rational is the exact
result. `U = A^9 T` is not a window of `S` because `T` does not occur in `S`
at all. `[]`

**Theorem 3.4 (threshold obstruction; proved here from Theorem 3.3 and
(I-BERN)).** *At the instance of Theorem 3.3, `N(U)` is a sum of `n`
independent read counts `X_j in [0,L]` with `E[X_j] = mu` and
`Var(X_j) <= L mu`. Hence for every `n >= 1`*

```
Pr[N(U) < n/2]  <=  exp(-n g(mu)).
```

*At `n >= L` this is at most `e^{-7.2739...}`, which is `<= 2^-u` for
every integer `u <= 10` (using `ln 2 < 7/10`; for `u = 3` the bound already
holds at `n >= 578`). Consequently `U in F` with
probability `>= 1 - 2^-u`, `U` is not a `10`-mer of `S`, and `check_26`
rejects the truth `g = S` with probability at least `1 - 2^-u`: no tag whose
acceptance requires `F subset T_g` is `(P-complete)` on `RES \ H_R1`.*

*Proof.* `E[N(U)] = n FW(S,U) = n mu` by Definition 3.1 and the uniformity
of the read start. `Var(X_j) <= L E[X_j]` since `0 <= X_j <= L`. The
audited general Bernstein form (I-BERN) with `b = L`, `sigma^2 <= L mu` and
`delta = mu - 1/2 > 0` at threshold `n/2` gives the display
(repair R-O4WH-5). The numeric
bound is `L g(mu) = 7.2739...`; `u ln 2 <= u (7/10) <= L g(mu)` for
`u <= 10` (the largest such integer is pinned in the verifier). `[]`

*Remark 3.5.* The obstruction is not the failure at `L = 2000` alone: by
Theorem 3.2 every piece word with a `9`-mer of multiplicity `>= 64` (or
`>= 48` with a missing successor) has a false `10`-mer of mean `> 1/2`, and
the displayed piece word has `1928`.
It says nothing about a different read-side certificate; it says that the
whole-read `10`-mer threshold, which is the mechanism that closes `H_T`,
cannot be the mechanism that closes the piece.

## 4. What a whole-read certificate must use

The content of the piece's read side is the exact likelihood
`q_g(Y) = (1/L) sum_r prod_i K(g_{i+r}, Y_i)`. With
`c_{i,a} = #{j : Y_{j,i} = a}` (one `O(nL)` pass) the log-likelihood at shift
`r` is `log(1/L) + sum_i sum_a c_{i,a} log K(g_{i+r}, a)`, i.e. an affine
function of the score `score_g(r) = sum_i c_{i, g_{i+r}}`, so the likelihood is
`q_g(Y) = (1/L) sum_r exp(w score_g(r) + const)` with
`w = ln(19/20) - ln(1/60) = ln 57 > 0`. Every shift's score is computable in
`O(L)` once `c` is built, so the full score profile is `O(nL + L^2) = O(nL)`
for `n >= L`; what is not known is how to optimise the mixture over `g` in
`O(nL)` (the per-position argmax is attained by constant words, so the
maximum of the mixture is not the maximum of the score at a fixed `g`).

**Theorem 4.1 (score mean; proved here).** *Let `S` be any truth of length
`h` (any `B >= h`), `g` a length-`L` word, `r` a shift, and
`score_g(r) = sum_{j=1}^n sum_i 1[Y_{j,i} = g_{i+r}]` the `n`-read score of
Section 4. Then*

```
E[score_g(r)] = n ( L/60 + (14/15) (1/h) sum_a c_a(g) m_a(S) ),
```

*independently of `r` (repair R-O4WH-1: the score is a sum over `n` reads and
the truth has length `h`, not `L`). At the slice `h = L`, every anagram `g` of
`S` has
`E[score_g(r)] = E[score_S(r)] = n ( L/60 + (14/15)(1/L) sum_a m_a(S)^2 )` at
every shift. Over all length-`L` words `g` the maximum at `h = L` is
`n ( L/60 + (14/15) max_a m_a(S) )`, attained by the constant word on a most
frequent letter.*

*Proof.* For one read position,
`E[1[Y_i = a]] = sum_x (1/h) K(S_x, a) = 1/60 + (14/15) m_a(S)/h`, independent
of `i`; summing over `i`, over the `n` reads and using `c_a(g)` gives the
display. The maximum of `sum_a c_a(g) m_a(S)` over compositions `c` of `L` is
`L max_a m_a(S)` (put all mass on a largest `m_a`), and at `h = L`
`sum_a m_a(S)^2 <= L max_a m_a(S)` with equality exactly when `m(S)` is
uniform on its support. `[]`

*Remark 4.2.* The theorem is about means only (the per-read mean is the
`n = 1` case). It says that any proof that the max over shifts of the score
is sound must be at least second order in the count fluctuations, and that
anagram pairs are a first-order kernel of the score
statistic (not the only tie: `S = AAAACCCC` and the constant word `A^8` both
have per-read mean `58/15`). Exact one-read instance (computed exact, evidence only):
at `L = 8`, `S = AAAACCCC` and the anagram `g = AACCAACC` (not a rotation),
over all `4^8` reads the probability `Pr[max_r score_g(r) >= max_r
score_S(r)]` is exactly `2521/4096`.

## 5. The inverse channel and the order-k spectrum route

Let `p_k` be the exact `k`-window probability vector of `S` at the slice and
`hat p_k` the empirical vector over the `nL` read windows; then
`E[hat p_k] = K^{tensor k} p_k`. The inversion estimate is
`M^{tensor k} hat p_k` with `M = K^{-1}`.

**Theorem 5.1 (eigen-structure; proved here).** *`K = alpha J + beta I`,
`K 1 = 1`, `K v = beta v` on sum-zero `v`; `M 1 = 1`, `M v = (1/beta) v =
(15/14) v` on sum-zero `v`. Hence `||M^{tensor k}||_2 = (15/14)^k`, its
largest eigenvalue, attained on the orthogonal complement of the tensor
constants.*

*Proof.* The kernels are symmetric and the two eigenspaces are invariant
under tensor products; the largest eigenvalue of `M` is `15/14 > 1`. `[]`

**Consequence (method obstruction; the amplification is exact, the noise
floor is heuristic).** The inversion estimate's per-entry noise is of order
`(15/14)^k / sqrt(nL)`; to round it to the exact integers one needs
`nL >= 4 (15/14)^{2k}`, i.e. at `n = L^c` reads only
`k <= (c+1) ln L / (2 ln(15/14)) = 5.02 (c+1) log2 L`. Exact pins: the
one-coordinate row sum of squares of `M` is `871/784 = 1.111...`,
`(15/14)^18 = 1477891880035400390625/426878854210636742656 = 3.46208...`,
`(15/14)^20 = 3.97433...`, and `(15/14)^800 > 10^20`. This is a statement
about the linear inversion estimator, not a lower bound on decoding: the ML
estimator is not of this form.

## 6. What is proved and what remains for O4 / E22

**Proved or computed exact in this note.** The certificate interface and its
`O(nL)` work (Definitions 2.1-2.2, Theorem 2.2); the exact classification
half (Theorem 2.1); the multiplicity criterion (Theorem 3.2); the exact
false-match weight at the piece instance and the resulting threshold
obstruction (Theorems 3.3-3.4); the shift-independence of the expected
score and, at the slice, its anagram invariance, with an exact one-read
instance (Theorem 4.1, Remark 4.2);
the inverse channel eigen-structure (Theorem 5.1).

**Open (the remainder of E22 / O4).**

1. A read-side certificate of `RES \ H_R1`: a statistic estimable in
   `O(nL)` which is separating on the piece and whose acceptance is sound
   for the candidate and complete on the piece. The fixed-order routes are
   obstructed up to order `3` and width `L/5` ([x10-o4-resid-506.md](x10-o4-resid-506.md),
   R-O4RS in force); order `k >= 4` is open
   ([x10-o4-k4-506.md](x10-o4-k4-506.md), R-O4K in force).
2. The whole-read `10`-mer threshold cannot serve it (Theorem 3.4).
3. The exact likelihood's optimisation over `g` in `O(nL)` is open
   (Section 4); the expected score at each shift cannot separate anagrams
   (Theorem 4.1).
4. The other two E22 pieces, `L in [400, 2000)` decoding, and full
   `(P-sound)` for `B > L` (the guard half `Psi_long` is E20
   PROVED-AUDITED, the slice half is O5/E23 **OPEN**).

O4 stays **OPEN**: the full statement (an `O(nL)` slice decoder with a
`VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)`
uniformly in `B >= L`) is not proved and not audited. E22 stays **OPEN**.
Milestone 2 is not complete. `(Info-Upper)` stays a **conjecture**.

## 7. Limitations and failed approaches

* **The `10`-mer threshold on repeated spectra.** Obstructed here
  (Theorem 3.4); it is the `H_T` mechanism and does not extend.
* **Fixed-order statistics.** Obstructed up to order `3` and width `L/5` by
  the recorded collisions; order `k >= 4` open.
* **Score means at each shift.** Shift-independent and, at the slice,
  anagram-invariant (Theorem 4.1); no
  first-order separation.
* **Linear spectrum inversion at high order.** Amplification
  `(15/14)^k` (Theorem 5.1), so polynomial sample sizes reach only order
  `O(log L)`; a method obstruction, not a lower bound.
* **The exact likelihood.** Its `O(nL)` optimisation is not known; the
  per-position argmax is attained by constant words, so it is not the
  max-shift score.
* Exactly `eps = 1/20`. No Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o4_whole.py` (standard library only;
exact integers and `Fraction`s; no randomness; no floating point in any
decision; `--long` widens the sampled scans; the mutation block runs by
default; `157` exact checks default, `163` with `--long`, both totals
asserted):

* [A] the channel constants (`K 1 = 1`, `alpha+beta = 19/20`,
  `4 alpha + beta = 1`), the exact inverse `M K = I`, the inverse formula,
  `M 1 = 1`, `M v = (15/14) v` on sum-zero `v`, and the row sum of squares;
* [B] the piece word `S` at `L = 2000`: counts, `19` distinct `9`-mers,
  `21` distinct `10`-mers, `A^9` multiplicity `1928`, the histogram
  `{4:18, 1928:1}`, no unique `9`-mer, least period `2000`, `R1mult`
  failure at `A^9` with non-loop out-multiplicity `8` and successors
  `{A:1920, C:4, G:4}`, no letter of multiplicity in `{1,2,3}`, the run
  table, `D_q = 16` for every divisor `q <= 18` (`1,2,4,5,8,10,16`), the
  exact brackets `e^7 < 2000` and `2000/7 < 361`, and the first
  `C-G`/`G-C` pair-count difference at lag `50` (`4` against `1`);
* [C] the exact `FW(S, A^9T)` and its decimal bracket, `A^9T` not a window,
  the exact `mu` and Bernstein exponent, `floor(L g) = 7`, and the
  exact integer `u`-range `u <= 10` at `n = L`;
* [D] the multiplicity criterion and the exact threshold `m = 47 < 48`;
* [E] the anagram mean identity, the positional mean identity for every
  letter, the non-anagram strict inequality, and the exhaustive one-read
  probability `2521/4096`;
* [F] the exact amplification pins and the `k = 400` exponential cost;
* [G] classification examples: a `SING` word with a unique `9`-mer, and
  `A^20` passing `R1mult` while being imprimitive;
* [H] real semantic mutations, each caught (a window `U` substituted into
  the pinned `FW`, a wrong `C` count, a non-divisor lag `50` with a
  different defect, a non-anagram in the mean identity, the `k = 9`
  amplification claimed `> 10^20`, a moved `C` block changing the `9`-mer
  multiset), with non-vacuity controls asserted.

Every block failure is fatal; the total check count is asserted per mode.

## 9. Repairs applied by the independent audit (2026-12-22)

This audit is [x10-o4-whole-506-review.md](x10-o4-whole-506-review.md)
(R-O4WH-1--R-O4WH-8). The repaired note is unaudited.

- **R-O4WH-1 (Theorem 4.1, the Result bullet, Remark 4.2 and the Ledger).**
  The `n`-read score `score_g(r) = sum_{j=1}^n sum_i 1[Y_{j,i} = g_{i+r}]`
  is a sum over `n` reads, so its mean is `n (L/60 + (14/15)(1/h)
  sum_a c_a(g) m_a(S))`; the target displayed the per-read mean without the
  factor `n`, and wrote `1/L` although the truth has length `h` (the proof
  itself uses `m_a(S)/h`). The anagram clause and the maximum formula are
  restated at the slice `h = L`. "Anagram invariance of the max-shift
  score" is narrowed to the expected score at each shift: the theorem does
  not compute `E[max_r score_g(r)]`.
- **R-O4WH-2 (Theorem 2.1(b), the Status and Result bullets, the Ledger,
  and the O4 gap-map paragraph).** "Rejects every `S_506` truth outside
  `H_R1`" is false: a truth in `RES \ H_R1` is outside `H_R1` and is
  accepted by step 3 (the note's own piece witness `S` is such a truth).
  The exact one-sided statement is `g in RES \ H_R1`, i.e. a truth is
  accepted exactly when it is in the piece; the rejected truths are those
  in `H_R1` and those outside `RES`. Narrowed to that statement.
- **R-O4WH-3 (Result bullet on Theorem 4.1).** The `L = 2000` collision
  pair of [x10-o4-slice-506.md](x10-o4-slice-506.md) Theorem 5.1 has
  identical letter counts, hence is an anagram pair, not a non-anagram
  pair; the parenthetical is corrected to "is one".
- **R-O4WH-4 (Section 2, tag registry).** `(I-REG)` of
  [x10-o4-ho-506.md](x10-o4-ho-506.md) lists `0`-`20` plus `21`-`23`, not
  `21`-`25`; tag `24` is the ho extension (unaudited), tag `25` the pcomp
  extension, and the shared `VERIFY_u` dispatches only `0`-`9`. The
  registry sentence is corrected; tag `26` is used nowhere else.
- **R-O4WH-5 (Import table `(I-BERN)` and Theorem 3.4).** The audited form
  in [x10-shiftmass-506.md](x10-shiftmass-506.md) Section 1 is the general
  one-sided Bernstein inequality for `X_t` with mean `mu`, variance
  `sigma^2` and `X_t - mu <= b`. The target displayed the `[0,b]` form
  directly as imported. The general form is now quoted and the specialization
  (`b = L`, `sigma^2 <= L mu`, `delta = mu - 1/2`) is derived in Theorem
  3.4's proof; the exponent `g(mu)` is unchanged.
- **R-O4WH-6 (Status, Result bullet, Ledger and the O4 gap-map
  paragraph).** The rejection probability is at least
  `1 - exp(-n g(mu))` (Theorem 3.4), not equal to it; the three occurrences
  of the equality are narrowed to lower bounds.
- **R-O4WH-8 (Theorem 3.2 proof).** The last channel factor of a window
  with `9`-prefix `e` is `K(S_{p+9}, c)`, not `K(e_0, c)`; it is `19/20`
  exactly on the `D10_S(e c)` positions with successor `c` and `1/60`
  otherwise. The proof is rewritten; the bound and the numeric threshold
  are unchanged.
- **R-O4WH-7 (companion verifier; recorded, not edited).** The verifier is
  exact and fatal on every block, and its totals are asserted (`157`
  default, `163` with `--long`). Three defects are recorded: the `[H]`
  comment for the divisor lag says `D_50 = 8` while the exact value is
  `11` (the mutation still fails, so the check is unaffected); `[E]` checks
  the per-read mean formula only, not the `n`-read score of Theorem 4.1;
  and `ok('L/8 > 1')`, `ok('2000/7 < 361')` are trivial. `[H]`'s pins are
  exact value comparisons (not substring tests), and `14` further
  statement-level mutations of the verifier are all caught (audit
  verifier, `--target-mutations`).

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaf O4, E22 at the slice
  `B = L`, first piece `RES \ H_R1`: define a whole-read certificate exactly
  and prove it accepts every piece member and rejects every truth outside
  the piece, or give the exact obstruction with exact values.
- **Result.** The certificate `WR` (tag `26` `WPS`) is defined exactly with
  worst-case `O(nL)` work. Its deterministic classification half is proved
  exactly: it accepts every piece member as a word and rejects every truth
  outside the piece, in particular every truth in `H_R1` (Theorem 2.1;
  repair R-O4WH-2). Its whole-read `10`-mer threshold conjunct
  is obstructed on the explicit piece word at `L = 2000`: the exact
  false-match weight is `38909342926931/1920000000000 = 20.2652...`, so the
  threshold set contains the false `10`-mer `A^9T` and the certificate
  rejects the truth with probability at least
  `1 - exp(-n 0.0036369...)` (Theorems
  3.3-3.4; repair R-O4WH-6). The expected score at every shift is proved
  shift-independent and, at the slice, anagram-invariant
  (Theorem 4.1) and the inverse channel amplification is exactly
  `(15/14)^k` (Theorem 5.1). No read-side certificate of the piece is
  proved. O4 stays **OPEN**; E22 stays **OPEN**; milestone 2 is not
  complete; `(Info-Upper)` stays a conjecture.
- **Epistemic class.** Analytical research note: new theorems proved from
  the literal read law and audited imports; exact bounded computation as
  evidence for displayed instances; not Lean-checked; unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; Definition P/V; the imports of Section 1 at their audited scopes
  with their repairs in force. No claim removed by an earlier audit is
  reintroduced.
- **Evidence.** Sections 2-5; `verify_506_x10_o4_whole.py` blocks
  `[A]`-`[H]`.
- **Failed approaches.** The whole-read `10`-mer threshold on the piece
  (Theorem 3.4); first-order separation by the expected score (Theorem
  4.1); linear spectrum inversion at high order (Theorem 5.1); fixed-order
  statistics up to order `3` and width `L/5` (recorded, R-O4RS).
- **Recommended next packet.** A read-side certificate of `RES \ H_R1` that
  is not spectrum- or threshold-based: an `O(nL)` test separating at order
  `k >= 4` (or a proof that order `4` separates, R-O4K), or an `O(nL)`
  optimisation of the exact mixture likelihood; or the `B > L` slice half
  (O5).
- **Branch and commit.** `research/506-s50-o4whole-20261222`, based on
  `origin/optimal-noisy` (`62e0d12a`); signed commits per `AGENTS.md`,
  pushed by the ssh URL `git@github.com:ottojung/assemblyp1.git`.
