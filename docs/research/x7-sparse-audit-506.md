# Independent audit of [x7-sparse-506.md](x7-sparse-506.md) (#506, milestone 2, leaf O1 part (iv))

Status: **independent audit; PASS with repairs R1-R3, all applied.**
I wrote none of the audited material. No Lean, no manuscript change,
no milestone completion, no general lower bound. Session 50,
2026-12-15, branch `research/506-s50-x7sparseaudit-20261215`, based on
`origin/research/506-s50-x7sparse-20261215` at `ecabed54` (itself based
on `origin/optimal-noisy` at `8142e481`; the current `origin/optimal-noisy`
is `d2cbf7ab` and merges cleanly, Sec. 5). Exactly `epsilon = 1/20`
symmetric substitution; no other noise rate is considered.

Audited object: [x7-sparse-506.md](x7-sparse-506.md), its exact
verifier [verify_506_x7_sparse.py](verify_506_x7_sparse.py) (read but
**not used as evidence**), and its progress entry in
[m2-gap-map-506.md](m2-gap-map-506.md) Sec. O1. Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

My own exact verifier is
[`verify_506_x7_sparse_audit.py`](verify_506_x7_sparse_audit.py)
(standard library only; integers and `Fraction`s; no floating point in
any decision; blocks `[A]`-`[F]`; 16718 checks, all pass). It was
written from the definitions: own integer binary search for `K`, own
de Bruijn word (FKM/Lyndon concatenation, not the author's Hierholzer),
own fibre count (BEST theorem + matrix-tree determinant, not the
author's DFS), own truncation tail. It checks finite arithmetic and
scaled analogues; it is not a proof of the all-parameter statements.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma 2.1(1)(3)(4): family in `R3`, `not-(D)`, part-(iv) range nonempty, constants `K, l', p, h, s` at `L = 400` | **PASS** |
| 2 | Lemma 2.1(2): `S_L in C_506` (primitivity, singleton own-length `L`-spectrum fibre by forced walk) | **PASS** |
| 3 | Theorem 2.1: class `S` stated precisely; arbitrary candidate generation cannot avoid the cost inside `S`; `cost >= s n1 L` with probability `127/128` | **PASS** |
| 4 | Pruning to `O(1)` candidates before inversion impossible inside `S` | **PASS** |
| 5 | Proposition 3.1: exact truncation identity and the three-case bound | **PASS with repair R1** |
| 6 | Proposition 3.1: the inference to evaluators on read samples | **Scope finding F1** (not established; not shown false) |
| 7 | Lemma 3.4: level-`l` support identification in `O(nL)` | **PASS** |
| 8 | Sec. 1.3 imports at their audited scopes | **PASS** |
| 9 | Status honesty: no closure, class-`S`-only obstruction, O1 open | **PASS** (one phrase, F1) |
| 10 | Gap-map O1 entry; `verify_506_m2_gap_map.py` prints `OK` | **PASS with repair R3** (pre-existing mechanical failure) |
| 11 | Milestone 2 / Lean / manuscript claims | **PASS** (none claimed) |

R1 is a proof repair inside Prop. 3.1. R2 is the scope repair of F1. R3
is a mechanical repair of the gap map and its verifier, unrelated to the
audited note's mathematics. No repair touches Lemma 2.1, Theorem 2.1 or
Lemma 3.4.

## 1. Item by item

### 1.1 The family and its constants (Lemma 2.1(1)(3)(4))

`V = 3307/3136`, `K = ceil(L sqrt(V^L))`, `l'` least `>= 1` with
`2^{l'+1} >= K-L+1`, `p = 2^{l'}`, `B` a cyclic binary de Bruijn word of
order `l'` over `{A,C}`, `S_L = B B G^{L-1}`, `h = 2p+L-1`,
`R3 = {K <= h < K4}`, `K4 = max(64K, ceil((DKL)^{1/4}))`, `D = 4^L`.

My exact recomputation at `L = 400`:

* `K = 16356417`, confirmed as the least `k` by
  `16356416^2 * 3136^400 < 400^2 * 3307^400 <= 16356417^2 * 3136^400`.
* `l' = 23`, `p = 2^23 = 8388608`, `h = 2p+399 = 16777615`,
  `s = p+2L-2 = 8389406`.
* `K <= h < 2K-L+1 = 32712435 < 64K <= K4`, so `S_L in R3`.
* `h^4 = 79235699680041847012033650625 < 400 * 4^400`, so `not-(D)`
  (on `R3` the second dense clause is automatic and `not-(D)` is exactly
  `h^4 < L 4^L`, [x7-balance-506.md](x7-balance-506.md) Sec. 1.1).
* `N_7(h,400,7) = ceil(C' h^4 7/400) = 1737023147814605122177838153864887582
  < 4^401 = 4D`, so `n = N_7` is in the part-(iv) range
  (`N_7 <= n < 4D`, i.e. `D > n/4`).
* `C_Q(2) = 626502316 < C' = 1252698796` (both recomputed as the least
  `C` with `12C - 56*2^14 K_Q >= 7`, `K_2 = 8194`, `K' = 2^14`).

The all-`L` propagation is exact: `(4/V^2)(400/401)^3 > 1` with
`(L/(L+1))^3` increasing gives `not-(D)` and the range for every
`L >= 400` from the `L = 400` base. I checked
`(4/V^2)^400 > 256*400^3` and the range sufficient condition in my
own sharper form `(4/V^2)^400 > 448 C' 400^3 + 400^3/4`
(the note's displayed `3136 C' L^3 + 1/4` is conservative; see F2).
`l' <= L-1` propagates from `(19/10)^400 > 402` and
`(19/10)(L+2)/(L+3) > 1`.

Window partition, re-derived and checked on scaled analogues
`(L,l') in (5,3),(6,3),(7,3),(8,4),(9,4),(10,4),(11,4),(12,5)`:
the `p` windows of `B^infty` are distinct and `G`-free, the window at
cyclic `x` occurs twice iff `x <= p-L`, and there are exactly
`2L-2` distinct junction windows containing `G`, each once. Hence
`s = p+2L-2`.

### 1.2 The forced walk (Lemma 2.1(2))

Re-derived in my own words for general `L`. Vertices are `(L-1)`-mers;
edges are length-`L` windows with multiplicity.

* The `p` `B`-vertices `v_x` are distinct (`l' <= L-1`), `G`-free. The
  junction-internal vertices at starts `2p-L+2, ..., 2p+L-2` are `2L-3`
  distinct `G`-containing vertices (a `G`-run is a prefix or a suffix,
  and its length distinguishes; the all-`G` vertex is the only one with
  count `L-1`), disjoint from the `B`-vertices.
* Edge multiset: `e_x : v_x -> v_{x+1}` twice for `x = 0..p-L`,
  `e_x : v_x -> v_{x+1 mod p}` once for `x = p-L+1..p-1`, and the light
  path `v_{p-L+1} -> ... -> v_0` of `2L-2` edges. Total
  `2(p-L+1)+(L-1)+(2L-2) = h`.
* Indegree `=` outdegree everywhere (`2` at `v_0`, `v_{p-L+1}` and the
  A-internal vertices, `1` elsewhere); all light-path internal vertices
  have degree `1`, so every Euler circuit traverses the light path as one
  contiguous block.
* Remove the light block. The remaining trail from `v_0` to
  `v_{p-L+1}` is forced: it must take the first A-copies up to
  `v_{p-L+1}`, then the C-arcs (A ends there), then the second A-copies
  back. Hence every Euler circuit is a rotation of `light * A * C * A`,
  and `S_L` itself is one. Unique rotation class: singleton fibre.

Primitivity: junction windows have multiplicity `1`, and a proper power
`S = X^m` (`m >= 2`) would make every window multiplicity divisible by
`m` (the RA6 argument, [x7-tail-audit-506.md](x7-tail-audit-506.md)).
The "singleton fibre" convention is rotation classes
([x7-q3-506.md](x7-q3-506.md) Lemma 7.2: rooted linear circuits are in
bijection with rotation classes), so `S_L in C_506` as claimed.

Independent finite confirmation on the scaled cases: my BEST-theorem count
(occurrence-level `t_w * prod_v (outdeg(v)-1)!`, divided by
`prod_w m_w!`, valid because the window sequence of a primitive word has
trivial rotation stabilizer) is `1` in every case; the occurrence-level
counts are `16, 8, 4, 512, 256, 128, 64, 2097152` and the divisors
`prod_w m_w! = 2^{p-L+1}` are the same numbers. The parallel-copy
division is exactly the subtlety the note records under failed
approaches; it is real and is handled correctly.

### 1.3 The class `S` and Theorem 2.1

The class is stated precisely enough to be a class of stages:
deterministic, on `n1 = floor(n/2)` training reads, it generates **any**
finite candidate list `C` (generation work unrestricted, even `C = A`),
evaluates `z_w = (1/n1) sum_j prod_i M^{-1}(w_i, Y_{j,i})` by a full scan
over all reads for each `w in C`, and outputs
`Ahat = {w in C : z_w > 2/(64U)}` and `z|_C` (implicit `0` outside `C`).
It meets the interface at exponent `u` if, with probability
`>= 1-2^{-u}`, `Ahat = A` and `|z_w-p(w)| < 1/(64U)` for `w in C`.

* `Ahat = A` alone forces `A ⊆ C` (since `Ahat ⊆ C`), hence
  `|C| >= |A| = s`. This does not use generation at all, so no candidate
  generation rule, however clever or oracle-like, can avoid evaluating at
  least `s` candidates. If a stage lists duplicates and evaluates each
  distinct word once, the number of distinct evaluated words is still
  `>= s`. The cost bound is robust to that reading.
* All factors `M^{-1}(a,b) in {59/56, -1/56}` are nonzero, so a full scan
  of one candidate costs `L` factor multiplications per read.
* Hence on the interface-success event, `cost >= s n1 L`. That event has
  probability `>= 1-2^{-7} = 127/128 >= 99/100` exactly. This is a
  dependency-free step: the probability in the theorem is exactly the
  interface failure budget, not a new estimate.
* `n1 >= n/3` (`floor(n/2) >= n/3` for `n >= 2`), so
  `cost/(nL) >= s/3 >= K/9`, and `K >= L(21/20)^{L/2}` gives the
  exponential ratio. `s >= K/3` follows from `p >= (K-L+1)/2` and
  `K >= 3(L-1)` (`K >= 11L`); all exact at `L = 400`
  (`s/3 > 10000*(2L-1)/3`, `p/(2L-1) > 10000`).

The obstruction is for class `S` only. It is not a lower bound for sparse
stages in general: shared-structure evaluation, sketch statistics and
approximate inversion are outside `S` and are not obstructed. The note
says so repeatedly and the gap-map entry repeats it.

### 1.4 Proposition 3.1 (truncation)

Exact identity (checked with `Fraction`s on several `(L,k)`):
`M^{-1}(a,y) = beta(60*1[y=a]-1)`, `beta = 1/56`, so on the constant read
multiset (every read `= w`) the `k`-truncated evaluator keeps
`|S| >= L-k+1` and has error `(60/56)^L R_k`,
`R_k = sum_{j>=k} C(L,j)(-1/60)^j`. The three cases:

* `k = 1`: `R_1 = (59/60)^L - 1`, `|R_1| >= 1/2` for `L >= 42`; error
  `>= (60/56)^L/2 > 1/(64K)`.
* `2 <= k <= L/61`: terms `t_j = C(L,j)60^{-j}` increase up to
  `j <= (L+1)/61`, so `|P_{k-1}| >= t_{k-1}-t_{k-2} = t_{k-1}(1-rho')`
  with `1-rho' = (L-61k+62)/(L-k+2) >= 62/(L+2)` and
  `t_{k-1} >= t_1 = L/60`; subtracting `(59/60)^L` gives `|R_k| >= 1/2`
  (`L >= 60`).
* `L/61 <= k <= L/16`: terms decrease from `j >= k`, so
  `|R_k| >= t_k(1-rho_k) >= t_k/(2L)`; the entropy bound
  `C(L,k) >= 2^{LH_2(p)}/(L+1)`, `p = k/L`, and
  `H_2(p)-6p >= H_2(1/16)-3/8 >= 1/3-3/8 = -1/24` give
  `err >= (60/56)^L 2^{-L/24}/(2L(L+1))`. Against
  `1/(64K) <= 2^{-L/30}/(64L)` this is
  `2^{109L/1320} 32/(L+1)`.

Every case is correct. The only gap is the last comparison (R1): the
note's parenthetical `109/1320 > 1/20` and `2^{1/20} > (L+1)/L` gives
only `> 32/L`, not `> 1`. The conclusion is true: `f(L) = 2^{109L/1320} 32/(L+1)`
is increasing for `L >= 400` (`2^{109/1320} > 402/401`, exact) and
`f(400) > 1` (`2^{43600} 32^{1320} > 401^{1320}`, exact). Both exact checks
are in my verifier `[C]`.

Finite information: the exact grid `err(L,k) > 1/(64K(L))` holds for all
`k <= L/16` at `L in {16,20,24,30,40,50,60,80,100,200,400}`. At `L = 400`
the least `k` with `err < tol` is `46` (`> L/16 = 25`), and
`err(400,25) ~ 9.2*10^6` against `tol ~ 9.6*10^{-10}`; the note's stronger
`min k >= L/8` claim is scoped to `L <= 100` and holds there (`14 >= 12.5`
at `L = 100`), but is false at `L = 400` (`46 < 50`) - no contradiction,
since the note does not claim it at `L = 400`.

### 1.5 The constant-multiset scope (F1)

The constant read multiset is **not** a read sample from a `C_506` truth.
All `n1` reads equal `w` has probability at most `h^{-n1}` under any truth,
far below the interface failure budget `2^{-u-7}`. The interface of
Sec. 1.2 is an event of probability `>= 1-2^{-u-7}` over the reads, so an
error bound on that one multiset does not obstruct an evaluator that meets
the interface. The exact identity and the three-case bound are true, but
the inference "hence accuracy forces `k > L/16`" is only valid for
evaluators required to be accurate on **every** input multiset. No
read-model obstruction for subset truncation is proved in the note. I did
not find a counterexample to the intended conclusion either: under the
idealized read law `N ~ Bin(L,19/20)` at the truth `A^{h-1}C`, `w = A^L`,
the exact truncation bias `E Z - p(w)` at `L = 400` is far above `tol`
for `k <= 20` (e.g. `~1.2*10^3` at `k=1`, `~2.2*10^4` at `k=3`,
`~ -1.8*10^1` at `k=20`) and `~0.04` at `k=25`; this is evidence only,
not a proof, and it is not in the note. I record the finding rather than
claim a repair. Verdict on the inference: **not established**, not
demonstrated false.

### 1.6 Lemma 3.4 (level-`l` sketch support)

Work `O(n1 l + l 4^l)`: reading `l` coordinates of `n1` reads and
histogramming is `O(n1 l)`; the level-`l` tensor inverse is `O(l 4^l)`.
Under the stated guard `4^l <= n1` this is `<= O(n L)` (`l <= L`,
`n1 <= n`).

The statistical guard: with `a = u+2l+8`, `U >= h >= K`,
`U^2 >= L^2 V^L` and `a <= 3Lu` (`u >= 3`, `l <= L`; endpoint grid
checked), `n1 >= C_eff U^4 u/(3L)` implies
`n1 >= 16384 U^2 V^l a` provided `C_eff V^{L-l} >= 147456`; since
`V >= 1` and `l <= L`, `C_eff >= 147456` suffices (the note's displayed
line is compressed but its constant is right). The union bound over
`4^l` words gives `4^l * 2 * 2^{-a} <= 2^{-u-7}`. Support separation:
nonzero `p^(l)_v >= 1/h > 3/(64U)` and zero entries have
`|z| < 1/(64U) < 2/(64U)`. This is the Sec. 1.2 argument at length `l`,
and it is correct. What remains (the completion step) is honestly open.

### 1.7 Imports, status, gap map

Imports used, each checked against its source at the stated scope:

* Dense coarse interface: [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
  Sec. 2 (audited): exact `z_w` for **every** length-`L` word,
  `|z_w-p(w)| < u = 1/(64U)`, event `E` of failure `<= 2^{-u-7}`,
  `A = {z_w > 2u}` the true support on `E`, `n1 = floor(n/2)`,
  `U >= h` under `n >= C_Q h^4 u/L`. The note quotes this correctly.
* Constants: `C' = 1252698796`, `C_Q(2) = 626502316`,
  `C_eff = max(C_Q(Q),C')`, `N_7 = ceil(C_eff B^4 u/L)`, tag 0,
  `Q <= 1021`, `C = 2^4149`: [x7-q3-506.md](x7-q3-506.md) Secs. 3-5,
  [x7-balance-506.md](x7-balance-506.md) Sec. 1.2 (both audited).
* Part-(iv) per-candidate obstruction and its `Q`-scale scope:
  [x7-balance-506.md](x7-balance-506.md) Prop. 5.1, audited PASS with
  R1-R3 ([x7-balance-audit-506.md](x7-balance-audit-506.md); R2 is the
  `C'`-scale scope, exactly as the note uses it).
* Rooted count: [x7-q3-506.md](x7-q3-506.md) Lemma 7.2 (audited).
* Count-one primitivity: inline, same argument as RA6
  ([x7-tail-audit-506.md](x7-tail-audit-506.md)).

No import is used outside its audited scope. Status honesty: the note
claims no closure, no general lower bound, no milestone; the obstruction
is explicitly for class `S` only; part (iv) outside `S` and O1 stay
OPEN. The gap-map O1 entry repeats this. The only over-broad phrase is
"subset-truncation shared evaluators are obstructed in-window", which
inherits F1 (see R2).

The gap-map verifier did **not** print `OK` before my changes, on the
base branch or on `origin/optimal-noisy` (not caused by the audited
note): `verify_506_m2_gap_map.py` failed at `E40` for two independent
mechanical reasons (R3).

## 2. Repairs (applied on this branch)

* **R1 (x7-sparse-506.md Sec. 3.2, case 3, final comparison).** Added the
  exact closing argument: `f(L) = 2^{109L/1320} 32/(L+1)` is increasing
  for `L >= 400` and `f(400) > 1`, both by exact integer comparisons
  (audit verifier `[C]`). **Was the statement false as written?** No. The
  bound and its case analysis are correct; only the one-line
  justification of the last inequality was insufficient.
* **R2 (x7-sparse-506.md Sec. 3.2, scope sentence).** Added: the error
  bound is at the constant read multiset, so it obstructs evaluators
  required to be accurate on every input multiset; under the
  probabilistic interface of Sec. 1.2 the constant multiset has
  probability `h^{-n1}` and no read-model obstruction follows, and none
  is claimed. Also softened the gap-map O1 phrase accordingly.
  **Was the statement false as written?** The exact bound was not false;
  the scope claim ("hence accuracy forces `k > L/16`" for interface-meeting
  evaluators) was not established. I did not find a counterexample to the
  intended conclusion (F1).
* **R3 (m2-gap-map-506.md E40 and verify_506_m2_gap_map.py).**
  Pre-existing mechanical defects: (i) `parse_citation` required note names
  ending in `-506.md`, but E40's AUDIT cites `lean-506-guard-q4-review.md`;
  the regex now accepts `-506.md` and `-review.md` notes; (ii) E40's
  AUDIT-STATUS was not a verbatim quote of the review's Sec. Verdicts; it is
  now the verbatim `Overall for merge into 'optimal-noisy': **PASS with
  repairs**`. After R3, `python3 docs/research/verify_506_m2_gap_map.py`
  prints `OK: 694 gap-map checks passed`. Both repairs are identical to the
  ones `origin/optimal-noisy` already carries at `d2cbf7ab` (discovered
  after the repair; kept identical so the future merge stays clean).
  **Was the statement false as written?** The E40 audit-status text was not
  verbatim in the cited section; the regex was too narrow. Neither defect is
  mathematical.

## 3. Other findings (no repair needed)

* **F2 (conservative range bound, Sec. 2.2 item 4).** The displayed
  sufficient condition `(4/V^2)^L > 3136 C' L^3 + 1/4` for
  `N_7 < 4^{L+1}` is stronger than necessary; `448 C' L^3 + L^3/4`
  suffices by the same derivation. The conclusion is unaffected (both
  hold at `L = 400` and propagate). I verified the sharper form.
* **F3 (class `S` interface slightly weaker than the audited one).** The
  class definition requires `|z_w-p(w)| < 1/(64U)` only for `w in C`,
  while the audited interface requires all words. Since `Ahat = A`
  forces `A ⊆ C`, this only makes Theorem 2.1 stronger, not weaker.
* **F4 (author's verifier).** `verify_506_x7_sparse.py` passes (16093
  checks), but I used it as no evidence. Its `[D]` check of the subset
  count uses `C(400,24)` while the note states `C(L, floor(L/16))
  = C(400,25)`; the check is weaker than the claim. I verified the
  stronger `s*C(400,25) > 1000*N_7*400` myself.

## 4. Break attempts that failed

* Tried to falsify `K(400) = 16356417` by a float estimate
  (`400 * (3307/3136)^200 ~ 1.6*10^7`); the exact binary search confirms
  the integer.
* Tried to find a second fibre element for the family by counting Euler
  circuits at the occurrence level (got `16` at the smallest scaled case);
  the discrepancy is exactly the parallel-copy overcount `prod m_w!`,
  not a second word-level circuit. Word-level count is `1`.
* Tried to make the constant read multiset a positive-probability read
  event of a `C_506` truth: all windows of a primitive circular word cannot
  be equal (a proper-power/period argument), so it is not a truth's read
  law.
* Tried to extend the truncation bias to a read-model proof at `k = L/16`
  by the idealized Binomial computation: the bias there is only `~0.04`
  (above `tol` but the variance estimate was not pushed to a rigorous
  bound), so I stopped rather than claim it.
* Tried to make `min k >= L/8` hold at `L = 400`: it fails (`46 < 50`);
  the note only claims it for `L <= 100`.

## 5. Repository checks

* `python3 docs/research/verify_506_m2_gap_map.py` -> `OK: 694 checks` (after R3).
* `python3 docs/research/verify_506_x7_sparse_audit.py` -> all 16718 checks pass.
* `python3 scripts/check-research-docs.py` -> OK.
* `git merge-tree --write-tree origin/optimal-noisy HEAD` -> clean, no
  conflict; the merged tree also passes the gap-map verifier
  (`OK: 695 checks`) and this audit's verifier (`16718` checks).

## Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, is
the part-(iv) (sparse coarse stage) content of
[x7-sparse-506.md](x7-sparse-506.md) correct at the stated constants:
the family `S_L = BBG^{L-1}` in `C_506 cap R3` with `not-(D)` and a
nonempty part-(iv) range, the forced-walk singleton fibre, the class-`S`
obstruction `cost >= s n1 L` with probability `127/128`, the three-case
truncation bound, the `O(nL)` sketch-support lemma, and the imports,
status and gap-map entry?

**Result.** PASS with repairs R1-R3 (R1, R2 in the note; R3 mechanical in
the gap map and its verifier). All exact constants reproduce:
`L = 400`, `K = 16356417`, `l' = 23`, `p = 8388608`, `h = 16777615`,
`s = 8389406`, `N_7 = 1737023147814605122177838153864887582 < 4^401`.
The forced-walk fibre proof is correct; class `S` is precise and
arbitrary candidate generation cannot avoid `|A| = s` full scans; the
three truncation cases are correct (R1 closes the last inequality). F1:
the truncation obstruction is proved only for the constant read
multiset, not for the probabilistic read interface. O1 stays OPEN;
no closure, no general lower bound, no milestone claim.

**Epistemic class.** Independent audit of analytical proofs plus exact
finite computation (`verify_506_x7_sparse_audit.py`, 16718 checks).
Not a Lean result, not a new proof of the open problem.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited imports of the note's Sec. 1.3 at their
scopes; my checker written from the definitions and not from the
author's verifier.

**Evidence.** This note; `verify_506_x7_sparse_audit.py`; the exact
constants quoted above; the scaled-family BEST counts
`1,1,1,1,1,1,1,1`; `verify_506_m2_gap_map.py` -> `OK`.

**Failed approaches.** See Sec. 4 (float check of `K`, occurrence-level
Euler count, constant-multiset realization, general-`k` read-model
repair at `k = L/16`, `min k >= L/8` at `L = 400`).

**Recommended next packet.** (a) Prove or refute the read-model version
of Prop. 3.1: a truth in `C_506` and a non-negligible read event where the
`k`-truncated estimate errs by more than `1/(64U)` for every
`k <= L/16` (the idealized computation suggests it is true for the
`A^{h-1}C` truth; `k = L/16` needs a variance bound). (b) The
shared-structure exact evaluator with amortized `o(n1 L)` per candidate
(the first escape), still open. (c) The sketch-completion theory at
scale, still open.

**Branch and commit.** `research/506-s50-x7sparseaudit-20261215`, based
on `origin/research/506-s50-x7sparse-20261215` at `ecabed54`; this
note, `verify_506_x7_sparse_audit.py`, R1/R2 and R3 are in the tip
commit of that branch (signed).
