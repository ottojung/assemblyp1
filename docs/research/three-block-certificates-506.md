# Three-block certificates for O3-type truths (#506, exactly `epsilon = 1/20`)

Status: small research note; not audited; not Lean-checked. 2026-12-28, written
against `origin/optimal-noisy`. No leaf label is changed, no merged note is
edited, and milestone 2 is not claimed. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Every claim
carries one of the labels [proved], [finite-checked] or [judgement].

**Question (HANDOVER P3 of [two-block-certificates-506.md](two-block-certificates-506.md)).**
Give an explicit three-block certificate/test for O3-type truths, with exact
parameters/ranges, what it certifies, and a cost argument `O(L)` per read /
`O(nL)` total under the scope lock.

## 0. Conventions

As in [two-block-certificates-506.md](two-block-certificates-506.md) §0 and
[long-exact-repeat-proposer-506.md](long-exact-repeat-proposer-506.md). The
read length is `L >= 2`, `lambda = L - 1`, the truth `S` is a primitive cyclic
word of length `h > L` over `{A,C,G,T}` in `C_506(L)`, and `n` iid
uniform-start oriented reads of common length `L` are observed at symmetric
substitution noise `epsilon = 1/20`. `F = S[x, x+lambda)` is a cyclic
`(L-1)`-window. `c(P)` is the cyclic occurrence count of a sub-pattern `P` in
`S` (a set of points `(column, letter)`). `k_S = k_S(h) = min(klog(h),
floor(L/2))`, `k(H) = min(klog(H), floor(L/2))`, `H_0(h)` is the least `2^j L
>= h` with `j >= 1`. The scope lock is the fixed one (no other noise rates, no
closure claim).

## 1. O3-type obstruction (recalled)

[proved, imported from Proposition MB of [two-block-certificates-506.md](two-block-certificates-506.md);
finite-checked on the O3 witness, verifier block [O3]]

Fix `r >= 1` and `beta >= 1`. A `lambda`-window `F` is an **`r`-spread
near-copy obstruction** (at separation `beta`) if `c(F) = 1` and `S` contains
`r+1` other `lambda`-windows `F^(1), ..., F^(r+1)` such that `F^(i)` differs
from `F` at exactly one column `a_i` and `a_{i+1} - a_i >= beta`. Proposition MB
gives: every sub-pattern of `F` made of at most `r` contiguous blocks of at most
`beta` letters each has count at least 2. In particular, for `r = 2`, no
`k_S`-mer and no two-block pattern of block length at most `beta` certifies `F`.

An **O3-type truth** is a truth `S in C_506(L)` containing a non-run window `F`
that is a 2-spread near-copy obstruction with separation `beta >= bmax(k_S)`,
where `bmax(k)=ceil(k/3)` is the maximum block size of the three-block shape
below. The name comes from the witness `O3` of the two-block note (`L=1000`,
`h=7000`, `k_S=39`, variant columns 100,450,800 at separation 350).

## 2. Three-block pattern and certificate

**Definition (three-block shape).** [proved definition] Fix `k >= 3` and let
`b1 = ceil(k/3)`, `b2 = ceil((k-b1)/2)`, `b3 = k-b1-b2` (so `b1+b2+b3=k` and
each block has size `floor(k/3)` or `ceil(k/3)`). For spans `d1,d2` with
`b1+b2 <= d1`, `d1+b3 <= d2`, `d2 <= lambda`, and an offset `s` with
`0 <= s`, `s+d2 <= lambda`, the **`(k,d1,d2)`-three-block pattern of `F` at
offset `s`** is
`T_{k,d1,d2}(F;s) := F|_{s + sigma_{d1,d2}(k)}`,
`sigma_{d1,d2}(k) := [0,b1) ∪ [d1-b2,d1) ∪ [d2-b3,d2)`.
It has exactly `k` points in three contiguous blocks, placed at natural window
columns `s + sigma_{d1,d2}(k)`.

**Fixed-span family.** [proved definition] For fixed `(d1,d2)`,
`T3_k^{d1,d2}(F) := {T_{k,d1,d2}(F;s) : 0 <= s <= lambda-d2}`.
A fixed span pair means `(d1,d2)` is chosen as a parameter (not searched over
reads); the offset `s` is the only free index. An **O3-adapted span pair** for
variant columns `a1<a2<a3` is any admissible pair with some offset `s` placing
block 1 over `a1`, block 2 over `a2`, block 3 over `a3` (e.g. `s=a1`,
`d1=a2-a1+b2`, `d2=a3-a1+b3`, when admissible). The canonical equal-third pair
`d1 = b1 + b2 + floor((lambda-k)/2)`, `d2=lambda` is fixed but not adapted to
arbitrary variant columns.

**Lemma T3-CERT (three-block certificate).** [proved] Let `F` be a
`lambda`-window of `S` and let `P` be any sub-pattern of `F`.
1. (Monotonicity) `c(P) >= c(F)`.
2. (Certificate) If `c(P) = c(F)`, every anchor of `P` is an anchor of `F`, and
   for every letter `b`, `c(P ∪ {(lambda,b)}) = c(F b)`.
3. (Near-copy exclusion) Suppose `F^(i)` is another `lambda`-window differing
   from `F` only at column `a_i`. Then `F^(i)` is an anchor of `P` iff
   `a_i notin cols(P)`. Consequently a sub-pattern that contains every variant
   column of a named near-copy family excludes all those near-copies.

*Proof.* (1)-(2) are Lemma C2 of [two-block-certificates-506.md](two-block-certificates-506.md)
(imported, audited): anchors are cyclic positions and adding points only removes
anchors; equality gives the same anchor set; adding the determined column
`(lambda,b)` restricts both anchor sets by the same condition. (3) An anchor of
`P` is a position `y` with `S[y+t]=F[t]` for every `(t,*) in P`. For
`y = start(F^(i))`, this holds iff `F^(i)[t]=F[t]` for every `t in cols(P)`,
which fails exactly when `a_i in cols(P)`. ∎

**Corollary T3-O3 (explicit O3 certificate).** [finite-checked on O3; proved as
an exclusion criterion] Let `F` be an O3-type window with variant columns
`a1<a2<a3` and separation `>= bmax(k)`. Any three-block pattern `P` of
block parameter `k` whose three blocks contain `a1,a2,a3` respectively excludes
all three named near-copies by Lemma T3-CERT(3). For the O3 witness
(`L=1000`, `h=7000`, `k=k_S=39`, `b1=b2=b3=13`, `F=O3[0,999)`, `a1,a2,a3=100,450,800`)
the explicit centred pattern
`P* = F|_{[94,107) ∪ [444,457) ∪ [794,807)}`
(i.e. three 13-letter blocks centred on the three variant columns) has
`c(P*) = c(F) = 1` [finite-checked, direct cyclic count]. The same window has
no contiguous `k_S`-mer certificate and no two-block certificate (exhaustive),
and the canonical equal-third fixed pair does not cover the O3 variant columns,
while an O3-adapted fixed pair does certify it (e.g. `d1=363,d2=713`, which gives `c(T_{39,363,713}(F;100))=1` and minimum 1 over offsets) [finite-checked, verifier].

*Proof of the finite claim.* Direct cyclic count in `O3` (verifier block [O3]):
`c(F)=1`, `c(P*)=1`, and the three named near-copies are excluded because
columns 100,450,800 lie in the three blocks. No other anchor exists. The
exhaustive two-block failure and the fixed-span checks are reported by the
verifier. ∎

## 3. Explicit test (fixed spans) and cost

**Test T3-TEST(k,d1,d2).** [proved definition; finite-checked on O3] Input: a
window string `F` of length `lambda`, a block parameter `k>=3`, fixed spans
`d1,d2` satisfying the shape conditions. Output: the minimum count
`m(F)=min_{0 <= s <= lambda-d2} c(T_{k,d1,d2}(F;s))` over the fixed-span family,
and a witness offset `s` attaining it. The test certifies `F` (within this
family) when `m(F)=c(F)`.

This is the three-block analogue of the two-block row test in
[two-block-certificates-506.md](two-block-certificates-506.md) §2.2, but with
one fixed span pair (one pattern per offset) rather than all spans.

**Cost argument.** [proved arithmetic; judgement on implementation form]

- *Patterns per window.* For fixed `(d1,d2)`, the family has
  `lambda-d2+1 <= L` offsets `s`.
- *O(L) per read (one window, fixed spans).* Precompute mismatch prefix sums for
  the read against the window's three block regions in one `O(L)` pass (three
  contiguous comparisons, constant work per column, word-RAM). Then for each
  offset `s` the mismatch count of `T_{k,d1,d2}(F;s)` is the sum of three
  prefix-sum differences, `O(1)` per offset; `<=L` offsets give `O(L)` per read.
  This is the same prefix-sum accounting as two-block Proposition COST
  ([two-block-certificates-506.md](two-block-certificates-506.md)), with three
  blocks instead of two.
- *O(nL) total (one window, n reads).* Applying the test to `n` reads gives
  `O(nL)` work and `O(L)` words of workspace (the read/window strings and three
  prefix-sum arrays), matching the scope-lock `O(nL)` budget.
- *Scan use (not claimed here).* In an XREP-2-style vertex scan, fixed spans
  give one new pattern per row by the same inheritance shape as Lemma INH (only
  the last block moves); the resulting `O(mL + mV)` per block-sample is the
  two-block end-regime envelope (Proposition COST(3)). This note does not claim
  a complete three-block proposer.
- *No full triple search.* Trying all admissible `(d1,d2)` would give
  `O(L^2)` offsets/pairs per window and is not claimed affordable here; this
  note uses fixed spans only.

## 4. Finite checks (O3 witness)

[finite-checked, verifier [O3]/[T3]/[L]]

The verifier [verify_506_three_block_certificates.py](verify_506_three_block_certificates.py)
(stdlib only, deterministic) checks:
- the O3 witness is exactly the two-block note's O3 (`L=1000,h=7000,k_S=39`,
  variant columns 100,450,800, separation 350); `c(F)=1`; every contiguous
  `k_S`-mer of `F` has count >=3 and no two-block `(k_S,d)` pattern certifies
  (exhaustive over offsets/spans) [finite-checked].
- the explicit centred three-block pattern `P*` above has `c(P*)==1`
  [finite-checked].
- the fixed-span test `T3-TEST(k_S,d1,d2)` with the canonical equal-third spans
  for `(k_S,lambda)` returns a certificate for the O3 window (or reports the
  minimum count); the report distinguishes "certified by fixed spans" from
  "not certified by this fixed-span choice" [finite-checked].
- a negative control: a two-block pattern missing one variant column has count
  >=2 on O3 [finite-checked].
- Lemma T3-CERT(3) exclusion logic is checked directly: named near-copies are
  anchors iff the variant column is absent [finite-checked].
- relative links resolve from `docs/research/`.

## 5. Scope and non-claims

[proved/judgement boundary] This note does **not** claim:
- that one fixed span pair certifies every O3-type truth (it certifies only when
  the chosen blocks cover the actual variant columns);
- a complete three-block proposer/theorem for all O3-type truths, nor any
  `H_X3` class, nor raw completeness;
- that O3-type truths are listed by any merged branch;
- any result for noise rates other than `epsilon=1/20`;
- any lower bound or milestone-2 completion;
- that the full `O(L^2)` all-spans three-block family is affordable under the
  scope-lock `O(nL)` budget (it is not claimed affordable here).

The proved content is only the explicit pattern/test definition, Lemma
T3-CERT(1)-(3), and the cost arithmetic for a fixed-span test. The O3 witness
certificate is finite-checked.
