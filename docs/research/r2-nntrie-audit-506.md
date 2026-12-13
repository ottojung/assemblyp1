# Independent audit of the two `R2` assignment-speed notes: the diameter-2 `O(L)` scan, the factor-complexity floor, and the de Bruijn trie obstruction (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit.** Session 50, 2026-12-13, branch
`research/506-s50-nntrieaudit-20261213`, based on
`origin/research/506-s50-trie-20261213` (`07a52d28`) per the packet; that
branch already carries `origin/optimal-noisy` (`69597d17`) in its history.
Exactly `epsilon = 1/20` symmetric substitution throughout; no other noise
rate is considered. No Lean, no manuscript change, no milestone
completion. **`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone
2 remain open.** I wrote neither audited note.

Audited:

* [r2-nnsearch-506.md](r2-nnsearch-506.md), verifier
  [verify_506_r2_nnsearch.py](verify_506_r2_nnsearch.py), on
  `origin/research/506-s50-nnsearch-20261213` at `9f7b7ad9`;
* [r2-trie-506.md](r2-trie-506.md), verifier
  [verify_506_r2_trie.py](verify_506_r2_trie.py), on
  `origin/research/506-s50-trie-20261213` at `07a52d28`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

## Sources and versions

The assignment note this audit uses as the reference is the **repaired**
[r2-assign-506.md](r2-assign-506.md): I read it from `origin/optimal-noisy`
(`fb7ca8f7`), together with its independent audit
`r2-assign-audit-506.md` at `f16eeb0b` (branch
`research/506-s50-assignaudit-20261213`, not present in this worktree, so
cited by commit). The copy of `r2-assign-506.md` in this worktree is the
pre-repair `67d87dee` version, because the packet's base branch
`07a52d28` predates the integration of the repairs; this is stated
wherever it matters. The sup5/sup6 copies in this worktree are the
repaired ones (`60d4e40d` is an ancestor of `69597d17`).

The packet also carries the general rule that a packet branch is based on
`origin/optimal-noisy`. Its specific instruction for this packet is the
trie branch, which already has `origin/optimal-noisy` (`69597d17`) in its
history; I followed the specific instruction and did not merge the newer
`optimal-noisy` tip (`fb7ca8f7`), so the repaired assignment note is read
by `git show` and not copied into this worktree.

The corrections of `f16eeb0b` that the packet names are: Lemma 2.2 needs
the hypothesis "if `G(Y)` is assigned"; all-window `NN(D1)` guarantees
radius `D1` (the radius `D3` belongs to the one-representative-per-
component rule); and the exact-agreement barrier's correctness bound
carries a factor `c_G <= 3` on `R2_small`.

Companion finite check:
[verify_506_r2_nntrie_audit.py](verify_506_r2_nntrie_audit.py) (standard
library and `fractions.Fraction` only; exact `int`/`Fraction` arithmetic;
no floating point in any decision; no randomness; **54151 exact checks**).
It is written independently of both audited verifiers: a different de
Bruijn generator (Lyndon-word concatenation instead of the recursive
FKM), incremental `C`-counts instead of prefix sums for the `L = 400`
trie total, exhaustive fibre enumerations for `A^{h-1}C`, exhaustive
diameter-2 scans, and the exact read-model probabilities. It checks
finite instances and exact arithmetic only; the universal statements are
the arguments in the notes, which I checked by hand.

Both audited verifiers and this one pass, and
`python3 scripts/check-research-docs.py` passes on this branch.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | [r2-nnsearch-506.md](r2-nnsearch-506.md) | **PASS with repairs.** The main theorems (Morse-Hedlund floor, diameter-2 `O(L)` scan, nonemptiness, enumeration count) are correct. It still quotes the **pre-repair** assignment lemmas and barrier, Lemma 4.1 is false at `L = 2`, and the mass claim needs qualifications. |
| 1a | Uses the corrected assignment statements | **FAIL as submitted (repair required).** Import block and Sec. 5.3 quote the `67d87dee` forms (radius `D3`, threshold `tau-2-D1`, barrier without `c_G`). |
| 1b | Lemma 3.1, Corollary 3.2 | **PASS.** |
| 1c | Lemma 4.1 (size of a diameter-2 set) | **PASS with repairs.** False at `L = 2` (16 words `> 13 = 6L+1`), true for `L >= 3`; the star count in the proof is not uniform. |
| 1d | Theorem 4.2 with Algorithm 4.3 | **PASS.** Exact, and `O(L)` query / `O(hL)` preprocessing on `R2`. |
| 1e | Lemma 4.4 (mass on `R2_d2`) | **PASS with repairs.** Needs `Ahat = A_S` and a precise statement of which interface is met; `theta_G = 1` is exact, but `(I_5)`/`(I_6)` are not thereby satisfied and `c_G = L+1 > 3`. |
| 1f | Proposition 4.5 (nonemptiness) | **PASS.** The cited fibre statement applies because `R2` gives `h >= L+2`; the note does not say this. |
| 1g | Proposition 5.1, Remark 5.2 | **PASS.** `80601` is exact; the distinction from the early-terminating search is correct. |
| 2 | [r2-trie-506.md](r2-trie-506.md) | **PASS with repairs.** The obstruction theorem and all exact counts are correct (recomputed independently). The read-model phrasing is wrong for the read distribution, and the worst-case-only nature must be said. |
| 2a | Uses the corrected assignment statements | **PASS.** Explicitly: assignedness, radius `D1`, `c_G <= 3`, `V = O(L)` open. |
| 2b | Lemma 2.1, Remark 2.2 | **PASS.** Verified on small de Bruijn instances. |
| 2c | Lemma 2.3 and the read model | **PASS with repairs.** True for uniform length-`L` words; "the overwhelming majority of reads" is false under the read distribution. |
| 2d | Lemma 3.1, Lemma 3.2 (membership, primitivity, singleton fibre) | **PASS.** Proof correct; finite instances verified. |
| 2e | Theorem 3.3 (`R2` range, exact count) | **PASS.** `m = 13`, `h = 8192`, `D1 = 63`, `425983` at `L = 400`; `h < K(400) = 16356417` exactly. |
| 2f | Corollary 3.4, the `L = 400` total `1004559` | **PASS as a worst-case statement.** Independently recomputed; `min` `C`-count in a 400-window is `103`, so no terminal exists for `Y = A^400`. |
| 2g | "Reads may be arbitrary length-`L` words" | **Legitimate for worst case, not for expectation or high probability.** Every word has positive probability; but `P(no terminal) <= P(Bin(L,1/20) > D1) = 3.159... x 10^-16` at `L = 400`, and the expected excess is negligible. |

Nothing open is called proved, and nothing in this audit promotes a claim.

## 1. Method

I checked each theorem and lemma by hand against the definitions of the
repaired assignment note, the sup5/sup6 interface, and the scope lock. I
then wrote the independent verifier above to check every finite claim and
every exact arithmetic step that admits one: Morse-Hedlund on small
primitive circular words over two and three letters; the exact window set
and the singleton fibre of `A^{h-1}C`; de Bruijn facts (`m-mers` once,
primitivity, factor complexity, exhaustive fibre for `(m,L) =
(3,4..6), (4,5)`); the `R2` arithmetic for `400 <= L <= 800` with exact
integer powers; the tails as `Fraction`; the Hamming ball; the exact trie
total at `L = 400`; diameter-2 family bounds and scans; and the
exact-agreement identity. I also ran both audited verifiers
(`163134` and `5646` checks, both pass) and read their code to see what
they do **not** check.

## 2. Item 1: `r2-nnsearch-506.md`

### 2.1 Corrected statements: not used

The note's import block (Sec. 2) says it uses "Lemma 2.2 (the radius `D3`
and the misassignment threshold `tau-2-D1`)" from the assignment note at
`67d87dee` (**unaudited**). That is the pre-repair characterisation. The
repaired Lemma 2.2 has the assignedness hypothesis, and the repaired
radius statement is: all-window `NN(D1)` guarantees radius `D1`, while
`D3` is the radius of the one-representative-per-component rule. The
note's own Lemma 4.4 use is conservative and unaffected, but the import
statement is stale.

Sec. 5.3 quotes the barrier as "success at most `t(19/20)^{L-tau}`" and
computes `5.04... x 10^-5` with `t = D1+1 = 64`. The repaired Theorem 3.2
gives `c_G t (19/20)^{L-tau}` with `c_G <= 3` on `R2_small` (and `c_G`
up to `h` without `R2_small`), and it is conditional on Hypothesis 3.2a
for the `|S| > L - tau` step. With `c_G = 3` the number is
`1.512... x 10^-4`, still small. The conclusion "this is a barrier" survives;
the constant and the citation do not. The note is honest that its source is
unaudited, but the packet asks whether it uses the corrected statements:
it does not.

### 2.2 Lemma 3.1 and Corollary 3.2: correct

The Morse-Hedlund argument is sound: if `p(L) <= L` for `L < h`, then
`S^infty` is eventually periodic with period `p <= L`; combined with the
everywhere period `h`, the tail has period `g = gcd(h,p)`, and `g | h`
propagates it to the whole word, contradicting minimal period `h`. The
case `L = h` is the rotation argument. Corollary 3.2 is immediate:
`R2` has `h >= ceil(6L/5) > L`, so `|A_S| >= L+1`; on `R2_small`
`|A_S| <= 3r` gives `r >= ceil((L+1)/3) = 134` at `L = 400`.

The note says `R2_small` has "at least 134 components". I did not find an
established nonemptiness proof of `R2_small` at `L >= 400` in the notes I
read (sup6 records the existence of triple components there as open), so
the statement is best read as the true implication for every
`S in R2_small`.

### 2.3 Lemma 4.1: false at `L = 2`

The statement has no `L` restriction: "If `diam(W) <= 2` for a set `W` of
length-`L` words, then `|W| <= 6L+1`". At `L = 2` all `16` dinucleotides are
pairwise at Hamming distance at most `2`, so `|W| = 16 > 13 = 6L+1`; my
verifier computes the exact maximum clique `16`. At `L = 3` the exact
maximum is `16 <= 19`, and the note's context is `L >= 400`. The proof also
undercounts the star case when the family of `2`-sets has a single element
(then the `9` words with that `E` and the `6` compatible `1`-set words are
allowed, giving `16`), which is exactly the `L = 2` failure; for `L >= 3`
the final bound is still true. Repair: state `L >= 3` (or `L >= 400`) and
add the single-set star case.

### 2.4 Theorem 4.2 and Algorithm 4.3: correct

The identity
`d(Y,w) = |Dset symdiff E(w)| + #{p in Dset cap E(w) : Y[p] != w[p]}`
is exact, and the displayed `d_0` formula is its algebraic form. If
`d_0 > D + 2`, every `w` has `d(Y,w) >= d_0 - d(w_0,w) >= d_0 - 2 > D`
because `diam(Ahat) <= 2`; otherwise every window is tested exactly.
`|Ahat| <= 6L+1` (for `L >= 3`) gives `O(L)` per query, and the
preprocessing `O(|Ahat| L) = O(L^2) <= O(hL)` uses `h >= L` on `R2`.
I checked the scan against brute force on every diameter-2 subset of the
binary `L = 3, 4` spaces and every read, `D in {0,1,2}`.

One observation on the note's verifier: its block `E3` asserts that the
scan returns a **nearest** window (`gd == ref[1]`). The theorem only
requires a window within `D`, and the algorithm is "first stored window
with `d <= D`", which need not be nearest in general (my set
`{AAA, AAC}` with read `AAC`, `D = 1` returns `AAA` at distance 1 while
`AAC` is at distance 0). The audited verifier's instances are restricted
enough that this stronger assertion holds there, so it is not an error of
the note, but the check is not the theorem.

### 2.5 Lemma 4.4: the mass interface on `R2_d2`

What is correct: with `diam(Ahat) <= 2 < tau`, `G_tau` has one component;
`M_G = h` and `theta_G = M_G/h = 1` when `Ahat = A_S`; the cross-assignment
matrix is `1 x 1`, `A = [a]` with `a = P(assigned) >= 1 - P(Bin > D1) >=
1 - p0`; `1/a <= 1/(1-p0) < 2 < 8/3`; `rho = hq/(1-p0) <= 1/4` holds with
`h <= Kguard` (exact: `4 Kguard p0 <= 1-p0`); and the plug-in bias for
`theta_G = 1` is at most `p0/(1-p0) < 10^-14`.

What needs repair:

* The lemma's statement only assumes `diam(Ahat) <= 2`, but the proof uses
  `M_G = h`, which needs `Ahat = A_S` (support recovered). With a proper
  subset `Ahat` the component mass is `< h`. Say `Ahat = A_S`.
* "The exact component mass `1` is known" conflates `M_G = h` (not known
  without `h`) with `theta_G = 1` (known: every read comes from the only
  component). The estimator `theta_hat = 1` is exact for `theta_G`.
* `R2_d2` is not `R2_small`: here `c_G = |A_S| >= L+1 > 3`. The sup5/sup6
  `(I_5)`/`(I_6)` predicates also contain the proportion term
  `(M_G/h)t_P` and `gamma`; the trivial mass matrix gives zero mass error
  but does not by itself verify those inequalities. The note claims only
  the mass matrix, which is fine, but "the mass interface holds with zero
  error" should be stated as "the mass-matrix conditions hold, with
  `theta_G` known exactly".

So the claim is consistent with the repaired sup5/sup6 interface
(Lemma 6.1 of sup5, Sec. 3 of sup6) as far as the `A`-matrix conditions go,
and needs the three qualifications above.

### 2.6 Proposition 4.5: correct, with an unstated hypothesis

`A^{h-1}C` is primitive, its window set is
`{A^L} union {A^j C A^{L-1-j} : 0 <= j < L}` with `L+1` elements, and any
two windows are at distance at most `2` (`A^L` to a `C`-window is `1`; two
`C`-windows differ exactly at the two `C` offsets). The cited statement of
[open-problem.md](../open-problem.md) is "For each `2 <= L <= m-1`, the
primitive circle `A^m C` has just one rotation class with the same
spectrum"; with `m = h-1` it needs `h >= L+2`. In `R2`,
`h >= ceil(6L/5) >= L+2` for `L >= 10`, so the hypothesis holds, but the
note should say so. The fibre claim itself is easy: in the `L`-spectrum of
`A^{h-1}C` (`h > L`) every `C`-window contains exactly one `C`, there are
exactly `L` of them, and each `C` of a candidate `T` lies in `L` windows, so
`T` has exactly one `C` and is a rotation of `A^{h-1}C`; I also checked it
exhaustively for small `h, L`.

### 2.7 Proposition 5.1 and Remark 5.2: correct

The trie node count is exact: `A^p` for `0 <= p <= L` (`L+1`) and
`A^j C A^{p-j-1}` for `0 <= j < p <= L` (`L(L+1)/2`), all distinct, and
each is at distance at most `1 <= D` from `A^p`, so an enumeration with
`D >= 1` visits all `80601` at `L = 400`. The early-terminating search
reaches `A^L` in `L+1` nodes, so the obstruction is to enumeration only,
as the note says. One bookkeeping point: the original assignment note's
Algorithm 4.2 did not stop at the first terminal, but the repaired one
does ("and stop after the first terminal"); Proposition 5.1 quotes the
older text. Remark 5.2 already separates the two variants, so only the
citation needs the update.

### 2.8 Status honesty

The note is marked a partial result, with `(SUP')`, `(PSOUND)`, `X8'` and
milestone 2 open. That is honest. Its "unaudited" label for the assignment
note was true at its commit but is now superseded on `origin/optimal-noisy`;
the repairs in the previous subsections follow from that.

## 3. Item 2: `r2-trie-506.md`

### 3.1 Corrected statements: used

The import subsection lists the corrected statements explicitly:
assignedness for Lemma 2.2, all-window `NN(D1)` radius `D1` with `D3` for
the representative rule, `c_G <= 3` for the barrier on `R2_small`, and the
trie DFS correctness with `O(hL)` preprocessing, `O(L+V)` per read and
`V = O(L)` open. This is the repaired content of `f16eeb0b`, and it is
consistent with the repaired assignment note. The note cites the audit by
branch and commit, which is honest, and the sup5/sup6 forms it restates
are the repaired ones.

### 3.2 Lemma 2.1 and Remark 2.2: correct

With no terminal, the DFS never stops early, and every node at depth
`p <= min(D,L)` has mismatch count at most `p <= D`, so it is reached
with a nonnegative budget. This is exactly
`V >= sum_{p<=min(D,L)} p_S(p)`. Remark 2.2 is also right: with a terminal,
depth-first order can reach it before a shallow node of a later branch; I
reproduced a skipped shallow node on a de Bruijn instance with a terminal,
so the per-read form is false in general.

### 3.3 Lemma 2.3 and the read model

The counting part is correct: the union of the Hamming balls is at most
`h * sum_{i<=D} C(L,i)3^i` words, so if this is `< 4^L` some length-`L`
word has no window within `D`. The exact chain is also correct:
`sum_{i<=D1} C(L,i)3^i <= (D1+1)(3eL/D1)^{D1}`,
`3eL/D1 <= 3e/0.155 < 64`, `m <= L/100 + log2 L + 3`, hence
`log2(h * ball) <= 0.97L + log2 L + log2(L+1) + 3 < 2L = log2(4^L)`
(the gap `2L - 0.97L = 1.03L` is ample at `L = 400`). At `L = 400` the
exact ball is below `2^348` (hence below the stated `2^353`) and
`h * ball < 2^361 < 2^800`.

But the note calls these "the overwhelming majority of reads" (Sec. 5)
and says "all but that fraction of reads are such" (Lemma 2.3). That is a
statement about uniformly random length-`L` **words**, not about reads
from the noisy read distribution. Under the read model a read is a noisy
copy of a window; if it has `s <= D1` substitutions its own window is a
terminal, so

```
P(no terminal) <= P(Bin(L,1/20) > D1) = 3.1596... x 10^-16   at L = 400,
```

a positive but tiny probability (any word has positive probability, since
each position either matches with probability `19/20` or is substituted to
the required letter with probability `1/60`). The obstruction is therefore
a **worst-case** obstruction: an adversary can choose that read, and the
scope asks for worst-case `O(nL)`. It is not an obstruction in
expectation or with high probability: the exact lower bound times that
probability is `425983 x 3.16 x 10^-16 ~ 1.3 x 10^-10`, and even the
largest possible visited count `h(L+1)` times it is `~1.04 x 10^-9` at
`L = 400`, negligible against `L`. Repair: say "length-`L` words" in
Lemma 2.3 and Sec. 5, keep the worst-case reading explicit, and state that
under the read distribution the bad event has probability at most the tail
above.

The assumption in the ledger, "reads may be arbitrary length-`L` words
(the algorithm must answer the empty case)", is legitimate for the
worst-case contract because the read distribution has full support and
Definition 2.3 of the assignment note includes the empty answer. It would
not be legitimate if the algorithm were promised a terminal, or if only
expected or high-probability time were required; then the construction
says nothing.

### 3.4 Lemmas 3.1 and 3.2: correct

For `L >= m+1`, `S_m` is primitive (a period `d < h` would give at most
`d` distinct `m`-mers). Every length-`L` window determines its first
`m`-mer, so the `h` windows are distinct and have multiplicity one; a
candidate `T` with the same spectrum has length `h`, and every `(L-1)`-mer
of `S_m` contains an `m`-mer, so the `h` vertices of the spectrum graph
are distinct with in/out-degree one. `T`'s windows are a closed Eulerian
walk using every edge once, so the graph is one cycle and `T` is a
rotation of `S_m`. The factor complexity `min(2^k, 2^m)` follows the same
way. I checked the fibre exhaustively for `(m,L) = (3,4..6), (4,5)` and
the complexity formula on small instances, and the proof itself is
complete for all `L >= m+1`.

### 3.5 Theorem 3.3: `R2` membership and the exact count

With `m = ceil(log2(6L/5)) + ceil(L/100)`, `h = 2^m`:

* `h >= 6L/5` because `m >= log2(6L/5)`;
* `h < K`: `h <= (24L/5) 2^{L/100}`, and
  `V^{L/2} > 2^{0.038L}` from the exact `V^{250} > 2^19`; with
  `log2(24/5) < 19/8` and `19/8 + 0.01L < 0.038L` for `L > 84.82`, this
  gives `h < L V^{L/2} <= K`. At `L = 400` I checked exactly:
  `h = 8192 < K = 16356417`;
* `m <= D1` and `m < L` as argued (monotone for `L >= 400`).

I re-checked all of this with exact integer powers for `400 <= L <= 800`
and checked the two exact integer inequalities used for all `L`. The
count `sum_{p=0}^{D1} p(p) = (2^{m+1}-1) + (D1-m)2^m = (D1-m+2)2^m - 1`
is right, giving `52 * 8192 - 1 = 425983` at `L = 400`. Primitivity and
the singleton fibre are those of Lemma 3.1. So the de Bruijn truth is a
legitimate member of `C_506(L) cap R2` for every `L >= 400`.

### 3.6 Corollary 3.4 and the exact total at `L = 400`

`V >= (D1-m+2)2^m - 1 = Omega(L 2^{L/100}) = 2^{Omega(L)}` is right, and
`V/L -> infinity`. The `L = 400` total is an exact finite computation on
the FKM de Bruijn sequence of order 13: no 400-window is within `63` of
`A^400` (I recomputed the minimum `C`-count over the 400-windows with an
incremental method: it is `103`, so the margin is large), and

```
V = sum_{p=0}^{63} p(p) + sum_{p=64}^{399} #{i : d(S[i..i+p), A^p) <= 63}
  + N_400 = 425983 + 578576 + 0 = 1004559.
```

This agrees with the note's value. The guaranteed part `425983` is the
theorem; the extra `578576` is instance-specific finite evidence. The note
labels it as an exact finite computation, not asymptotic evidence, which
is honest.

### 3.7 Status honesty

The note is marked a partial result, keeps `(SUP')`, `(PSOUND)`, `X8'`,
milestone 2 and the general Question 4.6 open, and explicitly says the
de Bruijn family is not claimed to be in `R2_small`. The only overstatement
is the "overwhelming majority of reads" phrasing repaired in 3.3; the
worst-case reading is stated in the assumptions, though it should be
repeated in Sec. 5 where the claim is made.

## 4. Notation

`A`-power words are literal DNA words in both notes (`A^L`,
`A^{h-1}C`, `A^j C A^{p-j-1}`), which is the required reading. The
nnsearch note also uses `A` for the cross-assignment matrix (`A^{-1}`)
and `A_S` for the window set, so the same symbol denotes a letter, a set
and a matrix in one note. No claim depends on the clash, but renaming the
matrix (or writing `\mathbb{A}`) would remove a real source of confusion.

## 5. What this audit did not do

It does not decide Question 4.6 for other algorithms, does not prove or
refute `(SUP')`, `(PSOUND)`, `X8'`, and does not analyse the component
structure of the de Bruijn family. It does not re-prove the repaired
assignment note; it only checks how the two notes use it. It does not
check the universal statements of the two notes in Lean.

## Ledger

* **Question.** Are `r2-nnsearch-506.md` and `r2-trie-506.md` correct,
  complete and honest at exactly `epsilon = 1/20` for milestone 2, do they
  use the repaired assignment statements, and are their exact counts,
  membership claims, word-RAM claims and read-model claims valid?
* **Result.** Item 1: PASS with repairs (main theorems correct; still
  quotes the pre-repair Lemma 2.2 and barrier; Lemma 4.1 false at `L = 2`;
  mass claim needs `Ahat = A_S`, `theta_G` wording and the `(I_5)`/`(I_6)`
  qualification, `c_G = L+1 > 3`). Item 2: PASS with repairs (corrected
  statements used; the de Bruijn family is exactly in `C_506 cap R2` for
  every `L >= 400`; `425983` and `1004559` recomputed; the obstruction is
  worst-case only, and "overwhelming majority of reads" must become
  "of length-`L` words").
* **Epistemic class.** Independent audit: hand proofs plus exact finite
  computations in `verify_506_r2_nntrie_audit.py` (54151 checks). No
  Lean, no new lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  `L >= 400`; the definitions of the repaired assignment note; the
  worst-case word-RAM contract; the read model with full support.
* **Evidence.** Secs. 2-4; `verify_506_r2_nntrie_audit.py` (54151 exact
  checks); both audited verifiers (`163134` and `5646` checks, pass);
  `r2-assign-audit-506.md` at `f16eeb0b`; the repaired
  [r2-assign-506.md](r2-assign-506.md), [r2-sup5-506.md](r2-sup5-506.md)
  and [r2-sup6-506.md](r2-sup6-506.md) on `origin/optimal-noisy`.
* **Failed approaches.** Treating the no-terminal read as typical: under
  the read distribution its probability is at most
  `P(Bin(L,1/20) > D1) = 3.16 x 10^-16` at `L = 400`, so the de Bruijn
  obstruction cannot be promoted to an expected or high-probability
  statement. Treating the diameter-2 scan as a nearest-neighbour search:
  it returns the first window within the radius, which is all the
  assignment needs. Treating `R2_d2` as `R2_small`: there `c_G = L+1`,
  so the `c_G <= 3` barrier does not apply. Using the pre-repair Lemma 2.2
  radius: `D3` is the representative radius, not the all-window radius.
* **Recommended next packet.** (i) Decide Question 4.6 for the
  early-terminating trie DFS in the worst case: an `O(L)`-query structure
  on general `R2`, or a lower bound for it. (ii) Decide whether the
  no-terminal obstruction says anything for expected or high-probability
  time (it does not with the current bound; a bad read with positive
  probability is not enough). (iii) Verify `(I_5)`/`(I_6)` on `R2_d2`,
  where the mass matrix is trivial but `c_G = L+1`. (iv) Prove or refute
  Hypothesis 3.2a of the repaired assignment note.
* **Branch and commit.** `research/506-s50-nntrieaudit-20261213`, based on
  `origin/research/506-s50-trie-20261213` (`07a52d28`); this note and
  `verify_506_r2_nntrie_audit.py` are committed on the branch (signed),
  not merged.
