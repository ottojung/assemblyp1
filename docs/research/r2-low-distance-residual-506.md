# R2 low-distance residual: 3-marginal non-determination, lcm quantisation, and the `F_L` letter case (#506 milestone 2)

Status: **research note, partial result; audited (r2-low-distance-residual-audit-506.md, e999ae4): the repairs, the L = 400 pair, the lcm lemma, the 480/488 pair and the F_L theorem PASS; the sentence that the first differing pattern has size >= 4 is false (a lag-3 pair differs), the unbounded ratio is unproved, and the verifier's TV block does not enumerate C_506 (true minima 413/1125 at L = 2 and 24367/36000 at L = 3), so its C maxh^2 >= 3/2 evidence fails**, session 49, 2026-12-12, branch
`research/506-s49-r2low4-20261212`, based on `origin/optimal-noisy` at
`0921f1da`. Exactly `epsilon = 1/20` throughout; no other noise rate is
considered. No Lean formalization, no manuscript change, no milestone
completion. Milestone 2 and full `X8'` remain open. This note builds on
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) with
[r2-low-distance-final-audit-506.md](r2-low-distance-final-audit-506.md),
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md),
[r2-low-distance-506.md](r2-low-distance-506.md) with
[r2-low-distance-audit-506.md](r2-low-distance-audit-506.md),
[r2-gamma-band-506.md](r2-gamma-band-506.md) with
[r2-gamma-band-audit-506.md](r2-gamma-band-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
and [composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md), at their audited
scopes. It is itself **not independently audited**.

Short answers, in packet order:

* **(1) Repairs applied.** The six repairs of the final audit's Sec. 9 are
  applied to the two notes and the two verifiers on this branch (commit
  `e8208697`), with no new claim: the Holder display is kept at the proved
  direction `BC_s(fine) <= BC_s(coarse)`; the second pruning constant is
  displayed as `6.015`; the next verifier's second integer form is the exact
  endpoint `400^10 <= 3^5 2^371`; `alpha' >= alpha0 + 1/L`; the obstruction
  text uses the Chernoff lower tail `#C >= L/100` and labels the
  signal-to-noise figure heuristic; the final verifier uses
  `count_S != count_T` for `m = 1`, drops the `check(True)` lines and reports
  `1201` exact checks plus `2` labelled Monte Carlo sanity checks. Both
  verifiers pass.
* **(2) `(LOW-D)` residual.**
  * *Equal length, all pattern frequencies of size `<= 3` equal.* The
    marginals of size `<= 3` do **not** determine the `L`-spectrum on this
    class: an explicit pair `U,V` in `C_506 ∩ R2` at `L = 400`, `|U| = |V| =
    480`, with identical cyclic `k`-mer counts for `k = 1,2,3` and different
    `400`-window spectra is given and exactly checked (Proposition 3.2).
    Both have singleton own-length spectrum fibre (all `399`-mers at the
    `480` positions are distinct, so the de Bruijn graph is one cycle).
  * *Unequal lengths, unbounded `h_S/gcd`.* The lcm quantisation is proved
    (Lemma 4.1): a non-zero pattern-frequency difference is at least
    `1/lcm(h_S,h_T)` in absolute value. Hence the lag-pattern method gives
    `C >= lambda^{2k}/(8 lcm^2)` when the first differing pattern has size
    `k <= 3` and `L >= 400` (Corollary 4.2), which is `c_D/h_T^2` exactly when
    `h_S/gcd(h_S,h_T)` is bounded. An explicit pair with `|U| = 480`,
    `|V| = 488`, identical `k`-mer **frequencies** for `k = 1,2,3` and
    `h_S/gcd = 60` is given (Proposition 4.3): the residual is non-empty and
    the ratio is unbounded already against the fixed `V`. This does not
    refute `(LOW-D)`; no upper bound on `C` for that pair is proved.
  * *`F_L` mismatch rivals.* Lemma 5.4's `L^{-2}` loss is removed whenever
    `T` has the same letter frequencies as `F_L`: then `h_T = 2Lm` and every
    non-zero pattern-frequency difference is a non-zero integer over `h_T`,
    so the first differing lag-1 pair statistic gives
    `C(q_{F_L},q_T) >= (3/16)/h_T^2` for **every** `T in C_506` not a
    rotation of `F_L` with `F_L`'s letter frequencies (Theorem 4.5). The
    letter-mismatch case keeps Lemma 5.4's `1/(1000 L^2 h^2)`; that loss is
    not removed here (Remark 4.6).
  * *`(LOW-D-C1)` residual.* Open. The explicit `L = 400` pair is not a
    `(C1)` witness (`(C1)` is empty at `L = 400`); at `L >= 2^40` no
    enumeration is feasible. The residual case is restated exactly (Sec. 5).
* **(3) `(LOW-ML'-ALG)`.** No `O(nL)` promise-certified branch is
  constructed. The exact obstructions for the attempted constructions are in
  Sec. 6: (a) the P3 `F_L` decoder emits no certificate, and the only shared
  verifier tag available to its output (`STRUCT`) is sound by nothing;
  (b) a payload carrying P3's internal sparse counts needs a universal
  statistical soundness clause that P3's `h`-correctness on its bounded-defect
  subclass does not give; (c) exact ML over the bounded-defect class has too
  many candidates for an `O(nL)` enumeration and no proved `O(nL)` optimizer;
  (d) the `(C1)` word has a certified length only. These are failed
  constructions, not impossibility proofs. The fastest general method proved
  is enumeration ML over the capped class at
  `O(4^{Bcap} n Bcap L)` (conditional on `(LOW-D)`), and at certified `(C1)`
  length `O(4^h n h L)` (conditional on `(LOW-D-C1)`).

Sources read on `origin/optimal-noisy`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the twelve notes and audits listed above, plus
[r2-residual-band-506.md](r2-residual-band-506.md) with
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md) (`F_L`, the
`theta`-gap lemma), [middle-band4-c1-length-506.md](middle-band4-c1-length-506.md)
with [middle-band4-audit-506.md](middle-band4-audit-506.md) (`(C1)`,
`LenCert`), [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`, the
mgf Lemma 5.2), and [bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(P3, audited). Where a note and its audit disagree, the audit's corrected
statement is used, except for the Holder display where the final audit
itself records that the proved direction is `BC_s(fine) <= BC_s(coarse)`.

Companion finite verifier:
[verify_506_r2_low_distance_residual.py](verify_506_r2_low_distance_residual.py)
(standard library only; exact integer/`Fraction` arithmetic for every proof
claim; no Monte Carlo).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The final audit's six minor repairs, no new claims | **APPLIED** (Sec. 1; both verifiers pass) |
| 2 | Do size-`<=3` marginals determine the `L`-spectrum on `C_506 ∩ R2`? Explicit pair? | **NO, explicit pair** (Proposition 3.2, exact finite certificate at `L = 400`) |
| 3 | `(LOW-D)` for unequal lengths, `h_S/gcd` unbounded | **OPEN**; lcm quantisation **PROVED** (Lemma 4.1), explicit equal-3-frequency pair with `h_S/gcd = 60` (Proposition 4.3) |
| 4 | `F_L` mismatch rivals, remove Lemma 5.4's `L^{-2}` loss | **PROVED for letter-matching `T`** (Theorem 4.5, `c_D = 3/16`); letter-mismatch **OPEN** at `1/(1000 L^2 h^2)` |
| 5 | `(LOW-D-C1)` residual | **OPEN** (Sec. 5) |
| 6 | `(LOW-ML'-ALG)`: `O(nL)` certified branch for `R2_open`, P3 certificate, `(C1)` word | **NOT CONSTRUCTED**; exact obstructions Sec. 6; fastest general method `O(4^{Bcap} n Bcap L)` |
| 7 | `(LOW-D)` sufficient TV condition and finite evidence | **PROVED reduction** (Proposition 7.1); exact small-`L` check only |

## 1. Setting and imports

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` is the class of primitive circular DNA
words with `h = |S| >= L >= 2` and singleton own-length `L`-spectrum fibre;
`q_S` is the read law of one uniform-start oriented length-`L` read;
`n` reads are i.i.d.; the estimator gets neither `h` nor `B`; the target is
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`, in
worst-case word-RAM `O(nL)`.

```
R2(L)      = {S in C_506 : ceil(6L/5) <= |S| < K},  K = ceil(L sqrt(V^L)), V = 3307/3136
F_L        = A^{L-1} C G T A^{L-3} C                          (length 2L)
C(P,Q)     = sup_{0<s<1} -log BC_s(P,Q),  BC_s(P,Q) = sum_y P(y)^{1-s} Q(y)^s
TV(P,Q)    = (1/2) sum_y |P(y)-Q(y)|,     H^2(P,Q) = 1 - sum_y sqrt(P(y)Q(y))
M_k(W)     = cyclic multiset of length-k factors of W (k-mer counts)
freq_k(W)  = M_k(W)/|W|
```

Imported at their audited scopes: the Chernoff/mgf Lemma of the final note
(both mgfs `<= exp(A s^2)` with `A = (N+N^2)/8` for a `k`-position pattern
count gives `C >= Delta^2/(16A)`, from `Clust` Lemma 5.2, audited), the
per-position laws `p_s = 29/300`, `p_d = 871/900`, the `F_L` facts
(`F_L in C_506 ∩ R2` for `L >= 27`, `dmin(F_L) = 2`), `(C1)`/`LenCert`
(`L >= 2^40`, `h <= L^2`), `X5(2)` with `c_B = 1/52500`, `X5(3)`,
`X2'(c)`, and Definition P/V of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2. P3 is
the bounded-defect decoder of
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(audited): at fixed `Q`, `O_Q(nL+L)` work, error `2^-t` for truths with at
most `Q` non-background positions at `n >= C_Q h^4 t/L`.

## 2. Task 1: the final audit's repairs, as applied

The six repairs of
[r2-low-distance-final-audit-506.md](r2-low-distance-final-audit-506.md)
Sec. 9 are applied on this branch in commit `e8208697`:

1. Holder: the next note keeps `BC_s(fine) <= BC_s(coarse)` (per-group
   Holder, equivalently `C(coarse) <= C(fine)`); the audit's own reversed
   display is not restored.
2. The final note's quote of the second pruning constant now reads
   `6+8/5-log2 3 = 6.015...`; the next verifier's second integer form is the
   exact endpoint `400^10 <= 3^5 2^371` (the old
   `(20*400^2)^5 2^8 <= 2^409` is weaker).
3. Theorem 3.2 of the final note writes `alpha' >= alpha0 + 1/L`
   (equality possible), not `>`.
4. The `(LOW-ML'-ALG)` obstruction text uses the true lower-tail statement
   `#C >= L/100` w.h.p. under `F_L` (`E #C = L/60 + 14/15`), giving
   `Theta(L^2)` pairs per read, and labels the signal-to-noise figure
   `Theta(1/(L^3 h^2))` as heuristic.
5. The final verifier's `m = 1` lag check uses `count_S != count_T`
   (the disjunct `2 count_S != count_T` was too weak), the three
   `check(True)` lines are removed, and the closing line reports `1201`
   exact checks plus `2` labelled Monte Carlo sanity checks.
6. The next note's header says the final note proves `(LOW-D-FL)` for all
   block alternatives (`m = 1` included).

Both `python3 docs/research/verify_506_r2_low_distance_final.py` and
`python3 docs/research/verify_506_r2_low_distance_next.py` pass. No
constant, home class or conclusion of any branch is changed.

## 3. Equal-length pairs agreeing on all pattern frequencies of size `<= 3`

**Proposition 3.2 (marginals of size `<= 3` do not determine the spectrum;
proved by an exact finite certificate).** There exist `L = 400` and words
`U,V in C_506 ∩ R2` with `|U| = |V| = 480`, `V` not a rotation of `U`,
`M_k(U) = M_k(V)` for `k = 1,2,3`, and `M_400(U) != M_400(V)`.

*Construction.* Let `X = AACACCAC`, `Y = AACCACAC` and let `R` be the
`472`-letter word

```
CAGATTTTCATATTATGCAGAAAATCTACTTCGCCTGATACGAGTCGGTTATCTTCGGATACTGTATAGTCCCACCTGGTGATCCTATGCTTGTGAGTACCCAGAAAATAGCGACGGACCGCGGTGTTAAGTGTCGAGCTACATCACTTCTCATGTAGCCAGAAGGCTGCAACTCATCGACTCTATGTAGTGACCGCGTCGATGTCAAACCCCGGGGGGAGCTCAGATATCCGATACAGGGATGAAGAAATAACCTCATCCCATTGGTGACGAAAGGTTGTAAGTAGCTGGCCGCCGAGATAGCTGAGCGGCGAACCACTAGAAAAGGTTCAGACCCCGGAGCCCAGCCGTCACGATTGTTATGCGTATAAGCCCGGTTCACTACGTCCGTTCTGGCAAGCCGGGGCTAATCCGTCATTGTCAAGAGACATCTTTCGTCTCATTAGGCTACTAACGCCGCCGGGTCGTTACT
```

and set `U = X R`, `V = Y R`.

*Why `M_k(U) = M_k(V)` for `k <= 3`.* `X` and `Y` are cyclic `3`-abelian
equivalent (both have the same cyclic `3`-mer multiset; checked exactly),
and they share their first two and last two letters. Hence the cyclic
`3`-mer multiset of `X R` equals that of `Y R`: the internal `3`-mers of `R`
and of `X`,`Y` agree by the cyclic equivalence, and every `3`-mer crossing a
junction involves only the shared boundary `2`-mers and the adjacent letter
of `R`, which is the same on both sides. `1`- and `2`-mers are marginals of
the `3`-mers.

*Why both are in `C_506`.* All `480` cyclic `(L-1)`-mers `= 399`-mers of
`U` are distinct (and likewise for `V`), checked exactly. Then the directed
multigraph on these `(L-1)`-mers with edges the `L`-windows has in-degree
`=` out-degree `1` at every vertex and is connected (the word itself is a
cycle through all of them), so it has exactly one Eulerian circuit up to
rotation: the `L`-spectrum fibre is a singleton. A word with a period would
repeat a `(L-1)`-mer, so both are primitive. `R2` membership: `480 =
ceil(6·400/5)` and `480^2·3136^{400} < 400^2·3307^{400}` (exact integers),
so both are far below `K`.

*Why the spectra differ.* If `M_400(U) = M_400(V)` then the singleton fibre
applied to both gives `V` a rotation of `U`, which it is not (their first
`8`-letter segments differ and the canonical forms differ). Directly, the
window multisets are different, checked exactly.

*Why the read laws differ.* The channel `K` is invertible
(`K = lambda I + (1-lambda)Pi` has eigenvalues `1, lambda != 0`, so
`K^{tensor L}` is invertible). If `q_U = q_V` then the uniform window laws
`p_U = p_V`, i.e. `M_400(U) = M_400(V)`, a contradiction.

**Remark 3.3.** The pair answers the marginal question negatively; it does
**not** refute `(LOW-D)`. The exhaustive small-`L` computation in the
verifier's block E gives `min TV·max(h_S,h_T) = 413/225` at `L = 2` and
`24241/13500` at `L = 3`; by Proposition 7.1 below this yields
`C·max(h_S,h_T)^2 >= 3/2` for every pair in those ranges. This is finite
evidence only, not a proof for `L >= 400`.

## 4. The lcm quantisation, unequal lengths, and `F_L`

### 4.1 Quantisation

**Lemma 4.1 (lcm quantisation; proved here).** Let `W,W'` be circular words
of lengths `h_S,h_T`, and for a pattern `P` of size `k` let `c_W(P)` be
its cyclic count. If `c_W(P)/h_S != c_{W'}(P)/h_T` then

```
|c_W(P)/h_S - c_{W'}(P)/h_T| = |c_W(P) h_T - c_{W'}(P) h_S| / (h_S h_T)
                            >= gcd(h_S,h_T)/(h_S h_T) = 1/lcm(h_S,h_T).
```

*Proof.* The numerator is a non-zero integer. Both `h_S` and `h_T` are
multiples of `g = gcd(h_S,h_T)`, so the numerator is a multiple of `g`,
hence at least `g` in absolute value. `[]`

(For one fixed pattern of size `k` this is the quantisation; the same holds
componentwise for the whole frequency vector.)

**Corollary 4.2 (pattern-method constant at the lcm).** Suppose `S,T in
C_506`, `L >= 400`, and the smallest pattern size at which a frequency
differs is `k <= 3`: some pattern `P` of size `k` has
`c_S(P)/h_S != c_T(P)/h_T` and all frequencies of size `< k` agree.
Then the `k`-position pattern statistic of Sec. 4.3 has

```
C(q_S,q_T) >= (1 - (k-1)/L)^2 · lambda^{2k}/(4 lcm(h_S,h_T)^2)
            >= lambda^{2k}/(8 lcm(h_S,h_T)^2)                       (L >= 400).
```

*Proof.* For the pattern statistic, the subset expansion of the mean has
terms for every `J ⊆ [k]`. The `|J| < k` terms involve only pattern
frequencies of size `|J| < k`, which agree, so they cancel. The `J = [k]`
term is `(L-k+1) lambda^k (c_S(P)/h_S - c_T(P)/h_T)`. Hence
`Delta >= (L-k+1) lambda^k / lcm` by Lemma 4.1. The mgf bound is
`A <= N^2/4` with `N = L - d_{k-1} <= L`; the Chernoff Lemma gives
`C >= Delta^2/(16A) >= (L-k+1)^2 lambda^{2k}/(4 L^2 lcm^2)`. `[]`

Consequences (all proved):
* equal lengths `h_S = h_T = h`: `lcm = h`, so `C >= c_k/h^2`;
* `h_S | h_T`: `lcm = h_T`, so `C >= c_k/h_T^2` (the `F_L` case `h_S = 2L`);
* `h_S/gcd(h_S,h_T) <= Q`: `lcm <= Q h_T`, so `C >= c_k/(Q^2 h_T^2)`;
* in general the method gives `c_k/lcm^2 = c_k/(h_T^2 (h_S/gcd)^2)`, which
  loses the factor `(h_S/gcd)^2` against `(LOW-D)`.

### 4.2 An explicit unequal-length pair with equal `<=3` frequencies

**Proposition 4.3 (the lcm residual is non-empty with unbounded ratio;
exact finite certificate).** Let `L = 400` and let `W = AACACCAC`
(`|W| = 8`). Let `U` be an Eulerian circuit of `60` copies of the cyclic
`3`-mer multigraph of `W` and `V` one of `61` copies, chosen so that all
`399`-mers are distinct; explicit `U` (`|U| = 480`) and `V` (`|V| = 488`)
are in the verifier. Then `U,V in C_506 ∩ R2`, `V` is not a rotation of
`U`,

```
freq_k(U) = freq_k(V)   for k = 1,2,3,
gcd(480,488) = 8,   |U|/gcd = 60,   |V|/gcd = 61,
lcm(480,488) = 29280.
```

*Proof.* Both words traverse the same cyclic `3`-mer graph with edge
multiplicities `60` resp. `61`, so their `3`-mer counts are `60 c` and
`61 c` for the same vector `c` with `sum c = 8`; dividing by `60·8 = 480`
resp. `61·8 = 488` gives the same frequencies. `1`- and `2`-mers are
marginals. All `399`-mers distinct gives singleton fibre exactly as in
Proposition 3.2, and primitivity follows. The `R2` bounds are
`480,488 >= 480` and `488^2·3136^{400} < 400^2·3307^{400}`. The two words
are not rotations (different lengths). `[]`

The first possibly differing pattern size is at least `4`, so Corollary 4.2
does not apply at size `<=3`; for size `4` it would give
`lambda^8/(4 lcm^2) ~ 1.7·10^{-10}` against `1/h_T^2 ~ 4.2·10^{-6}`. This is
exactly the lcm loss; whether `(LOW-D)` itself holds for this pair is
**open**, and no upper bound on `C(q_U,q_V)` is proved.

### 4.3 `F_L` mismatch rivals: the letter-matching case

**Theorem 4.5 (proved here, conditional on the audited mgf/Chernoff Lemma
and on Theorem 4.4 of the final note).** Let `L >= 400`, `T in C_506`,
`h = |T|`, `T` not a rotation of `F_L`, and suppose `T` has the same letter
frequencies as `F_L`. Then

```
C(q_{F_L}, q_T) >= (3/16)/h^2.
```

*Proof.* `F_L` has letter counts `(2L-4,2,1,1)` for `(A,C,G,T)`, so
`freq_A(F_L) = 1 - 2/L` and equality of all letter frequencies forces
`h = 2Lm` with `m = h/(2L)` (the `G` frequency is `1/(2L)`, hence
`m = h/(2L)`).

*Case 1: lag-1 frequencies agree.* Then Lemma 5.5 of the final note
classifies `T` as a block alternative `m` blocks `CGT A^{a_i} C A^{b_i}`,
and Theorem 4.4 of the final note gives
`C >= (3/16)/h_T^2`.

*Case 2: some lag-1 pair frequency differs.* Let `(u,v)` be a cyclic
adjacent pair with differing frequency and take the pattern statistic
counting `(u,v)` at offsets `(0,1)`. Letters agree, so the `|J| <= 1`
terms of the mean expansion cancel. With `c_F,c_T` the cyclic counts,
`h = 2Lm`, so the frequency difference is `|m c_F - c_T|/h >= 1/h`.
Hence, with `N = L-1`,

```
Delta = N lambda^2 |freq difference| >= N lambda^2/h,
A <= N^2/4   (mgf Lemma, N positions),
C >= Delta^2/(16A) >= lambda^4/(4h^2) >= (3/16)/h^2,
```

since `lambda^4/4 = 9604/50625` and `9604·16 = 153664 >= 151875 =
3·50625`. `[]`

(If the first difference were at a trinucleotide, then in particular all
pair frequencies agree, so Case 1 already applies; no third case is
needed.)

**Remark 4.6 (what remains for `F_L`).** If `T`'s letter frequencies differ
from `F_L`'s, the quantisation is only `1/(2Lh)` and the pattern method
gives Lemma 5.4's `C >= 1/(1000 L^2 h^2)`; this is the honest remaining
`F_L` mismatch gap. For `T` with at most `Q` non-`A` letters the range of
the conditional mean under `T` is at most `Q' = max(Q,4)`, not `L`, so the
same computation gives `C >= 1/(100(Q'^2+L) h^2)`; still short of `1/h^2`
by the factor `L`. Neither bound is a lower bound against other
statistics.

## 5. `(LOW-D-C1)` residual

`(LOW-D-C1)` is the same-length statement: for `(C1)` truths `S` of length
`h` (`L >= 2^40`, `6L/5 <= h <= L^2`) and `T in C_506` of length `h` not a
rotation, `C(q_S,q_T) >= c_D/h^2`. Since the lengths are equal, Corollary
4.2 gives `lambda^{2k}/(8h^2)` at the first differing pattern size `k`.
Theorem 5.2 of the final note records `k <= 3` with constants
`1/5, 3/16, 1/7`. The residual case is exactly: all pattern frequencies of
size `<= 3` agree. Nothing here decides it.

Two honest remarks. (i) The explicit pair of Proposition 3.2 is at
`L = 400`, where `(C1)` is empty (`24a > L`, audited arithmetic), so it is
not a `(C1)` witness. (ii) At `L >= 2^40` no enumeration of words is
feasible; the residual would need a structural argument for `(C1)` truths,
or an explicit pair constructed with a proof (not a search) that it is
`(C1)`. Neither is supplied. The residual is therefore **open**, with no
counterexample and no proof.

## 6. Task 3: `(LOW-ML'-ALG)` on `R2_open`

Recall Definition P/V of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2 and
the shared verifier of
[shared-verify-composition-506.md](shared-verify-composition-506.md)
Sec. 2: `VERIFY_u` is a fixed deterministic predicate with the structural
core `c = spectrum(g)` (tag `STRUCT`), plus per-branch tags. A branch is
promise-certified only with `(P-complete)` on its full home class and
`(P-sound)` for **every** truth `|S| <= B`.

### 6.1 What exists unconditionally

* P3 ([bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md),
  audited) is an `O_Q(nL+L)` decoder for truths with at most `Q`
  non-background positions, at `n >= C_Q h^4 t/L`; `F_L` has exactly `4`
  non-`A` positions, so `Q = 4` applies. It returns a word, not a pair
  `(g,C)`.
* `LenCert`
  ([middle-band4-c1-length-506.md](middle-band4-c1-length-506.md), audited)
  certifies the length of a `(C1)` truth in `O(nL)` at `65536 B^4 t/L`
  reads. It does not recover the word.
* Enumeration ML over `C_506(Bcap)` computes an ML word exactly in
  `O(4^{Bcap} n Bcap L)` (Sec. 6.3).

### 6.2 The attempted `O(nL)` branches, with exact failure points

*(a) Give P3 a shared-verifier certificate.* The natural certificate for
P3's output `g` is `(STRUCT, g, spectrum(g))`, which `VERIFY_u` accepts in
`O(nL)` (the core is `O(|g|L) <= O(nL)` under the envelope). But `STRUCT`
carries **no soundness**: it accepts every spectrum-consistent `(g,c)`,
including wrong `g`. `(P-sound)` would have to come from the branch, and P3
proves nothing for truths outside the bounded-defect subclass: its checks
(non-negative counts, total `H`, Euler spelling, rational denominator test)
are passed by data from other truths only with some probability, and no
argument bounds the probability that a wrong `g` passes them. P3's
`h`-correctness on its subclass is not `(P-sound)` for all truths.
Certificate attempt fails at `(P-sound)`.

*(b) Carry P3's internal sparse counts as payload.* The payload would be
the normalized pattern support with estimated masses, the exact denominator
`H`, and the integer window counts `e(F)`. The tag check can verify them
internally (`O(L)` patterns, `O(nL)` in total) and the core checks
`spectrum(g) = c`. This is a valid Definition-V verifier (it is `O(nL)`
and deterministic), but again `(P-sound)` needs: for every truth `S` and
every wrong accepted `g`, the probability that the estimates pass is
`<= 2^-u`. That is a universal separation statement between `q_S` and
`q_g` for all pairs, i.e. exactly a `(LOW-D)`-type bound (with a
candidate-only/composite quantifier), and the existing estimates only
prove the checks pass under the bounded-defect promise. Certificate
attempt fails at `(P-sound)`; no gap in the finite-time part.

*(c) Exact ML over the bounded-defect class.* For `Q = 4` and a cap
`Bcap` with `Bcap^4 u <= nL/G`, the class `C_bd` of words with `<= Q`
non-background positions has
`sum_{h<=Bcap} h^Q 3^Q = Theta(Bcap^{Q+1}) = Theta((nL)^{(Q+1)/4})`
members, already `(nL)^{5/4}` for `Q = 4`, exceeding `nL` before any
likelihood evaluation. P3 avoids this by estimating sparse statistics, not
by exact ML; no `O(nL)` optimizer over `C_bd` is known. Enumeration attempt
fails at the candidate count.

*(d) `(C1)` word.* `LenCert` gives `h`; ML over length-`h` words is
`O(4^h n h L)` with `h <= L^2`, and no competitive word decoder for the
low-separation `(C1)` family is known at any runtime. Fails at the word
decoder, not at time.

These are failed constructions, not impossibility proofs; in particular
(a)-(b) leave open whether some other `O(nL)` certificate for P3's output
exists.

### 6.3 The fastest general methods proved

| Home / scope | Method | Sample scale | Exact worst-case work | Status |
|---|---|---|---|---|
| General `R2_open`, `L >= 400` | Enumeration ML over `C_506(Bcap_G)`, trivial verifier | `C N*` | `O(4^{Bcap} n Bcap L)` | `(P-complete)+(P-sound)` conditional on `(LOW-D)` |
| `F_L` | P3 bounded-defect decoder, `Q = 4` | `C_4 h^4 t/L` | `O_Q(nL+L)` | decoder only; no certificate |
| `(C1)` at certified `h` | Enumeration ML over length-`h` words | competitive | `O(4^h n h L)`, `h <= L^2` | conditional on `(LOW-D-C1)` |
| All truths | Dense-split P1 | exponential in `L` | `O(nL+L)` | not competitive, no certificate |

The enumeration cost is `(4/3)4^{Bcap}` words times `O(n h L)` each
(`q_T(Y)` is an `h`-window sum of length-`L` products), i.e.
`O(4^{Bcap} n Bcap L)`; at the promise scale `Bcap = Theta(B)` this is
exponential in `B`. The `(C1)` row is `O(4^h n h L)` at `h <= L^2`. The
`(LOW-ML'-ALG)` branch itself remains **open**, neither proved nor
refuted.

## 7. A sufficient TV condition for `(LOW-D)`

**Proposition 7.1 (proved here).** For probability laws `P,Q` on a finite
set,

```
C(P,Q) >= TV(P,Q)^2/2.
```

Consequently, if for all `L >= 400` and all `S,T in C_506` with `T` not a
rotation of `S` one had `TV(q_S,q_T) >= c/h_T` with `h_T = |T|`, then
`(LOW-D)` would hold with `c_D = c^2/2`.

*Proof.* `C >= -log BC_{1/2}` (the sup is over `s`, take `s = 1/2`), and
`BC_{1/2} = 1 - H^2`. Hence `C >= -log(1-H^2) >= H^2`. Cauchy-Schwarz:
`2 TV = sum |p-q| = sum |sqrt p - sqrt q|(sqrt p + sqrt q)
<= sqrt(2H^2) · sqrt(2 + 2 sum sqrt{pq}) <= sqrt(2H^2)·2`, so
`TV^2 <= 2H^2`, i.e. `H^2 >= TV^2/2`. `[]`

The hypothesis `TV >= c/h` is **not proved**; it is a clean sufficient
target. Finite evidence (exact `Fraction` arithmetic, all rotation classes
of `C_506` words of length at most `6` at `L = 2` and at most `5` at
`L = 3`, verifier block E): at `L = 2` the minimum of
`TV(q_S,q_T)·max(h_S,h_T)` over distinct classes is `413/225 = 1.8355...`,
and at `L = 3` it is `24241/13500 = 1.7956...`. This is a finite
computation, not evidence for all `L` and not a proof of the hypothesis.

## 8. Finite verifier

`python3 docs/research/verify_506_r2_low_distance_residual.py` (standard
library only; exact `int`/`Fraction` arithmetic; no Monte Carlo) checks:

* **A** `F_L` constants: `lambda^4/4 >= 3/16` exactly, and the pattern-mgf
  algebra `A <= N^2/4`;
* **B** the equal-length witness of Proposition 3.2: lengths, shared
  boundary `2`-mers, `M_k` equality for `k = 1,2,3`, `M_400` inequality,
  primitivity, distinctness of all `399`-mers, the unique-Euler-circuit
  check, and `R2` membership by exact integer powers;
* **C** the unequal-length witness of Proposition 4.3: `3`-mer frequency
  equality, `M_1,M_2` equality, distinct `399`-mers, primitivity, `gcd`,
  `h_S/gcd = 60`, `lcm`, `R2` membership, and the Lemma 4.1 lower bound
  `1/29280` for every non-zero `k`-mer frequency difference at `k = 4,5,6`;
* **D** lcm quantisation instances
  (`|c/h_S - c'/h_T| >= gcd/(h_S h_T) = 1/lcm`) and the Corollary 4.2
  constant arithmetic;
* **E** the TV reduction constants (`lambda` powers, Cauchy-Schwarz
  inequality on sample vectors) and the exact exhaustive small-`L` minimum
  of `TV·max(h_S,h_T)` at `L = 2,3`;
* **F** enumeration arithmetic
  (`sum_{h<=Bcap}4^h <= (4/3)4^{Bcap}`, `4^{Bcap}` sample bounds) and the
  bounded-defect candidate-count inequality `(nL)^{(Q+1)/4} > nL` for
  `Q = 4`, `nL` large.

Finite checks are evidence for the finite instances and endpoint
inequalities; universal statements (`L >= 400`, all `S,T`) are the
arguments in the text.

## 9. What remains (honest list)

1. `(LOW-D)` in general: no proof and no counterexample. This note adds
   explicit pairs showing the `<=3`-marginal and lcm residual cases are
   non-empty, and removes the `L^{-2}` loss for letter-matching `F_L`
   rivals.
2. `F_L` against `T` with different letter frequencies: only
   `1/(1000L^2h^2)` (Lemma 5.4), or `1/(100(Q'^2+L)h^2)` with
   `Q' = max(Q,4)` for `T` with at most `Q` non-`A` letters; the `1/h^2`
   target is open there.
3. `(LOW-D-C1)` residual (all `<=3` frequencies equal, `(C1)` truth).
4. The TV route hypothesis `TV >= c/h` (Proposition 7.1 only transfers it).
5. `(LOW-ML'-ALG)`: an `O(nL)` certificate for the P3 `F_L` decoder with
   `(P-sound)` over all truths, or an impossibility result; any competitive
   `(C1)`-word decoder.
6. The finite windows of the tier branch and full `X8'`/milestone 2 (as in
   the final note).

Failed approaches recorded here, not evidence: a 3-marginal argument for
`(LOW-D)` (refuted by Proposition 3.2); an lcm-free frequency comparison
(the denominator `h_S h_T` is intrinsic to two-word comparison); an
`O(nL)` exact-ML over the bounded-defect class (candidate count
`(nL)^{5/4}`); `STRUCT` as a sound certificate for P3 (unsound by
definition); a `(C1)` witness at `L = 400` (`(C1)` is empty there).

## Ledger

* **Question.** (1) Apply the final audit's minor repairs. (2) The `(LOW-D)`
  residual: equal-length pairs agreeing on all `<=3` pattern frequencies
  (do they determine the spectrum?), unequal lengths with unbounded
  `h_S/gcd` (lcm quantisation), `F_L` mismatch rivals (remove Lemma 5.4's
  `L^{-2}` loss), and the `(LOW-D-C1)` residual. (3) `(LOW-ML'-ALG)`: an
  `O(nL)` promise-certified branch for `R2_open` fitting the shared
  `VERIFY_u`, starting from the P3 `F_L` decoder and the `(C1)` word, or
  exact failure reasons and the fastest proved general method.
* **Result.** (1) Done (commit `e8208697`; both verifiers pass).
  (2) Size-`<=3` marginals do **not** determine the `400`-spectrum: explicit
  `U,V in C_506 ∩ R2` at `L = 400`, `h = 480`, with equal `k`-mer counts for
  `k <= 3` and different spectra (Prop. 3.2). lcm quantisation proved
  (Lemma 4.1); explicit unequal-length pair (`480`,`488`) with equal `<=3`
  frequencies and `h_S/gcd = 60` (Prop. 4.3); `(LOW-D)` there open.
  `F_L` letter-matching rivals: `C >= (3/16)/h^2` (Thm 4.5), removing the
  `L^{-2}` loss in that case; letter mismatch open. `(LOW-D-C1)` residual
  open. (3) No `O(nL)` certified branch constructed; exact obstructions
  (Sec. 6.2); fastest general method `O(4^{Bcap} n Bcap L)` (conditional on
  `(LOW-D)`), `(C1)` at `O(4^h n h L)` (conditional on `(LOW-D-C1)`).
* **Epistemic class.** Proved analytic results (Lemma 4.1, Cor. 4.2,
  Thm 4.5, Prop. 7.1) conditional on audited imports at their scopes;
  exact finite certificates (Props. 3.2, 4.3) and finite computations
  (TV minima, small-`L` analogues) that are evidence only; explicit open
  statements. No Lean, no general lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; Definition P/V
  (audited); the audited mgf/Chernoff Lemma and `F_L` facts; `X5(2)`,
  `X5(3)`, `X2'(c)`; `LenCert` at `L >= 2^40`; P3 at fixed `Q` (source fact).
* **Evidence.** The proofs and constructions of Secs. 3-7;
  `verify_506_r2_low_distance_residual.py`; the repaired
  `verify_506_r2_low_distance_final.py` and
  `verify_506_r2_low_distance_next.py`; the audited notes cited above.
* **Failed approaches.** As listed at the end of Sec. 9.
* **Recommended next packet.** (i) Independent audit of Secs. 3-4,
  especially the singleton-fibre implication and Theorem 4.5's case split.
  (ii) The `F_L` letter-mismatch case: a statistic whose quantisation is
  `1/h` for arbitrary letter counts, or a counterexample rival. (iii) The
  TV hypothesis `TV >= c/h` (Prop. 7.1), or a counterexample pair with
  `TV h -> 0`. (iv) `(LOW-D-C1)` residual via a `(C1)`-specific structural
  argument. (v) `(LOW-ML'-ALG)`: a `(P-sound)` certificate for P3's output,
  or a hardness result.
* **Branch and commit.** `research/506-s49-r2low4-20261212`, based on
  `origin/optimal-noisy` at `0921f1da`; the repairs are commit `e8208697`,
  this note and its verifier are committed on the branch (signed commits).
  Not merged.
