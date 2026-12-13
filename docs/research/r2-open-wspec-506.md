# `X8'` at `L >= 400`: scale-free spectrum recovery and the shared `(P-sound)` certificate (#506 milestone 2)

Status: **research note, partial result; independently audited at
`4967171e` (the audit note `r2-open-wspec-audit-506.md` on
`research/506-s49-r2wsaudit-20261212`) and
repaired after that audit; the open verdicts `(SUP)` and `(PSOUND)` are
unchanged; the repair independently re-audited in
`r2-open-wspec-reaudit-506.md` (`589036d`): Lemma 4.1 re-derives exactly
(per-window `B^3/L`, coverage `B^3`), downstream uses hold, and the
Lemma 4.3 / `h = 2L` / (W3) / Lemma 3.2 repairs pass, with two notes to
read alongside this note: `Bcap = O(B)` holds only at the sample size
`n = O(B^4 t/L)` used for `N_A`, and the guard construction's range
`8 <= b < (L-2)/2` first admits `b` at `L = 19`.** Session 49, 2026-12-12, branch
`research/506-s49-r2wsfix-20261212`, based on
`research/506-s49-r2wspec-20261212` (itself based on `origin/optimal-noisy`
at `75298f68`). Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **`X8'` and milestone 2 remain
open.** This note also carries the merge-time repair requested by the `W*`
list audit: the R1-R4 residuals are folded into the bodies of
[r2-open-wstar-506.md](r2-open-wstar-506.md) and
[r2-open-wlist-506.md](r2-open-wlist-506.md) (Sec. 2).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check: [`verify_506_r2_open_wspec.py`](verify_506_r2_open_wspec.py)
(standard library only; exact integers and `Fraction`s, no floating point in
any decision, no randomness). It checks the finite claims of Secs. 3-5; it does
not check any analytical proof.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 0 | Fold R1-R4 and the wording repair into the two note bodies | **DONE** (Sec. 2): `r2-open-wstar-506.md` body (Sec. 5.1 comparable reduced lengths, Prop. 6.1 on rotation classes, Block G full `l1 = 8/lcm`, Remark 4.1 non-rotation) and `r2-open-wlist-506.md` (underlying window of `Omega(B^3/L)` reads; stale premise and status). The `W*` verifier still passes its 2138 checks and the list verifier its 165. |
| 1 | (a)+(b): `O(nL)` exact `L`-spectrum of the truth from reads at `n >= C N*`, `h` unknown | **NOT CONSTRUCTED (OPEN).** `(SUP)` as stated is false (its `poly(L)` size clause cannot coexist with `A subseteq Ahat` on `R2_open`: [r2-sup-algorithm-506.md](r2-sup-algorithm-506.md), independently audited), and the weaker `(SUP')` is open. Proved here: the spectrum of a primitive truth is primitive (Lemma 3.1); the minimal-multiple scale-free rule recovers `h` and `m` from counts within `n/(2hB)` (Lemma 3.3); both `k`-mer front ends have exact `h`-dependent bias, exact only at `h = L` (Lemma 3.2). The missing step is exactly support recovery under `(SUP')` (Sec. 3.5). |
| 2 | (c): a certificate for the word accepted by `VERIFY_u` with full `(P-sound)` over all of `C_506` | **NOT CONSTRUCTED (OPEN).** Tag 0 (`STRUCT`) has no soundness of its own; spectrum-only gates cannot separate (Prop. 5.2, after the anchor refutation); the anchor witness `S = A^9 C^392` and the `h = 2L` witnesses are tested explicitly (Sec. 5.4). The exact missing step is an `O(nL)` `B`-scaled support separation (Sec. 5.5). |
| 3 | State `X8'` as promise-certified and update the composition | **NOT APPLICABLE** (items 1-2 are not proved). Composition unchanged: `U_aud''' = U_aud''` of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md) Theorem 5.2, `C = 2^4149` (Sec. 6). |

Nothing open is called proved. A failed construction is not an impossibility
proof, and no general lower bound is claimed anywhere below.

## 1. Setting, definitions and imports

### 1.1 Benchmark and the target

As in [composition3-promise-506.md](composition3-promise-506.md) Secs. 0-1:
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` is the class of primitive circular DNA
words `S` with `h = |S| >= L >= 2` and singleton own-length `L`-spectrum
fibre; a read is a uniform-start oriented length-`L` window passed through `K`
coordinatewise; `q_S(y) = (1/h) sum_x prod_i K(S_{x+i}, y_i)`; `n` reads are
iid; the estimator receives `n, L, delta` and the reads, never `h` or `B`.
`N*(B,L,delta)` is the minimax requirement whose comparator knows `B` but not
`h` (composition3 Sec. 1.2). The regimes are `R0 = {h = L}`,
`R1 = {L < h < 6L/5}`, `R2 = {6L/5 <= h < K}`,
`R3 = {K <= h < K4}`, `R4 = {h >= K4}`, with
`K = ceil(L sqrt(V^L))`, `V = 3307/3136`, `D = 4^L`, `K4 = max(64K,
ceil((D K L)^{1/4}))`. `X8'` is the promise-certified middle-band branch with
home class `H_8 = R2`.

Definitions P and V, the shared `VERIFY_u`, and the tags `0`-`11` are those of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2,
[shared-verify-composition-506.md](shared-verify-composition-506.md) Sec. 2,
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) (tag 10) and
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11). In
particular `VERIFY_u` is fixed, deterministic and worst-case `O(nL)` on every
input, and **no soundness is assumed of it**: acceptance does not imply that
`g` is a rotation of the truth (Definition V).

### 1.2 What is already known

* **Existing `X8'` coverage.** `B*` (tag 2) is promise-certified on
  `W_band = {S in C_506 : L >= 400, 6L/5 <= |S| < K, WinSep(2/5-1/L)}` with
  `c_8 = 215040000` ([r2-length-composite-506.md](r2-length-composite-506.md)
  Thm. 7.1, audited; transferred in
  [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
  Sec. 2). `B_gamma3` (tag 5) covers `H_gamma3`. The residual is
  `R2_open = R2 \ H_gamma3` (the low-`dmin` band), which contains `F_L`
  (`dmin = 2`) and `h = 2L` truths; `h = L+1` truths are covered only by the
  `(P-sound)` quantifier (they are not in `R2`).
* **The exact-spectrum singleton.** [r2-open-wlist-506.md](r2-open-wlist-506.md)
  Lemma 5.1 (proved, audited): if the exact `L`-spectrum `M_S` of a truth is
  known, then `h = |M_S|`, the rotation class is unique in `C_506`, and
  Hierholzer reconstruction is `O(h)` word-RAM. This reduces `X8'` to
  obtaining `M_S` from the reads.
* **The list conjectures.** [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
  Sec. 5 defines `(LOW-D)` (`C(q_S,q_T) >= c_D/h^2` for all non-rotation
  `S,T in C_506`, `h = |T|`), proves `(LOW-D) => (LOW-ML'-STAT)` (ML over
  `C_506(Bcap_G)` recovers the truth w.p. `1-2^-u` at `n >= C N*` on `R2`
  truths), and leaves `(LOW-D)` and `(LOW-ML'-ALG)` (an `O(nL)` ML algorithm or
  certificate verifier) open. `(LOW-D)` is the `W*`-type separation question;
  the `W*` note pins it only on slices (Sec. 2 there).
* **The variance obstruction.** [r2-open-wstar-506.md](r2-open-wstar-506.md)
  Lemma 3.1 (proved): `Var_X(N_a(X)) = L f(1-f) + 2 sum_{d=1}^{L-1}
  (L-d)(p_d(a,a)-f^2)`, which is `Theta(L^2)` for clustered truths while
  `L <= h/2` (more generally while `h/L` stays away from 1). This is the
  obstruction to the insertion-rival matching upper bound.

### 1.3 Elementary facts reused

`C(P,Q) <= KL(P||Q) <= chi2(P||Q)`; the two-point bound
`N*(B,L,delta) >= c t / C(S,T)` for `delta <= 1/8` with `c = ln 2/6` (used in
the `W*` note Remark 4.1); `X5(2)` `N*(B,L,2^-u) >= c_B B^4 u/L` with
`c_B = 1/52500` for `B > L`, `X5(3)` `N*(L,L,2^-u) >= 10^-8 L(u+ln L)`, and
`X2'(c)` `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)` (all audited in
composition3 `X5`/`X2'`). For `B > L` and `B >= h`, `n >= C N*` gives
`n >= C c_B B^4 t/L >= C c_B B^3 h t/L`, hence the per-window count
`n m_w/h >= n/h >= C c_B t B^3/L` (sharper: `n/h >= C c_B t B^3 B/(L h)`) and
the coverage `nL/h >= C c_B B^3 t`. At `B = L` the yardstick is `X5(3)`,
`n >= C c_= L(t + ln L)`.

## 2. Task 0: the folded repairs

The independent re-audit of the `W*` note recorded three residual items
([r2-open-wstar-reaudit-506.md](r2-open-wstar-reaudit-506.md) Secs. 4-6), and
the independent audit of the list note recorded one wording repair
([r2-open-wlist-audit-506.md](r2-open-wlist-audit-506.md) Sec. 4). They are now
in the bodies:

1. **R1 (comparable, not bounded, reduced lengths).**
   `r2-open-wstar-506.md` Sec. 5.1 now derives
   `(2lambda^4/lcm^2)/(g^2/H^4) = 2lambda^4 (max(a,b)/min(a,b))^2` with
   `a = h_S/g`, `b = h_T/g`, `H = g max(a,b)`, `lcm = g a b`. An lcm-scale
   pair needs `max(a,b)/min(a,b) = O(1)`; `F_L` is the case `a = 1`, where
   comparable is bounded. The two-block family (`a = L`, `b = 2L-1`) is the
   witness that "bounded" is too strong.
2. **R2 (rotation quotient).** Proposition 6.1 is now stated on rotation
   classes, with the union bound over the at most `2^{c'u}-1` non-truth
   classes; the equal-length lcm step cites closure Corollary 3.2, which is
   stated for `T` not a rotation of `S`.
3. **R3 (Block G label).** The label is the full letter `l1 = 8/lcm`, split
   `4/lcm` for `A` and `4/lcm` for `C+G+T`. The exact check was correct; only
   the label understated it. `verify_506_r2_open_wstar.py` Block G now checks
   all four letter differences and both splits (same `check()` count, 2138).
4. **R4 (non-rotation Remark 4.1).** "Every pair of length-`L` truths" is now
   "every non-rotation pair"; a rotation pair has `C = 0` and the two-point
   bound is vacuous.
5. **Wording repair (list note).** "Every true window is observed
   `Omega(B^3)` times" now reads "is the underlying window of
   `Omega(B^3/L)` reads" in the short answer and Sec. 5.2. The audit at
   `4967171e` corrected the exponent: `Omega(B^3)` is the coverage `nL/h`
   of a position, while the underlying-window count is `Omega(B^3/L)`
   (Sec. 4.1 below). The exact-window multiplicity is
   what noise correction would have to recover; the underlying-window count
   is what the sample size gives. The stale premise that the
   `W*` note is not on `origin/optimal-noisy`, and the stale "not
   independently audited", are updated.

No statement of either note was strengthened by these edits.

## 3. Scale-free recovery of the multiplicity vector

Throughout this section `S in C_506`, `h = |S|`, the distinct length-`L`
windows of `S` form a finite set `A`, and `m_w` is the multiplicity of
`w in A` in the `L`-spectrum, so `m_w >= 1`, `sum_w m_w = h`, and
`|A| <= h`. Write `theta_w = m_w/h`.

### 3.1 The spectrum of a primitive truth is primitive

**Lemma 3.1 (proved here).** For `S in C_506`, `gcd{m_w : w in A} = 1`.

*Proof.* Suppose `m = c m'` with an integer `c >= 2` and `m'` nonnegative,
not all zero. Flow conservation for `m` (each window's suffix vertex has equal
in- and out-multiplicity) is preserved by dividing by `c`, and the support of
`m'` equals that of `m`, which is connected because `S` is one circular word.
Hence the directed multigraph of `m'` is balanced and connected, so it has an
Eulerian circuit `S'`, a word of length `h/c`. The `L`-spectrum of `S'^c` is
`c m' = m`. Since the own-length `L`-spectrum fibre of `S` is a singleton,
`S` is a rotation of `S'^c`, so `S` is not primitive, a contradiction. `[]`

Two consequences used below: the common denominator of the vector
`(m_w/h)` is exactly `h`, and the scale of a spectrum is fixed by primitivity
(no external length is needed once the support and the ratios are known).

### 3.2 The `k`-mer front ends at unknown `h`

Two front ends appear in the accepted notes: the **linear** one, which slides a
`k`-window over the `L` read positions (`L-k+1` windows), and the **cyclic**
one, which circularizes each read and slides over `Z_L` (`L` windows; the
anchor tag 11 and the Euler tag 8 among them).

**Lemma 3.2 (proved here).** Fix a truth `S` of length `h >= L`, `1 <= k <= L`,
and a `k`-mer `c`. Let `D_c(S)` be the number of cyclic `k`-windows of `S`
equal to `c`, and `Dhat_c` the front end's estimate from `n` iid noisy reads.

(a) *Linear front end:* `E[Dhat_c] = ((L-k+1)/h) D_c(S)`.

(b) *Cyclic front end:* with `R_x = S[x..x+L-1]` circularized,
`E[Dhat_c] = (1/h) sum_{x in Z_h} D_c(R_x)`

```
 = (1/h) [ (L-k+1) D_c(S)
           + sum_{j=L-k+1}^{L-1} N_c(j) ],      N_c(j) = #{x in Z_h :
   S[x..x+k-L+j-1] = c[L-j..k-1] and S[x+j..x+L-1] = c[0..L-j-1] }.
```

In particular the cyclic front end is exact, `E[Dhat_c] = D_c(S)`, at
`h = L` (for every `k`); conversely, summing the cyclic formula over `c`
gives `L` on the left and `h` on the right, so exactness for every `c`
forces `h = L`. The linear one is exact only for `k = 1` at
`h = L` (its factor is `(L-k+1)/h`).

*Proof.* By linearity over reads and over window positions, and the exact
inverse-channel identity `sum_y K(a,y) Mtilde(c,y) = 56 [a = c]` (checked in
the anchor verifier), the expectation for one read start `x` is the number of
`k`-windows of the circularized clean read equal to `c`. For a non-wrapping
offset `j <= L-k` the window is the contiguous `S`-window at `x+j`, and
summing over `x` gives `D_c(S)` for each of the `L-k+1` offsets. For a
wrapping offset `j > L-k`, the window is the concatenation of the two
`S`-segments displayed (of lengths `k-L+j` and `L-j`), and summing over `x`
gives `N_c(j)`. At `h = L` the read is the whole circle, so wrapping the read
is wrapping `S` and every offset contributes `D_c(S)`, total `L D_c(S)/h =
D_c(S)`. `[]`

The wrapping terms are exactly what the anchor refutation exploits: at
`h = L+1` the exact mixture of the two clean read types rounds to the
length-`L` spectrum of `S'` (imported, Sec. 5.4). They also show why no
`k`-mer front end is a scale-free estimator at unknown `h`: the multiplicative
factor of the linear part depends on `h`, and the wrapping part is a joint
occurrence count that is not a function of `D^{(k)}(S)` alone.

**What the `h = 2L` witness does show.** At `L >= 400`, `h = 2L` lies in
`R2` (`2L >= 6L/5` and `2L < K`), and `C_506` contains `h = 2L` truths for
every `L >= 400`: `S = A^a C A^b C` with `a = 2L-2-b` and
`8 <= b < (L-2)/2` is primitive with singleton fibre by
[full-read-length-guard-506.md](full-read-length-guard-506.md) Lemma 4.1
(proved; it needs only `L >= 18`). The random two-close-start construction
(`X` uniform, `X'` one letter from `X`, `S = X X'`, success probability at
least `1/32`) is the `L = 16000` instance of
[x9-branch-repair-506.md](x9-branch-repair-506.md) Lemma 3.2 (proved and
audited), where the separated-branch refutation is instantiated. For such
`S`, the window at start `i+L` differs from the window at
start `i` in exactly one position, so a procedure that merges windows at
Hamming distance one halves the support and proposes a length-`L` word; the
separated X9' length stage is of this form and is refuted
(x9-branch-repair Theorem 3.3, imported). The scale test itself is not
fooled by equal multiplicities: at `h = 2L` with all `2L` windows distinct,
the minimal-multiple rule rejects `h' = L` (all fractional parts `1/2`) and
accepts `h' = 2L` (Lemma 3.3 and verifier block F). So the failure is in the
support/weight step, not in the scale test.

### 3.3 The minimal-multiple rule: `h` from counts

Suppose the support `A` is known and we have counts `c_w` with
`|c_w - (n/h) m_w| <= eta` for every `w in A` (the errors are those of any
window-count estimator). The naive rule "round `c_w h'/n`, accept if the sum is
`h'` and the gcd is 1" is not a theorem (Sec. 3.4). The correct rule uses only
a distance test:

**Lemma 3.3 (proved here).** Let `Bcap >= h` and `eta < n/(2h Bcap)`. Define

```
H_acc = { h' in [1,Bcap] : max_{w in A} dist(c_w h'/n, Z) < 1/(2 Bcap) }.
```

Then `h = min H_acc`, and for this `h'` the vector `round(c_w h/n)` equals `m`.

*Proof.* At `h' = h`: `c_w h/n = m_w + e_w h/n` with `|e_w| h/n <=
eta h/n < 1/(2Bcap)`, so the vector rounds to `m` and `h` is accepted.
Let `1 <= h' < h`. Since `gcd(m) = 1`, not every `h' m_w/h` is an integer:
if it were, then `h/gcd(h,h')` would divide every `m_w`, hence divide
`gcd(m) = 1`, so `h | h'`, impossible. Every `h' m_w/h` is a multiple of
`1/h`, so some `w` has `dist(h' m_w/h, Z) >= 1/h`. The count error is at most
`h' eta/n <= h eta/n < 1/(2Bcap)`, hence
`dist(c_w h'/n, Z) >= 1/h - 1/(2Bcap) >= 1/(2h) >= 1/(2Bcap)` (using
`Bcap >= h`), and `h'` is rejected. `[]`

The rule is length-blind if `Bcap` is data-derived, e.g.
`Bcap_G(n,L,u) = max{L, max{b : Gamma b^4 u <= nL}}` as in
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 5.1: under
`n >= C N*`, `X5(2)` gives `Bcap >= B >= h`, and
`Bcap = O((nL/u)^{1/4}) = O(B (t/u)^{1/4})`.

**How accurate must counts be?** The data-derived cap satisfies
`Bcap = O((nL/u)^{1/4}) = O(B (t/u)^{1/4})`, so `Bcap = O(B)` when
`u = Theta(t)`; `Bcap >= B` needs `C c_B t >= Gamma u`, which holds for
`u = Theta(t)` once the estimator constant `C` is large (`Gamma` is the
absolute constant of [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
Sec. 5.1). With `h <= B` and `Bcap = O(B)`, Lemma 3.3 accepts an error
`eta = O(n/B^2)`, i.e. a relative accuracy `eta/(n/h) = O(h/B^2) = O(1/B)`
per window. The corrected per-window count
`n m_w/h >= C c_B t B^3/L` (Lemma 4.1) has relative fluctuation scale
`O(sqrt(u L/(C c_B t B^3))) = O(1/B)` for `u = Theta(t)`, `L <= B` and
`C c_B t` large, so the count is still ample; a concentration proof is
part of `(SUP)`. This is much weaker than exact recovery of each count and
is the quantitative form of the packet's "provable gap". Whether `O(nL)`
read processing attains it is the support problem (Sec. 3.5), not a
rounding problem.

### 3.4 The naive gcd rule is not a theorem: an exact counterexample

**Proposition 3.4 (exact finite).** Let `S = AACA` (`L = 2`, `h = 4`,
`m = (AA:2, AC:1, CA:1)`, `gcd = 1`, singleton fibre). With exact counts
`c = (n/4) m` and the rule "accept `h'` if `round(c_w h'/n)` sums to `h'`,
is balanced and has gcd 1", the candidate `h' = 5` is accepted with
`m' = (AA:3, AC:1, CA:1)`, while the true scale is `h = 4`.

*Proof.* `c h'/n = (5/4) m = (2.5, 1.25, 1.25)`, which rounds (half-up) to
`(3,1,1)`: sum `5`, gcd `1`, and the de Bruijn graph is balanced
(`out(A) = 4 = in(A)`, `out(C) = 1 = in(C)`). `S` is primitive and its fibre
is a singleton (every Euler circuit of the spectrum spells a rotation of
`AAAC`). The minimal-multiple rule rejects `h' = 5` because `dist(2.5,Z) =
1/2 > 1/(2*5)`. `[]`

Thus the gcd/balance/sum checks alone do not determine the scale; the
distance test of Lemma 3.3 does, at the price of the `eta < n/(2hBcap)`
accuracy. This is a refutation of that rule, not of scale-free recovery.

### 3.5 The missing step: support recovery

The support `A` (the distinct windows of the truth) is not known and cannot be
read off the empirical support of the reads: with substitution noise every
read has positive probability under every window, and `q_S` has full support
on `{A,C,G,T}^L`. What is needed is exactly:

```
(SUP)  an O(nL) procedure that, from the reads and (n,L,u), outputs a set
       Ahat with A subset Ahat, |Ahat| = poly(L), and a weight estimate
       thetahat on Ahat with max_w |thetahat_w - m_w/h| <= 1/(8 h Bcap)
       (or abstains), with probability >= 1 - 2^-u at n >= C_0 N*.
```

Given `(SUP')` (with the superset rounding of its Sec. 4), Lemma 3.1 and
Lemma 3.3 recover `m` and `h` exactly, and
Lemma 5.1 of the list note reconstructs the rotation class in `O(h)`; the
resulting branch would be `(P-complete)` on its home class. `(SUP)` contains
the whole word-identification problem: if `Ahat` contains a window not in
`A` with enough weight, the rounding returns a different primitive vector and
a different word. The existing decomposition
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) records the
statistical half `(LOW-D) => (LOW-ML'-STAT)` and leaves both `(LOW-D)` and the
algorithmic `(LOW-ML'-ALG)` open. `(SUP)` as stated is **false** (refuted in
[r2-sup-algorithm-506.md](r2-sup-algorithm-506.md), independently audited:
the `poly(L)` size clause is incompatible with `A subseteq Ahat` on
`R2_open`); the weaker `(SUP')` of that note's Sec. 4 is one concrete form of
`(LOW-ML'-ALG)`, and it is **open**, neither proved nor refuted here.

The Fisher heuristic below is recorded as a **heuristic, not a theorem**: if
the support were known, the mixture MLE of `theta` would have covariance
`F^{-1}/n` with `F` the Fisher matrix of the mixture; for nearly orthogonal
`q_w` one has `F` comparable to `diag(1/theta_w)` on the sum-zero subspace
(in the two-component case the nonzero eigenvalue is
`sum_y (q_1-q_2)^2/(theta q_1 + (1-theta) q_2)`, which equals
`1/(theta(1-theta))` only for orthogonal components), so the error of `m_w`
would be
`O(sqrt(m_w h/n)) = O(h/sqrt n)`, which is below `1/2` for `h^2 < n/4`. On
`X8'` truths `n >= C c_B B^3 h t/L >= C c_B h^3 t` (using `h <= B` and
`h >= L`), so `h^2/n <= 1/(C c_B h t) <= 1/(C c_B L t)`, and `C` large makes
this `<< 1/4`. At `B = L` the scale is `L(t+ln L)` and `h^2/n = L/(t+ln L)`
can be large, so the heuristic does not cover `R0` (which has its own branch).
This suggests that the support, not the weights, is the bottleneck; I do not
claim a rigorous concentration theorem here.

## 4. The noise-correction step

### 4.1 What the sample size gives

**Lemma 4.1 (proved here; corrected after the audit at `4967171e`).** For a
truth of length `h <= B` with `B > L`, under `n >= C N*`:

* *(window count)* the number of reads whose underlying window is a fixed
  `w in A` has mean `n m_w/h >= n/h >= C c_B t B^3/L` (sharper:
  `n/h >= C c_B t B^3 B/(L h)`);
* *(coverage)* the expected number of read-window incidences covering a
  fixed genome position is `nL/h >= C c_B B^3 t`.

For `B = L` (so `h = L`), the mean is `n m_w/L >= C c_= (t + ln L)`.

*Proof.* Each read start is uniform in `Z_h`, so by linearity the mean is
`n m_w/h`. If `B > L`, `n >= C N* >= C c_B B^4 t/L`. Dividing by `h` gives
`n/h >= C c_B t B^3 (B/(L h)) >= C c_B t B^3/L` since `m_w >= 1` and
`h <= B`; multiplying by `L` gives `nL/h >= C c_B B^3 t` since `h <= B`.
If `B = L`, then `h = L` and `n >= C N* >= C c_= L(t + ln L)` by `X5(3)`. `[]`

The `Omega(B^3)` form is the **coverage** `nL/h`, not the per-window count:
at `h = B = 2L` (an `X8'` instance) the per-window lower bound is exactly
`C c_B t B^3/L`, a factor `L` below `C c_B t B^3`. The per-window form is
available on `X8'` truths because `h >= 6L/5 > L` forces `B > L`. The
`B = L` case is the full-read regime with its own `L(t + ln L)` scale.

So at the target scale every genome position is covered `Omega(B^3 t)`
times in expectation, and every true window is the underlying window of
`Omega(B^3 t/L)` reads. That is the correct statement of the packet's "every
true window is the underlying window of `Omega(B^3)` reads" (the audit at
`4967171e` corrected the exponent); exact-window observation is
a different (and exponentially small in `L`) event.

**Downstream uses of the corrected count.** (i) Lemma 3.3 and its gap
`n/(2hBcap)` do not use Lemma 4.1: the rounding argument only needs the
error bound `eta`; the count lower bound affects whether the error is
attainable, not the rounding step. (ii) The accuracy demand
`eta/(n/h) = O(1/B)` of Sec. 3.3 is still met at the fluctuation scale:
`sqrt(u/(n/h)) = O(sqrt(u L/(C c_B t B^3))) = O(1/B)` for `u = Theta(t)`,
`L <= B` and `C c_B t` large. (iii) The Fisher heuristic (Sec. 3.5) uses
`n >= C c_B B^3 h t/L >= C c_B h^3 t`, which is unchanged
(`B >= h >= L`). (iv) The `(SUP)` target `1/(8hBcap)` is within the same
fluctuation scale by (ii); a concentration proof remains part of `(SUP)`.
Nothing else in the note uses the per-window exponent.

### 4.2 Unconstrained linear deconvolution is exponentially ill-conditioned

**Lemma 4.2 (proved here).** `K = lambda I + (1-lambda)J/4` has eigenvalues
`1` (on constants) and `lambda = 14/15` (multiplicity 3), so
`K^{tensor L}` has smallest eigenvalue `lambda^L` and its inverse has norm
`(15/14)^L`.

*Proof.* `J/4` is the orthogonal projection onto constants; `K` is `I` there
and `lambda I` on the mean-zero subspace. The tensor eigenvalues are products.
`[]`

**Consequence (route refutation, not an impossibility).** Estimating the
window-weight vector by inverting the empirical read distribution, without
using that the weights are supported on an actual Eulerian spectrum, has
error amplified by `(15/14)^L` in the worst direction; the resulting sample
requirement is `(15/14)^{2L}` times the unamplified one, which is
`exp(Omega(L))` above the `N*` lower scale. This is why the discrete
structure (integer multiplicities, Eulerian balance, primitivity) must be
used; it is not evidence that the structured problem is hard. The
support-known MLE avoids the inverse (Sec. 3.5 heuristic).

### 4.3 The per-alternative exponent at `N*`

**Lemma 4.3 (proved from the two-point bound).** Fix `S in C_506` with
`|S| <= B` and `g in C_506` not a rotation of `S`, `|g| = h_g <= B`. At
`n >= C_0 N*(B,L,2^-u)`, `n C(q_S,q_g) >= C_0 c u` with `c = ln 2/6`.

*Proof.* The two-point bound ([r2-composite-check-506.md](r2-composite-check-506.md)
Theorem 2.6, stated for both truths of length at most `B`) gives
`N*(B,L,2^-u) >= c u / C(S,g)` (this is `N* >= c t/C` at `delta = 2^-u`,
`t = u`; `u >= 3`). Multiply by `C_0`. `[]`

The hypothesis `|S| <= B` is used by the two-point bound and is supplied by
every use: `(PSOUND)` in Sec. 5.5 quantifies over `S in C_506` with
`|S| <= B`.

Hence a likelihood-ratio test between the truth and a *fixed* alternative `g`
has Chernoff exponent at least `C_0 c u`, and `C_0 >= 1/c` makes it a valid
`(P-sound)` test for that alternative. The missing `O(nL)` piece is a test
that does this *simultaneously for all alternatives* `g` (a union bound over
`C_506(Bcap)`), or a certificate that a single emitted `g` has no alternative
with the likelihood ratio against it.

## 5. The certificate `(P-sound)`

### 5.1 What a certificate is

A certificate is `C = (tag, g, c, payload)`; `VERIFY_u` checks the envelope,
then the shared core (`c` is the length-`L` window multiset of `g`), then the
tag check (shared-verify note Sec. 2). A branch that emits `(g,C)` is
`(P-sound)` if for every truth `S in C_506` with `|S| <= B` and
`n >= C_0 N*(B,L,2^-u)`,
`Pr[VERIFY_u accepts (g,C) and g is not a rotation of S] <= 2^-u`.

### 5.2 Tag 0 is a structural check, not a soundness proof

**Lemma 5.1 (immediate from the definition).** For every circular `g` and
`c = spectrum(g)`, `(0,g,c,())` is accepted by `VERIFY_u` whenever the
envelope holds. Hence tag 0 accepts the output of any branch that emits its
own spectrum, correct or not; `(P-sound)` is a property of the branch's
output distribution, not of the certificate.

The anchor witness makes this concrete: at `L = 400`, `S = A^9 C^392`
(`h = 401`), the tag-11 anchor branch emits `g = S' = A^9 C^391` and its
certificate; `(0,S',spectrum(S'),())` is accepted too. Tag 0 has no
soundness proof of its own, exactly as the packet says.

### 5.3 Spectrum-only gates cannot separate

**Proposition 5.2 (proved; the mechanism is that of the anchor refutation).**
Let `L = 400`, `S = A^9 C^392 in C_506` and `S' = A^9 C^391 in C_506`. No
predicate `Psi(g,c)` of the word and its spectrum alone can accept `(S',
spectrum(S'))` and reject it on the truth `S`: the pair is literally a valid
length-`L` spectrum of a primitive word. Consequently a gate that repairs a
wrongly-emitting branch must read the reads, not only `(g,c)`.

*Proof.* `S'` is primitive length-`L` and `spectrum(S')` is its exact
spectrum; any `Psi` that accepts the true length-`L` case accepts this pair.
The reads are not an argument of `Psi`. `[]`

This is why the certificate route and the estimator route cannot be
separated: the only soundness content must come from a statistic of the
reads.

### 5.4 The specified witnesses, tested explicitly

**(W1) A genome one letter longer than the reads.**
`S = A^9 C^392` (`h = 401`), `L = 400`, `S' = A^9 C^391`.
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
Theorem 1 (proved, audited) shows the cyclic `9`-mer front end has exact
expectation `((L-8) D(S') + 9 D(A^8 C^{L-8}))/(L+1)`, whose nearest-integer
rounding is `D(S')` with every coordinate at distance at least `383/802` from
a half-integer; the tag-11 anchor (and, by the audit, tag 8) then verifies
the wrong length-`400` word with probability `> 7/8` at
`n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`. Against **my** certificate: the
exact `L`-spectrum of `S` has `401` windows, so any branch that emits a
`400`-window spectrum is wrong, and tag 0 would accept it. The witness
therefore refutes every branch whose spectrum estimate is the cyclic front
end's, and does not refute a branch that estimates the exact `L`-spectrum
(which is the missing `(SUP)`). It does show that the certificate cannot be
the only line of defence. Note `S` is not in `R2` at `L = 400`
(`401 < 480`), but `(P-sound)` quantifies over all truths `|S| <= B`.

**(W2) `h = 2L`, two close starts.** For `S = X X'` with `X'` one letter from
`X`, the windows `W_i` and `W_{i+L}` differ in one position (so they merge
under any distance-one clustering), and the length certificate of the
separated X9' branch sees one close start and certifies
`hhat = L`, after which the `#533` generator completes at length `L`
([x9-branch-repair-506.md](x9-branch-repair-506.md) Theorem 3.3, proved: a
tag-0 verified wrong word with probability `> 1/8` at `u = 3` for every
`C_0`, at `L = 16000`, `h = 32000`). Against **my** certificate: the truth is
in `R2` (at `L >= 400`, `2L` is in `[6L/5,K)`) and the emitted word has
length `L`, so tag 0
accepts a wrong word. The scale-free rule of Lemma 3.3 would recover
`h = 2L` from exact weights even when all `2L` multiplicities are equal
(the vector `(1/2,...,1/2)` at `h' = L` is rejected by the distance test,
`(1,...,1)` at `h' = 2L` is accepted), so the failure is in the support/
weight step, not in the scale test.

**(W3) Identical windows.** At `h = 2L`, two windows at distance `L` are
identical only if `S` has period `L`, i.e. `S` is imprimitive, which `C_506`
excludes. So the "identical-window" aliasing for a truth in `C_506` is a
repeated window at two non-antipodal starts (branching), not a period. The
multiplicity vector then has an entry `m_w >= 2`, and `gcd(m) = 1` (Lemma
3.1). `gcd(m) = 1` does not force an entry `m_{w'} = 1` (`m = (2,3,5)` is a
counterexample); the scale test of Lemma 3.3 uses `gcd(m) = 1`, not an entry
`1`. No refutation is claimed here.

### 5.5 What is missing, exactly

```
(PSOUND)  a fixed tag check T(g, Y_1..Y_n) (O(nL) given g) with
          (i) completeness: for S a rotation of g,
              Pr[T accepts] >= 1 - 2^-u at n >= c_q N*;
          (ii) soundness: for every S in C_506, |S| <= B, not a rotation
              of g, Pr[T accepts] <= 2^-u at n >= C_0 N*(B,L,2^-u).
```

Lemma 4.3 proves (ii) for the exact likelihood-ratio test against each fixed
alternative; the exact LR is not known to be computable in `O(nL)`. The
structural tag 0 is `O(nL)` but has no (ii). The general matching upper bound
for `(PSOUND)` is obstructed by the `Theta(L^2)` window-count variance on
clustered truths: the natural insertion rival has `chi2` of order
`g^2 L^2/H^4`, a factor `L` above the target (`W*` list note Sec. 4.1,
importing `W*` note Lemma 3.1). No `O(nL)` tag with (ii) over all truths is
constructed here; none is refuted either.

## 6. The `X8'` branch and the composition

Items 1 and 2 do not hold, so I do not state `X8'` as promise-certified. What
would change if `(SUP')` and `(PSOUND)` were proved:

* `X8'` on `H_8 = R2` (or on the residual `R2_open` together with the
  already-audited `W_band` and `H_gamma3`) would be `(P-complete)` by
  `(SUP')` + Lemmas 3.1/3.3 + the singleton reconstruction, and `(P-sound)`
  by `(PSOUND)`, with tag 0 (or a new tag if the check is new), work
  `O(nL)`, and constants `c_8, C_{0,8}` in the envelope `<= 1.4 x 10^13` of
  [shared-verify-composition-506.md](shared-verify-composition-506.md)
  Sec. 4.2 (provided the constants stay there);
* then `U_aud''' = U_aud'' union R2_open` (with `U_aud''` as in
  [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
  Theorem 5.2) and the final constant is unchanged, `C = 2^4149`, because
  `2^4148` already dominates `125 c_q` for every branch in the envelope
  (`C_0^comp = 2^4148`, `ceil(2^4148 N*) <= (2^4148+1)N* <= 2^4149 N*`).

None of this is proved. At present:

```
U_aud''' = U_aud'' = {L < 400} union R4 union W_R1 union H_gamma3
                      union W_band union H7^0,        C = 2^4149
```

(no change; `X8'` adds nothing). The residual `R2_open` is still covered only
by the conditional completion of [long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Theorem 5.3.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_open_wspec.py` (standard library only;
exact `int`/`Fraction`, no float in any assertion, no randomness) checks:

* **A** the channel constants `K` row sums, eigenvalues `1` and `lambda`,
  `lambda^L` smallest tensor eigenvalue;
* **B** Lemma 3.1 on exhaustive small words: every primitive word up to a
  small length with gcd `>= 2` has a non-singleton fibre, and the explicit
  primitive `AAACAC` (gcd 2) is a non-`C_506` witness;
* **C** Lemma 3.2 by exhaustive enumeration: for small circular `S` and every
  `1 <= k <= L`, the linear front end equals `((L-k+1)/h) D^{(k)}(S)` and
  the cyclic front end equals the displayed formula with the joint counts
  `N_c(j)`, with equality to `D^{(k)}(S)` exactly at `h = L`;
* **D** Lemma 3.3 on exact instances: for small primitive spectra `m` and
  rational perturbations within the stated `eta`, the minimal accepted `h'`
  is `h` and the rounded vector is `m`; a perturbation above the bound can
  make a smaller `h'` accepted (so the bound is not vacuous);
* **E** Proposition 3.4: the `AACA` counterexample (`h = 4`, naive rule
  accepts `h' = 5` with `(3,1,1)`, the minimal rule rejects it);
* **F** the `h = 2L` all-equal spectrum (`S = AAACGT`, `L = 3`): the minimal
  rule accepts `2L` and rejects `L`, where every value is exactly `1/2`;
* **G** the `h = 2L` two-close-start structure: the windows at distance `L`
  differ in one position and the merged support has `L` entries;
* **H** the constants: `c_B = 1/52500`, `lambda = 14/15`, the `N*`
  per-window mean `n/h >= C c_B t B^3/L` and coverage
  `nL/h >= C c_B B^3 t` at `C = 2^4149`, the anchor numerals `L = 400`,
  `h = 401`, margin `383/802`, and the composition bookkeeping
  `125 * 2^4140 < 2^4148 < 2^4149`;
* **I** the repaired statements: the exact identity
  `B^4/(L h) = (B^3/L)(B/h)` on a grid (so `h = B` gives exactly `B^3/L`
  and coverage `B^3`, a factor `L` apart at `h = B = 2L`), the `gcd`-one
  vector `(2,3,5)` with no entry `1`, and the guard construction
  `S = A^{790} C A^8 C` at `L = 400` (`h = 2L`, primitive, with the
  `b + 1 != L` period obstruction).

The script checks finite instances and arithmetic only; the universal
statements are the arguments in the text.

## 8. What is proved, imported, finite, open

**Proved here:** Lemma 3.1 (primitive spectrum), Lemma 3.2 (cyclic front-end
bias), Lemma 3.3 (minimal-multiple scale-free recovery), Proposition 3.4
(naive rule counterexample), Lemma 4.1 (per-window and coverage read
counts), Lemma 4.2
(channel conditioning), Lemma 4.3 (per-alternative exponent at `N*`),
Proposition 5.2 (spectrum-only gates), Lemma 5.1 (tag 0 structural only).

**Imported (audited):** the exact-spectrum singleton reconstruction (list
note Lemma 5.1); the anchor refutation (anchor soundness note Theorem 1);
the `h = 2L` two-close-start refutation of the repaired separated branch
(X9' repair note Theorem 3.3); the `X5`/`X2'` yardstick; Definition P/V and
the shared `VERIFY_u`; the window-variance identity and the `Theta(L^2)`
obstruction (`W*` note Lemma 3.1); `(LOW-D) => (LOW-ML'-STAT)`.

**Finite computations (evidence only):** the checks of
`verify_506_r2_open_wspec.py`.

**Open:** `(SUP)` / `(LOW-ML'-ALG)`; `(LOW-D)`; `(PSOUND)` and a new `O(nL)`
tag; full `X8'` on `R2_open`; milestone 2.

**Failed approaches (recorded, not impossibility).** (i) Unconstrained linear
inversion of the read channel: the `(15/14)^L` amplification (Lemma 4.2).
(ii) The `k`-mer front ends as scale-free spectrum estimators at `h > L`:
the exact multiplicative bias of the linear part and the wrapping joint
counts (Lemma 3.2), plus the anchor refutation at `h = L+1` (imported).
(iii) The naive gcd/sum/balance
scale rule: refuted exactly at `AACA` (Prop. 3.4). (iv) A spectrum-only
certificate gate: refuted by the anchor witness (Prop. 5.2). (v) Per-read ML
hard assignment as a denoiser: the confusion between windows at Hamming
distance one is a constant fraction per read, so counts are biased; the
global Eulerian constraint must be part of the estimator.

## Ledger

* **Question.** At exactly `epsilon = 1/20`, on `X8'` (`R2`, `L >= 400`):
  0. fold the audited R1-R4 and the wording repair into the two note bodies;
  1. (a)+(b) an `O(nL)` procedure from reads alone outputting the exact
     `L`-spectrum of the truth (or abstaining) w.p. `>= 1 - delta/4` at
     `n >= C N*`, with the unknown scale `h` handled explicitly;
  2. (c) a certificate for the reconstructed word accepted by `VERIFY_u`
     with full `(P-sound)` over all of `C_506`;
  3. if both hold, the `X8'` statement and the composition change.
* **Result.** 0. **Done** (both note bodies, verifiers still 2138/165).
  1. **Not constructed (open).** `(SUP)` as stated is **false**: its
     `poly(L)` size clause cannot coexist with `A subseteq Ahat` on
     `R2_open` ([r2-sup-algorithm-506.md](r2-sup-algorithm-506.md),
     independently audited). The weaker `(SUP')` is **open**. Proved:
     primitive spectrum (Lemma 3.1);
     exact `h`-dependent bias of both `k`-mer front ends (Lemma 3.2);
     minimal-multiple scale recovery under `eta < n/(2hBcap)` (Lemma 3.3);
     naive rule refuted exactly (Prop. 3.4); per-window `Omega(B^3 t/L)`
     reads, coverage `Omega(B^3 t)` (Lemma 4.1); `(15/14)^L`
     linear-inversion obstruction (Lemma 4.2);
     per-alternative exponent at `N*` (Lemma 4.3). Missing: `(SUP')`, support
     recovery at `N*` (equiv. `(LOW-ML'-ALG)`), not refuted.
  2. **Not constructed (open).** Tag 0 has no soundness (Lemma 5.1);
     spectrum-only gates cannot separate (Prop. 5.2); the anchor `h = L+1`
     and `h = 2L` witnesses are tested (Sec. 5.4); missing: `(PSOUND)`, an
     `O(nL)` `B`-scaled simultaneous separation, obstructed for the natural
     insertion rival by `Theta(L^2)` window variance.
  3. **Not applicable.** Composition unchanged: `U_aud''' = U_aud''`,
     `C = 2^4149`.
* **Epistemic class.** Proved analytic statements conditional on audited
  imports at their scopes; exact finite computations in the companion script;
  one clearly labelled heuristic (the Fisher weight estimate); explicit open
  statements. No Lean, no impossibility proof, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*` comparator
  knows `B` not `h`; `t, u >= 3`; Definition P with Definition V; the shared
  `VERIFY_u` of tags `0`-`11`; audited branch statements at their corrected
  scopes.
* **Evidence.** The proofs of Secs. 2-5;
  [verify_506_r2_open_wspec.py](verify_506_r2_open_wspec.py); the notes and
  audits cited in Secs. 1 and 5.4 on `origin/optimal-noisy`.
* **Failed approaches.** As listed in Sec. 8.
* **Recommended next packet.** (i) Attack `(SUP')`: a support-recovery
  procedure using the Eulerian constraint, or a realisable family where the
  support is not identifiable at `N*` (a counterexample, not a lower bound).
  (ii) Prove or refute `(LOW-D)` on the `F_L` slice (`h_T = Theta(L)` and the
  bounded-index letter-matching pairs). (iii) Design a tag with an `O(nL)`
  simultaneous separation check (e.g. a seeded likelihood approximation with
  a worst-case work guard and an abstain rule) and test it on `A^9 C^392`
  and on `h = 2L`.
* **Branch and commit.** `research/506-s49-r2wsfix-20261212`, based on
  `research/506-s49-r2wspec-20261212` (itself based on `origin/optimal-noisy`
  at `75298f68`); this note and its verifier are committed on the branch
  (signed), not merged. The repair is after the independent audit at
  `4967171e`.
