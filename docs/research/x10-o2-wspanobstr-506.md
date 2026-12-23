# O2: the pair normal form of `WSpan(E)`, the exact reach of the collapse, and why `lse` / span-`L` escape every available obstruction argument (#506, X8'/E13, exactly `epsilon = 1/20`)

Status: **research note, boundary/obstruction only.** Session 50, 2026-12-23,
branch `research/506-s50-o2wspanobstr-20261223`, based on
`origin/optimal-noisy` at `2be85fcb`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion. **No full-read certificate is
constructed; `(P-sound)` for a branch on `R2_open`, `(SUP')`, `X8'`, `O2` and
milestone 2 remain open.** This note contains **no NOTE line and no gap-map
entry**: the O2/E13 leaf is not upgraded, and `m2-gap-map-506.md` is not
modified.

This note answers the packet "prove a realizability/information obstruction
for `WSpan(E)` itself on an explicit `R2_open` family at budget `C N*`,
explicitly handling the `lse` aggregator and span-`L` windows (the two features
the collapse argument provably cannot handle); if a full obstruction is not
reachable, prove the sharpest honest boundary lemma: exactly which property of
`WSpan(E)` the proof needs, why `lse`/span-`L` escape the previous arguments,
and what additional structure would be needed to reach them".

It delivers the pair normal form of a `WSpan` member (Theorem 2.1), the exact
symmetric-separation criterion (Corollary 2.2), the `lse` escape identity
(Theorem 3.1), the span-`L` boundary (Theorem 3.2) with the boundary lemma,
a **no-information-obstruction theorem** at `C N*` (Theorem 4.1) built on an
explicit `O(L)`-evaluable full-span member, and a **window-oracle evaluation
obstruction** (Theorem 5.1) plus the sub-read boundary (Theorem 5.2). **A full
obstruction of `WSpan(E)` is not reached, and the note proves that the
information route cannot reach it; `O2` stays OPEN.**

It builds on the merged audited forms of
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) /
[x10-o2-llrsuper-506-review.md](x10-o2-llrsuper-506-review.md) (R-O2LS-1..5),
[x10-o2-fullspan-506.md](x10-o2-fullspan-506.md) /
[x10-o2-fullspan-506-review.md](x10-o2-fullspan-506-review.md) (R-O2FS-1..2),
[x10-o2-eval-506.md](x10-o2-eval-506.md) /
[x10-o2-eval-506-review.md](x10-o2-eval-506-review.md) (R-O2EV-1),
[r2-open-506.md](r2-open-506.md) / [r2-open-audit-506.md](r2-open-audit-506.md),
[r2-full-506.md](r2-full-506.md) / [r2-full-audit-506.md](r2-full-audit-506.md),
[r2-mass-506.md](r2-mass-506.md) / [r2-mass-audit-506.md](r2-mass-audit-506.md).
Agreement among notes does not promote a claim to a stronger epistemic class.

Controlling scope: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `epsilon = 1/20`;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and output).

Companion finite check:
[verify_506_x10_o2_wspanobstr.py](verify_506_x10_o2_wspanobstr.py) (standard
library only; exact integer/`Fraction` arithmetic; no floating point in any
assertion; no randomness beyond the fixed-seed word; 86905 checks, about 8.3 s
and 56 MB peak).

## 0. Verdict

| Deliverable | Status |
|---|---|
| Full realizability/information obstruction of `WSpan(E)` at `C N*` | **NO.** Not reachable with the available tools; §4 proves the information route cannot reach it, and §5 gives only a window-oracle evaluation obstruction. |
| Pair normal form of a `WSpan` member | **YES, proved** (Theorem 2.1). For symmetric `Agg` the score on the pair is `Agg(common values + six special values)`; the whole candidate dependence is the two 3-multisets. |
| Exact property of `WSpan(E)` the obstruction proof needs | **YES** (Corollary 2.2, boundary lemma of §3.3): for every read, `Agg(C + A(Y)) = Agg(C + B(Y))` (candidate-index blindness), or `KL <= 2 Lambda_u/(C N_ub)` (information), or an evaluator lower bound. |
| Why `lse` escapes | **YES, proved and exact** (Theorem 3.1): `ell(S,Y) - ell(T,Y) = log(q_S(Y)/q_T(Y))` and `q_S - q_T = R(Y_0,Y_{L-1}) P_v(mid)/h`; `lse` is blind exactly on the ten endpoint pairs with `R = 0` and separates on the six with `R != 0`. `lse` is symmetric; the collapse fails only because `M_L(S) != M_L(T)`. |
| Why span-`L` escapes | **YES, proved** (Theorem 3.2): every member whose per-read view is sub-read (extent `<= L-1`) has the same transcript law on `S` and `T` (imported audited), so a separating span-`L` member is necessarily outside the sub-read class; and the `M_{L-1}` input of the collapse does not determine the six span-`L` values. |
| Information obstruction at `C N*` for `WSpan(E)` | **IMPOSSIBLE** (Theorem 4.1): an explicit span-`L`, `O(L)`-evaluable `WSpan` member has per-read `KL >= 2 TV^2 = 9.485... x 10^-6`, so the audited necessary condition forces only `max(c_q,C_0) >= 8.7... x 10^-12`, no constraint above `C_0 >= 1`. |
| Realizability obstruction | **PARTIAL** (Theorem 5.1): in the window-oracle model every strictly monotone `Agg` needs `h` window queries per read; for read-once factors this is `Omega(hL)` per read, so `WSpan(E)` as a class is not uniformly `O(L)`-realizable. It does not obstruct the true `lse` member (rolling structure exists; the word-RAM precision cost is open). |
| `O2` closed | **NO.** No `(P-complete)`, no `(P-sound)`, no certificate, no `O(nL)` package. |

Epistemic reading: this is a boundary for the superclass `WSpan(E)`; it proves
where each of the three possible obstruction mechanisms stops, and it proves
that the information mechanism cannot be the one. It is not a lower bound for
general `O(nL)` algorithms and it does not obstruct the true LLR.

## 1. Setting and imports (audited)

`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`.
`C_506`, `q_S(y) = (1/h) sum_x prod_i K(S_{x+i}, y_i)`, `N*`, Definition V/P and
`R2_open` are as in r2-open §1 / r2-full §1 / composition3-promise §1, §3.2
(audited). The superclass `WSpan(E)` and `WSpan_full(E)` are Definition 2.3 of
[x10-o2-llrsuper-506.md](x10-o2-llrsuper-506.md) (audited, R-O2LS-1..5).

Imported audited facts:

- **(R2-pair/family).** `S_L = v_L AC v_L GT v_L CA`,
  `T_L = v_L GT v_L AC v_L CA` lie in `C_506 cap R2_open` at `L = 400,
  h = 1200` (r2-mass Thm 4.2 + r2-open Thm 2.1), and the same construction at
  `L = 1000, h = 3000` is the second instance of r2-full Thm 4.1. Here
  `v_L = V_BLOCK` (a `398`-mer) at `L = 400` and `v_L` is the fixed-seed word
  `random.Random(506).choices("ACGT", k = 998)` at `L = 1000`.
- **(Profile equality).** `N_k(S_L) = N_k(T_L)` as `k`-mer multisets for every
  `k <= L-1` (r2-mass Thm 4.2 and the marginal tower, Lemma 2.3 there).
- **(Pair structure).** The `L`-spectra agree on `h-3` windows; `S` has three
  windows of multiplicity `+1` (`C v G`, `T v C`, `A v A`) and `T` three
  (`T v A`, `C v C`, `A v G`), all `(letter) v (letter)` with the same middle
  `v` (r2-full Thm 2.1(1)-(2)).
- **(Connector law).** `q_S - q_T = (1/h) R (x) P_v`,
  `P_v(z) = prod_i K(v_i,z_i)`, `R(x,y) = sum_j eps_j K(a_j,x) K(b_j,y)` over
  the six connector pairs; `max |R| = 196/225`, `||R||_1 = 392/75`,
  `rank R = 2`, all rows and columns of `R` sum to `0`,
  `TV(q_S,q_T) = ||R||_1/(2h) = 49/22500` at `L = 400` and `49/56250` at
  `L = 1000` (r2-full Thm 2.1(3)-(4), r2-open Lemma 4.1; audited).
- **(Endpoint identity).** The endpoint-pair marginal of `q_S` is `p_S` with
  `p_S - p_T = R/h`, and its total variation equals the full-read one
  (r2-full Thm 2.1(3); recomputed exactly in the verifier, Block B).
- **(Necessary condition for branches).** For a promise-certified branch and a
  truth pair, `n D_B(q_S,q_g) >= Lambda_u` with
  `Lambda_u = -ln(2 sqrt(eps(1-eps)))`, `eps = 2^-u` (r2-full Thm 3.1,
  corrected form, audited).
- **(Upoly).** `N*(B,L,2^-u) <= 4 B^4 (B+u)` (audited).
- **(X5(2)).** `N*(B,L,delta) >= c_B B^4 t/L`, `c_B = 1/52500`, `B > L`
  (audited).
- **(Sub-read blindness).** For `S`, `T` with `N_{L-1}(S) = N_{L-1}(T)`, the
  joint law of the letters of a read in any interval of length `L-1` is the
  same under both truths, and the transcript of any sub-read algorithm
  (extent `<= L-1` per read) has the same law (r2-open Lemma 3.1 / Thm 3.1,
  repaired in audit R1, audited).

## 2. The pair normal form

### 2.1 Multiset decomposition

For `L in {400, 1000}` let `S = S_L`, `T = T_L`, `h = 3L`, and let

```
Common = M_L(S) cap M_L(T),   P = M_L(S) \ M_L(T),   Q = M_L(T) \ M_L(S)
```

be the common `L`-window multiset and the two three-element multisets (all of
multiplicity one). `M_L(S) = Common + P` and `M_L(T) = Common + Q` as
multisets, where `+` is multiset union.

**Definition 2.1 (`WSpan` member; audited Def 2.1/2.3 of llrsuper).** A
member is a pair `(F, Agg)` with `F: Sigma^L x Sigma^L -> V` and `Agg: V^h -> W`
fixed functions, and score
`Sc(g,Y) = Agg(F(g[0..L),Y), ..., F(g[h-1..h),Y))`, the cyclic sequence indexed
by the window start.

For a read `Y` write

```
C(Y) = multiset { F(w,Y) : w in Common },
A(Y) = multiset { F(p,Y) : p in P },
B(Y) = multiset { F(q,Y) : q in Q }.
```

**Theorem 2.1 (pair normal form; proved here).** For every `WSpan` member
`(F,Agg)`, every read `Y` and both `L in {400,1000}`:

1. if `Agg` is symmetric (invariant under permutation of its arguments), then

   ```
   Sc(S,Y) = Agg( C(Y) + A(Y) ),      Sc(T,Y) = Agg( C(Y) + B(Y) ).
   ```

2. if `A(Y) = B(Y)` as multisets, then `Sc(S,Y) = Sc(T,Y)` for every symmetric
   `Agg`; if `Agg` is injective on multisets, the converse holds as well.

*Proof.* The multiset of arguments of `Agg` on candidate `S` is the multiset of
`F`-values on `M_L(S) = Common + P`, which is `C(Y) + A(Y)`; a symmetric `Agg`
depends only on the value multiset. Item 2 is immediate from item 1, with
multiset cancellation `C + A = C + B => A = B` and injectivity for the
converse. `[]`

**Corollary 2.2 (exact criterion; proved here).**

1. **Span `<= L-1`.** If `F` is a function of `g[x..x+r)` with `r <= L-1`, then
   `A(Y) = B(Y)` for every `Y` (because the `r`-mer profiles agree, the value
   multisets over the `L`-windows agree, and multiset cancellation applies).
   Hence every symmetric-aggregation member of span `<= L-1` is
   candidate-index blind on the pair. This re-derives the audited collapse
   (llrsuper Thm 3.1(2)/3.2, R-O2LS-1) through the six-window criterion.
2. **Span `L`.** At span `L` the only new input available to a symmetric
   `Agg` is the six-window multiset comparison: `A(Y) = B(Y)` implies
   blindness, and for an `Agg` injective on multisets it is equivalent to it.
   `M_L(S) != M_L(T)` is the only reason the collapse's hypothesis can fail,
   and the normal form shows that for a symmetric `Agg` nothing else can
   separate the pair.
3. **Non-symmetric `Agg`.** For a general `Agg` the two argument sequences
   differ by a permutation of the common values and by the replacement of the
   three `P`-values by the three `Q`-values; a position-dependent `Agg` can
   separate even when the value multisets agree (audited llrsuper Thm 4.1(1);
   re-checked in Block D with an explicit marked factor).

The verifier (Block D at both lengths, Block E exhaustively at `L = 6, h = 18`
over all 4096 reads, several factor tables and aggregators) checks the normal
form, the implication "equal six-multisets implies equal symmetric score", and
the arrangement escape.

## 3. How `lse` and span-`L` escape

### 3.1 The `lse` aggregator

The true read log-likelihood
`ell(g,Y) = -log h + lse_x sum_i log K(g_{x+i},Y_i)` is a `WSpan` member with
`Agg = lse` (symmetric, full span `L`; audited llrsuper Thm 2.7).

**Theorem 3.1 (`lse` escape; the identity is imported, the consequences are
proved here).** For every read `Y`:

```
ell(S,Y) - ell(T,Y) = log(q_S(Y)/q_T(Y))
                    = log( 1 + R(Y_0,Y_{L-1}) P_v(Y_{1..L-2}) / (h q_T(Y)) ),
```

so `ell(S,Y) = ell(T,Y)` iff `R(Y_0,Y_{L-1}) = 0` (since `P_v > 0` and
`q_T > 0`). Consequences, at both lengths:

1. `lse` is blind on exactly the ten endpoint pairs `(a,b)` with `R(a,b) = 0`
   and separates on the six with `R(a,b) != 0`.
2. **Witness** `Y = A v A`: `R(A,A) = 196/225 > 0` and `q_S(Y) > q_T(Y)`
   (exact integer check). The six-window value multisets differ:
   `{1,1,57^2}` for `S` and `{1,57,57}` for `T`, up to the common scale.
3. **Null witness** `Y = G v G`: `R(G,G) = 0`, `q_S(Y) = q_T(Y)` exactly, and
   both six-window value multisets are `{1,1,57}` up to scale. The test is not
   vacuous.

*Proof.* The identity `q_S - q_T = (1/h) R (x) P_v` is imported audited
(r2-full Thm 2.1(3)); `ell(g,Y) = log q_g(Y)` by definition of `lse`;
`P_v(z) > 0` and `q_T > 0`. The endpoint-pair statement follows because
`Y_0, Y_{L-1}` are the only arguments of `R`. The multiset and integer facts
are computed exactly in Block C. `[]`

**Why the collapse cannot handle `lse`.** `lse` is symmetric, so the collapse's
conclusion (Theorem 2.1(1)) would apply to it; the only hypothesis that fails
is `M_L(S) = M_L(T)`. The exact identity shows the separation is precisely the
rank-2 endpoint matrix `R`; it is not a non-symmetry of the aggregator. Every
argument that proves blindness for symmetric `Agg` must prove
`A(Y) = B(Y)` (or `Agg(C+A) = Agg(C+B)`) for all `Y`, and at span `L` the
six-window values are not determined by `M_{L-1}`.

### 3.2 Span-`L` windows

**Theorem 3.2 (span-`L` boundary; proved here).**

1. **No `M_{L-1}`-based argument reaches span `L`.** The six differing windows
   are length-`L` windows; each is the unique extension of an `(L-1)`-mer by
   one letter. `M_{L-1}(S) = M_{L-1}(T)` therefore says nothing about which
   extension is attached to which prefix, while `A(Y)`, `B(Y)` read exactly the
   six full windows. Conversely, for span `<= L-1` the criterion holds
   (Corollary 2.2(1)).
2. **A sub-read algorithm cannot evaluate a span-`L` member that separates
   the pair.** A sub-read
   algorithm's whole per-read view lies in an interval of length `L-1`
   (r2-open Def 3.1, repaired R1); by the imported audited sub-read blindness
   theorem its transcript law is the same under `S` and `T`. Since `lse`
   separates the pair (Theorem 3.1), `lse` is not sub-read (the exact
   evaluation statement is Theorem 5.2, R-O2WO-5). The sub-read
   obstruction class is therefore disjoint from the span-`L` `lse` class.
3. **The endpoint member is full span.** `F(w,Y) = (w_0,w_{L-1},Y_0,Y_{L-1})`
   reads `w_0` and `w_{L-1}`, so its span is `L` by Definition 2.1 (no proper
   window determines both endpoints). It is `O(h)` preprocessing and `O(1)`
   per read (§4).

### 3.3 Boundary lemma (the sharpest honest form)

**Lemma 3.3 (boundary lemma; taxonomy).** Let `M` be a `WSpan` member and
suppose an obstruction of `M` on `R2_open^{pair}(E)` at budget `C N*` is
claimed. Then the claimed obstruction must establish at least one of the
following mechanisms -- the list is the taxonomy of what the available tools
can certify, not a proved exhaustion (R-O2WO-3) -- and at span `L` none of
them is implied by `M_{L-1}` equality (at span `<= L-1`, item (A) is,
Corollary 2.2(1)):

- **(A) candidate-index.** For every `Y`, `Agg(C(Y)+A(Y)) = Agg(C(Y)+B(Y))`
  (symmetric case), or the corresponding arrangement identity for a general
  `Agg`. This holds for span `<= L-1` (Corollary 2.2(1)) and fails for `lse`
  (Theorem 3.1(2)).
- **(B) information.** A per-read `KL` bound `KL(M_S,M_T) <= 2 Lambda_u/(C N_ub)`
  for the statistic's laws. This fails for the LLR surrogate
  `ell(S,Y)-ell(T,Y)` and for the endpoint member for every `C >= 1` (the
  ratio `KL N_ub/(2 Lambda_u)` exceeds `1.1 x 10^11` at `L = 400`). For the
  endpoint member it follows from §4 (Pinsker applied to `p_S`, `p_T`); for
  the LLR surrogate `Z = log(q_S/q_T)`, use `KL(f#P || f#Q) >= E_P f - log
  E_Q e^f` for every `f`, which at `f = log(P/Q)` gives
  `KL(Z#q_S || Z#q_T) >= KL(q_S||q_T) >= 2 TV^2` (R-O2WO-2).
- **(C) evaluation.** A word-RAM cost lower bound for `M`. Only window-oracle
  bounds are available (§5); they concern the opaque-oracle model and do not
  establish a word-RAM lower bound for `lse`, whose factor is a product over
  the window (a sub-`L` rolling update is not established, R-O2WO-7).

Hence no obstruction of `lse` (or of `WSpan(E)` as such) follows from the
available tools; `O2` stays OPEN.

## 4. No information obstruction at `C N*`

**Definition 4.1 (endpoint-profile member).** Let
`F(w,Y) = (w_0, w_{L-1}, Y_0, Y_{L-1})`, and let `Agg` be the fixed function
that reads `(y_0,y_1) = (Y_0,Y_{L-1})` from any argument (all arguments carry
them) and outputs

```
Agg(s_1,...,s_h) = log( #{x : (s_x)_1 = y_0 and (s_x)_2 = y_1} / h ),
```

with the value `-infinity` when the count is zero (on the truths `S`, `T` the
endpoint profiles have full support, so the value is finite). This is a
`WSpan` member of span `L` (it reads the two endpoints of each window), with
`O(h)` preprocessing (count the endpoint pairs of `g`) and `O(1)` per read
(look up `(Y_0,Y_{L-1})`).

**Theorem 4.1 (no information obstruction; proved here from audited imports).**

1. On a candidate `g` the endpoint-profile member is
   `Sc(g,Y) = log p_g(Y_0,Y_{L-1})`, where `p_g` is the endpoint-pair marginal of
   `q_g`; on the truth `S` this is `log p_S(U)` with `U ~ p_S`, and on `T` it is
   `log p_T(U)` with `U ~ p_T`.
2. Its per-read `KL` between the laws under `S` and `T` is
   `KL(p_S || p_T) >= 2 TV(p_S,p_T)^2 = 2 (49/22500)^2 = 4802/506250000
   = 9.485... x 10^-6` at `L = 400`, and `2 (49/56250)^2 = 1.518...
   x 10^-6` at `L = 1000`. The equality with `KL(p_S || p_T)` uses that the
   score map is injective on the support -- the 16 values of `p_S` and the 16
   values of `p_T` are pairwise distinct, checked exactly (R-O2WO-1); without
   it data processing gives only `KL <= KL(p_S || p_T)`.
3. With the audited necessary condition and `(Upoly)`, `N_ub(1200,3)
   = 9978163200000000` (`N_ub(3000,3) = 972972000000000000`), the forced
   constant is

   ```
   max(c_q,C_0) >= 2 Lambda_3 / (KL N_ub) < 1/10^10,
   ```

   using `Lambda_3 < 4134/10^4` and `KL > 2 TV^2`: no constraint above the
   trivial `C_0 >= 1`. Equivalently the member clears the threshold by a
   factor `> 1.1 x 10^11` (`L = 400`) and `> 1.7 x 10^12` (`L = 1000`).

*Proof.* Item 1 is the definition of the empirical endpoint profile (on a
candidate, empirical = true marginal). Item 2 is Pinsker's inequality applied
to the two endpoint laws; `TV` is imported audited (Block B recomputes it).
The step `KL(score law under S || score law under T) = KL(p_S || p_T)` holds
because `u -> log p_S(u)` is injective on the 16 endpoint pairs (R-O2WO-1;
exactly checked in the audit verifier), so the score law is a bijective image
of the endpoint law.
Item 3 is the threshold arithmetic of llrsuper Lemma 5.1 with the audited
brackets, checked with exact rationals in Block F. `[]`

**Consequence.** `WSpan(E)` contains a span-`L`, `O(L)`-evaluable member that
separates the pair and clears the audited per-read information threshold by
more than ten orders of magnitude; the true `lse` LLR does the same. Hence any
obstruction of `WSpan(E)` at `C N*` must be a coverage/certification
obstruction or an evaluator-cost obstruction; **per-read information cannot
obstruct `WSpan(E)`**. This does not construct a branch and does not close
`O2`: the pair gives only a necessary condition.

## 5. Evaluation boundary

**Definition 5.1 (window-oracle model).** Fix `h`, `L`, a candidate `g`, a read
`Y` and an aggregator `Agg`. The algorithm may read `g` and `Y` freely (cost
`O(h+L)`) and may query an oracle for `F` at a window index `x`, receiving
`s_x = F(g[x..x+L), Y)`; each query is charged one. It must output
`Agg(s_0,...,s_{h-1})` exactly.

**Theorem 5.1 (window-oracle evaluation obstruction; proved here).** Let `Agg`
be strictly increasing in each argument (e.g. `lse` on finite values, or a
weighted sum with positive weights). Then every (deterministic or randomized,
exactly correct) algorithm in the model of Definition 5.1 makes at least `h`
queries in the worst case. If in addition `F` is read-once over the window
(one query inspects `L` aligned letters of `g` and `Y`), the per-read cost is at
least `h L` letter operations. At the pair `h = 3L`, so the class cost is
`Omega(L^2)` per read.

*Proof.* Suppose an algorithm makes fewer than `h` queries on some run and some
oracle `F`; let `x_0` be unqueried. Let `F' = F` off `x_0` and
`F'(x_0) = F(x_0) + 1`. The answers on all queried indices agree, so the
algorithm's whole transcript is identical; its output is the same on both, but
`Agg` strictly increasing gives different scores, so it is wrong on at least
one. For a randomized algorithm, if some coin sequence makes fewer than `h`
queries on some `F`, the same two-oracle argument gives an error on one of
`F`, `F'` for that coin sequence, which has positive probability. The
letter-cost clause is the charge of one query. `[]`

**Remark 5.3.** The theorem is about the oracle interface, not about word-RAM
algorithms that know `F` as a program; it is not a lower bound for all
`O(nL)` algorithms. It shows that `O(L)`-realizability of a `WSpan` member
requires exploiting structure of `F` (rolling/incremental evaluation, or an
`Agg` that depends on `O(1)` windows). For `lse` with
`F = prod_i K(g_{x+i},Y_i)` and `p_x = prod_i K(g_{x+i},Y_i)` there is no
`O(1)` rolling update (R-O2WO-7): the exact shift ratio is
`p_{x+1}/p_x = [K(g_{x+L},Y_{L-1})/K(g_x,Y_0)] prod_{j=1}^{L-1} K(g_{x+j},Y_{j-1})/K(g_{x+j},Y_j) = 57^{Delta(x)}`
with `Delta(x) = sum_{j=0}^{L-1} ([g_{x+1+j} = Y_j] - [g_{x+j} = Y_j])`, a
product of `L` factors (the endpoint-only formula holds only for the two
extreme factors), and each value has `Theta(L)` bits (denominator `60^L`), so a
sub-`L` per-window word cost needs certified bounded-precision arithmetic, a
convolution, or a different representation; the exact word-RAM accounting is
open and is not settled here.

**Theorem 5.2 (sub-read boundary; proved here from the audited sub-read
blindness).** Any `WSpan` member whose score law differs under `S` and `T` (in
particular `lse` with candidate `T`, since
`E_{q_T} log q_T - E_{q_S} log q_T = KL(q_S||q_T) > 0`, and the endpoint-profile
member with candidate `T`, since `p_S != p_T` and `log p_T` is injective on the
endpoints) cannot be evaluated by any sub-read algorithm.

*Proof.* A sub-read algorithm's per-read view lies in an interval of length
`L-1`; the audited sub-read blindness theorem gives identical transcript laws
under `S` and `T`, hence identical output laws, so it cannot output a statistic
with different laws under the two truths. For the two named members the
hypothesis is a mean check: `-H(q_T) - (-H(q_T) - KL(q_S||q_T)) = KL(q_S||q_T) > 0`
for `lse`, and `KL(p_S||p_T) > 0` for the endpoint member (R-O2WO-5). `[]`

## 6. What additional structure is needed to reach `lse` / span `L`

1. **Evaluator structure.** For an `O(nL)` member at span `L` one needs a
   per-window update in `O(1)` words, i.e. either an exact bounded-precision
   representation of `sum_i log K(g_{x+i},Y_i)` with certified error, or an
   `O(1)`-word aggregate that is exact for `lse` of the `h` values. Each
   window value has `Theta(L)` bits (denominator `60^L`) and the shift ratio
   is a product of `L` factors (R-O2WO-7), not `O(1)`.
   Equivalently: an `O(L)`-amortized algorithm for the cyclic product-sum
   `q_g(Y) = (1/h) sum_x prod_i K(g_{x+i},Y_i)` (the open support/testing step
   recorded in llrsuper §7). Note the candidate-length bookkeeping: `O(1)` per
   window gives `O(h_g)` per read, which is `O(L)` only when `h_g = O(L)`; for
   `h_g >> L` the candidate/output term is the same caveat as in the audited
   x10-o2-eval §2.2, and no general `O(nL)` claim for all candidate lengths is
   made here.
2. **Coverage structure.** A branch at `C N*` needs `(P-complete)` on a home
   class and `(P-sound)` against every other truth, not only separation at the
   pair. The pair gives only the necessary condition of r2-full Thm 3.1; the
   endpoint member and `lse` satisfy it, so coverage must come from elsewhere.
3. **Obstruction structure.** To obstruct `lse` one would need an upper bound
   on `KL(lse_S,lse_T)`-type quantities (unavailable: they are `>= 2 TV^2`, so
   the ratio to the threshold exceeds `1.1 x 10^11`; R-O2WO-4), or a word-RAM
   cost lower bound for the cyclic product-sum (a circuit or streaming bound,
   not available), or a coverage contradiction on a home class (not
   available: `lse` is the optimal pairwise statistic).

## 7. What is proved, imported, computed, open

**Proved here.** Theorem 2.1 (normal form), Corollary 2.2 (criterion),
Theorem 3.1 (the `lse` identity consequences; identity imported), Theorem 3.2
(span-`L` boundary), Lemma 3.3 (its three mechanisms are valid sufficient
obstructions; the list is not proved exhaustive), Theorem 4.1 (no information
obstruction), Theorem 5.1 (window-oracle obstruction), Theorem 5.2 (sub-read
boundary).

**Imported audited.** Pair membership and profile equality (r2-mass Thm 4.2,
r2-open Thm 2.1); the pair structure, the connector law `q_S - q_T = R (x) P_v`,
`TV`, and the branch necessary condition (r2-full Thm 2.1/3.1, audited); the
sub-read blindness (r2-open Lemma 3.1/Thm 3.1, repaired R1); `(Upoly)`;
`X5(2)`; Definitions V/P; the `WSpan` definitions and the collapse (llrsuper,
R-O2LS-1..5).

**Computed exact (finite).** The verifier's Blocks A-H: 86905 checks.

**Open.** A full `O(nL)`-realizability/information obstruction for `WSpan(E)`;
an `O(L)`-amortized evaluator for `lse`/the full LLR; a `(P-complete)` /
`(P-sound)` branch on `R2_open`; `(SUP')`; `X8'`; `O2`; milestone 2.

**Not claimed.** No `O2` closure, no P-complete + P-sound + certificate +
`O(nL)` package, no general lower bound for all `O(nL)` algorithms, no
obstruction of the true `lse` member, no upgrade of any gap-map leaf.

## 8. Finite verifier

`python3 docs/research/verify_506_x10_o2_wspanobstr.py` runs 86905 exact checks
(standard library only; no shared code with the r2-* or x10-o2-* verifiers):

- **Block A.** Pair structure at `L = 400` and `L = 1000`: `h = 3L`, `h-3`
  common windows, 3/3 differing windows with middle `v`, full `k`-profile
  sweep at `L = 400` and a pinned set at `L = 1000`
  (`1,2,3,5,10,50,100,200,499,500,999`), difference at `k = L`; the six `R`
  entries `+-196/225`, `||R||_1 = 392/75`, rank `2`, zero row/column sums,
  `TV = 49/22500` and `49/56250`.
- **Block B.** The endpoint profiles `p_S`, `p_T` exactly:
  `p_S - p_T = R/h` entrywise and endpoint `TV` equal to full-read `TV`.
- **Block C.** The integer-scale identity
  `(q_S-q_T) h 60^L = R(y_0,y_{L-1}) 60^2 P_v(mid) 60^{L-2}` at the witness,
  the null read and (at `L = 400`) all 16 endpoint pairs, where `q_S = q_T` iff
  the `R` entry is zero; witness `q_S > q_T`, null exactly zero; the six-window
  normalized multisets `{1,1,57^2}` vs `{1,57,57}` at the witness and `{1,1,57}`
  both at the null.
- **Block D.** The normal form at both lengths for three factor tables and
  four symmetric aggregators; equal six-multisets imply equal symmetric scores;
  the arrangement escape (equal value multisets, position aggregator
  separates).
- **Block E.** Exhaustive `L = 6, h = 18` instance over all 4096 reads: pair
  structure, profile equality for `k <= 5`, the normal form and the injective
  symmetric criterion for three random factor tables and five aggregators.
- **Block F.** Exact rational threshold arithmetic: `N_ub` values, the `TV^2`
  constants, escape factors `> 1.1 x 10^11` and `> 1.7 x 10^12`, forced
  constant `< 1/10^10`, and the reproduced exact-window obstruction
  `> 6.7 x 10^6` from the imported `KL` bracket.
- **Block G.** The window-oracle adversary at `h = 6`: every query subset of
  size `< h` is defeated by two factor tables that agree on the queries and
  differ at an unqueried window under the sum aggregator.
- **Block H.** Semantic mutations: a one-letter mutation of `v` breaks the
  `(L-1)`-profile equality; a connector mutation changes `R` and breaks a
  marginal sum; swapping `S` and `T` flips the difference sign; the null
  witness is zero while the witness is nonzero (non-vacuity).

## 9. Gap map

No NOTE line and no gap-map entry is added or upgraded: the `O2`/`E13` leaf
stays OPEN (`m2-gap-map-506.md`'s `E13` entry is `OPEN` and is not upgraded;
R-O2WO-6), and every statement here is class-scoped. The note proposes no label
change.

## Ledger

- **Question.** Prove a realizability/information obstruction for `WSpan(E)`
  itself on an explicit `R2_open` family at budget `C N*`, handling the `lse`
  aggregator and span-`L` windows; or, if not reachable, the sharpest honest
  boundary lemma: which property of `WSpan(E)` the proof needs, why
  `lse`/span-`L` escape, and what additional structure would be needed.

- **Result.** Not reached, and the information route is proved impossible.
  Pair normal form (Thm 2.1): a symmetric `WSpan` score on the pair is
  `Agg(common values + six special values)`, so the candidate dependence is
  the two 3-multisets; exact criterion (Cor 2.2): span `<= L-1` forces the
  multisets equal, span `L` is exactly the multiset comparison. `lse` escapes
  by the exact identity `ell(S)-ell(T) = log(q_S/q_T)`, with
  `q_S-q_T = R(Y_0,Y_{L-1}) P_v(mid)/h`: blind exactly on the ten endpoint
  pairs with `R = 0`, separating on the six with `R != 0` (witness `A v A`,
  null `G v G`). Span `L` escapes every sub-read argument by the audited
  sub-read blindness. No information obstruction is possible: an explicit
  span-`L`, `O(L)`-evaluable endpoint-profile member has per-read
  `KL >= 2 TV^2 = 9.485 x 10^-6`, so the audited necessary condition forces a
  constant below `1/10^10` (escape factors `> 1.1 x 10^11` and
  `> 1.7 x 10^12`). In the window-oracle model, every strictly monotone
  aggregator needs `h` queries per read, `Omega(hL)` for read-once factors
  (Thm 5.1). `O2` stays OPEN.

- **Epistemic class.** Boundary/obstruction note. Proved here: the normal
  form, the criterion, the `lse` consequences, the span boundary, the
  boundary lemma, the no-information-obstruction theorem, the window-oracle
  obstruction, the sub-read boundary. Imported audited: the pair, profile
  equality, the connector law, `TV`, the necessary condition, `(Upoly)`,
  `X5(2)`, sub-read blindness, the `WSpan` definitions and collapse. Finite
  exact: the verifier (86905 checks). No `O2` closure, no general `O(nL)`
  lower bound, no obstruction of the true `lse` member.

- **Assumptions.** Scope lock (joint-input-linear-goal-506.md); exactly
  `epsilon = 1/20`; `L in {400,1000}` for the named family; `u >= 3`; the
  window-oracle model of Definition 5.1 for Theorem 5.1; the word-RAM model of
  the scope lock elsewhere.

- **Evidence.** `docs/research/x10-o2-wspanobstr-506.md`;
  `docs/research/verify_506_x10_o2_wspanobstr.py` (86905 exact checks, 56 MB
  peak); the imported audited notes cited in Section 1.

- **Failed approaches / ruled out (this class).** Span-`<= L-1`
  symmetric-aggregation and entry-dependent-affine members (candidate-index
  blind; audited llrsuper). Sub-read interfaces on the pair (audited
  r2-open). Per-read information obstruction of `WSpan(E)` at `C N*` (this
  note, Thm 4.1: the endpoint member and `lse` clear the threshold). Uniform
  window-oracle `O(L)` realization of the class (this note, Thm 5.1). Not
  retried: the `k <= L-1` profile-factorizing class, the exact-window
  hard-hit class, and naive `O(hL)` LLR evaluation as an `O(nL)` route.

- **Recommended next packet.** Either (1) an `O(L)`-amortized exact evaluator
  for the cyclic product-sum `q_g(Y)` (or a certified bounded-precision
  variant) on a named `R2_open` subclass, with a separation/coverage lemma at
  `C N*`; or (2) a coverage obstruction: a home class containing two truths
  on which a given full-span `WSpan` statistic has identical laws, which
  would rule out a branch without contradicting Thm 4.1. Do not upgrade `O2`
  without the full P-complete + P-sound + certificate + `O(nL)` package.

- **Branch/commit.** `research/506-s50-o2wspanobstr-20261223`, based on
  `origin/optimal-noisy` at `2be85fcb`; the packet commit sits on top of that
  base (this note and its verifier only).
