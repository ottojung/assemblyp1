# One shared certificate verifier and the rebuilt selector composition at 5% (#506, milestone 2)

Status: **research note, new result; independently audited in
`shared-verify-composition-audit-506.md` (`ccfa6fa`): central claims stand,
no fatal error. `VERIFY_u` is `O(nL)` per tag and for the core; the
`(P-complete)`/`(P-sound)` transfer is correct; `C = 2 x 10^15` and
`C_BL = 3 x 10^14` recompute exactly; `t >= 3` follows from `delta <= 1/8`.
Open points: the dense repair-5 `D^2 L` witness is not established (at
`n = 4D`, `K4 > U`); the `+1` integer ceiling in `N_A <= C N*`; a loose `5/4`
step; the near-periodic `R2` concentration/bias item is missing from Theorem
4.6's inline list (present in Sec. 5). `R0`-`R3` below `L = 400` stay
conditional.** Session
49, 2026-12-12, branch `research/506-s49-vshared-20261212`, based on
`origin/optimal-noisy` at `b4810fe`. It (i) applies the audit repairs to
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) and its verifier,
(ii) defines one shared certificate verifier `VERIFY_u` for the audited
branches at 5% and proves it fixed, deterministic and worst-case `O(nL)` on
every input, with per-branch acceptance/rejection, and (iii) rebuilds the
selector composition with an explicit absolute constant. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate; no Lean; no
manuscript change. Milestone 2 is **not** claimed: `X7'`-`X10'` and the named
residual bands remain open (Sec. 5).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The six dense-`R4` audit repairs ([dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md) Sec. 9) | **APPLIED** to the note and its verifier (Sec. 1, source branch `research/506-s49-r4big-20261211`; the note's `G*` with `C0 = 2^42` is used here) |
| 2 | One shared `VERIFY_u`, fixed deterministic, worst-case `O(nL)` on every input | **PROVED here** (Theorem 2.2, from the audited per-tag work bounds) |
| 3 | Every audited branch emits a certificate that the shared verifier accepts under its promise, and malformed certificates are rejected | **PROVED here for the fitting tags** (Sec. 3); two branches do **not** fit (Theorem 3.3) |
| 4 | Branches whose certificate does not fit | **`F*`** and the **short-read branch**: their verifier evaluates `q_g` on all `4^L` words, `Omega(D)` work, not `O(nL)`; the alignment decoder without `V` and every `h`-correct-only route emit no certificate at all |
| 5 | Selector composition on the audited union | **PROVED with `C = 2 x 10^15`** (Theorem 4.4) on `R4 u W_R1 u H_gamma3`, and `C_BL = 3 x 10^14` on `H_V u H_ACAG^bal` at `B = L` (Corollary 4.5) |
| 6 | Selector composition on all truths | **CONDITIONAL** on `X7'`-`X10'`, the `R2` band below the audited tiers, and the near-periodic marginal band and total `>= 2` (Theorem 4.6); none is claimed |
| 7 | Milestone 2 / Lean / manuscript | **NOT CLAIMED / NOT DONE / NOT CHANGED** |

## 1. Dense `R4` repairs (part 1 of the packet)

The repairs are applied in [dense-long-read-sound-506.md](dense-long-read-sound-506.md)
and [verify_506_dense_long_read_sound.py](verify_506_dense_long_read_sound.py):

1. the projection mesh uses its own exponent `a0 = ceil(log2(10^4 n2 D))`,
   not the Bernstein exponent `a = u + 2L + 8`; the rounding error is
   `sqrt(D) 2^{-a0} <= 1/(10^4 n2) <= eps = 1/(100 n2)` and
   `a0 = O(log n)` under `D <= n/4`;
2. `N* >= 1` is justified before `s <= N* + 1 <= 2N*` (no reads cannot
   separate the rotation classes `A^{L-1}C` and `A^{L-1}G`, both in
   `C_506`);
3. the `B = L` case is explicit: the reconstructible prefix is the
   singleton `{h}`, `#553`'s per-pair bound is vacuous there and the
   row-sum certificate is trivial;
4. `c` is passed sparsely (support at most `|g|`), so `VERIFY_u` is
   `O(nL)` on every input including `D >> n`, and the text says
   "accepts every emitted pair", not "exactly";
5. the `F*` work witness is corrected: `K <= 2L V^{L/2}` gives
   `4^L/K^4 >= (4/V^2)^L/(16 L^4)` (factor `16`), and
   `nL >= C_U 64^4 K^4 u` gives the opposite direction
   `D/(nL) <= D/(C_U 64^4 K^4 u)` (at `n = 4D`, `D/(nL) = 1/(4L)`); the
   divergence conclusion is carried by the verifier's `D^2 L` term;
6. Remark 8.2 gives the precise reason (the per-truth `C_0 N*(B,L,2^{-u})`
   threshold versus the equal-`n` coupling of Theorem 3.3');
7. the verdict table and the ledger question say every `L >= 2`, the
   powers have `O(L)` bits, and `K >= 6L/5` is direct for `L <= 6` plus
   `V^7 >= (6/5)^2` for `L >= 7`.

The verifier prints `dense-long-read soundness checks passed (58803 checks)`.
No new claim is made in that note beyond the repairs.

## 2. The shared verifier

### 2.1 Certificate format

A certificate is `C = (tag, g, c, payload)`, with `tag` one of the ten
integers below, `g` the output word as a circular word over `{A,C,G,T}`, and
`c` its `L`-window multiset in sparse form. The tag names a fixed check
`check_tag`; the branch that produces the certificate is the one whose tag
it carries. The `(g,c)` part is the **shared core** and every tag carries it.

| tag | name | branch / source | tag check after the core (source) |
|---|---|---|---|
| 0 | `STRUCT` | `G*` ([dense-long-read-sound-506.md](dense-long-read-sound-506.md) Sec. 2) | none: the core is the check (proved here, Lemma 2.1) |
| 1 | `R1` | `B_R1*` ([r1-length-composite-506.md](r1-length-composite-506.md) Sec. 3.4) | the audited block test |
| 2 | `R2-A` | `B*` ([r2-length-composite-506.md](r2-length-composite-506.md) Sec. 3.4) | the audited block test, `Bcap` 1000, `WinSep` |
| 3 | `R2-B` | `B_gamma` ([r2-gamma-band-506.md](r2-gamma-band-506.md) Sec. 3.1) | `Bcap` 4000, `Sep_{7/20}` |
| 4 | `R2-C` | `B_gamma2` ([r2-low-distance-506.md](r2-low-distance-506.md) Sec. 3) | `Sep_{8/25}`, `m'` guard 6000 |
| 5 | `R2-D` | `B_gamma3` ([r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 3.1) | tiered `Sep`, piecewise `Bcap` |
| 6 | `NP` | near-periodic ([near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md) Sec. 2.4) | one-defect structure `(h*,V,c_0,a)` |
| 7 | `ACAG` | blocks ([full-read-blocks-506.md](full-read-blocks-506.md) Sec. 5) | spectrum parse, pair vector, balance, uniqueness |
| 8 | `EULER` | dispatch ([full-read-dispatch-506.md](full-read-dispatch-506.md) Sec. 3) | estimated `k_s`-mer spectrum has the unique realization `g` |
| 9 | `ALIGN` | alignment `V` ([alignment-promise-check-506.md](alignment-promise-check-506.md) Sec. 2) | spectrum match plus `R1` rigidity |

`tag = COORD` (the all-window coordinate test of `F*` and of the
short-read branch) is deliberately **not** in the set; Sec. 3.3 proves why
it cannot be.

Payloads (source facts, from the cited notes): `R1`/`R2-A`-`R2-D` carry the
block index `b*`, `J`, `m_A`, `m'`, the majorities `M_1..M_J`, the cluster
assignment of the first `m_A` `A`-reads, and the `m'` simulated reads;
`ACAG` carries `(L, m_2, m_4, S_A, s*, (qhat_j))`; `ALIGN` carries the
estimated `k_s`-mer spectrum `D_hat`; `NP` carries `(h*, V, c_0, a)`;
`EULER` carries the estimated `k_s`-mer spectrum; `STRUCT` carries `(g,c)`
only.

### 2.2 Definition of `VERIFY_u`

`VERIFY_u(C, Y_1..Y_n, L)`, for an integer `u >= 3`, is the following fixed
deterministic predicate:

1. **Envelope, saturated, before any payload read.** Reject unless
   `L >= 2`, `n >= L`, `C = (tag, g, c, payload)` with `tag` in `{0,...,9}`,
   `g` a circular word with `L <= |g| <= n+L+1`, `c` sparse with support at
   most `|g|`, and every encoded length/count field at most `n+L+1`.
2. **Shared core.** Accept the core iff `c` is the length-`L` window
   multiset of `g` (Lemma 2.1); otherwise reject.
3. **Dispatch.** Run `check_tag(g, c, payload, Y_1..Y_n, L)` with the
   branch's own saturated header checks first (each audited check already
   starts with them). Accept iff `check_tag` accepts.

There is no other input: no branch identity, no `B`, no `h`, no coins. The
reads are used only inside the tag checks that use them (the core and `NP`
use only `n`). Adding the core to a branch's certificate costs `O(|g| L)`
and changes neither its output event nor its acceptance by its own check.

**Lemma 2.1 (`STRUCT`).** For `n >= L >= 2`, `L <= |g| <= n+L+1`, and `c`
a sparse list of `(w,m)` pairs (`w in {A,C,G,T}^L`, `m >= 1` integer, no
repeated `w`, support at most `|g|`, `sum m = |g|`): `check_STRUCT`
accepts iff `c` is the length-`L` window multiset of `g`. It runs in
`O(|g| L)` time and `O(|g| L)` bits.

*Proof.* The verifier slides the `L`-window over `g` (`|g|` windows, each
hashed/compared in `O(L)`), builds the multiset, and compares it entry by
entry with the sparse list (at most `|g|` entries). Equality of multisets
is exactly `c` being the window multiset. A dense `4^L` vector is never
materialised. `[]`

### 2.3 Work

**Theorem 2.2.** `VERIFY_u` is a fixed deterministic predicate and runs in
worst-case `O(nL)` word-RAM work on **every** input `(C, Y_1..Y_n, L)`.

*Proof.* Fix the input. If `n < L` or the envelope fails, step 1 rejects in
`O(1)` after reading the header. Hence assume `n >= L`, so `|g| <= n+L+1`
gives

```
|g| L <= (n+L+1) L = nL + L^2 + L <= 2nL + n <= 3nL     (L <= n).
```

The core runs once for every tag: `O(|g| L) = O(nL)` by Lemma 2.1 and the
display. The tag checks add:
*Tag 0:* nothing.
*Tags 1-5:* the audited work sections of the cited notes: every field length
is checked against the header before the payload is read
(`J <= Bcap`, `m_A <= N_A`, `m' J <= n_b`, all `<= n`), and each remaining
loop is `O(nL)`; `J^2 L <= Bcap^2 L <= nL` under `Bcap^4 <= nL/u` and
`n >= L`. These are the audited bounds of `B_R1*`, `B*`, `B_gamma`,
`B_gamma2`, `B_gamma3` at their stated scopes.
*Tag 6:* `O(L)` ([near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
Sec. 2.4), and `L <= n`.
*Tag 7:* `O(nL)` ([full-read-blocks-506.md](full-read-blocks-506.md) Sec. 5,
audited).
*Tag 8:* `O(nL)` with the dispatch work guard
([full-read-dispatch-506.md](full-read-dispatch-506.md) Sec. 3, audited).
*Tag 9:* `O(nL)` for every `n >= 1`
([alignment-promise-check-506.md](alignment-promise-check-506.md) Sec. 2,
audited).
A constant number of tags, each `O(nL)`, and the dispatch itself is `O(1)`.
`[]`

**No soundness is assumed of `VERIFY_u`** (Definition V): acceptance does
not imply that `g` is a rotation of the truth. That remains each branch's
`(P-sound)` clause.

### 2.4 Why a multiplexer rather than one structural check

The structural core alone is already a valid Definition-V verifier (tag 0):
it accepts every `(g, spectrum(g))` in `O(nL)`. But it carries no branch's
soundness proof. Each audited `(P-sound)` clause is a statement about that
branch's own statistical check (a block purity test, a spectrum-rigidity
test, an alignment test); replacing the check by the weaker structural one
would not preserve the clause, and the branch would have to reprove
soundness from scratch. The multiplexer keeps each audited check exactly,
under a tag that the branch's own code fixes, so that `(P-complete)` and
`(P-sound)` transfer verbatim (Corollary 3.2), while the shared envelope and
the shared `(g,c)` core are checked once for all of them. It is one fixed
deterministic predicate, as Definition V requires.

A single non-multiplexed check that would replace all tags is exactly the
open shared self-check of [composition3-promise-506.md](composition3-promise-506.md)
Sec. 7.2 item 1: it needs a proved `B`-scaled separation lemma (the score
route fails, [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
Sec. 6). This note does not supply it; that is why the multiplexer keeps the
per-branch audited checks instead.

## 3. Branch certificates

### 3.0 The home classes (source facts)

```
W_R1      = {S in C_506 : L >= 400, L < |S| < 6L/5,
             Hamming(W_x,W_y) >= 2L/5-1 for all x != y}
W_band    = {S in C_506 : L >= 400, 6L/5 <= |S| < K, WinSep(2/5-1/L)}
W_band^(a)= {S in R2 : L >= 400, dmin(S) >= a L - 1}      (a = 7/20, 8/25, 2/5)
H_gamma3  = {S in R2 : (400 <= L < 1000 and dmin >= 8L/25-1)
                    or (1000 <= L < 4000 and dmin >= 29L/100-1)
                    or (L >= 4000 and dmin >= 13L/50-1)}
R2_open   = R2 \ H_gamma3
          = {400 <= L < 1000, dmin < 8L/25-1}
          u {1000 <= L < 4000, dmin < 29L/100-1}
          u {L >= 4000, dmin < 13L/50-1}
H_V       = ((H) cap R1 cap {L >= 100}) u {S : L <= 9}
H_q^NP    = {S : S_x = V_{x mod q} off exactly one position,
             V of minimal cyclic period q, q | L, 2q <= L,
             q <= sqrt(L/ln L), L >= 2000}
```

`WinSep(2/5-1/L)` is `Hamming >= 2L/5-1`, `dmin` is the minimum pairwise
Hamming distance of the `L`-windows, and `(H)` is the alignment hypothesis
of [full-read-dispatch-506.md](full-read-dispatch-506.md) Sec. 2. The
sources are the notes cited in Sec. 3.1; the definitions are quoted, not new.

### 3.1 The audited branches and their interfaces

"Full" means both `(P-complete)` on the home class and `(P-sound)` for every
truth `|S| <= B`; "slice" means `(P-sound)` only for `|S| = L`. All rows are
at exactly `epsilon = 1/20`, audited on `origin/optimal-noisy`.

| Branch | Home class | `N_q` | `C_0` | `c_q` | Tag | Status |
|---|---|---|---|---|---|---|
| `G*` | `R4` | `2^42 N*` | `2^42` | `2^42` | 0 | full ([dense-long-read-sound-506.md](dense-long-read-sound-506.md) Thms 5.1, 6.1) |
| `B_R1*` | `W_R1` | `ceil(1536 B^4(u+1)/L)` | `10^8` | `215040000` | 1 | full ([r1-length-composite-506.md](r1-length-composite-506.md) Thm 7.1) |
| `B*` | `W_band` | `ceil(1536 B^4(u+1)/L)` | `10^8` | `215040000` | 2 | full ([r2-length-composite-506.md](r2-length-composite-506.md) Thm 7.1) |
| `B_gamma` | `W_band^(7/20)` | `ceil(6144 B^4(u+1)/L)` | `10^9` | `860160000` | 3 | full ([r2-gamma-band-506.md](r2-gamma-band-506.md) Thm 3.2) |
| `B_gamma2` | `W_band^(8/25)` | `ceil(30000 B^4(u+1)/L)` | `10^10` | `4200000000` | 4 | full ([r2-low-distance-506.md](r2-low-distance-506.md) Thm 4.2) |
| `B_gamma3` | `H_gamma3` | piecewise `C_tier B^4(u+1)/L` | `10^13` | `1.4 x 10^13` | 5 | full ([r2-low-distance-next-506.md](r2-low-distance-next-506.md) Thm 3.3) |
| `V`-branch | `H_V` | `ceil(14000 L(u+1+ln L))` | `2 x 10^12` | `2 x 10^12` | 9 | `(P-complete)` on `H_V`, `(P-sound)` on the `B=L` class only ([alignment-promise-check-506.md](alignment-promise-check-506.md) Thms 3.2, 4.1) |
| ACAG | balanced four-block | `24000 L(u+ln L)` | `2.4 x 10^12` | `2.4 x 10^12` | 7 | slice; full refuted ([full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) Thm A) |
| Euler | `R1` | `~14000 L(u+2+ln L)` | `>= 1.4 x 10^12` | `~2.4 x 10^12` | 8 | slice; full refuted ([full-read-length-guard-506.md](full-read-length-guard-506.md) Thm 5) |
| near-periodic | `H_q` (near-periodic) | `3150 L(u+ln L)` | `3.31 x 10^10` (decline) | `3.15 x 10^11` | 6 | complete on `H_q`; sound partial under `(H-GAP)` |

`H_gamma3` contains `W_band^(8/25)`, `W_band^(7/20)` and `W_band`
([r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 3), so one
`R2` branch (`B_gamma3`) covers the three lower tiers; they remain valid
separate branches.

Every row is from a note that is independently audited on
`origin/optimal-noisy` (the note's status line names its audit; several
audits record repairs, which are at the statements quoted here). The
`N_q`, `C_0`, `c_q` entries are quoted from those notes, not recomputed
here except in the finite checks of Sec. 6.

### 3.2 Acceptance

**Theorem 3.1 (fitting branches emit accepted certificates).** For each
branch `q` with a tag in the table, on every run in which `out_q` returns
`(g,C)`:

1. `C = (tag_q, g, c, payload)` with `tag_q` the branch's fixed tag and
   `c` the sparse `L`-window multiset of `g`;
2. `check_{tag_q}(g, c, payload, Y, L)` accepts;
3. hence `VERIFY_u(C, Y, L)` accepts.

*Proof.* Item 1 is a property of the branch's fixed output format: the
certificate is built by the branch's code, no branch chooses its tag from
the reads, and the branch appends `c = spectrum(g)` (computable in
`O(|g| L)` from the word it already outputs). Item 2 is exactly the
branch's own verifier predicate: for `G*` it is Lemma 2.1 because `g_H`
is an Euler spelling of `c_H`, so the window multiset of `g_H` is `c_H`;
for the others it is their audited `VERIFY_u`, which their `(P-complete)`
theorems say accepts every returned certificate. Item 3 is the definition
of `VERIFY_u` (Sec. 2.2) with `check_tag` = the branch's `VERIFY_u`. `[]`

**Corollary 3.2 (`(P-complete)` transfers).** A branch that is
`(P-complete)` under its own `VERIFY_u` is `(P-complete)` under the shared
`VERIFY_u` with the same `H_q`, `N_q`, `c_q`: the output event and the
accepted-certificate event are the same run event by Theorem 3.1.

`(P-sound)` transfers in the same way: for a fixed branch `q` that always
tags its output `tag_q`, the event "`VERIFY_u` accepts a wrong `(g,C)` from
`out_q`" is contained in the event "`check_{tag_q}` accepts a wrong
`(g,C)` from `out_q`", which is the event bounded by the branch's audited
`(P-sound)`. This does **not** extend to other branches' tags; each branch
keeps its own clause.

**The "otherwise" direction.** If `check_tag` rejects the payload, or the
envelope fails, `VERIFY_u` rejects; if a branch abstains, nothing is
emitted; if a route has no certificate interface, it never emits. But
`VERIFY_u` does **not** reject a wrong word that passes its tag check:
Definition V assumes no soundness of the verifier. So the "otherwise" is
exactly rejection of malformed certificates or non-emission, not rejection
of wrong words; wrong words are controlled only by each branch's
`(P-sound)` clause.

### 3.3 Branches that do not fit

**Theorem 3.3 (non-fitting certificates).**

1. `F*` ([short-read-long-genome-final-506.md](short-read-long-genome-final-506.md))
   and the short-read branch
   ([short-read-branch-506.md](short-read-branch-506.md)) do not fit any
   `O(nL)`-uniform tag.
2. The alignment decoder `A_al` without `V`, and every route that is only
   `h`-correct (bounded rotation, separated full read, two-defect,
   `k`-mer decoder subclasses, `Clust` variants), emits no certificate at
   all.

*Proof.* (1) Both verifiers contain the coordinate test: for every
`y in {A,C,G,T}^L`, compare `N_y` with `n q_g(y)` within
`A sqrt(n q_g(y)) + A^2` (`F*` Sec. 1.5; short-read branch Sec. 3.2).
The predicate quantifies over all `D = 4^L` words `y`; as specified it
evaluates each of the `D` inequalities, so even with `q_g` precomputed it
reads `D` values: `Omega(D)` word operations (no shortcut is proved, and
the notes' own accounting is the `D`-dependent one below). At
`n = L` (a legal input: `L >= 2`, `n >= L`), `nL = L^2` while
`4^L > L^2` for every `L >= 2` (induction: `4 > 1` at `L = 2`, and
`4^{L+1} = 4 * 4^L > 4 L^2 >= (L+1)^2`). Hence the verifier is not
`O(nL)` on every input, and its hidden constant grows with `L`. Computing
`q_g` itself is an application of the `D`-by-`D` channel tensor
(`O(D^2 L)`, or `O(D |g| L)` directly), which is also not `O(nL)` at
`n = L`. This is a statement about these verifier designs, not a lower
bound against all possible verifiers: the structural tag 0 is an
`O(nL)` alternative for the `(g,c)` part, but it does not carry the
coordinate test on which these branches' `(P-sound)` proofs rest.
(2) These routes return a word, not a pair `(g,C)` with a certificate
check; without a certificate there is nothing to verify, so they never
emit. `[]`

**What fits and what does not.** Tags 0-9 fit. `COORD` does not. A branch
with no certificate never emits. The ACAG and Euler branches fit the
verifier but have no full `(P-sound)` (one is refuted by
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md), the
other by [full-read-length-guard-506.md](full-read-length-guard-506.md)),
so they are not scheduled in the composition below. The near-periodic
branch fits and is complete on `H_q`, but its `(P-sound)` is only partial
(Sec. 5).

## 4. The rebuilt selector composition

### 4.1 The estimator

The estimator is the selector of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 2.2 with
the family `F` of Sec. 4.2 below and the shared `VERIFY_u` of Sec. 2:
one pass of dispatch arithmetic from `n, L, delta`, all gated branches on
the same reads, then the first certificate in a fixed order that
`VERIFY_u` accepts, else the default `A^L`. The selector is
`X3'` ([composition3-promise-506.md](composition3-promise-506.md) Sec. 3.3,
audited): with `k = |F|`, `s = ceil(log2(k+1))`, `u = ti+s`, the error is at
most `(k+1)2^-u <= 2^-t = delta` and the work is `O(k n L) = O(nL)`.

The dispatch ceiling uses one constant `G = 10^9`:
`U = max{u0 in [0,n+L+1] : G u0^4 ti <= nL}`. Every `B > L` branch has
`N_q <= G B^4 t/L` (Sec. 4.3), and the `B = L` gate uses `G_= = 10^5`:
`n >= G_= L(ti+b)`.

### 4.2 The family and its constants

*Audited, unconditional:* `G*` (R4), `B_R1*` (`W_R1`), `B_gamma3`
(`H_gamma3`). `k = 3`, `s = 2`, `u = ti+2`.

*Conditionally added:* one branch each for `X7'` (R3), `X8'` on the
`R2` band below `H_gamma3`, `X9'` on `R1 \ W_R1`, `X10'` (R0), and the
near-periodic route at `B = L`. With these, `k <= 8` and `s <= 4`.

The `V`-branch of tag 9 and the `B = L` branches of tags 7-8 are not
scheduled in Theorem 4.4: their `(P-sound)` is proved only on the slice
`|S| = L`, while the selector's union bound charges every scheduled branch
at the actual truth, including truths with `|S| > L`. They are usable only
in a composition restricted to `|S| = L`, which is Corollary 4.5 (and the
full `B = L` problem is `X10'`, open).

The numerical envelope used for `C` (satisfied by every audited branch):

```
C_0,q <= 1.4 x 10^13,   c_q <= 1.4 x 10^13,
G' <= 10^9 (B > L branch scale coefficients),   G_= <= 10^5.
```

### 4.3 The explicit constant

**Lemma 4.1.** `C = 2 x 10^15` satisfies

```
C >= max{ 1, 10^8, 125 C_0,q, 125 c_q for every q in F,
           (4/3) G / c_B,  4 G_= / c_= }
```

with `c_B = 1/52500`, `c_= = 10^-8`, `G = 10^9`, `G_= = 10^5`.

*Proof.* Exact arithmetic (checked in
[verify_506_shared_verify_composition.py](verify_506_shared_verify_composition.py)
block A):

```
125 * 1.4e13 = 1.75e15 <= 2e15,
(4/3) * 1e9 * 52500 = 7e13 <= 2e15,
4 * 1e5 * 1e8 = 4e13 <= 2e15,
10^8 <= 2e15,  1 <= 2e15.
```

`[]`

**Lemma 4.2 (dispatch and read counts).** Under `n >= C N*(B,L,delta)` with
`C = 2 x 10^15`:

1. if `B > L` then `U >= B`;
2. every scheduled `q` has `N_q(B,L,u) <= n` and
   `C_0,q N*(B,L,2^-u) <= n`;
3. if `B = L` then the `B = L` gate `n >= G_= L(ti+b)` holds.

*Proof.* First `n >= L` and `n >= t` in both cases: for `B > L`,
`n >= C N* >= C c_B L^3 t >= L` and `>= t` since `C c_B L^3 >= 1`; for
`B = L`, `n >= C c_= L(t+ln L) >= L` and `>= t`. Hence both guards of
Sec. 4.1 (`n >= L`, `t <= n`) are inactive.
(1) `X1'(3)`: `C c_B = 2e15/52500 = 3.81 x 10^10 >= (4/3)G =
1.33 x 10^9`, and `n >= C N* >= C c_B B^4 t/L`.
(2) For a `c_q` branch, `X2'(c)` gives
`N_q <= c_q N*(B,L,2^-u) <= c_q 5^{ceil((u-t)/2)} N*(B,L,t)` with
`u-t <= 6`, so the factor is at most `125`, and `125 c_q <= C`. For a
`G`-branch, `N_q <= G B^4 ti/L <= G U^4 ti/L <= n` by (1) and the
definition of `U`. For `C_0,q`, the same `125 C_0,q <= C` bound.
(3) `X5(4)`: `N* >= c_= L(t+ln L)`, so
`n >= C c_= L(t+ln L) = 2 x 10^7 L(t+ln L) >= 10^5 L(ti+b)` because
`ti+b <= (t+1)+b <= 4(t+ln L)` for `t >= 3`, `L >= 2`
(`b = ceil(log2 L) <= 3 ln L`). `[]`

### 4.4 The composition on the audited union

**Theorem 4.4 (unconditional on `U_aud`).** Let
`U_aud = R4 u W_R1 u H_gamma3`. For every `L >= 2`, `B >= L`,
`0 < delta <= 1/8`, every `S in C_506` with `|S| <= B` and `S in U_aud`, and
every `n >= C N*(B,L,delta)` with `C = 2 x 10^15`, the estimator of
Sec. 4.1 with the three audited branches satisfies

```
Pr[ A is not a rotation of S ] <= delta,
```

in worst-case `O(nL)` word-RAM time.

*Proof.* `t = log2(1/delta) >= 3`, `ti = ceil(max(3,t))`, `s = 2`,
`u = ti+2`. Guards are inactive by Lemma 4.2 and `X1'`; let `q*` be a branch
with `S in H_{q*}` (`G*` on `R4`, `B_R1*` on `W_R1`, `B_gamma3` on
`H_gamma3`). By Lemma 4.2(2) and `X1'` the designated branch is scheduled
and affordable. The selector errs only if some scheduled branch returns a
wrong verified word or `q*` fails to return a verified rotation. By
`(P-sound)` (Theorem 3.1 and Corollary 3.2, each branch at the true
`(S,B,n,u)`) the first has probability at most `k 2^-u`; by
`(P-complete)` the second has probability at most `2^-u`. Total
`(k+1)2^-u = 4 * 2^-u = 2^{-(u-2)} = 2^-ti <= 2^-t = delta`. Work is
`k` branches plus `k` verifications, `O(nL)` by Theorem 2.2. `[]`

### 4.5 The `B = L` slice

At `B = L` every truth has `h = L`, so a branch whose `(P-sound)` is proved
on the slice `{|S| = L}` is fully sound for this composition. The fitting
ones are the `V`-branch (full `B=L` class) and the ACAG branch (slice).

**Corollary 4.5 (`B = L`).** Let `B = L`, `0 < delta <= 1/8`, and
`S in H_V u H_ACAG^bal`. At `n >= C_BL N*(L,L,delta)` with
`C_BL = 3 x 10^14`, the selector of Sec. 4.1 with the two branches
`{V, ACAG}` returns a rotation of `S` with probability at least
`1 - delta`, in `O(nL)` work.

*Proof.* `k = 2`, `s = 2`, `u = ti+2`. `G_= = 10^5` and
`4 G_= / c_= = 4 x 10^13 <= 3 x 10^14`; `125 * 2.4 x 10^12 = 3 x 10^14`;
`(4/3) G / c_B` does not arise at `B = L`. Each branch's `(P-sound)` on the
slice applies to every truth of the composition (`h = L`), and `(P-complete)`
supplies a verified rotation for `q*`. The union bound is
`(k+1)2^-u <= 2^-t` as in Theorem 4.4. `[]`

This is a partial result on `R0`, not `X10'`: `H_V u H_ACAG^bal` is a
proper subset of `R0`.

### 4.6 The composition on all truths, conditional

**Theorem 4.6 (conditional completion).** Assume the following obligations
are supplied by branches fitting the shared verifier, with constants in the
envelope of Sec. 4.2:

* `X7'`: `(P-complete)` and `(P-sound)` on the full `R3` home class;
* `X8'`: `(P-complete)` and `(P-sound)` on the `R2` band below the audited
  tiers, `R2 \ H_gamma3` (`R2_open` of
  [r2-low-distance-next-506.md](r2-low-distance-next-506.md) Sec. 6);
* `X9'`: `(P-complete)` and `(P-sound)` on `R1 \ W_R1` (including `L < 400`);
* `X10'`: `(P-complete)` and `(P-sound)` on `R0`. (The near-periodic route
  contributes only `H_q subset R0`; its **marginal band** and **total
  `>= 2`** cases are the remaining `(P-sound)` pieces of that route, listed
  for completeness. Closing them does not replace `X10'` on `R0 \ H_q`.)

Then the estimator of Sec. 4.1 satisfies `N_A <= C N*` with `C = 2 x 10^15`,
uniformly in `B >= L` and `0 < delta <= 1/8`, in `O(nL)` work.

*Proof.* The five home classes `R0`-`R4` partition `{h >= L}` (`X4`);
`G*` covers `R4`, `B_R1*` covers `W_R1 subset R1`, `B_gamma3` covers
`H_gamma3 subset R2`, the assumed branches cover the complements in `R1`,
`R2`, plus `R3` and `R0`. So every `S in C_506` lies in some scheduled home
class. `k <= 9`, `s = ceil(log2 10) = 4`, `u = ti+4 <= t+5`,
`5^{ceil((u-t)/2)} <= 5^3 = 125`, and `(k+1)2^-u <= 2^-t` because
`2^4 = 16 >= 10`. Lemmas 4.1-4.2 hold with `s = 4` (the `125` factor is
unchanged), and the proof of Theorem 4.4 repeats. `[]`

No obligation in Theorem 4.6 is proved here; it is a conditional
implication, exactly as `Theorem 3.1''` of
[composition3-promise-506.md](composition3-promise-506.md).

## 5. What remains (honest list)

* **`X7'`** (`R3`): no correct general branch; `(P-sound)` open.
* **`X8'`** (`R2`): `H_gamma3` is covered; the band below it
  (`R2_open`) is open, as is a general decoder there.
* **`X9'`** (`R1`): `W_R1` is covered; `R1 \ W_R1` and all `L < 400` `R1`
  are open.
* **`X10'`** (`R0`): only slices are proved; no `O(nL)` decoder for all
  primitive length-`L` words, and full `(P-sound)` is open. The dispatch
  Euler and ACAG branches are refuted in full.
* **Near-periodic:** the marginal band, the high-frequency total `>= 2`
  case, the `R2` concentration/bias control, and full `(P-sound)` are open.
* **`L < 400`:** the short-read branch is not `O(nL)`-uniform (Theorem
  3.3), so `R0`-`R3` at `L < 400` are covered here only by the conditional
  `X7'`-`X10'` routes.
* **The shared verifier is not sound by itself.** `VERIFY_u` cannot
  replace any branch's `(P-sound)`; the `STRUCT` tag accepts every
  spectrum-consistent word, including wrong ones.
* **Lean:** nothing here is formalized. **Manuscript:** unchanged.
* **Audit:** this note and its verifier have not been independently
  audited.

## 6. Finite verifier

`python3 docs/research/verify_506_shared_verify_composition.py` (standard
library only, exact integers and `Fraction`s; one clearly labelled seeded
Monte Carlo block that is corroboration only) checks:

* **A** the constant bookkeeping of Lemma 4.1 exactly, and each audited
  branch's `C_0, c_q` against the envelope;
* **B** the union-bound arithmetic `(k+1)2^{-(ti+s)} <= 2^{-t}` for
  `k = 4..16`, `t >= 3`, and `5^{ceil((u-t)/2)} <= 125`;
* **C** the envelope `|g| L <= 3nL` when `n >= L`, and the read-count
  inequalities with the exact constants;
* **D** the `STRUCT` verifier on exhaustive small cases: for `L = 2,3`
  and every word up to length `6`, the sparse spectrum is accepted and
  every single-count perturbation is rejected;
* **E** the non-fit arithmetic: `4^L > L^2` for `L = 2..200`, so the
  coordinate test is not `O(nL)` at `n = L`;
* **F** `N* >= 1` / the `B = L` singleton prefix in exhaustive small cases
  (`A^{L-1}C` and `A^{L-1}G` are distinct singleton-fibre classes; every
  primitive `h = L` truth has a unique class for `L <= 6`);
* **G** the regime partition and the two-element dispatch counterexample of
  `X1'` (the `4/3` factor);
* **H** a labelled Monte Carlo corroboration of the `STRUCT` acceptance on
  random words (seeded; load-bearing for nothing).

The script checks finite arithmetic and small instances; the analytical
steps are the proofs above and the audited branch theorems.

## Ledger

* **Question.** Can the audited 5% branches share one fixed `O(nL)`
  verifier, which of their certificates fit it, and does the selector
  composition then give `N_A <= C N*` with an explicit absolute `C` on the
  union of the audited branch domains, and conditionally on the named open
  obligations?
* **Result.** Yes to the shared verifier: the multiplexed `VERIFY_u` of
  Sec. 2 is fixed, deterministic and `O(nL)` on every input, and the
  fitting branches emit accepted certificates under their promises. `F*`
  and the short-read branch do not fit (their all-window coordinate test is
  `Omega(4^L)`, not `O(nL)`), and the certificate-less routes never emit.
  The composition on `R4 u W_R1 u H_gamma3` is proved with
  `C = 2 x 10^15`; the all-truth composition is conditional on
  `X7'`-`X10'`, the `R2` band below `H_gamma3`, and the near-periodic
  marginal band and total `>= 2`. The dense `R4` note's audit repairs are
  applied.
* **Epistemic class.** New analytical proofs (verifier, transfer lemmas,
  composition) conditional on audited branch theorems and audited source
  facts; exact finite computations in the companion script; one labelled
  Monte Carlo corroboration. Not a Lean result, not an audit, not milestone
  2, no lower bound.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*` with a
  comparator that knows `B` but not `h`; `t >= 3`; Definition P with
  Definition V; the audited branch statements at their corrected scopes;
  the `k <= 16` design cap with every scheduled call enumerated.
* **Evidence.** The proofs of Secs. 2-4; the audited notes of Sec. 3.1;
  the repaired [dense-long-read-sound-506.md](dense-long-read-sound-506.md);
  [verify_506_shared_verify_composition.py](verify_506_shared_verify_composition.py).
* **Failed approaches.** One structural-only verifier for every branch:
  it loses every branch whose `(P-sound)` rests on its own statistical
  check (all except `G*`). The all-window coordinate test as a shared
  `O(nL)` check: it is `Omega(4^L)` (Theorem 3.3). Treating `h`-correctness
  as a certificate. Scheduling the refuted `B = L` branches for all truths.
  Claiming the uniform `B > L` upper bound `X5(5)`; it is not needed.
* **Recommended next packet.** (i) Independent audit of this note,
  especially Theorem 2.2's per-tag work and Theorem 4.4's constants.
  (ii) `X7'`/`X9'`/`X10'` branch work with certificates fitting the shared
  verifier. (iii) The `R2` residual band below `H_gamma3`. (iv) The
  near-periodic marginal band and total `>= 2`.
* **Branch and commit.** `research/506-s49-vshared-20261212`, based on
  `origin/optimal-noisy` at `b4810fe`; the dense repairs are commit
  `dff8e52`; this note and its verifier are committed on the branch
  (signed).
