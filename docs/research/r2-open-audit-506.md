# Independent audit of `r2-open-506.md`: `R2_open` nonemptiness and the sub-read obstruction (#506 milestone 2, `X8'`, exactly `epsilon = 1/20`)

Status: **research audit note.** Session 50, 2026-12-15, branch
`research/506-s50-r2openaudit-20261215`, based on
`origin/research/506-s50-r2open-20261215` at `0beb9867`, itself based on
`origin/optimal-noisy` at `e2d20e06`. Exactly `epsilon = 1/20` symmetric
substitution throughout; no other noise rate is considered. No Lean, no
manuscript change, no milestone completion.
**`(SUP')` on `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.**

This note audits [r2-open-506.md](r2-open-506.md) and its companion
[verify_506_r2_open.py](verify_506_r2_open.py), packet O2 of
[m2-gap-map-506.md](m2-gap-map-506.md), against the scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). The
audited note was written by another worker; I wrote none of it and did not
have its author's context. The audit is independent in the sense that every
finite claim was recomputed by a separate checker
([verify_506_r2_open_audit.py](verify_506_r2_open_audit.py)) and every
analytical step was re-derived. Agreement between a worker and an audit is
not a promotion of a claim to a stronger epistemic class.

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[m2-gap-map-506.md](m2-gap-map-506.md) §O2,
[composition3-promise-506.md](composition3-promise-506.md) §1 and §3.2,
[r2-mass-506.md](r2-mass-506.md) §4 with
[r2-mass-audit-506.md](r2-mass-audit-506.md),
[r2-mass-fp-506.md](r2-mass-fp-506.md) §4 and §7 with
[r2-mass-fp-audit-506.md](r2-mass-fp-audit-506.md),
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
§1.4, [r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md) and
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md).

Companion checker:
[verify_506_r2_open_audit.py](verify_506_r2_open_audit.py) (standard library
only; exact integers and `Fraction`s; no floating point in any decision; no
randomness; 205 exact checks in about 20 seconds). It checks finite
instances and exact arithmetic only; it checks no analytical proof.

## 0. Verdicts, in packet order

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | Re-prove `R2_open` nonemptiness (family `A^{h-1}C`) and `S, T in R2_open` | **PASS** | R3 (wording and a scope restriction in Theorem 2.2) |
| 2 | Re-prove the sub-read obstruction: precise definition, randomized/adaptive transfer, joint laws over `n` reads | **FAIL as stated; PASS with repair** | R1 (Definition 3.1, Theorem 3.1, Theorem 3.2, Corollary 3.3) |
| 3 | Recompute `TV(q_S,q_T)` exactly and re-derive the `345` bound | **PASS** | R2 (the frontier is necessary for `m`-full-read branches only, and is not tight) |
| 4 | Check "no branch, no shrinkage, O2 OPEN", the imports at audited scope, strength and non-vacuity | **PASS** | R3 (the "stronger" comparison), R4 (a finite-check instance) |

The counts stated by the note (65 checks, about 8 seconds) are correct for
its verifier; the count is unchanged after R4.

## 1. Item 1: the residual is nonempty and hosts the pair (PASS)

### 1.1 The explicit pair is in `R2_open` (Theorem 2.1)

The membership `S, T in C_506 cap R2` at `L = 400`, `h = 1200` is
[r2-mass-506.md](r2-mass-506.md) Theorem 4.2 items 3-4, audited in
[r2-mass-audit-506.md](r2-mass-audit-506.md) item 3b **PASS with repair**:
the `R2` certificate must use `h^2 < L^2 V^L` (not `(h-1)^2`). The audited
note's verifier uses exactly the integer form
`h^2 3136^L < L^2 3307^L`, which I recomputed independently; `K(400) > 1200`
also follows from the exact integer `K` in my checker.

For `R2_open` the note needs `dmin < 8L/25 - 1 = 127` (tier A, `L = 400`).
Its proof is the connector argument: for every `i in [0, L-2)`, the windows
at `i` and `i + L` are `v[i:] AC v[:i]` and `v[i:] GT v[:i]` (and conversely
`GT`/`AC` for `T`), so they differ in exactly the two connector letters. I
checked this for all `398` values of `i` and both words: the Hamming distance
is exactly `2` in every case. The exact minimum is `dmin(S) = dmin(T) = 2`
(finite, recomputed), and `2 < 127`. Since `W_band` requires
`dmin >= 2L/5 - 1 = 159` at `L = 400`, and `H_gamma3` requires
`dmin >= 127`, both truths are in `R2_open`. I also checked that
`2/5 - 1/L` exceeds every tier threshold at sample points of the three tiers
(`L = 400, 999, 1000, 3999, 4000, 10^6`), so `W_band subset H_gamma3` and the
union in the definition of `R2_open` is harmless: **PASS**.

### 1.2 The family `A^{h-1}C` (Theorem 2.2)

The structural argument is correct: exactly one `C` makes the word
primitive; the `L`-spectrum is `A^L` with multiplicity `h-L` plus the `L`
path words `A^{L-1-k} C A^k`; in the de Bruijn multigraph of `(L-1)`-mers
every vertex off `A^{L-1}` has in-degree and out-degree one, and the loops
sit only at `A^{L-1}`, so every Eulerian circuit is a cyclic rotation of one
edge sequence; the fibre is a singleton up to rotation, as `C_506` requires.

My checker verifies this on **real `R2` instances** (`L = 9, h = 11`,
`L = 10, h = 12`, `L = 10, h = 13`, `L = 11, h = 14`): spectrum
multiplicities, primitivity, a unique Eulerian circuit up to rotation by
exhaustive enumeration, and `dmin = 0`. At `L = 400`, `h = 480` it checks
`A^{400}` occurs `80` times, the degree structure of the de Bruijn
multigraph, primitivity, `6L <= 5h` and `h < K` exactly.

The audited note's proof sentence "`A^L` occurs `h-L >= 1` times, so
`dmin = 0`" is not valid at `h-L = 1` (one occurrence gives no equal pair).
On `R2` this never happens: `h >= 6L/5` and `R2` is empty for `L <= 8`
(checked exactly), so `h-L >= 2` on every nonempty `R2`. The note's theorem
was stated for `L >= 2` although `R2_open` is only defined for `L >= 400`;
at `L < 400` both `W_band` and `H_gamma3` are empty by their tier conditions,
so the statement is trivially true if `R2_open` is read as `R2` there. R3
restricts the statement to `L >= 400` and repairs the `dmin` sentence.
The conclusion stands: **`R2_open` is nonempty for every `h in R2` at every
`L >= 400`, and it contains the explicit pair at `L = 400`: PASS.**

## 2. Item 2: the sub-read obstruction (FAIL as stated; PASS with repair R1)

### 2.1 What is on record

[r2-mass-fp-506.md](r2-mass-fp-506.md) §4.1 Theorem 4.1 (audited, repair
R10 in [r2-mass-fp-audit-506.md](r2-mass-fp-audit-506.md) item 3) says: for
cyclic words `S`, `T` of equal length with `N_{k0}(S) = N_{k0}(T)` and for
**one** finite set of positions of a read with extent `E <= k0`, the joint
law of the letters is the same under `S` and `T`. This is a per-read,
per-position-set statement. Nothing on record extends it to the union of
several queries on the same read, or packages it into the promise interface.

### 2.2 The definition is not precise enough

Definition 3.1 of the audited note (before R1) calls an algorithm
*sub-read* when **every query** has extent at most `L-1`. That is too weak:

* Two queries of extent `1`, at positions `0` and `L-1`, give the algorithm
  both the first and the last letter of a read. Each single letter is blind,
  but the pair is not: [r2-mass-fp-506.md](r2-mass-fp-506.md) §4.2
  Proposition 4.2 (audited) says the extent-`L` two-block statistic
  separates `S` and `T`. My checker recomputes this exactly at `L = 400`:
  the laws of position `0` and of position `L-1` are equal under `S` and
  `T`, and the joint law of `(0, L-1)` differs.
* Consequently Theorem 3.1 as stated contradicts the audited note's own
  Proposition 3.4 (which I confirmed is correct). The two cannot both hold
  under the per-query definition.
* The same defect appears in Corollary 3.3: the full `(L-1)`-mer profile of
  a read is the two windows at offsets `0` and `1`, whose union is the whole
  read, and a read-local de Bruijn walk visits `k`-mers at all offsets. Both
  are per-query sub-read but read the full `L`-mer.

The blindness lemma supplies joint laws only for a single position set per
read. It does not supply the joint law of a union whose extent exceeds
`k0`, and conditional laws given earlier answers are ratios of such joint
marginals. It does factor over reads (the reads are independent), so the
`n`-read issue is exactly the per-read union, not independence.

### 2.3 The transfer argument

The logical skeleton of Theorem 3.2 is valid **once blindness holds for the
whole interface**: fix `B >= 1200`, `u >= 3`,
`n = max(N_q(B,L,u), C_0 N*(B,L,2^-u))`; `(P-complete)` at `S` gives the
event `E` ("verified output, `g` a rotation of `S`") with probability
`>= 1 - 2^-u`; equal joint laws transfer `E` to `T`'s reads; on `E` the
verified word is not a rotation of `T` (the `L`-spectra differ, so the
rotation classes differ); `(P-sound)` at `T` bounds it by `2^-u`, and
`2^-u < 1 - 2^-u`. This handles a randomized producer (condition on the
coins) and an adaptive one (induction on the query index).

It does **not** go through under the per-query definition: the union of the
producer's and the verifier's queries on one read can have extent `L` (for
example producer `0..L-2`, verifier `1..L-1`), so the event `E` can have
different probabilities under `S` and `T`. Per-component sub-read-ness of
the producer and of the verifier separately is not enough; the interface as
a whole must be sub-read.

### 2.4 The repaired statement

R1 replaces the definition by: **the union of all positions ever queried on
any one read has extent at most `L-1`** (one interval per read, possibly
run-dependent). With it, Theorem 3.1 holds by the induction in the repaired
note (the conditional answer law is a ratio of marginals of the
extent-`<= L-1` joint law), Theorem 3.2 is stated for the whole interface
(producer and verifier), and Corollary 3.3 covers read-local content
confined to one interval of length `L-1` (for example one `k`-mer window per
read). The full `(L-1)`-mer profile and read-local de Bruijn walks are
explicitly **excluded** from the class, because they read the full `L`-mer.

### 2.5 Strength and non-vacuity

* **Non-vacuous.** The repaired class is nonempty: a producer or verifier
  that reads one interval of length `L-1` per read is sub-read, and a
  branch reading each read once in full is not. The theorem applies to any
  home class containing `S` or `T`, including `R2_open`.
* **Not "stronger" in the logical sense.** The new theorem is an
  interface-level consequence of the blindness statement together with
  Definitions V and P; it neither implies nor is implied by the
  statistic-level blindness theorems, and it does not supersede
  [r2-mass-506.md](r2-mass-506.md) Corollary 4.3 either. What is new is the
  packaging (promise interface) and the quantitative frontier of §3. R3
  replaces the note's "stronger than the blindness statements on record in
  the following exact sense" by "not superseded by the blindness statements
  on record", which is what the argument supports.
* **Narrow.** After R1 the class excludes every algorithm that reads a full
  `L`-mer of any read, including all full-read branch algorithms. The note
  says so itself; the obstruction is not a lower bound for general `O(nL)`
  algorithms.

## 3. Item 3: `TV` and the `345` bound (PASS, wording repair R2)

### 3.1 `TV(q_S, q_T) = 49/22500` exactly

My independent derivation, from the words and not from the audited checker:
every `L`-window of `S` or `T` contains one whole connector except the six
windows starting at `kL-1`, `k = 1, 2, 3` (one in `S`, one in `T` each), and
the multiset of windows containing a whole connector is the same in `S` and
`T`. The six exceptional windows are `a + v + b`, and the Counter difference
is exactly the windows at those starts. The signed end pairs are
`+(C,G), +(T,C), +(A,A), -(T,A), -(C,C), -(A,G)`. With
`R(x,y) = sum_j eps_j K(a_j,x) K(b_j,y)`, `R` has exactly six nonzero
entries, all `+/-196/225`:

```
R(A,A) = R(C,G) = R(T,C) = +196/225,   R(A,G) = R(C,C) = R(T,A) = -196/225,
||R||_1 = 6 * 196/225 = 392/75,   TV = ||R||_1/(2h) = 49/22500  (L = 400),
```

and in general `TV = 196/(225L)`. I also checked the full mixture identity
`q_S - q_T = (1/h) R (x) P_v` at `L = 400` exactly, as a function of the two
end letters, for two middle words (`v` and `A^{L-2}`), without enumerating
`4^400` (integer numerators with `K = c/60`). On the small instance
`L = 5`, `v = ACG`, `h = 15`, the brute-force `TV` over all `4^5` reads
equals `||R||_1/(2h)`.

### 3.2 The read-count inequality

The inequality is `m * TV < 1 - 2^{1-u}`. It comes from the coupling plus a
union bound over the at most `m` fully-read reads: `Pr[transcripts
differ] <= m TV`, so under `T`
`Pr[E] >= 1 - 2^-u - m TV`, which must exceed the soundness budget `2^-u`.
Both `(P-complete)` and `(P-sound)` are used at failure budget `2^-u`, which
is where the `1 - 2^{1-u}` slack comes from. Exact values:

```
u = 3:  344 * TV = 16856/22500 < 3/4 = 1 - 2^{1-3} <= 345 * TV = 16905/22500
u = 4:  401 * TV < 7/8 <= 402 * TV        u = 5:  430 * TV < 15/16 <= 431 * TV
```

So at `u = 3` every `m <= 344` is obstructed and `m >= 345` is necessary;
the same at `u = 4, 5` with `402, 431`.

### 3.3 Wording

The bound is a necessary condition **for `m`-full-read branches only**. A
branch that reads partial content of many reads in a way that is not
`m`-full-read for small `m` is not covered; a branch that reads all reads
fully is `m`-full-read with `m = n` and is not obstructed. The threshold is
also **not shown tight**: no branch at `m = 345` is constructed. R2 qualifies
"a certified branch must inspect at least `345` reads as full `L`-mers"
accordingly (abstract, §0, §4.2, ledger). With that qualification the item
is **PASS**.

## 4. Item 4: status, imports, overclaims (PASS with R3, R4)

* **No branch, no shrinkage, O2 stays OPEN: correct.** The note constructs no
  branch on `R2_open`, does not shrink `R2_open`, and proves neither half of
  `X8'`. Nothing in the note changes the gap-map status.
* **Imports.** Definitions V and P, the benchmark and `N*`
  ([composition3-promise-506.md](composition3-promise-506.md) §1, §3.2) are
  audited ([composition3-audit-506.md](composition3-audit-506.md)); the pair
  and its `C_506 cap R2` membership are audited with the `h^2` repair; the
  per-read blindness is used at its repaired extent `E <= k0` (R10) for a
  single position set per read -- the cross-query combination was outside
  the audited scope and is what R1 repairs; the extent-`L` sharpness is
  audited. No import is used beyond its audited scope after R1.
* **Overclaims found and disposed of:** "stronger than the blindness
  statements on record" (R3); "a certified branch must inspect at least
  `345` reads as full `L`-mers" (R2); "read-local de Bruijn-walk certificates
  with `k <= L-1` are sub-read" (R1); Theorem 2.2 for `L >= 2` and the
  `h-L >= 1 => dmin = 0` sentence (R3). The remaining sentences were checked:
  `R2_open` nonemptiness, the pair's membership, the exact mixture and `TV`,
  the transfer logic (after R1), the statement that a full-read verifier is
  outside the class, and the "no general lower bound" disclaimers are
  correct as written.
* **Finite check (R4).** Block D of the audited verifier exercised
  `A^{h-1}C` at `L = 5`, `h = 7`, which is not an `R2` instance (`R2` is
  empty at `L = 5`), and its expected multiset was hard-wired to `L = 5`
  (`"AAAAA"`). R4 changes it to `L = 9`, `h = 11` (a real `R2` instance) and
  `"A" * Lf`; the check count is unchanged at 65. The note's §6 is updated.

## 5. Repairs applied

Repairs are applied to the audited note and verifier on this audit branch,
as a signed commit; history is not rewritten. All four repairs are in
`f79a32c5` ("506 r2open audit repairs R1-R4 ...").

* **R1** ([r2-open-506.md](r2-open-506.md) §3.1-3.3, abstract, §0, §5,
  ledger). `Definition 3.1` is the interval (union) version; Theorem 3.1's
  proof is rewritten; Theorem 3.2 is stated for the whole branch interface;
  Corollary 3.3 is restricted to single-interval read-local content and
  states that the full `(L-1)`-mer profile and de Bruijn walks are not
  sub-read.
* **R2** (same note, abstract, §0, §4.2, ledger). The `345` threshold is
  qualified as necessary for `m`-full-read branches and not tight.
* **R3** (same note, §2.2 and the strength comparison). Theorem 2.2 is
  stated at `L >= 400`; the `dmin` sentence uses `h-L >= 2`; "stronger than
  the blindness statements" becomes "not superseded by".
* **R4** ([verify_506_r2_open.py](verify_506_r2_open.py) Block D and
  [r2-open-506.md](r2-open-506.md) §6). A real `R2` instance replaces
  `L = 5`, `h = 7`; 65 checks still pass.

The companion checker of this audit
([verify_506_r2_open_audit.py](verify_506_r2_open_audit.py)) is committed
separately in `d270654c`.

## 6. Finite checker

`python3 docs/research/verify_506_r2_open_audit.py` runs 205 exact checks in
about 20 seconds (standard library, exact integers and `Fraction`s, no
floating point in any decision, no randomness):

* **Block A.** The pair at `L = 400`: the connector argument for all
  `i in [0, L-2)` and both words; `dmin = 2` exactly; `8L/25 - 1 = 127`;
  primitivity; every `(L-1)`-mer once; `N_{L-1}` equal; the `L`-spectra
  differ; `S` is not a rotation of `T`; `6L <= 5h`; `h < K` as exact
  integers; `W_band subset H_gamma3` at sample lengths.
* **Block B.** The six windows derived from the starts `kL-1`, matched
  against the `Counter` difference; each with middle `v`; `R` with exactly
  six nonzero entries `+/-196/225`; `||R||_1 = 392/75`; `TV = 49/22500` and
  `TV = 196/(225L)`; the identity `q_S - q_T = (1/h) R (x) P_v` at `L = 400`
  for two middle words, exactly, without enumerating `4^400`.
* **Block C.** At `L = 5, 6`: every position family of extent `<= L-1` is
  blind, while the two extent-`1` positions `0` and `L-1` jointly separate
  (the counterexample to the per-query definition); at `L = 400` the same
  two statements; the small-instance brute-force `TV` equals
  `||R||_1/(2h)`.
* **Block D.** The frontier arithmetic at `u = 3, 4, 5`, including the
  contradiction margin `2^-u + (m-1) TV < 1 - 2^-u`.
* **Block E.** `A^{h-1}C` on real `R2` instances (`L = 9..11`): spectrum,
  primitivity, unique Eulerian circuit, `dmin = 0`, `h-L >= 2`; at
  `L = 400`, `h = 480`: `A^{400}` occurs 80 times, de Bruijn degrees,
  primitivity, `h < K`; and `R2` empty for `L <= 8`.

## Ledger

**Question.** Is [r2-open-506.md](r2-open-506.md) correct on packet O2: is
`R2_open` nonempty and does it contain the explicit pair, is the sub-read
obstruction precisely defined and valid for randomized adaptive producers
with true joint laws over `n` reads, is `TV = 49/22500` and the `345` bound
exact, and are the status, the imports and the strength claims honest?

**Result.** Items 1 and 3 pass; item 4 passes with wording repairs. Item 2
fails as stated: the per-query definition of sub-read does not make the
extent-`L` two-block statistic blind (it is reachable by two extent-`1`
queries), so Theorem 3.1 was false and its proof invalid, and the full
`(L-1)`-mer profile listed in Corollary 3.3 is the full read. With repair R1
(the union of all queries on a read has extent `<= L-1`, applied to the whole
interface), the cross-read blindness lemma is correct for randomized and
adaptive algorithms, the transfer argument is valid, and the obstruction
stands for the repaired class. The obstruction is not vacuous but is narrow
(it excludes every full-read branch) and is not "stronger" than the
blindness notes, only not superseded by them. `TV = 49/22500` is exact
(`R` has six entries `+/-196/225`, `||R||_1 = 392/75`), and `m >= 345` at
`u = 3` is a necessary condition for certified `m`-full-read branches, not
tight.

**Epistemic class.** Audit of a research note: analytical re-derivation plus
exact finite computation. The repaired theorem is a mathematical proof; the
counterexample to the old definition is exact arithmetic on the explicit
pair; the `TV` value is proved analytically and checked exactly. No branch,
no general lower bound, no milestone completion.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
Definitions V and P as in composition3 §3.2; `L >= 400` for the `R2_open`
statements; the audited imports of §4.

**Evidence.** [verify_506_r2_open_audit.py](verify_506_r2_open_audit.py),
205 exact checks; [verify_506_r2_open.py](verify_506_r2_open.py), 65 exact
checks after R4; the audited notes of §4; the repaired arguments in
[r2-open-506.md](r2-open-506.md) §3.

**Failed approaches.** The per-query definition of sub-read (refuted here by
the two-block statistic); the read-local de Bruijn-walk certificate as a
sub-read interface (the full profile is the full read).

**Recommended next packet.** An `m`-full-read branch on `R2_open` needs
`m >= 345` at `u = 3`; the useful
next question is whether a full-read certificate can be made `(P-sound)` on
`R2_open`, with the explicit pair `S`, `T` as the first adversarial instance
(the open `(SUP)`/`(PSOUND)` direction of
[r2-open-wspec-506.md](r2-open-wspec-506.md) §5.5). A lower bound for general
`O(nL)` algorithms is not supplied by this route.

**Branch and commit.** `research/506-s50-r2openaudit-20261215`, based on
`origin/research/506-s50-r2open-20261215` at `0beb9867`; this audit note is
at the tip of that branch, after the checker (`d270654c`) and the repairs
(`f79a32c5`).
