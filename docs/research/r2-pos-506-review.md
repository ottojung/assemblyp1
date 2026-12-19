# Independent audit of `r2-pos-506.md`: the positive direction for `R2_open` at the pair (#506 milestone 2, `O2`/`E13`, exactly `epsilon = 1/20`)

Status: **independent audit note.** Session 50, 2026-12-19, branch
`research/506-s50-o2posaudit-20261219`, based on
`origin/research/506-s50-o2pos-20261219` at `73e8271f`, with
`origin/optimal-noisy` merged in (it is already an ancestor). Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`(P-complete)` on `R2_open`, `(SUP')`, `(PSOUND)`, `X8'`, `O2` and
milestone 2 remain open; no leaf is upgraded.**

I did not write the audited note [r2-pos-506.md](r2-pos-506.md) or its
verifier [verify_506_r2_pos.py](verify_506_r2_pos.py). I had no access to the
author's context. The audit is independent in the sense that every finite
claim was recomputed by a separate checker
([verify_506_r2_pos_audit.py](verify_506_r2_pos_audit.py), written from the
definitions, sharing no code with the audited verifier) and every analytical
step was re-derived. Agreement between a worker and an audit does not
promote a claim to a stronger epistemic class.

Notes read first on `origin/optimal-noisy` (accepted state):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), the `O2` and `E13` entries of
[m2-gap-map-506.md](m2-gap-map-506.md), [r2-open-506.md](r2-open-506.md)
with [r2-open-audit-506.md](r2-open-audit-506.md), [r2-full-506.md](r2-full-506.md)
with [r2-full-audit-506.md](r2-full-audit-506.md), [r2-mass-506.md](r2-mass-506.md),
[r2-budget-506.md](r2-budget-506.md), [r2-route2-506.md](r2-route2-506.md),
[r2-residual-band-audit-506.md](r2-residual-band-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) (Definitions V
and P, §5.2, §6.1, §6.3 `(F4)`), and the `O7` entry of the gap map. Where a
note and its audit disagree, the audited (repaired) statement is used.

Companion checker: [verify_506_r2_pos_audit.py](verify_506_r2_pos_audit.py)
(standard library only; exact `int`/`Fraction`; no floating point in any
decision; no randomness; no shared code with the audited verifier; `11546`
independent assertions in about 21 seconds and about 20 MB peak memory; a
`--slow` flag adds the exhaustive all-pairs `dmin` cross-check).

## 0. Verdicts

AUDIT-STATUS quote for `E13`:

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2P-1..9 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.

| # | Packet item | Verdict | Repairs |
|---|---|---|---|
| 1 | The reduction and the pair comparison, with exact arithmetic for `TV = 49/22500` and the value `190` | **PASS with repairs** | R-O2P-1, R-O2P-2, R-O2P-6 |
| 2 | The Eulerian theorem plus its corollaries: statement, proof, pair membership | **PASS with repairs** | R-O2P-3, R-O2P-7 |
| 3 | The `O7` statement: exactly what is claimed, and not overclaimed (`O7` is OPEN) | **PASS with repairs** | R-O2P-4, R-O2P-9 |
| 4 | The likelihood identity, checked exactly at small `L` with my own code | **PASS** | -- |
| 5 | Failed approaches recorded, not used | **PASS with repairs** | R-O2P-5 |
| 6 | Scope: `O2` OPEN, no leaf upgraded, milestone 2 not complete, no merged statement contradicted, exactly `epsilon = 1/20`, no axiom/sorry/admit, no withdrawn claim reintroduced | **PASS** | -- |
| 7 | The verifier rerun, non-vacuous, with further mutations including statement-level ones | **PASS** | -- |
| 8 | The gap-map update accurate, labelled as to audit status, upgrading no label; add the `AUDIT-STATUS` | **PASS with repairs** | R-O2P-4 (the `O7` sentence of the `O2` entry) |

No item FAILs. The repairs are listed in §9 and were applied to
[r2-pos-506.md](r2-pos-506.md) on 2026-12-19.

## 1. The reduction and the pair comparison

### 1.1 Theorem 2.1 and Corollary 2.2

**Theorem 2.1(a), forward direction: correct.** `(P-complete)` says that
`out_q` returns a verified certificate for a rotation of `S` with
probability `>= 1-2^-u`; a verified certificate for a rotation of `S` has a
word that is a rotation of `S`, which is the displayed recovery event.

**Theorem 2.1(a), converse: the "if and only if" is not exact as stated
(R-O2P-1).** Recovery only says that `out_q` emits a rotation `g` of `S`. It
does not say that `out_q`'s certificate is `spectrum(g)`, and the
hypothesis only gives that `VERIFY_u` accepts `(g, spectrum(g))`, not
`out_q`'s own certificate. The converse is true for the branch `q'` that
replaces the certificate by `spectrum(g)` whenever `out_q` emits `g`. The
note now states this explicitly (and also restores the envelope hypothesis
of tag 0, Definition 2.1, from r2-open-wspec Lemma 5.1).

**Theorem 2.1(b): correct.** It is the definition of `(P-sound)`. The
abstaining branch never returns a verified pair, so it is `(P-sound)` for
every `C_0`, which is the point of Remark 2.3. The last sentence ("if
`VERIFY_u` accepts every pair then `(P-sound)` is
`Pr[out_q is not a rotation of S] <= 2^-u`, i.e. `N_A <= C_0 N*`") is the
definition of `N_A` read on all of `C_506`.

**Corollary 2.2: "exactly" is too strong (R-O2P-2).** Two gaps:

* a producer at exponent `u` with error `2^-u` combined with a verifier
  complete at exponent `u` with error `2^-u` has error at most
  `2^{1-u}` by the union bound, not `2^-u`. Running both at exponent `u+1`
  costs a constant factor: by `X2'(c)` of composition3,
  `N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)`;
* (I) of §5.2 quantifies over *some* rotation `S_rot`; unless `T` is
  rotation-equivariant (or accepts every rotation), the producer's rotation
  need not be that one.

The corollary now states the equivalence up to an absolute constant in
`N*` and under the equivariance assumption. The main conclusion survives:
`(P-complete)` is a recovery statement about the producer, and no verifier
can make it easier than recovery.

### 1.2 The pair, `TV`, and what `190` bounds

The pair is the explicit instance of [r2-mass-506.md](r2-mass-506.md)
Theorem 4.2: `L = 400`, `h = 3L = 1200`, `S = v AC v GT v CA`,
`T = v GT v AC v CA`, `|v| = 398`; it lies in `C_506 cap R2` (audited) and in
`R2_open` because `dmin = 2 < 8L/25-1 = 127`
([r2-open-506.md](r2-open-506.md) Theorem 2.1).

`TV = TV(q_S,q_T) = (1/2)||q_S-q_T||_1` is the total variation between the
**one-read** laws. The exact computation is
`q_S-q_T = (1/h) R (x) P_v`, `||R||_1 = 392/75`, hence
`TV = ||R||_1/(2h) = 49/22500 = 196/(225L)`. I recomputed the six differing
windows, the matrix `R` (six nonzero entries `+-196/225`), `||R||_1` and
`TV` from the words, and I validated the mixture identity by brute force at
`L = 6` (all `4^6` reads) for two different `v` (one with distinct letters,
one with a repeat) and at `L = 5`: `q_S(y)-q_T(y) = R(y_0,y_{L-1})
P_v(y_1..y_{L-2})/h` exactly, and the brute-force `TV` equals
`||R||_1/(2h)`.

What `TV` bounds, exactly:

* **for `m`-full-read interfaces** (r2-open Proposition 4.2): a coupling over
  at most `m` fully-read reads gives `Pr[transcripts differ] <= m TV`, hence
  `m >= 345` at `u = 3`. This is a bound on fully-read reads `m` of a
  narrower interface class, necessary and not shown tight;
* **for every branch** (r2-full Theorem 3.1, repaired, Corollary 3.2): if a
  branch is complete on one of `S,T` and sound against the other at `n`
  reads, then `n D_B(q_S,q_T) >= Lambda_u`, and since
  `D_B <= -ln(1-TV)`, `n >= Lambda_u/(-ln(1-TV))`. At `u = 3,4,5` this gives
  `n >= 190, 333, 485` **total reads**. I recomputed these brackets from
  scratch with certified rational `ln` enclosures: `189U < Lambda_3 < 190U`,
  `332U < Lambda_4 < 333U`, `484U < Lambda_5 < 485U`, `U = -ln(1-TV)`.

So `190` is a *necessary* lower bound on the total read count for any branch
complete on one truth of the pair and sound against the other; it says
nothing about sufficiency. It is not a bound on `m` and it is smaller than
the `345` of the `m`-full-read frontier (a different count, as
r2-full-506.md says).

### 1.3 Theorem 3.1: the pair at `3 N*`

The two-point argument is correct: the error sum of the optimal test is at
most the affinity `A^n`, `D_B = -ln A >= TV^2/2`, so `n_u = ceil(2u ln 2/TV^2)`
reads suffice for both errors `<= 2^-u`. `TV = 196/(225L)`, `h = 3L`, and
the exact comparison `3543750000/12005 < 2073600/7` is
`(7/5)/TV^2 < 3 c_B h^4/L` at `L = 400`, with `ln 2 <= 7/10`.

**The ceiling needed a line (R-O2P-6).** From `x = 2 ln 2/TV^2 < (7/5)/TV^2
= X < C = 3 c_B h^4/L` one gets `ceil(xu) < Cu` only if the gap exceeds `1`:
`ceil(xu) <= xu+1` and `(C-X)u > 1`. Since `3(C-X) > 1`, this holds for every
`u >= 3`; the note now says so and the verifier checks the margin exactly
(and the individual ceilings at `u = 3..64`).

The conclusion drawn is exactly what is proved: the pair does not obstruct a
branch at `c_8 = 3`, because the necessary frontier (`190` at `u = 3`) and
the two-point requirement (`n_3 = 876900`) are both below
`3 N*_lower = 2073600 u/7` (`u = 3`: `888685.7...`). No branch is constructed,
and the note says so. The statement is a two-point statement, not a
statement about a third truth. Remark 3.2's `292313` is a rounded value of
`2 ln 2/TV^2 = 292299.675...`; it is not a decision value (the exact
comparison uses the rational bound `3543750000/12005`), so I record the
exact value without a repair.

## 2. The Eulerian theorem and its corollaries

### 2.1 Theorem 4.1, items 1-6

I recomputed every item independently (my Block 3, not the audited code):

* item 1: `V` has `1200` elements, is the `(L-1)`-support of both words, and
  every `(L-1)`-mer occurs once in each;
* item 2: the `(L-2)`-profile is `v` with multiplicity `3` plus `1197`
  distinct `(L-2)`-mers with multiplicity `1`;
* item 3: the simple bipartite de Bruijn graph has `1206 = h+6` edges,
  exactly three left and three right vertices of degree `3` (the
  `v`-suffixes and `v`-prefixes), the rest of degree `1`;
* item 4: the forced matching is a bijection onto the non-special rights,
  the special block is the all-ones `3 x 3`, so there are exactly
  `3! = 6` perfect matchings;
* item 5: the cycle species are `[400,400,400]` once, `[400,800]` three
  times and `[1200]` twice; the two single cycles reconstruct to `S` and
  `T` (I reconstruct the `h+L-2` prefix, check its period-`h` closure and
  match `S` and `T` up to rotation);
* item 6: every word with this `(L-1)`-profile gives a perfect matching, and
  only single cycles give words; all six matchings are enumerated, so the
  word preimages up to rotation are exactly `S` and `T`.

Pair membership is imported correctly: `S,T in C_506 cap R2`
(r2-mass Theorem 4.2, audited) and `S,T in R2_open` (r2-open Theorem 2.1,
which needs only `dmin <= 2 < 127`, recomputed).

**Proof detail (R-O2P-7).** Item 3's proof identified a vertex's out-degree
with the *multiplicity* of the `(L-2)`-mer `x[1:]`. The out-degree is the
number of *distinct* following letters, at most the multiplicity. At this
instance equality holds (the three copies of `v` are followed by distinct
letters, and all other `(L-2)`-mers occur once), so `E = sum_z c_z^2` is
correct here; the note now states the distinctness argument.

### 2.2 Corollaries 4.3 and 4.4

**Corollary 4.3: correct.** The exact vectors `N_k` agree on `S` and `T` for
all `k <= L-1` (audited r2-mass Theorem 4.2 plus the marginal tower), an
interface is a function of them, and both `m_S` and `m_T` are admissible
Eulerian spectra. Any Eulerian spectrum consistent with the marginals is one
of the six matchings, and only two of them are word spectra, so no interface
is correct on both truths at any `n`.

**Corollary 4.4: repaired (R-O2P-3).** The note's premise was that only the
`Nhat_k` computation is sub-read and "the interface is otherwise
arbitrary". The vector does have the same law under `S` and `T`
(r2-open Theorem 3.1, repaired), but an arbitrary full-read verifier's
acceptance need not. This is precisely the defect repaired as R1 in
[r2-open-audit-506.md](r2-open-audit-506.md): the *whole* interface
(producer and verifier) must be sub-read. With that premise the joint law of
output and acceptance is equal and the transfer to `(P-sound)` is valid. The
note now states the whole-interface hypothesis.

**Lemma 4.6: correct.** If every `(L-2)`-mer is distinct then every
`(L-1)`-mer has out- and in-degree one, the matching is unique and is the
`L`-spectrum as a multiset, so `N_{L-1}` determines the `L`-spectrum and the
singleton fibre determines `S` up to rotation. Remark 4.7 is a correct
reading of the pair.

## 3. The `O7` statement

**What the `O7` entry actually records.** `Psi^sharp_u` is the header gate
`|g| = L` followed by `V_{u+2}`; it is deterministic, length-blind and
`O(nL)`; for every `L >= 2`, `B >= L`, `S in C_506` with `|S| <= B`,
`u >= 3`, `n >= 2^203 N*(B,L,2^-u)` and every candidate `g` that is not a
rotation of `S`, the probability that `Psi^sharp_u` accepts `g` is at most
`2^-u` (with `2^206` for general `delta`); it is complete only on the rigid
`B = L` `R1` slice. `O7` itself is **OPEN** (E27 unchanged).

**Theorem 5.1: the core is correct.** For `S in R2`, `h >= 6L/5 > L`, every
rotation of `S` has length `h > L`, the gate rejects it, and `(P-complete)`
cannot hold at any `n`.

**The direction was wrong (R-O2P-4).** The note concluded that
`Psi^sharp_u` "cannot be the shared `(P-sound)` half". That is backwards:
the audited `O7` result *is* `(P-sound)` at `C_0 = 2^203` (the gate only
strengthens it, since it rejects `|g| != L`). What it cannot be is a shared
certificate self-check that closes `O2`, because completeness at the truth
fails on `R2`. The header item 4, §5.1, Theorem 5.1's "hence", the ledger
Result and the ledger Failed-approaches line are narrowed accordingly. The
note does not claim `O7` is closed, before or after the repair.

**The interface (II) was narrower than the missing tag (R-O2P-9).** §5.2
quantified soundness only over `L <= |g| <= B`, while a rotation of a truth
has length `|S| <= B`: any accepted `g` with `|g| > B` (or `|g| < L`) is
automatically wrong, so `(P-sound)` needs the bound for every `g`. The
quantifier is widened; r2-open-wspec §5.5's `(PSOUND)` (ii) also has no
length restriction, and the audited `Psi^sharp` soundness already covers
every `g`.

## 4. The likelihood identity

Lemma 5.2 is correct:
`prod_i K(g_{x+i},y_i) = (19/20)^{L-d}(1/60)^d = (19/20)^L 57^{-d}` with
`d = d(y, g[x..x+L))`, since `(20/(19*60)) = 1/57`; summing over the `h_g`
shifts and dividing by `h_g` gives both displays. It holds for every
circular `g` and every read `y`, with no relation between `h_g` and `L`.

I checked it exactly with my own code on six instances (`g,l` =
`AACA,3`, `ACGT,2`, `AACC,4`, `ACGTA,3`, `AAAA,4`, `ACGTAC,5`) for all
`4^l` reads, comparing the direct double sum over shifts and positions
with the `57^{-d}` aggregation, and I checked the integer form
`h 60^l q = sum_x 57^{#matches}` separately. All exact `Fraction`/`int`
equalities hold.

## 5. Failed approaches: recorded, not used

* **Marginal-Eulerian support recovery.** Refuted at the pair by
  Theorem 4.1 and Corollary 4.3; it is used only as the object of the
  refutation, never as a positive route. The note says the Eulerian
  constraint cannot be the step that resolves the pair.
* **`Psi^sharp` as the shared self-check for `R2`.** Recorded in the ledger.
  The direction is repaired (R-O2P-4): it supplies `(P-sound)` but not
  `(P-complete)` on `R2`.
* **`k`-mer front ends for `k <= L-1`.** Narrowed (R-O2P-5). What is
  imported is blindness of single-block `k`-mer/spaced-seed statistics of
  span `<= L-2` (r2-mass Theorem 4.1) and of sub-read interfaces (r2-open
  Theorem 3.1, repaired). The full `k`-mer multiset of a read is explicitly
  not covered (r2-mass Remark 4.4(ii)); the exact marginal-Eulerian
  interface is separately refuted at the pair by Theorem 4.1.
* **The exact per-read likelihood without fast aggregation.** It is
  recorded as open: the trie is `Theta(L^2)` on `R2_small` truths
  (r2-budget Theorem 3.4; Theorem 3.1 is the `R2_d2` count), the FFT front
  end is `O(nL log L)` as an upper bound (the `O(nL)` impossibility for
  that route is a conjecture), and the naive contraction is `O(h_g L)` per
  read. No algorithm and no lower bound is claimed.
* **Not repeated:** the fixed-point contraction, the constant-cap mass
  interface, the two non-search interfaces, the sub-read branches and the
  score self-check; the note only lists them as refuted or audited
  elsewhere.

## 6. Scope

* **Exactly `epsilon = 1/20`:** the only substitution rate in the note is
  `1/20` (`K(a,a) = 19/20`, `K(a,b) = 1/60`); no other rate or interval
  appears.
* **`O2` stays OPEN:** the header, §0 and the ledger say so; `O2`'s gap-map
  label remains `OPEN`.
* **No leaf upgraded:** the note states no branch, no shrinkage of
  `R2_open`, and does not claim `(P-complete)`, `(SUP')`, `(PSOUND)`, `X8'`
  or milestone 2.
* **No merged statement contradicted**: after R-O2P-4 the note agrees with
  the `O7` entry. Its other imports match the merged notes (r2-open's
  `190/333/485` repaired frontier, r2-mass's pair, composition3's
  `X5(2)` and Definitions V/P).
* **No axiom, sorry or admit:** the note is not Lean and introduces none;
  nothing is added to the library.
* **No withdrawn claim reintroduced:** the note does not use
  `TV <= 1-A^n` (it uses `A^n` and `D_B >= TV^2/2`), it does not use the
  per-query sub-read definition (after R-O2P-3), it cites the `345`
  frontier only as the narrower `m`-full-read count (indeed it does not
  mention it), and it states the `190/333/485` frontier in the repaired
  form.

## 7. The verifier

`python3 docs/research/verify_506_r2_pos.py` reruns clean here:
`OK: 1787 exact checks passed` in about `1.5 s` (the note says "about four
seconds"; the count is exact), with peak memory about `20 MB`, standard
library only, `int`/`Fraction` only, no float in any decision and no
randomness.

**Non-vacuity and mutations.** I ran the verifier as a black box on
mutated copies (my Block 7). Caught (nonzero exit):

| Mutation | Result |
|---|---|
| note `TV(q_S,q_T) = 49/22500` -> `49/22501` | caught (Block F) |
| note `exactly 1206 = h+6 edges` -> `1205` | caught (Block F) |
| note `1787 exact checks` -> `1786` | caught (Block F) |
| note `3543750000/12005 < 2073600/7` -> `2073601/7` | caught (Block F) |
| note `c_B h^4/L = 691200/7` -> `691201/7` | caught (Block F) |
| script `L = 400` -> `401` | caught (Block A) |
| script `K` match `19/20` -> `19/21` | caught (Block B) |
| script connector `AC` -> `AG` in `S` | caught (Block A) |
| script `v` change in `S` only | caught (Block A) |

Not caught, deliberately as controls: a common one-letter change of `v`
(both truth words change together, so the profile equality survives -- this
is the note's own E3 control), and a statement-level prose change
"`exactly two` single-cycle words" -> "`exactly three`" (Block F pins seven
displayed values, not all prose). The latter is a coverage limit, not a
false claim: the note says the verifier checks finite instances and exact
arithmetic, and checks no analytical proof. My own Block 6 independently
pins nine displayed values of the note, including `190/333/485` and the
single-cycle count.

The verifier is non-vacuous: it makes real assertions about computed
objects (profiles, the graph, matchings, species, reconstructions), and the
mutation matrix above shows the assertions are sensitive.

## 8. The gap-map update

The `O2` progress paragraph added by the audited branch is a summary of
[r2-pos-506.md](r2-pos-506.md). Checked sentence by sentence:

* "works the positive direction and constructs no branch; `O2` stays
  `OPEN`": accurate;
* "the two halves as branch properties (Theorem 2.1)": accurate after
  R-O2P-1;
* the pair sentences (`ceil(2u ln 2/TV^2)` below `3 N*` for every `u >= 3`,
  with `X5(2)`; `190/333/485` necessary, not tight): accurate;
* the Eulerian sentences (`6 = 3!` unit circulations, exactly two
  single-cycle words `S` and `T`; marginal-Eulerian interfaces cannot be
  promise-certified at the pair): accurate for the stated interface class
  after R-O2P-3;
* "`O7`'s audited `Psi^sharp_u` cannot supply the `(P-sound)` half for
  `R2`": **inaccurate** (R-O2P-4); it supplies `(P-sound)` and lacks
  `(P-complete)`. I corrected the paragraph.

The paragraph upgrades no label: `E13` and the tree line remain `OPEN`,
and the paragraph asserts no branch, no shrinkage and no milestone
completion. It carried no audit status; `E13` now carries the
`AUDIT-STATUS` above, and nothing else in the entry changed.

## 9. Repairs (R-O2P-1..9)

| Repair | Where | Repair |
|---|---|---|
| R-O2P-1 | Theorem 2.1(a), header item 1, Definition 2.1 | The equivalence is exact only for a branch emitting its spectrum; the note now states implication plus the modified branch, and the envelope hypothesis of tag 0. |
| R-O2P-2 | Corollary 2.2 | "Exactly" -> up to an absolute constant in `N*` (producer and verifier at exponent `u+1`, `X2'(c)`), and `T` rotation-equivariant or accepting every rotation. |
| R-O2P-3 | Corollary 4.4 | The whole interface, verifier included, must be sub-read (r2-open-audit repair R1). |
| R-O2P-4 | Header item 4, §0 verdict 4, §5.1, Theorem 5.1, ledger Result and Failed approaches, gap-map `O2` paragraph | `Psi^sharp_u` supplies `(P-sound)` at `2^203`; it fails `(P-complete)` on `R2`. The "cannot supply `(P-sound)`" direction is removed. |
| R-O2P-5 | Ledger Failed approaches | The blindness import is narrowed to single-block span-`<= L-2` statistics and sub-read interfaces; the full `k`-mer multiset is recorded as not covered. |
| R-O2P-6 | Theorem 3.1 proof | The ceiling in `n_u` is justified by the exact margin `3(C-X) > 1`. |
| R-O2P-7 | Theorem 4.1 proof, item 3 | Out-degree = distinct extensions, not occurrences; equality at this instance is stated and checked. |
| R-O2P-8 | §0 verdict 2 | `(SUP')` is a support-recovery interface, not literally `(P-complete)`; the shared producer-side content is stated instead. |
| R-O2P-9 | §5.2 (II) | Soundness is quantified over every `g`, not only `L <= |g| <= B`: accepted words outside that range are automatically wrong for a truth `|S| <= B`. |

The target verifier still passes on the repaired note (`1787` checks), and
so does my independent checker (`11546` assertions).

## 10. Ledger coverage of the audited note

| Row of the note's ledger (or top-level claim) | Verdict |
|---|---|
| **Question** (branch at `c_8 N*` on `R2_open` with `(P-sound)` at `C_0 N*`, tested at the pair; else `(P-complete)` alone; else an exact refutation for a natural interface class) | matches the packet; PASS |
| **Result**, claim 1: no branch | PASS (true, and it is not claimed) |
| **Result**, claim 2: the pair is compatible at `3 N*`, the frontier is `190` at `u = 3` | PASS with R-O2P-6 (the pair statement is a two-point statement) |
| **Result**, claim 3: six unit circulations, two word solutions `S`, `T` | PASS (recomputed) |
| **Result**, claim 4: marginal-Eulerian interfaces cannot be promise-certified at the pair | PASS with R-O2P-3 for the sub-read form (Corollary 4.4); the exact-oracle form (4.3) is PASS |
| **Result**, claim 5: `(P-complete)` on `R2_open` needs more than `k`-mer marginals and Eulerian balance | PASS (Theorem 4.1: even the exact marginals leave both truths) |
| **Result**, claim 6: `(P-complete)` is exactly recovery for a truth-complete verifier | PASS with R-O2P-1/R-O2P-2 ("implies"; "exactly" up to a constant) |
| **Result**, claim 7: `O7`'s `Psi^sharp_u` cannot supply `(P-sound)` | **repaired** R-O2P-4: it cannot supply `(P-complete)`; it does supply `(P-sound)` |
| **Result**, claim 8: `O2` stays OPEN; milestone 2 stays OPEN | PASS |
| **Epistemic class** | PASS with R-O2P-4 (the `O7` statement is the repaired one); proved/imported/finite/open are kept distinct |
| **Assumptions** | PASS: exactly `epsilon = 1/20`, scope lock, Definitions V/P, `L >= 400` for `R2_open`, `X5(2)` at its audited scope |
| **Evidence** | PASS: the verifier (1787 checks) and the proofs; the audit adds the independent checker |
| **Failed approaches** | PASS with R-O2P-4 and R-O2P-5 |
| **Recommended next packet** | PASS as research directions: (a) the exact Chernoff information (or `C <= U' < -ln(1-TV)`), (b) an `O(L)`-per-read likelihood aggregation or an exact obstruction for a stated class, (c) a producer on a distinct-`(L-2)`-mer subclass. None is claimed proved. |
| **Branch and commit** | PASS: `research/506-s50-o2pos-20261219`, based on `origin/optimal-noisy` at `f22cfab2` |

## 11. What is proved, imported, finite, open

**Proved here (audit).** The re-derivations of §1-§4, the repairs R-O2P-1..9,
and the mutation matrix of §7. Nothing is proved about `O2` itself.

**Imported audited.** Definitions V/P, `X5`, the pair and its membership,
`TV`, the sub-read obstruction, the `190/333/485` frontier, the pairwise
oracle test, tag 0, `Psi^sharp` -- all at the scopes recorded in
[r2-pos-506.md](r2-pos-506.md) §6.

**Finite computations.** [verify_506_r2_pos_audit.py](verify_506_r2_pos_audit.py):
the pair's profiles, `dmin`, the signed mixture and `TV` (validated by brute
force at small `L`), the Eulerian graph and its six matchings, the
likelihood identity, the certified `ln` brackets for `190/333/485`, the
`3 N*` ceiling arithmetic, nine pinned values of the note, and the black-box
mutation matrix of the audited verifier. Evidence for the listed instances
only.

**Open.** `(P-complete)` on `R2_open`; `(SUP')`; the tag of §5.2;
`(PSOUND)`; the Chernoff information of the pair; `X8'`; `O2`; milestone 2.

## Ledger

**Question.** Is the positive-direction note for `O2`/`X8'` on `R2_open`
(session 50, branch `research/506-s50-o2pos-20261219`) correct at exactly
`epsilon = 1/20`, and does it respect the scope lock?

**Result.** PASS with repairs R-O2P-1..9, applied. The note's core results
hold: the reduction of the two halves, the exact pair comparison at `3 N*`
(with the ceiling margin), the exact Eulerian ambiguity at the pair with two
word solutions, the exact-oracle refutation of marginal-Eulerian
interfaces, and the likelihood identity. The repairs narrow the reduction to
the branch that emits its spectrum (up to a constant), require the whole
interface to be sub-read for Corollary 4.4, and correct the direction of the
`O7` statement (`Psi^sharp_u` supplies `(P-sound)`, not `(P-complete)`). No
branch, no lower bound for general algorithms, no milestone completion.

**Epistemic class.** Independent audit of a research note: re-derivations
plus an independent exact finite verifier. Agreement is not a proof
promotion.

**Assumptions.** Exactly `epsilon = 1/20`; the scope lock; Definitions V
and P; `L >= 400` for `R2_open`; `X5(2)` at its audited scope.

**Evidence.** [verify_506_r2_pos_audit.py](verify_506_r2_pos_audit.py)
(`11546` assertions, exact arithmetic, about 21 s, about 20 MB); the
re-derived arguments of §1-§6; the mutation matrix of §7.

**Failed approaches.** None of my own; the audited note's failed approaches
are covered in §5. I did not attempt a branch construction.

**Recommended next packet.** As in the audited note: (a) the exact Chernoff
information of the pair (or a certified bound deciding whether `190` is
near-optimal); (b) a fast likelihood aggregation or an exact obstruction for
a stated class; (c) a producer on a distinct-`(L-2)`-mer subclass of
`R2_open`.

**Branch and commit.** `research/506-s50-o2posaudit-20261219`, based on
`origin/research/506-s50-o2pos-20261219` at `73e8271f` with
`origin/optimal-noisy` merged; see the tip commit for this review, the
independent verifier and the repairs.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O2P-1..9 (applied on this audit branch); `O2` stays **OPEN**, no leaf is upgraded, and milestone 2 is not claimed complete.
