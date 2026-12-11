# Independent audit of the 5% coverage map and the selector dispatch (#506)

Status: **independent audit**, 2026-12-11, branch
`research/506-s49-mapaudit-20261211`. I wrote neither audited note. The
audited objects are

* `docs/research/coverage-map-506.md` and
  `docs/research/verify_506_coverage_map.py` at `c2a7d91` on
  `origin/research/506-s49-coverage-20261211`;
* `docs/research/selector-composition-506.md` and
  `docs/research/verify_506_selector.py` at `6aa137d` on
  `origin/research/506-s49-selector-20261211`;
* the independent audit `docs/research/full-read-degeneracy-audit-506.md`
  at `26b2431` on `origin/research/506-s49-flaudit-20261211`.

None of the audited branches was edited. This audit settles no milestone, makes
no Lean claim and changes no goal.

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly 5% symmetric substitution).

Companion verifier:
[`verify_506_coverage_selector_audit.py`](verify_506_coverage_selector_audit.py)
(standard library only; exact `Fraction`/integer arithmetic and small explicit
instances). Its recorded output is in §8.

## 0. Summary of verdicts

| Claim | Verdict |
|---|---|
| Coverage-map row citations P1--P17 | **PASS** (every file exists at the stated commit and the hypothesis, sample scale and runtime match the cited note) |
| Coverage-map row citations S1--S3, O1--O12 | **PASS** |
| Regime boundaries (`5h<6L`, `6L/5<=h<K`, `K`, `64K`) | **PASS** |
| Order-`(L-1)` de Bruijn truth is dense-covered for every `L>=2` | **PASS with stated repairs** (monotonicity of the dense inequalities; the `L`-word caveat is resolvable) |
| Uncovered set (a)--(d) | **PASS with stated repairs** ((c) is not checked by the map's verifier; the auditor checks it here) |
| Coverage map §0.4: the count-one branch at `50036d6` is unreadable | **FAIL as a statement about the current repository** (the branch is readable; see §4.3) |
| Selector dispatch, Theorem 3.2 | **PASS with stated repairs** (core `U<L => B=L` is sound; claim 1 is overbroad for the dense branches) |
| Selector Corollary 3.3 (no `h=L` versus `h>L` test needed) | **PASS** |
| Union-selector Theorem 4.2 | **PASS with one stated repair** (the branch scale is evaluated at exponent `t+s`) |
| Non-composition Theorem 4.3 | **PASS** |
| Relation to the full-read audit `26b2431` | **PASS** (no conflict; the pair-based test it refutes is not used by the selector note) |

Verdict vocabulary: **PASS** means the claim as stated is supported;
**PASS with stated repairs** means the substance is right but a statement,
citation or hypothesis needs the recorded correction; **FAIL** means the
claim is not true as stated.

## 1. Method and sources

* Fetched the three audited branches (and `origin/optimal-noisy`, which holds
  the dense notes) and read the notes at the named commits with
  `git show`; the branches were not checked out or modified.
* For every coverage row I located the cited note at the cited commit and
  compared four things against the row: the truth-class hypothesis, the
  sufficient sample count, the worst-case runtime/input model, and whether
  the estimator is length-blind.
* Re-ran `verify_506_coverage_map.py` and `verify_506_selector.py` at their
  commits (both pass; this was only a consistency check).
* Re-derived the dispatch lemma by hand and wrote an independent finite
  verifier for the arithmetic and small-instance claims; I did not import
  either audited verifier.
* Read the full-read audit at `26b2431` and re-ran its verifier (it passes).

## 2. Coverage-map rows

Every cited file exists at the cited commit. Commits marked "main" are
ancestors of the current `main` (`db7e9f2`); the three dense commits are on
`origin/optimal-noisy`. I reproduce the row content against the note.

| Row | Note @ commit | Checked hypothesis / scale / runtime | Verdict |
|---|---|---|---|
| P1 | `dense-split-certificate-506.md` @ `78313c4` (main) | all benchmark truths, any `h>=L`; `C[4^L+t h^4 V^L(c+1/h)]` with `c=U/V`; `O(nL+L)` all-input; length-blind | PASS |
| P2 | `sparse-dense-audit-506.md` §2 @ `c0cdad9` (main) | `h=L`, two-defect `S_d`, `L>=5`, `d<=floor((L-1)/2)`; `64L(t+b)`; `O(nL log L)` conditional on exact convolution; runtime misses `O(nL)` | PASS |
| P3 | `bounded-defect-all-lengths-506.md` @ `e1de87a` (main) | `h>=L`, `<=Q` non-background positions; `C_Q h^4 t/L`; `O_Q(nL+L)`; length-blind | PASS |
| P4 | `sparse-lag-changes-506.md` @ `e1de87a` (main) | some `p<=min(P,L-1)` with `D_p<=Q`; `C_{P,Q} h^4 t/L`; `O_{P,Q}(nL+L)`; length-blind | PASS |
| P5 | `bounded-rotation-ambiguity-506.md` @ `bbd6359` (main) | `h=L`, subgroup of order `<=Q`, `Hamming>=5a` outside it; `(C_Q+1)L(t+b)`; `O_Q(nL+L)`; only `h=L` | PASS |
| P6 | `partial-rotation-ambiguity-506.md` @ `bbd6359` (main) | `5h<6L`, `Q<=31`, `D_s>=2k+5a_h` outside order-`<=Q` subgroup; `C'_Q h(t+b_h)`, scan `C''_Q L^2(t+2b)`; `O_Q(nL+L)` guarded; candidate list only | PASS |
| P7 | `separated-alignment-506.md` §1 @ `2eb8c1f` (main) | `h=L`, `D^2>=64Lb`; `32L(t+b)`; `O(nL+L)`; only `h=L` | PASS |
| P8 | same §3 @ `2eb8c1f` (main) | `5h<6L`, `D>=2k`, `(D-2k)^2>=96hb_h`; guard `400L^2(t+2b)`; candidate list only | PASS |
| P9 | `separated-length-certificate-506.md` @ `8325a29` (main) | band, `D>=2k+5a_h`; `C_1L(t+b)` at `B=L`, `C_2L^3t` at `B>L`; `O(nL+L)`; length-blind | PASS |
| P10 | `bounded-ambiguity-length-certificate-506.md` @ `7c9f646` (main) | band, `Q<=6`, `D_s>=2k+12(Q+1)a_h` outside order-`<=Q` subgroup; `O_Q(L(t+log L))` / `O_Q(L^3t)`; `O_Q(nL+L)` | PASS |
| P11 | `filtered-unique-window-506.md` @ `edb52ac` (main) | band, (A) subgroup separation, any fixed `Q`; certificate `C_Q L^3(t+2)`; conditional `O_Q(L(t+log L))` / `O_Q(L^3t)` only via #536; `O_Q(nL+L)`; unaudited | PASS |
| P12 | `filtered-spectrum-506.md` @ `edb52ac` (main) | band, (C) at most `Q` starts within `12(Q+1)a`; `O_Q(L(t+log L))` / `O_Q(L^3t)`; `O_Q(nL+L)`; unaudited | PASS |
| P13 | `filtered-all-lengths-506.md` @ `edb52ac` (main) | any `h>=L`, (C*) with radius `24(Q+1)a(32Qh)`; `C_Q L(t+log L)` if `h=L`, `C_Q h^3t` if `h>L`; `O_Q(nL+L)`; unaudited | PASS |
| P14 | `gap-elimination-markers-506.md` @ `fe8c91b` (main) | `3h<4L`, some labelled `r<=3` pattern count one; `CL^3t`; `O(nL+L)`; not competitive at `B=L` | PASS |
| P15 | `monotone-lap-certificate-506.md` @ `631eacf` (optimal-noisy) | dense (D) `h^4>=LD`, `h^2>=L^2V^L`; heavy-cycle (A),(B),(C),(E); `C_Q h^4t/L`; `O_Q(nL+L)` | PASS (evidence label repaired, §2.1) |
| P16 | `dense-certified-prefix-506.md` @ `7238a89` (optimal-noisy) | `h>=64K`, `h^4>=DK^2`, `B>L`; `C N*`; `O(nL+L)` | PASS |
| P17 | `projected-dense-prefix-506.md` @ `9dcdd1f` (optimal-noisy) | `h>=64K`, `h^4>=DKL`, `B>L`, randomized; `C N*`; `O(nL+L)` | PASS (evidence label repaired, §2.1) |
| S1 | `single-placement-moments-506.md` @ `5c77f1b` (main) | degree-`<=6` inverse moment, `O(1)` per read, `m_h=O(h^2(t+b_h))`; conditional on a missing exact deck algorithm | PASS |
| S2 | `moment-reconciliation-506.md` §5.5 @ `dccc2d1` (main) | multiplicity `m/h<=Q/min(L,tau)` under `V-D(Q)` | PASS |
| S3 | same §5.6 @ `dccc2d1` (main) | count-one pattern, span `s<L`, `O_q(h^4/(L-s)log(1/delta))` reads in `O_q(nL)`; finding a pattern is open | PASS |
| O1--O5 | `sparse-offset-obstruction-506.md` @ `429d12e` (main) | exact-oracle `Omega(L)` queries; capped access `Omega(L^3t/r^2)`; full access `Omega(L^2t)` symbols; fixed masks `Omega(L^3log(L/delta))`; supplied-word placement `Theta(1/L)`, `<=min(1,57^2/L)` | PASS |
| O6 | `pair-length-collision-506.md` @ `c69f3bf` (main) | lengths `7k`, `14k` at `L=4k+1`, identical pair signatures, `B=14k` | PASS |
| O7 | `linear-degree-length-collision-506.md` @ `7b4271b` (main) | `r=floor(k/32)`, `h=2^k-1` versus `2h`, `L=2k+1` | PASS |
| O8 | `block-histogram-barrier-506.md` @ `ceee0f4` (main) | `(1/M)sum_d E_d[sum_j b_j]>=cL^2(t+log L)`; `b_j<=b` gives `n=Omega(L^2(t+log L)/b)`; shuffled `Omega(L^3(t+log L)/b^2)` | PASS |
| O9 | `short-sketch-information-506.md` @ `c24728b` (main) | `sum_j g_L(b_j)>=cL^2(t+log L)` fixed; adaptive `E sum_j g_L(b_j)>=cL^2t`; `h_L` variable-length | PASS (core audited; grouped/variable extensions unaudited, as the row says) |
| O10 | `moment-reconciliation-506.md` §2 @ `dccc2d1` (main) | `h=127`, `L>=106`: five-AP-offset plus one-lag anchors have no count-one pattern (positive counts `>=3`, exactly 3 or 4 at full rank) | PASS |
| O11 | same §3 @ `dccc2d1` (main) | exact oracle at known `h`, degree `<=6`: `Q=Omega(h)`; signed distance set `<=30`, `<=15` in half range | PASS |
| O12 | same §4.2 @ `dccc2d1` (main) | fixed scan `m_h=Theta(h^2(t+b_h))` costs `Theta(L^4(t+b))` against an `O(L^4t)` allowance: a `log L` gap at constant `t`, for that scheme only | PASS |

### 2.1 Repairs to the coverage map's descriptive text

These are label or wording repairs; no row's mathematical content changes.

1. **P15 evidence label.** The row marks P15 `A`, but the note at the cited
   commit `631eacf` says "unreviewed analytical proof candidate". The
   independent audits are recorded later, in commit `c9e2789` on
   `origin/optimal-noisy` ("two independent audits of `631eacf` ... both
   PASS"). The label is right in substance and wrong in citation: it
   should point at the audit record, not at `631eacf`.
2. **P17 evidence label.** The row marks P17 `U`, but `c9e2789` records an
   independent audit at `9dcdd1f`: "PASS for the new projected-distance
   claims, conditional on the audited #550 and #551 results". This should
   be `A` with that condition stated. (P16's `A (audit at 00e2dad)` is the
   same audit record, compressed; it is correct.)
3. **§1.2, dense rows.** "P15--P17 are the only rows whose sufficient count
   is stated directly as a constant multiple of `N*`" is wrong for P15,
   whose count is `C_Q h^4 t/L`. Only P16 and P17 state `C N*`.
4. **§1.2, dense regime.** "The dense regime is ... `h` at least `64K`" is
   only the #551/#553 regime. #550's dense condition (D) already gives
   `h>=K` (since `h^2>=L^2V^L` and `h` is an integer). The sentence is
   otherwise harmless, and `h=L` is below both thresholds.
5. **§0.2, `B=L` lower bound.** The `Theta(L(t+log L))` lower bound is not
   proved in `sparse-offset-obstruction-506.md`; it is proved in
   [sparse-dense-audit-506.md](sparse-dense-audit-506.md) §3 (Fano plus
   binary testing, constants not optimized), which cites the sparse-offset
   constants. The substance is right and the pointer is indirect.
6. **§5.2, union wording.** "The naive union at `t+2` fails at `k>=4`" is
   imprecise at `k=4`, where `4*2^-(t+2)=2^-t` exactly: that is still an
   acceptable error bound ("at most"), it just is not *below* `2^-t`. The
   text's earlier "below `2^-t` exactly for `k<=3`" is correct.

## 3. Regime boundaries

The three regimes are

    near-full:   5h < 6L
    middle band: 6L/5 <= h < K,   K = ceil(L sqrt(V^L)),  V = 3307/3136
    dense:       h >= K (#550),  h >= 64K (#551/#553).

The coverage verifier checks for `L=2..200` that `5K>=6L`, `K>L`, that the
largest near-full `h` is below `K` and `64K`, and that `h=L` is below both.
The selector note proves `K>=6L/5` for all `L>=2`: for `L<=200` exactly, and
for `L>200` because `V^{L/2} >= V^{100} > 6/5`; `K>L` follows from
`K >= ceil(LV) >= L+1`. Near-full disjointness follows from
`h < 6L/5 <= K`. I re-checked these independently. **Verdict: PASS.**

The middle band is nonempty only where `K > 6L/5`, and `K` grows like
`L V^{L/2}`, so it is a wide band for large `L`. The witness of §5 is
`L=30`, `h=60`, `K=67`.

## 4. The de Bruijn question

### 4.1 Structural membership -- PASS

For the standard order-`(L-1)` de Bruijn sequence over the DNA alphabet,
`h=4^(L-1)` and every `(L-1)`-window occurs once. Hence every `L`-window
occurs once, the de Bruijn graph of the `L`-spectrum has one outgoing and
one incoming edge at each `(L-1)`-vertex, and it is one directed cycle
(the shift is a single cycle because `S` is primitive). Every competitor
with the same `L`-spectrum is an Euler circuit of that cycle, hence a
rotation: the own-length `L`-spectrum fibre is singleton. The verifier
constructs the sequences for `L=2..5` and checks primitivity, distinct
`(L-1)`-windows, unit `L`-window counts and the single-cycle property.
My verifier repeats the construction and the single-cycle check.
**Verdict: PASS.**

### 4.2 Dense arithmetic -- PASS with repairs

For `L=2..5`, #550's (D) holds and the heavy-edge set is empty (all window
counts are one), so (A) holds and #550 covers the truth. For `L>=6`,
`h=4^(L-1)` satisfies `h>=64K`, `h^4>=DK^2` and `h^4>=DKL`; the first
crossing is at `L=6`.

The map's verifier checks this only for `L<=200`. The extension to all `L`
is a two-line monotonicity argument, which I checked and which my verifier
records: `K_L >= L V^{L/2}` and `K_{L+1} <= (L+1)V^{(L+1)/2}+1`, so

    K_{L+1}/K_L <= ((L+1)sqrt(V)+1)/L < 4   for L>=6

(because `(L+1)^2 V < (4L-1)^2`). Since `h` multiplies by 4 per step,
`h/(64K)` increases, and `h^4/(D K^2)` increases by the factor
`64 (K_L/K_{L+1})^2 > 4`. Both held at `L=6`, so they hold for every
`L>=6`. **Verdict: PASS with the monotonicity repair.**

### 4.3 The "unreadable" branch -- FAIL as a current statement

The map's §0.4 says `git cat-file -t 50036d6` fails and that no ref on
`origin` contains the branch `research/506-count-one-witness-profiles-20261211`.
In the current repository state this is false:

```
git cat-file -t 50036d6            -> commit
git branch -r --contains 50036d6   -> origin/optimal-noisy,
                                     origin/research/506-count-one-witness-profiles-20261211
```

The commit is dated 2026-12-11 04:33, before the map (05:20); in the
current repository state the branch is on `origin` (I cannot reconstruct
when it was pushed). I read `docs/research/count-one-witness-profiles-506.md` at
`50036d6` and its integrated audit at `c43083c` (on `origin/optimal-noisy`).
The note's Theorem 2 uses exactly the standard object:

> a de Bruijn sequence of order `L-1` with `G = 4^(L-1)`

so the map's primary interpretation is the one the branch used, and its
alternative "if the intended truth was a length-`L` word" caveat does not
apply. The audit `c43083c` also records that the de Bruijn truth satisfies
the dense-prefix conditions for `L>=6`.

The count-one branch does not change the uncovered set: it gives a
conditional criterion (a count-one pattern of span `Omega(L)`) plus a
de Bruijn obstruction showing bounded-degree count-one witnesses cannot be
derived from the benchmark promises alone. **Verdict: FAIL for §0.4 and the
"failed approaches" entry; the de Bruijn caveat is resolved.**

## 5. The uncovered set

* **(a) `B=L` high-ambiguity core -- PASS.** The coverage verifier checks
  the two-defect family `S_d` for `L=8..60`, `Q=1..6`, several `d`; my
  verifier re-checks `L=8,16,30,60`. All `L-1`
  nonzero shifts are at Hamming distance `<=4`, so `5a>4` and
  `12(Q+1)a>4` put them all in the close set; since `L-1>Q`, (A) and (C)
  fail, and `D^2<=16<64Lb` fails the separated premise. The family is
  primitive with singleton fibre, and P2's `O(nL log L)` work misses the
  strict target.
* **(b) Middle band -- PASS.** The explicit `L=30`, `h=60` witness
  `W W'` is primitive, has all `(L-1)`-windows distinct (hence unit
  `L`-window counts and a singleton fibre), lies in `6L/5<=h<K=67`, is
  outside the near-full and marker bands, has more than six
  non-background positions for every background letter, has `D_p>6` for
  every `p<L`, and fails (C*) for `Q<=6` because the radius exceeds `L`.
  I re-checked all of this independently.
* **(c) Near-full band outside (A)/(C) -- PASS by argument, but not
  checked by the map's verifier.** The map's verifier does not test this
  item. For the `h=127`, `L=106` m-sequence and every `Q<=31`, the (C)
  radius `12(Q+1)a` and the (A) threshold `2k+5a_h` both exceed `h`, while
  every shift has distance at most `L<h`; hence every shift is close and
  no shift can satisfy the separation. My verifier checks the radii
  `tau>h` and `2k+5a_h>h`. The structural facts (primitive, singleton
  spectrum for `L>=106`) are from O10.
* **(d) Everywhere else at fixed constants -- PASS.** The general step is
  `K/L=V^{L/2} -> infinity`: choose `L>max(Q,27)` with `2L<K` and a generic
  concatenation. The explicit `Q=6` instance is the same `L=30`, `h=60`
  witness. The note correctly claims nonemptiness only, not hardness.

One repair to §4.1: `U(kappa)` is defined as the complement of the union of
the rows' truth classes, but the "accessible results" clause is now stale
because the count-one branch is accessible (§4.3). This does not change
`U`'s nonemptiness or any listed member.

## 6. The selector note

### 6.1 The dispatch lemma (Theorem 3.2, Corollary 3.3)

The statement: with `(N1) N_q(B,L,t)<=G B^4t/L` for `B>L`, `(N2)
N_q(L,L,t)<=G_= L(t+b)`, `(L1) N*>=c_B B^4t/L`, `(L2) N*>=c_= L(t+b)`, and
the competitive promise `(C) n>=C N*(B,L,t)`, `C c_B>=G`, `C c_=>=G_=`,
define `U=max{u: G u^4 t<=nL}` (saturated at `n+L+1`). Then, under (C):
(i) if `B>L` then `U>=B>=h` and every `(N1)` branch is affordable at `U`;
(ii) if `U<L` then `B=L`, hence `h=L`; (iii) every `B=L` branch is
affordable at `L`.

I re-derived all three.

* (i) is exact: `n>=C c_B B^4t/L>=G B^4t/L` gives `nL>=G B^4t`, so `U>=B`;
  and `N_q(U)<=G U^4t/L<=n`. The saturation at `n+L+1` is inert because
  `B^4<=nL/(Gt)` gives `B<=(nL)^{1/4}<=n+L+1`.
* (ii) is the contrapositive: `B>L` gives `n>=G B^4t/L>G L^4t`, so
  `nL>=G L^4t` and `U>=L`. Correct.
* (iii) uses `N*(B)>=N*(L)` (monotonicity of the minimax requirement in the
  ceiling) and `n>=C N*(L)>=C c_= L(t+b)>=G_= L(t+b)`. Correct.

**Constants and directions.** All inequalities point the right way. `(N1)`
must be an upper bound on the branch scale (it is used as `N_q(U)<=...<=n`),
while `(L1)` is a lower bound on `N*` (it is used as `n>=C N*>=...`). The
two are not interchangeable.

**Does the estimator need to know `C` or `c_B`?** No. The algorithm computes
`U` from `n,L,t` and its own design constant `G`; `C`, `c_B`, `c_=` appear
only in the analysis, which chooses `C>=max(G/c_B, G_=/c_=)`. The certificate
`U<L => B=L` is sound only under the promise `n>=C N*` -- outside it, `U<L`
is just a budget fact and can coexist with `B>L`. That is the standard
meaning of the competitive regime, not an extra requirement on the
algorithm.

**Finding: `(N1)` is not established for the dense branches.** The note
writes "the dense budgets are `C N*` and (L1) pays them". `(L1)` is a lower
bound on `N*`, so it cannot upper-bound `N_q=C' N*`; it only shows
`N_q>=C' c_B B^4t/L`. Consequently claim (i) as stated ("every `B>L` branch
satisfies `N_q(U,L,t)<=n`") is not proved for P16/P17. A toy instance
(not a claim about the real `N*`) shows the implication is false in general:
`N*(B)=2^B` is nondecreasing and satisfies `(L1)` with `c_B=1` at `L=100`;
with `B=10`, `t=3`, `G=C=C'=1`, `n=C N*(B)=1024`, one gets `U=13` and
`N*(U)=8192>n`, even though `C' N*(B)<=n`.

**Repair.** Split the branches by scale:

1. `(N1)` branches (bounded defect, sparse lag, near-full, marker, `B=L`
   rows): claim (i) holds unchanged.
2. minimax-scale branches (the dense rows, `N_q=C' N*`): they are
   affordable at the true ceiling `B` directly, since
   `n>=C N*(B)>=C' N*(B)=N_q(B)` whenever `C>=C'`. No `U` is needed.

The dispatch conclusion survives: if `U<L` then `B=L`; if `U>=L` then both
families are affordable, the second by the direct argument. **Verdict:
PASS with this repair.** Corollary 3.3 (no `h=L` versus `h>L` test needed)
is **PASS**.

One inherited caveat: `(L2)` is a genuine theorem on `main` -- the Fano and
binary-testing argument in
[sparse-dense-audit-506.md](sparse-dense-audit-506.md) §3 -- and `(L1)` is
proved in
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7.
The note's pointers to them through the coverage map are indirect but the
substance is available.

### 6.2 Union-selector theorem (Theorem 4.2)

The proof is correct: running `k` branches at exponent `t+s` with
`2^s>=k` gives a union failure of at most `k 2^-(t+s)<=2^-t`; the union
bound needs neither disjoint reads nor independent branches; soundness of
each certificate is unconditional, so a verified certificate is correct
outside the union; completeness of a branch containing the truth supplies
one; and `|F|` branches of `O(nL)` work is `O(nL)` for fixed `F`.

One repair: "whenever the true branch satisfies `n>=N_q`" must be
`n>=N_q(B,L,t+s)`, because the branches run at exponent `t+s`, not `t`.
The scale overhead `(t+s)/t<=7/3` is correct for `t>=3`, `k<=16`.
**Verdict: PASS with this repair.**

### 6.3 Non-composition of `h`-correct branches (Theorem 4.3)

The construction is valid: `q_1` always outputs `S_1` and `q_2` always
outputs `S_2`; `q_1` is `h`-correct on `H_1={S_1}` and `q_2` on
`H_2={S_2}`, while a deterministic selector that sees only `(S_1,S_2)`
returns the same genome on both truths and errs on one. It correctly
shows that hypothesis correctness alone does not compose. It is
deliberately a black-box statement: a selector that also reads the input
is not excluded, which is exactly why the certified interface of
Definition 2.3 is the right repair. **Verdict: PASS.**

### 6.4 Relation to the full-read audit (`26b2431`)

The full-read audit finds that the session-49 note's claimed deterministic
`h=L` versus `h>L` test is not observable: the `h`-dependent in-window pair
count `m_delta(h)` is a property of the unobserved window geometry, while
the per-read totals are `h`-independent. It also states explicitly that the
selector note's §3.4 does not conflict with it -- §3.4 derives a Chebyshev
accounting obstruction (`m>=8L(L+1)^2>=8L^3`) for the count-one mass
estimator and says that this is "an accounting obstruction to that
estimator, not a lower bound", leaving the existence of another
`O(L(t+b))` test open. I agree with both audits: the selector note does not
rely on such a test (Corollary 3.3 removes the need for one), and the
full-read audit closes one candidate route rather than the dispatch.
**Verdict: PASS (no conflict).**

## 7. What this audit does not do

* It does not re-prove the analytical theorems of the audited notes; it
  checks their statements, scales, hypotheses and citations, and
  re-derives the dispatch.
* It does not establish any general lower bound, any new estimator, or any
  milestone completion.
* The finite checks are exact computations, not proofs of the unbounded
  statements.

## 8. Finite verifier

`python3 docs/research/verify_506_coverage_selector_audit.py` checks, with
exact integer/rational arithmetic:

1. de Bruijn truths at `L=2..5` (construction, primitivity, distinct
   `(L-1)`-windows, single-cycle shift, unit `L`-window counts, #550 (D),
   not near-full) and the #551/#553 inequalities at `L=6..200`, plus
   `K_{L+1}/K_L<4` for `L<2000` (the monotonicity step);
2. regime boundaries for `L=2..200`;
3. dispatch arithmetic over `L=2..40`, `t=3..10`, `G,c_B,C=1..7`,
   `B=L+1..L+10` (`U>=B` and `U>=L`), and the dense-branch toy gap;
4. union arithmetic `k=1..16`, `t=3..64`, and the black-box selector pair;
5. the m-sequence radii at `h=127`, `L=106`, `Q=1..31`;
6. the `L=30`, `h=60` middle witness (including the single-cycle check)
   and the two-defect `B=L` family.

Recorded output 2026-12-11:

```
[1] order-(L-1) de Bruijn truths
    L=2..5 constructed and #550-covered; L=6..200 #551/#553-covered
    K grows by < 4 per step for L>=6, so both dense ratios increase
[2] regime boundaries
    L=2..200: near-full 5h<6L is disjoint from h>=K and h>=64K
[3] dispatch arithmetic
    toy: B=10, U=13, n=1024, N*(U)=8192: dense branch fails at U
    (not a claim about the real N*; it shows (N1) is needed)
[4] union bound and black-box selector
    k=1..16, t=3..64: union and overhead; no selector on the pair
[5] near-full m-sequence: (A) and (C) fail
    h=127, L=106: tau>h and 2k+5a_h>h for Q=1..31, so both fail
[6] middle-band witness and two-defect family
    L=30,h=60 witness in the middle band outside the standard rows
    two-defect S_d: L-1 close shifts at distance <=4
OK: 991534 audit checks passed
```

## 9. Ledger

**Question.** Do the coverage map's rows, regime boundaries, de Bruijn
answer and uncovered set hold, and is the selector dispatch (including the
`B=L` versus `B>L` guard resolution) sound?

**Result.** All 32 coverage rows match their cited notes at the cited
commits, the regime boundaries and the de Bruijn dense answer hold (with a
monotonicity repair and a resolved caveat), and the uncovered set's members
are verified. The dispatch lemma's core (`U<L` certifies `B=L` under the
competitive promise) is sound and needs no `h=L` versus `h>L` test; one
statement in its proof is overbroad because the dense branches' `C N*`
scales are not bounded by `G B^4t/L`. The map's §0.4 unreadable-branch
claim is false in the current repository, and two evidence labels are
stale.

**Epistemic class.** Audit note: exact arithmetic facts, finite
computations, and logical checks of statements. The dispatch re-derivation
is a proof. The de Bruijn monotonicity extension is a proof. The dense
branch gap is a counterexample to an implication, not a claim about the
real `N*`. No new minimax statement is proved.

**Assumptions.** The #506 benchmark and scope lock; exactly 5%
substitution; `t>=3`; each cited note's own design constants and
hypotheses; the two imported minimax lower bounds (`L1`), (`L2`) as proved
on `main`.

**Evidence.** The notes at the commits in §2; the two branch verifiers; the
full-read audit at `26b2431`; and
`verify_506_coverage_selector_audit.py`.

**Failed approaches.** Deriving `(N1)` for the dense `C N*` branches from
the lower bound `(L1)` fails (toy counterexample in §6.1). Treating `U<L`
as an unconditional length certificate fails outside the competitive
promise. Reading the count-one branch as unavailable failed: `50036d6` is
present on `origin`.

**Recommended next packet.** Repair the coverage map's §0.4, its evidence
labels and its dense-dispatch sentence; in the selector note, split
Theorem 3.2 claim 1 as in §6.1 and state Theorem 4.2 at exponent `t+s`.
Then continue the plan's Milestone 2 front: a certified `B=L` branch for the
high-ambiguity core at `O(L(t+b))`, or a rigorous testing lower bound that
would justify the owner's superlinear fallback.

**Branch and commit.** `research/506-s49-mapaudit-20261211`; this note and
its verifier are committed on that branch (commit in its history).
