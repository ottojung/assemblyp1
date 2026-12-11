# Independent audit of the cross-length separation note (nstar5) (#506)

Status: **independent audit**, session 49. The auditor wrote neither the
audited note nor its verifier. Audited source, fetched from
`origin/research/506-s49-nstar5-20261211` at `3f66f32` (base `8739876`;
`git diff --stat 8739876 3f66f32` shows exactly
`docs/research/nstar5-cross-length-separation-506.md` and
`docs/research/verify_506_nstar5_cross_length.py`):

* `docs/research/nstar5-cross-length-separation-506.md`, with
  `docs/research/verify_506_nstar5_cross_length.py`.

Context read first: the accepted notes on `main`
(`docs/research/*-506.md`), the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), and on
`origin/optimal-noisy`: `nstar3-uniform-separation-506.md` with
`nstar3-audit-506.md`, `nstar4-uniform-separation-506.md` with
`nstar4-audit-506.md`, and `nstar2-separation-506.md` (Theorem B).
Claims from those branches are cited by branch and commit only, and
re-derived where relied on.

Scope is exactly the #506 lock: `epsilon = 1/20` symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`; primitive circular truths
with singleton own-length `L`-spectrum fibre, unknown length
`L <= h <= B`, `L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator receives neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`,
with worst-case word-RAM `O(nL)`. No other noise rate is considered, no
Lean formalization is claimed, and no milestone completion is asserted.

Finite verifier (independent code; it imports neither shipped verifier):

    python3 docs/research/verify_506_nstar5_audit.py

It ends with `all checks passed` (61 checks). Divergences in the verifier
are certified by rigorous rational bounds for `log` (atanh series with a
geometric tail bound), not floating point, wherever a comparison is
load-bearing; the census scan uses float logs only to locate minima.

## 0. Verdict summary

Notation: `lambda = 14/15`, `h < h'`, `g = gcd(h,h')`, `h = g a`,
`h' = g b`, `gcd(a,b) = 1`, `m = h'/h = b/a`.

| # | Claim (nstar5) | Verdict |
| --- | --- | --- |
| 1 | Unqualified `KL >= 2 lambda^4/h'^2` at `k* = 2` is **FALSE**; witness `S = 000111`, `T = 00001111`, `L = 2`, exact `KL = 0.01366 < 0.02371` | **PASS**. Both words are in the #506 class and `k* = 2`. The pair does **not** satisfy the multiple-length hypothesis (`h' = m h` with integer `m`) of nstar3 Sec. 4 / nstar2 Theorem B; it **does** refute the unqualified statements in nstar3 Sec. 5.1 and the nstar3 audit Secs. 2, 3.4, whose `(1/m)Z` / `||D||_1 >= 2/h'` step lacks the hypothesis `h \| h'`. Corrected statement in Sec. 1.3 |
| 2 | Primitive proportional survivors have `g >= 2`; at the first differing level `\|A\| >= 2` | **PASS** (both lemmas; proofs re-derived in Secs. 2.1–2.2) |
| 3 | Non-proportional pairs: `KL >= 2 lambda^2/(h^2 h'^2)` | **PASS** by the exact `k* = 1` marginal argument; no mixture-convexity step is used (Sec. 3) |
| 4a | Proportional, `k* = 2`: `KL >= 8 lambda^4 g^2/(h^2 h'^2)` | **PASS** (Sec. 4.1) |
| 4b | Proportional, general `k*`: `KL >= 8 (28/31)^{2L} g^2/(h^2 h'^2)` | **FAIL as proved**; the “at least four nonzero entries” step is false for tensors with only zero 1-marginals. Repaired proved bound: `KL >= 2 (28/31)^{2L} g^2/(h^2h'^2) >= 8 (28/31)^{2L}/B^4` for primitive survivors (Sec. 4.2) |
| 5 | Summary of what remains open for `KL >= c L/B^4` | **PASS with stated repairs** (corrected per-case mapping in Sec. 5; the `c = 5` value remains a labelled conjecture, not a proved bound) |

## 1. Claim 1: the witness and the missing hypothesis

### 1.1 Exact recomputation

`S = 000111` (`h = 6`), `T = 00001111` (`h' = 8`), `L = 2`, `g = 2`.
The 2-window laws (order `AA, AB, BB, BA`) are

    p_S = (1/3, 1/6, 1/3, 1/6),   p_T = (3/8, 1/8, 3/8, 1/8),

so `D = P_T^{(2)} - P_S^{(2)} = (1/24)(1,-1,1,-1)`,
`||D||_1 = 1/6 = 4g/(h h')`, whereas `2/h' = 1/4`. The verifier recomputes
the exact rational read laws and certifies

    KL(q_S||q_T) in [0.013655491, 0.013655491]
      <  2 lambda^4/h'^2              = 0.023713580,
      >  8 lambda^4 g^2/(h^2 h'^2)    = 0.010539369,
      >  2 lambda^4/(h^2 h'^2)        = 0.000756173.

So the unqualified bound is false on this pair, and the nstar5 Prop. 5.2
bound holds on it. The note's numbers are correct.

### 1.2 Class membership

* Primitivity: `000111` is not a power (its only possible period divides
  6 and would repeat a letter pattern with three `0`s and three `1`s in
  the wrong places); `00001111` likewise. Checked exactly.
* Singleton own-length `L`-spectrum fibre at `L = 2`: exhaustive over all
  binary words of lengths 6 and 8, the fibres have sizes 6 and 8,
  exactly the rotation classes. This also settles the DNA (four-letter)
  fibre: every length-2 window in either spectrum uses only the two
  letters `0,1`, every position of a candidate word lies in some window,
  so any word with the same spectrum is binary and was enumerated.
* Proportional compositions `(3,3)` and `(4,4)`; 1-window laws equal,
  2-window laws differ, so `k* = 2`.

**The witness is in the #506 class.** nstar5 Sec. 6 is correct on this.

### 1.3 Which hypothesis is missing in nstar3?

nstar3 Sec. 4 sets up `h < h' = m h` and `c_T = m c_S`, proves `k*`
exists via “the rotation class of `S^m` lies in `T`'s fibre” (which needs
integer `m`), and states `D` has entries in `(1/(m h))Z` and
`||D||_1 >= 2/h'` via `hD = C_T/m - C_S` with entries in `(1/m)Z`.
nstar2 Theorem B has the same setup with `m >= 2`. Read literally with
integer `m` (equivalently `a = 1`, i.e. `h | h'`), that theorem is
correct, and the witness (`6 ∤ 8`, `m = 4/3`) is outside it. nstar5's
Sec. 6 attribution is therefore imprecise if read against nstar3 Sec. 4.

But the unqualified form is stated elsewhere and was audited as proved:

* nstar3 Sec. 5.1: “If `k* = 2` (in particular for every pair whose
  2-window distributions differ), `KL >= 2 lambda^4/h'^2 >=
  2 lambda^4 L/B^4` … (US) holds with `c = 2 lambda^4` on that class” —
  no divisibility qualifier.
* nstar3 audit Sec. 2: setup `h' = m h`, `m >= 1` (integrality not
  stated), asserting `hD` entries in `(1/m)Z` is “the correct repair”,
  and Sec. 3.4: “`k* = 2`: `KL >= 2 lambda^4/h'^2`, uniformly …
  (**proved**)”.

For rational `m = b/a` with `a > 1` the lattice claim is false:
`C_T/m - C_S` has entries `(a C_T - b C_S)/b`, i.e. in `(1/b)Z`
(`b = h'/g`), not `(1/m)Z`. On the witness,
`hD = (1/4)(1,-1,1,-1)`, and `(1/4)/(3/4) = 1/3 ∉ Z`. Hence, **as stated
without the hypothesis `h | h'`, the audited nstar3 `k* = 2` result is
wrong**; nstar5's witness is a legitimate refutation of that unqualified
statement, not a misreading of Sec. 5.1/Sec. 3.4. The multiple-length
core (`h | h'`) is unaffected.

**Corrected statement.** Let `S,T` have proportional compositions,
`g = gcd(h,h')`, `k* = 2`. Then

    KL(q_S||q_T) >= (1/2) lambda^4 ||D||_1^2,
    ||D||_1 >= 4g/(h h')   (Sec. 4.1),

i.e. `KL >= 8 lambda^4 g^2/(h^2 h'^2)`. In particular:

* `h | h'` (`g = h`): `KL >= 8 lambda^4/h'^2`, which implies the audited
  `2 lambda^4/h'^2` (tightening by 4). Verifier instance:
  `01`/`0011` (`h=2, h'=4`), `||D||_1 = 1`, certified `KL > 8 lambda^4/h'^2`.
* `h ∤ h'`: only `KL >= 8 lambda^4 g^2/(h^2h'^2)` in general (with
  `g >= 2` for primitive survivors, `>= 32 lambda^4/(h^2h'^2)`); the
  weaker `2 lambda^4/(h^2h'^2)` of the nstar4 audit remains valid but is
  improved by the factor `4g^2 >= 16`.

## 2. Claim 2: `g >= 2` and `|A| >= 2`

### 2.1 Lemma 3.1 (`g >= 2`) — PASS

If `g = 1` and `c_T/h' = c_S/h` with `h = a`, `h' = b`, `gcd(a,b) = 1`,
integrality of `c_T = (b/a) c_S` forces `a | c_S(x)` for every letter, so
`c_S = a d`, `c_T = b d`, `sum d = 1`; `d` is a point mass and
`S = x^a`, contradicting primitivity (`a = h >= L >= 2`). The same
argument in general gives `c_S = (h/g)d`, `c_T = (h'/g)d`, `sum d = g`:
a primitive proportional survivor uses at most `g` letters, each
positive count a multiple of `h/g`. The verifier checks the arithmetic
form exhaustively for binary compositions with `h,h' <= 30` and ternary
with `h,h' <= 12`. This correctly retires the `g = 1` case treated as
live in the nstar4 note.

### 2.2 Lemma 3.2 (`|A| >= 2`) — PASS

At level `k*-1` the prefix laws agree, so `n_T(u) = m n_S(u)` and
`R_u = n_S(u,.) - n_T(u,.)/m` is zero-sum for every `u`. Summing,
`sum_u R_u = c_S - c_T/m = 0` by proportionality. If `A = {u_0}` then
`R_{u_0} = 0`, contradicting `u_0 ∈ A`. Hence `|A| >= 2` whenever
`k* >= 2` exists (it exists if `q_S != q_T`: `K^{⊗L}` invertible, so
equal `L`-window laws would give equal read laws). Checked on explicit
pairs in the verifier (including `001`/`000101` at `L = 3`, where
`k* = 3`; at `L = 2` that pair has `k*` undefined since the 2-window laws
agree, so it is not a Lemma 3.2 instance).

Remarks: Lemma 3.2 alone does not improve any proved KL bound, because
the valid proofs for `k* = 1,2` never average over prefixes (Sec. 3,
Sec. 4.1); it matters only for the (invalid) bridge and for the
classification of missed pairs in Sec. 5.

## 3. Claim 3: non-proportional pairs — PASS

`Delta = h'c_S - h c_T` is a nonzero integer vector with sum
`h'h - hh' = 0`, so `||Delta||_1 >= 2`. The difference of the
one-coordinate read marginals is `K Delta/(h h')`; `Delta` is sum-zero,
and `K = lambda I + (1-lambda)11^T/4` acts as `lambda I` on the sum-zero
subspace, so `||K Delta||_1 = lambda||Delta||_1` exactly. Data processing
under marginalization (KL decreases) and Pinsker
(`KL >= (1/2)||·||_1^2`) give

    KL(q_S||q_T) >= (1/2) lambda^2 ||Delta||_1^2/(h^2 h'^2)
                  >= 2 lambda^2/(h^2 h'^2) >= 2 lambda^2/B^4.

This is the exact `k* = 1` chain rule with a single component: there is
no mixture and no convexity step, so it does not inherit the nstar4
affinity-bridge gap, and the direction of every inequality is correct.
The verifier checks the marginal identity and the bound exactly on the
one-`C` pair. The bound is short of `(US)` by a factor `L` in the worst
case (`||Delta||_1 = 2` one-`C` shape, whose exact `KL = Theta(L/B^4)`
by the nstar-scale analysis; the one-marginal proof cannot see the `L`).
nstar5 states this correctly.

## 4. Claim 4: proportional pairs

### 4.1 `k* = 2`: `KL >= 8 lambda^4 g^2/(h^2h'^2)` — PASS

`D = P_T^{(2)} - P_S^{(2)}` has zero row and column sums (proportional
compositions `⇔` equal 1-marginals), hence `K D K^T = lambda^2 D`:
every term of `K = lambda I + (1-lambda)Pi` containing a `Pi` contracts
`D` over a full row or column. Entries are
`(h C_T - h' C_S)/(h h')` with `h = ga`, `h' = gb`, i.e. multiples of
`g/(h h')`. A nonzero matrix with zero row and column sums has at least
four nonzero entries (a nonzero entry forces a second in its row, a
second in its column, and a fourth in the second row), so
`||D||_1 >= 4g/(h h')`. Pinsker on the noisy 2-marginal (data processing
in the correct direction) gives the bound. The verifier checks
`K⊗K D = lambda^2 D`, the lattice, and the certified KL bound on three
pairs, including the witness (where `||D||_1 = 4g/(hh')` is attained) and
`0011`/`000111` (`||D||_1 = 1/3 = 4g/(hh')`, as nstar5 states).

### 4.2 General `k*`: the `8 (28/31)^{2L}` proof step fails

What is correct: `||K^{-1}||_{1->1} = 31/28` (column sums
`59/56 + 3/56`, checked exactly), so
`||K^{⊗L} v||_1 >= (28/31)^L ||v||_1` for every signed `v`. What is not
correct is the next step as written: “a nonzero tensor with zero
one-marginals has at least four nonzero entries”. Counterexample (as a
tensor): `D` supported on two points differing in one coordinate only,
e.g. `D = (g/(hh'))(e_{0…0} - e_{10…0})`, has zero one-coordinate
marginals (each marginal either cancels the pair or drops the differing
coordinate) but exactly two nonzero entries and
`||D||_1 = 2g/(h h')`. The four-entry claim is valid for matrices
(`k* = 2`, Sec. 4.1) but not for `L`-tensors from zero 1-marginals alone.
Additional window-law structure might restore four entries in some
regimes, but no such argument is given, so the constant `8` in
`8 (28/31)^{2L} g^2/(h^2h'^2)` is **not proved**.

**Repaired proved bound.** `D_L != 0` with total mass zero has at least
two nonzero entries, each a multiple of `g/(h h')`, so
`||D_L||_1 >= 2g/(h h')` and

    KL(q_S||q_T) >= 2 (28/31)^{2L} g^2/(h^2 h'^2).

For primitive survivors `g >= 2` (Sec. 2.1), hence also
`KL >= 8 (28/31)^{2L}/(h^2h'^2) >= 8 (28/31)^{2L}/B^4`. The exponential
in `L` and the missing factor `L` are unaffected; only the constants
`8 g^2` / `32` in the `B^-4` form are reduced to `2 g^2` / `8`. The
verifier confirms the repaired bound on explicit pairs. Whether the
stronger constant holds for window-law differences is open; this audit
neither proves nor refutes it.

## 5. Claim 5: what remains open — PASS with stated repairs

Corrected per-case status for `KL >= c L/B^4` ((US)) at `eps = 1/20`,
class pairs only:

| Case | Status |
| --- | --- |
| Cross-length, non-proportional (`k* = 1`) | Proved `KL >= 2 lambda^2/B^4` for all `L` (Sec. 3); short of (US) by `L` unless `L = O(1)`. (US) on this branch itself is true for the calibrating one-`C` family but unproved in general |
| Cross-length, proportional, `k* = 2` | Proved `KL >= 8 lambda^4 g^2/(h^2h'^2) >= 32 lambda^4/B^4` (Sec. 4.1); short by `L` unless `L = O(1)` |
| Cross-length, proportional, `k* >= 3` | Only the repaired exponential bound of Sec. 4.2. **OPEN**, uniformly in `L` |
| Same-length, `k* = 1` | Proved `KL >= lambda^2/h^2 >= lambda^2 L/B^4` (nstar4 audit repair) |
| Same-length, `k* = 2` | Proved `KL >= 8 lambda^4/h^2` |
| Same-length, `k* >= 3` | **OPEN** (nstar4 Theorem A bridge invalid; finite evidence only) |

Structural restriction of the open cross-length case (nstar5 Secs. 7,
8.3, 8.5; re-derived and spot-checked here): a proportional survivor
uses at most `g` letters with counts divisible by `h/g`. For `g = 2`,
equal 2-window laws force (via `n(xx) = c(x) - r_x`, giving
`r_x = a t_x`, `1 <= t_x <= d_x = 1`) all runs of length 1, i.e.
imprimitivity; hence primitive `g = 2` pairs have `k* = 2` and are
covered above. (Verifier: exhaustive binary check, `h,h' <= 16`; the
run argument itself is alphabet-general.) For `g = 3`, `d = (1,1,1)`
forces a permutation adjacency, a single cycle, and imprimitivity of
the longer word; `d = (2,1)` is the first genuinely open case (equal
2-spectra possible, e.g. `001`/`000101` at `L = 2`, where `000101` is
not singleton-fibre at `L = 2` — checked). A finite spot-check for
`d = (1,1,1)` with `a,b <= 3` found no counterexample, consistent with
the argument.

Repairs to nstar5 Sec. 7: (i) “exactly which pairs are missed” should
read as the inequality-level classification above, not a classification
of pairs whose KL is actually below target (unknown); (ii) the
repaired constants of Sec. 4.2 replace `32 (28/31)^{2L}/B^4` by
`8 (28/31)^{2L}/B^4`; (iii) Conjecture 7.1 (`c = 5`) is correctly
labelled a conjecture in nstar5 — the census minima (`5.336` at
`L = 2, h' <= 8`, reproduced here; one-`C` table minimum `5.467` over
`L <= 16`) are finite evidence only and prove no uniform constant.

No counterexample to (US) was found by nstar5 or in this audit's finite
checks; equally, no uniform proof exists for the open rows. nstar5's
headline (“(US) is not decided”, no milestone claim) is correct.

## 6. Ancillary sections (8.3–8.5, census)

* Sec. 8.3 (`g = 2` forces `k* = 2`): argument correct (see Sec. 5);
  exhaustive binary check reproduced.
* Sec. 8.5 (`g = 3`): `d = (1,1,1)` imprimitivity argument correct
  (permutation + connectivity of the Eulerian circuit); the
  `d = (2,1)` description and the `001`/`000101` example check out
  (both primitive, equal 2-window laws, `000101` fibre of size 2 at
  `L = 2`, hence outside the class at `L = 2` as stated).
* Sec. 8.1 census minima and Sec. 8.2 one-`C` ratios: reproduced by the
  verifier (`L = 2,3`, `h' <= 8`: all/proportional minima
  `5.336/27.966`, `6.701/65.206`; one-`C` minimum `5.467` over the
  stated grid). Finite evidence only, as labelled.
* Sec. 8.4 (domain-wall family): not load-bearing for Claims 1–5; the
  shipped verifier's values were not re-audited here.

## 7. Dependencies and scope

All `k*`-conditional statements are pure pair statements about KL and
need no pre-filter event. Where nstar5 invokes “survivors”, proportionality
is the imported pre-filter conclusion (nstar2 Lemma P, conditional on
the `1/(100 B^2)` letter-frequency event whose sample cost the earlier
audits flag); this audit does not re-open that dependency. The
correction in Sec. 1.3 should be propagated to citations of the nstar3
audit's Sec. 3.4 “uniformly” bullet: read `h | h'` there, or use the
general `8 lambda^4 g^2/(h^2h'^2)` form. No claim here changes the #506
goal, considers another noise rate, or asserts milestone 2 completion.

## 8. Evidence

`python3 docs/research/verify_506_nstar5_audit.py` checks, independently
of the shipped verifier:

* channel algebra, `1/56 = (1-lambda)/(4 lambda)`, `2 lambda^4`,
  `lambda^2`;
* the Sec. 6 witness: primitivity, singleton fibres (exhaustive binary,
  with the DNA-fibre argument of Sec. 1.2), proportionality, `k* = 2`,
  `D_2`, `||D_2||_1 = 1/6 = 4g/(hh') < 2/h'`, the `(1/m)Z` failure and
  `(1/b)Z` lattice, and certified KL brackets against all three bounds;
  an `h | h'` instance (`01`/`0011`);
* Lemma 3.1 arithmetic (binary `h,h' <= 30`, ternary `<= 12`) and
  Lemma 3.2 on explicit pairs;
* Prop. 4.1's marginal identity and certified bound on the one-`C` pair;
* Prop. 5.2's identity `K⊗K D = lambda^2 D`, lattice, norm, and certified
  bound on three pairs;
* `||K^{-1}||_{1->1} = 31/28` and the repaired Prop. 5.3 bound;
* `g = 2` exhaustive check (`h,h' <= 16`), the `g = 3` example and a
  bounded `d = (1,1,1)` spot-check;
* census minima (`L = 2,3`, `h' <= 8`) and one-`C` ratios (`L <= 16`).

All-parameter statements rest on the analytic arguments of Secs. 1–5;
finite checks are labelled as such.

## 9. Failed approaches and limitations

* Repairing Prop. 5.3's four-entry step from zero 1-marginals alone:
  refuted by the support-2 tensor of Sec. 4.2. A window-law-specific
  argument (contiguous-marginal equalities up to `k*-1`, de Bruijn
  connectivity) might restore a larger constant in regimes, but none is
  supplied in nstar5 and none was found here.
* Extending the `g = 2` run argument to `g = 3`, `d = (2,1)`: the run
  counts no longer force length-1 runs, and equal 2-spectra genuinely
  occur (Sec. 5), so the first open case is real.
* Reusing the shipped nstar5 verifier as proof: its witness, census, and
  Prop. 5.2 checks are correct (and independently reproduced here), but
  its Prop. 5.3 check only tests the bound on examples, not the
  four-entry step.

## Ledger

* **Question.** Independently audit the nstar5 cross-length separation
  note: the `2 lambda^4/h'^2` witness, `g >= 2`, `|A| >= 2`, the
  non-proportional and proportional bounds, and the open frontier for
  `KL >= c L/B^4`.
* **Result.** The witness falsifies the unqualified `2 lambda^4/h'^2`
  (certified `KL = 0.013655491 < 0.023713580`); nstar3's multiple-length
  core survives, but its unqualified Sec. 5.1 / audit Sec. 3.4 form is
  wrong as stated — missing hypothesis `h | h'`; corrected `k* = 2`
  bound `8 lambda^4 g^2/(h^2h'^2)`. Lemmas `g >= 2`, `|A| >= 2` pass.
  Non-proportional bound passes by the exact `k* = 1` argument.
  Prop. 5.2 passes. Prop. 5.3's constant 8 fails as proved (support-2
  tensor); repaired to `2 (28/31)^{2L} g^2/(h^2h'^2)`. (US) remains
  open exactly in the rows tabulated in Sec. 5; no counterexample found.
* **Epistemic class.** Independent analytical audit with certified exact
  finite verification; two statement-level repairs (missing
  divisibility hypothesis in the audited nstar3 summary; Prop. 5.3
  constant), the uniform separation explicitly open.
* **Assumptions.** `epsilon = 1/20` as above; primitive singleton-fibre
  truths; `L <= h,h' <= B`, `L >= 2`; pre-filter proportionality as an
  imported conditional input for survivor statements.
* **Evidence.** `verify_506_nstar5_audit.py` (ends `all checks passed`,
  61 checks); exact read laws with certified log brackets; the nstar3,
  nstar4-audit and nstar2 notes as cited context.
* **Failed approaches.** Four-entry support bound for tensors; extending
  the `g = 2` argument to `g = 3`; reading nstar3's `k* = 2` PASS as
  covering non-multiple lengths.
* **Recommended next packet.** Decide the first open proportional case
  (`g = 3`, `d = (2,1)`, `k* >= 3`): prove `KL >= c L/B^4` there by an
  argument that does not push lower bounds through read-side averaging,
  or exhibit a class pair with `KL = o(L/B^4)`. Propagate the Sec. 1.3
  correction to downstream citations of the nstar3 audit.
* **Branch and commit.** `research/506-s49-ns5audit-20261211`; commit
  recorded in the branch history. The audited branch was not edited.
