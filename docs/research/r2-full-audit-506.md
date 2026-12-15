# Independent audit of the full-read note for `R2_open` (#506 milestone 2, gap-map leaf `O2`, exactly `epsilon = 1/20`)

Status: **research audit note.** Session 50, 2026-12-15, branch
`research/506-s50-r2fullaudit-20261215`, based on
`origin/research/506-s50-r2full-20261215` at `1dfac76e` with
`origin/optimal-noisy` merged in. Audited files:
`docs/research/r2-full-506.md` and
`docs/research/verify_506_r2_full.py` (101 checks; re-run here only to
confirm the count and that it passes -- its printed frontier/`n_win`
values use the pre-repair formula of R1/R5 below and are **not** used as
evidence). Exactly `epsilon = 1/20` symmetric substitution throughout;
no other noise rate is considered. No Lean, no manuscript change, no
milestone completion. **`(SUP')` on `R2_open`, `(PSOUND)`, `X8'`, `O2`
and milestone 2 remain open.** The auditor wrote none of the audited
note.

Every finite fact below is recomputed by a separate exact checker,
[verify_506_r2_full_audit.py](verify_506_r2_full_audit.py) (standard
library only; exact integers and `Fraction`s; every logarithm a rigorous
scaled-integer bracket; no floating point and no randomness in any
decision; 70 exact checks in about 7 seconds). The analytical steps are
re-proved from the definitions in my own words. Agreement between
workers is not a promotion of a claim to a stronger epistemic class.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1`, including preprocessing and output).

## 0. Verdicts, per packet item

| Item | Subject | Verdict |
|---|---|---|
| 1 | Necessary condition `n D_B >= (u-1) ln 2` and frontier `636/954/1272` | **FAIL as written** (proof step reversed; stronger form false for arbitrary laws, unproved for the genome pair). Corrected condition proved here: `n D_B >= Lambda_u`, frontier `190/333/485` (R1-R3) |
| 2 | Pair structure at `L = 400` (1197 common, six differing, `R`, rank, TV, `Delta_inf`) | **PASS** (one prose repair in the proof of Theorem 2.1 item 1; statement true) (R9) |
| 3 | Exact-window `KL` values; "fails uniformly in `L`" | **PASS WITH REPAIR**: both `KL` brackets recomputed exactly (PASS); derived constants (`3.79 x 10^11`, factor `6.49 x 10^5`, `2.26 x 10^7`) are **false as derived** and corrected (R5); uniformity in `L` was overclaimed -- it is an estimate, not proved (R6) |
| 4 | Consistency with the merged r2open re-audit; no general lower bound or branch claimed | **PASS WITH REPAIR**: scoping of `345` correct; the "improving/larger" comparison and its gap-map propagation repaired (R3) |
| 5 | Imports at audited scopes, status honesty, gap-map entry, verifier | **PASS WITH REPAIR**: imports and `OPEN` status correct; ledger check-count (`96` vs `101`) and Sec. 7 classification of the scaling repaired (R7, R8); gap-map verifier prints OK after repair |

Repairs R1-R10 are applied to
[r2-full-506.md](r2-full-506.md) and the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md) on this branch. For each repair
the table in Sec. 6 states whether the original statement was false as
written.

## 1. Item 1: the necessary condition (FAIL as written; corrected form proved)

### 1.1 Which divergence, and what the proof must show

`D_B` is the Bhattacharyya divergence of the one-read laws,
`D_B(p,q) = -ln A(p,q)`, `A(p,q) = sum_y sqrt(p(y) q(y))`. For `n` iid
reads the affinity multiplies: `A(q_S^n, q_g^n) = A(q_S,q_g)^n =
e^{-n D_B}`.

Let `E` be the event (on reads *and* the branch's coins, including the
verifier's internal randomness and any adaptivity in its queries --
all of that is a channel applied to the read tuple) that the output is
a verified rotation of `g`. `(P-complete)` at `g` gives
`a := Pr_g[E] >= 1-eps`, `(P-sound)` at `S` (a rotation of `g` is not a
rotation of `S`) gives `b := Pr_S[E] <= eps`, where `eps = 2^-u`.
Hence `TV(q_S^n,q_g^n) >= a-b >= 1-2eps` by data processing. That part
of the note's Theorem 3.1 is correct, for randomized adaptive branches
in particular: no property of the branch beyond the two error bounds
is used.

### 1.2 The false step

The note then claimed `TV <= 1-A^n`, whence `A^n <= 2^{1-u}` and
`n D_B >= (u-1) ln 2`. The inequality `TV <= 1-A` is **backwards**:
`min(p,q) <= sqrt(pq)` summed gives `A >= 1-TV`, i.e. `TV >= 1-A`.
Counterexample (exact, checker Block E): `p=(1/2,1/2)`, `q=(1,0)` has
`TV=1/2` and `A^2=1/2`, so `A = 1/sqrt(2) > 1/2 = 1-TV`, i.e.
`TV = 1/2 > 1-A = 1-1/sqrt(2)`. So the proof of Theorem 3.1 as written
is invalid, and with it Corollary 3.2's `636/954/1272` (the bracket
arithmetic `635U < 2 ln 2 < 636U` etc. is itself numerically correct --
checker Block A verifies it -- but it was fed into a false inequality).

The stronger claimed form is also false for arbitrary law pairs: at
`n=1`, the Bernoulli pair `P=(1-eps,eps)`, `Q=(eps,1-eps)` with the
identity test has both errors exactly `eps` and
`D_B = -ln(2 sqrt(eps(1-eps))) = Lambda_u < (u-1) ln 2` for
`u >= 3` (since `2 sqrt(eps(1-eps)) > 2eps = 2^{1-u}`). For the genome
pair itself the stronger form is not disproved here -- it is simply
**unproved**: no argument in the note establishes it, and the true
`D_B` of the pair is only bracketed between `TV^2/2` and `U`.

### 1.3 The corrected condition (proved here)

Affinity does not decrease under coarse-graining: on each bin of a
partition, Cauchy-Schwarz gives
`sum_{bin} sqrt(pq) <= sqrt(p(bin) q(bin))`, so
`A(q_S^n,q_g^n) <= sqrt(ab) + sqrt((1-a)(1-b))`. With
`a >= 1-eps`, `b <= eps`, `eps <= 1/8`: write the right side as the dot
product of unit vectors `(sqrt a, sqrt(1-a))`, `(sqrt b, sqrt(1-b))`.
Their angles lie in `[0, arcsin sqrt(eps)]` and
`[arccos sqrt(eps), pi/2]` respectively, so they differ by at least
`arccos sqrt(eps) - arcsin sqrt(eps) = pi/2 - 2 arcsin sqrt(eps)`,
whose cosine is `2 sqrt(eps(1-eps))`. Therefore

```
e^{-n D_B} = A^n <= 2 sqrt(eps(1-eps)),   n D_B >= Lambda_u
  := -ln(2 sqrt(eps(1-eps))) = (1/2) ln(2^{2u-2}/(2^u-1)).
```

The Bernoulli pair above shows this cap is best possible from the two
error bounds alone. The second claimed inequality follows as before
from `D_B <= -ln(1-TV) <= TV/(1-TV)`:
`n TV/(1-TV) >= n D_B >= Lambda_u`. Corollary 3.3's numerator likewise
becomes `Lambda_u` (no numerical effect at the pair).

### 1.4 Corrected frontier (exact brackets)

At the pair `D_B <= U := -ln(1-TV)`, `TV = 49/22500`, so
`n >= Lambda_u/U`. Rigorous `ln` brackets (checker Block A) give
`189U < Lambda_3 < 190U`, `332U < Lambda_4 < 333U`,
`484U < Lambda_5 < 485U`, i.e.

```
n >= 190 (u=3),   n >= 333 (u=4),   n >= 485 (u=5).
```

## 2. Item 2: pair structure at `L = 400` (PASS)

Recomputed exactly (checker Block A), from
`S = v AC v GT v CA`, `T = v GT v AC v CA`, `|v|=398`, `h=1200`:

* `1200` distinct windows each; multiset intersection `1197`; three
  `+1` and three `-1` gaps, each multiplicity one;
* the six differing windows have middle `v` and connector pairs
  `+(A,A), +(C,G), +(T,C), -(T,A), -(C,C), -(A,G)`;
* `R(x,y) = sum_j eps_j K(a_j,x)K(b_j,y)` has exactly the six entries
  `R(A,A) = -R(A,G) = -R(T,A) = R(T,C) = 196/225`,
  `R(C,C) = -R(C,G) = -196/225`, all others `0`;
  `||R||_1 = 392/75`, `max|R| = 196/225`;
* `rank R = 2`: `row_G = 0`, `row_T = -(row_A+row_C)`, and the
  `(A,C)-minor` of rows `A,C` is `-(196/225)^2 != 0`;
* `q_S - q_T = (1/h) R (x) P_v` (linearity of the mixture; common
  windows cancel), so
  `TV = ||.||_1/2 = ||R||_1/(2h) = 49/22500`;
* `max_y |q_S-q_T| = (196/225)(19/20)^{398}/1200`, bracketed in
  `(9.8829, 9.8831) x 10^-13` -- the claimed `9.8830... x 10^-13`
  (rounded) is correct.

Membership facts actually used for `R2_open` are also rechecked
(Block B): primitive, every `(L-1)`-mer once, `6L <= 5h`,
`h^2 3136^L < L^2 3307^L`, and `dmin <= 2` (explicit window pair at
distance exactly `2`; only the bound `<= 2 < 127` is needed for the
exclusion, and `S` is not a rotation of `T`). The same membership
checks are repeated at `L=1000` (Block D).

One prose defect in the proof of Theorem 2.1 item 1 (a garbled
sentence about which connector-start windows are common) is repaired
(R9); the statement itself is true: the three first-letter-start
windows `ACv, GTv, CAv` are common, the three second-letter-start
windows differ on each side.

## 3. Item 3: exact-window `KL` and uniformity in `L` (PASS WITH REPAIR)

### 3.1 The `KL` values (PASS, independently recomputed)

For the exact-window statistic at either instance, with
`p_j = Pr_S[Y = w_j]`, `w_j` ranging over the `h` distinct `S`-windows,
and `p'_j` the same under `T`, plus the "other" cell:
`p_j = (19/20)^L f_j / h` with `f_j = sum_x 57^{-d(S_x,w_j)}`
(each matching coordinate contributes `19/20`, each mismatch a factor
`1/57` relative to it), and likewise for `p'_j`. I enumerate all pairs
at Hamming distance `<= 24` exactly (25 segments partition the read;
distance `<= 24` forces a mismatch-free segment by pigeonhole, so
segment-key candidates are complete; Hamming distance by exact 2-bit
encoding). The omitted tail is `< 1` per pair in units scaled by
`57^24`, i.e. `f_j in [F_j, F_j+h]/57^24`. The `KL` sum is then
bracketed with scaled-integer `ln` intervals (scale `10^40`).
This does not use the author's tail argument (shift-mismatch minima),
which I therefore do not endorse or refute.

* `L = 400`: `KL in (7.30, 7.31) x 10^-12` -- confirmed (value
  `7.3064717... x 10^-12`).
* `L = 1000` (fixed-seed word of the note): `KL` bracketed in
  `(1.2587, 1.2588) x 10^-25`, i.e. `1.258725... x 10^-25`, which rounds
  to the claimed `1.2587 x 10^-25` -- confirmed.

### 3.2 Derived constants (FALSE as written; corrected)

The note fed these `KL` values into the false `(u-1) ln 2` condition
(R1). With `D_B(p,p') <= KL/2` (Jensen, correct as stated) and the
corrected `n D_B >= Lambda_u`, the exact-window kind needs
`n >= 2 Lambda_u/KL`: at `u=3`, `>= 1.1 x 10^11` reads at `L=400`
(checker bracket `(1.1,1.2) x 10^11`), not `3.79 x 10^11`.

The comparison bound "optimal needs at most `5.85 x 10^5`" used the
same unjustified `(u-1) ln 2` factor on the other side. A rigorous
sufficient bound: the likelihood-ratio test has each error at most the
error sum `sum_y min(p^n,q^n) <= A^n = e^{-n D_B} <= e^{-n TV^2/2}`;
`880000` reads suffice at `u=3` since `880000 * TV^2/2 > 3 ln 2`
(checker Block C). Hence the kind is more than `1.28 x 10^5` times
suboptimal on the pair (not `6.49 x 10^5`).

At `L=1000`: `max(c_q,C_0) >= 2 Lambda_3/(KL_hi * 4*3000^4*3003) >
6 x 10^6` (checker; value about `6.75 x 10^6`), not `2.26 x 10^7`.
The qualitative conclusions survive (suboptimality at `L=400`; a large
forced constant at `L=1000` against `(Upoly)`), the constants do not.

### 3.3 Uniformity in `L` (overclaimed; downgraded to an estimate)

Remark 4.2 itself labels the `(20/19)^L` growth a crude estimate and
the `2^4149` crossing "not verified at that `L`". But the following
paragraph asserted that along the construction the required constant
"grow[s] without bound in `L`, so no constant uniform in `L` works",
and Sec. 7 listed the scaling under "Proved here". That is **not
proved**: it would need a `KL` upper bound for general `L` together
with the seed-word properties (shift-mismatch minima, membership) at
every large `L`; only `L=400` and `L=1000` are verified. Repaired
(R6, R7): what is proved is the `L=1000` bound
`max(c_q,C_0) >= 6.7 x 10^6` for the exact-window kind at that instance;
unbounded growth in `L` is recorded as a scaling estimate/conjecture,
not a theorem. (The sup-norm ball paragraph of Sec. 5 is explicitly
not claimed as a refutation; its radius formula is the standard
Hoeffding-plus-union-bound radius -- now labelled as not proved in the
note, R10 -- and only its arithmetic is checked there.)

## 4. Item 4: consistency with the r2open re-audit (PASS WITH REPAIR)

The merged re-audit
([r2-open-reaudit-506.md](r2-open-reaudit-506.md), on
`origin/optimal-noisy`) repaired the sub-read class to *union extent
at most `L-1` over the whole interface* and qualified `345` as a
necessary condition for `m`-full-read branches only. The r2-full note
quotes the `345/402/431` only in that qualified form (abstract,
comparison) -- that scoping is correct, and I rechecked the exact
arithmetic `344 TV < 3/4 <= 345 TV` etc. (checker Block E).

What does not survive is the comparison built on R1's numbers
("larger numbers", "improving", ratios `1.843/2.373/2.951" in the gap
map): with the corrected frontier `190/333/485` *total* reads, the
general bound is numerically weaker at `u=3,4` and stronger at `u=5`,
and in any case counts a different quantity (`n` total reads for an
arbitrary branch vs `m` fully-read reads for a sub-read-plus-`m`
interface). Repaired in both places (R3).

Nothing in the note claims a general lower bound for `O(nL)`
algorithms or constructs a branch: the verdict table says NOT
DELIVERED, Sec. 5 leaves the positive direction open at the same
support/testing step, and Proposition 5.1 (the reduction of any
promise-scale refutation to an `N*` upper bound) I rechecked -- its
logic is correct and does not use the false constants. The
histogram-ball discussion correctly notes a subset acceptance region
escapes the full-ball bound.

## 5. Item 5: imports, status, gap map (PASS WITH REPAIR)

Imports are used at their audited scopes (spot-checked against the
merged tree): Definitions V/P and `X5` items 1-4
([composition3-promise-506.md](composition3-promise-506.md) Sec. 1,
3.2, 4, audited); the pair and `C_506 cap R2` membership
([r2-mass-506.md](r2-mass-506.md) Theorem 4.2, audited); `R2_open`
membership ([r2-open-506.md](r2-open-506.md) Theorem 2.1, proved
there); per-read blindness
([r2-mass-fp-506.md](r2-mass-fp-506.md) Sec. 4.1, audited with R10);
`(Upoly)` ([psound-wide-506.md](psound-wide-506.md) Sec. 4.1,
independently audited PASS with repair R-W4 in
[psound-wide-audit-506.md](psound-wide-audit-506.md); the note uses it
at `B >= L >= 2`, `u >= 3`, inside scope). `X5(5)` is correctly labelled
OPEN and never used.

Status honesty: `O2` OPEN, no certificate, no milestone claim --
correct, except for the repaired items: the ledger's evidence line
said "96 exact checks" (the author's verifier has 101; **false**,
R8), and Sec. 7 classified Remark 4.2's scaling as proved (**false
classification**, R7). The `O2` progress entry existed in the merged
gap map but propagated the false frontier/constants and the
uniform-growth assertion; it is repaired here (R3, R5, R6) and now
carries the audit verdict. After repair,
`python3 docs/research/verify_506_m2_gap_map.py` prints
`OK: 705 gap-map checks passed`, and
`python3 scripts/check-research-docs.py` passes.

## 6. Repair ledger

| # | Location | Repair | Statement false as written? |
|---|---|---|---|
| R1 | Theorem 3.1, Sec. 1.4 | `TV <= 1-A^n` replaced by affinity coarse-graining; `(u-1) ln 2` replaced by `Lambda_u` | **Yes** -- the step is reversed; the stronger form is false for arbitrary laws and unproved for the pair |
| R2 | Corollary 3.2, abstract item 1 | Frontier `636/954/1272` replaced by `190/333/485` | **Yes** -- unsupported derivation (bracket arithmetic itself was correct) |
| R3 | Comparison after Corollary 3.2; gap-map `O2` | "improving/larger" comparison replaced by the correct `n`-vs-`m` scoping | **Yes** |
| R4 | Remark 2.2 | Optimal-test bound `5.85 x 10^5` replaced by the sufficient `880000` Bhattacharyya bound | **Unsupported as written** -- same unjustified factor; the bound itself was not established |
| R5 | Theorem 4.1, abstract item 3, verdict table, Sec. 5, ledger | `3.79 x 10^11` -> `>= 1.1 x 10^11`; factor `6.49 x 10^5` -> `> 1.28 x 10^5`; `2.26 x 10^7` -> `>= 6.7 x 10^6`; Corollary 3.3 numerator -> `Lambda_u` | **Yes** (as derived; overstated by the factor `(u-1)ln2/Lambda_3`) |
| R6 | Remark 4.2 following paragraph; Sec. 5 bullet; gap map | "grows without bound / fails uniformly in `L`" downgraded to a labelled scaling estimate; proved content is the `L=1000` bound | **Overclaimed** -- not proved (truth open), so false as a proved assertion |
| R7 | Sec. 7 | Scaling moved from "Proved here" to estimates | **Yes** (classification) |
| R8 | Ledger, Evidence | "96 exact checks" -> "101 exact checks" | **Yes** (count) |
| R9 | Proof of Theorem 2.1 item 1 | Garbled common-window sentence rewritten | No -- statement true, prose only |
| R10 | Sec. 5 sup-norm bullet | Radius formula labelled standard but not proved in the note | No refutation was claimed; documentation repair only |

Unrepaired claims that passed as written: Theorem 2.1 items 1-5
(statements), the `KL` brackets of Theorem 4.1, Proposition 5.1, the
`OPEN` status everywhere, and all audited imports at their scopes.

## 7. Finite checker

[verify_506_r2_full_audit.py](verify_506_r2_full_audit.py) runs 70
exact checks in about 7 seconds, standard library only, with no
floating point in any decision:

* **ln machinery sanity**: `ln 2` bracket inside
  `(0.6931471805, 0.6931471806)`, width `< 1e-30` (scaled-integer
  `atanh` series with geometric tail bound).
* **Block A**: pair structure (1197 common, six differing windows,
  `R` entries/`||R||_1`/`max|R|`, rank-2 witnesses, `TV=49/22500`,
  `Delta_inf` bracket), the old bracket arithmetic (noted as
  misapplied), and the corrected frontier brackets
  `189U < Lambda_3 < 190U` etc.
* **Block B**: primitivity, `(L-1)`-mer uniqueness, `h in R2`
  (exact integer form), an explicit distance-2 window pair,
  `S` not a rotation of `T`.
* **Blocks C-D**: exact-window `KL` brackets at `L=400` (inside
  `(7.30,7.31)e-12`) and `L=1000` by close-pair enumeration with a
  `57^-25`-scaled tail interval; corrected `n_win`, `N_ub` ratios,
  the `880000` sufficient bound, and the `> 6 x 10^6` forced constant;
  `L=1000` membership checks.
* **Block E**: the `TV > 1-A` counterexample arithmetic, the binary
  affinity cap at `u=3`, and the `345/402/431` frontier sides.
* **Block F**: repaired texts present, false frontier absent, in the
  note and the gap-map `O2` entry.

## Ledger

**Question.** Independent audit of the full-read note for `R2_open`
(Theorem 3.1 necessary condition and frontier; Theorem 2.1 pair
structure; Theorem 4.1 exact-window `KL` and uniformity in `L`;
consistency with the r2open re-audit; imports/status/gap-map),
re-deriving from the definitions with exact computation only.

**Result.** Item 1 **FAIL as written** (the `TV <= 1-A^n` step is
reversed; corrected condition `n D_B >= Lambda_u`, frontier
`190/333/485`). Item 2 **PASS**. Item 3 **PASS WITH REPAIR** (`KL`
brackets confirmed; derived constants corrected to `>= 1.1 x 10^11`
reads, suboptimality `> 1.28 x 10^5`, `L=1000` forced constant
`>= 6.7 x 10^6`; uniformity in `L` downgraded to an estimate). Item 4
**PASS WITH REPAIR** (`345` scoping correct; comparison repaired).
Item 5 **PASS WITH REPAIR** (imports/status correct; count and
classification repaired; gap-map verifier OK). `O2` stays **OPEN**;
no branch, no general lower bound, no milestone completion.

**Epistemic class.** Audit: analytical re-derivation (the corrected
Theorem 3.1 and the affinity/angle argument are proofs) plus exact
finite computation (the checker). Repaired statements are proved in
the corrected form stated in the repaired note; the withdrawn stronger
form is refuted for arbitrary laws by an exact Bernoulli example and
left open for the genome pair. No new lower bound for general
algorithms.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
Definitions V/P and the audited imports at their scopes (Sec. 5);
`(Upoly)` at its audited scope for Corollary 3.3 / Theorem 4.1 ratios.

**Evidence.** [verify_506_r2_full_audit.py](verify_506_r2_full_audit.py),
70 exact checks;
[verify_506_m2_gap_map.py](verify_506_m2_gap_map.py) prints OK on the
merged tree; `python3 scripts/check-research-docs.py` passes; the author's verifier
re-run only for its check count (101).

**Failed approaches.** (i) The audited note's `TV <= 1-A^n` route to
`(u-1) ln 2` (reversed inequality; refuted above). (ii) The
`57`-power exact `KL` sum over all window pairs at `L=1000` by naive
`Fraction` summation (denominator explosion; replaced by close-pair
enumeration with a scaled tail interval). (iii) A uniformly-in-`L`
refutation of the exact-window kind from two instances (needs a
general-`L` `KL` upper bound; remains an estimate).

**Recommended next packet.** Either (a) prove a general-`L` upper bound
on the exact-window per-read `KL` along this construction (with the
seed-word properties at every large `L`), turning the uniformity-in-`L`
estimate into a theorem or refuting it; or (b) sharpen the pair-specific
lower bound on `D_B(q_S,q_T)` at `L=400` to see whether any frontier
above `190` at `u=3` is provable for the genome pair itself; or (c) the
positive `(SUP')`/`(PSOUND)` direction on `R2_open`, tested first on
this pair.

**Branch and commit.** `research/506-s50-r2fullaudit-20261215`, based
on `origin/research/506-s50-r2full-20261215` at `1dfac76e` with
`origin/optimal-noisy` merged in; see git log for the tip commit.
