# Independent audit of `short-read-long-genome-final-506.md` (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r4faudit-20261211`, based on `origin/optimal-noisy` at
`dd03972`. The auditor wrote neither the audited note nor its verifier. The
audited objects are
`docs/research/short-read-long-genome-final-506.md` and
`docs/research/verify_506_short_read_long_genome_final.py`, fetched from
`origin/research/506-s49-r4fix-20261211` at `8353be8`; the audited branch was
not edited. This audit settles no milestone, supplies no estimator, proves no
general lower bound, and makes no Lean claim. Exactly `epsilon = 1/20` is
considered; no other noise rate is discussed.

Context was read on `origin/optimal-noisy` at `dd03972`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (the
controlling plan and scope lock),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, the selector `X3'`, `X4`, `X5`, `X6'`),
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md) (the
coordinate certificate, `C0 = 2^4096`, `c_q <= 2^4140`, `(P-sound)` for every
truth),
[short-read-long-genome-506.md](short-read-long-genome-506.md) with
[short-read-long-genome-audit-506.md](short-read-long-genome-audit-506.md)
(the parent `R4` note and the holdout repair this note applies),
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) (`#550`),
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) (`#551`),
[projected-dense-prefix-506.md](projected-dense-prefix-506.md) (`#553`),
[dense-split-certificate-506.md](dense-split-certificate-506.md) (the moment
identity), and
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(`X5(2)`), [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`). Where a note and its audit disagree, the audit's corrected
statement is used.

Companion finite verifier:
[`verify_506_short_read_long_genome_final_audit.py`](verify_506_short_read_long_genome_final_audit.py)
(standard library only; exact integers and `Fraction`s; a rigorous rational
bracket for `ln 2`; it imports neither the audited verifier nor any shipped
verifier; 109573 checks, about 0.2 s).

## 0. Verdicts

Verdicts are per packet item: **PASS**, **PASS with repairs**, **FAIL**, or
**OPEN** (for the status question of item 4). "PASS with repairs" means the
mathematical conclusion survives after the repair written here; the audited
text does not contain that repair.

| # | Packet item | Verdict |
|---|---|---|
| 1 | Holdout repair: train on `n1 = floor(n/2)`, certify on the `n2 = ceil(n/2)` holdout, conditional independence, and doubling `C0` restores every inequality | **PASS with repairs** (one missing length line; Theorem 2.5 should be read at `L < 400` where its constant inequalities are checked) |
| 2 | Uniform constant `C0* = max_{L<400} C0'(L)`, attained at `L = 399`, `C0* < 2^2599 < 2^4096`; `O(nL)` work constant bounded on `L < 400` | **PASS** (recomputed exactly; bit lengths confirmed) |
| 3 | `F*` is (P-complete) on `R4` and (P-sound) for every truth at every `L < 400` with `n >= C0* N*`, independent of `B, delta, h`; one constant `2^4096` covers `R0`-`R4`, so `X6'` is closed for `L < 400` | **PASS with repairs** for `F*` on `R4`; the `R0`-`R4` family is an interface statement, not a rebuilt selector |
| 4 | What the composition needs for `R4` at `L >= 400` | **OPEN**; the only branch covering it is the dense prefix `#553` (P17), (P-sound) open |
| 5 | The verifier runs; its checks are meaningful and exact | **PASS with qualifications** |
| 6 | Merge safety into the current `origin/optimal-noisy` tip; zero `Merge pull request` commits | **PASS** |

Headline: **the holdout repair is valid and the uniform constant is what the
note says it is.** Training on `floor(n/2)` reads and certifying on the
`ceil(n/2)` holdout restores the per-pair bounds conditional on the candidate
list, and `C0'(L) = 2 C0(L)` compensates `n2 >= n/2` in every displayed
inequality. Exact recomputation gives `C0* = 2 C0(399)`, with `C0(399)` of
2598 bits and `C0*` of 2599 bits, so `2^2598 <= C0* < 2^2599 < 2^4096`. The
finite-range uniformity on `L < 400` is then real, but it is a fixed-`L`
extension on a finite range, which the scope lock excludes from the target;
it is not `L`-uniform for all `L`. `R4` at `L >= 400` remains open.

## 1. Setting

The benchmark of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
is used unchanged: exactly `eps = 1/20` symmetric substitution, primitive
circular DNA truths of unknown length `h >= L >= 2` with a singleton own-length
`L`-spectrum fibre, `n` iid oriented uniform-start reads of common length `L`,
the estimator gets neither `h` nor `B`, and `N*(B,L,delta)` is the minimax
requirement with a comparator that knows `B`. The target asks for
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`, with
worst-case word-RAM `O(nL)`.

Definition P and Definition V are those of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2, audited
in [composition3-audit-506.md](composition3-audit-506.md): a branch is
promise-certified with `C_0, c_q` if it is (P-complete) on its home class with
`N_q <= c_q N*` and (P-sound) for every truth at `n >= C_0 N*`, using one fixed
deterministic `O(nL)` verifier `VERIFY_u` of which no soundness is assumed.

The audited note fixes `L`, defines `F*` (the dense training chain plus a
coordinate certificate), and states

```
V = 3307/3136,  D = 4^L,  K = ceil(L sqrt(V^L)),
K4 = max(64 K, ceil((D K L)^(1/4))),   R4 = {h >= K4},
c_L = 2 lambda^2 (28/31)^(2L),  lambda = 14/15,  c_B = 1/52500,  C_U = 2^13,
kappa(L) = c_L min( c_B/(4L), c_B L^3/(64 K^4), 10^-8/(L (L+2K)^2) ),
C0(L) = max( 573440000, 36, 16384, 23334,
             ceil(2^13 3 K4 60^L/(c_B L^3)),
             ceil(2^13 3 K4 60^L/(10^-8 L)),
             ceil(2^27 3 K4 D/kappa),
             ceil((52 D/(3 kappa))(K+3/2)) ),
C0'(L) = 2 C0(L),   C0* = max_{2 <= L <= 399} C0'(L).
```

`R4` is exactly `{h >= 64K} cap {h^4 >= D K L}` by the definition of `K4`.

## 2. Item 1: the holdout repair

### 2.1 Conditional independence

The audited Lemma 2.1 is correct. The `n` reads are iid with law `q_S`, and
the training block `Y_1..Y_{n1}` and the holdout block `Y_{n1+1}..Y_n` are
disjoint coordinate sets, hence independent. Conditioning on the training
block leaves the holdout law `q_S^{tensor n2}`. The candidate list (the
eligible lengths, their rounded spectra and their order) is a function of the
training histogram, and the training event `E` is training-measurable. So
conditional on training (and on `E`), the list is fixed and the holdout is iid
`q_S`. This is exactly the hypothesis Lemma 2.4 (the per-pair certificate)
needs, with `n2` in place of `n`. `n2 = n - floor(n/2) = ceil(n/2) >= n/2`.

### 2.2 Doubling restores every inequality

I went through every place where the read count enters the parent proof and
the audited Theorem 2.5. With `C0' = 2 C0` and `n >= C0' N*`, so
`n2 >= n/2 >= C0 N*`:

| step | read count used | with the holdout and `C0' = 2 C0` |
|---|---|---|
| guards `U >= h`, `D <= n/4`, `n >= 4`, `u <= n` | total `n` | unchanged (and easier, since `C0' >= C0`) |
| training Bernstein guard `n1 u0^2 >= 3 V^L a` | `n1 = floor(n/2)`, `nL >= C_U U^4 u` | `n1 >= n/4` for `n >= 4`; unchanged |
| (P-complete), wrong candidate | `n2 K_0 >= C0 N* (c_B B^4 u/L) (c_L/(4h^4)) >= C0 kappa u` | restored exactly |
| (P-complete), truth certificate | `A^2/2 >= (u+1)ln2 + ln(2D)` | no `n`; unchanged |
| (P-sound), `B > L`, `h >= 2K` | `n2 K_0 >= (n/2)(C0' c_B c_L u/(4L)) = C0 c_B c_L u/(4L)` | restored exactly |
| (P-sound), `B > L`, `h < 2K` | `n2 K_0 >= (n/2)(C0' c_B c_L L^3 u/(64K^4))` | restored exactly |
| (P-sound), `B = L` | `n2 K_0 >= (n/2)(C0' 10^-8 c_L u/(L(L+2K)^2))` | restored exactly |
| union bound | none | `2^-7 + 2^-1 + 2^-3 = 81/128 <= 1` |

The three soundness lines use `kappa <= c_L c_B/(4L)`,
`kappa <= c_L c_B L^3/(64K^4)` and
`kappa <= c_L 10^-8/(L(L+2K)^2)` respectively, which hold by the definition
of `kappa` as a minimum. The `2^27` and `52/3` entries of `C0` give
`n2 K_0 >= 2^14 A^2 D` and `3 n2 K_0/(52D) >= (K+3/2)u`; the verifier checks
the corresponding inequalities at `u = 3`. So yes: doubling `C0` restores
every inequality, and it is tight in the sense that the holdout half is
exactly what the factor 2 pays for.

### 2.3 One missing line: the verifier's length guard

This is the one repair. In the holdout call the verifier is given `n2` reads,
so its step 1 (Sec. 1.5) is

```
L <= |g| <= n2 + L + 1,
```

not `n + L + 1`. The note does not state why the truth's certificate passes
this guard. It does: for `B > L`, `n2 >= C0 N* >= C0 c_B B^4 u/L` and
`C0 c_B u >= 1`, so `B^4 <= n2 L` and
`B <= (n2 L)^{1/4} <= n2 + L + 1`; for `B = L`, `h = L <= n2 + L + 1`. Since
the truth has `h <= B`, its certificate passes. Wrong candidates with
`|g| > n2 + L + 1` are simply rejected, which is harmless for soundness.
Without this line the completeness proof has a gap for `h > n2 + L + 1`;
with it the gap closes. The same kind of missing line was already recorded in
the parent audit for `U >= B`.

### 2.4 The stated range of Theorem 2.5

Theorem 2.5 is stated for `L >= 2`, but the defining inequalities of `C0(L)`
are machine-checked only for `L = 2..399`; the note's own headline is `L < 400`.
For `L >= 400` the theorem should be read as conditional on those analytic
inequalities (the parent audit found the all-`L` exponent checks plausible but
only `L < 400` machine-checked). This is a presentation repair, not a defect in
the `L < 400` result audited here.

## 3. Item 2: the uniform constant

### 3.1 Exact recomputation of `C0*`

My verifier recomputes, independently and with exact integer/`Fraction`
arithmetic (own integer square and fourth roots, own `ln 2` bracket), for
`L = 2..399`:

* `K` by the exact comparison
  `(K-1)^2 3136^L < L^2 3307^L <= K^2 3136^L`;
* `K4 = max(64K, ceil((DKL)^{1/4}))` with `K4^4 >= D K L`;
* `c_L`, `kappa` and all eight terms of `C0(L)`.

Results:

* the maximum of `C0(L)` is **strictly attained at `L = 399`**; no other `L`
  ties or exceeds it;
* `C0(399)` has **2598 bits**, so `C0* = 2 C0(399)` has **2599 bits**;
* `2^2598 <= C0* < 2^2599` and `2^2599 < 2^4096`.

So the audited Proposition 3.2 is correct, including the exact bit lengths
(the audited verifier prints the bit length but does not assert it; mine
asserts it). As a cross-check, `C0(2) = 13654425106278272488504` agrees with
the value recorded in the parent audit, and the audited verifier's own
recomputation gives the same maximum location and bit length.

### 3.2 The `O(nL)` work constant on `L < 400`

At each fixed `L` the work bound of the parent note is `O(nL)` with a constant
built from `L`-only quantities: the histogram (constant 1), the inverse
tensor (`1/2 + D/n <= 3/4` on guard-passing inputs, `D <= n/4`), the event
sweep (`U + D <= n + L + 1 + D = O(n)`), at most `5K` roundings and spellings,
and at most `5K` verifier calls each `O(nL)` (with the verifier's own
`D^2 L` constant). No term depends on `B`, `delta`, `h` or the truth.

On the finite range `L < 400` this constant is bounded: each `L` gives a finite
number and the range is finite, so the supremum is a maximum. Concretely, my
verifier checks that the `L`-only factors `K4`, `D`, `5K` and `D^2 L` all have
their maximum at `L = 399` (bit sizes 208, 799, 27 and 1605). This is a
finite-range statement only. The constant is **not** bounded as `L -> infinity`:
on a guard-passing input the training step touches all `D = 4^L` windows and
`U >= 64K` forces `nL >= C_U 64^4 K^4 u`, so any `O(nL)` constant is at least

```
4^L/(C_U 64^4 K^4 u) >= (4/V^2)^L/(C_U 64^4 L^4 u),
```

and `4/V^2 = 39337984/10936249 > 3`. This is a method obstruction for this
construction, not a lower bound on the problem.

### 3.3 Divergence of `C0(L)`

The audited Proposition 3.3 is correct. My verifier checks the exact rational

```
c = 2^27 3 (384/5) 210000 225/392 = 26091926323200000/7
```

and `C0(L) >= c L^2 (961/196)^L` for `L = 2..399`, with the right-hand side
strictly increasing and `961/196 > 1`. Hence `C0(L) -> infinity`. The proof
uses only the seventh term of `C0`, `K4 >= 64K >= 384L/5`, `D = 4^L` and
`kappa <= c_L c_B/(4L)`; I re-derived that chain.

## 4. Item 3: the promise statement and the combined constant

### 4.1 `F*` on `R4` at every `L < 400`

Theorems 2.5 and 3.1 give, for every `L in {2,...,399}`, a promise-certified
branch with

```
H_q = R4,   C_0 = c_q = C0*,   N_q(B,L,u) = C0* N*(B,L,2^-u).
```

The monotonicity step is correct: a promise with constants
`(C0'(L), C0'(L), C0'(L))` implies one with any larger constants, because the
(P-complete) read threshold only increases and the (P-sound) event is bounded
at the smaller threshold. `C0*` is a numeral depending on nothing, and
`C0(L)` depends on `L` only, so the constants are independent of `B`, `delta`,
`h` and the truth. **PASS** for `F*` at `L < 400`, with the repairs of Sec. 2.

This is a fixed-`L` statement on a finite range of `L`. It is not the target's
single `L`-uniform algorithm: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) excludes
fixed-`L` extensions, and the note itself says it is not milestone progress.
The finite-range constant is uniform in the sense that one numeral works for
all `L < 400`; that is a legitimate finite-range reading, not uniformity in
`L` for all `L`.

### 4.2 The combined `2^4096` family

The arithmetic is correct:

* the short-read branch has `C_0 = 2^4096` and `c_q <= 2^4140` at `L < 400`
  (audited);
* `F*` has `C_0 = c_q = C0* < 2^2599 < 2^4096 <= 2^4140`;
* hence `C_0 = 2^4096` and `c_q <= 2^4140` dominate both branches, and the
  home classes `R0 u R1 u R2 u R3` and `R4` partition `C_506` by `X4`.

The shared-verifier Lemma 4.2 is correct on its stated range
`L <= |g| <= n+L+1`: the short-read verifier's steps 1-2 imply the `R4`
verifier's steps 1-2, and both run the same coordinate test with the same
`A^2 = 2^13(u+K4+L+1)`. Claim 3 (the transfer of the short-read (P-sound)) is
right because its Theorem 6.1 bounds the coordinate-test acceptance of a wrong
home word, and the `R4` verifier can only accept a subset of those events.
Claim 2 (the transfer of (P-complete)) needs the length line of Sec. 2.3,
which holds.

Two qualifications. First, a "family" is not a branch: the selector `X3'`
requires a finite family with one fixed verifier, and the note does not
rebuild the selector or schedule the short-read branch (it says so: "the full
composition with the common verifier is not rebuilt in this note"). Second,
`X6'` is the `R4` obligation, and it is closed at `L < 400` by `F*` alone; the
`R0`-`R4` family statement is an additional interface observation. With those
qualifications, **PASS with repairs**.

## 5. Item 4: `R4` at `L >= 400` in the composition

**It is open.** On `origin/optimal-noisy` at `dd03972` the branch that covers
all of `R4` at `L >= 400` is the dense prefix

* [projected-dense-prefix-506.md](projected-dense-prefix-506.md) (`#553`,
  P17): condition (A) is exactly `h >= 64K`, `h^4 >= D K L`, i.e. `R4`, with
  no `L >= 400` restriction; it gives the complete/dense side
  (`n >= C N*`, error `2^-t`, `B > L`). Status: independently audited at
  `9dcdd1f` (PASS for the new projected-distance claims, conditional on the
  audited `#550`/`#551`). Its **(P-sound) is open**:
  [composition3-promise-506.md](composition3-promise-506.md) Sec. 6.4 lists
  `X6'` (P-sound) as OPEN, since no argument bounds spurious verification on
  non-dense truths.

The other dense notes do not change this:
[dense-certified-prefix-506.md](dense-certified-prefix-506.md) (`#551`, P16,
audited at `00e2dad`) proves the stronger `h^4 >= D K^2`, which is a subset of
`R4`, and [monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
(`#550`, P15) covers its dense condition (D) plus heavy-cycle alternatives;
neither supplies (P-sound). The short-read branch's (P-sound) is proved with
`C0 = 2^4096` only for `L < 400`, and `F*` has no `L`-uniform constant
(`C0(L) -> infinity`, Sec. 3.3). So what the composition needs for `R4` at
`L >= 400` is exactly an `L`-uniform (P-sound) argument (and an `L`-uniform
work bound), or a lower bound; none is available on this tip.

## 6. Item 5: the verifier

I ran `python3 verify_506_short_read_long_genome_final.py` read-only: it prints
`short-read-long-genome final checks passed` in about 0.4 s. It uses only the
standard library, exact integers and `Fraction`s, and a rigorous rational
`ln 2` bracket; there is no floating point, randomness or Monte Carlo. The
`K`/`K4` computations are exact integer root comparisons with correction
loops, so they are exact.

The checks are meaningful and map to the proof:

* **A-C** check the regime arithmetic and every defining inequality of
  `C0(L)` at `u = 3`: the two guards, the two `s >= A` bounds, the `2^27`
  (X >= 128 A s) entry, the `52/3` Bernstein entry, verifier completeness and
  the `3A^2/26` exponent with the union bound over `M <= 5K`. These are the
  inequalities the proofs actually use.
* **D** checks `n2 = ceil(n/2) >= n/2` for `n <= 10000`, the doubling and
  `C0*` attained at `L = 399` with `C0* < 2^2599 < 2^4096`.
* **E** checks the divergence lower bound with exact rationals and its strict
  increase.

Qualifications: the script does not assert the exact bit lengths claimed in
Proposition 3.2 (it prints the bit length of `C0*`; mine asserts 2598/2599);
the checks at `u = 3` are sufficient because the relevant ratios are
decreasing in `u`, which is not literally "each is linear in `u`"; and it does
not check the verifier length line or the combined-family interface. These are
minor. **PASS with qualifications**; as the note says, it proves no analytical
statement.

## 7. Item 6: merge safety

At `origin/optimal-noisy = dd03972`:

* merge-base of `origin/optimal-noisy` and the audited branch: `b9eb267`
  (the branch's base; an ancestor of the tip);
* the audited branch adds exactly two files,
  `docs/research/short-read-long-genome-final-506.md` and
  `docs/research/verify_506_short_read_long_genome_final.py`; neither path
  exists at the tip;
* `git merge-tree --write-tree origin/optimal-noisy 8353be8` exits 0 with tree
  `4992f29384445526286521665cab44be1d907ff7` (clean);
* `git log origin/optimal-noisy..8353be8 | grep -c 'Merge pull request'`
  is `0` (the range has the two branch commits, both with good signatures,
  trust unknown).

**PASS.**

## 8. Repairs and corrections (summary)

1. **Length line.** In the holdout verifier call, `|g| <= n2 + L + 1`; the
   truth satisfies it because `B <= (n2 L)^{1/4} <= n2 + L + 1` when `B > L`
   and trivially when `B = L`. Add it to the proof of Theorem 2.5.
2. **Range.** Theorem 2.5 is stated for all `L >= 2`; its constant
   inequalities are checked only for `L < 400`. Restrict it, or mark it
   conditional for `L >= 400`.
3. **Combined family.** The `2^4096` domination is arithmetic; the selector
   composition is not rebuilt, and the note says so. Keep "X6' closed for
   `L < 400`" as the `F*` statement on `R4`, and the `R0`-`R4` family as an
   interface observation with the shared-verifier lemma.
4. **Verifier.** The audited script does not assert the exact bit lengths of
   Proposition 3.2; my verifier does.

## Ledger

* **Question.** Independent audit of `short-read-long-genome-final-506.md`
  and its verifier at `8353be8`: whether the holdout repair (train on
  `floor(n/2)`, certify on `ceil(n/2)`, conditional independence) is valid and
  doubling `C0` restores every inequality; whether `C0*` recomputes exactly,
  is attained at `L = 399`, and satisfies `C0* < 2^2599 < 2^4096`; whether
  the work constant is bounded on `L < 400`; whether `F*` is (P-complete) on
  `R4` and (P-sound) for every truth at every `L < 400` with `n >= C0* N*`
  independent of `B, delta, h`; whether one constant `2^4096` covers `R0`-`R4`
  and `X6'` is closed for `L < 400`; what `R4` needs at `L >= 400`; the
  verifier; and merge safety.
* **Result.** The holdout repair is valid: conditional on the training block
  the holdout is iid, the candidate list is training-measurable, and
  `C0' = 2 C0` restores each displayed inequality because `n2 >= n/2`. Exact
  recomputation gives `C0* = 2 C0(399)`, `C0(399)` of 2598 bits, `C0*` of 2599
  bits, `2^2598 <= C0* < 2^2599 < 2^4096`; the work constant is bounded on
  the finite range (all `L`-only factors maximal at `L = 399`) but diverges as
  `L -> infinity`. Hence `F*` is promise-certified on `R4` at every
  `L < 400` with the absolute numeral `C0*`, and `2^4096` dominates the
  soundness constants of the short-read branch and `F*` (with `2^4140` for
  completeness). The only repairs are a missing verifier length line, the
  stated all-`L` range versus the checked `L < 400`, and the fact that the
  combined selector is not rebuilt. `R4` at `L >= 400` is open: `#553` (P17)
  covers it for the dense/complete side, its (P-sound) is open.
* **Epistemic class.** Independent audit: re-derived proofs, exact finite
  arithmetic, source-scope reconciliation. No new estimator, no Lean, no
  general lower bound, no milestone completion.
* **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; oriented
  uniform-start common-length reads; `N*` with a comparator that knows `B`
  but not `h`; Definition P/V of composition3; the audited context notes at
  `dd03972`.
* **Evidence.** The audited note and verifier at `8353be8` (audited verifier
  run: passes in about 0.4 s); context notes and audits at `dd03972`; the
  re-derivations in Secs. 2-5; `verify_506_short_read_long_genome_final_audit.py`
  (109573 exact checks); the merge-tree and log checks of Sec. 7.
* **Failed approaches.** Applying the coordinate certificate to the same
  reads that selected the candidate list (the parent gap; repaired by the
  holdout). Forgetting that the verifier's length guard sees the holdout
  count `n2`, not `n`. Reading `C0*` as an `L`-uniform constant for all `L`
  because the range `L < 400` is finite. Treating the `R0`-`R4` family
  arithmetic as a rebuilt selector. Treating the dense branch's
  (P-complete) as (P-sound).
* **Recommended next packet.** (i) An `L`-uniform `R4` (P-sound) argument or
  verifier, or a lower bound against one; the obstruction is the `D = 4^L`
  window space and the `(28/31)^{2L}` separation decay. (ii) Rebuild the
  composition with one common verifier and the `F*` branch scheduled, if a
  fixed-`L` intermediate is wanted; the scope lock currently excludes
  fixed-`L` extensions. (iii) Apply the same holdout/uniform treatment to
  `X7'`-`X10'`.
* **Branch and commit.** `research/506-s49-r4faudit-20261211`, based on
  `origin/optimal-noisy` at `dd03972`; this note and its verifier are
  committed on it (signed).
