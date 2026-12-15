# Independent re-audit of the repairs to the full-read `R2_open` note (#506 milestone 2, gap-map leaf `O2`, exactly `epsilon = 1/20`)

Status: **research re-audit note.** Session 50, 2026-12-15, branch
`research/506-s50-r2fullreaudit-20261215`, based on
`origin/research/506-s50-r2fullaudit-20261215` at `bf59333c` with
`origin/optimal-noisy` merged in (`f53a25d4` at the start; re-merged at
`0a47ebd7` after it advanced during the work).
Re-audited: the repairs `R1`-`R10` of
[r2-full-audit-506.md](r2-full-audit-506.md) as applied to
[r2-full-506.md](r2-full-506.md) and to the `O2` entry of
[m2-gap-map-506.md](m2-gap-map-506.md). Exactly `epsilon = 1/20`
symmetric substitution throughout; no other noise rate is considered. No
Lean, no manuscript change, no milestone completion. **`(SUP')` on
`R2_open`, `(PSOUND)`, `X8'`, `O2` and milestone 2 remain open.** I wrote
neither the audited note nor its audit.

Every finite fact below is recomputed by my own exact checker,
[verify_506_r2_full_reaudit.py](verify_506_r2_full_reaudit.py) (standard
library only; exact integers and `Fraction`s; every logarithm a rigorous
scaled-integer bracket with directed rounding; no floating point in any
decision; no randomness in any decision -- the `L = 1000` word is the
fixed-seed deterministic word of the audited note). The checker does not
import or call `verify_506_r2_full.py` or `verify_506_r2_full_audit.py`;
the only thing taken from the audited note is the instance itself (the
pair `S`, `T` and the seed word at `L = 1000`), which is the object under
re-audit, not evidence. The analytical steps are re-proved from the
definitions in my own words. Agreement between workers does not promote
a claim to a stronger epistemic class.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in
`B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1`, including preprocessing and output).

## 0. Verdicts

### 0.1 Per repair

| # | Repair (audit Sec. 6) | Verdict | Re-derived in |
|---|---|---|---|
| R1 | `TV <= 1-A^n` and `(u-1) ln 2` replaced by the affinity coarse-graining and `Lambda_u` | **PASS** -- the corrected inequality is proved; the withdrawn form is false for arbitrary laws (exact Bernoulli pair) and undecided for the genome pair | Sec. 1 |
| R2 | Frontier `636/954/1272` replaced by `190/333/485` | **PASS** -- `189U < Lambda_3 < 190U`, `332U < Lambda_4 < 333U`, `484U < Lambda_5 < 485U` with rigorous brackets | Sec. 1.4 |
| R3 | "improving/larger" comparison replaced by the correct `n`-vs-`m` scoping (note and gap map) | **PASS** -- the two frontiers count different quantities for different interface classes; numerically `345 > 190`, `402 > 333`, `431 < 485` | Sec. 1.5, 3 |
| R4 | Optimal-test bound `5.85 x 10^5` replaced by the sufficient `880000` | **PASS** -- `880000 TV^2/2 > 3 ln 2` exactly | Sec. 2.2 |
| R5 | `3.79 x 10^11` -> `>= 1.1 x 10^11`; `6.49 x 10^5` -> `> 1.28 x 10^5`; `2.26 x 10^7` -> `>= 6.7 x 10^6`; Corollary 3.3 numerator `Lambda_u` | **PASS** -- from my independent `KL` brackets: `1.13143 x 10^11`, ratio `1.28572 x 10^5`, forced constant `6.750026 x 10^6` | Sec. 2 |
| R6 | "grows without bound / fails uniformly in `L`" downgraded to a scaling estimate | **PASS** -- no proved-uniformity claim remains in the note, Sec. 5, Sec. 7 or the gap map | Sec. 2.3 |
| R7 | Sec. 7: the scaling moved out of "Proved here" | **PASS** -- listed as an estimate | Sec. 2.3 |
| R8 | Ledger "96 exact checks" -> "101 exact checks" | **PASS** -- the note says 101, and the note's verifier prints `all 101 exact checks passed` | Sec. 3 |
| R9 | Garbled common-window sentence in the proof of Theorem 2.1 item 1 rewritten | **PASS** -- the repaired sentence is coherent and the statement (1197 common, three plus/three minus) is true by my recomputation | Sec. 3 |
| R10 | Sup-norm ball radius labelled standard but not proved in the note | **PASS** -- the note now says so and claims no refutation from it | Sec. 3 |

### 0.2 Per packet item

| Item | Verdict |
|---|---|
| (a) R1 and the corrected necessary condition, frontier, Bernoulli counterexample | **PASS** (Sec. 1) |
| (b) The corrected derived constants and the relabelling to an estimate | **PASS** (Sec. 2) |
| (c) Repair completeness and the `345/402/431` comparison | **PASS**, with one recorded residual (the author's verifier still prints pre-repair values; Sec. 3) |
| (d) `O2` stays `OPEN`, no leaf changes status, gap-map verifier `OK` | **PASS** (Sec. 4) |

## 1. (a) R1 and the corrected necessary condition

### 1.1 The objects

Fix `L >= 2`, a truth word `S` of length `h`, and the one-read law
`q_S(y) = (1/h) sum_{x in Z_h} prod_i K(S_{x+i}, y_i)` of a noisy uniform-start
oriented read (`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`); `q_S^{tensor n}`
is the law of `n` iid reads. For two laws `p`, `q` on the same finite set,

```
A(p,q) = sum_y sqrt(p(y) q(y)),      D_B(p,q) = -ln A(p,q).
```

`A` is the Bhattacharyya coefficient and `D_B` the Bhattacharyya divergence
(`-ln` of the coefficient). It is not the Hellinger-type distance
`sqrt(1-A)`, and it is not the Chernoff information `C` (which is
`max_{t in [0,1]} -ln sum_y p^t q^{1-t} >= D_B`). For `n` iid pairs the
affinity multiplies exactly: `A(q_S^{tensor n}, q_g^{tensor n}) = A(q_S,q_g)^n
= e^{-n D_B(q_S,q_g)}`.

Write `eps = 2^-u` and

```
Lambda_u = -ln(2 sqrt(eps(1-eps))) = (u-1) ln 2 - (1/2) ln(2^u - 1)
         = (1/2) ln(2^{2u-2}/(2^u-1)).
```

### 1.2 The theorem, re-proved

**Theorem (corrected necessary condition).** Let `q = (H_q, N_q, out_q)` be a
promise-certified branch (Definition P of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2) with
constants `C_0 >= 1`, `c_q`. Let `g in H_q`, `S in C_506` with `|S| <= B`,
`S` not a rotation of `g`, `u >= 3`, and let `n` be an integer with
`n >= N_q(B,L,u)` and `n >= C_0 N*(B,L,2^-u)` (and `B >= |g|`, which
completeness at `g` needs). Then

```
TV(q_S^{tensor n}, q_g^{tensor n}) >= 1 - 2^{1-u},
n D_B(q_S, q_g) >= Lambda_u,
n TV(q_S, q_g) / (1 - TV(q_S, q_g)) >= Lambda_u.
```

*Proof (mine).* Let `E` be the event, on the branch's output, that it returns
a verified pair `(g', C)` with `g'` a rotation of `g`. The output is obtained
from the read tuple by a Markov kernel `W`: fix the branch's program and
its coin sequence, then the whole adaptive transcript (which reads are
queried, in which order) is a function of the reads seen so far, and the
final output is a function of the full read tuple and the coins; averaging
over the coins gives `W`. Adaptivity and randomness are therefore already
inside `W` and need no separate argument.

By `(P-complete)` at `g` (with `B`, `u`, `n`), `a := Pr_g[E] >= 1-eps`. By
`(P-sound)` at `S`: if `E` occurs then the verified word `g'` is a rotation
of `g`, hence not a rotation of `S` (rotations are an equivalence class),
so `E` is contained in the event whose probability `(P-sound)` bounds;
`b := Pr_S[E] <= eps`.

Since `E` is a function of the output, `|a-b| <= TV(W q_g^n, W q_S^n) <=
TV(q_g^n, q_S^n)` by data processing of total variation; hence
`TV >= a-b >= 1-2eps = 1-2^{1-u}`.

For the affinity, use that a channel cannot decrease it: for any kernel `W`,
`A(Wp,Wq) = sum_z sqrt(sum_x W(z|x)p(x) sum_{x'} W(z|x')q(x')) >=
sum_z sum_x sqrt(W(z|x)^2 p(x) q(x)) = sum_x sqrt(p(x)q(x)) = A(p,q)` by
Cauchy-Schwarz on each output symbol. So

```
e^{-n D_B} = A(q_g,q_S)^n <= A(Wq_g^n, Wq_S^n) <= A(binary laws of E)
           = sqrt(a b) + sqrt((1-a)(1-b)).
```

On `a in [1-eps,1]`, `b in [0,eps]`: write the right side as the scalar
product of the unit vectors `(sqrt a, sqrt(1-a))` and
`(sqrt b, sqrt(1-b))`, with arguments `theta_a = arcsin sqrt(1-a)` and
`theta_b = arccos sqrt b`. Then `theta_a <= arcsin sqrt(eps)`,
`theta_b >= arccos sqrt(eps)`, so `theta_b - theta_a >=
arccos sqrt(eps) - arcsin sqrt(eps) = pi/2 - 2 arcsin sqrt(eps)`; the cosine
is decreasing on `[0,pi]`, and `cos(pi/2 - 2 arcsin sqrt(eps)) =
sin(2 arcsin sqrt(eps)) = 2 sqrt(eps(1-eps))`. This gives
`e^{-n D_B} <= 2 sqrt(eps(1-eps))`, i.e. `n D_B >= Lambda_u`.

Finally `A >= 1-TV` (as `min(p,q) <= sqrt(pq)` summed), so `D_B <= -ln(1-TV)`,
and `-ln(1-t) <= t/(1-t)` for `0 <= t < 1`; together `n TV/(1-TV) >=
n (-ln(1-TV)) >= n D_B >= Lambda_u`. `[]`

The proof uses only the two error clauses and the fact that the branch is a
channel from reads to output. Nothing about the verifier's acceptance region,
the read length, the genome structure or the runtime is used, so it holds
for every branch, full-read or not, and for every `u >= 3` (`eps <= 1/8`).

### 1.3 The cap is best possible; the withdrawn form is false

The constant `Lambda_u` cannot be improved from the two error bounds alone.
Take the Bernoulli pair `P = (1-eps, eps)`, `Q = (eps, 1-eps)`, `n = 1`, and
the identity test `E = {the observed symbol is 1}` (truth `g = Q`, other
truth `S = P`). Then `Pr_Q[E] = 1-eps` and `Pr_P[E] = eps` exactly, and

```
A(P,Q)^2 = (2 sqrt(eps(1-eps)))^2 = 4 eps (1-eps),
```

so `D_B = Lambda_u` exactly, with equality in the theorem. (This is why the
corrected condition is the exact content of the two error clauses.)

The withdrawn stronger form `n D_B >= (u-1) ln 2` is **false for arbitrary
laws**: at the same pair, `Lambda_u < (u-1) ln 2` because
`4 eps(1-eps) > 4 eps^2 = (2^{1-u})^2` for `eps < 1/2`. At `u = 3`,
`eps = 1/8`: `A = sqrt(7)/4`, `D_B = ln(4/sqrt 7) = 0.4133... < 2 ln 2 =
1.3862...`. For the **genome pair** it is not disproved and not proved: the
true `D_B(S,T)` is only bracketed, `TV^2/2 <= D_B <= -ln(1-TV)`, i.e.
`2.3714 x 10^-6 <= D_B <= 2.1802 x 10^-3`, and the needed read count
`(u-1) ln 2 / D_B` is correspondingly only bracketed between about `636` and
`5.8 x 10^5`; no branch at either end is constructed.

The reversed step itself is refuted exactly by `p = (1/2,1/2)`, `q = (1,0)`:
`TV = 1/2`, `A = 1/sqrt 2`, so `1-A = 0.2929... < 1/2 = TV`, i.e.
`TV > 1-A` (equivalently `(1-TV)^2 = 1/4 < 1/2 = A^2`).

### 1.4 The frontier at the pair

At the pair of Sec. 1.1, `TV = 49/22500` and `D_B <= U := -ln(1-TV) =
-ln(22451/22500) = 0.0021801525...`, so every branch with both clauses
satisfies `n >= Lambda_u/U`. My rigorous brackets (`ln` to 60 decimal
places, directed) give

```
189 U < Lambda_3 < 190 U        =>  n >= 190,
332 U < Lambda_4 < 333 U        =>  n >= 333,
484 U < Lambda_5 < 485 U        =>  n >= 485,
```

with `Lambda_3/U = 189.5919...`, `Lambda_4/U = 332.7365...`,
`Lambda_5/U = 484.1840...`. The old bracket arithmetic is itself correct
(`635 U < 2 ln 2 < 636 U`, `953 U < 3 ln 2 < 954 U`,
`1271 U < 4 ln 2 < 1272 U`) but was fed into the false inequality; the old
numbers are withdrawn.

The bound is not tight: it uses the upper bound `U` on `D_B`, while the true
`D_B` of the pair is unknown between the two brackets of Sec. 1.3.

### 1.5 Comparison with the `m`-full-read frontier

[r2-open-506.md](r2-open-506.md) Proposition 4.2: for a branch whose whole
interface is `m`-full-read (a sub-read part on each read, plus the full `L`
letters of at most `m` reads), if `m (49/22500) < 1 - 2^{1-u}` then the
branch is not promise-certified on a home class containing `S` or `T`. The
exact arithmetic is `344 TV < 3/4 <= 345 TV`, `401 TV < 7/8 <= 402 TV`,
`430 TV < 15/16 <= 431 TV`, so `m >= 345/402/431` at `u = 3/4/5`.

The corrected general bound counts **total reads `n`** for an **arbitrary
branch**; the `m`-frontier counts **fully-read reads `m`** for the
**`m`-full-read interface class** (the sub-read part free). Since `n >= m`
for such a branch, an `m`-full-read branch satisfies both statements; but
the general bound says nothing about `m`, and the `m`-frontier says nothing
about total `n`. Numerically: at `u = 3` and `u = 4` the `m`-frontier is
larger (`345 > 190`, `402 > 333`); at `u = 5` the general total-read bound
is larger (`485 > 431`). Neither dominates, and the two are not directly
comparable.

## 2. (b) R4, R5, R6, R7: the derived constants and the label

### 2.1 The exact-window `KL`, recomputed from the definition

The exact-window kind sees a read only through the counts
`(N_w)_{w in A_S}` of reads exactly equal to a window of the candidate `S`,
plus `h_g`. Its one-read laws `p`, `p'` under `S` and `T` live on the `h`
windows of `S` plus one "other" cell:

```
p_w = (1/h) sum_x K^{tensor L}(S_x, w) = (19/20)^L f_w / h,
f_w = sum_x 57^{-d(S_x, w)}          (and f'_w with T in place of S),
p_o = 1 - sum_{w in A_S} p_w,        p'_o = 1 - sum_{w in A_S} p'_w.
```

I compute each `f_w` by enumerating all window pairs at Hamming distance
`<= 24` exactly (a pair at distance `<= 24` shares one of 25 segments by
pigeonhole, so segment buckets are complete) and bounding the remaining
pairs by `h 57^{-25}`; the `KL` sum is accumulated with rigorous
`ln` brackets. Results:

* `L = 400`: `KL in (7.30, 7.31) x 10^-12` (about `7.3064717439 x 10^-12`);
* `L = 1000` (the fixed-seed word): `KL in (1.2587, 1.2588) x 10^-25`
  (about `1.2587250457 x 10^-25`).

These are the note's values. `D_B(p,p') <= KL(p||p')/2` by Jensen
(`A = E_p sqrt(p'/p) >= e^{-KL/2}`), so a separating exact-window test needs
`n >= 2 Lambda_u / KL`.

### 2.2 The constants

* **`880000` suffices for the unrestricted two-point test.** The
  likelihood-ratio test has each error at most the error sum
  `sum_y min(p^n, q^n) <= A^n = e^{-n D_B} <= e^{-n TV^2/2}` since
  `D_B >= H^2/2 >= TV^2/2`. Exact: `880000 TV^2/2 = 2.086795... > 3 ln 2
  = 2.079441...`.
* **`n_win >= 1.1 x 10^11` reads at `u = 3`.** `2 Lambda_3/KL_hi =
  1.13143 x 10^11` (so also `< 1.2 x 10^11`).
* **Suboptimality `> 1.28 x 10^5`.** `1.13143 x 10^11 / 880000 =
  1.28572 x 10^5`.
* **`L = 1000`: `max(c_q,C_0) >= 6.7 x 10^6`.** With
  `N_ub = 4 B^4 (B+u) = 4 * 3000^4 * 3003 = 9.72972 x 10^17` and
  `B = h = 3000`, `2 Lambda_3/(KL_hi N_ub) = 6.750026 x 10^6 > 6.7 x 10^6`.
* **`L = 400` gives no constraint**: the same ratio is `1.1339 x 10^-5`.

The `1.1 x 10^11` and `6.7 x 10^6` constants are close to their thresholds
(the ratio `1.28572 x 10^5` is within 0.5% of `1.28 x 10^5`), but the `KL`
brackets are tight to many digits, so the inequalities are not borderline in
a bracket-width sense.

### 2.3 The relabelling to an estimate

The scaling `n_win ~ (20/19)^L L` and the crossing `2^4149` at `L` of order
`6 x 10^4` are heuristics calibrated at the two exact instances. The note
now says so in Remark 4.2 ("an order-of-magnitude estimate calibrated at the
two exact instances, not verified at that `L`"), in the following paragraph
("Whether the required constant grows without bound in `L` ... is not proved
here"), in the Sec. 5 bullet ("an estimate, not a proof for general `L`"),
in Sec. 7 ("Remark 4.2's `L`-scaling is an **estimate**, not proved here")
and in the ledger ("growth in `L` ... is an estimate, not proved"); the gap
map says "is an estimate, not proved for general `L`". The proved content is
the `L = 1000` bound alone. The earlier assertion that the construction
"fails uniformly in `L`" no longer occurs as a claim.

## 3. (c) R3, R8, R9, R10: repair completeness

**The withdrawn numbers.** `636`, `954`, `1272` occur in the note, the
audit and the gap map only in repair documentation: the audit's verdict
table, its Sec. 1.2 (explaining the reversed step), its Sec. 3.2 and its
Sec. 6 repair ledger, plus the note's own withdrawal remarks. The note and
the gap-map `O2` entry contain none of them, and both state
`190/333/485`, `Lambda_u` and the estimate label. My checker verifies
mechanically that every line of the audit that contains one of the old
numbers also contains a repair marker (`FAIL`, `pre-repair`, `replaced`,
`invalid`, ...), and that the note and the `O2` entry are free of them.
The only executable use left is the author's companion verifier
(residual below).

**The withdrawn form.** `(u-1) ln 2` survives only in withdrawal remarks:
the note's status line and its remark after Theorem 3.1, the audit's
documentation, and the gap map's "the originally claimed `(u-1) ln 2` form
used a false `TV <= 1-A^n` step and is withdrawn". No live derivation uses
it.

**The comparison.** The note, the audit Sec. 4 and the gap map all state the
`345/402/431` numbers as counts of fully-read reads for the `m`-full-read
interface class and the `190/333/485` numbers as total reads for arbitrary
branches, and record that neither is directly comparable to the other
(Sec. 1.5).

**Residual (recorded, not repaired here).** The author's companion verifier
[verify_506_r2_full.py](verify_506_r2_full.py) still contains the withdrawn
formula in Block A (the `636/954/1272` arithmetic) and the pre-repair
numerator in Block D, and prints pre-repair values. The note's Sec. 6
discloses both, and the audit used that verifier only for its check count.
I did not change it: it is an artifact of the audited note, the audit's R8
records its count (101), and editing it would make that record stale while
the withdrawn values are already not used as evidence anywhere. Removing the
arithmetic from the code as well (replacing 12 checks so the count stays
101, and updating the note's Sec. 6 wording) is a separate small packet.

## 4. (d) `O2` and the gap map

* `python3 docs/research/verify_506_m2_gap_map.py` prints
  `OK: 736 gap-map checks passed` on this merged tree.
* The `O2` entry `E13` (`X8'` middle-band branch `R2`) is labelled `OPEN`
  in the tree and in the entry; my checker checks both.
* `git diff origin/optimal-noisy -- docs/research/m2-gap-map-506.md`
  touches only the `O2` progress prose added by the audited branch: no
  `ENTRY`, `LABEL` or tree line changes, so no leaf changes status. My own
  branch adds no gap-map change.
* `python3 scripts/check-research-docs.py` passes.

## 5. Residuals and what they mean

1. The author's verifier still prints the withdrawn frontier and
   pre-repair `n_win` values (Sec. 3); disclosed, not evidence.
2. The finite brackets behind Corollary 3.2 are checked in the audit's
   checker rather than the note's own; my checker now checks them
   independently as well, so in-tree evidence exists.
3. The true `D_B` of the pair is unknown; `190/333/485` is necessary, not
   tight.
4. Uniform growth in `L` remains an estimate, not a theorem.
5. `O2` is unchanged and open: no certificate, no kind refutation at the
   promise scale, no milestone claim.

## 6. Finite checker

[verify_506_r2_full_reaudit.py](verify_506_r2_full_reaudit.py) runs 113
exact checks in about 7 seconds with about 33 MB peak memory, standard
library only, no floating point in any decision:

* **ln machinery**: fixed-point `atanh` series with directed rounding and an
  exact geometric tail bound; `ln 2` and the frontier brackets.
* **Block A**: the pair at `L = 400` (1200 distinct windows each, 1197
  common, three plus/three minus gaps of one, the six `(letter) v (letter)`
  windows and connector pairs, the six entries of `R`, `||R||_1 = 392/75`,
  `rank R = 2`, `TV = 49/22500`, `max |R| = 196/225`,
  `max_y |q_S-q_T| = 9.882964 x 10^-13` rounded to `9.8830 x 10^-13`), and
  the window identity `q_S - q_T = (1/h) R (x) P_v` at nine sampled reads
  `y` by exact integer arithmetic in units of `57^-L`.
* **Block B**: `U = -ln(1-TV)` and `Lambda_u` brackets, the frontier
  brackets, the old (misapplied) bracket arithmetic, the exact Bernoulli
  counterexample (`A^2 = 4 eps(1-eps) > 4 eps^2`), the counterexample to
  `TV <= 1-A`, and the `m`-full-read arithmetic.
* **Block C**: a small-instance (`L = 6`) self-test of the method (segment
  completeness, the tail bound `F <= 57^D f <= F+h/57`, and the `f`-formula
  against the read-law definition), the exact-window `KL` brackets at
  `L = 400` and `L = 1000` (close-pair enumeration with an exact tail
  interval), membership checks at both lengths (primitive, every
  `(L-1)`-mer once, `6L <= 5h`, `h < K`, an explicit distance-2 pair), the
  `880000` bound, and the corrected constants.
* **Block D**: repair completeness in the note, the audit and the gap map,
  and the `O2`/`E13` labels.

## 7. What is proved, finite, and open

**Proved analytically here.** The corrected necessary condition (Theorem
of Sec. 1.2) for every branch, including randomized adaptive ones; the
optimality of the cap `Lambda_u` from the two error bounds (Bernoulli
pair); the exact counterexample to `TV <= 1-A`; the frontier `190/333/485`
given the exact brackets; the comparison statement.

**Finite exact computations.** The pair structure at `L = 400`; the
window identity at sampled reads; the `KL` brackets at `L = 400` and
`L = 1000` (with an exact tail interval); the derived constants;
membership inputs at both lengths. These are evidence for the listed
instances only.

**Open.** `O2`, `X8'` on `R2_open`, `(SUP')`, `(PSOUND)`, milestone 2; the
exact `D_B` of the pair; a uniform-in-`L` refutation of the exact-window
kind; the positive certificate direction.

## Ledger

**Question.** Re-audit, from the definitions and with exact computation,
only the repairs `R1`-`R10` applied to the full-read `R2_open` note and the
`O2` gap-map entry: is the corrected necessary condition `n D_B >= Lambda_u`
true for every branch, is the frontier `190/333/485` correctly computed, are
the derived constants `>= 1.1 x 10^11`, `> 1.28 x 10^5`, `>= 6.7 x 10^6`
correct, is the `L`-uniformity claim properly downgraded, and is every use
of the withdrawn form or the old numbers repaired?

**Result.** All ten repairs PASS. The corrected condition is proved
(independently re-derived; it holds for randomized adaptive branches and is
attained by an exact Bernoulli pair, so `Lambda_u` is the best possible from
the two error bounds). The withdrawn `(u-1) ln 2` form is false for
arbitrary laws and undecided for the genome pair. The frontier is
`190/333/485` at `u = 3/4/5` with rigorous brackets. My independent
exact-window `KL` computation reproduces `7.3065 x 10^-12` (`L = 400`) and
`1.2587 x 10^-25` (`L = 1000`), giving `1.13143 x 10^11` reads, a
suboptimality ratio `1.28572 x 10^5` and a forced constant `6.750026 x 10^6`
at `L = 1000`. The comparison with `345/402/431` is correctly scoped:
`m`-full-read frontier larger at `u = 3, 4`, general total-read bound larger
at `u = 5`. `O2` stays `OPEN`; no leaf changes status; the gap-map verifier
prints `OK: 736 gap-map checks passed`.

**Epistemic class.** Re-audit: analytical re-derivation (proofs of the
corrected condition and of the counterexamples) plus exact finite
computation (my checker). The repaired statements are confirmed in the form
stated in the repaired note; no new research claim, no lower bound for
general algorithms, no certificate, no milestone completion is claimed.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the scope
lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
Definitions V/P of composition3 Sec. 3.2; `(Upoly)` at its audited scope for
the `L = 1000` forced constant; the pair `S`, `T` and the seed word are the
audited instances.

**Evidence.** [verify_506_r2_full_reaudit.py](verify_506_r2_full_reaudit.py),
113 exact checks, re-derived from the definitions and not using either
existing verifier; the re-run of the gap-map verifier (736 checks) and of
`scripts/check-research-docs.py`; the proofs in Sec. 1.

**Failed approaches.** (i) Re-deriving the withdrawn `(u-1) ln 2` form: it
is not implied by the two error bounds (exact Bernoulli pair), and the
`TV <= 1-A^n` step is reversed. (ii) Proving a frontier above 190 at
`u = 3`: it needs a lower bound on the pair's `D_B` better than `TV^2/2`,
which is not available. (iii) A uniform-in-`L` kind refutation from the two
instances: needs a general-`L` `KL` upper bound; remains an estimate.

**Recommended next packet.** Either (a) fix the author's verifier's
pre-repair blocks (Sec. 3 residual) so the tree carries no executable use of
the withdrawn form; or (b) a lower bound on `D_B(S,T)` sharper than
`TV^2/2` to improve the frontier; or (c) the positive `(SUP')`/`(PSOUND)`
direction on `R2_open`.

**Branch and commit.** `research/506-s50-r2fullreaudit-20261215`, based on
`origin/research/506-s50-r2fullaudit-20261215` at `bf59333c` with
`origin/optimal-noisy` merged (`f53a25d4`, then `0a47ebd7`); see git log
for the tip commit.
