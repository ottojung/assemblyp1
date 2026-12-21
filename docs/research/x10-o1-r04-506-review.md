# Independent audit of `x10-o1-r04-506.md`: the `r0 = 4` analogue with four or more markers (#506, milestone 2, leaf O1, gap-map entry E10)

Status: **independent audit; PASS with repairs R-O1R4-1-R-O1R4-4, applied on
this audit branch to [x10-o1-r04-506.md](x10-o1-r04-506.md); no Lean; no
manuscript change.** Session 50, 2026-12-21, audit branch
`research/506-s50-o1r04audit-20261221`, based on the target branch
`origin/research/506-s50-o1r04-20261221` at `64c3496d` with
`origin/optimal-noisy` at `ab64b15a` merged first. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate. Milestone 2 is
**not** claimed, no general lower bound is proved, and leaf O1 stays
**OPEN** on `Res400` (ENTRY E10 stays `LABEL: OPEN`).

Target note: [x10-o1-r04-506.md](x10-o1-r04-506.md) and its exact verifier
[verify_506_x10_o1_r04.py](verify_506_x10_o1_r04.py).

Audit verifier (written from scratch, no packet code reused):
[verify_506_x10_o1_r04_audit.py](verify_506_x10_o1_r04_audit.py) (`5982`
exact checks with a pinned total, about `8`-`21` s under the current machine
load and `19` MB peak RSS, standard library only, exact integers and
`Fraction`s, no floating point in any decision, every block failure fatal;
block `[F]` mutates temporary copies of the packet verifier).

Inputs consulted on `origin/optimal-noisy` (tip `ab64b15a`), each import
checked against its source in repaired form: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(scope lock); the O1 and E10 entries of [m2-gap-map-506.md](m2-gap-map-506.md)
with every `AUDIT-STATUS`;
[x10-o1-span3-506.md](x10-o1-span3-506.md) with
[x10-o1-span3-506-review.md](x10-o1-span3-506-review.md) (R-O1SP-1..3);
[x10-o1-band-506.md](x10-o1-band-506.md) with
[x10-o1-band-506-review.md](x10-o1-band-506-review.md) (R-O1B-1..7);
[x10-o1-tb2-506.md](x10-o1-tb2-506.md) with
[x10-o1-tb2-506-review.md](x10-o1-tb2-506-review.md) (R-O1TB2-1..5);
[x10-o1-pair-506.md](x10-o1-pair-506.md) with
[x10-o1-pair-506-review.md](x10-o1-pair-506-review.md) (R-O1P-1..3);
[x10-o1-rig2-506.md](x10-o1-rig2-506.md) with
[x10-o1-rig2-506-review.md](x10-o1-rig2-506-review.md) (R-O1R2-1..3);
[x10-o1-d0-506.md](x10-o1-d0-506.md) with
[x10-o1-d0-506-review.md](x10-o1-d0-506-review.md) (R-O1D-1..3);
[x10-o1-jp-506.md](x10-o1-jp-506.md) with
[x10-o1-jp-506-review.md](x10-o1-jp-506-review.md) (R-O1JP-1..7);
[x10-o1-rig-506.md](x10-o1-rig-506.md) with
[x10-o1-rig-506-review.md](x10-o1-rig-506-review.md) (R-O1R-1..6);
[x10-o1-lens-506.md](x10-o1-lens-506.md) with
[x10-o1-lens-506-review.md](x10-o1-lens-506-review.md) (R-O1L-1..7);
[x7-q3-506.md](x7-q3-506.md) with [x7-q3-audit-506.md](x7-q3-audit-506.md)
(R1-R5); and the notes the target actually imports from,
[x10-o1-share-506.md](x10-o1-share-506.md) (R-S1..8),
[x7-o1-r0-506.md](x7-o1-r0-506.md) (R-r0-1..6),
[x10-o1-l5-506.md](x10-o1-l5-506.md) (R-L5-1..4) and
[x7-o1-tb-506.md](x7-o1-tb-506.md) (R-TB1..7). Only repaired forms are used
below.

## 0. Verdicts

| # | Packet item | Audit verdict |
|---|---|---|
| 1 | The `r0 = 4` statement: exact range, side conditions, proof line by line, or the exact counterexample; every constant | **PASS with repairs** R-O1R4-1 (the `r0 = 4` motivation is narrowed to `L = 400`), R-O1R4-2 (verdict row 4: `no r0 <= L` removed, `not in TB` qualified), R-O1R4-4 (empty-`Y` case in the rotation proof). `FS(4)` is exact and stays **OPEN**; Theorem 3.1's certificate and every constant are re-derived |
| 2 | The exact optimal full-window joint weight, exactness on small instances | **PASS**: Theorems 4.1-4.2 are re-derived and checked exactly at `L = 2` by direct read-law enumeration on two truths; the inverse identity and the quadratic form are exact |
| 3 | Every exact computation: rerun the verifier, recompute a meaningful part with own code | **PASS**: the packet verifier reruns green at `3183` pinned checks; every computed claim (`[A]`-`[E]`) is reproduced independently; two coverage caveats recorded (Sec. 3) |
| 4 | Imports at their audited scope, repaired form; no removed claim reintroduced | **PASS**: each imported statement is checked against its source; `r0 <= L-1` appears only as **OPEN**; `TB = PB1 \ A3*`, `r0 in [4,L]` (triple-balanced only) and the span-based `Var_P` are kept |
| 5 | Failed approaches recorded, not used | **PASS**: the four records in the Ledger are consistent with the proofs, and none is used |
| 6 | Scope: O1 OPEN on `Res400`, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`, no new axiom/sorry/admit | **PASS**: ENTRY E10 stays `LABEL: OPEN`; no `axiom`, `sorry` or `admit` in the note or either verifier; only `epsilon = 1/20` |
| 7 | The verifier: counts pinned, block failures fatal, exact parsing, non-vacuous, >= 10 further mutations including statement-level | **PASS**: pinned total `3183` asserted, `check` raises, decisions are exact `==` on integers/`Fraction`s/tuples, and my independent verifier reproduces every datum; `14` further mutations, `14` caught (Sec. 7) |
| 8 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS**: every number, constant and open label of the appended O1 paragraph matches the note; it is labelled "not independently audited"; no label is upgraded; an `AUDIT-STATUS` is appended |

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R4-1-R-O1R4-4 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.

## 1. The `r0 = 4` statement (item 1) -- PASS with repairs

**The statement.** Definition 1.1 (`span A = max A - min A = L-1`, equivalently
`q = L - span A = 1`) is the right full-span notion, and Definition 1.2
(`FS(4)`: every `S in PB1` with `r0 = 4` has a separating `4`-set of span
`L-1`) is exactly the `r0 = 4` analogue of the refuted `r0 = 3` conjecture. The
range is correct: `r0 <= L` and `r0 >= 3` for `PB1` (x7-o1-tb Corollary 4.3,
R-TB1), and `r0 in [4,L]` only for triple-balanced truths (x10-o1-pair
Corollary 4.2, R-O1P-1). The note never uses `r0 <= L-1`; the removed
nonnegativity argument of R-O1P-1 is not retried. Remark 1.3 (`r0 = L` is
trivial: the full window is the only `L`-set and has span `L-1`) is correct.
`FS(4)` is stated as **OPEN**, not proved, and is not confused with `r0 = 4`
for every triple-balanced truth (Conjecture 5.1 of x7-o1-r0).

**Theorem 2.1 (proved here).** Every step is correct: (2.1)-(2.2) are the
exact group-algebra identities `f_X(t) f_X(t^{-1}) = sum_s M_s(X) t^s` and
`f_X(t) f_X(u) f_X((tu)^{-1}) = sum_{a,b} T_{0,a,b}(X) t^a u^b`; equal
normalized degree-`2,3` marginals give `|X| = |Y|` (sum over one coordinate)
and then `M_s(X) = M_s(Y)`, `T_{0,a,b}(X) = T_{0,a,b}(Y)` (the repeated-index
`T_{0,a,b}` are degree-`2` data, so degree-`3` equality on distinct triples
suffices); at `zeta` a primitive `p`-th root this yields
`|F_X(j)| = |F_Y(j)|` and `F_X(j) F_X(k) F_X(-j-k) = F_Y(j) F_Y(k) F_Y(-j-k)`.
The zero case (prime `p`, `0/1` polynomial of degree `< p`) correctly forces
`Y = Z_p` and then `X = Z_p`; the character step
`theta(j) = F_X(j)/F_Y(j)`, `theta(0) = 1`, `theta(j+k) = theta(j) theta(k)`,
`theta(j) = omega^j`, `omega^p = 1` is exact; `f_X = t^c f_Y` with
`omega = zeta^c`, and comparing `0/1` coefficients in `Z[t]/(t^p-1)` gives
`X = Y + c`. The only gap is the empty word: if `Y` is the zero subset, the
polynomial is `0`, not the cyclotomic polynomial, and the argument as written
does not apply -- but then `X` is empty too and the claim is trivial. Repair
R-O1R4-4 separates that case. (The application only uses nonempty simple
cycles, so no downstream statement changes.)

**Finite evidence (Sec. 2.1).** My own grouping code reproduces every table
entry exactly: at `p in {7,11,13}`, `k = 3,4,5`, the `D_2` groups are
`5,5,3 / 15,30,42 / 22,55,99`, and each group is **exactly** one translation
orbit (I check the full set equality `group = orbit(member)` directly); at
`p = 6`, `k = 3` there are `4` groups and each is one orbit. The `D_2` multiset is exactly the data of all
degree-`3` marginals (including repeated offsets, which are degree-`2` data).
The zero case reproduces: `1 + t^2 + t^4 = 0 mod Phi_6 = t^2 - t + 1`,
`1 + t^2 + t^4 = 3` at `t = -1`, and no proper nonempty subset of `Z_5` has a
vanishing sum. The note's correction of the earlier `Y = {0,1,2} subset Z_5`
sentence is right: at prime `p` only the full set sums to zero.

**Corollary 2.2.** The gap criterion is exact: a set `A subset Z_p` has a
translate inside `[0,L-1]` iff its largest cyclic gap is `>= p-L+1` (I check
the equivalence exhaustively for every `p <= 9`, every `r` and every `L`, and
the argument is immediate in both directions). For `3`-sets the largest gap
is `>= p/3` and for `2`-sets `>= p/2`, so `L >= 2p/3+1` suffices; the exact
integer threshold is `L >= floor(2p/3)+1`, and the note's arithmetic at
`p = 401`, `L = 400` (`400 >= 268`) is right. The exhaustive `p = 7, L = 5`
check (`3` pair orbits, `5` triple orbits, all meeting the window) and the
missed triple orbit `{0,4,8}` at `p = 11`, `L = 6` both reproduce.

**Corollary 2.3.** Correct: Lemma 1.1 / Theorem 4.3(2) gives equal normalized
degree-`2,3` marginals of the equal-length petals, Corollary 2.2 gives the
rotation, a rotation is balanced at every offset set, and `r0 > L`
contradicts the audited `r0 <= L` for `PB1`. Verdict row 4 compressed this to
"not triple-balanced; hence no `r0 = 4` (indeed no `r0 <= L`) and not in
`TB`". The "indeed no `r0 <= L`" is wrong in that direction: a pair-balanced
truth that is *not* triple-balanced has a separating triple, so `r0 = 3 <= L`.
The `TB` conclusion is only known at `L = 400`, where `TB` is exactly the
triple-balanced part (R-TB1); at larger `L` a sub-threshold truth can be in
`TB`. Repair R-O1R4-2 narrows the row. The Ledger's Result (1) ("not
triple-balanced and has no `r0 = 4`") is correct as stated and is not
changed.

**Definition 1.2 motivation (repair R-O1R4-1).** The note wrote that
`r0 = 4` is the first degree at which a `TB` truth can separate because `TB`
truths are triple-balanced at `L = 400`. The qualifier is essential: at
larger `L` the triple threshold `560 Var_P L/C'` can exceed `1`, so `TB` may
contain sub-threshold `r0 = 3` truths (R-TB1). The sentence is narrowed to
`L = 400`.

**Theorem 3.1 (exact difference-level refutation).** I re-derived the whole
certificate independently (Sec. 3 below) and it is exact: `E` is a
circulation with `sum E = 0`, all marginals of order `1,2,3` vanish, every
full-span `4`-marginal vanishes, the short `(0,1,2,3)`/`0000` marginal is `2`,
the negative support of `E` is exactly the simple `31`-cycle `C`, `E >= 0`
off `C`, and `c_S = E + 15 C` is a nonnegative, balanced, connected
multigraph with total `465 = 15 * 31`. The theorem's conclusion is also
checked on an explicit Euler circuit `S` I construct with my own
Hierholzer implementation: its window multiset is `c_S`, it is
`3`-balanced against `C`, balanced at every full-span `4`-set, separates at
`(0,1,2,3)`/`0000`, and every separating `4`-set has span `<= 4 = L-2`.
The note correctly does not claim `S in C_506` or a singleton fibre. All
constants match: `L = 6`, `p = 31`, `h = 465`, `h/p = 15`, `64` windows of
`E`, `31` windows of `C`, nine short and six full-span `4`-sets.

## 2. The exact full-window joint weight (item 2) -- PASS

**Theorem 4.1.** The statement is exact: for product statistics
`Z_P(Y) = prod_t M(P_t, Y_t)`,
`E_{mu_H}[Z_P Z_{P'}] = sum_y mu_H(y) prod_t M(P_t,y_t) M(P'_t,y_t)`, i.e. the
`(P,P')` entry of `M^{tensor L} diag(mu_H) (M^{tensor L})^T`, and hence
`w^T M diag(mu_H) M^T w` for `Z_w = sum_P w_P Z_P`. The proof's conditioning
step is the jp Theorem 2.2 argument at `q = 1` and is correct; `M` is
symmetric, `K = M^{-1}`, the mean is `<mu_H, z>` and the covariance is
`diag(mu_H) - mu_H mu_H^T` in the coordinates `z = M w`.

I checked it exactly at `L = 2` on two different truths
(`H = (0,1,2,0)` and `H = (0,0,1,2,1)`), with `K` the substitution kernel and
`M` its inverse computed from scratch. The matrix `Sigma` is computed by
**direct enumeration of the noisy read law** (for each clean start `x`, all
`16` noisy windows `Y` with their exact probabilities), not from the
support-sum formula, and equals `M^{otimes 2} diag(mu) (M^{otimes 2})^T`
entrywise; it is symmetric; `K^{otimes 2} diag(mu)^{-1} K^{otimes 2}` is its
exact inverse; and `v^T Sigma v = sum_y mu(y) (M^{otimes 2} v)(y)^2` holds for
arbitrary rational tensors `v` (two of them). `mu` is a positive probability
law in both instances.

**Theorem 4.2.** The proof is correct: with `d = mu_S - mu_C` and
`z = M w`, `p F_w(S) - h F_w(C) = p h <d, z>` and
`E_{mu_S}[Z_w^2] = <mu_S, z^2>`, so the maximum of the ratio is the
weighted Cauchy-Schwarz value `p^2 h^2 sum_y d_y^2/mu_S(y)`, attained at
`z*_y = d_y/mu_S(y)` (equivalently `w = K^{tensor L} z*`). I re-checked the
attainment and the optimality on an independent abstract pair
(`mu = (2i+1)/256`, `mu_C` from a different formula): at `z*` the value is
exactly `chi^2`, and no tested `z` beats it.

**Remark 4.3 (repair R-O1R4-3).** The note wrote "Since
`Var(Z_w) <= E[Z_w^2]`, (4.2) is an upper bound for the best ratio
`N_w^2/Var_w`; it is not exact for the variance". Both clauses are wrong.
`Var <= E[Z^2]` gives `N^2/Var >= N^2/E[Z^2]`, so (4.2) is a **lower** bound
for the best variance ratio; and since `<d, 1> = 0`, subtracting the mean
from `z` leaves both the numerator and the variance unchanged, while the
maximizer `z*` has mean zero (`<mu_S, z*> = sum_y d_y = 0`), so (4.2) is in
fact the **exact** best ratio `N_w^2/Var_w` over the full family. I check
`N^2 <= chi^2 Var(z)` for several `z` (including `z*`, where equality holds)
and `mean(z*) = 0`. The genuinely open part is the restriction to product
weights, as the note says. The note also says the maximizer is "not generally
a product weight"; I check this exactly on a concrete instance
(`S = (0,0,1)`, `C = (0,1,1)`, `L = 2`): the `4 x 4` array of `w = K^{otimes 2} z*`
has `25` of its `36` `2 x 2` minors nonzero, so it is not a product weight.

## 3. Every exact computation (item 3) -- PASS

`python3 docs/research/verify_506_x10_o1_r04.py` prints
`3183 checks passed (pinned total 3183)` and `OK` (about `0.7`-`1.9` s here
under load, `16` MB peak RSS).

My independent verifier recomputes, from scratch and with no packet code:

* `[A]` the `D_2` groups and their counts at `p = 7,11,13`, `k = 3,4,5` and at
  `p = 6`, `k = 3`, each group exactly one translation orbit; the `Phi_6`
  zero and `f_Y(-1) = 3`; the absence of a vanishing proper subset at `p = 5`;
* `[B]` the gap criterion (exhaustive equivalence for `p <= 9`), the
  `p = 7, L = 5` orbit counts and coverage, the missed `{0,4,8}` orbit at
  `p = 11, L = 6`, and the `p = 401, L = 400` arithmetic;
* `[C]` `401` prime, `p >= L`, `p <= 3(L-1)/2`, `4 in [3,L]`;
* `[D]` every entry of `E` and every window of `C` (pinned in my own table),
  the circulation, the zero marginals, the full-span vanishing, the short
  separation, the sign support, and the explicit Euler circuit `S`;
* `[E]` the kernels `K`, `M`, `M K = I`, the direct read-law second moment,
  the inverse identity, the quadratic form, the Cauchy-Schwarz value and the
  variance form (two truths for the moments).

Every number agrees. Two coverage caveats (not failures): the packet's last
`[E]` check `p^2 h^2 ratio exact` restates `num == chi^2 * den`, already
checked as "Cauchy-Schwarz attained", so it pins the scaling but not an
independent fact; and `--count` prints the count before the pinned-total
assertion, so that flag bypasses the pin (the default run does not). The
runtime in the gap map ("about `0.3` s") is machine-dependent; I measure
`0.7`-`1.9` s on this loaded machine.

## 4. Imports (item 4) -- PASS

Each import is used at its audited scope and in its repaired form:

* `r0` range: `r0 <= L` from [x7-o1-tb-506.md](x7-o1-tb-506.md) Corollary 4.3
  (R-TB1); `r0 in [4,L]` for triple-balanced truths and `3 <= r0` in general
  from [x10-o1-pair-506.md](x10-o1-pair-506.md) Corollary 4.2 (R-O1P-1). The
  note states the triple-balanced qualifier everywhere `r0 >= 4` is used.
* Two-petal reduction: [x10-o1-share-506.md](x10-o1-share-506.md) Theorem
  4.3(2) (R-S1..8), [x7-o1-r0-506.md](x7-o1-r0-506.md) Theorem 3.5(1)-(3)
  (R-r0-1..6, with the `m2` factor in (4), the singleton sentence only for
  `m = 1` or `m2 = 1`, and the one-shared-vertex condition), and
  [x10-o1-l5-506.md](x10-o1-l5-506.md) Lemma 1.1 (R-L5-1..4, no
  edge-disjointness needed). Corollary 2.3 uses only the balance algebra.
* Shared-one exclusion: Conjecture 5.1 of [x10-o1-share-506.md](x10-o1-share-506.md)
  stays a **CONJECTURE**; the note says it is proved at `L = 3,4`, which is
  [x10-o1-l5-506.md](x10-o1-l5-506.md) Theorem 2.1 (R-L5-1).
* Length rigidity: [x10-o1-rig-506.md](x10-o1-rig-506.md) Theorems 2.1-2.2
  (R-O1R-1..6); the general `L >= 5` case stays Conjecture 2.3.
* Centered kernel [x10-o1-tb2-506.md](x10-o1-tb2-506.md) Lemma 2.1
  (R-O1TB2-1..5): `mu = 1935/3136 < V` is the repaired kernel maximum.
* Raw kernels and moments [x10-o1-jp-506.md](x10-o1-jp-506.md) Lemma 2.1,
  Theorem 2.2 (R-O1JP-1..7): the `G_2` identity and the support-sum moments.
* Joint arm and `J*` [x10-o1-jp-506.md](x10-o1-jp-506.md) Definition 5.2,
  Theorems 5.3 and 6.1 (R-O1JP-3 for the word-RAM bit accounting): the
  threshold `560 L/C_eff` and the cost `P r q = P L` at `q = 1` are the
  audited forms.
* Branch constants [x7-q3-506.md](x7-q3-506.md) Secs. 2-5 and
  [x7-q3-audit-506.md](x7-q3-audit-506.md) Sec. 0 (R1-R5): `C' = 1252698796`,
  `C_eff = max(C_Q(Q), C')`, `C_{0,7}^{eff} = 52500 C_eff`, `c_B = 1/52500`,
  `V = 3307/3136`, `K = ceil(L sqrt(V^L))`,
  `K4 = max(64K, ceil((DKL)^{1/4}))` all agree with the source notes.

No claim removed by an earlier audit is reintroduced: `r0 <= L-1` appears
only as **OPEN** (R-O1P-1); `TB` keeps the definition `PB1 \ A3*` (R-TB1,
R-O1JP-4); `r0 in [4,L]` carries the triple-balanced qualifier; `Var_P` is
the span form `9 alpha^6/(L-t) + 1/4` (R-O1SP-2); the `r0 = 3` full-span
refutation is cited as a contrast, not reused as a proof step (R-O1SP); and
no shared-one equal-`(2,3)` pair is used as a witness.

## 5. Failed approaches (item 5) -- PASS

The four Ledger records are consistent with the proofs and none is used:
(i) the vanishing vertex `4`-set marginal is not assumed (the `L = 6`
certificate checks the out-degree circulation, not `out = 0`); (ii) the
`r0 = 3` counterexample is not extended; (iii) no shared-one equal-length pair
is used as a two-petal witness (it is excluded by Corollary 2.2 in the covered
range and absent from the searched universes); (iv) the rotation theorem is
not proved by treating `f_X/f_Y` as a character at every root -- the prime
case separates the zero case, and composite `p` stays open (Remark 2.4). The
`L = 6` construction is uncentered and uses no rotation argument.

## 6. Scope (item 6) -- PASS

`O1` stays **OPEN** on `Res400`; ENTRY E10 stays `LABEL: OPEN`; no leaf is
upgraded (`FS(4)`, `TB cap C_506`, `r0 <= L-1`, shared-one exclusion and
length rigidity all stay open); milestone 2 is not claimed; exactly
`epsilon = 1/20` appears (no other rate); there is no `axiom`, `sorry` or
`admit` in the note or in either verifier (exact word scan); and no general
lower bound is claimed.

## 7. The verifier (item 7) -- PASS

The check total `3183` is pinned and asserted at the end of the default run;
`check` raises immediately, so every block failure is fatal; every decision
is an exact equality on integers, `Fraction`s, tuples or sets (no substring
test); and the checks are non-vacuous: my independent verifier reproduces
every pinned value, including the exhaustive `D_2` classifications and the
whole `L = 6` certificate.

Further mutations on copies of the packet verifier, run by my audit verifier
(`14` tried, statement-level ones included):

| Mutation | Result |
|---|---|
| `[F-A]` one entry of `E` moved | caught |
| `[F-B]` two windows of `C` reordered | caught |
| `[F-C]` `D_2` count at `(7,3)` changed `5 -> 6` | caught |
| `[F-D]` pinned total `3183 -> 3184` | caught |
| `[F-E]` full-span condition `==` changed to `!=` | caught |
| `[F-F]` short-set scan replaced by the full-span scan | caught |
| `[F-G]` short `(0,1,2,3)`/`0000` marginal pin `2 -> 0` | caught |
| `[F-H]` petal multiplicity `15 -> 14` | caught |
| `[F-I]` `chi^2` changed to `sum (a-b)^2` | caught |
| `[F-J]` orbit count pin `3 -> 4` at `p = 7`, `r = 2` | caught |
| `[F-K]` `p = 401` changed to `p = 400` | caught |
| `[F-L]` a mutation made to survive (`D_2` count `== 5`) | caught (the `must_fail` reports it) |
| `[F-M]` the `block_A()` call deleted | caught |
| `[F-N]` second-moment factor `kron(M,M)` changed to `kron(M,K)` | caught |

As in every verifier of this chain, weakenings that keep the check count can
survive: replacing `check(sum(mu) == 1, ...)` by the tautology
`check(sum(mu) == sum(mu), ...)` still prints `OK` (the pinned total catches
deletions, but not a same-count weakening). This is a coverage weakness, not
a false statement, and the packet's declared semantic mutations do not have
this form.

## 8. The gap-map update (item 8) -- PASS

The appended O1 paragraph "Progress, not a closure (2026-12-21, O1 `r0 = 4`
with four or more markers)" is accurate against the note: the `3183` checks
with pinned total, fatal blocks and semantic mutations; the rotation theorem
at prime `p` and its windowed form; the equal-length two-petal exclusion with
`p = 401, L = 400`; the composite-`p` zero case open; the exact `L = 6`
difference-level refutation with `S` of length `465` and a simple
`31`-cycle; the three open routes; the second-moment matrix and its inverse;
the exact optimal second-moment ratio and the open product-weight optimum; and
the unchanged open list (`TB cap C_506`, `r0 <= L-1` R-O1P-1) with `O1`
**OPEN** on `Res400`. It is labelled "not independently audited" (true before
this audit; this review replaces that with an audit of PASS with repairs) and
it upgrades no label: ENTRY E10 stays `LABEL: OPEN`. One wording note: "so a
proof of the analogue must use the singleton fibre" compresses the note's
"through one of the three routes above"; it is a route summary, not an
upgrade. The "about `0.3` s" is machine-dependent. An `AUDIT-STATUS` is
appended to the O1 entry.

## Repairs applied (2026-12-21)

* **R-O1R4-1 (Definition 1.2 motivation).** The "first degree at which a `TB`
  truth can separate" is narrowed to `L = 400`, where `TB` is triple-balanced
  (`560 Var_P L/C' < 1`). At larger `L` the threshold can exceed `1` and `TB`
  may contain `r0 = 3` truths (R-TB1). No mathematical conclusion changes.
* **R-O1R4-2 (verdict table row 4).** "indeed no `r0 <= L`" is removed: a
  pair-balanced truth with a separating triple has `r0 = 3 <= L`. "is not in
  `TB`" is qualified to `L = 400`, where `TB` is exactly the triple-balanced
  part; at larger `L` a sub-threshold truth can be in `TB`.
* **R-O1R4-3 (Remark 4.3).** The sentence calling (4.2) an upper bound for
  `N_w^2/Var_w` and "not exact for the variance" is replaced by the correct
  statement: the mean-zero maximizer makes (4.2) the exact full-family
  variance optimum (and `Var <= E[Z^2]` alone would give a lower bound).
* **R-O1R4-4 (Theorem 2.1 proof, zero case).** The empty-`Y` case is
  separated (`X` is empty too, so `Y = X`); the "multiple of
  `1+...+t^{p-1}`" step is only valid for nonzero polynomials.

## Verifier

`python3 docs/research/verify_506_x10_o1_r04_audit.py` (`5982` checks, pinned
total, about `8`-`21` s, `19` MB peak RSS) checks exactly the finite and
algebraic claims listed in Sections 1-3 and 7. It checks no analytical proof;
its exhaustive statements are complete only for the stated bounds.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O1R4-1-R-O1R4-4 (applied on this audit branch); every packet item passes after the repairs and O1 stays **OPEN**.
