# O5 at `B = L`: exact `S_3` at `F1_140` by a cyclic trace DP, and the structural close-overlap mass bound (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, entry E23)

Status: **research note, exact S_3 for one explicit word (computed exact, not Lean-checked) plus a certified structural mass bound; unaudited; O5 stays OPEN and no milestone is completed. No general lower bound is claimed.**

Session 51, 2026-12-23, branch `research/506-s50-o5massbound-20261223`, based on
`origin/optimal-noisy`. This packet takes up option (ii) of
[x10-o5-s3near-506.md](x10-o5-s3near-506.md) (audited, repairs R-O5S3N-1--R-O5S3N-3
in [x10-o5-s3near-506-review.md](x10-o5-s3near-506-review.md)): replace the
close-origin **count** factors (`+60`, `X_{b,c} <= 89`) of the near-involved
`S_3 - Triple_far` bound by a small explicit **mass** bound on the
close-overlap 4-way hit probability, and assess honestly whether the order-3
window can be closed. It also reports an exact cyclic DP that decides the
window at `F1_140`. Exactly `eps = 1/20`; slice `B = L`; no other noise rate
is considered.

## 0. Result

At the slice `B = L`, `L >= 400`, `S in SING`, with
`S_k = E[C(N_A,k) 1_{O_0}]`, `f(d) = P[O_d]`, `J(0,d) = P[O_0 O_d]`,
`P2(x,y) = P[O_x O_y]`, `p_loc = P[O_0] = (19/20)^16 (7/4)`,
`Sigma0 = sum_{d != 0} J(0,d)`, `Triple_far = 0.006261562929...` (audited
far-triple product), and `S_3 = sum_{|A|=3} P[O_0 cap bigcap_{a in A} O_a]`:

* **(a) Exact `S_3` at `F1_140` (computed exact, this packet).** A cyclic
  trace DP over the read automaton (Section 4) gives, with `L = 400`,
  ```
      p_loc  = 0.770221670140...   (audited exact value reproduced)
      Sigma0 = 0.790838285790941... (audited exact value reproduced)
      S_2    = 0.321530983717791... (audited exact value reproduced)
      S_3    = 0.066372967749...
  ```
  Hence at `F1_140`
  ```
      S_3 = 0.066372967749...  <  S_2 - K_req = 0.068582396570...,
  ```
  **the order-3 window holds** at `F1_140` with margin
  `0.002209428821...`, so the order-3 certificate `Q <= B_3` proves
  `Q < Q_box` at this word (`Q <= 0.1007...` against
  `Q_box = (P - 1/10 - s)/2`). The record listed the window as nonempty but
  undecided; it is now decided at `F1_140`. This is one word, not a uniform
  statement: O5 stays **OPEN**.

* **(b) Mass bound (proved here, structural).** A hit at origin `c` forces
  `read[c] = C` and a 16-window match with one of the anchor patterns. Given
  any fixed realisation of earlier hit windows `W(D)`, at most `15` further
  positions are required and each contributes at most `19/20`, so for `c`
  outside `W(D)` with the truth at `c` not `C`
  ```
      P[O_c | W(D)]  <=  mu* := (19/20)^15 / 60 = 0.007721520502...,
  ```
  and the at most `60` origins within cyclic distance `30` of a pair carry at
  most `60 mu* = (19/20)^15 = 0.463291230159...`. This replaces the count
  factors `60` and `X_{b,c} <= 89` (count version `3.621134414478...`,
  repaired exact-count version `4.508355036005...`).

* **(c) Mass-replaced upper bound at `F1_140`.** With the merged
  decomposition `S_3 - Triple_far = T1 + T2 + T3 + T4` (Lemma 2.2 of the
  s3near note):
  ```
      T2 <= 0.005104993151...,   T3 <= 0.062630330007...,
      T4 <= 0.098273674553...,   T1 = 0.000011299203... (exact),
      S_3 <= Triple_far + 0.166020296915... = 0.172281859845...,
  ```
  against the merged `S_3 <= 5.735236596196...` (a factor `33.3`). **The mass
  bound alone does not close the window** (it is `2.5` times the window end);
  the exact value of (a) does.

* **(d) Exact lower-bound families (independent cross-check).** Four
  disjoint families of triples with exact product probabilities (Section 5)
  give `S_3 >= Triple_far + A + B + C = 0.042819713547...` with
  `A = 0.016458704943...`, `B = 0.009898243675...`, `C = 0.010201201999...`;
  this is consistent with, and independent of, (a).

* **(e) Assessment.** The per-origin mass `mu*` is sharp (attained in the
  `A`-run), so the mass route cannot be improved by a better `mu`; closing
  the window by an upper bound needs the exact close-overlap joints (option
  (i) of the s3near note) or a lower-bound argument. The exact DP of (a)
  decides the window at `F1_140` but is word-specific and gives no uniform
  bound. O5 stays **OPEN**; no label is upgraded.

**Not proved.** `S_3 < S_2 - K_req` uniformly; a uniform upper bound on
`S_3`; `K > K_req` on the band; `Q <= (7/30-s)/2`; `Psi_0 > s` on `RES'''`;
`RES'''` emptiness; `(P-sound)` on the rest of `RES''`; `(P-complete)` on
`U \ E_16`; `B > L`; composition into `X10'`. No general lower bound is
claimed.

## 1. Setting and imports

Exactly `eps = 1/20`, `K(a,a)=19/20`, `K(a,b)=1/60` (`a!=b`), `L>=400`,
slice `B=L`. `F1_140 = A C A^140 G T^257` (`L=400`, singleton `C` at `p=1`);
in `Z`-coordinates (`Z[v] = S[(p+v) mod L]`) the truth is
`Z = C A^140 G T^257 A` and the anchor windows are
`W_j = Z[-j..15-j] = T^{j-1} A C A^{15-j}` for `0 <= j <= 15`.

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-PV) | Definition P/V, `C_506`, `H_10`, `N*` | composition3 + audit | imported audited |
| (I-Z) | `Z`-coordinate product law; disjoint-window independence | x10-o5-mass-506 + audit | imported audited |
| (I-O3C) | `S_2 = 0.321530983717791` exact; window end | x10-o5-order3c-506 + audit (R-O5O3C-1--4) | imported audited |
| (I-OK) | alternating expansion, signs, `Q` conversion | x10-o5-orderk-506 + audit (R-O5O5-1--3) | imported audited |
| (I-O4) | `Triple_far`, `FFCLOSE_sum`, `S_far`, `FFFAR_sum` exact far DP | x10-o5-order4-506 + audit (R-O5O4-1--5) | imported audited |
| (I-S3UB) | window `[Triple_far, S_2-K_req)`, two-point obstruction | x10-o5-s3ub-506 + audit (R-O5S3-1--2) | imported audited |
| (I-S3N) | decomposition `S_3-Triple_far = T1+T2+T3+T4`; `NNSUM`, `NFCLOSE`, `T2_disjoint`, `T1` | x10-o5-s3near-506 + audit (R-O5S3N-1--3) | imported audited |

No unaudited statement is used as a premise; the audited displays are the
merged ones (repaired forms only).

## 2. Structural lemmas

**Lemma 2.1 (window rigidity and run criterion; proved here).** *For `F1_140`
and a read `Y`, `O_d` holds iff `Y[d] = C` and*
```
    rho(d) >= 15   or   ( a(d) >= 1  and  rho(d) + t(d) >= 14 ),
```
*where `rho(d)` is the length of the `A`-run starting at `d+1`, `a(d)` the
length of the `A`-run ending at `d-1`, and `t(d)` the length of the `T`-run
ending at `d-2` (the run immediately left of the `A` at `d-1`), all capped
at `15`.*

*Proof.* `O_d` means `Y[t..t+15] = W_j` for some `j` and `t+j = d`, i.e.
`Y[d+u] = Z[u]` for `u in [-j, 15-j]`. Since `Z[u] = T` for `u <= -2`,
`Z[-1] = A`, `Z[0] = C`, `Z[u] = A` for `1 <= u <= 140`, the window is
`T^{j-1} A C A^{15-j}`. For `j = 0` it is the `15` `A`s to the right; for
`j >= 1` it needs `Y[d-1] = A`, `Y[d-2..d-j] = T^{j-1}` and the `A`s to the
right. Such a `j in [1,15]` exists iff `a(d) >= 1` and the interval
`[max(1,15-rho), min(15,t+1)]` is nonempty, i.e. `rho + t >= 14`; the `T`s
are read at `d-2..d-j`, so `t` is the run ending at `d-2` and is `0`
whenever `a >= 2`. `[]`

The verifier checks the equivalence exhaustively over all run triples
`(a,t,rho) in [0,15]^3` with a constructed 31-letter witness (4096 cases) and
catches the mutation `14 -> 15`.

**Lemma 2.2 (conditional mass; proved here).** *Let `D` be a set of origins and
condition on a fixed realisation of their hit windows with offsets `(j_d)`,
`W(D) = union_d [d-j_d, d-j_d+15]`. For `c not in W(D)` with `Z[c] != C`:*
```
    P[O_c | fixed letters on W(D)] <= mu(c) := max_j  prod_{u in [-j,15-j], u != 0,
                                                     c+u not in W(D)} kappa(c+u, pat_j(u))
                                           * kappa_C(c)  <=  mu* = (19/20)^15/60,
```
*where `kappa(v,l) = 19/20` if `Z[v] = l` else `1/60`, `kappa_C(c) = 19/20` if
`Z[c] = C` else `1/60`, and `pat_j(u)` is the anchor letter at offset `u`.*

*Proof.* `O_c` requires `Y[c] = C` and, for some `j`, `Y[c+u] = pat_j(u)` for
all `u in [-j,15-j]`. The positions of `W(D)` are fixed, the others are
independent, and each factor is at most `19/20`; there are at most `15`
non-`C` positions and `kappa_C(c) = 1/60` when `Z[c] != C`. `[]`

**Lemma 2.3 (count of close origins; proved here).** *For any two origins
`x,y`, `|N(x) union N(y)| <= 60` where `N(x)` is the set of origins within
cyclic distance `30`; hence `sum_{c in N(x) union N(y)} mu(c) <= 60 mu* =
0.463291230159...`.*

**Theorem 2.4 (count-to-mass replacement; proved here from Lemmas 2.1-2.3
and the s3near decomposition).** *At `F1_140`:*
```
    T2_close <= NNSUM * 60 mu*,      T3_close <= NFCLOSE * 60 mu*,
    T4 <= FFCLOSE_sum * (S_far + 60 mu*).
```
*Proof.* In each case the fourth origin `c` ranges over at most `60` positions
close to an already-hit pair, and `P[O_0 O_a O_b O_c]` summed over those `c`
is at most `P[O_0 O_a O_b]` times the mass bound of Lemma 2.2 (the conditioning
event is a union of window realisations, so the max bound applies term by
term). The pairs are summed using the merged exact values `NNSUM`, `NFCLOSE`,
`FFCLOSE_sum`. For `T4` the part with `c` disjoint from both pair windows is
exact by (I-Z): `P[O_0 O_b O_c O_d] = P[O_0 O_b O_c] f(d)`, giving
`P[O_0 O_b O_c] S_far`. `[]`

## 3. Mass-replaced upper bound at F1_140

Using the merged exact inputs `NNSUM = 0.004772077715`,
`NFCLOSE = 0.017251918822`, `FFCLOSE_sum = 0.077316078224`,
`S_far = 0.807772652171`, `FFFAR_sum = 0.163989460451`,
`Sigma0_near = 0.168674284541`, `T2_disjoint = 0.002894131396569749`,
`T1 = 0.000011299202894421` and `mu* = (19/20)^15/60`:

| term | merged bound | mass-replaced bound | kind |
|---|---:|---:|---|
| `T1` | `0.000011299203` | `0.000011299203` | exact |
| `T2` | `0.130855901397` | `0.005104993151` | certified |
| `T3` | `1.089752796662` | `0.062630330007` | certified |
| `T4` | `4.508355036005` | `0.098273674553` | certified |
| `S_3 - Triple_far` | `5.728975033266` | `0.166020296915` | certified |
| `S_3` | `5.735236596196` | `0.172281859845` | certified |

The `T4` bound splits into the exact disjoint part
`FFCLOSE_sum S_far = 0.062453813562...` plus the mass part
`FFCLOSE_sum 60 mu* = 0.035819860991...`; the `T3` bound splits into
`Sigma0_near (FFFAR_sum + FFCLOSE_sum) = 0.040702039091...` plus
`NFCLOSE 60 mu* = 0.007992...`. The mass `mu*` is sharp: a candidate `c` in
the `A`-run with all `A` requirements matching attains `(19/20)^15/60`.

The product-law terms alone give `Triple_far + 0.106049984050... =
0.112311546980...` as an upper count (some triples are counted once per close
pair) and `0.036558150618...` as the certified lower part, so the product part
straddles the window budget `0.062320833641... = window end - Triple_far`.

## 4. The cyclic trace DP: exact `S_3` at F1_140

**Idea.** By Lemma 2.1 the hit indicator is a function of the read letters within distance `15`, and the state `(a, t, req, rho)` of a left-to-right scan is determined by the last `45` read letters. Cut the circle after position `-1`: the state at the cut is a function of the tail letters, so summing over cut states `s` the period DP from `s` back to `s` counts every cyclic read exactly once (the standard trace bookkeeping). Along each period a hit at origin `0` sets a flag and every other hit increments a `C(m,k)` accumulator, `k <= 3`, so the flagged diagonal sum is `E[C(N_A,3) 1_{O_0}] = S_3`.

**Checks.** `p_loc`, `Sigma0` and `S_2` come out of the same run and equal the audited exact values (`p_loc` exactly; `Sigma0` and `S_2` within `10^-15`), which validates the cut distribution, the trace and the moment accumulator at orders 1 and 2. The exact `S_3` is `0.066372967749...`.

**Window.** `S_2 - K_req in [0.0685823965707651, 0.0685823965707656]`
(R-O5S3N-2), so `S_3 < S_2 - K_req` with margin `0.002209428821...`; the
order-3 certificate at `F1_140` therefore gives
`Q <= B_3 = P - p_loc + Sigma0 - S_2 + S_3 = 0.1007... < Q_box`. The margin is
thin (`3.2%` of the window end) but exact.

This decides the window for one word only. It gives no uniform bound in
`B, L, S` and is not a step of a proof of O5; the universal statement stays
**OPEN**.

## 5. Exact lower-bound families at F1_140

**Lemma 5.1 (disjoint product law; (I-Z), restated).** *If the origins
`d_1,...,d_m` are pairwise at cyclic distance `>= 31`, then
`P(bigcap O_{d_i}) = prod P[O_{d_i}]`.*

**Lemma 5.2 (three-origin far identity; proved here and checked exactly).**
*For origins `b,c` with `cyc(b,0) >= 31`, `cyc(c,0) >= 31`:
`P[O_0 O_b O_c] = p_loc P[O_b O_c]`.* *(The window sets of `0` and `b`/`c`
are disjoint, so the events are independent.)*

The verifier checks Lemma 5.2 exactly on sampled pairs as Fractions.

**Theorem 5.3 (exact lower bound; proved here).** *At `F1_140`:*
```
    S_3  >=  Triple_far + A + B + C  =  0.042819713547...,
    A = sum_{x in [1,30]} J(0,x) * FarSum2(x)                    = 0.016458704943...,
    B = sum_{x in [1,30]} J(0,x) * sum_{{y,z} close, y,z far from 0,x} P2(y,z)
                                                                = 0.009898243675...,
    C = sum_{{x,y} close, x,y far from 0} P2(x,y)
            * sum_{z > y, z far from 0,x,y} f(z)                 = 0.010201201999...,
    FarSum2(x) = sum_{{y,z} pairwise far, y,z far from 0,x} f(y) f(z).
```
*Proof.* `S_3` is a sum over unordered triples `{x,y,z}` of nonzero origins of
`P[O_0 O_x O_y O_z]`. The four families are pairwise disjoint classes of
triples: `Triple_far` (all four origins pairwise far), `A` (the anchor `x in
[1,30]` is the unique origin close to `0`, and `y,z` are far from `0,x` and
pairwise far), `B` (the anchor `x in [1,30]` is close to `0`, and `y,z` are far
from `0,x` and close to each other), `C` (the pair `{x,y}` is close and far
from `0`, and `z` is far from `0,x,y` with `z > y`, a canonical choice giving
each triple with a close far pair at most one count). In each family the
involved window sets are disjoint as required and Lemma 5.1 / Lemma 5.2 give
the displayed product. `[]`

The canonical anchor `x in [1,30]` is unique inside a family: two anchors in
`[1,30]` are within cyclic distance `29`, hence not pairwise far, so a triple
cannot carry two of them.

## 6. Assessment

* **The mass route.** The structural mass bound is proved and sharp per
  origin, and replaces the count factors, but the resulting upper bound
  `0.172281859845...` is `2.5` times the window end; it does not close the
  window. What would be needed is an upper bound below `0.068582396570...`,
  i.e. a further reduction of `0.103699463274...`, which can only come from
  the exact close-overlap joints (the counts `60`/`89` replaced by exact
  values), not from a better per-origin mass.
* **The exact route.** The trace DP decides the window at `F1_140`
  (`S_3 = 0.066372967749...`, margin `0.002209428821...`) but is
  word-specific; it does not produce a uniform bound over `B >= L` or over
  `S in RES'''`, and it is not part of a proof of O5.
* O5 stays **OPEN**; no leaf is upgraded.

## 7. Finite verifier

`python3 docs/research/verify_506_x10_o5_massbound.py` (standard library;
loads `verify_506_x10_o5_fs.py` and `verify_506_x10_o5_order3.py` with
numpy-import lines stripped, the merged pattern; exact `Fraction`/integer
arithmetic; no randomness; one process; well under `1.5` GB):

* `[0]` constants: `p_loc` two ways, window bracket;
* `[M]` mass arithmetic: `60 mu* = (19/20)^15 < 1`, `mu*` display;
* `[E]` Lemma 2.1 against the literal window union on all 4096 run triples,
  with a caught mutation;
* `[X]` the trace DP: `p_loc`, `Sigma0`, `S_2` against the audited exact
  values, `S_3`, the window and its margin;
* `[J]` `J(0,x)` on both near sides, their sum equals the audited
  `Sigma0_near` display, and the sampled three-origin identity;
* `[V]` the far-sum DP against `Triple_far`;
* `[A]`, `[BC]` the exact families `A`, `B`, `C` and the far-close sum against
  the `FFCLOSE` display;
* `[L]` the exact lower bound and its relation to the exact `S_3`;
* `[U]` the mass-replaced upper bound, the gap and the undecided mass;
* `[P]` note pins by exact decimal parsing and semantic mutations.

## 8. Honesty

**Proved here:** Lemmas 2.1-2.3, Theorem 2.4, Lemmas 5.1-5.2, Theorem 5.3.

**Computed exact:** `S_3` and the trace moments at `F1_140`; `J(0,x)` near;
`FarSum2(x)`; `A`, `B`, `C`.

**Imported audited:** the Section 1 table.

**Open:** a uniform `S_3` bound; the window uniformly; everything listed as
not proved. O5 stays **OPEN**.

## Ledger

- **Question.** Can the count factors (`+60`, `X_{b,c} <= 89`) of the
  near-involved `S_3 - Triple_far` bound at `F1_140` be replaced by a small
  explicit mass bound on the close-overlap 4-way hit probability, and does
  the order-3 window `S_3 < S_2 - K_req` close?
- **Result.** A structural mass bound is proved: given fixed hit windows, a
  further hit has conditional probability at most
  `mu* = (19/20)^15/60`, so `60` close origins carry at most
  `(19/20)^15 = 0.463291230159...`. It gives `S_3 <= 0.172281859845...`
  (merged: `5.735236596196...`) and does **not** close the window. A cyclic
  trace DP computes `S_3 = 0.066372967749...` exactly at `F1_140`
  (reproducing the audited `p_loc`, `Sigma0` and `S_2`), which **does** close
  the window there (`< 0.068582396570...`, margin `0.002209428821...`). Four
  disjoint exact families independently give `S_3 >= 0.042819713547...`.
  Neither result is uniform; O5 stays OPEN.
- **Epistemic class.** Proved structural lemmas from the literal read law +
  exact finite computation at `F1_140`; unaudited; not Lean-checked.
- **Assumptions.** Exactly `eps=1/20`; #506 scope lock; slice `B=L`;
  `L>=400`; Definition P/V; Section 1 imports at their audited scopes in
  repaired form.
- **Evidence.** Sections 2-5; `verify_506_x10_o5_massbound.py`.
- **Failed approaches.** Closing the window with the count factor (merged:
  far too loose); computing the full 4-origin joint DP for all close terms
  in pure Python (s3near note, budget); deriving `S_3` from two-point data
  (s3ub, refuted); a per-origin mass below `mu*` (impossible, attained);
  closing the window with the mass bound (upper `0.172...`).
- **Recommended next packet.** Replace the remaining count by the exact
  close-overlap joints with a restructured moment DP, which would turn the
  certified bracket into a uniform-style exact bound; or extend the trace DP
  to a certified family of words and study where the margin `0.0022` is
  positive; or prove a uniform product-law lower bound above
  `0.062320...`.
- **Branch and commit.** `research/506-s50-o5massbound-20261223`, based on
  `origin/optimal-noisy`; signed commit per `AGENTS.md`.
