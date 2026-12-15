# Independent re-audit of the Theorem S repair (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent re-audit note with an exact finite checker.** It
re-audits the repair of [x10-shiftmass-506.md](x10-shiftmass-506.md) (branch
`research/506-s50-shiftmassfix-20261215` at `2b1ca794`, repair record
[x10-shiftmass-repair-506.md](x10-shiftmass-repair-506.md)) against the
earlier independent audit [x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md).
It uses neither the author's verifier nor its prose as evidence for the
mathematics. It proves no new decoder, no lower bound and no milestone
completion; O4 stays **OPEN**. Not Lean-checked.

Companion exact checker:
[verify_506_x10_shiftmass_reaudit.py](verify_506_x10_shiftmass_reaudit.py)
(written from the definitions, sharing no code with the author's verifiers;
standard library only; exact integer/`Fraction` arithmetic; its own rational
`atanh`-series bounds with explicit remainders for every log comparison; no
floating point in any decision; no randomness; `157` recorded checks).

Branch: `research/506-s50-shiftmassreaudit-20261215`, based on
`origin/research/506-s50-shiftmassfix-20261215` (`2b1ca794`) with
`origin/optimal-noisy` merged first (`git merge origin/optimal-noisy` reports
"Already up to date": it is already an ancestor of the base).

## 0. Scope and method

The packet asks for an independent re-audit of the repair of Theorem S at the
slice `B = L` (`h = L`), `L >= 400`, exactly `eps = 1/20`, gap-map leaf O4,
with five items:

1. Lemma 4.2a: the exact definition of `X` and of `h`, and the proof of the
   second-moment bound, including an attempt to break it on small words;
2. Lemma 4.2b: `h_min(m)` per class and coverage of every class occurring
   under `H_SM`;
3. the per-class Bernstein bound, `B_eff` and the cap/finite split,
   recomputing every exponent uniformly for all `L >= 400` and `u >= 3`;
4. the restated Lemma 2.4 and `E4'`, `E5'`: that (4.4) is now unconditional
   and that nothing downstream used the old conditional form;
5. that every item of [x10-shiftmass-audit-506.md](x10-shiftmass-audit-506.md)
   is answered, that the `S451` memberships still hold, and that the scope is
   stated honestly.

Every claim was re-derived from the read law
`q_S(y) = (1/L) sum_{x in Z_L} prod_i K(S_{x+i}, y_i)` with
`K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), from the definitions of
[x10-decoder-half-506.md](x10-decoder-half-506.md) Section 2 and
[x10-t16-506.md](x10-t16-506.md) Section 2 (`H_10`, `SING`, `U`, `E_16`,
`H^(k)`, `k*`, `A_dag`, `H_R1`, `SUPERLIN`, `NP1-home`,
`Phi_k = T_w prod_v (outdeg(v)-1)! / prod_e mult(e)!`, `S in E_k` iff
`Phi_k(S) = 1`), and from the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). The
author's verifier was run once for context (it prints `all checks passed
(181 recorded checks)`); it is not used as evidence.

**The statement is unchanged.** Diffing the pre-repair note
(`origin/research/506-s50-shiftmass-20261215`) against the repaired one on
`H_SM` (conditions `(S1)`-`(S3)`) and on Theorem S shows identical text:
same `H_SM`, same `N_q = 32L(u+2)`, same `C_0 = 4.4 x 10^9`, same failure
bound `2^-u`. Only the proof preamble and the proof sections differ.

## 1. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Lemma 4.2a: definitions of `X`, `h`; `E[X^2] <= (33-2h) mu + mu^2`; `X <= L/h` | **PASS with repairs** (R1: the printed `q16` decimal) |
| 2 | Lemma 4.2b: `h_min(m)` per class; every class occurring under `H_SM` covered | **PASS** |
| 3 | per-class Bernstein, `B_eff`, cap/finite split, uniformly for `L >= 400`, `u >= 3` | **PASS with repairs** (R2: the `B_m` display) |
| 4 | Lemma 2.4 restated, `E4'`, `E5'`; (4.4) unconditional; nothing downstream conditional | **PASS** |
| 5 | every audit item answered; `S451`; honest scope (no leaf upgraded) | **PASS** |

Overall for merge into `optimal-noisy`: **PASS with repairs** R1-R2 (applied on this review branch); every packet item passes after the repairs.

## 2. Item 1: Lemma 4.2a (the sharper second moment)

**Definitions as stated (and as used).** For a 16-mer `w` let `h = h(w)` be
the least `h in [1,15]` with `w[s] = w[s+h]` for all `s <= 15-h`, and `h = 16`
if there is none. For one read `Y` of length `L`, `X` is the number of cyclic
positions `q in Z_L` with `Y[q..q+15] = w` (indices modulo `L`), and
`mu = E[X] = mean_S(w) = sum_{e in windows(S)} K(e,w)`.

**The proof, re-derived.** Condition on the read start `x`; then the read
letters are independent, and with `I_q = 1[Y[q..q+15] = w]`,
`f_x(q) = P[I_q | x] = prod_s K(S[x+q+s], w[s])`. Since `q -> x+q` is a
bijection, `sum_q f_x(q) = mean_S(w) = mu`, independent of `x`.

* *Overlaps below `h` are impossible.* Two occurrences at forward distance
  `d in [1,15]` overlap, and at the shared read positions `q+s` (`s = d..15`)
  the first window reads `w[s]` and the second `w[s-d]`; both are occurrences,
  so `w[s] = w[s-d]` for `s = d..15`, i.e. `d` is a period, `d >= h`. The
  backward direction is symmetric.
* *Disjoint pairs.* If the two 16-arcs are disjoint (cyclic distance in
  `[16, L-16]`), the events are independent given `x`, and their total is at
  most `(sum_q f_x(q))^2 = mu^2`.
* *Intersecting pairs.* Each term is at most `f_x(q)`; a nonzero term needs
  the forward or the backward distance in `[h,15]`, so there are at most
  `2(16-h)` partners per `q`, and the total is at most `2(16-h) mu`.
* *Diagonal.* `sum_q f_x(q) = mu`. Hence
  `E[X^2|x] <= (33-2h) mu + mu^2`. Since `E[X|x] = mu` is constant,
  `Var X = E[Var(X|x)] <= (33-2h) mu`.
* *`X <= L/h`.* Consecutive occurrences in cyclic order have gaps summing to
  `L`; a gap `d < h` would satisfy `d <= 15` and would be a forward distance
  forcing the period `d`. This includes the wrap-around gap (it is a forward
  cyclic distance like any other), so `X h <= L`.

**Attempt to break it.** The checker computes `E[X^2]` and `max X` exactly for
every word `w` on exhaustive toys under the literal uniform-start read law:
DNA channel (`S = ACGT`, `AACG`; window `k = 2, 3`) and binary channel
(`S = ACAC`, `AACC`, `ACACAC`; `k = 2, 3, 4`). Every instance satisfies
`E[X^2] <= (2(k-h)+1) mu + mu^2` and `max X * h <= L`; at `k = 16` the
coefficient is `33-2h`. **No counterexample was found.** The only defect in
this item is the printed decimal `q16 = 0.440215...`, which is not a
truncation of `(19/20)^16 = 0.440126...` (repair R1).

## 3. Item 2: Lemma 4.2b (`h_min(m)` per class)

Period `h` makes `w` constant on every class `r mod h`, so a class containing
`c` is entirely `c` and `m = #c` is a sum of whole chain lengths
`ell_r(h) = #{s in [0,15] : s = r mod h}`.

* The checker recomputes `h_min(m) = min{h in [1,15] : m is a subset sum of
  the chain lengths of h}` for `m = 1..16` and gets exactly the note's table
  `9 6 5 4 3 3 5 2 5 3 3 4 5 6 9 1`.
* Sharpness and soundness are checked on **every binary 16-mer** (all
  `2^16`): `h(w) >= h_min(#A)` always, and `h = h_min(m)` is attained for
  every `m = 1..16` (so the table is not merely a lower bound). The
  chain-length argument is alphabet-independent, so the binary census tests
  the general class structure.
* *Coverage.* A competing word contains `c`, so `m = #c in [1,16]`; every one
  of these is in the table (`h = 16` is covered trivially since
  `h_min(m) <= 9`). The audit's repair sketch had `h >= 8` for `m = 1`; the
  proved `h_min(1) = 9` is stronger, not weaker.

## 4. Item 3: the per-class Bernstein bound, `B_eff`, the cap/finite split

**`B_m` and `B_eff`.** Splitting the `L` windows of `S` gives, for `m >= 2`,
the direct bound `m q^{17-m} p^{m-1} + (L-16) q^{16-m} p^m` (the `m` windows
`W_j` with `j in Q` at distance `>= m-1`, the other `16-m` at `>= m`, and the
`L-16` windows without `c` at `>= m`). The note's
`B_m(L) = (m+1) q^{17-m} p^{m-1} + (L-m) q^{16-m} p^m` is larger, and
`B_m - direct = q^{16-m} p^{m-1} (q - (16-m) p) >= 0`, so it is a valid
(but non-tight) upper bound; the note's "Hence" skipped this comparison
(repair R2). The checker also confirms `B_m(L)` exhaustively on a binary
truth with a unique singleton (`A^19 C`, all `2^16` words). `B_eff` is
`3/16` for `m = 1` (condition `(S3)`) and `min(B_m(L), 3/16)` otherwise, so
`mu <= B_eff`.

**`K_{m,L}`.** With `C_m = 33-2h_min(m)`, `t_B = 1/4 - B_eff >= 1/16`,
`Var X <= C_m B_eff` and `X - mu <= L/h_min(m)`, one-sided Bernstein gives
`P[count(w) >= n/4] <= exp(-nu K_{m,L})` with `nu = n/(32L)` and
`K_{m,L} = 16L t_B^2 / (C_m B_eff + (L/h_min(m)) t_B/3)`. The function
`t^2/D(t)`, `D(t) = C_m/4 + t(L/(3h)-C_m)`, is increasing on `(0,1/4]`
(its derivative is `t(C_m/2 + t(L/(3h)-C_m))/D^2 >= t (C_m/4)/D^2 > 0`), so
`K_{m,L} >= Kcap_m(L) = L/(3C_m + L/(3h_min(m)))`; and
`1/Kcap_m(L) = 3C_m/L + 1/(3h_min(m))` is decreasing in `L`, so `Kcap_m` is
increasing with limit `3 h_min(m)`.

**Uniformity, recomputed independently (all finite ranges included).**

* With my own rational log upper bounds, `L1(m)` is recomputed by search as
  the least `L >= 400` with `Kcap_m(L) >= ln 2` and
  `5 Kcap_m(L) >= 10 ln 2 + ln N_m`, `N_m = C(16,m) 3^{16-m}`: the table
  `400 489 601 768 1135 1085 555 2730 487 730 627 412 400 400 400 400` is
  reproduced exactly, and `15 h_min(m) >= 10 ln 2 + ln N_m` holds for every
  `m` (tightest `m = 8`: `30 > 25.183`).
* For every `m` and **every integer `L` with `400 <= L < L1(m)`** (5219
  instances) the exact `K_{m,L}` satisfies `K >= ln 2` and
  `5K >= 10 ln 2 + ln N_m`; the smallest margin `5K - need` is
  `94.816...` at `m = 8, L = 2729`.
* The affine-in-`u` step then covers all `u >= 3`: for fixed `L`,
  `(u+2)K - (u+7) ln 2 - ln N_m` has slope `K - ln 2 >= 0` and is
  nonnegative at `u = 3`; and `nu >= u+2`.
* The three points the earlier audit found failing now pass: `m = 1`,
  `L = 400`, `u = 3` has `5K = 33.436...` against `10 ln 2 + ln N_1 =
  26.18...`; `m = 2` at the crossing `L = 1517` has `B_eff = 3/16` and
  `5K = 51.50...` against `27.1...`; and `B_2(L) > 1/4` first at
  `L = 1677` (`B_2(1676) <= 1/4 < B_2(1677)` exactly), which is harmless
  because `B_eff <= 3/16` always.

The union is per class (`N_m` words, budget `2^{-(u+7)}` each, 16 classes):
`P[E3^c] <= 2^{-(u+3)}`.

## 5. Item 4: Lemma 2.4 restated, `E4'`, `E5'`, and (4.4)

**Lemma 2.4 is unconditional for the oracle.** It localises reads with the
true anchor set `{W_j}`, so no property of `Ahat` and no chain-passing
assumption is used. Re-derived display by display:

* `V° <= M° + #{corrupted at the p+r position}` pointwise (a read located at
  `0` votes the position carrying truth `p+r`; only mislocated reads, at most
  `M°`, can contribute other wrong votes), and the expected corruption count
  at that position is exactly `n/20`; likewise `G° >= C° - #{corrupted}`.
* `E[C°] >= n(p_loc - R)`: a clean true window with no spurious hit is
  located at `0`; `P(clean) = p_loc` and `P(spurious) <= R` by Markov.
* `E[M°] <= n(1 - p_loc)`: a read located at `d != 0` has no hit at origin
  `i0`, hence no clean true window.
* Hence `E[G°-V°] >= n(R_0 - R)`, `R_0 = 2 p_loc - 11/10 = 0.440443...`, and
  on `H_SM` (`R <= 1/4`) this is `>= 0.190443... n > 0.19 n`.

**`E4'`.** The oracle-located count is `Bin(n, p°)` with
`p° >= p_loc - R >= 0.52`; `D(1/2||0.52) >= 1/1250` (Pinsker, exact bound
checked), so `P[< n/2] <= exp(-n/1250)`, and `n >= 12800(u+2)` gives
`n/1250 >= (256/25)(u+2) >= 0.7(u+3) >= (u+3) ln 2`; boundary and slope
checked exactly. `P[E4'^c] <= 2^{-(u+3)}`.

**`E5'`.** `G°_r - V°_r` is a sum of independent per-read terms in `[-1,1]`;
Hoeffding at threshold `n/100` with mean `>= 0.19n` gives
`exp(-n(0.18)^2/2) = exp(-(324/625) L nu)`. The exponent comparison
`(324/625)L(u+2) >= (u+4) ln 2 + ln L` is reduced to `L = 400, u = 3` by the
`L`-derivative `(324/625)(u+2) - 1/L > 0` (checked at `u = 3`) and the
`u`-slope `(324/625)L - ln 2 > 0` (checked at `L = 400`); the boundary value
is checked exactly with rational log bounds. Union over `L` counters:
`P[E5'^c] <= 2^{-(u+4)}`.

**Nothing downstream uses the old form.** In the repaired note the only
remaining occurrences of a chain-passing hypothesis are Lemma 2.3 (an
imported audited statement about the decoder's hit span) and its use inside
Lemma 2.4, where the oracle anchor set is `{W_j}` by construction, so the
hypothesis holds trivially. Section (4.5) works on
`E1 cap E2 cap E3 cap E4' cap E5'`, on which the decoder's anchor set,
located set and votes coincide with the oracle's. The failure budget is
`2^{-(u+1)} + 3*2^{-(u+3)} + 2^{-(u+4)} = (15/16) 2^-u <= 2^-u`.

## 6. Item 5: audit items, `S451`, scope

**Every repair of the earlier audit is answered in the note.**
R-1 (interface: "not a promise-certified branch", `(P-sound)` for every truth
stated open), R-2 (Theorem S now proved rather than qualified), R-3 (the
Bernoulli reduction is cited as R-AO5), R-4 (`B_2(L) > 1/4 for L >= 1677`),
R-5 (the Bernstein denominator is repaired by Lemma 4.2a and `B_eff`),
R-6 (the `E3` union is proved), R-7 ((4.4) is now unconditional), R-8
(`484/3`), R-9 (`0.054680...`). The checker confirms the absence of
`0.054671` and `162.67` and the presence of the repaired strings. The audit's
Section 7 verifier defects are also addressed by the repair verifier: no
floating-point log decisions (only exact integer `math.prod`/`math.factorial`),
the corrected wrapping-window toy, and the budget `(15/16) 2^-u <= 2^-u`.

**`S451` still lies in `H_SM`, outside `H^(16)`.** Recomputed independently
from the literal word: `L = 451`, DNA, counts `A:334 C:33 G:83 T:1`,
primitive, `SING` with unique singleton `T` at `p = 287`, `k* = 19`
(`H^(16), H^(17), H^(18)` fail with 448, 449, 450 distinct windows; `H^(19)`
holds), `R1mult` fails at 102 vertices (max non-loop out-multiplicity 8),
`A_dag` is excluded (155 unique 9-mers, minimum exact
`W = 51023908327/933120000000 = 0.054680... > 1/20`), `Phi_16 = 2`: BEST gives
`t_w = 16`, `prod_v (outdeg-1)! = 1`, `prod_e mult(e)! = 8`, and a brute-force
enumeration of the `2^7 = 128` transition systems finds exactly 16
single-cycle ones, so both methods give `16/8 = 2` (hence `E_16^c`);
`R(S451) = 191106613061356235145671/7255941120000000000000000 = 0.026337... <= 1/4`
and the identity `R = sum_{d != 0} r_d` holds with all `r_d >= 0`; and the
competing `c`-word means are at most
`15181127029874798299/983040000000000000000 + 451 (19/20)^14 (1/60)^2 =
0.015443... + 0.061094... = 0.076537... <= 3/16`. Hence `S451 in H_SM` and it
is outside `H_SING16 = SING cap H^(16)`.

**Scope.** Theorem S is `(P-complete)` on `H_SM` only; `(P-sound)` for every
truth, `B > L`, `U \ SING` and the `R > 1/4` part of `U \ E_16` remain open
(`S_U` at `L = 2000` has `R = 241.503...`, reproduced exactly). O4 stays
**OPEN** as a leaf, and this repair upgrades no gap-map leaf.

## 7. Repairs applied

| ID | Location | Repair | Item |
|---|---|---|---|
| R1 | Section 1, notation | `q16 = 0.440215...` -> `0.440126...` (exact `(19/20)^16 = 288441413567621167681/655360000000000000000`) | 1 |
| R2 | Section 4.2, `B_m` display | inserted the direct split bound `m q^{17-m} p^{m-1} + (L-16) q^{16-m} p^m` and the comparison `q >= (16-m) p` to `B_m`; no exponent or table changes | 3 |

## 8. What this re-audit does and does not establish

* It re-derives and exactly checks the five packet items: Lemma 4.2a on
  exhaustive toys, Lemma 4.2b and class coverage, all 5219 finite-range
  exponents plus the `L1` table and the monotonicity arguments, the
  unconditional (4.4)/`E4'`/`E5'` chain, and the `S451` witness.
* It does not re-audit the imported statements of the note's Section 1 at
  their sources, the `B > L` slice, the `R > 1/4` part of `U \ E_16`, the
  `U \ SING` parts, the full slice `(P-sound)`, or any lower bound. It is not
  Lean-checked. No milestone completion and no general lower bound is
  claimed.

## Ledger

- **Question.** At exactly `eps = 1/20`, slice `B = L`, `L >= 400`, gap-map
  leaf O4: is the repair of Theorem S in
  [x10-shiftmass-506.md](x10-shiftmass-506.md) correct and complete -
  Lemma 4.2a, Lemma 4.2b and class coverage, the per-class Bernstein bound
  with `B_eff` and the cap/finite split uniformly in `L`, the unconditional
  Lemma 2.4/`E4'`/`E5'`, the audit items, `S451`, and the scope?
- **Result.** Yes, with two minor repairs. Item 1 PASS with R1 (the `q16`
  decimal); item 2 PASS; item 3 PASS with R2 (the `B_m` display step, after
  which all 5219 finite exponents, the `L1` table, the cap monotonicity and
  the limit checks are confirmed); item 4 PASS (Lemma 2.4 and (4.4) are
  unconditional, and no downstream step uses the old conditional form);
  item 5 PASS (every audit repair is answered, `S451` is rechecked in `H_SM`
  outside `H^(16)`, and O4 stays OPEN with no leaf upgraded). The statement
  is unchanged from the pre-repair note.
- **Epistemic class.** Independent re-audit with exact finite verification
  of the finite and arithmetic parts; the second-moment, cap/finite and
  unconditional-margin arguments are re-derived mathematical proofs; the toy
  enumerations are evidence for the displayed instances only. Not
  Lean-checked, no milestone completion, no lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the slice
  `B = L`; `L >= 400`; `u >= 3`; Definitions P and V; the audited imports of
  the note's Section 1 at their scopes.
- **Evidence.** Sections 2-6;
  [verify_506_x10_shiftmass_reaudit.py](verify_506_x10_shiftmass_reaudit.py)
  (`157` exact checks in blocks [A]-[G]); the repair verifier
  [verify_506_x10_shiftmass_repair.py](verify_506_x10_shiftmass_repair.py)
  run once for context (`181 recorded checks`), not as evidence;
  `python3 docs/research/verify_506_m2_gap_map.py` -> OK on the merged tree.
- **Failed approaches.** Trying to break Lemma 4.2a on small words (DNA and
  binary toys, all words, window lengths 2-4): no counterexample - the
  overlap/period case split and the `X h <= L` gap argument survive. Trying
  to find a class `m` not covered by the `h_min` table: every `m = 1..16`
  occurs and the table is attained for each. Trying to make the finite-range
  check fail: all 5219 instances pass with the smallest margin `94.8...`.
  Trying to find a downstream use of the old conditional vote bound: none
  remains.
- **Recommended next packet.** The `R > 1/4` part of `U \ E_16` (`S_U` and
  the `S_U`/`S_U'` order-16 blindness): a failure proof for every vote-based
  located decoder, or a sharper bound exploiting the joint law of the hit
  interval and the shift; then the `U \ SING` parts and the full slice
  `(P-sound)`.
- **Branch and commit.** `research/506-s50-shiftmassreaudit-20261215`,
  based on `origin/research/506-s50-shiftmassfix-20261215` with
  `origin/optimal-noisy` merged first; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.
