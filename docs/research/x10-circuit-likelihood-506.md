# Circuit-list likelihood on a sparse estimated de Bruijn graph at read-dependent order: an exact obstruction for the named family, and exact witnesses that all three remainder pieces `(T_16 \ E_16)`, `(P \ E_16)`, `(U \ E_16)` are nonempty (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4 and O5)

Status: **research note, proved here modulo the labelled audited imports of
Section 1 (the `T_16` membership of the subfamily `F_m` is modulo the
recorded `REFL` reading, exactly as for the four-marker family in the
audited record); independently audited in
[x10-circuit-likelihood-audit-506.md](x10-circuit-likelihood-audit-506.md)
(PASS with repairs R-1--R-7, applied here); not Lean-checked.** Session 50, 2026-12-13,
branch `research/506-s50-x10circ-20261213`, based on `origin/optimal-noisy`
at `8deb939c` (merge 144: [x10-remainder-506.md](x10-remainder-506.md) and
its audit, PASS with repairs R-1--R-4). This packet follows the remainder
audit's recommendation (b): attack `T_16 \ E_16` with a statistic that is
not exact spectrum recovery at a fixed order function `k(L)`, namely a
likelihood over the Eulerian circuits of a sparse estimated de Bruijn
graph `G_k` at a read-dependent order `k`, scored by the whole-read
likelihood under the 5% channel.

* **An exact obstruction for that method family (Theorem CL, proved
  here).** For the precisely defined family `CL` of Section 2
  (read-dependent order `kappa(reads)`, tensor-inversion graph estimate
  `Dhat_k` with its own certificate gate `C_B(k) L (ln 2)(u+1)` for the
  realised order, an explicit circuit list generated in canonical order
  from `G_k(Dhat_k)` and branch coins, whole-read likelihood argmax over
  the list, worst-case `O(nL)`), no branch is `(P-complete)` on `T_16`
  with gate `<= C N*` uniformly in `B >= L`, `u >= 3`, for any fixed `C`.
  The proof is a pigeonhole over an explicit subfamily `F_m subset T_16`
  (four `C` markers with `A`-runs `>= m-1`, `L = 11m`) all of whose
  members share one spectrum `D_k` for every `k <= m`: if the realised
  order exceeds `m` the family gate already exceeds `C N*` (the
  `C_B(k)` growth of Theorem C1 of the remainder note, ratio `> 10^6`
  at `m = 182` and unbounded), and if the realised order is `<= m` the
  truth must occur in a list of at most `Cap = O_{C}(L (ln L)^2)`
  explicitly materialised circuits at the gate, while `|F_m|` is
  `Theta(L^3)` rotation classes sharing that one graph; averaging over
  `F_m` bounds the mean success probability by `m * Cap / |F_m| -> 0`.
  This is **not** a general lower bound: graph estimators other than
  tensor inversion, read-guided circuit search, implicit (non-list)
  scoring, and every other non-spectrum statistic are outside the
  family and are not ruled out (Section 5 lists the exclusions
  exactly).
* **All three remainder pieces are nonempty (Theorems P-hit, U-hit,
  F_m, proved here).** The `L = 8800` word `S_P` of Section 6.1 is an
  exact member of `P \ E_16` (NP1-home by definition, `Phi_16 > 1` by
  an excursion swap), and the `L = 2002` word `S_U` of Section 6.2
  (four-marker word with one `T`) is an exact member of
  `U \ E_16`. Together with `F_m subset T_16 \ E_16` (modulo `REFL`),
  every piece of the remainder display
  `(T_16 \ E_16) u (P \ E_16) u (U \ E_16)` is now witnessed nonempty.
  No decoder on any piece is proved; leaves O4 and O5 stay **OPEN**.

**No milestone completion and no general lower bound is claimed.**
Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. No Lean, no manuscript change.

Companion finite verifier:
[`verify_506_x10_circuit.py`](verify_506_x10_circuit.py)
(standard library only; exact integer and `Fraction` arithmetic; no
randomness; no floating point in any decision or printed value).
Recorded output is in Section 9.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit
PASS, at that scope), **verified finite** (exact bounded computation;
evidence only), **open**, **conjecture** (labelled).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`M = K^{-1}` (`M(a,a) = 59/56`, `M(a,b) = -1/56`), `alpha = 59/56`,
`L >= 2`, `u >= 3` an integer, and `C_506`, `H_10`, `N*`, Definition P
and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1,
1.2, 3.2 (imported audited). `[S]` is the rotation class of the circular
word `S`. For `k >= 9`, `H^(k) = {S in H_10 : the L cyclic k-windows of
S are pairwise distinct}`, `k*(S) = min{k >= 9 : S in H^(k)}` (for
`L >= 9`), `E_k` is the order-`k` Eulerian class of
[x10-t16-506.md](x10-t16-506.md) Section 2, and `Phi_k(S)` is its BEST
count there. `T_16 = {S in RES \ H_R1 : k*(S) >= 16}` for `L >= 400`,
with `RES`, `H_R1`, `A_dag`, `SUPERLIN`, `NP1-home` as in Section 1.
`A = (H_V u H_ACAG^bal) u A_dag u H_R1`,
`P = {k* >= 16} cap (NP1-home \ A)`,
`U = {k* >= 16} cap (SUPERLIN \ [NP1-home u A])`, following the merged
decoder-half cover and the remainder note. For `m >= 182`, `L = 11m`,

```
F_m = { primitive rotation classes of words with exactly four C's,
        A-runs r_1,...,r_4 >= m-1, sum r_i = 11m-4 }.
```

- **Theorem CL (proved here modulo imports and the recorded `REFL`
  reading for `F_m subset T_16`; obstruction for the named family).**
  No branch of family `CL` (Section 2) is `(P-complete)` on `T_16`
  with gate `<= C N*(B,L,2^-u)` uniformly in `B >= L`, `L`, `u >= 3`,
  for any fixed `C`, in worst-case `O(nL)` word-RAM.
- **Corollary (proved here).** For every `16 <= k <= m`, the graph
  `G_k(D_k(S))`, `S in F_m`, has `Phi_k(S) >= |F_m| = Theta(L^3)`
  rotation classes of Eulerian circuits; in particular
  `F_m subset T_16 \ E_16` (the classes are at least two) and
  enumerating the full circuit list at the gate `n = O(L log L)`
  exceeds any fixed `O(nL)` budget for large `m`.
- **Theorem P-hit (verified finite, modulo audited definitions).**
  The literal word `S_P` of Section 6.1 (`L = 8800`, period-22 tile
  with one defect) lies in `P \ E_16`.
- **Theorem U-hit (verified finite, modulo audited definitions).**
  The literal word `S_U` of Section 6.2 (`L = 2002`, four-marker word
  `m = 182` with `A -> T` at position `7m`) lies in `U \ E_16`.
- **Census (verified finite).** Binary `L = 17, 18`: every word with
  `k* >= 16` (272, resp. 396) lies in `E_15 cap E_16` (verifier [C];
  the `L = 19, 20` rows are imported audited finite evidence). Marker
  `Phi_16` at `m = 182` equals `608448505/2` exactly (verifier [F]).

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`; the
estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM
`O(nL)` for `n >= 1` including preprocessing and output). This packet
works in the `X10'` slice `h = L` for soundness, as every audited
predecessor does; gap-map leaves O4 and O5
([m2-gap-map-506.md](m2-gap-map-506.md) Sections O4, O5) are the decoder
remainder at `B = L` and its slice `(P-sound)`.

### 1.1 Imports used in proofs

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-P) | Definition P, Definition V, `C_506`, `H_10`, `N*` | composition3 Sections 1, 1.2, 3.2 + [audit](composition3-audit-506.md) | imported audited |
| (I-YARD) | `N*` monotone in `B`; `10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)` | composition3 `X5`(1)(3) via t16 Section 1.1 | imported audited |
| (I-DEF) | `H_10`, `RES`, `A_dag` (with weight `W`), `H_V`, `H_ACAG^bal` (`L>=1600`), `NP1-home` (`L>=2000`: `S_x = V_{x mod p}` off at most one position, `V` of minimal cyclic period `p`, `p|L`, `2p<=L`, `p<=H_max=sqrt(L/lnL)`), `SUPERLIN = SING u C2odd u C3neq u REFL` (`SING` = a letter of multiplicity 1), `H_R1`/`R1mult` (multiplicity reading), `COVER_anchor` | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Sections 2, 5.2 + reaudit PASS; [x10-decoder-506.md](x10-decoder-506.md) Section 2; [x10-decoder-half-506.md](x10-decoder-half-506.md) Sections 0.3, 2, 5.3 | imported audited definitions |
| (I-T16) | `E_k` classes, Proposition 2.1 (`E_k subset E_{k+1}`), Theorem E16 branch (tag 20, slice `(P-sound)` on `E_16`), remainder display after audit repair R1 | [x10-t16-506.md](x10-t16-506.md) + [audit](x10-t16-audit-506.md) PASS with repairs R1-R8 (applied) | imported audited |
| (I-REM) | remainder display `H_10 \ VC'' = (T_16\E_16) u (P\E_16) u (U\E_16)` disjoint; `P cap E_16`, `U cap E_16`, `E_16 cap T_16 \ E_15` nonempty | [x10-remainder-506.md](x10-remainder-506.md) + [audit](x10-remainder-audit-506.md) PASS with repairs R-1..R-4 (applied) | imported audited |
| (I-FE) | order-`k` inversion lemma: `Var(T_c) <= k^2 alpha^{2k}/L`, `|T_c| <= alpha^k`, Bernstein at deviation `1/(2L)`, gate `n >= C_B(k) L (ln2)(v+2k+1)` with `C_B(k) = 8k^2 alpha^{2k} + (8/3) alpha^k` | [x10-t16-506.md](x10-t16-506.md) Lemma 3.1 + audit | imported audited |
| (I-EUL) | Theorem U (adjacent-swap criterion, primitive form), BEST count interpretation `Phi` (`Phi=1` iff unique circuit when a primitive circuit is present) | [x10-euler-506.md](x10-euler-506.md) Sections 2, 2.3, 6.1 + [audit](x10-euler-audit-506.md); connectivity in [x10-euler-conn2-506.md](x10-euler-conn2-506.md) | imported audited; Theorem U unconditional |

The recorded readings (remainder note Section 1.1, audit repair R-3):
no definition of `REFL`, `C2odd` or `C3neq` is proved in the repository;
exclusion of `F_m` words from `SUPERLIN` uses the recorded readings
(`C2odd` a count-`2` letter, `C3neq` a count-`3` letter, `REFL` a
three-marker letter; `F_m` counts are `11m-4, 4, 0, 0`, none in
`{1,2,3}`). Theorem CL's use of
`F_m subset T_16` is modulo this reading, exactly as the audited
four-marker membership is. Theorems P-hit and U-hit do not depend on
any reading (`S_P` is in `NP1-home` outright; `S_U` is in `SING`
outright).

## 2. The family `CL`: read-dependent order, circuit list, likelihood

**Definition (family `CL`).** Fix an integer `u >= 3` (the exponent at
which the branch is run; Definition P quantifies over every `u >= 3`, so
the obligation holds at each, and the proof of Theorem CL instantiates
`u = 3`) and constants `C, T_0 >= 1`. A branch is in `CL(C,T_0)` if, on
input `(n,L,Y_1..Y_n)` (it knows neither `h` nor `B`; coins `omega` are
independent of the reads and of the truth), it proceeds as follows.

1. **Order selection.** It computes a realised order
   `kappa = kappa(Y_1..Y_n, omega) in {9,...,L}` (arbitrary measurable
   function of the reads and coins; abstain if outside this range).
   The order may depend on the reads in any way; this is the point at
   which `CL` escapes the coupling argument of Theorem C1 of the
   remainder note (echoing its Section 5.4 scope statement).
2. **Graph estimate.** It computes `Dhat_kappa` by tensor inversion at
   order `kappa`: for each `kappa`-mer `c`,
   `Dhat_c = round( L * (1/n) sum_j T_c(Y_j) )` with `T_c` as in
   (I-FE) (dense `4^kappa` tensor passes, or the sparse
   support-restricted evaluation of the same per-coordinate formula,
   are both allowed; restriction changes only the union-bound
   exponent constant, which is absorbed in the gate stipulation
   below). It abstains unless `n >= C_B(kappa) L (ln 2)(u+1)`, the
   realised-order gate. (This stipulation is the repair-R1 form of
   Theorem C1's family definition, applied pointwise to the realised
   `kappa`: the branch's own certificate gate is at least the
   per-coordinate Bernstein term of (I-FE).)
3. **Explicit circuit list.** If `G_kappa(Dhat)` is not Eulerian
   (indeg = outdeg on its support, weakly connected), abstain.
   Otherwise enumerate its Eulerian circuits up to rotation in a
   canonical order determined by `(Dhat, omega)` alone (the graph and
   the coins; in particular not by the reads beyond `Dhat`), and
   materialise the list as explicit candidate words of length `L`.
   Let `M` be the list length produced on this input.
4. **Likelihood scoring.** Score each listed candidate `W` by the
   exact whole-read likelihood `prod_j q_W(Y_j)` under the 5%
   channel (`q_W` the read law at `h = L`), and output an argmax
   (ties by list order / coins), with the branch's certificate
   (in particular verified output, if any, is a listed candidate).
   If the list is empty, abstain.
5. **Time.** Worst-case word-RAM work `<= T_0 nL` on every input
   (`n >= 1`), words of `Theta(log(nL))` bits as in the target `T`.
   Materialising one explicit length-`L` candidate word costs at
   least `L / (2 w)` word writes, where `w <= w_0 ceil(log2(nL+2))`
   is the word size in bits for a model constant `w_0`; hence every
   `CL(C,T_0)` branch satisfies, for a constant `W_CL` depending only
   on `(T_0,w_0)`,

   ```
   M <= W_CL * n * ceil(log2(nL+2))        (*)
   ```

   on every input. We call the right side at the gate the list cap
   `Cap`.

A branch in `CL` is `(P-complete)` on a home class `H` with gate
`<= C N*` if for every `S in H`, `B >= L`, `u >= 3` as in Definition P
(at the branch's exponent) and every `n >= N_q(B,L,u)` the branch
returns a verified rotation of `S` with probability `>= 1 - 2^-u`.

**What `CL` includes.** Read-dependent order choice (arbitrarily
clever use of the reads to pick `kappa`, including distinguishing
`S_m` from `rev S_m` before choosing `kappa`); sparse tensor
inversion; likelihood scoring that uses the full read law beyond
`Dhat` to choose among listed circuits (so the Theorem C1 coupling
does not apply). What it excludes is listed in Section 5.

## 3. The subfamily `F_m`: one spectrum for every `k <= m`

Fix `m >= 182`, `L = 11m`. A word in `F_m` (before passing to rotation
classes) has exactly four `C`'s and `A`-runs `r_1,r_2,r_3,r_4 >= m-1`
with `sum r_i = 11m-4` (the `C`-to-`C` `A`-run lengths in cyclic
order); the original four-marker word `S_m` of the audited record is
the member with runs `(m-1,3m-1,6m-1,m-1)`. Letter counts are
`A:11m-4, C:4, G:0, T:0` for every member.

**Lemma 3.1 (common spectrum; proved here).** *For every
`2 <= k <= m`, every word of `F_m` (primitive or not) has the same
cyclic `k`-spectrum `D^{(k)}`: `D^{(k)}(A^k) = 11m-4k`, and
`D^{(k)}(A^j C A^{k-1-j}) = 4` for `0 <= j <= k-1`, and no other
`k`-mer occurs.*

*Proof.* Consecutive `C`'s are at cyclic distance `r_i+1 >= m >= k`,
so a length-`k` cyclic window contains at most one `C`. If it
contains none it is `A^k`; the number of all-`A` windows is
`sum_i (r_i-k+1) = (11m-4) - 4(k-1) = 11m-4k` (each run of length
`r_i` contributes `r_i-k+1`). If it contains a `C` at offset `j`, it
is `A^j C A^{k-1-j}`; for each of the four `C`'s the neighbouring
runs have length `>= m-1 >= k-1 >= max(j,k-1-j)`, so exactly one
window per `C` per offset `j` occurs: count `4`. These exhaust all
`L` windows. `[]`

**Lemma 3.2 (`F_m subset T_16`; proved here modulo the recorded
`REFL`/`C2odd`/`C3neq` readings).** *Every primitive class in `F_m`
lies in `T_16`.*

*Proof.* `k* >= 16`: `A^15` occurs (every run has length
`>= m-1 >= 181`), so the 15-windows are not pairwise distinct.
Not in `A_dag`: every 9-window is `A^9` (count `> 1`) or
`A^j C A^{8-j}` (count exactly `4`, one per `C`, since runs are
`>= 181 >= 8`); there is no unique 9-mer, while `A_dag` requires one.
Not in `H_R1`: in `G_9` the vertex `A^8` has the non-loop out-edge
`A^8 C` with multiplicity `4 > 1`, so `R1mult` fails. Not in `H_V`
either: `H_V` contains `(H)` at `L >= 100`, and `(H)` fails, because
`W_1(S) >= (11m-4) - 4k_a > L/10` (each run `r_i` contributes at
least `r_i-k_a` positions with `H_{k_a}(x,1) = 0`, and
`k_a = ceil(ln L) <= 11m/10` by the `ln y <= y/10-1` bound of the
remainder note's Theorem C2 repair; then
`11m-4-44m/10 = 33m/5-4 > 11m/10` for `m >= 1`). Note that the
`R1` conjunct of `H_V` is the distinct-edge reading of
[full-read-dispatch-506.md](full-read-dispatch-506.md), which `F_m`
in fact satisfies (every `8`-mer of the support has at most one non-loop
out-edge), so the multiplicity failure alone would not exclude `H_V`. Not in
`H_ACAG^bal`: its `C`-block has length `ceil(L/8) >= 251` whereas
every `C`-run here has length `1`. Not in `NP1-home`: if
`S_x = V_{x mod p}` off at most one position with `p | L`, `2p <= L`,
`p <= H_max`, then either `V` contains a `C` at some residue `r`, in
which case `S` has `C` at every position `== r (mod p)` except
possibly the single defect position, i.e. at least `L/p - 1` positions
(`p^2 <= L/ln L` gives `(L/p)^2 >= L ln L > 25` for `L >= 2002`, since
`ln L > 10 ln 2 > 69/10`), contradicting `#C = 4`; or `V` contains no
`C`, in which case `S` differs from the periodic word at all four
`C` positions, more than the one allowed defect. Not in `SUPERLIN`
under the recorded readings: the counts `11m-4, 4, 0, 0` have none in
`{1,2,3}`. Primitivity is part of `F_m`, so the word is in `H_10` by
(I-SPEC) at its own length, and `RES \ H_R1` by the exclusions above.
`[]`

**Lemma 3.3 (count; proved here).** *The number of primitive rotation
classes in `F_m` satisfies*

```
|F_m| >= C(7m+3,3)/4 - (6m+1) >= 12 m^3   (m >= 182).
```

*Proof.* Linear representatives starting at a distinguished `C`
(position 0) are run vectors `(r_1..r_4)`, `r_i >= m-1`,
`sum r_i = 11m-4`; with `y_i = r_i-(m-1) >= 0`, `sum y_i = 7m`, there
are `C(7m+3,3)` of them (stars and bars). Each rotation class has at
most four such representatives (choose which `C` sits at position
0), so the number of classes (primitive or not) is at least
`C(7m+3,3)/4`. Imprimitive classes: if the minimal period repeats
the word `t >= 2` times, then `t | #C = 4`, so `t in {2,4}`; `t = 4`
forces all runs equal (one class); `t = 2` forces runs
`(a,b,a,b)` with `2(a+b) = 11m-4`, at most `(11m-4)/2 <= 6m` choices
of `(a,b)`. Hence imprimitive classes number at most `6m+1`, and
subtracting gives the bound. The final inequality is
`C(7m+3,3)/4 >= (7m)^3/24` and `343m^3/24 - (6m+1) >= 12m^3` for
`m >= 2`. `[]`

Consequently, for `16 <= k <= m` and `S in F_m`, every class in `F_m`
spells an Eulerian circuit of the single graph `G_k(D^{(k)})`, these
classes are distinct, and `Phi_k(S) >= |F_m| >= 2` (each primitive
class contributes `1` to the BEST sum (I-EUL); other circuits contribute
positively). In particular `S notin E_k`, and
`F_m subset T_16 \ E_16` (at `k = 16`). The matching upper bound is
immediate, `|F_m| <= C(7m+3,3) = O(m^3)` (each class has at least one
linear representative), so `|F_m| = Theta(L^3)`.

## 4. Theorem CL: the obstruction

**Theorem CL.** *For every fixed `C`, no branch of `CL(C,T_0)` (any
`T_0`) is `(P-complete)` on `T_16` with gate `<= C N*` uniformly in
`B >= L` and `u >= 3`. (Modulo the recorded `REFL`-family readings
for `F_m subset T_16`, Lemma 3.2.)*

*Proof.* Suppose such a branch exists; fix its constants `C, T_0, W_CL`.
Take `u = 3`. Choose integers `m` satisfying:

(i) `m >= 182`;
(ii) for every `k > m`, `C_B(k) L (ln 2)(u+1) > n_0`, where
    `L = 11m` and `n_0 = ceil(C N*(L,L,2^-3))`;
(iii) `m * Cap(n_0,L) / |F_m| < 7/8`, where `Cap` is the right side
    of `(*)` at `(n_0,L)`.

Such `m` exist: for (ii), `C_B(k)` is increasing in `k` (each term
`8k^2 alpha^{2k}` and `(8/3)alpha^k` increases, since
`alpha^2 > 11/10 > 1`), so it suffices to check `k = m+1`;
`C_B(m+1) >= 8(m+1)^2 alpha^{2m+2} >= 8(m+1)^2 (11/10)^{m+1}
>= 8(m+1)^2 (1 + (m+1)/10)` (Bernoulli), `ln 2 > 69/100` (verifier
[H]), and by (I-YARD)
`n_0 <= 15000 C L (3 + ln L) + 1 <= (15000C+1) L (3+ln L)`; the ratio
is at least a `C`-constant times `(m+1)^2 (m+1)/(3+ln(11m))`, which
tends to infinity because `ln(11m) <= 2 sqrt(11m)` (from
`ln y <= y-1` at `y = sqrt(11m)`) while the numerator is
`Theta(m^3)`. (Verifier [A] checks the ratio already exceeds `10^6`
at `m = 182` against the `15000 L(3+lnL)` bound.) For (iii),
`n_0 <= (15000C+1)L(3+lnL)` gives
`ln(n_0 L) <= ln(15000C+1) + 2 ln L + ln(3+lnL) <= B_C ln L` for
`L >= 2002` (where `ln L > 69/10 > 2`, so `ln(3+lnL) <= ln L`), with
`B_C` depending only on `C`; hence
`Cap <= W_CL n_0 (1 + log2(n_0L)) <= W'_C L (ln L)^2` for a constant
`W'_C`. Then with Lemma 3.3,

```
m * Cap / |F_m| <= (11 W'_C / 12) * (ln(11m))^2 / m -> 0,
```

because `ln(11m) <= 4 (11m)^{1/4}` (again `ln y <= y-1`), so
`(ln(11m))^2/m <= 16 sqrt(11)/sqrt(m)`. Choose `m` large.

Fix such an `m`, `L = 11m`, `n_0` as above. Note
`n_0 >= N_q(L,L,3)` (since `N_q <= C N* <= n_0` at `B = L`), so
`(P-complete)` on `T_16` would give, for every `S in F_m` (Lemma 3.2,
modulo the readings),

```
p_S := Pr[branch returns a verified rotation of S at n_0] >= 7/8.  (1)
```

We show the average of `p_S` over `F_m` is `< 7/8`, a contradiction.
Fix `S in F_m`. On the event that the branch returns a verified
rotation of `S`, the returned word is a listed candidate (family
step 4). Let `k` be the realised order. If `k > m`, step 2 abstains
at `n_0` by (ii). So `k <= m`. A listed candidate `[S]` spells a
circuit of `G_k(Dhat_k)`, hence `D_k(S) = Dhat_k`; by Lemma 3.1
`D_k(S) = D^{(k)}`, so `Dhat_k = D^{(k)}` and, the canonical list
order being determined by `(Dhat, omega)`, `[S]` lies in the fixed
list `List_k(D^{(k)}, omega)`. Therefore

```
(returned [S])  subset  { kappa <= m } cap { [S] in List_kappa(D^{(kappa)}, omega) }.
```

Now sum over `S in F_m` and take expectations (all sums finite;
`omega` is independent of the reads and the truth). For fixed
`omega` and `9 <= k <= m`,

```
sum_{S in F_m} Pr_reads[returned [S] and kappa = k]
  <= sum_{S in F_m} Pr_reads[kappa = k] * 1{[S] in List_k(D^{(k)},omega)}
  <= |F_m cap List_k(D^{(k)},omega)| <= Cap,
```

the first inequality because the event implies `kappa = k` and the
deterministic indicator `[S] in List_k(D^{(k)},omega)` (the reads
enter only through the event `[S] in List_kappa`, which given
`(k,omega)` does not depend on the reads); the last because the
materialised list at `(n_0,L)` has at most `Cap` entries by `(*)`.
Summing over the at most `m` values of `k` and over `omega`,

```
sum_{S in F_m} p_S <= m * Cap,     average_S p_S <= m Cap/|F_m| < 7/8
```

by (iii). Some `S* in F_m` has `p_{S*} < 7/8`, contradicting (1). `[]`

**Corollary (full-list enumeration horn).** *At `n_0` as above, for
large `m` the full circuit list of `G_16(D^{(16)})` has
`Phi_16 >= |F_m| > Cap` entries (Section 3), so a branch that
materialises the full list violates its `O(nL)` budget at the gate
before any scoring; and a branch that materialises only a truncated
canonical list loses the truth on the average over `F_m` by the
proof above. Either way the family fails; the two horns are the
`k <= m` and `k > m` cases made computational.*

## 5. Exact scope: what is not ruled out

Theorem CL rules out exactly the family `CL` of Section 2. It does
**not** rule out, and no claim is made about:

1. estimators whose certificate is not the realised-order gate
   `C_B(k) L (ln2)(u+1)` (e.g. empirical noisy-frequency thresholding,
   consensus/alignment stitching of a de Bruijn graph, or any estimator
   whose `Dhat_k` is not certified at that gate); the proof of Theorem CL
   uses the gate stipulation and the canonical list form, not tensor
   inversion itself, so a non-tensor estimator keeping both is covered;
2. circuit search guided by the reads (likelihood-guided beam/branch
   search, dynamic programming over circuits, or any enumeration
   order depending on the reads beyond `Dhat_k`) — the canonical-order
   stipulation in step 3 is essential to the pigeonhole;
3. implicit scoring over all circuits without materialising an
   explicit list (the cap `(*)` comes from explicit materialisation,
   which is the suggested method's "short list");
4. branches whose promise class excludes `F_m` (they are then not
   `(P-complete)` on all of `T_16`, which is the statement at issue);
5. any statistic that is not of circuit-list form (alignment/lag
   statistics beyond `(H)`, whole-read maximum likelihood over all
   words, and so on).

In particular Theorem CL is not a general lower bound, does not
combine with Theorem C1 into one, and leaves open whether some
estimator outside `CL` decodes `T_16 \ E_16` at `O(nL)` and
`<= C N*`. The escape routes named in the remainder note (Section
5.4) remain open except for the circuit-list route as defined here.

## 6. Exact witnesses that `P \ E_16` and `U \ E_16` are nonempty

These are finite exact computations (verifier [G], [U]) on literal
words, modulo the audited definitions (I-DEF). They show the second
and third remainder pieces genuinely survive the `E_16` subtraction;
no `O(nL)` decoder for either piece is proved here.

### 6.1 Theorem P-hit: `S_P in P \ E_16` at `L = 8800`

Let `V = ACGTACGTACGTACGTACGTAC` (length 22) and
`S_P(i) = V_{i mod 22}` for `i != 0`, `S_P(0) = G` (so `S_P` differs
from the period-22 word in exactly the one position `0`, where
`V_0 = A`).

* `S_P` is in `NP1-home`: `22 | 8800`, `2*22 = 44 <= 8800`, `V` has
  minimal cyclic period 22 (no proper divisor `1,2,11` is a period;
  verifier [G]), one defect position, and
  `22 <= sqrt(8800/ln 8800)` because
  `22^2 ln 8800 < 484 * 14 ln 2 < 484 * 98/10 = 4743.2 <= 8800`
  (using `8800 < 16384 = 2^14` and `ln 2 < 7/10`, verifier [H]).
  `S_P` is primitive (divisor check, verifier [G]).
* `S_P` is not in `A`: `R1mult` fails in `G_9` at the vertex
  `CGTACGTA` (non-loop out-multiplicity `1600 > 1`), so not in
  `H_R1`; the distinct-edge `R1` conjunct of `H_V` fails too, at the
  vertex `GTACGTAC` (two distinct non-loop out-edges), so not in `H_V`
  at `L >= 100`; `S_P` has exactly 8 unique cyclic 9-mers, each of anchor
  weight `> 1/20` (minimum `3351812481422977/503884800000000`, verifier
  [G]), so not in `A_dag`; its cyclic letter-run count exceeds 4
  (verifier [G]), whereas `H_ACAG^bal` words have at most 4 cyclic
  runs, so not in `H_ACAG^bal`.
* `k* >= 16`: the 15-windows repeat (verifier [G]).
* `S_P notin E_16`: in `G_16(D_16(S_P))`, at the vertex
  `CGTACGTACGTACGT` (occurrences starting at positions `1, 5, ...`),
  swapping the first two excursions in the rotation starting at
  position 1 gives an Eulerian circuit with the same 16-mer multiset
  (verifier [G] checks the multiset equality) whose spelled word is
  not a rotation of `S_P` (not a substring of the doubled word).
  Hence `Phi_16(S_P) > 1` by (I-EUL).

So `S_P in P \ E_16`, proving Theorem P-hit. (Contrast Theorem A1 of
the remainder note: `AC`-periodic with a fresh defect letter has
`Phi_16 = 1`; the period-22 tile here has two distinct excursion
blocks at the witness vertex, which is what breaks uniqueness.)

### 6.2 Theorem U-hit: `S_U in U \ E_16` at `L = 2002`

Let `S_U` be the four-marker word at `m = 182` (`C` at
`{0,182,728,1820}`, `A` elsewhere, `L = 2002`) with the single change
`A -> T` at position `7m = 1274` (inside the longest `A`-run). Letter
counts: `A:1997, C:4, T:1, G:0`.

* `S_U in SUPERLIN` via `SING`: `T` has multiplicity 1 (no reading
  needed). `S_U` is primitive (verifier [U]).
* Not in `NP1-home`: for every divisor `p` of `2002` with `2p <= L`,
  the minimum number of defects from a `p`-periodic word exceeds 1
  (verifier [U] computes, per residue class mod `p`, size minus
  largest letter count, summed over classes; this is stronger than
  restricting to `p <= H_max`).
* Not in `A`: `R1mult` fails (maximum non-loop out-multiplicity 5,
  verifier [U]), so not `H_R1`; the distinct-edge `R1` conjunct of
  `H_V` fails too (two distinct non-loop out-edges at `A^8`), so not
  `H_V`; the 9 unique 9-mers (the windows containing `T`) have minimum
  anchor weight `1177/36 > 1/20`, so not `A_dag`; every `C`-run has
  length 1 `< ceil(2002/8) = 251`, so not `H_ACAG^bal`.
* `k* >= 16`: the 15-windows repeat (verifier [U]).
* `S_U notin E_16`: at the vertex `C A^14` (occurrences at the four
  `C` positions), swapping the first two excursions in the rotation
  starting at position 0 is an Eulerian circuit (same 16-mer
  multiset, verifier [U]) spelling a non-rotation (it moves one `A`
  across the `C` at position 0 into the following run, changing the
  cyclic gap multiset; `T` is far from both swapped `C`'s and does
  not restore rotational equality, as checked on the literal).

So `S_U in U \ E_16`, proving Theorem U-hit. Since `S_U` is in
`SUPERLIN` outright, no `REFL` reading is involved.

## 7. Finite census and the marker values

All items are exact finite computations (verifier [B]-[F]); the
`L = 19, 20` binary rows are imported audited finite evidence from
the t16 audit, not recomputed here.

* **BEST validation.** The verifier's BEST determinant agrees with
  the Theorem-U adjacent-swap predicate on all 2,898 primitive
  binary words `L = 4..9` at orders `2..4` (verifier [B]).
* **Binary census.** `L = 17`: 272 primitive words with `k* >= 16`,
  all in `E_15 cap E_16`; `L = 18`: 396, same (verifier [C]). At
  these lengths the frontier is empty; `SHORT` is the scheduled
  decoder below 400 in any case.
* **Marker at `m = 16`** (`L = 176`): primitive in both orientations,
  `k* = 95` (94-windows repeat, 95 distinct), and
  `Phi_15 = 273819/4`, `Phi_16 = 246905/4`, `Phi_17 = 333/2`
  (verifier [D], reproducing the t16 recorded values). Note
  `Phi_16 = C(115,3)/4` exactly: at order 16 the circuits are the
  run compositions with runs `>= 15`, counted by Lemma 3.1's
  spectrum.
* **Marker at `m = 182`**: `Phi_16 = 608448505/2` exactly (verifier
  [F]), exceeding the subfamily count `C(1277,3)/4 = 173129275/2`.
  The full order-16 circuit list at `L = 2002` therefore has over
  `3 x 10^8` rotation classes, against a gate budget
  `n_0 L` with `n_0 = O(L log L)`.
* **Subfamily spectra.** Five deterministic run vectors at `m = 16`
  (every `k = 9..16`) and five at `m = 182` (`k = 9, 16, 182`) check
  Lemma 3.1's formula exactly, with no unique 9-mer and `R1mult`
  failure (verifier [E]); the general `m` statement is Lemma 3.1's
  proof, not the samples.

## 8. The exact remainder after this packet

At `B = L`, `L >= 400`, the audited display (I-REM) stands:

```
H_10 \ VC'' = (T_16 \ E_16) u (P \ E_16) u (U \ E_16)   (disjoint),
```

and now every piece is witnessed nonempty: `F_m subset T_16 \ E_16`
for `m >= 182` (modulo the recorded readings, Lemma 3.2 and the
`Phi_16 >= |F_m|` count of Section 3), `S_P in P \ E_16`
(Theorem P-hit), `S_U in U \ E_16` (Theorem U-hit). Precisely:

1. **`T_16 \ E_16`**: open. Theorem CL rules out the `CL` family
   (read-dependent order + tensor-inversion graph + canonical
   explicit circuit list + likelihood argmax); Theorems C1/C2 of the
   remainder note rule out exact-recovery `k(L)` branches and
   alignment. Closing it needs a statistic outside all three named
   families (Section 5) with a slice `(P-sound)` certificate at
   `O(nL)` and gate `<= C N*`.
2. **`P \ E_16` and `U \ E_16`**: open at the same scope as before
   (NP1-home slice soundness; SUPERLIN pair decoders only at
   `O(nL log L)`), and now known nonempty as differences, not only
   as intersections with `E_16`.
3. **Full `(P-sound)` for `B > L`**: unchanged, open.

No gap-map leaf changes status: O4 and O5 stay **OPEN** (this note
is not merged into the gap map, and merged notes are not edited).

## 9. Finite verifier

`python3 docs/research/verify_506_x10_circuit.py` (standard library
and `fractions.Fraction` only; exact integer/`Fraction` arithmetic;
no randomness; no floating point in any decision or printed value).
It checks:

* [H] `ln 2 in (69/100, 7/10)` by the `atanh(1/3)` series with
  geometric tail; `ln(2002) < 77/10`, `ln(8800) < 98/10` from integer
  powers of 2.
* [A] `K M = I` at `eps = 1/20`; `alpha^2 > 11/10`; `C_B` increasing
  at checked points; the `m = 182`, `k = m+1` gate/`N*` lower bound
  exceeds `10^6` (exact Fraction, 655-digit numerator).
* [B] BEST `Phi == 1` iff Theorem-U swap-unique on 2,898 primitive
  binary cases (`L = 4..9`, orders `2..4`).
* [C] Binary census `L = 17, 18`: counts 272, 396 with `k* >= 16`,
  all with `Phi_15 = Phi_16 = 1`.
* [D] Marker `m = 16`: primitive both orientations, `k* = 95`,
  `Phi_15/16/17` recorded values reproduced exactly, order-16
  excursion-swap witness at `C A^14`.
* [E] Subfamily samples at `m = 16` (all `k = 9..16`) and `m = 182`
  (`k = 9,16,182`): `D_k` equals Lemma 3.1's formula, counts, no
  unique 9-mer, `R1mult` failure; composition counts
  `C(7m+3,3)` and the primitive-class lower bounds.
* [F] Marker `m = 182`: `Phi_16 = 608448505/2` exactly, exceeding
  `C(1277,3)/4`.
* [G] `S_P` at `L = 8800`: V period/minimality, one defect,
  `p <= H_max` arithmetic, primitivity, `R1mult` failure (max 1600),
  8 unique 9-mers with minimum weight
  `3351812481422977/503884800000000 > 1/20`, run count `> 4`,
  15-window repeat, order-16 excursion-swap witness at
  `CGTACGTACGTACGT`.
* [U] `S_U` at `L = 2002`: primitivity, `T`-count 1, 9 unique 9-mers
  with minimum weight `1177/36 > 1/20`, `R1mult` failure, `C`-runs
  `1 < 251`, `> 1` defect from every `p`-periodic word for `p | L`,
  15-window repeat, order-16 excursion-swap witness at `C A^14`.
* [R] Normalized ratios `|F_m|/(m L (ceil log2 L)^2) > 1` at
  `m = 182` and strictly increasing at `m = 1000, 10000` (finite
  evidence for the analytic limit in Theorem CL).

Recorded output 2026-12-13:

```
[ok] [H] ln2 in (69/100,7/10) by atanh(1/3) series with exact geometric tail
[ok] [H] ln(2002) < 11 ln2 < 77/10 and ln(8800) < 14 ln2 < 98/10 (integer powers of 2)
[ok] [A] K M = I exactly at eps=1/20
[ok] [A] alpha^2 > 11/10 and C_B(k) strictly increasing at checked points (exact Fractions)
[ok] [A] gate/N* lower bound at m=182, k=m+1 exceeds 10^6 (exact Fraction, numerator 655 digits)
[ok] [B] BEST Phi==1 iff swap-unique on 2898 primitive binary cases L=4..9, orders 2..4
[ok] [C] binary L=17: 272 primitive words with k*>=16, all with Phi15=Phi16=1 (exact BEST)
[ok] [C] binary L=18: 396 primitive words with k*>=16, all with Phi15=Phi16=1 (exact BEST)
[ok] [D] m=16 marker: primitive both orientations, k*=95 (94-windows repeat, 95 distinct; monotonicity)
[ok] [D] m=16 marker Phi_15 = 273819/4 (exact BEST, recorded value reproduced)
[ok] [D] m=16 marker Phi_16 = 246905/4 (exact BEST, recorded value reproduced)
[ok] [D] m=16 marker Phi_17 = 333/2 (exact BEST, recorded value reproduced)
[ok] [D] m=16 marker order-16 excursion-swap witness at CA^14 is a non-rotation Eulerian circuit
[ok] [E] m=16 subfamily samples (5 run vectors): counts C=4, D_k = common formula for every k=9..16, no unique 9-mer, R1mult fails
[ok] [E] m=182 subfamily samples (5 run vectors): D_k = common formula for k=9,16,182 (=m), no unique 9-mer, R1mult fails
[ok] [E] m=16: linear run compositions C(7m+3,3)=246905; primitive rotation classes >= C/4-(6m+1) = 246517/4 (imprimitive classes <= 6m+1)
[ok] [E] m=182: linear run compositions C(7m+3,3)=346258550; primitive rotation classes >= C/4-(6m+1) = 173127089/2 (imprimitive classes <= 6m+1)
[ok] [E] m=182 primitive-class lower bound exceeds 80,000,000
[ok] [F] m=182 marker Phi16 = 608448505/2 (exact BEST); exceeds subfamily class count C(1277,3)/4 = 173129275/2
[ok] [G] P witness L=8800 (V period 22, one defect at 0): primitive, NP1-home arith., R1mult fails (max 1600 at CGTACGTA), 8 unique 9-mers minW=3351812481422977/503884800000000 > 1/20, >4 runs, 15-windows repeat, order-16 excursion swap at CGTACGTACGTACGT is a non-rotation => in P\E16
[ok] [U] U witness L=2002 (marker m=182, T at 7m): primitive, SING (T count 1), min anchor weight 1177/36 > 1/20 over 9 unique 9-mers, R1mult max 5, C-runs 1 < 251, >1 defect from every p-periodic word (NP1 excluded), 15-windows repeat, order-16 excursion swap at CA^14 non-rotation => in U\E16
[ok] [R] normalized |F_m|/(m*L*(ceil_log2 L)^2) at m=182,1000,10000: 173127089/88176088 > 1 and strictly increasing (finite evidence; analytic limit in note)
all checks passed (22 recorded checks)
```

## 10. Limitations and failed approaches

* **The suggested circuit-list route, as defined in `CL`, does not
  close `T_16 \ E_16`.** At every order `k <= m` the marker
  subfamily's graph has `Theta(L^3)` circuits sharing one spectrum;
  at every order `k > m` the tensor-inversion gate exceeds any fixed
  multiple of `N*`. Increasing the order does eventually make
  `Phi_k = 1` (at `k >= k*`, e.g. `Phi_100 = 1` at `m = 16` in the
  imported record), but only at orders whose gate is already
  astronomically over budget.
* **Escapes not ruled out** (Section 5): non-tensor graph estimation,
  read-guided circuit search, implicit circuit scoring. Each changes
  the family definition in a load-bearing place; whether any of them
  admits an `O(nL)` certificate is open and is not conjectured here.
* **No decoder for `P \ E_16` or `U \ E_16`.** Theorems P-hit/U-hit
  are nonemptiness witnesses only. In particular the NP1-home
  folding branch's slice `(P-sound)` remains open, and the SUPERLIN
  pair decoders remain superlinear (`O(nL log L)`).
* **The gate stipulation is part of the family.** Theorem CL follows
  the audited Theorem C1 convention (repair R-1): branches in the
  family carry the per-coordinate Bernstein gate for their realised
  order. A branch that estimates `D_k` at large `k` below that gate
  by an uncertified method is outside `CL`; this note neither proves
  nor disproves that such estimation can support a decoder.
* **REFL caveat.** Lemma 3.2 (`F_m subset T_16`) is modulo the
  recorded `REFL`/`C2odd`/`C3neq` readings, as in the audited record.
  Theorem CL's home-class contradiction therefore inherits that
  caveat; Theorems P-hit/U-hit do not.
* **Audited, not re-audited after these repairs.** The independent audit
  [x10-circuit-likelihood-audit-506.md](x10-circuit-likelihood-audit-506.md)
  (PASS with repairs R-1--R-7, applied here) recomputed every finite value
  with its own code; the repaired version is not re-audited. The
  swap-test implementation is validated against BEST on 2,898 small
  cases (verifier [B]); the `L = 8800` and `L = 2002` witness checks and
  the `Phi_16` value at `m = 182` are finite computations on literals,
  not kernel-checked.
* Exactly `eps = 1/20`; no Lean, no manuscript change, no milestone
  completion, no general lower bound.

## Ledger

- **Question.** For #506 milestone 2 at exactly `eps = 1/20`, gap-map
  leaves O4/O5 (the `X10'` decoder remainder at `B = L` and its slice
  `(P-sound)`), after the remainder packet and its audit: can
  `T_16 \ E_16` be attacked by a likelihood over the Eulerian
  circuits of a sparse estimated de Bruijn graph `G_k` at a
  read-dependent order `k` (chosen from the reads, not from `L`),
  with input-linear reads (`C_0` independent of `L`), worst-case
  `O(nL)` time (including bounding and enumerating the circuit
  list), and a slice `(P-sound)` certificate — or is there an exact
  obstruction for this method? Then, if time remains, `P \ E_16`
  slice soundness and `U \ E_16` at `O(nL)`.
- **Result.** Exact obstruction for the named family, no decoder.
  Theorem CL: no branch of family `CL` (read-dependent
  `kappa(reads)`, tensor-inversion `Dhat_k` with realised-order gate
  `C_B(k) L (ln2)(u+1)`, canonical explicit circuit list from
  `G_k(Dhat_k)`, whole-read likelihood argmax, `O(nL)`) is
  `(P-complete)` on `T_16` at gate `<= C N*` uniformly, for any fixed
  `C` (modulo the recorded `REFL` readings). Proof: the subfamily
  `F_m` (`m >= 182`, four `C`'s, runs `>= m-1`) lies in `T_16`, shares
  one `D_k` for all `k <= m` (Lemma 3.1), and has
  `>= C(7m+3,3)/4 - (6m+1) = Theta(L^3)` primitive classes
  (Lemma 3.3); orders `k > m` bust the gate (`C_B` growth, ratio
  `> 10^6` at `m = 182`, unbounded), orders `k <= m` force the truth
  into a canonical list of `Cap = O_C(L (ln L)^2)` materialised
  circuits, and averaging over `F_m` bounds mean success by
  `m Cap/|F_m| < 7/8`. Corollary: `Phi_k >= |F_m|` for `16 <= k <= m`
  on `F_m`, so `F_m subset T_16 \ E_16` and full-list enumeration
  alone busts `O(nL)` at the gate. Additionally
  `P \ E_16` and `U \ E_16` are witnessed nonempty by exact literals
  (`S_P` at `L = 8800`, `S_U` at `L = 2002`); all three remainder
  pieces are therefore nonempty. No `O(nL)` decoder and no slice
  `(P-sound)` is proved for any piece; O4/O5 stay OPEN.
- **Epistemic class.** Analytical research note: Theorem CL and
  Lemmas 3.1-3.3 are proved here modulo the labelled audited imports
  of Section 1 (Lemma 3.2 modulo the recorded readings); Theorems
  P-hit/U-hit, the census, the `Phi` values, the swap witnesses and
  the anchor weights are verified finite evidence (exact verifier
  [A]-[U], 22 recorded checks); the `L = 19, 20` census rows and
  `Phi_100` at `m = 16` are imported recorded finite evidence.
  Independently audited in
  [x10-circuit-likelihood-audit-506.md](x10-circuit-likelihood-audit-506.md)
  (PASS with repairs R-1--R-7, applied; not re-audited). Not
  Lean-checked. No milestone completion, no general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the packet's read model and
  scope lock; `h = L` for soundness (slice); the audited imports of
  Section 1.1; the recorded `REFL`/`C2odd`/`C3neq` readings only
  where `F_m subset T_16` is asserted.
- **Evidence.** Sections 2-8 and the exact verifier output of
  Section 9 (`[A]`-[U]).
- **Failed approaches.** Full circuit enumeration at fixed order
  (`Phi_16(S_182) = 608448505/2` classes); truncated canonical lists
  (pigeonhole over `F_m`, Theorem CL); growing the order until
  `Phi_k = 1` (gate `C_B(k)` exponential in `k`); fresh-letter
  near-periodic witnesses for `P \ E_16` (the `AC`-defect word has
  `Phi_16 = 1`, remainder Theorem A1; the period-22 tile of
  Section 6.1 is needed).
- **Recommended next packet.** (a) Independent audit of this note
  (family `CL` definition, Lemmas 3.1-3.3, Theorem CL averaging and
  gate/cap asymptotics, verifier [A]-[U], `S_P`/`S_U` witnesses).
  (b) Attack `T_16 \ E_16` outside `CL` as delimited in Section 5:
  e.g. a non-tensor sparse graph estimator, read-guided circuit
  search with an `O(nL)` bound, or implicit circuit scoring, each
  with a slice certificate — or an obstruction stated for that
  enlarged family. (c) `P \ E_16` slice soundness (NP1-home) and
  `U \ E_16` at `O(nL)`.
- **Branch and commit.** `research/506-s50-x10circ-20261213`, based
  on `origin/optimal-noisy` at `8deb939c`; commits on the branch
  (signed) — see `git log`.
