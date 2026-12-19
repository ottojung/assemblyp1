# X10 O7 mw review: independent audit of the maximal-witness shift-structure note

Status: **audit review; independent.** Session 50, 2026-12-19, branch
`research/506-s50-o7mwaudit-20261219`, based on
`origin/research/506-s50-o7mw-20261219` (`84de91e8`) with
`origin/optimal-noisy` (`243611a0`) merged. Exactly `epsilon = 1/20`; no
Lean. It audits [x10-o7-mw-506.md](x10-o7-mw-506.md) (packet `o7mw`) against
its companion verifier [verify_506_x10_o7_mw.py](verify_506_x10_o7_mw.py),
and the O7 pointer it added to [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
`#506`, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

The audit was written from scratch against the definitions in
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) (repaired R-O7PQ-1--5) and
[x10-o7-quant-506.md](x10-o7-quant-506.md) (repaired R-O7Q-1--7); it shares
no code with the packet verifier or with any other 506 verifier. Independent
audit verifier: [verify_506_x10_o7_mw_audit.py](verify_506_x10_o7_mw_audit.py),
`OK (91 exact checks)` in 2 min 43 s (default) and 3 min 51 s (`--long`),
95 MB peak, exact integers and `Fraction`s only, no substring tests.

## 0. Verdicts

AUDIT-STATUS: <<overall **PASS with repairs** (R-O7MW-1--R-O7MW-6; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (shift identities and the window family exhaustive); item 2 **PASS** (signed spectral identity exact on every read, exact TV <= 2/m, mean identity); item 3 **PASS with repairs** (three-value mean structure from the read law and from G_d; R-O7MW-6 qualifies "three values" to L >= 3); item 4 **PASS with repairs** (closed forms against the full pmf, O(d)-term cost; R-O7MW-4 restores the 1/|x| normalisation in Var, R-O7MW-5 corrects the P_d memory estimate from 150 MB to 1.6 MB); item 5 **PASS with repairs** ([4,290] and the fourteen exceptions reproduced; R-O7MW-1: the shift at w_1 is NEGATIVE at seven of the fourteen, only |shift| >= 5 holds (in fact >= 60), and at L = 465 the best positive shift over the family is 1.284); item 6 **PASS** ((MW) neither proved nor refuted, E[Psi_Z] not exactly computable, Gaussian numbers labelled evidence only; R-O7MW-2/R-O7MW-3 correct sign errors inside that heuristic); item 7 **PASS** (scope, labels, exactly epsilon = 1/20, no axiom/sorry/admit); item 8 **PASS with repairs** (packet verifier reruns OK (15 exact checks) in 9m45s under a 1.4 GB virtual-memory limit; 18 mutations tried, 14 killed, 4 surviving weakened pins; [F] checks only shift^2, [G] only n <= 6); item 9 **PASS** (failed approaches recorded and not used; the joint state counts reproduced); item 10 **PASS** (the O7 pointer is accurate after the R-O7MW-1 wording repair, labelled unaudited, and upgrades no label)>>

## 1. The shift identities

**PASS.** Checked with my own code exhaustively over every read for
`L = 2..6` (all `4^L` words):

- `k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]`;
- `k(Y,B) = k(Y,A^L) + 1[Y_0=A] - 1[Y_0=C] + 1[Y_{L-1}=A] - 1[Y_{L-1}=C]`
  with `B = C A^{L-2} C`;
- `sum_j k(Y,w_j) = L(L - #A(Y)) + #A(Y) - #C(Y)`.

The family `T(g) = {A^L} u {w_j : 0 <= j <= L-1} u {B}` with
`w_j = A^j C A^{L-1-j}` and the multiplicities `13, 2, ..., 2, 1, 1, 1` in
`g` and `6, 1, ..., 1` in `S` were recomputed from the truth words for
`L = 2..12`: the family is exactly the window support of each truth, the
multiplicities match, and `w_0`, `w_{L-1}` are the end windows while
`1 <= j <= L-2` are the middle ones (empty at `L = 2`). No error found.

## 2. The signed spectral identity

**PASS.** From the two full read laws (`4^L` reads) at `L = 2..5` I checked
exactly on every read

```
q_g - q_S = (1/m)[ K(.|A^L) + K(.|B) - K(.|w_0) - K(.|w_{L-1}) ]
```

with `K(.|v)` the product channel law (defined in the note's Lemma 3.1), and
the sign pattern is the one displayed. The exact total variation is, for
example, `49/450` at `L = 2` and `98/1125` at `L = 4`, strictly below
`2/m` (`1/8` and `1/10`). The identity for every statistic,
`E_g[Phi] - E_S[Phi] = (1/m)[E_{A^L}Phi + E_B Phi - E_{w_0}Phi -
E_{w_{L-1}}Phi]`, was checked for `F_w` at every window and for two other
statistics at each `L`. `TV <= 2/m` is displayed as an inequality and is not
turned into a decision anywhere in the note; the label is honest (the bound
is not tight, and no claim of tightness is made).

## 3. The exact three-value mean structure

**PASS with repairs.** From the full read law at `L = 2..4` and from `G_d`
at `L = 2..14` I checked exactly `Delta(A^L) = Delta(B) = D_A`,
`Delta(w_0) = Delta(w_{L-1}) = -D_A`, the constant middle value and
`D_A != 0` (the values are nonzero at every checked `L`). The profile rows of
the note's Lemma 3.3 were recomputed directly for every family word at
`L = 2..14` and all match, including the `L = 2` boundary (`B` row has no
`d = 0` entry). Table 1's `D_A` signs at the fourteen exceptions are exactly
reproduced (`-+ -+ +- +- -+ +- -+`), and the `Delta(A^L) + Delta(w_0) = 0`
sweep on `L = [4,600]` is reproduced by my own code (the packet's `--long`
also checks it).

One repair: the phrase "exactly three values" is false at `L = 2`, where the
middle family is empty and only `D_A`, `-D_A` occur (R-O7MW-6). For
`L >= 3` it is correct, and `D_M` is distinct from `+-D_A` at every `L` I
checked (`L = 3..14` and all fourteen exceptions).

## 4. The closed-form per-read moments and the cost

**PASS with repairs.** The formulas of Lemma 4.1 and 4.2 were checked
against the full pmf `P_d` (built by an independent convolution) for
`L = 2..20`, `d <= 3`: `G_d` and `G2_d` agree exactly. `P_d(k)` was checked
against the channel enumeration of `k` at `L = 2..4` for every `d`. The
`O(K_L)` per-window cost is correct: for `d <= 3` the inner binomial sum has
at most `(K_L+1)(d+1) <= 4(K_L+1)` terms, so one length is `O(L K_L) = O(L^2)`
and the sweep is `O(600^3)` big-integer operations. Only `d <= 3` occurs
over the whole family (checked `L = 2..30`).

Two repairs: the variance display of Lemma 4.2 omitted the normalisation
`1/|x|` (R-O7MW-4; `c_d` is a count - at `L = 4` the unnormalised expression
is negative while the true variance is positive), and the `P_d` memory
estimate "about 150 MB at L = 600" is high by two orders of magnitude
(measured 1.64 MB for `d <= 3`, R-O7MW-5).

## 5. The computed exact statements at n = n_L

**PASS with repairs.** The mean-shift barrier scan `L = 4..600` was
recomputed exactly with my own implementation: the exception tuple is
exactly the fourteen values `398, 420, 421, 443, 465, 487, 509, 510, 531,
532, 553, 554, 575, 576`, and the count is fourteen. The shift scan
`L = [4,290]` was recomputed over the whole range (in chunks, exact): every
`L` has a window with **positive** shift `>= 5` (the note's one-sided claim),
the minimum over `L` of the best `|shift|` being about `205.9` at `L = 274`.
Nothing beyond `[4,290]` is claimed for the scan.

At the fourteen exceptions I recomputed every window. The coordinate
maximising `shift^2` is `w_1` at all fourteen, with `|shift|` between
`226.6` and `270.1` - so `>= 60` holds at all fourteen, not only at the four
pinned by the packet verifier. **But** the shift at `w_1` is

```
L   : 398  420  421  443  465  487  509  510  531  532  553  554  575  576
sgn :  +    -    -    +    -    +    -    -    +    +    -    -    +    +
```

so the note's "with `shift >= 5` there" is **false as written** at seven of
them (R-O7MW-1). At `L = 465` the largest positive shift over the whole
family is only `1.284...`, so the Gaussian-comparison heuristic does not
support the conclusion at that exception at all.

## 6. The anti-concentration goal at the exceptions

**PASS.** The note states plainly in §0 item 6 and in the ledger that
`E[Psi_Z]` at `n_L` is not exactly computable ("computing `E[Psi_Z]` exactly
at `n_L` is out of reach") and that `(MW)` is neither proved nor refuted
(§0 first line, §5 "Consequence", ledger). Every Gaussian number is labelled
computed float, evidence only. No overclaim. The two sign errors inside the
heuristic are repaired (R-O7MW-2, R-O7MW-3) but the label was already
honest.

## 7. Scope

**PASS.** `(MW)` and the pair form stay **OPEN**; O7 stays **OPEN**; E27
keeps its label; no leaf is upgraded; milestone 2 is not claimed complete;
exactly `epsilon = 1/20` is used (no other rate appears); there is no
`axiom`, `sorry` or `admit` (no Lean file is touched). No merged statement is
contradicted: the exception tuple, the positive `(6.1)` range
`[4,464] u [466,600]` and the failure at `465` are imported unchanged, and
`(MW)` is kept as sufficient for the pair form, not equivalent
(R-O7PQ-2).

## 8. The packet verifier

**PASS with repairs.** `python3 docs/research/verify_506_x10_o7_mw.py` was
rerun under `ulimit -v 1468006` (1.4 GB): `OK (15 exact checks)` in
9 min 45 s (the note says about 8 min; the machine is shared). All
comparisons are exact `Fraction`/integer comparisons - no substring test,
no randomness, no floating point in any decision. The checks are
substantive, not vacuous: 18 mutations were tried (including
statement-level ones), 14 were killed:

- killed: `[A]` dropping `-1[Y_j=C]`, `[A]` `1[Y_j=A] -> 1[Y_j=C]`, `[A]` the
  family shifted by one; `[B]` factor 2, `[B]` the sign pattern
  `w_0 <-> B` swapped, `[B]` both truths equal to `S`; `[C]` flipping the
  sign of `Delta(B)`; `[D]` a minus sign in the closed form, `[D]`
  `closed1 = (56/59)^{L-d}`; `[E]` the threshold `3/8 -> 1/2`; `[F]` moving
  the argmax, `[F]` swapped `PINS` signs; `[G]` the `2 u_g` convention
  `>= 7/8 -> > 7/8`, `[G]` the final pin `H` expected true.
- survived (weakened pins, reported not as failures of the claim): `[C]`
  dropping the `d0 == -dA` assertion, `[E]` `3/8 -> 1/4` (the exception
  tuple is unchanged there), `[F]` `best >= 3600 -> 2500`, `[G]` the
  min-tail pin `1/2 -> 1/8`.

Two coverage limits: `[F]` checks only `shift^2`, so the sign error of
R-O7MW-1 passes its own verifier; and `[G]` checks the `L = 2` joint law only
for `n <= 6`, while §6 records `n <= 14` (the audit's `--long` independently
checks `n <= 10`). The note's `--long` mode was not rerun to completion in
this environment (repeated external kills of long processes); its two
claims - the `[4,290]` scan and the `[4,600]` sign sweep - were independently
reproduced by the audit verifier instead.

## 9. The failed approaches

**PASS.** They are recorded in §6 and the ledger and are not used anywhere.
The `L = 2` n-fold state counts `9, 44, 156, 450, 1122, 2508, 5148, 9867,
17875, 30888, 51272, 82212, 127908, 193800` for `n = 1..14` are reproduced
exactly by my own BFS (and `286824` at `n = 15`, consistent with the recorded
memory kill). The vacuity claim is true where I could check it: the `(MW)`
hypothesis `H` is `> 1/8` (and the minimum coordinate `S`-tail is `> 1/2`) at
`L = 2` for `n = 1..6` (default; the note's own verifier) and `n = 1..10`
(`--long`, my verifier), and at `L = 2, 3, 4` for `n = 1..3` by full
`4^L`-read enumeration. The variance-only Gaussian comparison is recorded in
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) §5 and is not retried.

## 10. The gap-map update

**PASS.** The O7 pointer added by the packet is accurate apart from the
`shift >= 5` wording (repaired with the AUDIT-STATUS below, R-O7MW-1), is
labelled unaudited at the time it was written, and upgrades no label: O7
stays **OPEN** and E27 keeps its label. The AUDIT-STATUS quote was added to
the same entry.

## 11. Repairs applied

All six are applied in [x10-o7-mw-506.md](x10-o7-mw-506.md) §8 with a dated
note.

- **R-O7MW-1.** "shift `>= 5` at `w_1`" is narrowed to `|shift| >= 5`
  (in fact `>= 60`): the shift is negative at `L = 420, 421, 465, 509, 510,
  553, 554`, and at `L = 465` the best positive shift over the family is
  `1.284...`. Affected: §0 item 5, Theorem 5.1, the ledger, and the O7
  gap-map pointer.
- **R-O7MW-2.** §5's `Phi(-1.15 - 5)` becomes `Phi(1.15 - shift(w_1))`, and
  "eleven orders of magnitude under `1/8`" becomes about three at
  `shift = 5` (`Phi(-3.85) = 5.9e-5`).
- **R-O7MW-3.** §5(a) and the recommended next packet:
  `E_g + 1.15 sqrt(Var_g)` becomes `E_g - 1.15 sqrt(Var_g)` and the chain
  `>= 1/8 - ... >= 7/8` becomes `>= 7/8 - O(10^{-7})` (`u_g(7/8)` is a
  lower quantile).
- **R-O7MW-4.** Lemma 4.2's variance display is normalised by `1/|x|`.
- **R-O7MW-5.** §4's memory estimate `150` MB is corrected to the measured
  `1.6` MB for `d <= 3` at `L = 600`.
- **R-O7MW-6.** "exactly three values" is qualified to `L >= 3`.

## 12. Evidence

- Packet verifier rerun: `OK (15 exact checks)`, 9 min 45 s, under a 1.4 GB
  virtual-memory limit.
- Independent audit verifier:
  [verify_506_x10_o7_mw_audit.py](verify_506_x10_o7_mw_audit.py),
  `OK (91 exact checks)`, 2 min 43 s default / 3 min 51 s `--long`, 95 MB
  peak, no shared code.
- Exact recomputations quoted above: the window family and multiplicities;
  the shift, spectral and mean identities; `P_d`; `G_d`, `G2_d`; the
  `[4,600]` barrier tuple; the full `[4,290]` shift scan; the fourteen
  exception margins and signs; Table 1; the n-fold state counts; the
  vacuity of `(MW)` at `L = 2`.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7MW-1--R-O7MW-6 applied; O7 stays OPEN, E27 keeps its label)**
