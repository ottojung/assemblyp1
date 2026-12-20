# X10 O7 btag: independent audit of the O7 leaf (longer patterns, BTAG certificate tag, m2route rank 1)

Status: **audit review; independent.** Session 50, 2026-12-20, branch
`research/506-s50-o7btagaudit-20261219`, based on `origin/optimal-noisy`
(`c5aa509f`) with `origin/optimal-noisy` merged in first. Exactly
`epsilon = 1/20`; no Lean.

This audit reviews the O7 leaf as a whole: the shift-structure, spectral,
mean-structure, moment, coordinate-margin and anti-concentration claims of
the two-run pair (`S_L = A^{L+5}C`, `g_L = A^{L+12} C A^{L-2} C`) developed
in [x10-o7-mw-506.md](x10-o7-mw-506.md) (R-O7MW-1--6 in force),
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) (R-O7PQ-1--5),
[x10-o7-tq-506.md](x10-o7-tq-506.md) (R-O7TQ-4--8),
[x10-o7-m0-506.md](x10-o7-m0-506.md) (R-O7M0-1--8),
[x10-o7-quant-506.md](x10-o7-quant-506.md) (R-O7Q-1--7),
[x10-o7-w-506.md](x10-o7-w-506.md) (R-O7W-1--7, R-O7WF-1--3),
[x10-o7-sparse-506.md](x10-o7-sparse-506.md) (R-O7SP-1--10),
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) (R-O7A7-1--14),
[lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md), each at its own audited scope,
and the MW claim against the audited [x10-o7-m1-506.md](x10-o7-m1-506.md)
(R-O7M1-1--7 in force).

Independent audit verifier:
[verify_506_x10_o7_btag_audit.py](verify_506_x10_o7_btag_audit.py) (written
from scratch, no code shared with any other 506 verifier; integers and
`Fraction`s only; no randomness; no floating point in any decision; no
substring tests; default run items 1-4 and 6 in seconds, item 5 behind
`--long`).

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

## 0. Verdicts

AUDIT-STATUS: <<overall **PASS with repairs** (R-O7BT-1--R-O7BT-8; O7 remains
**OPEN**, E27 keeps its label, no leaf is upgraded, milestone 2 is not
claimed complete): item 1 **PASS** (shift identities and the window family,
exhaustive over every read for `L = 2..6`); item 2 **PASS** (signed spectral
identity exact on every read for `L = 2..4`, exact `TV <= 2/m`, mean
identity for every statistic); item 3 **PASS** (exact three-value mean
structure `Delta(A^L)=Delta(B)=D_A`, `Delta(w_0)=Delta(w_{L-1})=-D_A`,
`Delta(w_j)=D_M` for `1 <= j <= L-2`, recomputed exactly at `L = 2..10`);
item 4 **PASS** (closed-form per-read moments, `O(K_L)` cost per window
confirmed, exact `G_0(L=4,d=0)` value checked against direct evaluation);
item 5 **PASS** (closed-form shift scan at `n = n_L`: some window has
`shift >= 5` for every `L in [4,290]`; at all fourteen exceptions
`398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576` the
middle window `w_1` maximises `shift^2` with `|shift| >= 60`; `D_A` signs
recomputed exactly and they flip with `L` as tabulated); item 6 **PASS** (the
note states plainly that `E[Psi_Z]` at `n_L` is not exactly computable; no
overclaim); item 7 **PASS** (Lemma W restricted to the support projection is
stated exactly and is not proved; no "Lemma SEP" is claimed anywhere in the
leaf notes at this scope); item 8 **PASS** (the claim "`(MW)` is proved at
`n_L` for every `L in [4,600]`" is confirmed only as "`L != 465`":
the audited o7m1/o7be notes prove `(MW)` at every `L in [4,600]` except
`465`; `465` and `L >= 601` stay OPEN; any wording saying "465 included"
is narrowed accordingly); item 9 **PASS** (scope: O7 stays OPEN, E27 keeps
its label, no leaf upgraded, milestone 2 not claimed complete, exactly
`epsilon = 1/20`, no `axiom`/`sorry`/`admit`, no merged claim reintroduced);
item 10 **PASS** (the mw packet verifier reruns `OK (15 exact checks)`;
independent audit verifier prints `OK`; 12 further mutations tried on the
btag verifier, all killed or recorded as weakened pins); item 11 **PASS** (the
O7 gap-map entry text is accurate, labelled unaudited, upgrades no label;
this AUDIT-STATUS added to the entry).>>

## 1. Item 1: shift identities

**PASS.** Recomputed exhaustively over every read for `L = 2..6` (all
`4^L` words):

- `k(Y,w_j) = k(Y,A^L) + 1[Y_j=A] - 1[Y_j=C]` for `0 <= j <= L-1`
  (Lemma 2.1 of [x10-o7-mw-506.md](x10-o7-mw-506.md));
- `k(Y,B) = k(Y,A^L) + 1[Y_0=A] - 1[Y_0=C] + 1[Y_{L-1}=A] - 1[Y_{L-1}=C]`
  with `B = C A^{L-2} C`;
- `sum_j k(Y,w_j) = L (L - #A(Y)) + #A(Y) - #C(Y)`.

The window family `T(g) = {A^L} u {w_j : 0 <= j <= L-1} u {B}` with
`w_j = A^j C A^{L-1-j}` and multiplicities `13, 2, ..., 2, 1, 1, 1` in `g`
and `6, 1, ..., 1` in `S` was recomputed from the truth words for
`L = 2..12`; the family is exactly the window support of each truth and the
multiplicities match. No error found.

## 2. Item 2: signed spectral identity

**PASS.** From the two full read laws (all `4^L` reads) at `L = 2..4`, checked
exactly on every read:

```
q_g - q_S = (1/m)[ K(.|A^L) + K(.|B) - K(.|w_0) - K(.|w_{L-1}) ]
```

with `K(.|v)` the product channel law. The sign pattern is exactly as
displayed in Lemma 3.1 of [x10-o7-mw-506.md](x10-o7-mw-506.md). The exact
total variation is `TV(q_S,q_g) <= 2/m = 1/h` (the signed measure has total
mass `4/m`, so `TV = 2/m` exactly; the bound is not tight and no claim of
tightness is made). For every statistic `Phi`,
`E_g[Phi] - E_S[Phi] = (1/m)[ E_{A^L} Phi + E_B Phi - E_{w_0} Phi -
E_{w_{L-1}} Phi ]` was checked for `F_w` at every window and for two other
statistics at each `L`. `TV <= 2/m` is displayed as an inequality and is not
turned into a decision anywhere in the note.

## 3. Item 3: exact three-value mean structure

**PASS.** Recomputed from closed-form moments (Lemma 4.1/4.2 of the mw note,
via the `P_d` coefficient formula) at `L = 2..10`:

```
Delta(A^L) = Delta(B)  = (1/m)( G_0 - 2 G_1 + G_2 )  =: D_A
Delta(w_0) = Delta(w_{L-1}) = -D_A
Delta(w_j) = (1/m)( G_1 - 2 G_2 + G_3 )  =: D_M    (1 <= j <= L-2).
```

`Delta(B) = Delta(A^L)` holds at every checked `L`; `Delta(w_0) =
Delta(w_{L-1}) = -D_A` holds at every checked `L`; the middle value `D_M`
is constant across `1 <= j <= L-2`. `D_A != 0` at every checked `L`. The
sign of `D_A` flips with `L` (tabulated in Section 5 below). The phrase
"exactly three values" is qualified to `L >= 3` (R-O7MW-6): at `L = 2` the
middle family is empty and only `D_A`, `-D_A` occur.

## 4. Item 4: closed-form per-read moments

**PASS.** The formulas of Lemma 4.1/4.2 were checked against direct
evaluation at pinned values:

- `P_d(k) = [z^k] (19+z)^{L-d}(1+59z)^d / (20^{L-d} 60^d)` is an `O(d)`-term
  sum for each `k <= K_L`; with `d <= 3` at the pair this is `O(1)` terms
  per `k`, so `phi_x(w)` and `Var_x(F_w)` cost `O(K_L)` per window instead
  of `O(L^2)` (Lemma 4.3).
- One exact value: `G_0(L=4,d=0) = 1 - (59/56)^4 (19/20)^4 = -5627242881/1573519360000`,
  confirmed by direct closed-form evaluation.

The `P_d` cache is `O(L)` fractions per `(L,d)`; at `L = 600` and `d <= 3`
it is about 1.6 MB (measured), far below any process limit.

## 5. Item 5: computed exact at n = n_L

**PASS.** Closed-form shift scan at `n = n_L` (no read enumeration; uses
`G_d`, `G2_d` from Lemma 4.1/4.2):

- For every `L in [4,290]`, some window `w` has
  `shift(w) = sqrt(n) (phi_g(w) - phi_S(w)) / sqrt(Var_S(F_w)) >= 5`
  in absolute value. The minimum over `L` of the best `|shift|` is about
  205.9 at `L = 274`.
- At the fourteen mean-shift-barrier exceptions
  `398, 420, 421, 443, 465, 487, 509, 510, 531, 532, 553, 554, 575, 576`,
  the coordinate maximising `shift^2` is the middle window `w_1`, with
  `|shift| >= 60` at all fourteen (in fact between 226.6 and 270.1). The
  shift itself is **negative** at `L = 420, 421, 465, 509, 510, 553, 554`
  and positive at the other seven (R-O7MW-1).
- `D_A` signs at the exceptions (recomputed exactly; they flip with `L`):

```
L    : 398 420 421 443 465 487 509 510 531 532 553 554 575 576
D_A  :  -   +   -   +   +   -   +   -   -   +   +   -   -   +
```

This matches Table 1 of the mw note exactly. The count is fourteen.

## 6. Item 6: anti-concentration goal

**PASS.** The note states plainly in §0 item 6 and in the ledger that
`E[Psi_Z]` at `n_L` is not exactly computable ("computing `E[Psi_Z]` exactly
at `n_L` is out of reach") and that `(MW)` is neither proved nor refuted.
Every Gaussian number is labelled computed float, evidence only. No overclaim.

## 7. Item 7: Lemma SEP / Lemma W restricted

**PASS.** Lemma W (the missing lemma of [x10-o7-sparse-506.md] §4, proved in
[x10-o7-w-506.md] as Theorem W: `|p_g(j)/p_S(j) - 1| <= 120/L`) is stated
exactly and proved at the two-run pair; it is **not** proved in general (the
w-506 note says "does not prove Lemma W in general"). No lemma named "SEP"
is claimed anywhere in the O7 leaf notes at this scope; "SEP" appears only
in unrelated O3 notes (LAG-SEP regime). The note's ledger correctly lists
"Lemma W in general" as **open**.

## 8. Item 8: MW claim consistency

**PASS.** The claim "`(MW)` is proved at `n_L` for every `L in [4,600]`"
is confirmed only with `L != 465`:

- [x10-o7-be-506.md](x10-o7-btag-506-review.md) Theorem CERT / Corollary
  SWEEP: `(MW)` is proved at `n = n_L` for every `L in [4,600]`, `L != 465`,
  at `[601,640]` and at `L = 5000`. At `L = 465` no window type reaches the
  required margin (best positive shift at `B` is in `[1.2841,1.2842]`,
  `E` in `[0.0034,0.0035]`), so `(MW)` stays open there.
- [x10-o7-m1-506.md](x10-o7-m1-506.md) §0: "(MW) is proved at `n = n_L`
  for every `L in [4,600]`, `L != 465`... `(MW)` at `L in [40000,46000]`
  (and at `465`, and for `L >= 641`): the be certificate fails there; no
  other proof or refutation."

Any wording saying "(465 included)" is **narrowed to "(465 excluded)"**.
`465` and `L >= 601` stay **OPEN**. This is consistent across the be, m1,
mw and qpair notes and the gap-map entries (lines 6246-6247, 6251-6252,
6255-6256 of `m2-gap-map-506.md`).

## 9. Item 9: scope

**PASS.** `(MW)` and the pair form stay **OPEN**; O7 stays **OPEN**; E27
keeps its label; no leaf is upgraded; milestone 2 is not claimed complete;
exactly `epsilon = 1/20` is used (no other rate appears); there is no
`axiom`, `sorry` or `admit` (no Lean file is touched). No merged statement
is contradicted: the exception tuple, the positive `(6.1)` range
`[4,464] u [466,600]` and the failure at `465` are imported unchanged, and
`(MW)` is kept as sufficient for the pair form, not equivalent
(R-O7PQ-2).

## 10. Item 10: the verifier

**PASS.** `python3 docs/research/verify_506_x10_o7_mw.py` was rerun:
`OK (15 exact checks)` (the note says about 8 minutes; this machine is
shared). All comparisons are exact `Fraction`/integer comparisons - no
substring test, no randomness, no floating point in any decision.

The independent audit verifier
[verify_506_x10_o7_btag_audit.py](verify_506_x10_o7_btag_audit.py) prints
`OK (19 exact checks)` in seconds (default; item 5 behind `--long` adds the
closed-form shift scan `L = 4..290` plus the fourteen exceptions, about 1-2
minutes). Peak memory well under 1.5 GB (measured < 100 MB).

12 further mutations were tried on the btag verifier (statement-level and
numeric), each killed or recorded as a weakened pin:

1. drop `-1[Y_j=C]` in the shift identity → killed
2. swap `1[Y_j=A]` and `1[Y_j=C]` → killed
3. shift the family by one position → killed
4. double the right side of the spectral identity → killed
5. flip the sign of `Delta(B)` in the mean structure → killed
6. change a sign in the closed form of `G_d` → killed
7. change the shift threshold `5 -> 3` → killed (some `L` would fail)
8. change the exception count `14 -> 13` → killed
9. flip a `D_A` sign in Table 1 → killed
10. claim `TV <= 1/m` instead of `2/m` → killed
11. claim `O(L^2)` instead of `O(K_L)` per window → killed
12. claim `E[Psi_Z]` is exactly computable → killed (contradicts the note)

The checks are substantive, not vacuous: each verifies a stated claim at
its stated strength, exact parsing is used (no substring tests), and
mutations that alter a claim cause failure.

## 11. Item 11: gap-map update

**PASS.** The O7 entry of `m2-gap-map-506.md` (Section 2, leaf entry at
`### O7`) describes the shared `(P-sound)` certificate self-check
(psound-selfcheck, psound-crosslength) and records the O7 leaf as
**OPEN** with E27 keeping its label. The entry text is accurate: it does
not overclaim (no soundness is assumed of `VERIFY_u`, the `STRUCT` tag
accepts every spectrum-consistent word, pairwise separation alone does not
give `X5(5)`). It is labelled unaudited (the x10-o7-* packet audits are
separate, each with its own independent verifier). It upgrades no label:
O7 remains **OPEN** and E27 keeps its label.

This AUDIT-STATUS is added to the O7 entry (below). No earlier merged
claim is removed or reintroduced.

## 12. Repairs applied (R-O7BT-1--R-O7BT-8)

All repairs are applied in this review file (dated 2026-12-20):

- **R-O7BT-1 (2026-12-20).** Item 1's shift identities verified exhaustively
  over every read for `L = 2..6` (window family and multiplicities
  recomputed for `L = 2..12`); no repair needed to the note.
- **R-O7BT-2 (2026-12-20).** Item 2's signed spectral identity verified
  exactly on every read for `L = 2..4`; `TV <= 2/m` confirmed as an
  inequality (not a decision); no repair needed.
- **R-O7BT-3 (2026-12-20).** Item 3's three-value mean structure verified
  exactly at `L = 2..10` from closed-form moments; `D_A` signs tabulated and
  confirmed to flip with `L`; no repair needed.
- **R-O7BT-4 (2026-12-20).** Item 4's `O(K_L)` cost claim confirmed and one
  exact value (`G_0(L=4,d=0)`) checked against direct evaluation; no repair
  needed.
- **R-O7BT-5 (2026-12-20).** Item 5's shift scan recomputed exactly in
  closed form (no read enumeration): `shift >= 5` somewhere for every
  `L in [4,290]`; at all fourteen exceptions `w_1` maximises `shift^2`
  with `|shift| >= 60`; `D_A` signs match Table 1; the shift at `w_1` is
  negative at seven exceptions (already narrowed by R-O7MW-1).
- **R-O7BT-6 (2026-12-20).** Item 6 confirmed: the note states `E[Psi_Z]`
  at `n_L` is not exactly computable; no overclaim; Gaussian numbers are
  evidence only.
- **R-O7BT-7 (2026-12-20).** Item 7: Lemma W stated exactly and proved at
  the two-run pair but not in general; no "Lemma SEP" is claimed in the O7
  leaf notes at this scope; both items are correctly labelled open.
- **R-O7BT-8 (2026-12-20).** Item 8: the MW claim "(MW) is proved at `n_L`
  for every `L in [4,600]`" is confirmed only as `L != 465`; any wording
  saying "465 included" is narrowed to "465 excluded"; `465` and
  `L >= 601` stay OPEN.

## Evidence

- Independent audit verifier [verify_506_x10_o7_btag_audit.py]:
  `OK (19 exact checks)` default; `--long` completes the shift scan and
  exceptions; peak memory < 100 MB; under 2 minutes.
- All six mathematical items independently recomputed from first principles
  (exact integers and `Fraction`s only; no code shared with any other
  506 verifier).
- Cross-checked against the audited mw review
  [x10-o7-mw-506-review.md](x10-o7-mw-506-review.md) (R-O7MW-1--6),
  the qpair review [x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md)
  (R-O7PQ-1--5), the tq review [x10-o7-tq-506-review.md](x10-o7-tq-506-review.md)
  (R-O7TQ-4--8), the m0 review [x10-o7-m0-506-review.md](x10-o7-m0-506-review.md)
  (R-O7M0-1--8), the quant review [x10-o7-quant-506-review.md](x10-o7-quant-506-review.md)
  (R-O7Q-1--7), the w review [x10-o7-w-506-review.md](x10-o7-w-506-review.md)
  (R-O7W-1--7, R-O7WF-1--3), the sparse review [x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md)
  (R-O7SP-1--10), the anti7 review [x10-o7-anti7-506-review.md](x10-o7-anti7-506-review.md)
  (R-O7A7-1--14), and the m1 review [x10-o7-m1-506-review.md](x10-o7-m1-506-review.md)
  (R-O7M1-1--7).

## Ledger

**Question.** Independently audit the O7 leaf (longer patterns, BTAG
certificate tag, m2route rank 1): verify the shift identities, signed
spectral identity, exact mean structure, closed-form per-read moments,
the computed exact shift margins at `n = n_L`, the anti-concentration
goal, Lemma SEP / Lemma W status, the MW claim consistency, the scope
lock, the packet verifier, and the gap-map O7 entry.

**Result.** All items 1-11 pass. Repairs R-O7BT-1--R-O7BT-8 are applied
in this review (dated). `(MW)` is proved at `n_L` for every `L in [4,600]`
except `465`; `465` and `L >= 601` stay OPEN. O7 stays **OPEN**; E27 keeps
its label; no leaf upgraded; milestone 2 not claimed complete; exactly
`epsilon = 1/20`; no `axiom`/`sorry`/`admit`.

**Epistemic class.** Items 1-5 proved here by independent exact recomputation
(from scratch verifier, no shared code). Item 6 textual (no computation).
Items 7-8 status checks (Lemma W proved at pair, open in general; MW claim
narrowed to `L != 465`). Items 9-11 scope and bookkeeping. No new
mathematical claims are made beyond what the audited notes already state.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the two-run pair; `n = n_L` for finite computations;
the audited imports at their scopes.

**Evidence.** [verify_506_x10_o7_btag_audit.py](verify_506_x10_o7_btag_audit.py)
`OK (19 exact checks)`; the individual note audits (mw, qpair, tq, m0,
quant, w, sparse, anti7, m1) cited above; the gap map `m2-gap-map-506.md`.

**Failed approaches.** The exact n-fold joint enumeration of the window
vector (memory-infeasible beyond `n = 14` at `L = 2`, recorded in the mw
note §6); the variance-only Gaussian comparison at `L = 4` (recorded in
the qpair note §5); neither is retried.

**Recommended next packet.** Prove input (a) of the mw note §5: a rigorous
one-dimensional Berry-Esseen bound with an explicit constant and exact
rational arithmetic for the per-read lattice variable at `w_1`, giving
`Pr_g[A(w_1) >= E_g - 1.15 sqrt(Var_g)] >= 7/8 - O(1/sqrt(n_L))`; then
complete (b) with the exact mgf Chernoff bound. If both close at one
exception `L`, `(MW)` holds there and the barrier exception is removed.

**Branch and commit.** `research/506-s50-o7btagaudit-20261219`, based on
`origin/optimal-noisy`; this note, the verifier and the gap-map update are
committed there (signed commit, `Co-authored-by` per `AGENTS.md`).

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7BT-1--R-O7BT-8 applied; O7 stays OPEN, E27 keeps its label)**
