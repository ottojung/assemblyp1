# x10 R1: Lemma GAP is proved for every fixed `b` (repair of the merged bounded-`b` gap lemma)

Packet: `r1gapfix` (issue #506, milestone 2). Branch
`research/506-s50-r1gapfix-20261214`, based on
`origin/research/506-s50-r1soundaudit-20261214` (`a5969fbf`) with
`origin/optimal-noisy` merged in (already an ancestor of that base).

Setting throughout: `eps = 1/20`, `x0 = 19/20`, `y0 = 1/60`,
`d0 = x0 - y0 = 14/15`, the word family `R1 (3C)` (primitive `A`-else
three-`C` truth `S` with cyclic gaps `(x, a0, c0)`, `x` the small anchor gap,
`a0, c0 > B0 = 2000`), `h = L = B`, the balanced bounded partition of
`A_x = Z_L \ {0, -x}` into `M = ceil((L-2)/b)` consecutive classes of
sizes `b_max`, `b_min` with `b_max - b_min <= 1` and `b_max <= b`. This is
the setting of the merged [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §2.

Labels as in the bounded note: **proved here**, **imported audited**,
**verified finite** (exact computation), **open**.

## 0. Verdict

**The merged Lemma GAP is false as a proof, but its statement is true
and is proved here for every `b`.** Precisely:

- **The merged proof of Lemma GAP is invalid.** In
  [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §2 (restated at general
  anchor `x` in [x10-r1-fast-506.md](x10-r1-fast-506.md) Lemma BSTAT-X
  (i), used in [x10-r1-pass-506.md](x10-r1-pass-506.md) §4.3 for PSK\*,
  and in [x10-r1-sound-506.md](x10-r1-sound-506.md) §2) the step that turns
  `pairsum_J/b_J <= 6` into a `-6 y0 d0^2 / b_J` term silently uses the
  *sum* bound `pairsum_J <= 6`, which is not established. This is exactly
  the finding of the independent audit
  [x10-r1-sound-audit-506.md](x10-r1-sound-audit-506.md) §2.2 (verdict
  BST-GEN FAIL) and it is correct.
- **The statement `gap_J >= (3/5)/b_max` is nevertheless true**, and this
  note gives a complete elementary proof for every integer `b >= 1` and
  every anchor `x` (Lemma GAP-R, Section 3). The merged proof was the only
  obstruction, not the conclusion. So Theorem B-stat, Theorem BST-GEN,
  Theorem PSK\* and the `(P-complete)` half of Theorem BRANCH-CHI are
  **not refuted**; their gap input is restored here.

The independent audit's verdict "BST-GEN FAIL as stated" is a correct
verdict on the *proof* it examined; this note records that the conclusion
survives with a different proof.

## 1. Where Lemma GAP is stated and used

| Location | Role |
|---|---|
| [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §2 (lines ~323-342) | **original statement and proof**, anchor `9` |
| [x10-r1-bounded-506.md](x10-r1-bounded-506.md) §3.2, §0.1 | Theorem B-stat (`u = 3`) uses `gamma = (3/5)/b <= min_j gap_j` |
| [x10-r1-fast-506.md](x10-r1-fast-506.md) §1 (I-BSTAT), Lemma BSTAT-X (i) | imports B-stat and the general-anchor adaptation |
| [x10-r1-pass-506.md](x10-r1-pass-506.md) §4.3 | Theorem PSK\* uses `g = (3/5)/b_max` (and the upper gap `(10/3) g`) |
| [x10-r1-sound-506.md](x10-r1-sound-506.md) §2 (imported), §0.1 | Theorem BST-GEN; and Theorem BRANCH-CHI `(P-complete)` via BST-GEN |
| [verify_506_x10_r1_sound_audit.py](verify_506_x10_r1_sound_audit.py) | the audit's exact demonstration of the gap |

A separate lemma, **Lemma P** of [x10-r1-argmax-506.md](x10-r1-argmax-506.md)
(clustering `pairsum_J <= 6` for the *mirror* obstruction), is used only for
the upper gap in the negative direction; it is **not** Lemma GAP and is not
affected by this note.

## 2. The exact error

The merged derivation (bounded note §2) reads, with `J*` the spike class and
`b_* = |J*|`:

```
gap_J = y0 d0^2 (pairsum_{J*}/b_* - pairsum_J/b_J) + d0^3/b_*,
pairsum_J/b_J <= 6,                       (average of P(a) over J)
gap_J >= d0^3/b_max - 6 y0 d0^2/b_J >= d0^3/b_max - 6 y0 d0^2/b_min.
```

From `pairsum_J/b_J <= 6` one gets only
`- y0 d0^2 pairsum_J/b_J >= -6 y0 d0^2` (no `/b_J`). The displayed
`-6 y0 d0^2/b_J` requires the stronger `pairsum_J <= 6`. The two agree only
when `b_J = 1` (verifier [B]).

With the valid crude form, `gap_J >= d0^3/b_max - 6 y0 d0^2`:

- `(3/5)/b_max` is implied only for `b_max <= 2` (since
  `d0^3 - 6 y0 d0^2 b_max >= 3/5` iff `b_max <= 719/294`, verifier [C]);
- the bound is positive only for `b_max <= 9`;
- it is non-positive for `b_max >= 10`.

This matches the audit's numbers. So the merged proof does **not** give the
statement for `b >= 3`, and gives nothing for `b >= 10`.

## 3. Lemma GAP-R and its proof (all `b`, all `x`)

Write `S(T) = sum_{t in T} N_pair(t)` for a set of lags `T`, and recall
`P(a) = N_pair(a) + N_pair(x+a)`, `pairsum_J = S(J) + S(J+x)`.

**Two exact facts (proved here).**

(i) `sum_{d in Z_L} N_pair(d) = 6`, because a three-`C` word has exactly
`3 * 2 = 6` ordered pairs of distinct `C` positions. Hence `S(T) <= 6` for
every `T`, and `pairsum_J <= S(J ∪ (J+x)) + S(J ∩ (J+x)) <= 6 + S(J ∩ (J+x))`.

(ii) `pairsum_{J*} >= P(a0) >= 2`. Indeed `{0, x, x+a0}` is a translate of
`C_S`, so `a0 = (x+a0)-x`, `x = x-0` and `x+a0 = (x+a0)-0` are all
`C`-differences; so `N_pair(a0) >= 1` and `N_pair(x+a0) >= 1`
(verifier [F]).

Also `N_pair(d) <= 2` for every `d` (a three-point set has at most two
ordered pairs at any one distance), so `S(J ∩ (J+x)) <= 2 |J ∩ (J+x)|`.

**Lemma GAP-R (proved here).** *In the setting above, for every competitor
class `J != J*`, `gap_J >= (3/5)/b_max`.*

*Proof.* `gap_J >= y0 d0^2 (2/b_max - pairsum_J/b_J) + d0^3/b_max`
(from (ii), `b_* <= b_max`, `1/b_* >= 1/b_max`). Split by `b_max`.

- `b_max <= 2`: `pairsum_J/b_J <= 6` (each `P(a) <= 6`), so
  `gap_J >= d0^3/b_max - 6 y0 d0^2`; at `b_max = 1` this is `98/135 >= 3/5`,
  and at `b_max = 2` it is `1078/3375 >= 3/10` (verifier [C]).
- `b_max = 3`: `|J| <= 3`, so `|J ∩ (J+x)| <= 2` for every `x >= 1`
  (verifier [E]); with `N_pair <= 2` and (i), `pairsum_J <= 10`, and
  `b_J >= b_min >= 2`, so `pairsum_J/b_J <= 5`. Hence
  `gap_J >= y0 d0^2 (2/3 - 5) + d0^3/3 = (d0^3 - 13 y0 d0^2)/3
  = 8428/40500 >= 1/5` (verifier [E]).
- `b_max >= 4`: `pairsum_J <= 12` by (i), `b_J >= b_min >= b_max - 1`
  (balanced partition), so
  `gap_J >= (d0^3 + 2 y0 d0^2)/b_max - 12 y0 d0^2/(b_max - 1)`,
  and this is `>= (3/5)/b_max` for every `b_max >= 4`
  (verifier [D], tightest at `b_max = 4`: `343/2250 >= 3/20`). `[]`

Every case is proved; the three bounds are `x`-independent except the
overlap estimate at `b_max = 3`, which holds for all `x >= 1`.

**Audit remark (independent audit
[x10-r1-gap-fix-audit-506.md](x10-r1-gap-fix-audit-506.md)).** The gap
formula also uses `N_3(a0) = 1` and `N_3(a) = 0` for `a in A_x \ {a0}`
(imported Lemma 4.3). The equivalence "`{0,x,x+a}` is a translate of
`C_S` iff `a = a0`" needs the scope separation `x < a0, c0` and
`L > 2x`; here `x <= B0 < a0, c0` and `L > L1 > 2B0`. Outside it a
competitor can itself be a rotation of the truth and `gap_J` can be
`0` (x10-r1-psk-fix-audit-506.md §2.2: `L = 4`, `C_S = {0,1,2}`,
`x = a0 = 1`). The separation is therefore load-bearing, and it holds
throughout the setting of this note.

## 4. Downstream status

| Result | Uses Lemma GAP how | Status |
|---|---|---|
| Theorem B-stat (`u = 3`) | `gamma = (3/5)/b <= min_j gap_j` (bounded §3.2) | **survives** (GAP-R, anchor `9`) |
| Theorem B-comp, Theorem AS | do not use the gap | unaffected |
| Theorem BST-GEN (general `u`, general `x`) | `gap_J >= (3/5)/b` (sound §2) | **survives with GAP-R** (all `b`, all `x`) |
| Theorem BRANCH-CHI `(P-complete)` | via BST-GEN | conditional on `H_SUM` only (gap input restored) |
| Theorem PSK\* (HT, `(H-N)`/`(H-MU)` sub-range) | `g = (3/5)/b_max` and upper gap `(10/3) g` (pass §4.3) | **survives** on its stated sub-range |
| Theorem KLREF', LOC', THIN | do not use the gap | unaffected |

"Survives" means the gap input these results need is now proved; it does
not re-audit their other machinery. The upper-gap constant `(10/3) g` in
PSK\* uses `pairsum_J <= 12` (an *upper* bound, valid from (i)), not the
broken step, so it is unaffected.

## 5. What this note does and does not claim

- **Does**: Lemma GAP-R for every `b` and `x`; the merged proof is wrong;
  downstream gap inputs are restored.
- **Does not**: re-prove the variance, Bernstein, union, budget or gate
  machinery of BST-GEN, B-stat or PSK\*; close `H_SUM`; or claim any
  milestone closure. The `O(nL)` class-sum computation `H_SUM` stays open.
- Epistemic class: research note. Lemma GAP-R is **proved here** from the
  imported (I-C3) facts `P(a) <= 6` and the triangle count; the finite
  census (§6) is **verified finite** evidence, not a proof for all `L`.

## 6. Evidence

[verify_506_x10_r1_gap_fix.py](verify_506_x10_r1_gap_fix.py) (exact
integers and `Fraction`s only, no floating point in decisions, no
randomness) checks: [A] constants; [B] the invalid step; [C] the crude range;
[D] the pair-mass range `b_max >= 4`; [E] the `b_max = 3` overlap bound;
[F] the pair-count facts `sum N_pair = 6`, `N_pair(a0), N_pair(x+a0) >= 1`,
`N_pair <= 2`, `|J ∩ (J+x)| <= 2` for `|J| <= 3`; and [G] a finite census
over `R1 (3C)` truths (`L` in `{1009, ..., 10007}`, `x` in `{1,2,3,5,9,50}`,
`a0` in `{1000, 2003, 3000}`, `b` in `{1,2,3,4,5,7,10,33}`) in which
`gap_J >= (3/5)/b_max` holds for every competitor, while the merged proof's
intermediate `pairsum_J <= 6` fails for some class in 10 instances (so it is
the proof, not the statement, that is broken).
