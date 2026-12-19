# X10 O7 dense audit: the recurrence and the no-truncation identity are exact, the dense pins and the sweep reproduce, the integer decisions are one-sided as displayed

Status: **independent audit; PASS with repairs R-O7D-1--R-O7D-5
(2026-12-19).** Audit of [x10-o7-dense-506.md](x10-o7-dense-506.md) at
`origin/research/506-s50-o7dense-20261219` (`16bbb703`), on branch
`research/506-s50-o7denseaudit-20261219` based on that branch with
`origin/optimal-noisy` merged first. I did not write the target; every claim
below was re-derived or recomputed from scratch. Exactly `epsilon = 1/20`;
no Lean. O7 stays **OPEN**; E27 keeps its label; milestone 2 is not
complete.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`).

Read first on `origin/optimal-noisy`, in repaired form only: the scope
lock; the O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-be-506.md](x10-o7-be-506.md) with
[x10-o7-be-506-review.md](x10-o7-be-506-review.md) (R-O7BE-1--4);
[x10-o7-mw-506.md](x10-o7-mw-506.md) with
[x10-o7-mw-506-review.md](x10-o7-mw-506-review.md) (R-O7MW-1--6);
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) with
[x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md) (R-O7PQ-1--5);
[x10-o7-m0-506.md](x10-o7-m0-506.md) with
[x10-o7-m0-506-review.md](x10-o7-m0-506-review.md) (R-O7M0-1--8);
[x10-o7-quant-506.md](x10-o7-quant-506.md) with
[x10-o7-quant-506-review.md](x10-o7-quant-506-review.md) (R-O7Q-1--7);
[x10-o7-w-506.md](x10-o7-w-506.md) with
[x10-o7-w-506-review.md](x10-o7-w-506-review.md) and
[x10-o7-wfix-506-review.md](x10-o7-wfix-506-review.md) (R-O7W-1--7,
R-O7WF-1--3); [x10-o7-sparse-506.md](x10-o7-sparse-506.md) with
[x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md) (R-O7SP-1--10);
[x10-o7-anti7-506.md](x10-o7-anti7-506.md) with
[x10-o7-anti7-506-review.md](x10-o7-anti7-506-review.md) (R-O7A7-1--14);
and [lemmaw-llt-506.md](lemmaw-llt-506.md),
[lemmaw-saddle-506.md](lemmaw-saddle-506.md),
[lemmaw-multi-506.md](lemmaw-multi-506.md),
[lemmaw-near-506.md](lemmaw-near-506.md) with their reviews.

## Summary of verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | The recurrence scheme and the no-truncation identity | **PASS** |
| 2 | The integer-decision forms and the `isqrt` brackets | **PASS with repairs** (R-O7D-1) |
| 3 | Table 1 at the seven dense `L`; no dense `L` certified | **PASS** |
| 4 | The `f9978f28` caveat: no claim depends on the buggy forms, reverts are caught | **PASS with repairs** (R-O7D-4; two reverts survive, recorded) |
| 5 | The `[4,600]` sweep with `465` and the `L = 5000` certificate | **PASS** |
| 6 | Scope | **PASS** |
| 7 | The verifier | **PASS with repairs** (R-O7D-2, R-O7D-3) |
| 8 | The gap-map update | **PASS with repairs** (AUDIT-STATUS added) |

## 0. Provenance and tools

The target is `16bbb703` ("exact decisions repaired in the verifier"), the
tip of `origin/research/506-s50-o7dense-20261219`; `origin/optimal-noisy`
(`607e7c59`) is already an ancestor through the merge `f93514c5`. The first
verifier commit is `f9978f28`, the note was added in `059a5376`, and
`16bbb703` changes only `verify_506_x10_o7_dense.py` relative to its parent
`f93514c5`, replacing `d_pos_nosqrt`/`eps_gt_isqrt` by
`d_pos_exact`/`eps_gt_exact`.

My independent verifier is
[verify_506_x10_o7_dense_audit.py](verify_506_x10_o7_dense_audit.py). It
shares no code with the target verifier or with any other 506 verifier. It
is written from the definitions in the notes, and it computes the per-read
coefficients by the **direct binomial expansion**

```
c_k = [z^k] (19+z)^(L-d)(1+59z)^d
    = sum_j binom(L-d,k-j) 19^(L-d-k+j) binom(d,j) 59^j
```

instead of the target's three-term recurrence; the recurrence is tested
against this route, never used by it. The dense and sweep decisions are
made in unreduced integers with **both** one-sided directions of every
square-root bracket (`isqrt(n)` and `isqrt(n)+1`; `sqrt_lower` and
`sqrt_upper` of `Var_g`, `Var_S`), so a negative decision is as rigorous as
a positive one, and with the exact `n`-based comparisons. It parses
Table 1 from the target note and the be table from
[x10-o7-be-506.md](x10-o7-be-506.md).

`python3 docs/research/verify_506_x10_o7_dense_audit.py` prints
`OK (1931 exact checks)` in about 1.5-3 minutes (99 s, 127 s and 181 s in
three runs, load-dependent) at 174 MB peak RSS, under
`ulimit -v 1500000`. `--long` checks all seven dense `L` and prints
`OK (2176 exact checks)` in 5m15s at 173 MB. `--mutations` runs the mutation
block of Section 7 (`OK (16 exact checks)` in 1m50s); `--only` selects
blocks. Exact arithmetic only: integers and `Fraction`s, no randomness, no
floating point in any decision.

## 1. Item 1: the recurrence and the no-truncation identity -- PASS

**The recurrence is exact.** I re-derived it from
`P'(z)(19+z)(1+59z) = P(z)[(L-d)(1+59z) + 59d(19+z)]`, `P = (19+z)^(L-d)(1+59z)^d`:
comparing `z^k`,
`19(k+1)c_{k+1} = (L-d+1121d-1122k)c_k + 59(L-d+d-k+1)c_{k-1}`. The target's
coefficients equal the direct binomial coefficients for every
`k <= K_L`, `d <= min(3,L)`, `L = 2..40` (block [A]), with exact
divisibility asserted at every step (an inexact step raises), and the
normalisation and exact mean of `P_d` hold. This is not an approximation:
the recurrence is the exact coefficient identity of the polynomial.

**The no-truncation identity is exact.** Lemma 4.1 of
[x10-o7-mw-506.md](x10-o7-mw-506.md) (imported audited, R-O7MW-4) gives
`E_full[(-1/59)^k]` and `E_full[59^{-2k}]`; Lemma 4.2 writes
`G_d = alpha (E_full - sum_{k<=K})`, so the `k > K` tail is exactly the
difference of the two closed forms, not a dropped remainder. I checked the
identity against the **full tail sum over `k > K` of the complete pmf**
(no recurrence) for `L = 2..60`, `d <= 3`, and the two `E_full` values
directly against the complete law; the tail is nonzero (block [B]). The
`O(L)`-bit memory claim is correct: only `c_{k-1}, c_k, S1, S2` are kept,
against `L+1` rationals of `O(L)` bits for the full pmf.

## 2. Item 2: the integer-decision forms and the `isqrt` brackets -- PASS with repairs (R-O7D-1)

The brackets are rigorous. For `p, q > 0`,
`isqrt(pq 10^{2b})/(q 10^b) <= sqrt(p/q) <= (isqrt(pq 10^{2b})+1)/(q 10^b)`,
since `isqrt(x) <= sqrt(x) < isqrt(x)+1`; I use both ends throughout.
No floating point enters any decision: everything is integer arithmetic
(and `Fraction` cross-checks at `L = 600, 1000`, block [D]).

The forms are not equivalences. With `sqn = isqrt(n) <= sqrt(n)`:

- both `d` forms use `sqn` (the "exact" one is exact in `Var_g` only), so
  the displayed inequality is **sufficient** for `d > 0`, not equivalent;
- the `eps` bracket form uses `sqrt_lower(Var_g)` and the `eps'` form uses
  `sqn`, so both are **upper** bounds of `eps`: `eps > margin` implies the
  displayed inequality, not conversely.

Hence the dense conclusion "`d <= 0` ... and `eps > margin` ... hence the
certificate fails" is not established by the target verifier as written:
`d <= 0` needs `sqrt_lower(Var_g)` with `sqn+1`, and `eps > margin` needs
`sqrt_upper(Var_g)` with `sqn+1`. I checked those opposite brackets (and
the exact `n`-based comparisons `(mu_g-mu_S)^2 n > z^2 Var_g`,
`4f^2 > margin^2 Var_g n`): at all seven dense `L` and all four window
types, `d <= 0` and `eps > margin` hold. So the assertions are true and the
decisions are correct, but the proof direction in the note is one-sided.
Repaired as R-O7D-1 (the note now defines `sqn`, distinguishes the
sufficient/necessary directions and points to this audit verifier for the
rigorous direction).

## 3. Item 3: Table 1 at the seven dense `L` -- PASS

I parsed Table 1 from the note and recomputed every row at all seven `L`
with my own code (all seven under `--long`; `L = 40000` and `46000` by
default). At every `L` and every window type:

- `d <= 0` with the upper bracket, and `eps > margin` with the lower
  bracket (rigorous, see item 2);
- the exact `n`-based decisions agree;
- the lower and upper brackets give the **same** `floor(10^6 shift)` and
  `floor(10^6 eps)`, and they equal the note's pins.

So the certificate fails at all seven dense `L` for all four window types,
and no dense `L` is certified. The failure is genuine, not a bug: the
certificate value is below the threshold in both directions (`eps` exceeds
the margin by factors `>= 3.7` at `40000` and `>= 80` at `46000`), and the
`d` failure is the tiny mean gap (`|shift| <= 44/10^6` at `40000`,
`<= 2/10^6` at `46000`). The target verifier's `DENSE` pins are generated
by its own `--emit-dense` rather than parsed from the note (R-O7D-2), so
this independent parse is the check that the note's table is the computed
one.

## 4. Item 4: the `f9978f28` caveat -- PASS with repairs (R-O7D-4)

**No claim in the note depends on the buggy forms.** Theorem D3 displays the
final forms (`sqn^2 z_den^2` in the second `d` form, `sqn^2` in the `eps'`
form), and Table 1's pins are the final ones. The one stale dependence is
textual: §6 [G] describes the `z` mutation as `z = 1`, which was the
`f9978f28` code; `16bbb703` uses `z = 3/2`. Repaired as R-O7D-4.

**Would the final verifier catch the reverted forms?** I reverted them as
mutations and ran the target's own blocks (`--mutations`):

- drop `z_den` in `d_pos_sqrt`: **SURVIVED** (the agreement checks compare
  two one-sided forms which both stay false at the tested windows);
- `d_pos_exact` without `z_den^2` (the old `n`-based form): killed (by
  block [G]);
- the mixed `eps` form as `eps_gt`: **SURVIVED**;
- `sqrt_upper_parts -> sqrt_lower_parts`: **SURVIVED** (no check tests the
  bracket direction independently).

So the final verifier would not catch two of the three reverted forms (nor a
reversed sqrt bracket) at the tested instances; the decisions are far from
the boundary there. This is a limitation of the verifier's strength, not a
false claim in the note; my audit verifier's two-sided checks cover the
bracket direction.

## 5. Item 5: the `[4,600]` sweep with `465` and `L = 5000` -- PASS

Reproduced with my own moment computation:

- `L = 4..600`: exactly `L = 465` has no certified window. At `465` the
  failure is rigorous per window: `d <= 0` or `eps > margin` or
  `E < 21/10` with the upper brackets (in fact `B` has `E in
  [0.0034,0.0035]`, far below `21/10`, with shift in `[1.2841,1.2842]`,
  and the other windows have `d <= 0`).
- The be Table 1 (13 rows, parsed from
  [x10-o7-be-506.md](x10-o7-be-506.md)): the first certified window is the
  listed one, with `d > 0`, `shift >= shift_lb`, `E >= E_lb`,
  `eps <= eps_ub`, each by exact integer comparison.
- `L in [601,640]`: every `L` certifies (the be `--long` extension).
- `L = 5000`, `w_0`: certifies, with `shift >= 47261/50`,
  `E >= 445558`, `eps <= 109/10^10`.

The reproduction is real: the coefficient route is the direct binomial
expansion, and the window profiles are checked by direct circular start
counting at `L = 4..10`.

## 6. Item 6: scope -- PASS

- No dense `L` is certified; the note says so and claims no `(MW)` instance
  there.
- `(MW)`, the pair form, `(M0)`, `(6.1)` for `L >= 601` and O7 stay
  **OPEN**; E27 keeps its label; no leaf is upgraded; milestone 2 is not
  claimed complete.
- No merged statement is contradicted. The imports are at repaired scopes:
  be Theorem CERT with R-O7BE-1 (the `Phi` hypothesis, used as `phi_ok`),
  mw Lemmas 4.1--4.3 with R-O7MW-4, m0 Theorem M0-6 with R-O7M0-1/R-O7M0-4
  and the withdrawn M0-7 (the note says the pair form, not `(M0)`, is what
  remains), anti7 Lemma 2.1 with R-O7A7-1.
- Exactly `epsilon = 1/20` (`K(a,a) = 19/20`, `K(a,b) = 1/60`).
- No new axiom, `sorry` or `admit`: the packet is a note plus a Python
  verifier, with no Lean change.

## 7. Item 7: the verifier -- PASS with repairs (R-O7D-2, R-O7D-3)

**Rerun.** `python3 docs/research/verify_506_x10_o7_dense.py` prints
`OK (1260 exact checks)` (2m34s wall, 118.7 s CPU, 40.8 MB peak RSS) and
with `--long` `OK (1941 exact checks)` (4m19s, 200.8 s CPU, 40.4 MB), both
under `ulimit -v 1500000`. The check counts match the note; the times are
longer than the note's on this loaded machine, the memory matches.

**Substance.** The blocks test the stated claims at the stated strength,
with two exceptions: the one-sided decisions of item 2 (R-O7D-1), and
`DENSE` not being parsed from the note (R-O7D-2). `[C-long]` is described as
a second route but is the same `Fraction` route (R-O7D-3). Exact values are
pinned by exact parsing (`TABLE1` is split and each field converted with
`Fraction`, never a substring test; the `DENSE` pins are integers compared
for equality), though `TABLE1` is a hard-coded copy of the be table, not
read from the be note.

**Mutations.** Fifteen tried (Section 4 and the `--mutations` output of the
audit verifier): twelve killed, three survived (the two `f9978f28` reverts
above and the sqrt-bracket reversal). No check is vacuous overall; the
survivors identify where the verifier is insensitive.

## 8. Item 8: the gap-map update -- PASS with repairs

The `o7dense` paragraph in the O7 entry is accurate about what was
computed: it is labelled "unaudited", it records the moment-computation
advance and the certificate failure, it explicitly says no dense `(MW)`
instance is certified and that the other `5994` values are not computed,
and it upgrades no label (`O7 stays OPEN; E27 keeps its label`). It carries
the note's one-sided phrasing (R-O7D-1); an AUDIT-STATUS is appended to the
entry recording the verdicts, with no label change.

## 9. Repairs

Applied on this audit branch:

- **R-O7D-1** (note, 2026-12-19): define `sqn = isqrt(n)`; the `d` forms are
  sufficient for `d > 0` (the second exact in `Var_g` only), the `eps` forms
  bound `eps` from above (so `eps > margin` implies them); the dense failure
  is checked in the opposite direction by the audit verifier.
- **R-O7D-2** (note, 2026-12-19): Table 1's floors are the bracket floors,
  shown equal to the true floors by the two-sided check; the verifier's
  `DENSE` is self-generated, not parsed from the note.
- **R-O7D-3** (note, 2026-12-19): `[C-long]` is not a second route.
- **R-O7D-4** (note, 2026-12-19): the `[G]` `z` mutation is `3/2`, not `1`.
- **R-O7D-5** (note, 2026-12-19): `eps >= 0.7125`, not `0.7126`, at
  `L = 46000`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-O7D-1--R-O7D-5 (applied on this audit branch); O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
