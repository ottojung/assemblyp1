# X10 O7 be review: independent audit of the Berry-Esseen lower tail and the exact mgf Chernoff certificate

Status: **audit review; independent.** Session 50, 2026-12-19, branch
`research/506-s50-o7beaudit-20261219`, based on
`origin/research/506-s50-o7be-20261219` (`6325e8b0`) with
`origin/optimal-noisy` (`7be749e2`) merged. Exactly `epsilon = 1/20`; no
Lean. It audits [x10-o7-be-506.md](x10-o7-be-506.md), its verifier
[verify_506_x10_o7_be.py](verify_506_x10_o7_be.py) and the O7 pointer it
added to [m2-gap-map-506.md](m2-gap-map-506.md).

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
`#506`, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Read first on `origin/optimal-noisy`, in repaired form: the scope lock; the
O7 and E27 entries of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-mw-506.md](x10-o7-mw-506.md) with
[x10-o7-mw-506-review.md](x10-o7-mw-506-review.md) (R-O7MW-1--6);
[x10-o7-qpair-506.md](x10-o7-qpair-506.md) with
[x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md) (R-O7PQ-1--5);
[x10-o7-tq-506.md](x10-o7-tq-506.md) with
[x10-o7-tq-506-review.md](x10-o7-tq-506-review.md) (R-O7TQ-4--8);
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

Independent audit verifier:
[verify_506_x10_o7_be_audit.py](verify_506_x10_o7_be_audit.py), written
from scratch with no code shared with the packet verifier,
`OK (2869 exact checks)` in about 38 s at 19 MB peak (standard library
only, integers and `Fraction`s only, no randomness, no floating point in
any decision, no substring tests; `--mutations` adds a mutation block and
prints `OK (2904 exact checks)`).

## 0. Verdicts

| # | Item | Verdict |
|---|------|---------|
| 1 | Theorem BE-lower, Esseen with `C_E = 1`, the error `<= 2f/(sigma sqrt n)` | **PASS** |
| 2 | Theorem QT, quantile transfer | **PASS** |
| 3 | Lemmas Phi-lower / Phi-upper | **PASS with repairs** (R-O7BE-3) |
| 4 | Theorem CH, exact mgf Chernoff and the saddle exponent | **PASS** |
| 5 | The honest `1.15` correction and the `z = 6/5` certificate | **PASS with repairs** (R-O7BE-1) |
| 6 | The exact sweep at `n = n_L` | **PASS** |
| 7 | `L = 465` | **PASS** |
| 8 | The consequence | **PASS with repairs** (R-O7BE-2) |
| 9 | Scope | **PASS** |
| 10 | The verifier | **PASS with repairs** (R-O7BE-4; coverage limits recorded) |
| 11 | The gap-map update | **PASS with repairs** (AUDIT-STATUS added; stale count corrected there) |

AUDIT-STATUS: <<overall **PASS with repairs** (R-O7BE-1--R-O7BE-4; O7 remains OPEN, E27 keeps its label): item 1 **PASS** (Esseen with C_E = 1, rho/(sigma^3 sqrt n) <= 2f/(sigma sqrt n) with the factor 2, and the direction Phi(-z) = 1-Phi(z); finite third moment met; the per-window law is finitely supported, hence lattice, but no non-lattice hypothesis is invoked); item 2 **PASS** (u_g(7/8) is a lower quantile and the transfer is exact); item 3 **PASS with repairs** (R-O7BE-3: Phi_lower(6/5) = 9706129/10981250 = 0.883882..., not 0.884038...; both rational bounds are correctly directed); item 4 **PASS** (the mgf bound, the saddle x = d/(e2+df) and E = n d^2(1-y)/(2 e2) are exact; e^{21/10} > 8); item 5 **PASS with repairs** (R-O7BE-1: the 1.15 correction is right - Phi(1.15) < 7/8 gives 7/8 - O(10^-4), not 7/8 - O(10^-7) - and every certificate statement uses z = 6/5, but Theorem CERT and Corollary SWEEP omitted the Phi/eps hypothesis needed by Theorem QT); item 6 **PASS** (the sweep [4,600] gives exactly 465 uncertified and 596 certified, [601,640] and 5000 certify; independently recomputed with no shared code, with direct full-k cross-checks at L = 4, 600, 601, 640 and Table 1 reproduced); item 7 **PASS** (L = 465: every window fails, B is the only positive shift, in [1.2841,1.2842], with E in [0.0034,0.0035]); item 8 **PASS with repairs** (R-O7BE-2: (M0) is (6.1) FALSE at an inert-upper pair, so at the thirteen exceptions (MW) decides (M1) negatively and the pair form is newly proved there, and at 465 (M0) holds so the pair form holds; the note's "pair form stays OPEN at 465" and "not advanced at any new L" are wrong); item 9 **PASS** (O7 OPEN, E27 label kept, no leaf upgraded, milestone 2 not complete, exactly epsilon = 1/20, no axiom/sorry/admit); item 10 **PASS with repairs** (the verifier reruns OK (3404) and --long OK (3489); exact arithmetic, no substring test; 17 mutations tried, 12 killed, the survivors being the factor-2 step in eps, two sqrt-direction changes and two weakened pins; Table 1's row identities are not pinned by it; R-O7BE-4 corrects the [D] description); item 11 **PASS with repairs** (the entry is labelled unaudited and upgrades no label, but its count 3403 is stale - the verifier prints 3404 - and its pair-form clause about 465 is corrected by the AUDIT-STATUS)>>

## 1. Theorem BE-lower and Esseen's inequality (item 1)

**PASS.** The chain is correct. With `t = mu_x - z sigma_x/sqrt n`,
Esseen at `-z` gives

```
|Pr_x[A(w) < t] - Phi(-z)| <= rho_x/(sigma_x^3 sqrt n),
```

so `Pr_x[A(w) >= t] = 1 - Pr_x[A(w) < t] >= 1 - Phi(-z) - eps
= Phi(z) - eps` because `Phi(-z) = 1 - Phi(z)`. The direction is the right
one (`u_g(7/8)` is a lower quantile: `Pr_g[A >= u_g] >= 7/8`).

The error term is exact: `|F_w| <= f` and `|mu_x| <= E|F_w| <= f` give
`|F_w - mu_x| <= 2f`, hence `rho_x <= 2f E|F_w-mu_x|^2 = 2f sigma_x^2` and
`rho_x/(sigma_x^3 sqrt n) <= 2f/(sigma_x sqrt n)`. The factor `2` is the
one that must not be dropped; my verifier checks `rho <= 2 f sigma^2`
from the exact read law at `L = 4` for both truths and all four window
types, and also checks the eventual conclusion in the conservative form.

The hypotheses: the third moment is finite because `F_w` is bounded;
`sigma_x(w) > 0` because `k` ranges over `[0,L]` with positive probability
and `F` is nonconstant above `K_L`. On "non-lattice": the per-window law is
finitely supported on rationals, so it is a lattice law in the strict
sense; the note never invokes non-lattice (the quoted `0.4690` is context
only) and the sup-norm form of Esseen's inequality, which is what is used,
is valid for lattice laws as well. No repair needed for the statement as
written.

## 2. Theorem QT (item 2)

**PASS.** `u_x(w,7/8) = max{ell : Pr_x[A(w) >= ell] >= 7/8}`; if
`Phi(z) - eps >= 7/8`, then Theorem BE-lower puts
`t = mu_x - z sigma_x/sqrt n` in that set, and `u >= t` because the set is
a down-set whose maximum exists (the tail is left-continuous in `ell` and
vanishes for large `ell`). The transferred statement is exactly the
threshold `mu_g(w) - z sigma_g(w)/sqrt n`, which is what Theorem CERT then
compares with the `S`-distribution.

## 3. The rational bounds on Phi (item 3)

**PASS with repairs.** Both bounds are rigorous and correctly directed.

- Phi-lower: for `x <= 2` the terms of `e^{-x^2/2}` decrease from `i = 3`
  on, so the partial sum through `i = 3` is a lower bound; integrating
  gives `z - z^3/6 + z^5/40 - z^7/336`, and
  `1/sqrt(2 pi) >= 100/251` because `2 pi <= 44/7 < (251/100)^2`
  (from `pi <= 22/7`, imported standard). Used at `z = 6/5 <= 2` in the
  correct direction.
- Phi-upper: the alternating partial sum with `i_max = 8` ends with a
  positive term and the terms decrease for `z <= 2`, so it is an upper
  bound of the integral; `1/sqrt(2 pi) <= 399/1000` because
  `2 pi >= 6.2784 = (1000/399)^2` (from `pi >= 3.1392`, imported
  standard). Used at `z = 1.15` in the correct direction, and the bracket
  at `1.15` is nonempty.

One repair: the decimal display of `Phi_lower(6/5)` is wrong (R-O7BE-3).
The exact value is `9706129/10981250 = 0.88388198...`, not
`0.884038...`; the inequality `> 7/8 + 1/1000` is true either way
(`7/8 + 1/1000 = 0.876`), and `Phi(6/5) = 0.884930...`.

## 4. Theorem CH (item 4)

**PASS.** The derivation is exact.

- For `u <= y < 1`: if `u <= 0`, `e^u = 1 + u + u^2 e^{xi}/2` with
  `xi in [u,0]`, so `e^u <= 1 + u + u^2/2 <= 1 + u + u^2/(2(1-y))`; if
  `0 <= u <= y`, `e^{xi} <= e^y <= 1/(1-y)` because `1 - y <= e^{-y}`.
- `M(x) = E[e^{xF}] <= 1 + x mu + x^2 e_2/(2(1-y))` and
  `log M(x) <= M(x) - 1 <= x mu + x^2 e_2/(2(1-y))`.
- Markov on `e^{x sum F_i}` gives
  `Pr[(1/n) sum F_i >= t] <= exp(-n(x(t-mu) - x^2 e_2/(2(1-y))))`, exactly
  as stated.
- With `d = t - mu > 0`, `x = d/(e_2+df)`: `y = xf < 1`,
  `1 - y = e_2/(e_2+df)`, and
  `x d - x^2 e_2/(2(1-y)) = d^2/(e_2+df) - d^2/(2(e_2+df))
  = d^2/(2(e_2+df)) = d^2(1-y)/(2e_2)`. The exponent `E` is exactly this.
- `E >= 21/10` gives `e^{-E} <= e^{-21/10} <= 1/8` because
  `e^{21/10} >= sum_{i<=6} (21/10)^i/i! > 8` (`= 8.118...`, checked with
  exact rationals).

The hypotheses `|F| <= f` and `x > 0` are met in the certificate
(`f = 59^{L-K_L-1}/56^L` is the exact maximum of `|F_w|`, and
`d > 0`).

## 5. The `1.15` correction and the `z = 6/5` certificate (item 5)

**PASS with repairs.** The correction is right: `Phi(1.15) = 0.874928...
< 7/8 = 0.875` (my exact rational upper bound gives `< 0.874983`, hence a
deficit of at least `10^{-5}`, far above the Berry-Esseen error
`O(10^{-7})` at `n_L`), so the honest chain at `z = 1.15` is
`7/8 - O(10^{-4})`, not `7/8 - O(10^{-7})`. The `7.2 x 10^{-5}` shortfall
is a property of the normal value, not of the error term. The certificate
consequently uses `z = 6/5`, where `Phi(6/5) - eps >= 7/8` holds with the
slack `> 1/1000 - eps`; every certificate statement (Theorem CERT,
Corollary SWEEP, Table 1, §6, the verifier) uses `6/5`, and the only
`1.15` occurrences are the honest remark, Lemma Phi-upper and the mutation
that is killed by it.

One repair (R-O7BE-1): Theorem CERT and Corollary SWEEP did not list the
inequality `Phi(6/5) - rho_g/(sigma_g^3 sqrt n) >= 7/8` as a hypothesis,
although the proof of CERT uses it to apply Theorem QT; `d > 0` and
`E >= 21/10` alone do not imply it for general `L, n, w`. The verifier
checks the conservative form `Phi_lower(6/5) - 2f/(sigma_g sqrt n) >= 7/8`
at every certified instance, so no computed conclusion changes; the
statement is now complete.

## 6. The exact sweep (item 6)

**PASS.** I recomputed the sweep independently with my own code (truncated
exact convolution plus the exactly derivable untruncated tails, with a
direct full-`k` summation as a cross-check at sampled lengths). At
`n = n_L = 4 B_L^4(B_L+3)`:

- `L = 4..600`: exactly `L = 465` has no certified window; the other 596
  do, and every certified row satisfies `d > 0`, `E >= 21/10` and
  `Phi_lower(6/5) - eps_ub >= 7/8`.
- `L = 601..640`: all 40 certify.
- `L = 5000`: `w_0` certifies with `shift >= 47261/50`, `E >= 445558`,
  `eps <= 109/10^10`.

The sampled lengths `4, 600, 601, 640` were checked both by the truncated
route and by the direct full-`k` route (identical exact moments), and
`5000` by the truncated route with every truncated coefficient checked
against the closed binomial formula. Table 1 reproduces exactly (13 rows,
each window being the first certified in the order `w_1, B, w_0, A^L`,
with all three pins). What I could not afford: `L = 40000` (the dense
regime), where the exact moment computation is recorded as killed by
memory pressure; I did not attempt it. The full sweep takes about 17 s in
my implementation and the whole verifier 38 s at 19 MB.

## 7. `L = 465` (item 7)

**PASS.** With the 64-digit exact brackets (both directions checked):
`w_1`, `w_0` and `A^L` have `d <= 0` (already at the upper bracket), and
`B` has `d > 0` at the lower bracket with `E` in `[0.0034, 0.0035]`
(`~0.0034403`) and shift in `[1.2841, 1.2842]` (`~1.284113`); no window
with a positive mean gap has an upper shift bracket above `1.2842`
(`A^L` is at `~0.9891`). So the threshold `21/10` is unreached and `(MW)`
is genuinely open there.

## 8. The consequence (item 8)

**PASS with repairs.** The `(MW)` claim is right: the conclusion of `(MW)`
holds at `(L, n_L)` for the 596 lengths (and for `[601,640]`, `5000`
under `--long`). One substantive statement is wrong (R-O7BE-2).

`(M0)` is `u_g(7/8) < v_S(1/8)`, which at an inert-upper pair is `(6.1)`
**false** (Lemma 3 of sparse; qpair R-O7PQ and the m0 review say it
explicitly). Since `(6.1)` holds on `[4,464] u [466,600]` and is refuted at
`465`:

- at the thirteen exceptions other than `465`, `(M0)` fails; `(MW)` plus
  the box (Theorem 3.4) forces `(M1)` to fail. `(M1)` was undecided there,
  so this is new, not "previously known".
- at `L = 465`, `(6.1)` is refuted, so `(M0)` holds and the pair form
  holds trivially. It is not open.

Hence at `n = n_L` the pair form holds for every `L in [4,600]`, and
(`--long`) at `[601,640]` and `5000` where `(MW)` is certified; it stays
open for `L >= 641`. The note's §7 sentence "at those L the statement
`(M0)` already holds from the audited exact range ... of `(6.1)`" has the
direction reversed, and "the pair form stays OPEN at 465" is wrong. No
overclaim beyond `(MW)` was found: the note understates, it does not
overstate. `(6.1)` for `L >= 601` stays open, untouched.

## 9. Scope (item 9)

**PASS.** O7 stays **OPEN**, E27 keeps its label, no leaf is upgraded,
milestone 2 is not claimed complete. Exactly `epsilon = 1/20` appears (the
channel `19/20`, `1/60`, `59/56`, `59` are all this rate); no other noise
rate is considered. No axiom, `sorry` or `admit` is introduced: the packet
touches only Markdown and a Python verifier (three files in the two packet
commits, no Lean). The goal is not changed. Source facts, the finite
computation and the proofs are kept distinct by the note's labels.

## 10. The verifier (item 10)

**PASS with repairs.** `python3 docs/research/verify_506_x10_o7_be.py`
prints `OK (3404 exact checks)` in about 9 s and `--long` prints
`OK (3489 exact checks)` in about 13 s, as the packet states. The checks
are exact (`Fraction`/integer comparisons; the only text input, Table 1, is
parsed with an exact regular expression into exact rationals; no substring
decisions) and are substantive: `P_d` against a convolution, `G_d`/`G2_d`
against a brute-force `4^L` read law, the full sweep, Table 1, and the
`--long` certificates.

I mutated the packet verifier 17 ways and ran each mutant; 12 were killed.
Survivors (reported, not claim failures):

- the factor `2` in `eps = 2fmax/(sig_lo*sqn)` is not witnessed: halving it
  still passes every check (the exact `rho <= 2 f sigma^2` step is checked
  separately in [D], but the certificate's error constant is not pinned);
- `sig_up = sqrt_upper(...)` -> `sqrt_lower(...)` and
  `sig_lo = sqrt_lower(...)` -> `sqrt_upper(...)` survive (the margins are
  large and the `465` sign does not flip);
- two deliberately weakened pins (`E >= E_lb/2`, `shift >= shift_lb/2`)
  survive, as expected for weakened lower bounds.

Killed include: dropping the factor 2 in a different place is not killed,
but the dropped `d`, the `z` sign, the `A^L` profile, `K_L = L//24`, the
`n_L` power, an emptied exception list, the certified count, the flipped
`Phi(1.15)` direction, the weakened Phi threshold, the untruncated `d = 0`
sum, the Table row count, and the widened inert-side set are all killed.

Coverage limits: Table 1's row identities (that the 13 rows are exactly
the fourteen exceptions minus `465`) are not pinned by the packet
verifier - my audit verifier pins them - and the factor-2 step above. One
documentation repair (R-O7BE-4): §9's "[D] ... with both sides pinned"
overstates the block, which checks positivity and the inequality, not the
exact values.

## 11. The gap-map update (item 11)

**PASS with repairs.** The O7 pointer added by the packet is accurate in
substance (it states `(MW)` is proved on `[4,600]` except `465`, the `465`
certificate failure, the `--long` extension, and no upgrade), is labelled
unaudited at the time it was written, and upgrades no label: O7 stays
**OPEN** and E27 keeps its label. Two inaccuracies: it says
`OK (3403 exact checks)` while the branch-tip verifier prints `3404`
(the entry predates the second packet commit), and it repeats
"`465` and `L >= 601` stay OPEN" for the pair form, corrected in §8 above.
The AUDIT-STATUS quote records both.

## 12. Repairs applied (R-O7BE-1--R-O7BE-4)

Applied in [x10-o7-be-506.md](x10-o7-be-506.md) §10 with a dated repair
note.

- **R-O7BE-1 (2026-12-19).** Theorem CERT and Corollary SWEEP now carry
  the explicit hypothesis `Phi(6/5) - rho_g/(sigma_g^3 sqrt n) >= 7/8`
  (checked conservatively as `Phi_lower(6/5) - 2f/(sigma_g sqrt n) >= 7/8`
  at every certified instance); without it Theorem QT does not apply.
- **R-O7BE-2 (2026-12-19).** The direction of `(M0)` is corrected in §7,
  Corollary PAIRFORM, the Status and the ledger: `(M0)` is `(6.1)` false
  at an inert-upper pair. The pair form is newly established at the
  thirteen exceptions (it decides `(M1)` negatively) and holds at `465`;
  it holds at `[601,640]` and `5000` (`--long`) and stays open for
  `L >= 641`.
- **R-O7BE-3 (2026-12-19).** `Phi_lower(6/5)` displayed as
  `0.883882...` (exact `9706129/10981250`), not `0.884038...`; the
  `L = 465` sentence is rephrased so that "below `21/10`" attaches to `E`.
- **R-O7BE-4 (2026-12-19).** §9's description of block [D] is corrected:
  both sides are positive and the inequality is exact, the exact values
  are not pinned.

## 13. Evidence

- Packet verifier rerun: `OK (3404 exact checks)`, about 9 s;
  `--long`: `OK (3489 exact checks)`, about 13 s.
- Independent audit verifier:
  [verify_506_x10_o7_be_audit.py](verify_506_x10_o7_be_audit.py),
  `OK (2869 exact checks)` in about 38 s at 19 MB peak, no shared code;
  `--mutations`: `OK (2904 exact checks)`, 17 mutations, 12 killed.
- Independent exact recomputation: the sweep `[4,600]` (exception `465`,
  596 certified), `[601,640]` (40 certified), `L = 5000` (the three
  pins), `L = 465` (the brackets), Table 1, and the direct full-`k`
  cross-checks at `L = 4, 600, 601, 640`.
- Gap-map verifier `python3 docs/research/verify_506_m2_gap_map.py`:
  `OK: 1219 gap-map checks passed`; `python3 scripts/check-research-docs.py`:
  `research documentation integrity checks passed`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7BE-1--R-O7BE-4** (applied on this audit branch); the Berry-Esseen lower tail, the quantile transfer, the mgf Chernoff bound and the exact sweep/Table 1/`465` computations are correct, the missing CERT hypothesis and the reversed `(M0)` direction are repaired, O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
