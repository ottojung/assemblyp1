# Independent audit: x10-o7-klbound-506 (matching `KL >= c/L` lower bound for the `B = L` reversal pair)

Status: **independent audit note.** Session 51, 2026-12-23. Branch
`research/506-s50-o7klboundaudit-20261223`, based on
`origin/research/506-s50-o7klbound-20261223` at
`599d13d132966306f9372072330ac4b7a9e9a20f`; `origin/optimal-noisy` at
`a1e7b5a1` is merged into it first (clean auto-merge; both sides of the
gap-map entry kept). Overall **PASS with repairs**.

Target (read from scratch; I did not write it):
- [x10-o7-klbound-506.md](x10-o7-klbound-506.md)
- [verify_506_x10_o7_klbound.py](verify_506_x10_o7_klbound.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the
O7/E27 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-combined-506.md](x10-o7-combined-506.md) and
[x10-o7-combined-506-review.md](x10-o7-combined-506-review.md)
(R-O7CO-1--R-O7CO-4); [x10-o7-interior-506.md](x10-o7-interior-506.md) and
[x10-o7-interior-506-review.md](x10-o7-interior-506-review.md)
(R-O7IN-1--R-O7IN-5); [shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, `C_BL = 3 x 10^14`, `c_= = 10^-8`, `c_B = 1/52500`).

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_klbound_audit.py](verify_506_x10_o7_klbound_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision) and
carries the read law in the scaled integer form
`q_x(y) = mass_x(y)/(h 60^L)`, `mass_x(y) = sum_w D_w(x) 57^{d(y,w)}` - a
different computation route from the target's per-position `Fraction`
products. It re-derives the mean constant and the telescope at `L = 3..7`,
the exact range and two independent 5-colourings, a rigorous rational mgf
certificate `E_x exp(t(z-a)) <= exp((5/2)57^4 L t^2)` at several `t`, the
Donsker-Varadhan constant, the finite Pinsker/`chi^2` consequences, the sign
test arithmetic, the `B = L`, ZC and antipodal instances, and the budget.
Run: `OK (x10-o7-klbound-506 audit, 5718 checks)`, about 19 s;
`--mutate`: `OK (x10-o7-klbound-506 audit, 5726 checks, mutations included)`;
also run under `ulimit -v 1500000` (peak well under 1.5 GB).

Packet verifier:
- `python3 docs/research/verify_506_x10_o7_klbound.py` ->
  `OK (x10-o7-klbound-506, 6044 checks)` (6.5 s; the gap-map note records
  about 6 s at 19 MB);
- `--mutate` -> `OK (x10-o7-klbound-506, 6051 checks, mutations included)`;
- per block: `[A] 72`, `[B] 1273`, `[C] 33`, `[D] 24`, `[E] 4642`, `[F] 7`;
- after the repair of R-O7KL-2: the same counts (`6044` / `6051`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The KL `>= c/L` lower-bound argument is correct (Freedman/Bernstein with the exact conditional variances, or the pair-count expansion), and the constant is explicit and correctly derived | **PASS with repairs** (R-O7KL-3; the first two named routes are not attempted, see §1) |
| 2 | The `Theta(L)` conclusion is correctly scoped, does not overclaim O7 closure, and the antipodal variant is handled or honestly left open | **PASS with repairs** (R-O7KL-1, R-O7KL-4) |
| 3 | Every candidate is checked against ZC and the antipodal family and against Definition P/V at the benchmark budget; no retry of ruled-out classes | **PASS** |
| 4 | O7/E27 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier reruns and is pinned/non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7KL-2; audit verifier 5718 checks) |

AUDIT-STATUS: <<Independent audit `o7klboundaudit-20261223` (2026-12-23), [x10-o7-klbound-506-review.md](x10-o7-klbound-506-review.md) §0. Verdicts (target verifier after the repairs `OK (x10-o7-klbound-506, 6044 checks)` and `--mutate` `OK (x10-o7-klbound-506, 6051 checks, mutations included)`, counts unchanged; audit verifier [verify_506_x10_o7_klbound_audit.py](verify_506_x10_o7_klbound_audit.py), `OK (x10-o7-klbound-506 audit, 5718 checks)`, no shared code): overall **PASS with repairs** (R-O7KL-1--R-O7KL-4; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`): item 1 **PASS with repairs** (the 5-colouring, Hoeffding per colour class, generalized Hoelder and Donsker-Varadhan chain is correct and `c = 2a^2/(5·57^4) >= 1/4` is explicit; R-O7KL-3: the Lemma 3.2 case list omitted the wrap-around neighbour at `j = L-2`, the conclusion stands; the Freedman/Bernstein and pair-count-expansion routes named in the packet are not attempted and are recorded as not done); item 2 **PASS with repairs** (the `Theta(L)` statement is pair-level: `n = o(L)` fails by the audited KL upper bound and `n = 40L` suffices by the sign test; the antipodal family is honestly left open with the verified non-constancy of `E_i[z]`; R-O7KL-1: the sum error tends to `1`, the average error to `1/2`; R-O7KL-4: "no statement at ZC/antipodal" narrowed to "no lower bound"); item 3 **PASS** (ZC mean-blindness and the antipodal witnesses recomputed; no Definition P/V label is changed since no certificate is built; no ruled-out class is retried); item 4 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 5 **PASS with repairs** (counts pinned and blocks substantive; R-O7KL-2: the `[E]` budget pin tested `20L` while the note's claim is `n = 40L`, now `40L`; the independent verifier adds a rigorous mgf certificate and a Pinsker cross-check).>>

## 1. Item 1: the `KL >= c/L` argument

**PASS with repairs (R-O7KL-3).** The note does **not** use a Freedman or
Bernstein martingale bound, and it does not expand the pair-count law: the
ledger records both as not done, and the packet's recommendation
([x10-o7-combined-506.md](x10-o7-combined-506.md) §Ledger) named exactly those
two routes. What it proves instead is a sub-Gaussian mgf bound; I re-derived
it line by line and it is correct:

- **Mean (Lemma 2.1).** Under the hidden-window law `P_i`, the letters are
  independent with `Pr[Y_j = u] = 1/60 + (14/15)[u = U_j]`. Expanding the two
  pair terms gives `c^2 S + c dm (B(U_j)+A(U_{j+1})) + dm^2 t(U_j,U_{j+1})`
  and the same with `j-1`; the `A`-sums telescope around the cycle, leaving
  `E_i[z] = dm^2 sum_j (t-t^T)(U_j,U_{j+1})`. At `h = L` the cyclic pair
  multiset is that of `x_L`, so the value is `i`-independent:
  `(14/15)^2 (3246 + 2/57) = 36264704/12825`. I recomputed `E_i[z]` for every
  `i` by brute force at `L = 3..6` and the telescope at `L = 3..7`.
- **Range (Lemma 3.1).** `xi_j = t(Y_j,Y_{j+1}) - t(Y_j,Y_{j-1})` has exact
  range `2(57^2-1) < 2·57^2` (the target's own exact pin is `2(57^2-1)`;
  the note's displayed `2(57^2-57^{-2})` is a correct looser bound).
- **Colouring (Lemma 3.2).** A valid 5-colouring exists for every `L >= 2`.
  The original proof's case list for `j = L-2` missed the already-coloured
  position `0` at distance `2`; the uniform count "at most the four positions
  at circular distance `1` or `2`" is the correct argument (R-O7KL-3). My
  verifier checks a reverse greedy for `L = 2..64` and the forward greedy for
  `L = 2..30`, plus the fact that `L = 5` forces all five colours.
- **mgf (Lemma 3.3).** Same-colour `xi_j` are functions of disjoint
  `Y`-windows, hence independent; Hoeffding gives
  `E_i exp(s(Z_r-E_i Z_r)) <= exp(s^2 n_r 57^4/2)`; generalized Hoelder with
  five factors and `s = 5t` gives `exp((5/2)57^4 L t^2)`; averaging over `i`
  uses `E_i[z] = a = E_x[z]`, and `q_g = rev_* q_x`, `z(rev y) = -z(y)` gives
  the `q_g` display. The Hölder/Hoeffding arithmetic is exact:
  `(1/5)·25·(2·57^2)^2/8 = (5/2)57^4`.
- **Constant (Theorem 4.1).** Donsker-Varadhan with `f = tz` gives
  `KL >= 2at - (5/2)57^4 L t^2`, whose supremum is
  `2a^2/(5·57^4 L) = c_KL/L`, `c_KL = 2630257512415232/8681288209903125 =
  0.302980...`; `c_KL >= 1/4` is the exact inequality `8a^2 >= 5·57^4`. Both
  are recomputed exactly.

My verifier also certifies the mgf inequality numerically with rigorous
rational brackets of `exp` at `t in {(1/4) t*, t*, 4 t*}` in both signs (the
series remainder is bounded), for `L = 3..5`, and reproduces the 2k-th
moment bounds `E_x[(z-a)^{2k}] <= (2k-1)!! (2V)^k` for `k <= 3`, `L = 3..6`.
The bound is deliberately loose (the sub-Gaussian proxy `(5/2)57^4 L` exceeds
the exact variance `2aL + c_0` by about four orders of magnitude); a
variance-aware Bernstein/Freedman argument with the exact conditional
variances of the hidden chain would improve the constant and is left as
recommended future work, not claimed.

## 2. Item 2: the `Theta(L)` scope and the antipodal family

**PASS with repairs (R-O7KL-1, R-O7KL-4).** The statement is pair-level and
correctly decomposed: `n = o(L)` cannot separate (imported audited from
o7combined Corollary 4.4, which uses the KL upper bound `1.06 x 10^16/L`),
while the sign test at `n = 40L` has sum error at most `1/8` (proved here:
the Chernoff exponent is `n a^2/(10·57^4 L)`, exactly `4a^2/57^4 >= 3` at
`n = 40L`, and `2e^{-3} < 1/8` since `e^3 > 20`). The note says "the critical
read count of this pair", not of the class, and O7 is never upgraded. The
KL lower bound is what pins `KL = Theta(1/L)`; the no-`o(L)`-reads direction
comes from the audited upper bound, as the note's attribution says.

Two wording repairs:
- **R-O7KL-1 (Corollary 5.1(i)).** The displayed lower bound on the *sum*
  error, `1 - sqrt(n·5.3 x 10^15/L)`, tends to `1` for `n = o(L)`; it is the
  *average* error that tends to `1/2`. The note now says both.
- **R-O7KL-4 (§0 item 8, §7).** "No statement at ZC or the antipodal
  family" is false as written (§6 does state mean-blindness at ZC and
  non-constancy at the antipodal family); the intended and true claim is "no
  lower bound" there. Narrowed.

The antipodal variant is honestly left open: at `h = 2L-2` the window is not
the whole genome, `E_i[z]` varies with `i` (exactly two values `{0,a}` at
`h = 6,8,10`, recomputed), so the step `E_i[z] = E_x[z]` of Lemma 3.3 fails
and no lower bound is claimed for that family; the note says a transfer would
need a control of the fluctuation. That is correct - averaging over `i`
still gives `E_x[z]`, but the mgf bound would need `max_i |E_i[z] - a|`.

## 3. Item 3: ZC, the antipodal family, Definition P/V, ruled-out classes

**PASS.** The note checks the two stress instances the packet names: at ZC
the mean-difference route is empty (`E_S[z] = E_g[z] = 0` at `L = 3,4`,
recomputed exactly, consistent with the audited o7interior Theorem 4), and at
the antipodal family the route does not transfer (above). It constructs no
certificate or verifier, so it changes no Definition P/V label, and it says
so; at the benchmark budget it only compares `n = 40L` with the audited
`N*` lower bound (`40L` is far below `C_BL N*` at the pinned `L = 19362`,
`t = 3`, with `ln 19362 > 9` certified). The `B = L` reversal pair is the
pair of the audited o7combined/o7interior notes, not a ruled-out class; the
note retries no `BTAG`, Lemma SEP, fixed-order/sub-`L/8`, `T(g)`- or
`W_r(g)`-projection, and no endpoint-only reversal-invariant aggregate. The
ZC pair is used only as a stress test, as in the audited notes.

## 4. Item 4: O7/E27, `epsilon`, axioms

**PASS.** O7 and E27 are stated OPEN in the status line, Result item 8,
Section 7 and the ledger; no leaf or milestone is upgraded. Exactly
`epsilon = 1/20` is used throughout, with no other noise rate. The target
commit touches only the note, the verifier and the gap-map paragraph; there
is no Lean change, and the note contains no `axiom`, `sorry` or `admit`.

## 5. Item 5: the verifier

**PASS with repairs (R-O7KL-2).** The packet verifier reruns as stated
(`6044` / `6051`) and is substantive: `[A]` brute-forces `E_x`, `E_g`, the
per-`i` means and the telescope against the exact read law at `L = 3..6`;
`[B]` pins the exact range and the colouring at `L = 2..30`; `[C]` checks the
Hölder/Hoeffding arithmetic, exact moments and a certified mgf comparison;
`[D]` pins `c_KL` and the `chi^2` comparison; `[E]` contains the pair-class,
ZC, antipodal, witness and budget computations; `[F]` is a set of semantic
wrong-variant checks (not source mutations), each rejected by the property it
attacks. Every check is fatal on failure and the arithmetic is exact.

Found:
- **R-O7KL-2 (verifier `[E]`, note §6).** The budget pin was `20L <= C N*`
  although the note's object is `n = 40L`; the pin and the note's display are
  now at `40L`. (Numerically both are far below the budget; the weaker pin
  just did not back the stated claim.) Counts unchanged.
- Recorded, not changed: `[A]`'s `Var_x = Var_g` and `[D]`'s
  `4a^2 < 4·57^4` are true but used by no proof step; `[B]`'s
  `range <= 2(57^2-57^{-2})` is implied by the exact-range pin just before
  it. The verifier has no per-block count assertion, so the pinned totals are
  the non-vacuity record (as in the other 506 verifiers).

My audit verifier covers the same finite claims by different routes and adds
what the packet omits: the rigorous mgf bracket (not only moments), the
Pinsker consequence `2 TV^2 >= c_KL/L` with the exact TV at `L = 3..6`, the
`chi^2 = E_g[(z/T^rev)^2]` identity, the exact ratio identity
`mass_x(y) T(rev y) = mass_g(y) T(y)` and the exact witness pins
`94279/4903`, `1`, `1797/1013`, `102429/103213`.

## 6. Repairs (R-O7KL-1--R-O7KL-4)

- **R-O7KL-1 (note, Corollary 5.1(i)).** The sum-error bound tends to `1`,
  not `1/2`; the average error tends to `1/2`. Wording only.
- **R-O7KL-2 (verifier `[E]`, note §6).** The budget comparison is at
  `n = 40L`, not `20L`. One check, count unchanged.
- **R-O7KL-3 (note, Lemma 3.2 proof).** The case list now covers the
  wrap-around neighbour at `j = L-2` via the uniform "positions at circular
  distance `1` or `2`" count; the conclusion (five colours suffice) is
  unchanged.
- **R-O7KL-4 (note, §0 item 8 and §7).** "No statement at ZC or the
  antipodal family" narrowed to "no lower bound", which is what the note
  actually establishes.

All are applied on this audit branch; none changes a proved conclusion.

## 7. Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1726 gap-map checks passed` (`1724` before the AUDIT-STATUS
  paragraph was added).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

The O7/E27 entry keeps its OPEN label; only an AUDIT-STATUS paragraph is
added after the `o7klbound` NOTE paragraph.

## 8. Scope / epistemic boundary

The audited results are: an exact per-rotation mean constant for the `B = L`
reversal pair (Lemma 2.1), a sub-Gaussian mgf bound from a 5-colouring
(Lemma 3.3), a matching-rate KL lower bound `KL >= 1/(4L)` (Theorem 4.1) and
the pair-level `Theta(L)` read-count statement (Corollary 5.1), at exactly
`epsilon = 1/20`. They are not a shared `(P-sound)` certificate, not a
`B`-scaled separation lemma uniform over truths and candidates, not a general
lower bound on `N*` and not a milestone completion. The exact limit
`lim L KL`, the optimal constant, the antipodal family, `(O3)`, Lemma W in
general, `(H-cov)`, `(6.1)`, the pair form and O7/E27 remain **OPEN**. No
statement is made for another noise rate, and no Readme/manuscript/Lean
change is involved.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7KL-1--R-O7KL-4: the sum-error limit wording, the `40L` budget pin, the Lemma 3.2 case list and the "no lower bound" scope wording; the 5-colouring/Hoeffding/Hoelder mgf bound, the Donsker-Varadhan constant `2a^2/(5·57^4 L) >= 1/(4L)` and the pair-level `Theta(L)` statement are correct. O7/E27 remain OPEN.)**
