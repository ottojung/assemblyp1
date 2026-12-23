# Independent audit: x10-o7-interior-506 (antipodal membership, interior 2-mer separation, ZC interior mean-blindness)

Status: **independent audit note.** Session 50, 2026-12-23. Branch
`research/506-s50-o7interioraudit-20261223`, based on
`origin/research/506-s50-o7interior-20261223` at
`902435c5b133aa2440187aac240fae42b9d93064`. That tip already contains a merge
of `origin/optimal-noisy` (`f82ae2ab`); `origin/optimal-noisy` has since moved
to `106cbfcc`, which is merged into this audit branch at `43ed6c7e` (clean
auto-merge; both sides of the gap-map entry kept). Overall **PASS with
repairs**.

Target (read from scratch; I did not write it):
- [x10-o7-interior-506.md](x10-o7-interior-506.md)
- [verify_506_x10_o7_interior.py](verify_506_x10_o7_interior.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the
O7/E27 entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-orient-506.md](x10-o7-orient-506.md) and
[x10-o7-orient-506-review.md](x10-o7-orient-506-review.md) (R-O7OR-1--R-O7OR-6);
[x10-o7-agg-506.md](x10-o7-agg-506.md) and
[x10-o7-agg-506-review.md](x10-o7-agg-506-review.md) (R-O7AG-1--R-O7AG-5);
[x10-o7-off-506.md](x10-o7-off-506.md) and
[x10-o7-off-506-review.md](x10-o7-off-506-review.md) (R-O7OF-1--R-O7OF-4);
[x10-o7-sep-506.md](x10-o7-sep-506.md) (Theorem ZC, Remark ZC-1);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V, `c_B = 1/52500`, `c_= = 10^-8`);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (the audited
`B = L` sandwich); [b-gt-l-lemmaw2-506.md](b-gt-l-lemmaw2-506.md) §0 (the
reflection identity); [composition3-promise-506.md](composition3-promise-506.md)
§X5 (`X5(2)`, `X5(4)`).

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_interior_audit.py](verify_506_x10_o7_interior_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision) and
independently recomputes: `[A]` the antipodal membership - exhaustive over all
length-`h` words at `h = 6, 8`, exhaustive over the forced letter class
(`h-2` `A`s, one `C`, one `G`) at every even `h = 10..30`, and every structural
step the proof uses for all even `h = 6..120`; `[B]` the exact adjacent-pair
marginals from the read-law definition for `h = 6..1000`, the closed forms,
the gap `196/(225h)` and the mass bounds; `[C]` the exact `a > p` boundary by
direct channel sums at `h = 59471, 59472, 59473` and the corrected Chernoff
exponent at the pin; `[D]` the `B = L` scale for every `L in [59,1200]` and at
`L = 19362` with the corollary's own `n`, plus the witness that the `2^-95`
summary is not proved at `h = 6`; `[E]` Theorem 4 at `L = 2,3,4` from the exact
read laws (tensor form, interior `r`-mer means, product features, endpoint
cells); `[F]` the reversal algebra of Theorem 3; `[G]` the Bernstein/Chernoff
arithmetic; `[H]` the Theorem 1 proof census; `[I]` the `h = L` rotation-class
fibres for `L <= 5`. Run:
`OK (x10-o7-interior-506 audit, 6976 checks)`, about 1.5 s, a few tens of MB.

Packet verifier:
- before the repairs: `python3 docs/research/verify_506_x10_o7_interior.py` ->
  `OK (x10-o7-interior-506, 5154 checks)`; `--mutate` ->
  `OK (x10-o7-interior-506, 5163 checks, mutations included)`;
- after the repairs of R-O7IN-1 and R-O7IN-4: the same counts (`5154` /
  `5163`), so the note's displayed counts stay accurate.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main claims for the interior-coordinate mixed-orientation candidate correctly stated and proved at the stated scope; no overclaim that orientation-odd statistics are sufficient | **PASS with repairs** (R-O7IN-1--R-O7IN-3, R-O7IN-5) |
| 2 | Uses orient/agg/off/proj/sep facts within audited scope; not a retry of ruled-out classes | **PASS** |
| 3 | The quantitative boundary on separating the reversal family at `C N*` at `B = L` is honest | **PASS** |
| 4 | O7/E27 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 5 | Verifier runs, pinned and non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7IN-1, R-O7IN-4) |

AUDIT-STATUS: <<Independent audit `o7interioraudit-20261223` (2026-12-23), [x10-o7-interior-506-review.md](x10-o7-interior-506-review.md) §0. Verdicts (target verifier after the repairs `OK (x10-o7-interior-506, 5154 checks)` and `--mutate` `OK (x10-o7-interior-506, 5163 checks, mutations included)`, counts unchanged; audit verifier [verify_506_x10_o7_interior_audit.py](verify_506_x10_o7_interior_audit.py), `OK (x10-o7-interior-506 audit, 6976 checks)`, no shared code): overall **PASS with repairs** (R-O7IN-1--R-O7IN-5; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed, exactly `epsilon = 1/20`): item 1 **PASS with repairs** (Theorem 1 membership, Theorem 3, Theorem 4 and Corollary 6 are correct at their scopes; R-O7IN-1: the soundness Chernoff exponent has no `(L-1)` factor - the exact exponent at the pin is `3.37 x 10^16`, so the pin is `E >= 10^16`, not `10^20`; the `2^-95` conclusion survives; R-O7IN-2: the `2^-95` error is pinned only at `h = 38722` (and at `B = L` on `[59,1200]`), not for every even `h <= 59471`; at `h = 6` the displayed completeness bound is about `31.5`; R-O7IN-3: Theorem 1's "remaining windows coincide" sentence is false for `A^{h-2}GC` - the `C`-only window is `C A^{L-1}` - and is removed; R-O7IN-5: "all separating power is in `N-N^T`" sharpened to "no function of the even part alone separates"); item 2 **PASS** (all imports - `(R)`, `(T1)`, `(T3)`, `(T4)`, `(ZC)`, `(ZC-T1)`, `(ZC-E)`, `(X5)`, `(NS)` - used at their audited scopes, `(ZC)` at the R-O7OR-3 pin `C_0 <= 10^12`; `V_ord` is not a `T(g)`/`W_r(g)`-projection, not a reversal-invariant per-read aggregate, not endpoint-only, not `BTAG`/Lemma SEP/fixed-order/sub-`L/8`); item 3 **PASS** (explicit `C = 2 x 10^14`, labelled far from sharp, `O(1)` reads and the exact KL divergence recorded open); item 4 **PASS** (O7/E27 stay OPEN, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`); item 5 **PASS with repairs** (pinned counts reproduce and the blocks are substantive; R-O7IN-1 fixes the exponent formula and the pin, R-O7IN-4 makes the `L = 19362` pin use Corollary 6's `n = 2^20 L (t+2)` instead of `128 L^5`)>>

## 1. Item 1: the main claims

**PASS with repairs.** I re-derived every theorem and recomputed the finite
instances independently.

**Theorem 1 (antipodal membership) - correct after R-O7IN-3.** Primitivity:
a period `d` would move the unique `C` onto itself, so `h | d`. The fibre
argument is right: `L #a(y) = L #a(x)` forces `#C(y) = #G(y) = 1`, the
both-letter window count is a function of the window multiset and equals
`L-1` only at cyclic distance `1`, so `y` is a rotation of `A^{h-2}CG` or
`A^{h-2}GC`; the `CG`-windows of the first and the `GC`-windows of the second
are disjoint and `x` has `L-1` of the first kind. Two proof sentences were
wrong and are repaired: the distance estimate is `3` at `d = L+1` (not `2`),
and the "remaining windows coincide" sentence is false for `A^{h-2}GC`. My
audit verifier confirms the conclusion exhaustively at `h = 6, 8`, over the
forced letter class at every even `h = 10..30`, and every structural step at
every even `h = 6..120`.

**Theorem 2 (interior 2-mer separation) - correct after R-O7IN-1 and
R-O7IN-2.** I re-derived the completeness Bernstein chain
(`2 exp(-3nP/2440)` per cell, union `32 exp(-n/2928000)`, using
`400(2+1/30) = 2440/3` exactly) and the exact cell gap
`(19/20-1/60)^2 = 196/225`. The `a > p` boundary is exactly `h = 59472`:
`a - p = (59472-h)/(72000h)`, confirmed by direct channel sums at `59471`,
`59472`, `59473`. The soundness display, however, had an extra `(L-1)`:
`Z_i in [0,L-1]` has mean `(L-1)p`, and scaling to `[0,1]` gives the exponent
`n p (z ln z - z + 1)`, not `n(L-1) p (...)` (Bernstein with the note's own
variance bound gives the same scale, `3nP/2440`). At the pin the exact
correct exponent is `3.37 x 10^16`, so `E >= 10^20` was not the Chernoff
exponent; it is still far above `95 ln 2`, so both errors remain at most
`2^-95` at `h = 38722`. The stronger summary "both errors at most `2^-95` for
every even `h <= 59471`" is not what is proved (R-O7IN-2): at `h = 6`,
`n = 46656` and `32 exp(-n/2928000) > 2^-95` because `n < 2928000*100*ln 2`
(using `ln 2 >= 2/3`); the soundness exponent also tends to `0` as
`h -> 59472`. The note, the ledger and the gap-map paragraph now say
`2^-95` at the pin only.

**Theorem 3 (r-threshold and even part) - correct after R-O7IN-5.** `M_1`
is reversal-invariant and blind by (T1) at the pair with equal letter
multisets; `r = 2` separates by Theorem 2. `N_{ab}(rev Y) = N_{ba}(Y)` is
coordinatewise, so the even part has equal law under `x` and `rev(x)` and the
odd part flips sign in law and mean; I recomputed the per-read even/odd
identities exactly at `h = 6, 8, 10`. The original "all separating power is
in `N-N^T`" is imprecise for a joint function; the repair states the precise
consequence (no function of the even part alone separates).

**Theorem 4 (ZC interior mean-blindness) - correct.** From `(ZC-T1)`'s tensor
form, `D` carries `(delta_C-delta_A)` at one endpoint and its negative at the
other; summing over a missing endpoint annihilates each term. An `r`-mer with
`r <= L-1` always misses an endpoint, and the interaction-kernel expansion is
a sum of products of such factors (both the `D q_g` and the `D D` term). I
recomputed the tensor form, all interior `r`-mer means, product features and
the endpoint cells at `L = 2,3,4`; the endpoint gap is exactly
`+-98/(225h)`, and the full read indicator has nonzero mean, so the `r <= L-1`
restriction is needed. This is a mean statement only, as the note says.

**Theorem 5 (mixed candidate at the stress instances) - correct,
pair-level.** The conjunction is sound where one component is, and complete
because both are; the union bound gives `1-2^-94`. The completeness of
`V_ord` and `V_end` is the same Bernstein chain for every circular candidate,
and the soundness halves are Theorem 2 here (antipodal) and the audited ZC
endpoint separation. This is a pass at two explicit instances, not a shared
certificate, and the note says so.

**Corollary 6 (`B = L`) - correct; pin repaired (R-O7IN-4).** At `h = L`
every `L`-window fibre is a rotation class (I checked this exhaustively for
`L <= 5`), and `g = rev(x)` is not a rotation for `L >= 3`. With
`n = 2^20 L(t+2)`, `t = 3`, the exact corrected Chernoff exponent at
`L = 19362` is `136351...`, far above `95 ln 2`, and `n/2928000 >= 105`; the
budget `n <= 2 x 10^14 N*` follows from `(X5)(4)` with `t+2 <= (5/3)(t+ln L)`.
The packet verifier checked the exponent only at `n = 128 L^5` for
`L = 19362` (and at `[59,1200]`), so its `L = 19362` pin did not test the
corollary's `n`; the pin now uses the corollary's `n`.

**No sufficiency overclaim.** The note calls Theorems 2 and 5 pair-level,
says `V_ord` alone cannot be the shared `(P-sound)` check at ZC (Theorem 4),
and constructs no shared certificate. It does not claim that
orientation-odd statistics are sufficient; the odd part is only what
separates the reversal pair, and ZC still forces an endpoint component.

## 2. Item 2: use of the audited sources

**PASS.** Every import is used at its audited scope. `(R)` and `(T1)` are
o7agg Lemma 3 / o7orient Theorem 1; `(T3)` is o7orient Theorem 3 (endpoint
blindness at the antipodal family); `(T4)` is o7orient Theorem 4;
`(ZC)` is x10-o7-sep Theorem ZC, quoted with the R-O7OR-3 pin
`C_0 <= 10^12` at `L = 19362`; `(ZC-T1)` is o7agg Theorem 1; `(ZC-E)` is
o7agg Theorem 2 / o7orient Proposition 5, both used at the pinned instance
(consistent with the R-O7AG-1 repair); `(X5)(2)` (`c_B = 1/52500`) and
`(X5)(4)` (`c_= = 10^-8`, `feasible5U_NstarLB_le`) match
composition3-promise §X5 and `AssemblyP1/Noisy5LowerBoundAssembly.lean`;
`(NS)` matches full-read-nstar-sharp's audited
`10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`.

Not a retry: `V_ord` is an ordered adjacent-pair aggregate over the whole
read, so it is not a `T(g)`- or `W_r(g)`-projection, not a per-read aggregate
of a reversal-invariant feature (o7agg Theorem 3), not endpoint-only
(o7orient Theorem 3), not `BTAG`/Lemma SEP, and not a fixed-order/span-`R`
check with `R` independent of `L` (its queried union is all `L` positions).
The note's use of the ZC pair is as a stress test, exactly as in the audited
o7agg/o7orient notes.

## 3. Item 3: the `B = L` quantitative boundary

**PASS.** Corollary 6 is a pair-level statement for the explicit pair
`(x_L, rev(x_L))` at `B = L`: `V_ord` is `(P-complete)+(P-sound)` at
`n = 2^20 L(t+2)`, and `n <= 2 x 10^14 N*(L,L,1/8)` from the audited lower
bound, so the reversal pair is separable at `C N*` with an explicit constant.
The note is honest that `2 x 10^14` is far from sharp, that whether `O(1)` or
`1` reads suffice is open, and that the exact KL divergence is not
established; it does not claim that the reversal pair is the worst pair. The
final sentence of Remark 6.1 ("`N*(L,L) = Theta(...)` is dictated by other
pairs") is an interpretation rather than a theorem - it should be read as
"this pair does not force the lower bound" - but it is not a mathematical
claim used anywhere. The one genuine gap was the verifier pin, repaired as
R-O7IN-4.

## 4. Item 4: O7/E27, epsilon, axioms

**PASS.** O7 and E27 are stated OPEN in the status line, Result item 7,
Section 7 and the ledger; no leaf or milestone is upgraded. Exactly
`epsilon = 1/20` is used, with no other rate. The note is not Lean and
contains no `axiom`, `sorry` or `admit`; the target commit touches only the
note, the verifier and the gap-map paragraph.

## 5. Item 5: the verifier

**PASS with repairs.** The packet verifier reruns as stated (`5154` /
`5163`) and is substantive: `[A]` is an exhaustive fibre census at
`h = 4, 6, 8`; `[B]` checks the structural steps at `h = 6..120`; `[C]`
checks exact rational cell identities and the endpoint-vs-adjacent contrast;
`[D]` pins the boundary and the `h = 38722` budget; `[E]` is an exact
read-law computation of the ZC interior sums at `L = 2..5`; `[F]` pins the
`h = L` instance; `[G]` contains semantic wrong-variant checks (not source
mutations - the usual pattern of the 506 verifiers).

Defects found and repaired:
1. **R-O7IN-1.** `chernoff_exponent` multiplied by `(L-1)`, and `[D]`/`[F]`
   pinned `E >= 10^20`. The exponent is `n p (z-1)^2/(2z)`; the exact pin
   value is `3.37 x 10^16`, so the pins are now `>= 10^16` (`[D]`) and
   `>= 10^5` (`[F]`, at the corollary's smaller `n`). Counts unchanged.
2. **R-O7IN-4.** `[F]` pinned `L = 19362` at `n = 128 L^5`, not at
   Corollary 6's `n = 2^20 L(t+2)`, while the `[59,1200]` loop did not
   include `19362`; the pin now uses the corollary's `n` and the `X5(4)`
   budget is checked at it. Counts unchanged.

The remaining blocks test their stated claims. My audit verifier supplies an
independent implementation and the pins the packet omits (the corrected
exponent at the pin and for every `L in [59,1200]`, the `2^-95` witness at
`h = 6`).

## 6. Repairs (R-O7IN-1--R-O7IN-5)

- **R-O7IN-1 (note Theorem 2 and its proof, §0 item 2, §8 `[D]`; verifier
  `chernoff_exponent`, `[D]`, `[F]`).** Removed the spurious `(L-1)` factor
  from the soundness Chernoff exponent and lowered the pins accordingly
  (`10^16` at `h = 38722`, `10^5` in `[F]`); the `2^-95` conclusion is
  unchanged.
- **R-O7IN-2 (note status line and ledger; gap-map paragraph).** The
  `2^-95` error bound is attributed to the pinned `h = 38722` only; the
  separation `a > p` is what holds for every even `h <= 59471`.
- **R-O7IN-3 (note, Theorem 1 proof).** Corrected the distance estimate
  (`d in {1,h-1}`) and removed the false "remaining windows coincide"
  sentence, replacing it by the disjointness argument that is actually used.
- **R-O7IN-4 (verifier, `[F]`).** The `L = 19362` pin now uses Corollary 6's
  `n = 2^20 L (t+2)`; counts unchanged.
- **R-O7IN-5 (note, Theorem 3/§0 item 3).** "All separating power is in
  `N-N^T`" sharpened to the precise statement: no function of the even part
  alone separates.

All are applied on this audit branch; none changes a proved conclusion. The
removal of a draft sentence ("Hmm, the exact boundary statement ...") from
Theorem 2's proof is part of R-O7IN-1's cleanup.

## 7. Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1699 gap-map checks passed` (at the final tip, after the
  `origin/optimal-noisy` merge).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

The O7/E27 entry keeps its OPEN label; only an AUDIT-STATUS paragraph is
added after the `o7interior` paragraph.

## 8. Scope / epistemic boundary

The audited results are: an in-class antipodal family for every even `h`
(Theorem 1), a pair-level `C_0 N*` separation of that pair by an interior
ordered 2-mer aggregate (Theorem 2), a mean-blindness statement at ZC
(Theorem 4), a pair-level mixed stress pass at two instances (Theorem 5) and
a pair-level `B = L` boundary with an explicit constant (Corollary 6), at
exactly `epsilon = 1/20`. They are not a shared certificate, not a uniform
`B`-scaled separation lemma, not a lower bound, and do not close O7/E27 or
milestone 2; they say nothing about other noise rates. `(O3)`, Lemma W in
general, `(H-cov)`, `(6.1)` for `L >= 601` and the pair form are untouched.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7IN-1--R-O7IN-5: Chernoff exponent and pins, `2^-95` range wording, Theorem 1 proof prose, `[F]` pin at Corollary 6's `n`, and the Theorem 3 wording; no change to the membership, boundary, ZC or `B = L` conclusions). O7/E27 remain OPEN.**
