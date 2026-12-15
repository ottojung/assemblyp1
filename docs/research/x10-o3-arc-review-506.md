# Independent audit of the O3-arc note: the Arc Lemma counterexample for bordered `g`, and `(SOUND_MARK)` refuted as stated / proved on a part (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O3)

Status: **independent audit research note, PASS / PASS with repairs / FAIL
per item; repairs R-ARC-1 and R-ARC-2 recorded in Section 7 (R-ARC-1
applied to [x10-o3-arc-506.md](x10-o3-arc-506.md) Section 5, R-ARC-2 appended
as a dated correction to [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md)
Section 4 without rewriting it); no closure is claimed, no general lower
bound is proved, and O3 stays OPEN.**

Session 50, 2026-12-15, branch `research/506-s50-o3arcaudit-20261215`, based
on `origin/research/506-s50-o3arc-20261215` (tip `57c308b5`) with
`origin/optimal-noisy` merged in first at `3b939073`. The audited packet is
[x10-o3-arc-506.md](x10-o3-arc-506.md) and its exact verifier
[verify_506_x10_o3_arc.py](verify_506_x10_o3_arc.py) (17,084 checks; rerun
here: all pass, about 21 s). **I wrote none of it.** Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. The scope is the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2) as read through the O3 leaf of
[m2-gap-map-506.md](m2-gap-map-506.md) and
[m2-plan-506.md](m2-plan-506.md) Section 3.4.

Independent exact checker written for this audit:
[verify_506_x10_o3_arc_audit.py](verify_506_x10_o3_arc_audit.py) (written
from scratch; standard library and `fractions.Fraction` only; no randomness;
no floating point in any decision; 30,733 checks, about 2 s
single-process). It does not import, copy or run the packet's verifier.

Labels: **proved** (an argument in this audit), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a named merged note with an independent audit, at its scope),
**standard** (a named external theorem), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Arc Lemma counterexample exactly at every `L >= 400`: `g, S in C_506` under each fibre convention, hypotheses (a)-(c), the overlap and the uncovered position; Theorem ARC-UNB | **PASS**: the exact pair is confirmed (difference `0` in (a)-(c), arcs at distance `L-1` overlapping in one position and leaving one uncovered, `|S| = 2L != |g|`), and ARC-UNB's proof is correct. The merged review's remark "already proved for unbordered `g`" needs the anchored reading (R-ARC-2, correction to [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md) Section 4) |
| 2 | Theorem OBS-EXT: the construction, the `7/10` bound, and that it really refutes `(SOUND_MARK)` as specified | **PASS**: all statistic means coincide exactly, the exact Chebyshev bookkeeping at `u = 40` gives failure `<= 1/10` per family, so the wrong candidate is accepted with probability `>= 7/10` at `n1 >= C0 N*` and `n1 >= K L^2 u`, for every proposed `C0, K` |
| 3 | Theorem MARK*: the class `H_mark*`, the added checks, completeness constant `1.05*10^15`, soundness constant `10^12` for `B > L`, the `u >= 3` range, `O(nL)` worst-case work, length-blindness | **PASS with repair** R-ARC-1: every component is correct except the intermediate completeness marker exponent `43u`, which is false (the displayed chain drops the factor `8` of `1/Bcap^2` and a `sqrt L`; the correct bound is `2.45u`). Since `2.45u >= (u+4) ln 2` for `u >= 3`, the failure allocation and hence the theorem are unaffected |
| 4 | The remainder list is exact and complete; the `Rem_R1` findings are reported without overclaiming | **PASS**: the five remainder items are exactly the negations of the hypotheses of Theorem MARK*, and `Rem_R1` is left open with two families ruled out, no witness and no emptiness proof |
| 5 | Scope: O3 OPEN, nothing upgraded | **PASS**: no leaf changes status; no milestone completion is claimed; the gap-map O3 entry stays `OPEN` |

AUDIT-STATUS: <<item 1 **PASS** (ARC-FAIL exact at every `L >= 400`; ARC-UNB correct; the merged review's "unbordered `g`" remark is corrected to anchored-unbordered `g_P`, R-ARC-2); item 2 **PASS** (OBS-EXT refutes `(SOUND_MARK)` as specified for every `C0, K`); item 3 **PASS with repair** (R-ARC-1: the completeness marker exponent `43u` is false, the correct bound `2.45u` still gives the allocation); item 4 **PASS**; item 5 **PASS**; `O3` stays **OPEN**>>

## 1. Sources, imports, and scope

Read at the cited sources, not from the packet's prose.

- **`(I-MARK)` / Theorem 5.1 of [regime-r1-cover-506.md](regime-r1-cover-506.md) Section 5** (audited in
  [regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md), item 7 PASS
  with the span-cap repair). Statement: if `5h < 6L` and a labelled pattern
  on `r <= 3` offsets `0 = d_1 < ... < d_r <= floor(19L/20)` occurs exactly
  once cyclically, a deterministic length-blind estimator of worst-case
  `O(nL)` work returns `S` up to rotation with probability `>= 1 - 2^-t`
  for `t >= 3` at `n >= C1 L^3 t`, `C1 = 10^10`. The arc note's
  `(I-MARK)` restates this faithfully, including the exposed selected arm
  `P_sel` (interface extension R-O4 of the merged review). The span cap
  matters downstream: `q = L - span >= L/20`, used in the marker variance
  and in the work bound. Correct at the audited scope.
- **`(I-X5(2))`** ([composition3-promise-506.md](composition3-promise-506.md),
  audited): `N*(B,L,2^-u) >= c_B B^4 u/L` with `c_B = 1/52500`, **for
  `B > L`**. The arc note uses it exactly in the `B > L` sectors: the
  completeness constant `c_q` (via `B >= h > L` on `H_mark*`) and the
  soundness constant `C0 = 10^12`. It explicitly leaves `B = L` open, which
  is correct because the import is not stated at `B = L`.
- **Theorem REG** of [x10-r1-bounded-506.md](x10-r1-bounded-506.md)
  Section 6.3 (audited): for `L > 5`, `A^{h-1}C` at `h = L+1` lies in
  `C_506(L) cap R1reg`, is outside `W_R1`, and is `MARK9`-covered. It is
  used in [x10-o3-reg-506.md](x10-o3-reg-506.md) Section 3 for `g_L = A^L C`
  and is **not** needed by the arc note: the arc pair has `|g| = L` and its
  `C_506` membership is proved directly (Section 2 below). It matters only
  for the correction: `A^L C` with `P = CAA` anchors unbordered, but with
  `P = AC` it anchors to the bordered `A C A^{L-1}`.
- **Gap map and plan.** The O3 leaf of
  [m2-gap-map-506.md](m2-gap-map-506.md) and
  [m2-plan-506.md](m2-plan-506.md) Section 3.4 ask for a `O(nL)` branch on
  `R1reg \ W_R1`, with the route "enlarge the rigidity certificate by a
  marker-based argument". The packet stays inside that route and that
  scope: exactly `eps = 1/20`, no other noise rate, no fixed-`L` extension,
  no milestone completion. No scope drift found.

## 2. Item 1: the Arc Lemma counterexample and Theorem ARC-UNB

**The restated Arc Lemma** ([x10-o3-reg-506.md](x10-o3-reg-506.md) Section
5): `g in C_506`, `|g| in [L, 6L/5)`, `P` a count-1 pattern of `g` with
`r <= 3`, span `<= 19L/20`; `S in C_506`, `|S| = h <= Bcap`; (a) marker
frequencies within `1/(8 Bcap |g|)`; (b) extension frequencies within
`1/(4 Bcap)`; (c) width-9 frequencies within `1/(4 Bcap)`. Conclusion
`h = |g|` and `S` a rotation of `g`.

**Theorem ARC-FAIL** ([x10-o3-arc-506.md](x10-o3-arc-506.md) Section 3,
proved there): for every `L >= 400`, `g = A^{L-1}C`, `P = AC`,
`S = A C A^{L-2} C A^{L-1}`, `Bcap = 2L`. I re-derived every step and
recomputed the instances exactly.

- *`g in C_506` under each fibre convention.* For any `T` with the same
  `L`-window multiset, the window count gives `|T| = L`, and the windows of
  `T` are exactly the rotations of `T`; the multiset equals the rotations
  of `g`; hence `T` is a rotation of `g`. `g` has one `C`, hence is
  primitive. So the own-length `L`-spectrum fibre is the rotation set:
  singleton as a circular word, and the same under the primitive-words-only
  convention.
- *`S in C_506` under each fibre convention.* For any rival `T` with the
  same `L`-window multiset, summing windows with `C` at relative position
  `j` gives `#C_T = 2` (each `C` of `T` appears once at each relative
  position; the value is `2` for `S`). Hence, up to rotation,
  `T = A^r C A^{2L-2-r} C`. The all-`A` `L`-window count is `1` for `S`
  (runs `L-2` and `L`) and `max(0,r-L+1) + max(0,L-1-r)` for `T`, which
  equals `1` only at `r in {L-2, L}`; so `T` is a rotation of `S`.
  Primitivity: with two `C`s a repetition `t^k` needs `k | 2`; `k = 2` is a
  rotation by `L`, which sends the `C` set `{1, L}` to `{L+1, 0}`. So the
  fibre is the rotation set under both conventions.
- *The pair structure.* `AC` occurs in `g` exactly once, at `rho = L-2`,
  with anchored word `g_P = A C A^{L-2}`, whose border set is exactly
  `{1}`. In `S`, `AC` occurs exactly at `0` and `L-1`; both length-`L`
  contexts spell `g_P`; the two arcs overlap exactly at position `L-1` (the
  border) and leave exactly position `2L-1` uncovered.
- *Hypotheses with difference exactly `0`.* (a):
  `count_S(P)/h = 2/(2L) = 1/L = count_g(P)/m`. (b): `Q_{x,a}` contains
  `P`, so its occurrences start at the `P` starts; both contexts spell
  `g_P`, so `count_S(Q_{x,a}) = 2 count_g(Q_{x,a})` for every `x in Z_L`,
  `a in Sigma` (both sides `0` at conflicting offsets). (c):
  `count_S(w) = 2 count_g(w)` for every 9-mer (`C`-count case analysis;
  runs `L-2 >= 8` and `L >= 8`). Frequencies are equal because
  `h = 2|g|`.
- *Conclusion fails.* `span(P) = 1 <= floor(19L/20)`, `m = L` is in the
  band, `h = 2L <= Bcap`, yet `h = 2L != L = m`.

So the Arc Lemma is **false as stated**; the packet's counterexample is
correct at every `L >= 400` (the analytic proof covers all `L`; my verifier
recomputes `L = 400, 401` completely, including an exact enumeration of all
two-`C` fibre rivals, and `L = 1000` without the full fibre enumeration).
Note the construction in fact works for every `L >= 10`; `400` is only the
scope floor.

**Theorem ARC-UNB** ([x10-o3-arc-506.md](x10-o3-arc-506.md) Section 2,
proved there). If, in addition, the anchored word `g_P` is unbordered, then
(a) and (b) alone force `h = |g|` and `S` a rotation of `g`. I checked the
proof line by line:

1. (a) gives `|c m - h| <= h/(8 Bcap) <= 1/8` with `c = count_S(P)`,
   `m = |g|`, so by integrality `h = c m` (my verifier checks this step
   exhaustively for small `c, m, h`).
2. (b) multiplied by `h <= Bcap` gives `|count_S(Q_{x,a}) - c count_g(Q_{x,a})| <= 1/4`,
   hence `count_S(Q_{x,a}) = c` if `a = gh[x]` else `0`. Every `Q`
   occurrence starts at a `P` occurrence, so each length-`m` context at a
   `P` start spells `gh`.
3. A cyclic gap `d in (0, m)` between consecutive `P` starts makes two
   contexts overlap and gives `gh[t] = gh[t-d]` for `d <= t <= m-1`, i.e. a
   border of `gh` of length `m-d`; unborderedness forces every gap `m`,
   so `S = gh^c` and primitivity of `S` gives `c = 1`.
   `h = m` and `S` is a rotation of `g`.

The step-3 equivalence "overlap consistency `<=>` border" is checked
exhaustively for all binary words of length `<= 10` and all distances in my
verifier. ARC-UNB is correct. Two harmless observations: (c) is unused
(correct), and the proof only uses `S in C_506` (primitivity), not
`g in C_506`; the lemma is therefore true under the weaker hypothesis that
`g` is a circular word of length `m` with a count-1 pattern `P` and
unbordered `g_P`. That is exactly what the soundness proof of Theorem MARK*
applies, while `VERIFY_ext*` does not test the `C_506` fibre of `g`; the
application is valid because the proof never uses it, but the lemma is
better stated without that hypothesis (remark, no repair needed).

**The correction to [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md).**
Its Section 4 says:

> "One remark on the Arc Lemma: for `g` unbordered -- in particular for
> `g_L = A^L C`, whose only border is empty -- two marker occurrences at
> cyclic distance `d in (0,|g|)` would force a border of length `|g|-d`, so
> the `g`-contexts are disjoint; ... The Arc Lemma is therefore already
> proved for unbordered `g`; the overlapping-arc case that remains open
> needs a bordered `g`."

The forced border is a border of the **anchored word `g_P`**, not of `g`,
and a circular word has no intrinsic "unbordered" property: it depends on
`P`. On the review's own word `g_L = A^L C` at `L = 400`, `P = AC` has
`g_P = A C A^{L-1}` (border `1`), while `P = CAA` has `g_P = C A^L` (no
border); the linear word `A^L C` is unbordered, but it is not the anchored
word for `AC` (my verifier Block D checks both words and both patterns). So
the sentences must read "for **anchored-unbordered `g_P`**" and "needs a
**bordered `g_P`**", and the overlapping-arc case is not merely open: it is
refuted by Theorem ARC-FAIL.
The same defect is in the review's Failed approaches line "Treating the
Arc Lemma as open for `g_L`: it is proved for every unbordered `g`". R-ARC-2
appends a dated correction to Section 4; the original text is not
rewritten.

## 3. Item 2: Theorem OBS-EXT refutes `(SOUND_MARK)` as specified

**The specified certificate** ([x10-o3-reg-506.md](x10-o3-reg-506.md)
Section 5, `(SOUND_MARK)`): deterministic checks of its Section 2, plus the
placement-averaged marker statistic within `1/(16 Bcap(n)|g|)` of `1/|g|`,
degree-`<= 4` extension statistics for all `Q_{x,a}` within `1/(8 Bcap(n))`
of `count_g(Q)/|g|`, width-9 frequencies within `1/(8 Bcap(n))` of
`freq_g`, gate `n >= K L^2 u`, where `Bcap(n) = max{b : 64 b^4 u <= nL}`;
and `(P-sound)` for all `|S| <= B` at `n >= C0 N*(B,L,2^-u)`.

**Theorem OBS-EXT** ([x10-o3-arc-506.md](x10-o3-arc-506.md) Section 4,
proved there). Fix `L = 400`, the ARC-FAIL pair, and `B = 2L = 800`. For
every `C0 >= 1` and `K >= 1` there are `u >= 40` and
`n1 >= max(C0 N*(B,L,2^-u), K L^2 u)` with wrong acceptance probability
`>= 7/10`.

I re-derived and recomputed it exactly:

- *All means coincide.* Under the truth `S`,
  `E Z_P = count_S(P)/h = 1/L = 1/m`,
  `E Xi_{x,a} = count_S(Q_{x,a})/h = count_g(Q_{x,a})/m`, and
  `E F_w = freq_S(w) = freq_g(w)`: this is exactly (a)-(c) with difference
  `0` (Section 2), for every value of `Bcap`. Hence acceptance can fail only
  by an empirical deviation larger than the tolerance.
- *Variances* (per read): marker `Var <= 27/399 + 1/400 <= 1/14`
  (placement-averaged; `q = L - span = 399`); extensions `Var <= 48 + 1 <= 50`;
  width-9 `Var <= 85/392 + 1 <= 2`; the single-placement readings are
  smaller (`36/25`, `(59/56)^8 < 2`, `(59/56)^18 < 4`).
- *Chebyshev.* With `Bcap^2 <= sqrt(nL/(64u))` (maximality of `Bcap`) and
  `n1 = 51200 L 4^u`, each family's failure is `<= 1/10`: my verifier
  computes the exact integer `Bcap` from `n1` and checks each rational
  inequality (marker, single-placement marker, extensions union over `4L`,
  width-9 union over `4^9`, single-placement width-9) exactly. The margin is
  enormous (the failures are `< 10^-8`), so `u >= 40` is far from tight; it
  is exactly what the note claims, not a sharp threshold.
- *Sample size and gate.* `u >= max(40, ceil(K/128)+1)` gives
  `51200 L 4^u >= K L^2 u` because `4^u >= u^2` and `51200 u >= 400 K`
  at `u >= K/128`; and `n1 >= C0 N*` by construction. Since
  `2^-40 < 7/10`, the wrong-acceptance probability exceeds `2^-u`.

This is a genuine refutation of `(SOUND_MARK)` **as specified**: `(P-sound)`
is a statement for every `C0` and the certificate has a fixed `K`, and the
theorem produces a failing truth and sample size for every proposed pair.
It refutes the certificate shape (marker + degree-`<= 4` extensions +
width-9 at those tolerances), not O3 and not a lower bound on `N*`; wider
spectra are outside its reach, as the note says (Remark 3.3). PASS.

## 4. Item 3: Theorem MARK*

**Statement** ([x10-o3-arc-506.md](x10-o3-arc-506.md) Section 5). With
`VERIFY_ext*` = the Section 2 deterministic checks plus the anchored-unbordered
check, the `s + m < 2L` check, the placement-averaged marker test, and
single-placement extension/width-9 tests, and with
`H_mark* = {S in C_506 : L < |S| = m < 6L/5, S has a count-1 pattern
(r <= 3, span <= floor(19L/20)), and every such count-1 pattern P of S has
S_P anchored-unbordered and span(P) + m < 2L}`, the branch
`B_MARK*` (decoder at `t = u+1`, then `VERIFY_ext*`) is `(P-complete)` on
`H_mark*` at `N_q = C1 L^3 (u+1) <= c_q N*`, `c_q = 2 C1/c_B = 1.05*10^15`,
and `(P-sound)` at `C0 = 10^12` in the sector `B > L`, for `L >= 400`,
`u >= 3`, in `O(nL)` work, with an estimator that uses neither `h` nor `B`.

**Checked components** (all correct):

- *`c_q`.* `N_q = C1 L^3 (u+1) <= 2 C1 L^3 u <= (2 C1/c_B) N*` by
  `(I-X5(2))`, since `B >= h > L` on `H_mark*`. `2 * 10^10 * 52500
  = 1.05*10^15`. My verifier checks the arithmetic.
- *Soundness constants.* `64*23^4 = 17909824 <= C0 c_B = 10^12/52500`, so
  `Bcap >= 23B`, hence `h <= B <= Bcap`; `4363^2 <= C0 c_B` gives
  `sqrt(C0 c_B) >= 4363`, so `sqrt(nu/L) >= 4363 L u` at
  `n >= C0 c_B B^4 u/L`, `B >= L`.
- *Soundness structure.* If `g` is not a rotation of `S` and the exact
  frequencies satisfied (a)-(c), ARC-UNB (steps 1-2 give anchored-unbordered;
  the extension representatives cover every `x in Z_m`) would give a
  contradiction. So some hypothesis is violated, and acceptance forces a
  deviation exceeding half its margin. Rationality gives
  `|f - 1/m| >= 1/(Bm)` when nonzero (integer numerator, `h <= B`). The
  Bernstein exponents are correct: extensions `sqrt(nu/L)/40 >= 109 L u`,
  width-9 `sqrt(nu/L)/72 >= 60 L u`, marker at least `10u` in both cases
  (in fact `>= 1651u` for `f <= 2/L` and `>= 108225u` for `f > 2/L`; the
  note quotes weaker constants, which are still valid). Total wrong
  acceptance `<= 2^{-(u+2)} + 2*2^{-(u+3)} = 2^{-(u+1)} <= 2^-u`.
- *The `u >= 3` range.* Definition P form; nothing in the proof needs
  `u > 3` (the coefficient endpoints are checked at `(u,L) = (3,400)`).
- *Work.* Steps 3-5: `O(nqr) + O(nm) + 4^9*9*n`, i.e. at most
  `~6000 nL` (`4^9*9 = 2359296 <= 5899*400`); decoder `O(nL)` by
  `(I-MARK)`; envelope `O(1)`.
- *Length-blindness.* The algorithm reads `L` and `u` only; `Bcap` is computed
  from `n, L, u`. `h` and `B` are not inputs; `H_mark*` conditions are
  properties of the truth used only in the analysis.
- *The added checks.* Anchored-unbordered (`O(m)`) and `s + m < 2L` are
  exactly what makes the extension representatives have span `< L` and
  what ARC-UNB needs. The extension representatives are precomputed in
  `O(mr)`, and `Q_{x,a}` is evaluated as a single-placement statistic whose
  mean is `count_T(Q)/|T|`.

**Repair R-ARC-1 (the completeness marker exponent).** The note writes:
"marker: ... denominator `2Var + 2Mt/3 <= 1000/L`; with
`Bcap^2 <= sqrt(nL/(64u))`, exponent `>= sqrt(nu) L/(32000 m^2) >= 43u`
... and `43u >= (u+4) ln 2`". The middle inequality is wrong:

- `Bcap^2 <= sqrt(nL/(64u))` gives `1/Bcap^2 >= 8 sqrt(u/(nL))`, so with
  `t = 1/(16 Bcap m)` and `n t^2 = n/(256 Bcap^2 m^2)` one gets
  `n t^2 >= sqrt(nu)/(32 m^2 sqrt L)`, not `sqrt(nu)/(32 m^2)`: a factor
  `sqrt L` is lost. The ratio of the two expressions is exactly
  `L sqrt L/1000`, i.e. `8` at `L = 400`.
- With the correct `n t^2` and the denominator `883/L`, the exponent is at
  least `sqrt(nu L)/(28256 m^2)`. At `n = C1 L^3 (u+1)` one has
  `sqrt(nu L) >= 10^5 L^2 u`, so the exponent is
  `>= 2.4577 u` (`m <= 6L/5`), not `43u`.
- A concrete instance: `L = 400`, `u = 3`, `m = 480`, `n = C1 L^3 (u+1)`
  give a lower bound of `8.51`, while `43u = 129`. The note's own verifier
  Block E checks `100000*20*25/(32000*36) >= 43`, which encodes the
  withdrawn display; it is not evidence for `43u`.

The defect is repairable and does not touch the theorem: the needed
allocation is `2 exp(-E) <= 2^{-(u+3)}`, i.e. `E >= (u+4) ln 2`, and
`2.4577u >= (7/10)(u+4)` for `u >= 3` (`1.7577u >= 2.8`). My verifier
checks the endpoint exactly (`u = 3`, `m = 6L/5`) by squaring, the uniform
coefficient, and that `43u` fails there. The repair is applied to Section 5
of the note.

**Minor remark (no repair).** `H_mark*` lists `5m < 6L` explicitly although
`m < 6L/5` already implies it; harmless and exact.

## 5. Item 4: the remainder list and `Rem_R1`

**The remainder list** ([x10-o3-arc-506.md](x10-o3-arc-506.md) Section 6)
is exact and complete: each item is precisely the negation of a hypothesis
of Theorem MARK*.

1. *Bordered anchored candidates*: `VERIFY_ext*` step 2 requires
   `g_P` unbordered. This is a genuinely open candidate class; the Arc
   counterexample is exactly in it.
2. *Infeasible spans* `s + m >= 2L`: step 2 rejects; open (chaining
   arguments are missing).
3. *`B = L` sector*: `(I-X5(2))` is stated for `B > L` and the proof uses
   `Bcap >= 23B`; open.
4. *`L < 400`*: outside the stated range; the `SHORT` tag territory of the
   gap map.
5. *Completeness remainder*: `H_mark \ H_mark*` -- the decoder's selected arm
   might be bordered or infeasible although another count-1 pattern
   qualifies; the all-patterns condition is needed because selection is
   data-dependent.

Full `(SOUND_MARK)` is false as specified (item 2), so the remainder is
correctly stated as "what a complete marker-branch certificate would still
need after the repair", not as a proof obligation of a true statement.

**`Rem_R1`** ([x10-o3-arc-506.md](x10-o3-arc-506.md) Section 7). The note
does **not** decide nonemptiness at `L >= 400`; it rules out two searched
families exactly. My verifier recomputes both independently:

- the period-511 m-sequence (`s[n] = s[n-9] xor s[n-5]`, different seed):
  `D_s = 256` for all `s != 0`; at `L = 450` (`5h = 2555 < 2700 = 6L`,
  `h = 511`) window Hamming `>= 256 - 61 = 195 >= 179 = 2L/5 - 1`, so it is
  in `WIN_R1` and hence not in `Rem_R1` (its `C_506` membership by distinct
  windows, Lemma 1.4 import, is the usual one);
- the 63 nonconstant single-defect period-7 words at `L = 400`, `h = 430`:
  `Hamming(W_0,W_7) = 1`, `D_7 <= 9`, shift `7` outside every subgroup of
  `Z_430` of order `<= 6`, and each word has a unique pattern among
  `(0,1,b)`, `b <= 60`, or `(0,7,14)`: hence in `MARKext` and not in
  `Rem_R1` by definition.

The `SEP`/`BA6` computations are redundant for the exclusion (MARKext
already excludes), so even a misquote of the `SEP` threshold there could
not change the conclusion. No witness is exhibited and no emptiness proof is
given; the note says exactly that. No overclaiming found.

## 6. Item 5: scope

The note's verdicts say O3 stays OPEN, no leaf upgrades, no milestone
completion, and it labels itself unaudited (now audited by this review). The
gap-map O3 entry keeps its `OPEN` label, and the new paragraph added by the
packet states no upgrade. The `(SOUND_MARK)` refutation is of a certificate
class, not of O3, and not a lower bound on `N*` or work. The `Rem_R1`
question stays open. Nothing is upgraded by this audit either.

## 7. Repairs

| # | Location | Repair |
|---|---|---|
| R-ARC-1 | [x10-o3-arc-506.md](x10-o3-arc-506.md) Section 5, completeness marker | The exponent display `sqrt(nu) L/(32000 m^2) >= 43u` is false: the correct bound is `sqrt(nu L)/(28256 m^2) >= 2.45u` (the chain dropped `1/Bcap^2 >= 8 sqrt(u/(nL))` and a `sqrt L`). The allocation `2 exp(-E) <= 2^{-(u+3)}` still holds since `2.45u >= (u+4) ln 2` for `u >= 3`. Applied with a marked note; the packet verifier's Block E coefficient is left untouched (it checks the withdrawn display). |
| R-ARC-2 | [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md) Section 4 | Dated correction appended (original text not rewritten): "unbordered `g`" must read "anchored-unbordered `g_P`", and the overlapping-arc case is refuted, not open. |

The O3 gap-map entry gains a dated audit paragraph with the
`AUDIT-STATUS` quote of Section 0 above.

## 8. Independent verifier

`python3 docs/research/verify_506_x10_o3_arc_audit.py` -- 30,733 checks,
about 2 s, one process. It does not import or run the packet's verifier.
Blocks:

- **A.** The channel `K`, `M = K^{-1}`, `e2` and cross moments, the
  negative-pair product bound, and the power bounds used in the variances.
- **B.** The ARC-FAIL instance at `L = 400, 401` (all of (a)-(c), the arcs,
  the uncovered position, primitivity, the fibre of `g`, and an exact
  enumeration of every two-`C` rival of `S`), at `L = 1000` without the
  full fibre enumeration, and at `L = 10, 11, 12, 20` (the construction
  only needs runs `>= 8`); a full binary census of the `S` fibre at
  `L = 5..8`.
- **C.** The two ARC-UNB steps: overlap consistency `<=>` border for all
  binary words of length `<= 10`, and the integrality step `h = cm` on a
  grid.
- **D.** The anchored correction: on `g = A^{L-1}C` at `L = 400`, `P = AC`
  anchors bordered while `P = CAA` anchors unbordered, and the linear
  `A^L C` is unbordered.
- **E.** OBS-EXT: the exact `Bcap` at `u = 40`, and the exact Chebyshev
  inequalities for all five statistic families; monotonicity in `u`; the
  gate arithmetic for `K` up to `10^12`.
- **F.** MARK*: `Bcap >= 23B`, `4363^2 <= C0 c_B`, the marker case
  coefficients, the extension/width-9 exponents, `c_q`, the gate; and the
  repaired completeness marker bound with the counterexample to `43u`.
- **G.** `Rem_R1`: the m-sequence instance and the 63 defect words.
- **H.** Imported scope arithmetic: the `MARKext` span cap, Theorem REG's
  `h = L+1` band and `W_R1` exclusion, `c_B`, and the OBS-EXT scale.

## 9. Ledger

**Question.** Audit packet #506/O3 (gap-map leaf O3, hard repeat band,
`R1reg = {L < h < 6L/5}`): does the arc note correctly (1) refute the Arc
Lemma of the O3-reg note by an exact overlapping-arc pair at every
`L >= 400` (with `g, S in C_506` under each fibre convention, hypotheses
(a)-(c), one-position overlap and one uncovered position), and prove the
anchored-unbordered case; (2) refute `(SOUND_MARK)` as specified; (3)
prove it on an explicit part (Theorem MARK*) with the stated constants,
`u >= 3`, `B > L`, `O(nL)` and length-blindness; (4) list the remainder
exactly and report `Rem_R1` without overclaiming; (5) keep O3 OPEN? Exactly
`eps = 1/20`; the audited imports are MARKext Theorem 5.1, Theorem REG and
`(I-X5(2))`.

**Result.** Item 1 PASS: ARC-FAIL is exact at every `L >= 400` and ARC-UNB
is correct; the merged review's "unbordered `g`" remark is corrected to
anchored-unbordered `g_P` (R-ARC-2). Item 2 PASS: OBS-EXT's means coincide
exactly and the exact Chebyshev bookkeeping gives `>= 7/10` wrong
acceptance at `n1 >= max(C0 N*, K L^2 u)`, refuting `(SOUND_MARK)` for
every proposed `C0, K`. Item 3 PASS with repair R-ARC-1: the completeness
marker exponent `43u` is false, the correct bound is `2.45u`, and the
allocation holds. Item 4 PASS: the five remainder items are exact and
`Rem_R1` stays open with two families ruled out. Item 5 PASS: O3 stays
OPEN; nothing upgraded.

**Epistemic class.** Independent audit with exact finite computation;
proofs in this review (the fibre reductions, the ARC-UNB reading, the
exponent repair) are labelled proved where they are arguments; the note's
universal statements are accepted only after re-derivation; finite checks
are evidence for the displayed instances.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition P/V;
imported audited Theorem 5.1 (`MARKext`), Theorem REG, `(I-X5(2))` with
`c_B = 1/52500`; standard Bernstein and Chebyshev.

**Evidence.** [x10-o3-arc-review-506.md](x10-o3-arc-review-506.md) and
[verify_506_x10_o3_arc_audit.py](verify_506_x10_o3_arc_audit.py) (30,733
checks); the packet's [verify_506_x10_o3_arc.py](verify_506_x10_o3_arc.py)
(17,084 checks, rerun) and its imported notes.

**Failed approaches.** Reading the merged review's "unbordered `g`" as a
property of the circular word: it is not one (same word, two patterns, one
bordered and one unbordered anchored word). Trusting the note's `43u`
completeness marker exponent: the displayed chain is off by the factor `8`
of `1/Bcap^2` and a `sqrt L`. Treating Theorem OBS-EXT as a lower bound: it
is a certificate-class refutation only.

**Recommended next packet.** Bordered-candidate repair: an `O(nL)`
statistic beyond degree-`<= 4` extensions and width-9 that detects
uncovered arcs (candidate-side width-`L` tests are the natural first
candidate), or a matching obstruction for a wider class; then infeasible
span chaining and the `B = L` sector for the marker branch; in parallel,
`Rem_R1` witness search beyond the two ruled-out families.

**Branch and commit.** `research/506-s50-o3arcaudit-20261215`, based on
`origin/research/506-s50-o3arc-20261215` (`57c308b5`) with
`origin/optimal-noisy` merged first (`3b939073`); this review and its
verifier are committed on that branch (signed commits; `Co-authored-by`
per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs**.
