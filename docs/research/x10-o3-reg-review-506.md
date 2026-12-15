# Independent audit of the O3-reg note: the `MARKext` `(P-complete)` wrap in `R1reg` and the marker-length/width-9 obstruction (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O3)

Status: **independent audit research note, PASS / PASS with repairs / FAIL
per item; repairs R-O1-R-O6 recorded in Section 5 and applied to
[x10-o3-reg-506.md](x10-o3-reg-506.md) and to the O3 gap-map entry on this
audit branch; no closure is claimed and no general lower bound is proved.**
No Lean, no manuscript or slide change. Exactly `eps = 1/20`; no other noise
rate is considered.

Session 50, 2026-12-15, branch `research/506-s50-o3regaudit-20261215`, based
on `origin/research/506-s50-o3reg-20261215` (tip `30f30f68`) with
`origin/optimal-noisy` merged in first (it was already an ancestor of the
tip, so the merge is a no-op). The audited packet is
[x10-o3-reg-506.md](x10-o3-reg-506.md) and its verifier
[verify_506_x10_o3_reg.py](verify_506_x10_o3_reg.py) (873,406 checks; rerun
here: all pass, about 1.5 s). **I wrote none of it.**

Independent exact checker written for this audit:
[verify_506_x10_o3_reg_audit.py](verify_506_x10_o3_reg_audit.py) (written
from scratch; standard library and `fractions.Fraction` only; no
randomness; no floating point in any decision; 1,543,022 checks, about 53 s
single-process). It does not import, copy or run the branch's verifier.

Labels: **proved** (an argument in this audit), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a named merged note with an independent audit, at its scope),
**standard** (a named external theorem), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Proposition 2.1: definitions of `MARKext`, `R1reg`, `W_R1`, `H_mark`; validity of the adaptation of Theorem 5.1 (every changed step); the constant `c_q`; `O(nL)` worst case; `A^{h-1}C` at `h = L+1` in `H_mark` and outside `W_R1` | **PASS with minor repairs** R-O3, R-O4 (the family is in `H_mark` only for `L > 5`; the exposed selected arm is an interface extension of Theorem 5.1) |
| 2 | Theorem OBS: class `M` covers what is said and is not vacuous; `S_P`, `g_L` in `C_506` and in the region; equal marker mean and equal width-9 frequencies (recomputed exactly); the `> 7/8` bound including Berry-Esseen and its constant; the `u >= 2*10^9` restriction and whether a cleaner range is provable | **FAIL as written** on the acceptance step (class `M` is too broad; repair R-O1); every other component **PASS**: the pair and both equalities are exact, the forcing and the union-bound arithmetic are correct, and the `u` range is a proof artefact (R-O2 lowers it to `3.2*10^6`) |
| 3 | Cross-length comparison `|S_P| = 2L+2` versus `|g_L| = L+1` legitimate for the scope lock (`B >= L`, estimator knows neither `h` nor `B`) | **PASS** for `(P-sound)` (with the clarification that `S_P` is outside `R1reg`) |
| 4 | Scope: what is proved, what is refuted (a certificate class, not O3, not a lower bound), the exact remaining statements (`(SOUND_MARK)`, Arc Lemma), nothing upgraded | **PASS with repairs** (O3 stays OPEN; the gap-map sentence placing Proposition 2.1 "on `R1reg \ W_R1`" is inaccurate, and the `(P-sound)` refutation is of the repaired class) |

AUDIT-STATUS: <<item 1 **PASS with minor repairs** (R-O3, R-O4); item 2 **FAIL as written** -- the pair, the equal marker mean, the proportional width-9 spectrum, the forced tolerances and the union-bound arithmetic are exact, but acceptance under `S_P` does not follow from the two tests: class `M` as defined also contains rules with extra tests, and one such rule is complete on `g_L` and rejects `S_P` (R-O1); the `u >= 2*10^9` range is a proof artefact, not a weakening of the `(P-sound)` refutation for a branch complete at every `u`, and Bernstein lowers it to `3.2*10^6` (R-O2); item 3 **PASS**; item 4 **PASS with repairs**; `O3` stays **OPEN**>>

## 1. Proposition 2.1 (item 1)

### 1.1 The definitions

Read at the cited sources, not from the packet's prose:

- **`R1reg`** is the near-full band `R1 = {L < h < 6L/5}` as a regime,
  `{L < h < 6L/5}` ([m2-plan-506.md](m2-plan-506.md) §3.4, line "`R1reg`
  denotes this regime"); it is disjoint from the `h = L` word family
  `R1 (3C)` ([x10-r1-bounded-506.md](x10-r1-bounded-506.md) §0.0).
- **`W_R1`** is `WIN_R1`: `L >= 400`, `L < h < 6L/5`,
  `WinSep(2/5-1/L)`, i.e. `Hamming(W_x,W_y) >= 2L/5-1` for all `x != y`
  ([regime-r1-cover-506.md](regime-r1-cover-506.md) §2.3). The packet's
  `W_R1` definition is exact.
- **`MARKext`** is the `MARK9` hypothesis with span bound `floor(19L/20)`
  instead of `floor(9L/10)`; decoder at `C1 L^3 t` reads, `C1 = 10^10`,
  `O(nL)` work ([regime-r1-cover-506.md](regime-r1-cover-506.md) §2.3 and
  Theorem 5.1). `MARK9` is the special case `span <= floor(9L/10)`
  ([gap-elimination-markers-506.md](gap-elimination-markers-506.md) §1).
- **`H_mark`** in the note is `{S in C_506 : L < |S| < 6L/5, S has a
  count-1 pattern on r <= 3 offsets of span <= floor(19L/20)}`, i.e.
  `MARKext ∩ R1reg` intersected with the benchmark class. `C_506` is the
  primitive circular DNA words of length `h >= L` with singleton own-length
  `L`-spectrum fibre ([composition3-promise-506.md](composition3-promise-506.md)
  §1.1). The definition is faithful.

### 1.2 The adaptation

Theorem 5.1 is imported audited: [regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md)
§0 passes item 7 ("`MARKext` ... at `C1=10^10` reads, `O(nL)`, placement
averaging over `q>=L/20`") with the stated repair that the audited source's
span cap is `floor(9L/10)`, not `floor(19L/10)`, and the note uses
`floor(19L/20)`. The changed steps of Proposition 2.1 relative to Theorem
5.1 are only:

1. **The wrap.** The decoder is run at exponent `t = u` (allowed: `u >= 3`),
   and its output `(g, P_sel)` is checked by `VERIFY_det`.
2. **The deterministic verifier.** Envelope, band `5|g| < 6L`, `|g| >= L`,
   primitivity, and `P_sel` offsets `0 = d_1 < ... < d_r <= floor(19L/20)`,
   `r <= 3`, with `P_sel` occurring exactly once cyclically in `g`.
3. **The sample comparison.** `N_q = C1 L^3 u` against `c_q N*`.

For step 1, on the imported decoder's good event (selection, length
certification, recovery; total failure `< 2^-t`, Theorem 5.1) `g` is a
rotation of `S` and the selected arm has count exactly 1 in `S` (the
selection test interval is around `1/h` with width `1/(16L)`, so an integer
count in it is 1). Rotation preserves cyclic counts, `|g| = h` is in band,
and a rotation of a primitive word is primitive. So `VERIFY_det` accepts.
For step 2, the work is `O(|g| r)` after the `O(1)` envelope check, and
`|g| <= n+L+1` gives `O(nL)` for `n >= 1` (`O(L)` at `n = 0`, which is
`O(nL+L)`); the decoder is `O(nL)` on every input by Theorem 5.1. For step
3, `B >= |S| = h > L` on `H_mark`, so `(I-X5(2))` (audited,
`c_B = 1/52500`) gives
`N* >= c_B B^4 u / L >= c_B L^3 u`, hence
`C1 L^3 u <= (C1/c_B) N*` with `c_B = 1/52500` and
`c_q = C1/c_B = 10^10 * 52500 = 5.25 * 10^14`. The constant is correct.

Two interface points are worth recording (repairs, not gaps):

- **R-O3.** The verdict table's "Includes the family `A^{h-1}C`,
  `h = L+1`" needs `L > 5`: `h = L+1` is in `R1reg` exactly when
  `L+1 < 6L/5`, i.e. `L > 5`. For `L > 5` Theorem REG (audited,
  [x10-r1-bounded-audit-506.md](x10-r1-bounded-audit-506.md) §0 item 5,
  PASS with repair R-B7) gives `A^{L}C in C_506 ∩ R1reg`, and `CAA` at
  offsets `{0,1,2}` is a count-1 pattern of span `2 <= floor(19L/20)`, so it
  is in `H_mark`; and it is outside `W_R1` (`D_s = 2 < 2L/5 - 1` for
  `L >= 400`, and `W_R1` has `L >= 400`). The inclusion is correct with the
  `L > 5` qualifier.
- **R-O4.** The audited Theorem 5.1 returns `S` up to rotation; the note's
  `(g, P_sel)` output exposes the selected arm. That is an interface
  extension, harmless because the arm is computed by the decoder anyway,
  but it is a change from the audited statement and should be named.

Nothing else in Proposition 2.1 is changed from the audited proof, and the
`(P-complete)` clause does not claim `(P-sound)`. The note is right that no
`(P-sound)` is proved here.

## 2. Theorem OBS (item 2)

### 2.1 Class `M`: what it covers and whether it is vacuous

The definition is one-directional: `Psi` accepts **only if** (Z) (the
placement-averaged marker interval test at tolerance `tau`) and (S9) (all
`4^9` width-9 frequencies within `tau9`). It covers exactly what the note
says it covers, and it is not vacuous: the rule "accept iff (Z) and (S9)"
with `tau = sqrt(2^u V_Z/n)`-type schedules is in `M` and complete on
`g_L`. **But the definition is too broad for the conclusion.**

The proof of Theorem OBS establishes that both tests pass under `S_P` with
probability `> 7/8`. From `{tests pass}` it concludes `{Psi accepts}`. That
is valid only if `Psi` accepts whenever both tests hold; the definition
gives the opposite direction. A rule in `M` may add any further test, and
such a rule can be complete on `g_L` while rejecting `S_P`. Explicit
counterexample (proved here, finite arithmetic verified):

- Let `w = C A^{10} C` (length 12, offsets `{0, 11}`), and let `R(Y)` be
  the placement-averaged inverse-channel frequency of `w` in the `n`
  reads. For `g_L = A^L C`, `count_{g_L}(w) = 0`; for the rival
  `S_P = A^{10} C A^{2L-10} C` (the note's construction with `P = C`),
  `count_{S_P}(w) = 1`, so `E_{S_P} R = 1/(2L+2) = 1/(2(L+1))`.
- Define `Psi_extra` to accept iff (Z), (S9) (with any tolerances at least
  the forced scale) and `|R| <= tau_w`, where
  `tau_w^2 = 2^u * 10/(L n)`. This is in `M`.
- Under `g_L`, `E R = 0` and `Var(R) <= 10/L` (support overlap: three
  cyclic differences, `|Cov| <= (59/56)^4+1 < 3`, plus the mean term), so
  Chebyshev gives failure `<= 2^-u` at every `n`; `Psi_extra` is complete
  on `g_L`.
- At `n >= 51200 L 4^u`, `tau_w <= 2^{-u/2}/(64L) <= 1/(4(L+1))` for
  `u >= 2`, while the `S_P` mean is `1/(2(L+1)) = 2 tau_w` at least; again
  Chebyshev gives `Pr_{S_P}[Psi_extra accepts] <= 2^-u`.

So the theorem's acceptance conclusion is false for `M` as defined. The
same point can be made with the even simpler extra test "at most `n/100`
reads contain two `C`s": it holds deterministically under `g_L` (a read
has at most one `C`) and fails with probability `1 - e^{-Omega(n)}` under
`S_P` (a fraction `(L-x-1)/(2L+2) >= 1/50` of starts covers both `C`s at
`L = 400`). The width-9 choice above is closer to the note's own scope
discussion.

**R-O1** therefore restricts `M` to rules that also **accept whenever**
(Z) and (S9) hold (equivalently, the two tests are the whole rule). For
that class the proof is correct, and the note's Remark 4.1(i) is then also
consistent: wider spectra and extension patterns are outside the class.

### 2.2 The pair, the region and the two equalities

- **`g_L in C_506 ∩ R1reg \ W_R1`.** Theorem REG (audited) gives
  `A^L C in C_506(L)`, `L+1 in R1reg` for `L > 5`, and outside `W_R1`.
  Correct at `L >= 400`.
- **`S_P in C_506`.** Lemma 3.1(i) is a correct proof: any `T` with the
  same length-`L` window multiset has `|T| = 2L+2` (window count), exactly
  two `C`s (relative-position counts), and the no-`C` window count
  `(L+2-d)+max(0,d-L)` equals `L-x+1 >= 20` only for the shorter gap
  `d = x+1` (the value `2` at `d = L+1` is excluded), so `T` is a rotation
  of `S_P`. Primitivity follows from `x != y` and the two-`C` set. My
  verifier brute-forces small analogues over `{A,C}` and finds exactly the
  rotation set.
- **Region.** `g_L` is in `R1reg`; `S_P` has length `2L+2`, which is
  **not** in `R1reg = {L < h < 6L/5}` for `L >= 2`. This is legitimate only
  for `(P-sound)`, which quantifies over every truth `|S| <= B`
  (Definition P); it is not a statement about O3's home class. The note
  itself does not claim `S_P in R1reg`, but the packet summary's "in the
  region O3 concerns" is accurate only for `g_L`.
- **Equal marker mean.** `count_{S_P}(P) = 2` (Lemma 3.1(ii): each of the
  two `C`s carries the pattern because `x, y >= max(d*, span-d*)`), and
  `2/(2L+2) = 1/(L+1) = count_{g_L}(P)/|g_L|`. Exact; my verifier
  recomputes it for 66 patterns at `L = 400, 401, 1000`.
- **Equal width-9 frequencies.** `count_{S_P}(w) = 2 count_{g_L}(w)` for
  every 9-mer `w` (case analysis on the number of `C`s: min `C`-distance
  `x+1 >= 10 > 8`; runs `>= 9`; `A^9` counts `(x-8)+(y-8) = 2(L-8)`).
  My verifier compares the multisets for all 9-mers of the selected
  patterns and finds exact proportionality.

### 2.3 Variances (Lemma 3.2)

The four bounds `1/(200L)`, `560/L`, `1/(2L)`, `88/L` are proved from
elementary channel moments. I checked the reductions exactly
(`q >= 19` for the `Z` lower bound, `q9 >= 24` for the spectrum lower
bound, the two upper-bound quadratics for a long range of `L`), the
negative-pair census (at most 4 negative covariance pairs for every
`(shape, C-position)` at `L = 10, 12`), and recomputed the variances by
brute force at `L = 20, 21`. The brute-force `Var_g(Z_CAA)` agrees exactly
with the branch's C4 values (`392963743/237916127232` at `L = 20`,
`108296005123/70903411769344` at `L = 21`), although the two programs were
written independently.

Two proof-text slips (R-O5, R-O6), neither changing a bound:

- In (d), `E[F̂_w|X] <= freq_{S_P}(w)` is false in general (`q9 < h`
  inflates the conditional mean); the correct chain is
  `E[F̂_w|X] = N_X/q9 <= 2/q9`, whence
  `Var(E[F̂_w|X]) <= (2/q9) freq_{S_P}(w) <= 2/q9^2 <= 162/q9^2`. The
  claimed conclusion survives.
- In (a), `E[W_j]E[W_{j'}] = 0` should read
  `E[W_j|X]E[W_{j'}|X] = 0` (at most one placement has conditional mean
  `1`); and in (c) the overlap of two length-9 intervals is `9-|j-j'|`
  positions, not `9+|j-j'|` (the conclusion `>= 1` is unaffected).

### 2.4 The `> 7/8` bound, Berry-Esseen and the constant

The forcing step is correct: completeness under `g_L` at `n1` gives the
two tests with probability `>= 1-2^-u`; if `tau < sigma_Z t_u/sqrt(n1)`
with `t_u = sqrt(u ln 2 / 2)`, Berry-Esseen plus Mill's bound gives a
failure probability `> 2^-u`, a contradiction. The algebra is verified:
`E|xi|^3 <= 2 sigma_Z^2` from `|Z_P| < 6/5`, `mu_Z <= 1/401`; the
Berry-Esseen error is `<= 2/(sigma_Z sqrt(n1)) <= 2^{-(u+3)}` at
`n1 >= 51200 L 4^u` because `sigma_Z^2 >= 1/(200L)` gives
`sigma_Z sqrt(n1) >= 16 * 2^u`; the Gaussian tail comparison reduces to
`2^{3u/4} >= (15/4) t_u`, which follows from `t_u <= (3/5) sqrt(u)` and
`2^{3u/4} >= (9/4) sqrt(u)` for `u >= 8`. The constant `1` in the
Berry-Esseen statement is a **valid** (non-sharp) constant; the sharper
classical constants would only improve the result. Chebyshev under `S_P`
then gives `448000/u` for (Z) and `704/u` per width-9 coordinate, and the
union bound `(448000 + 4^9 * 704)/u` is `< 1/8` at `u >= 2*10^9` (the
product `8 * 184997376 = 1479979008 < 2*10^9` is exact).

The only missing step is the one from "both tests pass" to "accepts"
(Section 2.1).

### 2.5 The `u >= 2*10^9` restriction and a cleaner range

**Why it is there.** The `S_P` tails are Chebyshev, i.e. `O(1/u)`, and the
union bound has `1 + 4^9` terms with coefficient `184997376`; `7/8`
requires `u > 1479979008`. `U0 = 2*10^9` is a round constant above that.
Nothing else uses `u >= 2*10^9`.

**Does it weaken the obstruction?** For `(P-sound)`, no: `(P-sound)` is a
universal statement over `u >= 3` (Definition P), so a single exponent `u`
with a wrong acceptance probability `> 7/8 > 2^-u` refutes it. Moreover a
branch that is `(P-complete)` in the Definition-P sense is complete at
*every* `u >= 3`, including the witnesses `u >= U0`, so the restriction
does not weaken the refutation of `(P-sound)` for such a branch. What is
weakened is the blanket sentence "no `Psi in M` complete on `g_L` is
`(P-sound)`": it must read "complete at some `u >= U0`". A certificate
complete only at small `u` is not addressed. The leaf quantifies over all
`u` only through `(P-sound)`; it does not ask for a fixed-`u` statement.

**Is a cleaner range provable?** Yes, in principle, by replacing
Chebyshev with Bernstein for the bounded iid per-read statistics
(standard inequality; the per-read `Z_P` is bounded by `6/5 + 1/401`, the
per-read `F̂_w` by `2 + 1`). With the note's own variance bounds and the
same forced tolerances, the exponents become

```
Z:        n tau^2 / (1120/L + tau)      >= u / 896800
spectrum: n tau9^2 / (176/L + 2 tau9)    >= u / 1424
```

(`n tau^2 >= u/(800L)`, `n tau9^2 >= u/(8L)`, and `tau, tau9` are tiny at
`n >= 51200 L 4^u`). The union bound needs
`2 e^{-u/896800} + 4^9 * 2 e^{-u/1424} <= 1/8`, which holds at
`u = 3.2*10^6` because `896800 * (7/2) = 3138800 < 3200000` and
`ln 32 < 7/2` (from `32^2 = 1024 < e^7`, and `e > 685/252`). So
`U0 = 2*10^9` can be replaced by `3.2*10^6` with the same proof
structure. This is recorded as **R-O2**; I did not rewrite the note's
theorem, and the sharper variance constants would lower the range further.

## 3. Cross-length comparison (item 3)

Legitimate for the scope lock. `(P-sound)` in Definition P is

> for every `L >= 2`, every `B >= L`, every `S in C_506` with `|S| <= B`,
> every integer `u >= 3`, and every `n >= C_0 N*(B,L,2^-u)` ...

so the rival truth of length `2L+2` is admissible with `B' = 2L+2 >= L`
(and `B' >= |g_L| = L+1`), and `N*` is nondecreasing in `B`, so
`n1 >= C0 N*(2L+2,L,2^-u)` is exactly the soundness scale. The estimator
receives neither `h` nor `B`, so the comparison is a statement about the
same length-blind branch at two truth lengths. What is *not* legitimate is
to read it as a statement about `R1reg` truths: `S_P` is outside `R1reg`.
It is a `(P-sound)` obstruction, which is exactly the second half of
Definition P.

## 4. Scope (item 4)

**Proved.** Proposition 2.1: `(P-complete)` for the `MARKext` home class in
`R1reg` at `c_q = 5.25*10^14`, `O(nL)` worst case, no `(P-sound)`. After
R-O1, the two statistics (placement-averaged marker length and width-9
spectrum) cannot both be `(P-sound)` on `g_L` for `u >= 3.2*10^6`
(Bernstein) or `u >= 2*10^9` (the note's Chebyshev).

**Refuted.** A certificate class (the two tests, or after R-O1 the exact
conjunction), not O3, not a lower bound on `N*` or on work, and not the
extension-pattern route. The gap map's O3 label correctly stays `OPEN`.

**Remaining exact statements.** `(SOUND_MARK)` in §5 of the note (a
degree-`<= 4` extension-pattern certificate with the stated tolerances and
gate, `(P-complete)` on `H_mark` and `(P-sound)` for all `|S| <= B`), and
the Arc Lemma. One remark on the Arc Lemma: for `g` unbordered -- in
particular for `g_L = A^L C`, whose only border is empty -- two marker
occurrences at cyclic distance `d in (0,|g|)` would force a border of
length `|g|-d`, so the `g`-contexts are disjoint; with `h = c|g|` they
cover the circle, `S = g^c`, and primitivity gives `c = 1`. The Arc Lemma is
therefore already proved for unbordered `g`; the overlapping-arc case that
remains open needs a bordered `g`.

**Nothing is upgraded.** The note's verdicts are honest (O3 OPEN, no
`(P-sound)`, no milestone completion), the gap-map O3 entry stays `OPEN`,
and the only inaccurate scope sentence is the gap map's "proves two things
on `R1reg \ W_R1`": `H_mark = MARKext ∩ R1reg` is not contained in
`R1reg \ W_R1` (it meets `W_R1`), though it does contain the explicit
family `A^{h-1}C` outside `W_R1`. The repair is a wording repair, not a
status change.

**Correction (2026-12-15, O3-arc audit; the text above is kept unchanged).**
The Arc Lemma remark above needs the anchored reading. The border forced by
two marker occurrences at cyclic distance `d in (0,|g|)` is a border of the
*anchored* word `g_P`, not of `g` in the abstract, and a circular word has no
intrinsic "unbordered" property: at `L = 400`, `g = A^{L-1}C` has `P = AC`
count 1 with `g_P = A C A^{L-2}` bordered (border `1`), while `P = CAA` has
`g_P = C A^{L-1}` unbordered (the linear word `A^L C` is unbordered, but it
is not the anchored word for `AC`). So "already proved for unbordered `g`"
must read "already proved for anchored-unbordered `g_P`", and "the
overlapping-arc case ... needs a bordered `g`" must read "needs a bordered
`g_P`". The latter case is not open: it is refuted exactly in
[x10-o3-arc-review-506.md](x10-o3-arc-review-506.md) §2 (Theorem ARC-FAIL:
`g = A^{L-1}C`, `P = AC`, `S = A C A^{L-2} C A^{L-1}` satisfies (a)-(c) with
difference `0`, with arcs overlapping in one position and one uncovered
position, and `|S| = 2L != |g|`). The Failed approaches line "Treating the
Arc Lemma as open for `g_L`: it is proved for every unbordered `g`" has the
same defect.

## 5. Repairs applied

| # | Location | Repair |
|---|---|---|
| R-O1 | `x10-o3-reg-506.md` §4, class `M` | The theorem's conclusion needs `M` to consist of rules that accept whenever (Z) and (S9) hold; as written (`accepts only if`) the conclusion is false (explicit rule with an extra wider-spectrum test, Section 2.1). Added as a marked paragraph; the "Hence no `Psi` ... is `(P-sound)`" sentence is qualified to `u >= U0`. |
| R-O2 | `x10-o3-reg-506.md` §4 Remark 4.1(ii) | Bernstein lowers `U0 = 2*10^9` to `3.2*10^6` with the same proof structure (Section 2.5); recorded, not applied to the theorem. |
| R-O3 | `x10-o3-reg-506.md` §0 table row 1 | `A^{h-1}C` is in `H_mark` for `L > 5` (the range where it is in `R1reg`). |
| R-O4 | `x10-o3-reg-506.md` §2 | The exposed selected arm `P_sel` is an interface extension of the audited Theorem 5.1 (which returns `S` up to rotation); harmless for the work bound. |
| R-O5 | `x10-o3-reg-506.md` §3 Lemma 3.2(d) | `E[F̂_w|X] <= freq` replaced by `N_X/q9 <= 2/q9`; the `162/q9^2` bound follows. |
| R-O6 | `x10-o3-reg-506.md` §3 Lemma 3.2(a),(c) | Conditional means written with `|X`; overlap exponent `9-|j-j'|`. |

The O3 gap-map entry gains a dated audit paragraph with the `AUDIT-STATUS`
quote of Section 0 above.

## 6. Independent verifier

`python3 docs/research/verify_506_x10_o3_reg_audit.py` -- 1,543,022 checks,
about 53 s, one process. It does not import or run the branch's verifier.
Blocks:

- **A (152).** `K*M = I` over four letters; exact `e2` and cross moments;
  `|cross| e2^5 <= 1/40`; power bounds; `e` and `pi` rational brackets.
- **B1 (1,528,466).** The rival construction for every `(r <= 3 shape,
  C-position)` at `L = 400` (all `216791` pairs, including the conditions
  the branch's B1 omits: `m_P <= 19L/20`, `x < y`, `y >= 21L/20-2`) and a
  sample at `L = 401, 1000`.
- **B2 (924).** For 66 selected patterns at `L = 400, 401, 1000`: the
  pattern is unique in `g_L` with one `C`, `count_{S_P}(P) = 2`, equal
  marker means, exact 9-mer proportionality, relative-position `C` counts,
  the no-`C` window formula, and full rotation-scan primitivity of `S_P`.
- **B3 (10).** Exhaustive singleton-fibre check for small two-`C`
  analogues over `{A,C}` (all words of the same length; the fibre is
  exactly the rotation set).
- **B4 (257).** Negative-covariance-pair census from exact
  `E[W_j W_{j'}|X]` for every shape at `L = 10, 12`: at most 4.
- **C1-C3 (12,764).** The exact quadratic/rational reductions of Lemma 3.2.
- **C4 (12).** Independent brute-force variances at `L = 20, 21` against
  the four bounds (the `Z` values reproduce the branch's C4 exactly).
- **D (408).** Berry-Esseen denominators, Gaussian-tail base case and
  monotonicity, the union bound at `U0`, and the Bernstein range
  denominators of R-O2.
- **E (29).** Cross-length arithmetic (`g_L in R1reg`, `S_P` outside it),
  the wider-spectrum counterexample counts, and the `u`-threshold.

## 7. Ledger

**Question.** Packet #506/O3: extend the `W_R1` cover to
`R1reg \ W_R1` -- a fixed `O(nL)` length-blind branch with
`(P-complete)` and `(P-sound)` at `C N*`, uniformly in `B >= L`,
`0 < delta <= 1/8`, with a `VERIFY_u` certificate. The audited branch
claims Proposition 2.1 (`(P-complete)` on `H_mark`) and Theorem OBS (the
marker-length/width-9 certificate class is not `(P-sound)`), with
`(SOUND_MARK)` and the Arc Lemma remaining.

**Result.** Item 1 PASS with minor repairs. Item 2: the pair, the equal
marker mean, the proportional width-9 spectrum, the forced tolerances and
the union-bound arithmetic are exact and independently reproduced; the
acceptance step is **not proved** for the class `M` as defined (explicit
counterexample), so Theorem OBS is true only after R-O1 restricts `M` to
rules accepting whenever both tests hold. The `u >= 2*10^9` range is a
proof artefact: it does not weaken the `(P-sound)` refutation for a branch
complete at every `u`, and Bernstein lowers it to `3.2*10^6` (R-O2).
Item 3 PASS. Item 4 PASS with repairs. **O3 stays OPEN; no leaf is
upgraded.**

**Epistemic class.** Independent audit with exact finite computation;
proofs in the review (the class-`M` counterexample, the Bernstein range)
are labelled proved; the note's universal statements are imported only
after the audit; finite checks are evidence for the listed instances.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition P/V;
imported audited Theorem 5.1 (`MARKext`), Theorem REG, `(I-X5(2))` with
`c_B = 1/52500`; standard Berry-Esseen with constant `1` and standard
Bernstein.

**Evidence.** [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md) and
[verify_506_x10_o3_reg_audit.py](verify_506_x10_o3_reg_audit.py)
(1,543,022 checks); the branch's [verify_506_x10_o3_reg.py](verify_506_x10_o3_reg.py)
(873,406 checks, rerun) and its imported notes.

**Failed approaches.** Acceptance of `S_P` from the two tests alone: false
for general `M` (extra tests). Treating `S_P` as an `R1reg` truth: it is
not. Treating `u >= 2*10^9` as a necessary range: it is a Chebyshev
artefact. Treating the Arc Lemma as open for `g_L`: it is proved for every
unbordered `g`.

**Recommended next packet.** Restrict `M` as in R-O1 and prove the
Bernstein range (R-O2) so that Theorem OBS covers all `u >= 8` (or all
`u >= 3` with sharper variance constants); then resolve the Arc Lemma for
bordered `g` (or exhibit an overlapping-arc pair) and the `(SOUND_MARK)`
Bernstein bookkeeping. In parallel, decide `Rem_R1` nonemptiness at
`L >= 400`.

**Branch and commit.** `research/506-s50-o3regaudit-20261215`, based on
`origin/research/506-s50-o3reg-20261215` (`30f30f68`) with
`origin/optimal-noisy` merged first; signed commits, `Co-authored-by` per
AGENTS.md.

Overall for merge into `optimal-noisy`: **PASS with repairs**.
