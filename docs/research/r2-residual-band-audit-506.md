# Independent audit of the R2 residual-band note (`r2-residual-band-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-r2raudit-20261211`. The auditor wrote neither the audited
note nor its verifier. The audited objects are
`docs/research/r2-residual-band-506.md` and
`docs/research/verify_506_r2_residual.py`, fetched from
`origin/research/506-s49-r2resid-20261211` at `5d915f6e`; the audited branch
was not edited. Context was read on `origin/optimal-noisy` at `6f9405f3`:
[r2-length-composite-506.md](r2-length-composite-506.md) with
[r2-length-composite-audit-506.md](r2-length-composite-audit-506.md)
(`B*`, `W_band`, the Sec. 6 repairs),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `X8'`, `X5(2)`),
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`),
[middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, `(O3)`, the score-test failures),
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md) (`LenCert`, Lemma 6.1),
[dense-split-certificate-506.md](dense-split-certificate-506.md) (row P1),
[coverage-map-506.md](coverage-map-506.md), and
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7
(`X5(2)`, `c_B = 1/52500`). Where a note and its audit disagree, the audit's
corrected statement is used.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).
This audit settles no milestone, supplies no estimator, proves no general
lower bound, and makes no Lean claim.

Companion finite verifier:
[`verify_506_r2_residual_audit.py`](verify_506_r2_residual_audit.py)
(standard library only; exact integer/`Fraction` arithmetic; an independent
re-implementation that imports neither the audited verifier nor any shipped
verifier; 1130 checks).

## 0. Verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**
(as stated). "PASS with stated repairs" means the mathematical conclusion
survives after the repair written here; the audited text does not contain
that repair.

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Decomposition `R2 \ W_band = A_{<400} ⊔ B_{>=400}`; length interval of `R2(L)` empty iff `L <= 8` | **PASS with a stated proof repair** (Sec. 1): the set algebra is correct; the step "`K > 6L/5` and `K` integral gives `K >= ceil(6L/5)+1`" is invalid as written (`L = 2` is a counterexample), and needs the strict margin for `L >= 400`; the finite range `L <= 399` is verified. The summary's "`R2(L)` is nonempty" for `L >= 9` should read "the length interval is nonempty" (the note's own remark says the word-set existence for `9 <= L <= 26` is open). |
| 2a | `F_L` (`L >= 27`, length `2L`, partner distance 2) lies in `C_506`, in `R2`, outside `W_band` | **PASS** (Sec. 2). The marker proof re-derives; the structure was also checked at every `L = 9..120` and `L = 400`. |
| 2b | `B*` is incomplete on `F_L` with probability 1 | **PASS** (Sec. 2). `L < 400` abstains; `L >= 400` rejects at the final `WinSep` check. |
| 2c | The `delta`-sequence lemma is false without `WinSep`: `sum delta = 1` for `(F_L, A^{L-1}C)` | **PASS** (Sec. 2). Proposition 4.2 re-derived; `delta_1 = 1`, all other `delta_z = 0`. |
| 2d | Exact nearest-distance gaps at `L = 6, 8` are `< 1/4` | **PASS as finite values** (`0.131107`, `0.092267`), with a precision repair (Sec. 2): `S_6` is actually `WinSep` (`dmin = 2 >= 1.4`), so only `L = 8` is a `WinSep`-free instance, and both are far below the theorem's `L >= 400` scope. |
| 3a | Gap lemma at `gamma = 7/20`: `E_S[d_g] - E_g[d_g] >= delta-bar/12 >= L/(12|S|)` | **PASS with a stated repair** (Sec. 3.1): all steps re-derive except the total-variation term, whose exponent is `-(19/75)L + 2`, not `-(17/50)L + 16/5`; the conclusion `>= delta-bar/1000` for the TV term survives at `L = 400` and above. |
| 3b | Conversion to the `m'`-guard purity test at guard constant 1000 | **PASS conditional on a decoder, with a stated repair** (Sec. 3.2): the Hoeffding exponent `m'/(288|S|^2) >= 1000/288 >= 10/3` and `e^{10/3} >= 22` are right; the margin `3 tau <= delta-bar/24` needs `|S| >= 130`, not `|S| >= 13` as displayed (the benchmark gives `|S| >= 400`, so the conclusion holds). |
| 3c | `Clust` completeness fails on the `gamma = 7/20` sub-band (Sec. 5.3, V6) | **FAIL as an obstruction** (Sec. 3.3): the four-point threshold grid is not exhaustive. At `L = 400` both displayed audited inequalities hold for thresholds `k = 85..94`, and even with the proof's `m q2 <= 2^-t/6` budget for `k = 89..94`. The umbrella status "NOT PROVED" remains correct (no one has proved `Clust` at `gamma = 0.35`), but V6 does not support it. |
| 3d | Method boundary: `gamma > 61/240` necessary for the `B*` gap route | **PASS** (Sec. 3.4). The algebra is exact. The finite `L = 400` grid is not a boundary (Sec. 3.4): at `gamma = 0.32`, `theta = 0.102` is feasible outside the tested grid. |
| 4a | Bounded-`L` decoder ratio is finite and maximal at `L = 399` | **PASS** (Sec. 4). The algebra is correct, including `u >= 3` and `B >= hmin`; the bracket maximum is at `L = 399` (5435-bit numerator, 4665-bit denominator). |
| 4b | The P1 import is an absolute constant, in scope at `eps = 1/20` | **PASS with a caveat** (Sec. 4): `C_P1` is a single absolute "sufficiently large" constant, independent of `L, G, B, t, n`, but it is never given a numerical value; P1 is exactly the `5%` channel for every `h >= L`, length-blind. The ratio is explicit only modulo `C_P1`. |
| 4c | Does this give a Definition-P branch for `L < 400`? | **No — NOT PROVED, and the note says so** (Sec. 4). It is a ratio bound for a decoder: no fixed `VERIFY_u` certificate and no (P-sound) clause. |
| 5a | What the note discharges of `X8'` | **PASS**: nothing new beyond the already-audited `W_band` branch `B*`; full `X8'` remains open. |
| 5b | Open statements `(DEC-gamma)`, `(G<400)`, `(C1)-word` stated exactly | **PASS with qualifiers** (Sec. 5): `(G<400)` is exact; `(C1)-word` is exact modulo the band/scale qualifiers; `(DEC-gamma)` is a decoder target, not a Definition-P branch obligation, and the sentence that it "would give a second coupled branch" is a plan, not a proved statement. |

Headline: **the note's main mathematical content is correct after one proof
repair in the gap lemma and two arithmetic repairs in the conversion.** The
decomposition, the explicit family `F_L`, the `B*` incompleteness, the
`delta`-sequence refutation, the `gamma = 7/20` gap lemma and the bounded-`L`
ratio all re-derive. The one substantive negative finding is V6: the claimed
finite obstruction to importing `Clust` at `gamma = 0.35` does not survive a
full scan of the threshold. The note correctly claims no new Definition-P
branch and no milestone.

## 1. The decomposition (packet item 1)

**Re-derived.** With
`R2(L) = {S in C_506(L) : ceil(6L/5) <= |S| < K}` and
`W_band = {S in R2 : L >= 400, WinSep(2/5 - 1/L)}`, the identity
`R2 \ W_band = A_{<400} ⊔ B_{>=400}` is set algebra: `W_band` is the
intersection of `R2` with `{L >= 400}` and the separation condition, so its
complement in `R2` is the union of `{L < 400}` and `{L >= 400, not WinSep}`,
and the two are disjoint. For an integer window distance `d`, failure of
`d >= 2L/5 - 1` is `d <= ceil(2L/5 - 1) - 1`, which is the displayed
`B_{>=400}`. The `WinSep` integer form `5d >= 2L - 5` used by `B*` is
equivalent to `d >= 2L/5 - 1` (checked in the `B*` verifier).

**Length interval.** `R2(L)` has an integer length iff
`ceil(6L/5) < K`. My exact recomputation for `L = 2..500` gives empty exactly
for `L <= 8` and nonempty for `L >= 9`, and `2L < K` exactly for `L >= 27`.
The note's closed forms are right: `V^L >= V^9 > (6/5)^2` for `L >= 9`, and
`V^27 > 4` for `L >= 27`.

**Proof repair.** The sentence "`K >= L sqrt(V^L) > 6L/5` with `K` integral
gives `K >= ceil(6L/5)+1 > ceil(6L/5)` in all cases" is not valid: at
`L = 2`, `K = 3 = ceil(12/5)`. What is needed is
`L sqrt(V^L) > ceil(6L/5)`, and the strict inequality alone does not give it
when `6L/5` is not an integer. The finite verifier covers `L <= 399`; for
`L >= 400` the margin is enormous:
`400 sqrt(V^400) = 400 V^200 > 6*400/5 + 1` (exact rational check in my
block A), and the ratio grows with `L`. So the conclusion "nonempty for every
`L >= 9`" stands with this repair.

**Summary overstatement.** The top summary says "`R2(L)` is empty for
`L <= 8` and nonempty for every `L >= 9`". What is proved is that the
*length interval* is nonempty; the note's own remark correctly says that
existence of a word in `R2(L)` for `9 <= L <= 26` is a finite question it does
not settle. The summary should say "length interval".

## 2. The family `F_L` (packet item 2)

**The family.** `X = A^{L-1}C`, `X' = G T A^{L-3}C`, `S_L = X X'` circular,
length `2L`.

**Structure (Theorem 4.1).** I re-derived the marker proof:

* positions mod `2L`: `C` at `L-1` and `2L-1`, `G` at `L`, `T` at `L+1`, all
  other letters `A`;
* an `(L-1)`-mer is determined by its marker content: `G` fixes the start;
  the only `T`-without-`G` window starts at `L+1`; the `C`-only windows are
  `s = 1` and `s = 2L-1-c` for `c <= L-3`; the all-`A` window forces
  `s = 0`. Hence all `2L` `(L-1)`-mers are distinct. `L`-windows are distinct
  because their `(L-1)`-prefixes are. The spectrum graph has in/out degree
  one and is connected (a closed walk through every edge), so it is one
  directed cycle with a unique Euler circuit up to rotation; a period would
  repeat an `(L-1)`-mer, so `S_L` is primitive with singleton own-length
  `L`-spectrum fibre, i.e. `S_L in C_506`;
* `S_{i+L} = S_i` except at `(0, L)` and `(1, L+1)`, and each length-`L`
  window meets every residue mod `L` once, so
  `Hamming(W_x, W_{x+L}) = 2`; for `L >= 9`, `2 < 2L/5 - 1`, hence `S_L` is
  not `WinSep`;
* `S_L in R2(L)` iff `2L < K` iff `L >= 27`, so `F_L` lies in `A_{<400}` for
  `27 <= L < 400` and in `B_{>=400}` for `L >= 400`.

My block B checks all of this at `L = 9, 27, 30, 50, 100, 400` (and I swept
`L = 9..120` separately during the audit), including `dmin = 2` by exhaustive
pair comparison at `L <= 100` and by distance-1 neighbour generation at
`L = 400`.

**`B*` incompleteness (Sec. 4.2).** For `L < 400`, `B*`'s first guard is a
deterministic `ABSTAIN`. For `L >= 400`, its final check requires
`WinSep(g)` of the returned word; `WinSep` is rotation-invariant and `S_L`
fails it, so no rotation of `S_L` can ever be returned, for every `n, u`. This
is a complete argument from the audited branch specification. **PASS.**

**The `delta`-sequence (Proposition 4.2).** With candidate `g = S_L` and rival
`T = A^{L-1}C`, the `T`-windows are `A^{L-1-z} C A^z`, `z = 0..L-1`. The
`g`-windows at `s = 0` and `s = L+z` (`z = 2..L-1`) are exactly the
`T`-windows `z = 0` and `z = 2..L-1`; the `T`-window `z = 1` is missing and
the `g`-window at `s = 1` is `A^{L-2}CG`, at distance 1. Hence
`delta_1 = 1`, all other `delta_z = 0`, `sum delta = 1 < L`,
`delta-bar = 1/L`. This refutes `B*` Lemma 5.1(iii) without `WinSep`. The
increment property Lemma 5.1(ii) indeed needs `WinSep` (the nearest window
jumps between the two copies). My block B checks the pattern for
`L = 9, 27, 30, 50, 100, 400`; I also checked it at `L = 6, 8`.

**Exact gaps at `L = 6, 8` (V3).** With `g = S_L`, `S = A^{L-1}C`, the exact
nearest-distance gaps `E_S[d_g] - E_g[d_g]` over all `4^L` reads are
`9175403321/69984000000 = 0.131107...` at `L = 6` and
`30994546037273/335923200000000 = 0.092267...` at `L = 8`, both below
`L/(4|S|) = 1/4`. I reproduced these independently in my block C.

Precision repair: at `L = 6`, `S_6` actually satisfies `WinSep`
(`dmin = 2 >= 2*6/5 - 1 = 1.4`), so that instance is not a `WinSep`-free
reading; at `L = 8`, `dmin = 2 < 2.2`, so it is. Both are at `L` far below the
theorem's `L >= 400` scope. The clean `WinSep`-free refutation of the
`delta`-lemma is Proposition 4.2 at `L >= 27`, where `S_L` is not `WinSep`;
the finite gaps only illustrate the numerical collapse.

## 3. The `gamma = 7/20` sub-band (packet item 3)

### 3.1 The generalized gap lemma (Theorem 5.1)

I re-derived the proof against `B*` Sec. 5 with `gamma = 7/20`,
`theta = 11/100`, `L >= 400`.

* **Lemma 5.1(gamma)(ii).** Uniqueness needs
  `gamma L - 1 - delta_z > delta_z`, true since
  `L(gamma - 2 theta) = 52 > 1` at `L = 400`. The increment argument needs
  `2 theta L + 1 < gamma L - 1`, true at `L >= 400`. **PASS.**
* **Lemma 5.1(gamma)(iii).** If some `delta >= theta L`, then with
  `P = max delta`, the Lipschitz path gives `sum delta >= P(P+1)/2`, and
  `(theta L)(theta L + 1)/2 >= L` since `theta^2 L + theta >= 2` at
  `L = 400` (monotone). Otherwise all `delta < theta L`, the nearest window
  increments, and primitivity gives `sum delta >= L`. **PASS.**
* **Lemma 5.2(gamma)(a).** The Markov-mgf bound gives
  `e(v_x) >= L/20 - J L 2^{-(6/5)(gamma L - 1)}`; with
  `J <= 4L 2^{L/25+1}` the range term is
  `4L^2 2^{-(19/50)L + 11/5} <= 1/100` at `L = 400` (exact integer form in my
  block D). **PASS.**
* **Lemma 5.2(gamma)(b).** Per window the exponent is
  `-(6/5)(gamma L - 1) + (53/20) delta`, worst case `n_{10} = delta`; the
  margin after summing over `J` is `(6/5)gamma - (53/20)theta - 1/25 =
  177/2000`. The endpoint bound `4L^2 2^{-(177/2000)L+11/5} <= 1/50` at
  `L = 400` checks exactly. **PASS.**
* **Lemma 5.3 and assembly.** Bad indices give
  `delta - L/10 >= delta/11`; good differing indices give
  `(14/15) delta - eps_L`, and the count factorisation costs at most
  `eps_L * delta-bar_good`; hence
  `(1/11 - 1/1000) delta-bar = (989/11000) delta-bar >= delta-bar/12`.
  **PASS.**
* **Frequency (TV) term.** Here the displayed exponent is wrong. With
  `TV <= beta J`, `beta <= delta-bar/(theta L)`, `max-min <= J L 2^{-L/3}`
  and `J^2 <= 16L^2 2^{2L/25+2}`,
  `TV * (max-min) <= delta-bar * (16L^2/theta) 2^{-(19/75)L+2}`.
  The note writes `2^{-(17/50)L+16/5}`. Since
  `-1/3 + 2/25 = -19/75 != -17/50`, the displayed exponent does not follow
  from the stated bounds. **Repair:** use `-(19/75)L + 2`. The conclusion
  survives: at `L = 400` the coefficient is at most `2.92e-23 <= 1/1000`
  (exact integer check in my block D), and the coefficient decreases for
  `L >= 400`. The audited V4 check verifies the stronger, underived form,
  so it is not evidence for this step; the final inequality is.

### 3.2 Conversion at guard constant 1000 (Sec. 5.2)

The conversion re-derives as follows. With the `m'` guard raised to
`m' >= 1000 Bcap^3/L` and `Bcap >= |S|`, `m'/|S|^2 >= 1000|S|/L >= 1000`.
The test-passing event, on the good simulation event, needs
`3 tau <= delta-bar/24` to leave a `delta-bar/24` deviation from the mean
`E_S`; then Hoeffding gives exponent
`2 m' (delta-bar/24)^2/L^2 = m' delta-bar^2/(288L^2) >= m'/(288|S|^2) >=
1000/288 >= 10/3`, and `e^{10/3} >= 22` from `e >= 27/10`. Simulation-side
Bernstein stays `1/256`, so `1/22 + 1/256 = 139/2816 <= 1/20`.

**Repair:** the margin `3 tau <= delta-bar/24` holds iff
`72 <= sqrt(40|S|)`, i.e. `|S| >= 129.6`, hence `|S| >= 130`, not
`|S| >= 13` as displayed. The benchmark has `|S| >= L >= 400`, so the
conclusion is unaffected. The rest is correct: the `1000` guard is affordable
at a completeness scale `C' B^4(u+1)/L` with a larger absolute `C'`, hence
`<= c_q' N*` for a larger `c_q'`. The section is explicitly conditional on a
decoder, and Theorem 5.1 is a candidate-only separation lemma. **PASS
conditional, with the repair.**

### 3.3 The `Clust` obstruction (Sec. 5.3, V6): FAIL as stated

The per-position mismatch law at clean distance `d = gamma L` is
`p_diff = (1-gamma)(29/300) + gamma(871/900) = 0.40156` at `L = 400`
(`d = 140` exactly), and `p_same = 29/300`. The audited `Clust` seed
conditions are (a) `h q1 <= 1/(2j)` for `j <= 10 L t0`, i.e. at most
`1/24000` at `t0 = 3`, and (b) `m q2 <= 2^-t0/6 = 1/48`, where
`m <= K ceil(60L)`. The note tests `m q2 <= 1` instead of `1/48` and only the
thresholds `tau in {3/20, 1/5, 1/4, 3/10}`.

I scanned all integer thresholds `k = 0..400` exactly (my block F):

* with the displayed `m q2 <= 1`, both (a) and (b) hold for
  `k = 85..94` (e.g. `k = 92`: `h q1 = 4.90e-6 <= 1/24000`,
  `m q2 = 5.4e-4 <= 1`);
* with the proof's `m q2 <= 1/48`, both hold for `k = 89..94`.

So the four-point grid misses an overlap and does **not** exhibit a failure of
the audited sufficient conditions. The table's four rows reproduce to the
displayed precision
(`8.633e-21 / 1.050e8`, `9.693e-11 / 58.92`, `2.176e-3 / 7.783e-8`,
`2.581e2 / 5.447e-19`), but at `tau = 0.15` and `0.2` the note's (a) is the
weak `1/(2j)` form: the *displayed* proof chain uses `h q1 <= e^{-0.17L}`,
and at `gamma = 0.35` that stronger condition holds only for `k <= 45`, while
`m q2 <= 1/48` needs `k >= 89`; with the strong form there is indeed no
overlap. **Corrected statement:** "the imported `Clust` proof, in the strong
`h q1 <= e^{-0.17L}` form it displays, does not extend to `gamma = 7/20` by the
seed-tail route; in the weaker `1/(2j)` form the audit left as sufficient,
the finite scan does not obstruct it." The status "`Clust` completeness on the
`gamma = 7/20` sub-band: NOT PROVED" remains correct; V6 is not its evidence.

### 3.4 The method boundary (Sec. 5.4)

The algebra is exact: with `M(gamma,theta) = (6/5)gamma - (53/20)theta - 1/25`,
conditions `theta > 1/10` and `M > 0` force
`(6/5)gamma > 53/200 + 1/25 = 61/200`, i.e. `gamma > 61/240`
(my block D checks `M(61/240, 1/10) = 0`). This is a boundary of the
`B*` nearest-distance route, not of the problem.

Finite-grid caveat: V5's `theta` grid starts at `0.105`, but the boundary is
approached as `theta -> 1/10`. At `L = 400`, `gamma = 0.32`, `theta = 0.102`
is feasible (my block E), while `theta = 0.105` is not; and at
`gamma = 0.26`, `theta = 0.102` passes the asymptotic conditions
(`M > 0`, `theta < gamma/2`) but fails the `L = 400` endpoint. So the grid
statement is a finite-`L` remark and does not locate a boundary; the
asymptotic `61/240` statement is the proved one.

## 4. Bounded `L < 400` (packet item 4)

**The ratio.** P1's sample bound is, for truth length `G`,
`n >= C_P1 [4^L + t(G^4 U V^{L-1} + G^3 V^L)]`, `U = 59/3136`,
`V = 3307/3136`. It is increasing in `G`, so the uniform bound over `G <= B`
is `N_q(B,L,u) = C_P1[4^L + u(B^4 U V^{L-1} + B^3 V^L)]` at `t = u`. On
residual home truths, `B >= h >= ceil(6L/5) > L`, so `X5(2)` gives
`N* >= c_B B^4 u/L` (bounded-defect §7: `N* >= (ln 2)/(684 v5) B^4 t/L`
with `v5 = 45472/855`, and `(ln 2)/(684 v5) >= 1/52500`), and

```
N_q/N* <= (C_P1/c_B) [4^L L/(B^4 u) + L U V^{L-1} + L V^L/B]
        <= (C_P1/c_B) [4^L L/(3 hmin^4) + L U V^{L-1} + V^L],
hmin = ceil(6L/5),  u >= 3,  B >= hmin.
```

Every step is correct: `1/u <= 1/3`, `B >= hmin`, `L/B <= 1`. The bracket is
a finite exact `Fraction` for each `L`; its maximum over `2 <= L <= 399` is
at `L = 399` (block G; 5435-bit numerator, 4665-bit denominator). Hence an
absolute (huge) `c_q` exists with `N_q <= c_q N*`, and P1 runs in `O(nL+L)`
all-input. **PASS.**

**The P1 import.** Source facts from
[dense-split-certificate-506.md](dense-split-certificate-506.md) Eq. (1) and
its §10 review: there is a deterministic guarded estimator, length-blind,
with `O(nL+L)` bounded-word work on all inputs, and error at most `2^-t` on
the benchmark class whenever `n >= C[D + t(G^4 U V^{L-1} + G^3 V^L)]` for a
**sufficiently large absolute** `C`. This `C = C_P1` is a single constant
independent of `L, G, B, t, n` (the note's proof only ever needs `C` above a
fixed threshold; the review records `C3 >= 4000`, hence `C` large, but no
numerical value). So: it is really absolute, and it is in scope at exactly
`eps = 1/20` for every `h >= L`, including `L < 400`. The ratio bound is
explicit only modulo this unspecified constant, exactly as the note says.

**Definition-P branch?** No. P1 supplies neither a fixed `VERIFY_u`
certificate accepted by a verifier nor a (P-sound) clause; Definition P needs
both. What is closed is the (decoder, sample scale, runtime) half: a decoder at
`c N*` with `O(nL)` work. The note says this ("It does not close Definition
P"). **NOT PROVED for the branch, correctly not claimed.**

**Consistency repair.** Sec. 3's table earlier says the only competitive
audited decoders on the residual are P3/P4 and `(C1)`. With Sec. 6.1's ratio,
P1 is competitive on `A_{<400}` too (with an astronomical but finite
constant), so the corrected sentence includes P1 for `L < 400`.

## 5. What this discharges of `X8'`, and the open statements (packet item 5)

`X8'` ([composition3-promise-506.md](composition3-promise-506.md) §4) asks for
a promise-certified branch with home class
`H_8 = {S in C_506 : 6L/5 <= |S| < K}`, `N_8 <= c_8 N*`, (P-complete) on all
of `H_8`, (P-sound), and `O(nL)` work.

**Discharged.** Nothing new: the only promise-certified middle-band branch is
still `B*` on `W_band` (`L >= 400`, `WinSep`), which was already discharged by
[r2-length-composite-506.md](r2-length-composite-506.md) as audited. This note
adds a gap lemma for the wider `W_band^{(7/20)}` and a decoder ratio at
`L < 400`, but neither is a branch with a verifier. On the residual,
`B*`'s (P-sound) holds (audited: every `S` with `|S| <= B`), while its
(P-complete) fails; the note's `F_L` is an explicit witness at every
`L >= 27`.

**The open statements.**

* `(G<400)` is stated exactly: an `O(nL)` certificate statistic (with the
  `B*` guards, parameters computed once, bounded simulation coins, the
  audited `VERIFY_u` field checks) whose mean gap over residual candidates
  with `L < 400` and rivals `|S| <= B <= Bcap` is `>= c L/|S|` for an absolute
  `c > 0` (allowed to depend on the bounded range only through the finite
  max). This is precisely the uniform-gap statement Sec. 6.2.2 says is
  needed; the `d_g` statistic does not satisfy the `B*` form by `F_L`. It
  should perhaps say "statistic with a deterministic `O(nL)` evaluation and a
  fixed verifier", but the intent is clear. **PASS.**
* `(C1)-word` is the middle-band4 §7 open item: genome recovery (not only
  length) for `(C1)` truths in `6L/5 <= h <= L^2` at `L >= 2^40`, plus any
  analogue for `400 <= L < 2^40` or `h > L^2`. Since these are band truths one
  should also say `h < K` and name the sample scale; with those qualifiers it
  is exact. **PASS with qualifiers.**
* `(DEC-gamma)` is a decoder statement: an `O(nL)` decoder recovering the
  exact spectrum (hence word and `h`) of every `W_band^{(7/20)}` truth at
  `n >= C B^4 t/L` with error `<= 2^-t`. It is exact as a decoder target, but
  it is not a Definition-P branch obligation: no `VERIFY_u`, no (P-sound)
  clause, and "would give a second coupled branch" with Theorem 5.1 and
  Sec. 5.2 is a plan that presumes the decoder is packaged into the `B*`
  block/certificate architecture. **PASS only as a decoder target; the branch
  sentence is conditional.**
* The remaining uncoupled `(COMP)`/`(O3)` items are quoted from the `B*` note
  Sec. 8 and are still open ([middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
  §6.5: `(O3)` assumed and open, with precision unstated).

## 6. Corrected statements (summary)

1. **Sec. 2 length argument.** Replace "`K >= ceil(6L/5)+1`" by: for
   `L <= 399` it is the finite check (V1); for `L >= 400`,
   `L sqrt(V^L) > 6L/5 + 1`, hence `K > ceil(6L/5)`. (The inference from
   `K > 6L/5` alone is false at `L = 2`.)
2. **Top summary.** "`R2(L)` nonempty for `L >= 9`" should be "the length
   interval of `R2(L)` is nonempty"; word existence for `9 <= L <= 26` is
   open.
3. **Sec. 4.3 finite gaps.** The `L = 6` instance has `S_6` `WinSep`; only
   `L = 8` is a `WinSep`-free instance, and both are outside `L >= 400`. The
   clean `WinSep`-free refutation is Proposition 4.2 at `L >= 27`.
4. **Sec. 5.1 TV term.** The exponent is `-(19/75)L + 2`, not
   `-(17/50)L+16/5`; the coefficient bound `<= 1/1000` at `L >= 400` still
   holds.
5. **Sec. 5.2 margin.** `3 tau <= delta-bar/24` needs `|S| >= 130`, not 13.
6. **Sec. 5.3 `Clust`.** The four-point grid does not obstruct the audited
   seed conditions: both hold for `k = 85..94` in the displayed weak form
   (`k = 89..94` with `m q2 <= 2^-t/6`). The obstruction survives only in the
   strong `h q1 <= e^{-0.17L}` form. The status "NOT PROVED" is unchanged.
7. **Sec. 5.4 finite grid.** At `gamma = 0.32`, `theta = 0.102` is feasible;
   the grid does not locate the finite-`L` boundary. The asymptotic `61/240`
   statement is correct.
8. **Sec. 3 table.** Include P1 among the competitive decoders on
   `A_{<400}` (huge finite constant), consistently with Sec. 6.1.
9. **`(DEC-gamma)`.** Either state it as a decoder target only, or add the
   certificate/(P-sound) interface needed for a Definition-P branch.

## 7. Finite verifier

`python3 docs/research/verify_506_r2_residual_audit.py` (1130 checks, ends
`r2-residual-audit checks passed`) checks independently, with exact
integer/`Fraction` arithmetic and importing neither the audited verifier nor
any shipped verifier:

* **A** `K(L)` by exact binary search for `L = 2..500`: the emptiness and
  `2L < K` characterizations, spot values `K(8)=10`, `K(9)=12`, `K(26)=52`,
  `K(27)=56`, `K(30)=67`, `K(400)=16356417`, the `L = 400` margin
  `400 V^200 > 6*400/5+1`, and the `L = 2` counterexample to the inferred
  step;
* **B** `F_L` at `L = 9, 27, 30, 50, 100, 400`: distinct windows and
  `(L-1)`-mers, partner distance 2, `dmin = 2` (pairwise at `L <= 100`,
  neighbour generation at 400), primitivity, the `delta` pattern, `R2`
  membership exactly for `L >= 27`, and non-`WinSep`;
* **C** the exact gaps at `L = 6, 8` by full enumeration with integer
  numerators, and the `WinSep` status of `S_6`/`S_8`;
* **D** the `gamma = 7/20` constants: increment, `P(P+1)/2`, bad coefficient
  `1/11`, margin `177/2000`, `eps_L`/range endpoints and monotone ratios, the
  corrected TV exponent `19/75` with its exact `<= 1/1000` check, the gap
  `>= 1/12`, the `61/240` boundary, the guard-1000 conversion, and the
  `|S| >= 130` threshold;
* **E** the finite `gamma` grid: `(0.35, 0.11)` and `(0.40, 0.14)` feasible,
  none on the four-point grid, and the two grid-boundary instances
  `(0.32, 0.102)` feasible / `(0.26, 0.102)` asymptotically feasible but
  finite-infeasible;
* **F** the `Clust` tails at `L = 400`: the four displayed rows, the full
  threshold scan with the overlaps `85..94` (displayed form) and `89..94`
  (`2^-t/6` budget), and the no-overlap fact for the strong `e^{-0.17L}` form;
* **G** the P1 bracket: maximum at `L = 399`, bit lengths, and domination of
  the actual ratio on a grid of `(L, B, u)`.

The audited verifier `verify_506_r2_residual.py` at `5d915f6e` was re-run
unchanged: `r2-residual checks passed (1269 checks)` (about 2 s). Finite
checks are evidence for the finite instances and endpoint inequalities only;
the universal statements are the arguments in the note and in this audit.

## Ledger

* **Question.** Independent audit of the R2 residual-band note at
  `5d915f6e`: (1) the decomposition of `R2 \ W_band` and the `L <= 8`
  emptiness; (2) the family `F_L` and the `B*`/`delta`-sequence failures;
  (3) the `gamma = 7/20` gap lemma, its guard-1000 conversion and the
  `61/240` method boundary; (4) the bounded-`L` P1 ratio (finiteness, maximum,
  what is imported, whether it is a Definition-P branch); (5) what is
  discharged of `X8'` and whether the open statements are exact.
* **Result.** Items 1, 2, 3a, 3b, 3d, 4a, 4b, 5 pass, with repairs: the
  `L >= 400` length margin, the TV exponent `19/75`, the margin threshold
  `|S| >= 130`, and qualifiers on the finite-gap and `(DEC-gamma)` wording.
  Item 3c (the `Clust` obstruction) fails as stated: a full threshold scan
  finds overlaps the four-point grid misses; the strong-form obstruction
  survives, the status "NOT PROVED" does not change. The bounded-`L` ratio is
  only a decoder-half bound, not a Definition-P branch. `X8'` gains nothing
  beyond the already-audited `W_band`; milestone 2 remains open.
* **Epistemic class.** Independent audit: re-derived proofs, exact finite
  arithmetic, and source-scope reconciliation. Imported audited facts
  (`B*` with its Sec. 6 repairs, `Clust`'s scope, `X5(2)`, P1, `(C1)`
  Theorem 2.1/Lemma 6.1) are used at their audited scopes. No new estimator,
  no Lean, no general lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `eps = 1/20`; oriented
  uniform-start reads of common length `L`; `N*` comparison knowing `B` but
  not `h`; Definition P/V of composition3; the audited notes at the commits
  listed in the header.
* **Evidence.** The audited note and verifier at `5d915f6e` (verifier re-run:
  1269 checks pass); context notes and audits on `origin/optimal-noisy` at
  `6f9405f3`; `verify_506_r2_residual_audit.py` (1130 exact checks); the
  re-derivations in Secs. 1-5.
* **Failed approaches.** Inferring `K >= ceil(6L/5)+1` from `K > 6L/5` alone
  (false at `L = 2`; repaired by the `L >= 400` margin). Claiming the
  four-point `Clust` threshold grid is an obstruction (it misses the overlap
  `85..94`). Using the TV exponent `17/50` (the derivation gives `19/75`).
  Quoting `|S| >= 13` for the `3 tau` margin (needs 130). Treating P1 as a
  Definition-P branch (it has no verifier and no (P-sound)). Treating the
  `(C1)` length finder as word recovery (it is length only). Reading
  `(DEC-gamma)` as already a branch obligation (it is a decoder target).
* **Recommended next packet.** (i) Retune the `Clust` threshold at
  `gamma = 7/20` against the exact tails (the overlap `k = 89..94` suggests
  the seed step may extend; the misassignment and majority steps still need
  re-derivation) or prove a non-clustering `(DEC-gamma)` decoder. (ii) Attack
  `(G<400)`: a bounded-`L` statistic with a uniform `c L/|S|` gap and a fixed
  `VERIFY_u`, or a proof that no nearest-distance statistic can have one.
  (iii) `(C1)-word` recovery at the certified length. (iv) Apply the four
  one-line repairs (TV exponent, `|S| >= 130`, finite-gap wording, length
  margin) to the audited note.
* **Branch and commit.** `research/506-s49-r2raudit-20261211`; this note and
  `verify_506_r2_residual_audit.py` are committed on that branch. The audited
  branch `research/506-s49-r2resid-20261211` at `5d915f6e` was not edited.
