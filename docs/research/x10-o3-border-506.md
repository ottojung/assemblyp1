# O3 border packet: bordered candidates (width lemma, convention obstruction, lag separation) and the `B = L` sector refuted as stated / repaired by the gate (#506 milestone 2, exactly `eps = 1/20`)

Status: **analytical note with exact finite checks; unaudited** (no independent
audit yet). No Lean formalization, no milestone completion. Issue #506,
milestone 2, exactly `eps = 1/20`, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). Branch
`research/506-s50-o3border-20261215`, based on `origin/optimal-noisy`
(`70728e53`, which already contains
[x10-o3-arc-review-506.md](x10-o3-arc-review-506.md); no further merge needed).

Companion finite verifier:
[`verify_506_x10_o3_border.py`](verify_506_x10_o3_border.py) (standard library
only; exact integer/`Fraction` arithmetic; 11,466 checks, all passing). It
checks the displayed instances (`L = 400, 401` and the run sweeps) and every
rational coefficient inequality in Secs. 2–3. The universal statements
(at every `L` in the stated ranges) are the analytic proofs in this note.

## 0. Verdicts

Packet goals: (a) for bordered anchored candidates, find an `O(nL)`
length-blind statistic detecting uncovered arcs and prove `(P-sound)` with
it, or prove a matching obstruction for a named kind; (b) the `B = L` sector:
prove `(P-sound)` of the marker branch at `B = L`, or give an exact
counterexample; (c) if time remains, infeasible-span chaining. Outcome:
**(a) proved on an explicitly defined part (deterministic width lemma +
lag separation of the `m = L` family), with an exact obstruction under the
primitive-only fibre convention and the general all-words lag lemma left
open; (b) refuted as stated for `VERIFY_ext*`, proved for the repaired gate
variant `VERIFY_ext**`; (c) not closed (exact remainder stated). O3 stays
OPEN; no leaf is upgraded.**

| # | Item | Verdict |
|---|---|---|
| 1 | Deterministic width lemma for bordered candidates | **PROVED HERE** (Theorem ARC-WIDTH, Sec. 2.1): (a) + width-`L` frequencies on the candidate support force `S` a rotation of `g`, for every anchored candidate (bordered or not), under the operative all-words fibre convention. The hypothesis is exactly what dense width-`L` tests would supply; their `O(nL)` polynomial-scale statistical implementation is **not** proved (Sec. 2.4). |
| 2 | Matching obstruction, primitive-only convention | **PROVED HERE** (Theorem OBS-PRIM, Sec. 2.2): at `m = L+1` the pair `g = A^L C`, `P = AC`, `S = AC A^{L-1} C A^L` has identical read laws (`q_S = q_g`), `S` primitive-only-singleton, anchored-bordered. No read-based statistic of any kind can accept `(g, P)` completely and soundly. Under the operative all-words convention `S` is excluded by the rival `g^2`. |
| 3 | Lag-pair separation, `m = L` family | **PROVED HERE** (Proposition LAG-L, Sec. 2.3): the single-placement lag-`L-1` pair `(C,C)` statistic separates the ARC-FAIL pair with frequency gap `1/(2L)`; all other lags `< L` are proportional. The general bordered lag lemma (all-words) is **OPEN** (stated exactly in Sec. 2.3); it is false under the primitive-only convention by item 2. |
| 4 | `B = L` sector for `VERIFY_ext*` as stated (gate `10^6 L^2 u`) | **REFUTED** (Theorem B-L-FAIL, Sec. 3.1): for every `C0, K` there are `L >= 10^10`, `u = ceil(sqrt(L))`, `n1 = K L^2 u >= C0 N*(L,L,2^-u)` with wrong-acceptance probability `>= 997/1000`. The pair is explicit (`g = B A^{L-4} C^3`, `S = A^{L-3} C^3`, `P = CCC`, both length `L`). |
| 5 | `B = L` sector, repaired gate | **PROVED HERE** (Theorem MARK**, Sec. 3.2): with the gate strengthened to `n >= 10^8 L^3 u`, the variant `VERIFY_ext**` is `(P-complete)` on `H_mark*` at `c_q = 1.05*10^15` and `(P-sound)` at `C0 = 10^12` for **all** `B >= L` (including `B = L`), `L >= 400`, `u >= 3`, `O(nL)` work, on the anchored-unbordered feasible-span part inherited from Theorem MARK*. |
| 6 | Infeasible spans (`span + |g| >= 2L`) | **OPEN** (Sec. 4): no single-read placement statistic exists for the affected extension patterns; no chaining argument is proved. |

Scope honesty: item 4 refutes `VERIFY_ext*` **at `B = L` only** (its
`B > L` clause is Theorem MARK* of the predecessor, audited). Item 5 repairs
the gate; it does not extend the candidate class. Item 2 is conditional on
the primitive-only fibre convention, which is **not** the operative reading
([composition3-promise-506.md](composition3-promise-506.md) Sec. 1.1: the
multiset of windows determines `S` up to rotation, over all rival words);
under the operative convention the remaining bordered question is exactly
the open lag/width implementation in Sec. 2.4.

Sources read: [x10-o3-arc-506.md](x10-o3-arc-506.md) (Secs. 1–6),
[x10-o3-arc-review-506.md](x10-o3-arc-review-506.md) (Secs. 1–5, repairs
R-ARC-1/R-ARC-2), [x10-o3-reg-506.md](x10-o3-reg-506.md) (Secs. 1, 5),
[x10-o3-reg-review-506.md](x10-o3-reg-review-506.md) (Sec. 4 with its dated
correction), the O3 entry of [m2-gap-map-506.md](m2-gap-map-506.md), Sec. 3.4
of [m2-plan-506.md](m2-plan-506.md), and
[composition3-promise-506.md](composition3-promise-506.md) Sec. 1.1 and Sec. X5
(items 1–4) for the fibre convention and the `B = L` sandwich.

## 1. Setting and imports

Benchmark, scope lock, Definition P/V, anchored words and `VERIFY_ext*` as in
the predecessor note Secs. 1 and 5 ([x10-o3-arc-506.md](x10-o3-arc-506.md)):
`eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60`; `M = K^{-1}`,
`M(a,a) = 59/56`, `M(a,b) = -1/56`. `C_506` is the class of primitive circular
DNA words of length `h >= L >= 2` whose own-length `L`-spectrum fibre is a
singleton (composition3 Sec. 1.1: the multiset of the `h` length-`L` windows
determines the word up to rotation; rival words are arbitrary circular words
unless a note says primitive-only). Integer exponent `u >= 3`
(`delta = 2^-u`); `L >= 400` in all new theorems except where a counterexample
chooses larger `L`.

**Imports (each at its audited stated scope).**

- (I-MARK) `MARKext` decoder (regime-r1-cover Theorem 5.1, audited PASS with
  the span-cap repair), as restated in predecessor Sec. 1.
- (I-MARK*) Theorem MARK* of [x10-o3-arc-506.md](x10-o3-arc-506.md) Sec. 5
  (audited PASS with repair R-ARC-1): `VERIFY_ext*` is `(P-complete)` on
  `H_mark*` at `c_q = 1.05*10^15` and `(P-sound)` at `C0 = 10^12` for `B > L`,
  `L >= 400`, `u >= 3`, `O(nL)` work. Its per-read bounds are reused below:
  marker placement-averaged variance (5.1) there; single-placement extension
  statistics `Var <= (59/56)^8 < 2`; width-9 statistics `Var <= (59/56)^18 < 4`;
  centred bounds `< 3` (Block A here).
- (I-X5(2)) `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`, `c_B = 1/52500`.
- (I-X5(34)) `B = L` sandwich (composition3 Sec. X5, items 3–4, PROVED
  audited): with `t = log2(1/delta)`,
  `10^{-8} L(t + ln L) <= N*(L,L,delta) <= 15000 L(t + ln L)` for `L >= 2`.
  At `delta = 2^-u`, `t = u`.
- (I-BERN) Bernstein, standard form as in predecessor Sec. 1; (I-CHEB)
  Chebyshev.

**Restated hypotheses.** For candidate `(g, P)`, `m = |g|`, truth `S`,
`|S| = h`, `Bcap >= 1`, `h <= Bcap`:

- (a) `|count_S(P)/h - 1/m| <= 1/(8 Bcap m)`;
- (b) for all `x in Z_m`, `a in Sigma`:
  `|count_S(Q_{x,a})/h - count_g(Q_{x,a})/m| <= 1/(4 Bcap)`,
  `Q_{x,a} = P cup {(x,a)}`;
- (d) for every length-`L` word `w` in the support of `g`'s `L`-windows:
  `|count_S(w)/h - count_g(w)/m| <= 1/(4 Bcap)`.

## 2. Bordered candidates

### 2.1 The deterministic width lemma (proved here)

**Theorem ARC-WIDTH.** Let `g` be a circular word, `m = |g| in [L, 6L/5)`,
`P` a count-1 pattern of `g` (any `r`, any span). Let `S in C_506`
(all-words fibre) with `h = |S| <= Bcap` satisfy (a) and (d). Then `h = m`
and `S` is a rotation of `g`. (Hypotheses (b), (c), bordered or unbordered
`g_P`, and primitivity of `g` are not needed.)

*Proof.* From (a) as in Theorem ARC-UNB of the predecessor:
`|count_S(P) m - h| <= h/(8 Bcap) <= 1/8`, hence with
`c = count_S(P)`,
```
h = c m.                                            (2.1)
```
(`c >= 1` since `h >= L >= 2` and `m <= 6L/5` give `c = h/m > 0`.) For
`w` in the support of `g`, (d) multiplied by `h` gives
`|count_S(w) - (h/m) count_g(w)| <= h/(4 Bcap) <= 1/4`; with (2.1)
`h/m = c` is an integer, so
```
count_S(w) = c * count_g(w)   for every support window w of g.   (2.2)
```
Summing (2.2) over the support: `sum_w count_g(w) = m` (the `m` starts of
`g`), so the number of `S`-windows lying in the support of `g` is
`c m = h`; i.e. **every** length-`L` window of `S` is a window of `g`, with
count exactly `c` times its count in `g`. Hence the `L`-spectrum multiset of
`S` equals that of `g^c` (whose windows are `c` repeats of those of `g`).
If `c >= 2`, `g^c` is a non-primitive rival word with the same spectrum as
`S`; by the all-words singleton fibre of `S`, `g^c` is a rotation of `S`,
so `S` is a rotation of a repetition, contradicting primitivity of
`S in C_506`. Thus `c = 1`, `h = m`, and equality of the window multisets at
equal length gives `S` a rotation of `g` (the window starting at any fixed
start of `S` is a rotation window of `g`, and indeed the multisets being
equal at `h = m` means the rotation multisets agree). `[]`

Remark: the predecessor's Remark 3.3 notes that width-`L` frequencies
separate the ARC-FAIL pair; Theorem ARC-WIDTH is the exact deterministic
statement behind that remark, for *every* anchored candidate. What it does
not supply is an `O(nL)` statistical test of (d) at polynomial sample size;
Sec. 2.4 states that gap precisely.

### 2.2 Primitive-only obstruction at `m = L+1` (proved here)

**Theorem OBS-PRIM.** For every `L >= 400`, with
```
g = A^L C  (|g| = m = L+1),   P = AC,   S = A C A^{L-1} C A^L  (|S| = 2L+2),
```
the anchored word `g_P = A C A^{L-1}` is bordered (border `1` only);
hypotheses (a), (b), (c) hold with difference exactly `0`; every lag-pair
frequency (`s < L`) and every width-`L` frequency of `S` equals that of `g`;
`g` and `S` are primitive; `S` has singleton fibre among primitive rivals
but not among all words (the rival `g^2` has the same spectrum). Consequently
`q_S = q_g`: under the primitive-only fibre convention no read-based rule
complete for `g` at exponent `u` is sound for the candidate `(g, P)`.

*Proof.* Counts (a)–(c) with difference `0` are the `m = L+1` variant of
predecessor Remark 3.1 (Block B recomputes (a), (b) for all `(x,a)`,
width-9 proportionality, lag proportionality for **all** `s < L`, and
width-`L` proportionality `count_S(w) = 2 count_g(w)` at `L = 400, 401`).
Fibre: any rival `T` has `|T| = 2L+2` (window count) and `#C_T = 2`
(relative-position `C`-counts are `2` per position for `S`, hence for `T`),
so `T = A^r C A^{2L-r} C` up to rotation with cyclic `A`-runs
`r, 2L-r` (`S` has runs `L-1, L+1`). Windows with two `C`'s: absent iff the
minimum `C`-distance `min(r,2L-r)+1 >= L`, i.e. `min(r,2L-r) >= L-1`
(`S` has none). All-`A` `L`-windows: `S` has
`max(0,L-1-L+1) + max(0,L+1-L+1) = 2`. For `T` the count is
`max(0,r-L+1) + max(0,2L-r-L+1)`, which equals `2` with
`min(r,2L-r) >= L-1` iff `r in {L-1, L, L+1}` (Block B sweeps all `r`).
`r = L-1, L+1` give runs `{L-1, L+1}`: rotations of `S`. `r = L` gives runs
`{L, L}`: the word `(A^L C)^2 = g^2`, non-primitive, with the same spectrum
(Block B checks the full spectrum identity). Hence the fibre over primitive
words is the rotation set, and over all words it additionally contains
`g^2`. Equal spectrum frequencies give `q_S = q_g` (the read law depends
only on the `L`-window multiset), so every statistic of the reads has
identical law under `S` and `g`. `[]`

Scope: this is an obstruction to **every** read-based certificate for this
bordered candidate under the primitive-only convention — stronger than the
named-kind obstruction the packet asked for, but conditional on that
convention. Under the operative all-words convention (Sec. 1) `S notin
C_506`, and Theorem ARC-WIDTH applies. The predecessor's Remark 3.1 already
recorded the convention dependence of this pair; Theorem OBS-PRIM adds the
exact read-law identity and the lag/width proportionality.

### 2.3 Lag separation at `m = L`; the general lag lemma (part proved, part open)

**Proposition LAG-L (proved here).** For the ARC-FAIL pair of predecessor
Theorem ARC-FAIL (`g = A^{L-1}C`, `P = AC`, `S = A C A^{L-2} C A^{L-1}`,
every `L >= 400`), the single-placement lag-pair statistic
`Xi(Y) = M(C, Y_0) M(C, Y_{L-1})` has mean `0` under `g` and `1/(2L)` under
`S`. All lag counts at lags `s < L-1` are exactly proportional
(`count_S = 2 count_g`); at lag `L-1` the counts are
`count_S(C,C) = 1` vs `count_g(C,C) = 0` (and the three other letter pairs
differ accordingly). Per-read `|Xi| <= (59/56)^2`, `Var <= (59/56)^4 < 5/4`
(Block A/C).

*Proof.* Direct counts (predecessor Sec. 3 plus the lag census; Block C
recomputes all `16(L-1)` lag counts at `L = 400, 401, 1000` and finds the
four discrepancies exactly at `s = L-1`). The gap comes from the two `C`'s
of `S` at cyclic distance `L-1` (the context-start distance), versus one
`C` in `g`. Unbiasedness of the single-placement statistic
(`E_T Xi = freq_T(pair at lag L-1)`) is the standard latent-start average
as in predecessor Sec. 5. `[]`

At the `B = 2L` soundness scale (`Bcap >= 23B = 46L`), the exact gap
`1/(2L)` exceeds twice the tolerance `1/(8 Bcap) <= 1/(368L)`, so a
lag-pair test at the extension tolerance separates this pair with the usual
Bernstein exponent (variance `< 5/4`, centred bound `< 3`). This is a
separation of the displayed family only.

**General lag lemma — OPEN (all-words), FALSE (primitive-only).** The
statement " (a) + (b) + lag proportionality for all `s < L` + `S in C_506`
(all-words) implies `S` a rotation of `g`, for bordered `g_P`" is not proved
here. Under the primitive-only convention it is false by Theorem OBS-PRIM
(all lag frequencies agree, `S` in class, `|S| = 2|g|`). No all-words
counterexample is exhibited here, and no proof is given; Block B/C are
finite evidence for the displayed families only. Failed approach recorded:
brute-force small-binary searches for an all-words lag counterexample were
incomplete (fibre enumeration over `comb(2m, #C)` rivals blew up); they are
not evidence and are not counted.

### 2.4 Why dense width-`L` tests are not yet an `O(nL)` certificate

Theorem ARC-WIDTH reduces bordered soundness to testing (d). Two obstacles
to implementing (d) as stated are recorded honestly (method obstructions,
not impossibility proofs):

1. *Work.* The support of `g` has up to `m <= 6L/5` distinct windows; the
   naive per-read cost of all single-placement dense statistics
   `prod_t M(w_t, Y_t)` is `Theta(mL) = Theta(L^2)`, total `Theta(nL^2)`.
   Fast evaluation is a cross-correlation (the statistic depends only on
   the Hamming match count between `Y` and `w`), i.e. FFT-style
   `Theta(L log L)` per read. No worst-case `O(nL)` evaluation is proved
   here.
2. *Variance.* For a dense window the per-read second moment is exponential
   in `L`: e.g. for `w = A^L` under `g = A^{L-1}C`,
   `E_g[Xi_w^2] = (3307/3136)^{L-1} (59/3136)` (every latent window has
   exactly one `C`), of size `exp(Theta(L))`. Bernstein/Chebyshev
   certificates at tolerance `1/(8 Bcap)` and polynomial `n` therefore do
   not follow by second-moment bounds. (This does not prove the test fails:
   the statistic is typically tiny; it proves the standard certificate
   route does not close. Marked as a method obstruction only.)

Sparse patterns (lag pairs, triples with large span but few letters) avoid
both obstacles (`O(1)` variance, `O(nL)` total for all lags by
single-placement statistics: `16(L-1)` statistics, `O(1)` work each per
read). Whether they suffice in general is exactly the open lag lemma of
Sec. 2.3.

## 3. The `B = L` sector

### 3.1 `VERIFY_ext*` as stated is not `(P-sound)` at `B = L` (refuted here)

Recall `VERIFY_ext*` from predecessor Sec. 5: deterministic steps 0–2
(including anchored-unbordered `g_P` and `span + m < 2L`), marker tolerance
`1/(16 Bcap m)`, extension/width-9 tolerances `1/(8 Bcap)`, gate
`n >= K L^2 u` with `K = 10^6` there; the theorem below is proved for every
gate constant `K >= 1` (the tolerance shape and gate form are what is
refuted, at `B = L` only).

**Theorem B-L-FAIL (proved here).** For every `C0 >= 1` and `K >= 1` there
exist an integer `L >= 10^10`, an integer `u = ceil(sqrt(L)) >= 3`, and
`n1 = K L^2 u >= C0 N*(L,L,2^-u)` such that, for the explicit pair below
(both words length `L`, both in `C_506`; candidate steps 0–2 pass
deterministically),
```
Pr_{q_S}[ VERIFY_ext* accepts (g, P) ] >= 997/1000 > 2^-u.
```
Hence `VERIFY_ext*` is not `(P-sound)` at `B = L` for any `C0` (in
particular not at the `C0 = 10^12` of Theorem MARK*, whose soundness clause
is only for `B > L`).

*The pair.* `S = A^{L-3} C^3` (truth, `h = L`), `g = B A^{L-4} C^3`
(candidate, `m = L`; alphabet letter `B` distinct from `A, C`),
`P = CCC` on offsets `(0,1,2)`. Both words are primitive with distinct
rotations (Block D); being length `L`, each has singleton own-length
`L`-spectrum fibre over all words (the spectrum multiset is the rotation
multiset, and a rival with the same multiset has the true word's first
window among its rotations, hence is a rotation). `S` is not a rotation of
`g` (`#B` differs: `0` vs `1`). The anchored word of `g` at `P` is
`gh = C^3 B A^{L-4}`, which is unbordered: border length `1`: `C != A`;
`2 <= b <= 3`: prefix `C^b`, suffix `A^b`; `4 <= b <= L-4`: prefix has `B`
at position `3`, suffix all `A`; `b = L-3`: suffix starts with `B != C`;
`b = L-2`: suffix `C B ...` vs prefix `C C ...` differ at position `1`;
`b = L-1`: suffix `C C B ...` vs prefix `C C C ...` differ at position `2`
(Block D checks `borders(gh) = []` at `L = 400, 401`). `span(P) = 2`,
`span + m = L+2 < 2L`, `P` occurs once in each word. Exact frequency gaps:
marker `0` (count `1` in both, frequencies `1/L`); extensions: the anchored
contexts are `C^3 B A^{L-4}` (`g`) and `C^3 A^{L-3}` (`S`), differing only
at offset `3`, so every extension frequency gap is `0` or `1/L` (Block D
recomputes all `(x,a)` cyclic counts directly at `L = 400, 401`);
width-9 gaps: aligning the two cyclic words at the `C`-run, they differ in
exactly one letter (`B` vs `A`), so each 9-mer count differs by at most `1`
(Block D), i.e. frequency gap `<= 1/L`.

*Regime choice.* Fix `C0, K`. Choose an integer
`L >= max(10^10, ceil(45000 C0 / K), 1024 K)` and `u = ceil(sqrt(L))`
(so `sqrt(L) <= u`, and `ln L <= 2 sqrt(L) <= 2u` by `ln x <= x-1` at
`x = sqrt(L)`; also `t = u` at `delta = 2^-u`). By (I-X5(34)),
`N*(L,L,2^-u) <= 15000 L (u + ln L) <= 45000 L u <= K L^2 u = n1`
(the last inequality is `L >= 45000 C0/K` after multiplying by `C0`).
The gate passes with equality. `Bcap` (maximal with `64 b^4 u <= n1 L`)
satisfies `Bcap >= 1` and
```
Bcap^4 <= n1 L/(64u) = K L^3/64,   Bcap <= L/16   (since L >= 1024K),   (3.1)
```
hence the extension/width-9 tolerance `1/(8 Bcap) >= 2/L` is at least twice
every exact gap (`<= 1/L`); the marker tolerance is `1/(16 Bcap L)`.

*Marker variance under `S` (sharp bound for this pair).* Let `q = L-2`
(placements `j = 0..q-1`), latent start `X`, `W_j` the placement term.
The latent window is a rotation of `S`, whose `C` positions are, linearly,
either `{p, p+1, p+2}`, `{0,1,L-1}` or `{0,L-2,L-1}`. At most one placement
has conditional mean `1` (a `CCC` run of length exactly `3`), so
`Occ_X := #{j : E[W_j|X] = 1} in {0,1}` and
`E[Occ_X] = q/L` (each of the `q` placements of the unique cyclic `CCC`
occurrence over the `L` starts). All conditional covariances vanish:
disjoint supports (`|j-j'| >= 3`) are independent with a zero factor;
distance `1` needs latent `C` at both single positions `j, j+3` (distance
`3`), which no rotation type above has for `L >= 400`; distance `2` needs
four distinct single positions all `C`, impossible with three `C`'s.
`Var(W_j|X) <= prod e2`: placements meeting a `C` number at most `9`
(each of the three `C` positions lies in at most `3` placements), each with
`Var <= (3307/3136)^3 < 6/5`; the rest have
`Var = (59/3136)^3 =: v0 < 1/150000` (Block A). Therefore, with `q >= L/2`,
```
Var_S(Z_P) <= (54/5)/q^2 + v0/q + 1/(Lq)
           <= 2v0/L + 45.2/L^2 <= 1/(50000 L)   (L >= 10^7).   (3.2)
```
Chebyshev at tolerance `1/(16 Bcap L)`, with (3.1) (so
`Bcap^2 <= sqrt(K) L^{3/2}/8`) and `n1 = K L^2 u >= K L^{5/2}`:
```
Pr[marker fails] <= Var/(n1 tol^2) = 256 Bcap^2 L/(50000 n1)
                 <= 0.00064/sqrt(K) <= 1/1000.
```

*Extension and width-9 acceptance.* Acceptance of each such statistic
follows if its empirical deviation from the `S`-mean is at most
`tolerance - gap >= tolerance/2` (triangle inequality; gaps `<= 1/L <=
tolerance/2`). Bernstein (I-BERN) with the imported per-read bounds
(`Var <= 2` extensions, `<= 4` width-9; centred bound `< 3`; denominators
`<= 5` and `<= 9` since `tolerance/2 <= 1/16`; Block E):
exponents at least `n1/(256 Bcap^2 * 5) >= sqrt(K) L/160 >= L/160`
(extensions, `<= 4L` statistics) and `>= sqrt(K) L/288 >= L/288`
(width-9, `4^9` statistics). Using `e^{-x} <= 6/x^3` (`x > 0`) the union
bounds are `<= 48*160^3/L^2 <= 1/1000` and
`<= 524288*6*288^3/L^3 <= 1/1000` at `L >= 10^10` (Block E, exact fractions
at the displayed instance `L = 10^12, u = 10^6, K = 10^6`; the general-`K`
scaling is the algebra above). Summing the three families,
`Pr[accept] >= 1 - 3/1000 >= 997/1000 > 2^-u`. `[]`

Remark: the failure mechanism is the loose `Bcap`-scaled tolerance at the
`B = L` sample scale (`Bcap ~ L^{3/4}` at the gate, so tolerance `1/Bcap`
dwarfs the `1/L` exact gaps) combined with concentration at
`n1 = K L^2 u`. It does not contradict Theorem MARK* (`B > L` only), and it
does not show `B = L` soundness is impossible — Sec. 3.2 repairs it by
strengthening the gate. Other branches (`CHI_u` for the disjoint `h = L`
word family) are unaffected.

### 3.2 The repaired gate: `(P-sound)` at `B = L` (proved here)

**Definition (`VERIFY_ext**`).** As `VERIFY_ext*` (predecessor Sec. 5) with
the single change: step 0 gate `n >= G L^3 u` with `G = 10^8` (in place of
`10^6 L^2 u`). All tolerances, deterministic checks and statistics are
unchanged; work is unchanged (`O(nL)`, gate check `O(1)`).

**Theorem MARK\*\*.** Let `L >= 400`, `u >= 3`. The branch `B_MARK**`
(run (I-MARK) at `t = u+1`, output `(g, P_sel)`, apply `VERIFY_ext**`)
satisfies:

- *(P-complete)* on `H_mark*` with `N_q = C1 L^3 (u+1) <= c_q N*`,
  `c_q = 1.05*10^15`, worst-case `O(nL)` work (the gate passes at `N_q`
  since `G = 10^8 <= C1 = 10^10` and `u <= u+1`; the rest of the
  predecessor completeness proof is verbatim).
- *(P-sound)* at `C0 = 10^12` for **every** sector `B >= L` (including
  `B = L`): for every truth `S in C_506` with `|S| <= B`, every
  `n >= C0 N*(B,L,2^-u)`, and every candidate passing steps 0–2,
  `Pr[accept and g not a rotation of S] <= 2^-u`. Length-blind
  (neither `h` nor `B` is used), uniformly in `B >= L`, `u >= 3`.

*Proof.* `B > L`: the predecessor soundness proof verbatim (stronger gate
only rejects more; completeness unaffected as above).
`B = L`: if the gate fails, acceptance is `0`. Assume `n >= G L^3 u`.
The predecessor proof uses the sample lower bound only through
`n >= (C0 c_B) B^4 u/L` with `C0 c_B = 10^12/52500`; at `B = L` the gate
gives `n >= G L^3 u = G B^4 u/L` directly, and
`G = 10^8 >= 10^12/52500`, `sqrt(G) = 10^4 >= 4363`
(`4363^2 = 19,035,769 <= G`; Block F). Hence every coefficient in the
predecessor soundness bookkeeping (`Bcap >= 23B`: needs
`n >= 64*23^4 L^3 u = 17,909,824 L^3 u <= G L^3 u`; extension exponent
`sqrt(nu/L)/40 >= 250 L u`; width-9 exponent `>= 138 L u`; marker case
coefficients, e.g. `f <= 2/L` coefficient
`G*(25/36)/(4*(883+160/400)) >= 19652 >= 10`, Block F) holds verbatim
with `G` in place of `C0 c_B`, and Theorem ARC-UNB applies exactly as
there (steps 1–2 unchanged). The failure allocation
`<= 2^{-(u+1)} <= 2^-u` follows. `[]`

Scope: Theorem MARK** is on the same candidate part as MARK* (anchored-
unbordered, feasible span) and the same home class `H_mark*`. It closes
remainder item 3 of predecessor Sec. 6 **for the repaired gate only**;
Theorem B-L-FAIL shows the original gate cannot be kept.

## 4. Infeasible spans: exact remainder (open)

When `span(P) + m >= 2L`, some extension pattern `Q_{x,a}` has no linear
representative of span `< L` (predecessor Sec. 6, item 2), so step 4 of
`VERIFY_ext*`/`VERIFY_ext**` has no single-read placement statistic for it:
a pattern of span `>= L` does not fit in a length-`L` read at any placement.
All information in the reads is through `q_S`, which depends only on the
`L`-spectrum of `S`; `count_S(Q_{x,a})` is a function of `S`, hence (under
the singleton fibre) of the spectrum in principle, but no `O(nL)` estimator
with a proved Bernstein-scale guarantee is given here, and reads are
independent (no cross-read chaining information exists beyond the marginal
law `q_S`). **Status: OPEN.** No claim is made; the feasible-span check in
steps 0–2 remains a candidate restriction.

## 5. Exact remainder and scope

At `L >= 400` the remaining open set for a complete marker-branch
certificate is exactly:

1. **Bordered anchored candidates in general** (all-words convention):
   Theorem ARC-WIDTH gives the deterministic core conditional on (d);
   Proposition LAG-L separates the `m = L` family by lag pairs; the general
   lag lemma (Sec. 2.3) and an `O(nL)` polynomial-scale implementation of
   (d) (Sec. 2.4) are open. Under the primitive-only convention the
   `m = L+1` candidate is impossible for any read statistic
   (Theorem OBS-PRIM) and must be handled by deterministic rejection /
   arm selection, not by statistics.
2. **Infeasible-span candidates** (`span + m >= 2L`): open (Sec. 4).
3. **`B = L` sector**: the **`(P-sound)` half** is closed for the repaired
   gate on the anchored-unbordered feasible part (Theorem MARK**); **refuted
   for the original gate** (Theorem B-L-FAIL). `(P-complete)` at `B = L` is
   not claimed: with `c_q = 1.05*10^15` and `N_q = C1 L^3 (u+1)`, `N_q`
   exceeds `c_q N*(L,L,2^-u)` by `(I-X5(34))`'s lower bound.

   *(Audit repair R-B1: the original wording said the sector was "closed"
   without restricting to the soundness half.)*
4. **`L < 400`**: untouched (SHORT tag territory in the gap map).
5. **Completeness remainder**: truths in `MARKext` where the decoder's
   selected arm is bordered or infeasible-span although another count-1
   pattern might qualify (`H_mark*` requires every count-1 pattern to
   qualify). Unchanged.

**O3 stays OPEN.** Nothing in this note upgrades a gap-map leaf; milestone 2
is not complete.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o3_border.py` (11,466 exact checks):

- **A (40):** `K*M = I`; `e2` values `3307/3136`, `59/3136`; bounds
  `(59/56)^3 < 6/5`, `(59/56)^4 < 5/4`, `(59/56)^6 < 36/25`,
  `(59/56)^8 < 2`, `(59/56)^18 < 4`, `(3307/3136)^3 < 6/5`,
  `(59/3136)^3 < 1/150000`.
- **B (7,255):** Theorem OBS-PRIM instances at `L = 400, 401`: primitivity,
  anchored border `[1]`, (a)/(b) proportionality for all `(x,a)`, width-9
  and width-`L` proportionality, lag proportionality for all `s < L`, the
  full rival run sweep `r = 0..2L` (spectrum match iff
  `r in {L-1, L, L+1}`), and `g^2` spectrum identity/non-primitivity.
- **C (21):** Proposition LAG-L at `L = 400, 401, 1000`: all lag counts
  (discrepancies exactly the four pairs at `s = L-1`), border `[1]`, rival
  run sweep (spectrum match iff `r in {L-2, L}`).
- **D (3,266):** Theorem B-L-FAIL pair combinatorics at `L = 400, 401`:
  primitivity, `gh` unbordered, count-1 `CCC`, extension gaps (`<= 1`,
  attained only at `x = 3`), width-9 count gaps `<= 1`, letter counts,
  span conditions, rotation-fibre identities.
- **E (16):** regime arithmetic: `K/64 = 15625` at `K = 10^6`; threshold
  `L >= 1024K` for `Bcap <= L/16`; displayed instance
  `L = 10^12, u = 10^6`: `n1 >= C0*45000*L*u` at `C0 = 10^12`, marker
  Chebyshev bound `<= 1/1000`, variance-coefficient endpoint at `L = 10^7`,
  extension/width union bounds `<= 1/1000`, Bernstein denominators `5`/`9`.
- **F (9):** repaired-gate coefficients: `4363^2 <= 10^8`,
  `64*23^4 <= 10^8`, `10^12/52500 <= 10^8`, marker coefficients `>= 10`,
  extension/width exponent coefficients `250`, `>= 60`, `G <= C1`.
- **G (859):** integer-forcing grids for Theorem ARC-WIDTH steps
  (`h = cm` from (a); `count_S(w) = c*count_g(w)` from (d)).

## 7. Ledger

**Question.** Packet #506/O3 (gap-map leaf O3, hard repeat band): (a) for
bordered anchored candidates, find an `O(nL)` length-blind statistic
detecting uncovered arcs and prove `(P-sound)`, or prove a matching
obstruction for a named kind; (b) the `B = L` sector: prove `(P-sound)` of
the marker branch at `B = L` (`h = L`) or give an exact counterexample;
(c) if time remains, infeasible-span chaining. Exactly `eps = 1/20`; exact
arithmetic; constants explicit and uniform in `L >= 400` (resp. the stated
counterexample ranges), `B >= L`, `0 < delta <= 1/8`; estimator knowing
neither `h` nor `B`. O3 stays OPEN unless fully proved.

**Result.** (a) **Proved on an explicitly defined part, with exact
obstruction conditional on convention.** Theorem ARC-WIDTH: (a)+(d) force
rotation for every anchored candidate under the operative all-words fibre
convention. Theorem OBS-PRIM: under the primitive-only convention the
`m = L+1` bordered candidate has `q_S = q_g`, so no read statistic can be
complete-and-sound for it. Proposition LAG-L: lag-`L-1` pairs separate the
`m = L` ARC-FAIL family. The general all-words lag lemma and an `O(nL)`
polynomial-scale implementation of (d) remain **open** (Sec. 2.4 records
the work/variance method obstructions, not impossibility). (b)
**Refuted as stated, repaired and proved.** Theorem B-L-FAIL: `VERIFY_ext*`
(gate `K L^2 u`) accepts a wrong length-`L` candidate with probability
`>= 997/1000` at `n1 = K L^2 u >= C0 N*(L,L,2^-u)` for every `C0, K`
(explicit pair in Sec. 3.1). Theorem MARK**: strengthening the gate to
`10^8 L^3 u` gives `(P-complete)` on `H_mark*` and `(P-sound)` at
`C0 = 10^12` for all `B >= L` including `B = L`, on the
anchored-unbordered feasible-span part. (c) Infeasible spans remain open
(Sec. 4). **O3 stays OPEN; no leaf upgrades; milestone 2 not complete.**

**Epistemic class.** Analytical proofs (Theorems ARC-WIDTH, OBS-PRIM,
B-L-FAIL, MARK**; Proposition LAG-L) importing audited (I-MARK) Theorem 5.1,
(I-MARK*) Theorem MARK* (with R-ARC-1), (I-X5(2)), (I-X5(34)) at stated
scope, plus standard Bernstein/Chebyshev; exact finite computations
(verifier Blocks A–G; Block B/C run sweeps fully cover the two-`C` rival
families by the analytic `#C` reduction; Block D covers the displayed
`L = 400, 401` word identities whose algebra is `L`-independent). The
general lag lemma under the all-words convention is labelled **open**;
Sec. 2.4 items are **method obstructions only**. Unaudited (this note
awaits independent audit). No Lean, no general lower bound.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition P/V;
operative all-words fibre convention (composition3 Sec. 1.1) except where
primitive-only is named explicitly; (I-X5(34)) `B = L` sandwich for the
`N*` upper bound in Theorem B-L-FAIL.

**Evidence.** Secs. 2–5; `verify_506_x10_o3_border.py` (11,466 checks);
imported notes/audits cited at section level.

**Failed approaches.** Dense width-`L` single-placement tests as an
`O(nL)` certificate: naive work `Theta(nL^2)` and exponential second
moments (Sec. 2.4); not counted as a proof or an impossibility.
General lag lemma under primitive-only fibre: false (Theorem OBS-PRIM
pair). `VERIFY_ext*` gate `K L^2 u` at `B = L`: false for every `K`
(Theorem B-L-FAIL) — the gate must scale as `L^3 u`. Small-binary brute
force for an all-words lag counterexample: incomplete (rival enumeration
blow-up), recorded in Sec. 2.3, not evidence.

**Recommended next packet.** (i) Audit this note. (ii) All-words bordered
lag lemma: prove lag proportionality (all `s < L`) + (a)(b) + singleton
fibre forces `c = 1`, or exhibit an all-words counterexample family;
equivalently find sparse-pattern statistics whose exact hypotheses imply
(d). (iii) Completeness remainder: select an unbordered feasible arm when
one exists (data-dependent selection analysis beyond `H_mark*`).
(iv) Infeasible-span handling via spectrum-level functionals with proved
`O(nL)` estimators, or a proof that the feasible-span restriction is
without loss for the decoder's selected arm.

**Branch and commit.** `research/506-s50-o3border-20261215`, based on
`origin/optimal-noisy` (`70728e53`); this note and its verifier are
committed on that branch (signed commits; `Co-authored-by` per AGENTS.md).
