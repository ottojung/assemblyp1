# Independent audit of the O3-border note: bordered candidates (width lemma, primitive-only obstruction, lag separation) and the `B = L` sector (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O3)

Status: **independent audit research note, PASS / PASS with repairs / FAIL per
item; repairs R-B1 and R-B2 recorded in Section 6 (R-B1 applied to
[x10-o3-border-506.md](x10-o3-border-506.md) Section 5, R-B2 appended as a
dated correction to [x10-o3-reg-506.md](x10-o3-reg-506.md) Section 5 without
rewriting it); no closure is claimed, no general lower bound is proved, and O3
stays OPEN.**

Session 50, 2026-12-15, branch `research/506-s50-o3borderaudit-20261215`, based
on `origin/research/506-s50-o3border-20261215` (tip `084f0f68`) with
`origin/optimal-noisy` merged in first. The audited packet is
[x10-o3-border-506.md](x10-o3-border-506.md) and its exact verifier
[verify_506_x10_o3_border.py](verify_506_x10_o3_border.py) (11,466 checks;
rerun here: all pass, about 6 s). **I wrote none of it.** Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. The scope is the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2) as read through the O3 leaf of
[m2-gap-map-506.md](m2-gap-map-506.md) and
[m2-plan-506.md](m2-plan-506.md) Section 3.4.

Independent exact checker written for this audit:
[verify_506_x10_o3_border_audit.py](verify_506_x10_o3_border_audit.py)
(written from scratch; standard library and `fractions.Fraction` only; no
randomness; no floating point in any decision; 54,272 checks, about 12 s
single-process). It does not import, copy or run the packet's verifier.

Labels: **proved** (an argument in this audit), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a named merged note with an independent audit, at its scope),
**standard** (a named external theorem), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | ARC-WIDTH, OBS-PRIM, LAG-L: definitions, conventions, proofs; exact recomputation of the OBS-PRIM pair and the LAG-L gap | **PASS**: the three statements are correctly stated and proved. ARC-WIDTH is a deterministic lemma ((a)+(d) force `h = c m` and then `c = 1`); OBS-PRIM is exact and correctly conditional on the primitive-only fibre convention (which is *not* the operative all-words reading of `C_506`); LAG-L's pair counts and the gap `1/(2L)` vs `0` recompute exactly. The general all-words lag lemma is correctly left open, and the brute-force search is correctly recorded as incomplete |
| 2 | B-L-FAIL: exact recomputation of the counterexample (membership, acceptance bound, scale for every `C0, K`); merged-record check for a `(P-sound)` claim at `B = L` | **PASS with repair** R-B2: the theorem is exact. `g, S in C_506` (both length `L`, primitive, distinct rotations), `P = CCC` count 1 in both, `gh = C^3 B A^{L-4}` unbordered, extension/width-9 gaps `<= 1/L`, marker gap `0`, `Bcap <= L/16`, tolerance `>= 2/L`, `Pr[accept] >= 997/1000` at `n1 = K L^2 u >= C0 N*(L,L,2^-u)` for every `C0, K`. **The merged record contains one false claim**: [x10-o3-reg-506.md](x10-o3-reg-506.md) Section 5 says that at `B = L` "for larger `n` the same Bernstein bounds apply"; with the `K L^2 u` gate they do not imply soundness, and B-L-FAIL refutes it. The O3-reg paragraph of the gap map relies on that reading ("missing combinatorial core is the Arc Lemma"). Both are marked in Section 3.2; R-B2 appends a dated correction to the reg note |
| 3 | MARK**: gate `10^8 L^3 u`, `(P-complete)` on `H_mark*`, `(P-sound)` at `C0 = 10^12` for every truth and every `B >= L` including `B = L`, worst-case `O(nL)`, length blindness, constants in the selector budget | **PASS with repair** R-B1: the soundness extension to `B = L` is correct (`n >= G L^3 u` gives `Bcap >= 23B`, `sqrt(G) = 10^4 >= 4363`, extension coefficient `250 >= 109`, width-9 `10000/72 >= 60`, marker coefficient `19652 >= 10`; if the gate fails acceptance is `0`). `c_q = 1.05*10^15` and `C0 = 10^12` are unchanged, `G <= C1`, so it fits the selector budget. But Section 5 item 3 calls the `B = L` sector "closed"; only the `(P-sound)` half is proved, and `(P-complete)` at `B = L` is not claimed (the gate is far above `c_q N*(L,L)`). R-B1 repairs the wording |
| 4 | Scope: O3 OPEN, open parts stated exactly, method obstructions not impossibility, nothing upgraded | **PASS**: the note states O3 stays OPEN, no leaf upgrade, no milestone completion; the open parts (general lag lemma, `O(nL)` implementation of (d), infeasible spans, `L < 400`, completeness remainder, `B = L` completeness) are exact; Section 2.4's work/variance obstacles are explicitly labelled method obstructions; no leaf status changes |

AUDIT-STATUS: <<item 1 **PASS** (ARC-WIDTH, OBS-PRIM and LAG-L re-derived; OBS-PRIM's `q_S = q_g` is exact under the primitive-only convention, which is not the operative all-words convention; the LAG-L gap `1/(2L)` vs `0` recomputed); item 2 **PASS with repair** R-B2 (B-L-FAIL exact: the pair is in `C_506`, the wrong-acceptance probability is `>= 997/1000` at `n1 = K L^2 u >= C0 N*(L,L,2^-u)` for every `C0, K`; the merged sentence in [x10-o3-reg-506.md](x10-o3-reg-506.md) Section 5 claiming the same Bernstein bounds at `B = L` is false and is marked by a dated correction); item 3 **PASS with repair** R-B1 (MARK** soundness at `B = L` re-derived with gate `10^8 L^3 u`; the "B = L sector closed" wording is repaired to the soundness half; the constants fit the selector budget); item 4 **PASS** (O3 stays OPEN, open parts exact, method obstructions labelled, nothing upgraded)>>

## 1. Sources, imports, scope and the fibre convention

Read at the cited sources, not from the packet's prose.

- **The O3 leaf** E16 of [m2-gap-map-506.md](m2-gap-map-506.md): `X9'` on
  `R1 = {L < h < 6L/5}` is OPEN; only `(P-complete)` on `W_R1` (E17) is
  proved. [m2-plan-506.md](m2-plan-506.md) Section 3.4 asks for a fixed
  `O(nL)` branch with both halves on `R1reg \ W_R1` at `C N*`, uniformly in
  `B >= L`, and names the marker route and the disjoint `h = L` class-sum
  route. The packet stays inside this scope.
- **The predecessor** [x10-o3-arc-506.md](x10-o3-arc-506.md) and its audit
  [x10-o3-arc-review-506.md](x10-o3-arc-review-506.md): Theorem MARK* is
  `(P-sound)` at `C0 = 10^12` only for `B > L`; remainder item 3 is the
  `B = L` sector, explicitly open. The audit records R-ARC-1 (the
  completeness marker exponent `43u` is false, `2.45u` is correct) and
  R-ARC-2 (the merged remark "unbordered `g`" means anchored-unbordered
  `g_P`).
- **The O3-reg pair** [x10-o3-reg-506.md](x10-o3-reg-506.md) and
  [x10-o3-reg-review-506.md](x10-o3-reg-review-506.md): the `(SOUND_MARK)`
  statement and the Arc Lemma are in Section 5 of the note. The note's
  sentence "at `B = L` the gate abstains when `n < K L^2 u`, and for larger
  `n` the same Bernstein bounds apply" is the merged claim examined in
  Section 3.2 below.
- **`(I-MARK)`** (Theorem 5.1 of [regime-r1-cover-506.md](regime-r1-cover-506.md),
  audited): if `5h < 6L` and a labelled pattern on `r <= 3` offsets
  `0 = d_1 < ... < d_r <= floor(19L/20)` occurs exactly once cyclically, a
  deterministic length-blind estimator of worst-case `O(nL)` work returns
  `S` up to rotation with probability `>= 1 - 2^-t` for `t >= 3` at
  `n >= C1 L^3 t`, `C1 = 10^10`. The packet restates it faithfully.
- **`(I-X5(2))`**: `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L`,
  `c_B = 1/52500` ([composition3-promise-506.md](composition3-promise-506.md)
  Section X5, item 2, PROVED audited).
- **`(I-X5(34))`**: `10^{-8} L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`
  for `L >= 2` (Section X5, items 3-4, PROVED audited; item 4 is
  `N*(B,L,delta) >= c_= L(t+ln L)` with `c_= = 10^{-8}` for every `B >= L`).
  At `delta = 2^-u`, `t = u`.

**Which fibre convention is operative.** [composition3-promise-506.md](composition3-promise-506.md)
Section 1.1 defines `C_506` as the primitive circular words whose own-length
`L`-spectrum fibre is a singleton, "the multiset of the `h` length-`L` windows
determines `S` up to rotation". The rivals quantified over there are arbitrary
circular words; the primitive-only restriction is an extra convention used by
some notes. The packet uses the all-words convention in ARC-WIDTH and states
OBS-PRIM under the primitive-only one, with an explicit scope paragraph
(Section 2.2 of the note). That is the correct split: the algorithm never
tests the fibre of the truth, and the soundness analysis quantifies over the
truth class as defined in Section 1.1. No convention drift found.

## 2. Item 1: ARC-WIDTH, OBS-PRIM, LAG-L

### 2.1 Theorem ARC-WIDTH (all-words convention)

**Statement.** `g` circular, `m = |g| in [L, 6L/5)`, `P` a count-1 pattern of
`g` (any `r`, any span), `S in C_506` (all-words fibre) with `h = |S| <= Bcap`
satisfying (a) and (d). Then `h = m` and `S` is a rotation of `g`.

**Re-derived proof.** (a) times `h m` gives `|count_S(P) m - h| <= h/(8 Bcap) <= 1/8`;
integrality gives `h = c m` with `c = count_S(P)`, and `c = h/m > 0` (since
`h >= L` and `m < 6L/5`), so `c >= 1`. (d) times `h` gives
`|count_S(w) - c count_g(w)| <= 1/4` on the support of `g`, so
`count_S(w) = c count_g(w)`. Summing over the support (where
`sum_w count_g(w) = m`) gives `sum_w count_S(w) = c m = h`, so every `L`-window
of `S` lies in the support and the `L`-spectrum of `S` equals that of `g^c`.
If `c >= 2`, `g^c` is a proper power with the same spectrum as `S`, so the
singleton fibre makes it a rotation of `S`, contradicting primitivity of `S`.
Hence `c = 1`, `h = m`, and the spectrum of `g` equals that of `S`; the
singleton fibre gives `g` a rotation of `S`, i.e. `S` a rotation of `g`.
`[]`

The proof is correct. The final parenthetical of the note ("the multiset being
equal at `h = m` means the rotation multisets agree") is a shorthand: the
rigorous step is the fibre property just used, not a general claim that equal
window multisets at equal length force rotation (that is false for words with
`L`-mer branching; e.g. two Eulerian circuits of the same de Bruijn multigraph
can differ). The conclusion is nevertheless correct because `S` is in
`C_506`. Remark only; no repair needed.

**Convention.** The proof uses the all-words singleton fibre at both `c >= 2`
and `c = 1`. Under the primitive-only convention, the `c >= 2` step fails
exactly because `g^c` may be non-primitive; OBS-PRIM is that failure.

### 2.2 Theorem OBS-PRIM (primitive-only convention)

**Statement.** For every `L >= 400`, with
`g = A^L C` (`m = L+1`), `P = AC`, `S = A C A^{L-1} C A^L` (`|S| = 2L+2`):
`g_P = A C A^{L-1}` is bordered (border `1` only); (a), (b), (c) hold with
difference exactly `0`; every lag-pair frequency (`s < L`) and every width-`L`
frequency of `S` equals that of `g`; both words are primitive; `S` has
singleton fibre among primitive rivals but not among all words (`g^2` has the
same spectrum); hence `q_S = q_g`.

**Exact recomputation** (all values verified for `L = 400, 401` in
[verify_506_x10_o3_border_audit.py](verify_506_x10_o3_border_audit.py)
Block C; the identities are `L`-independent):

- Lengths `m = L+1`, `h = 2L+2 = 2m`; both words primitive; `g_P` borders
  exactly `[1]`.
- `count_g(P) = 1`, `count_S(P) = 2`; (a) is `2/(2m) = 1/m`.
- For every `x in Z_m` and `a in Sigma`, `count_S(Q_{x,a}) = 2 count_g(Q_{x,a})`
  (both `P`-contexts in `S` spell `g_P`), so (b) has difference `0`.
- For every `s in [0, L)` and every letter pair, `count_S = 2 count_g`
  (each of the two `C`'s has the other at cyclic distance `L` or `L+2`, both
  `> s`).
- For every `9`-mer and every `L`-mer `w`, `count_S(w) = 2 count_g(w)`; hence
  the width-9 and width-`L` frequencies agree.
- Fibre: a rival `T` has `|T| = 2L+2` and `#C_T = 2`, so
  `T = A^r C A^{2L-r} C` up to rotation (runs `r, 2L-r`). No two-`C` window
  requires `min(r,2L-r) >= L-1`; the all-`A` window count is
  `max(0,r-L+1) + max(0,2L-r-L+1)`, which equals `2` exactly for
  `r in {L-1, L, L+1}`. `r = L±1` are rotations of `S`; `r = L` is
  `g^2 = (A^L C)^2`, non-primitive, with the identical spectrum.
- `q_S = q_g`: the read law depends only on the normalized `L`-window
  multiset, and the multisets are proportional by `2` with `h = 2m`. I also
  checked this directly at the analogue `L0 = 4, 5` by enumerating all `4^L0`
  reads and comparing the exact `q` values as `Fraction`s: equal.

**Conclusion.** The pair is exact. Under the primitive-only convention `S` is
a legal truth and `g` is not a rotation of it, while the read laws coincide;
so no read-based rule that is complete for `g` is sound for the candidate
`(g,P)`. This is an obstruction to a *class of rules*, conditional on a
convention that is not the operative one; under the all-words convention `S`
is excluded by the rival `g^2` and ARC-WIDTH applies. The note says exactly
this. PASS.

### 2.3 Proposition LAG-L

**Statement.** For the ARC-FAIL pair (`g = A^{L-1}C`, `P = AC`,
`S = A C A^{L-2} C A^{L-1}`), the single-placement statistic
`Xi(Y) = M(C,Y_0) M(C,Y_{L-1})` has mean `0` under `g` and `1/(2L)` under `S`.

**Exact recomputation** (Block D at `L = 400, 401, 1000`).

- `E_T Xi = count_T(C,C at lag L-1)/|T|` by `sum_y K(s,y) M(a,y) = [s=a]`
  (the latent start is uniform). For `g`: `count_g(C,C) = 0`, mean `0`. For
  `S`: `count_S(C,C) = 1` (the two `C`'s are at cyclic distance `L-1`), mean
  `1/(2L)`.
- Every lag count at `s < L-1` is exactly proportional (`count_S = 2 count_g`),
  for all 16 letter pairs.
- At `s = L-1` the four pairs are `(C,C): 1 vs 0`, `(C,A): 1 vs 1`,
  `(A,C): 1 vs 1`, `(A,A): 2L-3 vs 2L-4`; the last three differ from the
  doubled `g`-counts by `1`.
- Per-read `|Xi| <= (59/56)^2` and `Var <= E[Xi^2] <= (59/56)^4 < 5/4`.
- At the `B = 2L` scale (`Bcap >= 23B = 46L`) the tolerance is
  `1/(8 Bcap) <= 1/(368L)`, twice it is `<= 1/(184L)`, and the gap `1/(2L)`
  is larger.

The proposition is correct. It is a separation of the displayed family only,
not a general bordered-candidate certificate; the note says so.

### 2.4 The general lag lemma

The note states the all-words statement exactly ("(a)+(b)+lag
proportionality for all `s < L` + `S in C_506` implies `S` a rotation of
`g`"), proves it false under primitive-only (OBS-PRIM), and leaves the
all-words case OPEN with no claimed proof and no claimed counterexample. The
recorded brute-force search is correctly labelled incomplete and not
evidence. The `O(nL)` implementation of (d) is likewise OPEN, with the work
and variance obstacles labelled method obstructions (Section 2.4 of the note
says "not impossibility proofs"). Correct.

## 3. Item 2: Theorem B-L-FAIL and the merged record

### 3.1 The counterexample, recomputed

**The pair.** `S = A^{L-3} C^3` (truth, `h = L`), `g = B A^{L-4} C^3`
(candidate, `m = L`), `P = CCC` on offsets `(0,1,2)`, `B = L`.

- *Membership.* Both words have length `L`; `g` has one `B` and `S` has three
  `C`'s so both are primitive; their rotation sets are distinct (`#B` is
  `1` vs `0`). For any word of length `L`, the `L`-window multiset is its
  rotation multiset, and a rival `T` with the same multiset has `|T| = L`
  and its own window `T` in the multiset, hence is a rotation: the fibre is
  the rotation set under either convention. Verified directly (Block E).
- *Deterministic steps 0-2.* `m = L`, `5m = 5L < 6L`, `g` primitive, `P` has
  `r = 3`, offsets `0,1,2 <= floor(19L/20)`, and `P` occurs once cyclically
  in each word. The anchored word is `gh = C^3 B A^{L-4}`, unbordered
  (case check in the note; checked at `L = 400, 401`), and
  `span(P) + m = L + 2 < 2L`.
- *Exact frequency gaps.* Marker: `count = 1` in both, frequencies `1/L`,
  gap `0`. Extensions: the `S` contexts are `C^3 A^{L-3}` and the `g`
  contexts `C^3 B A^{L-4}`, so the count gap is `1` at `x = 3` (`B` vs `A`)
  and `0` elsewhere; frequency gap `<= 1/L`. Width-9: the words differ in one
  letter, so every 9-mer count differs by at most `1`; frequency gap
  `<= 1/L`.
- *Regime.* For `C0 >= 1`, `K >= 1` take
  `L >= max(10^10, ceil(45000 C0/K), 1024 K)` and `u = ceil(sqrt L) >= 3`.
  Then `N*(L,L,2^-u) <= 15000 L(u + ln L) <= 45000 L u` (using
  `ln L <= 2 sqrt L <= 2u`, standard), hence
  `n1 = K L^2 u >= C0 * 45000 L u >= C0 N*(L,L,2^-u)` because
  `K L >= 45000 C0`. Also `Bcap^4 <= n1 L/(64u) = K L^3/64 <= (L/16)^4`
  because `L >= 1024 K`, so `Bcap <= L/16` and the extension/width-9
  tolerance `1/(8 Bcap) >= 2/L` is at least twice every gap.
- *Marker variance and Chebyshev.* Under `S`, `q = L-2` placements, at most
  one placement per latent start has conditional mean `1`, and
  `E[Occ_X] = q/L`; all conditional covariances vanish for this word
  (distance `1` would need two `C`'s at distance `3`, distance `2` four `C`
  positions, neither exists for `L >= 400`). With `v0 = (59/3136)^3`:
  `Var_S(Z_P) <= (54/5)/q^2 + v0/q + 1/(Lq) <= 2 v0/L + 45.2/L^2 <= 1/(50000 L)`
  for `L >= 10^7`. Chebyshev at `tol = 1/(16 Bcap L)` gives
  `Pr[marker fails] <= 256 Bcap^2 L/(50000 n1) <= 0.00064/sqrt K <= 1/1000`
  (using `Bcap^2 <= sqrt K L^{3/2}/8` and `n1 >= K L^{5/2}`).
- *Extensions and width-9.* Bernstein with `Var <= 2`, `M < 3`,
  denominator `<= 5` (`t >= 1/L`, `t <= 1/16`): exponent
  `>= n1/(256 Bcap^2 * 5) >= sqrt K L/160 >= L/160`; union over `4L`
  statistics gives `<= 48*160^3/L^2 <= 1/1000`. Width-9 (`Var <= 4`,
  denominator `<= 9`): exponent `>= sqrt K L/288 >= L/288`; union over
  `4^9` gives `<= 524288*6*288^3/L^3 <= 1/1000`.
- *Conclusion.* `Pr[accept] >= 1 - 3/1000 = 997/1000 > 2^-u`. Since `g` is
  not a rotation of `S`, this is a wrong acceptance. It holds at every `n1`
  constructed, with `n1 >= C0 N*`, so `(P-sound)` fails at `B = L` for every
  `C0` and every gate constant `K`.

My verifier recomputes the pair at `L = 400, 401` exactly and checks the
rational inequalities on a grid of `(C0, K) in {1, 10^6, 10^12}^2` and at the
displayed instance `(K, L, u) = (10^6, 10^12, 10^6)` with the exact integer
`Bcap`. All pass. The theorem is correct.

### 3.2 The merged record: a false claim at `B = L`

The question is whether the record already merged into `origin/optimal-noisy`
claims `VERIFY_ext*` `(P-sound)` at `B = L` or relies on it. It does, in two
places, both about the `K L^2 u` gate:

1. **[x10-o3-reg-506.md](x10-o3-reg-506.md) Section 5**, lines 392-395
   (merged; the note is in `optimal-noisy`):

   > "The statistical half of (SOUND_MARK) is routine at the `B > L` scale
   > (`n >= C0 c_B B^4 u/L` makes Bernstein errors at tolerances `~1/Bcap`
   > exponentially small in `u` with `C0` large; at `B = L` the gate abstains
   > when `n < K L^2 u`, and for larger `n` the same Bernstein bounds apply)."

   The Bernstein concentration statement is true, but the implied soundness
   is **false**: at `n = K L^2 u` one has `Bcap ~ (K/64)^{1/4} L^{3/4}`, so
   the tolerance `~1/Bcap` is `~L^{-3/4}`, far larger than the exact gaps
   `<= 1/L`; Theorem B-L-FAIL accepts the wrong candidate with probability
   `>= 997/1000`. **Marked false.** R-B2 appends a dated correction to that
   section.

2. **[m2-gap-map-506.md](m2-gap-map-506.md), O3 entry, the O3-reg progress
   paragraph** (merged):

   > "The remaining open statement is `(SOUND_MARK)`: a degree-≤4
   > extension-pattern certificate, whose missing combinatorial core is the
   > Arc Lemma stated in the note."

   This relies on the same reading: the missing core is not purely
   combinatorial, because the `B = L` statistical half at the `K L^2 u` gate
   is unsound. Marked as relying on item 1. (This paragraph is part of the
   merged O3 record, not of the packet under audit.)

No other merged place states or uses `B = L` soundness of `VERIFY_ext*`: the
arc note and its audit leave it open (remainder item 3), [m2-plan-506.md](m2-plan-506.md)
Section 3.4 is a target, E16 is OPEN, and
[composition3-promise-506.md](composition3-promise-506.md) Section 5.2 says
`(P-sound)` is OPEN on the `B = L` slice. The O5 slice note is about the
`FULLREAD` branch, a different certificate.

## 4. Item 3: Theorem MARK** (repaired gate)

**Statement.** `VERIFY_ext**` is `VERIFY_ext*` with the gate `n >= G L^3 u`,
`G = 10^8`. Then `B_MARK**` is `(P-complete)` on `H_mark*` at
`c_q = 1.05*10^15` (`N_q = C1 L^3(u+1)`) and `(P-sound)` at `C0 = 10^12` for
every `B >= L`, including `B = L`, in worst-case `O(nL)`, length-blind.

**Checked components.**

- *Completeness.* The gate holds at `N_q` since `C1(u+1) = 10^10(u+1) >=
  10^8 u = G u`; `H_mark*` has `h > L`, so `B >= h > L` and the audited
  `(I-X5(2))` comparison `N_q <= c_q N*` is unchanged
  (`2 C1/c_B = 2*10^10*52500 = 1.05*10^15`). The rest of the MARK*
  completeness proof is verbatim.
- *Soundness for `B > L`.* The audited MARK* proof with a stronger gate
  (which only rejects more) is unchanged.
- *Soundness for `B = L`.* If `n < G L^3 u` the gate rejects, acceptance `0`.
  If `n >= G L^3 u`, then `Bcap >= 23B = 23L` because
  `64*23^4 = 17,909,824 <= G = 10^8`; `sqrt(nu/L) >= 10^4 L u` because
  `n >= G L^3 u` (so `nu/L >= G L^2 u^2` and `sqrt G = 10^4`); the extension
  exponent is `>= 10^4 L u/40 = 250 L u >= 109 L u`, the width-9 exponent
  `>= 10^4 L u/72 >= 138 L u >= 60 L u`; the marker cases give
  `E >= G*25/(144*(883+160/L)) u >= 19652 u >= 10 u` for `f <= 2/L` and
  `E >= G L u/176` for `f > 2/L`. The `ARC-UNB` application is unchanged
  (steps 1-2). Total wrong acceptance `<= 2^{-(u+2)} + 2*2^{-(u+3)} = 2^{-(u+1)} <= 2^-u`.
  The only place the predecessor used `(I-X5(2))` is the sample lower bound,
  which is replaced by the gate at `B = L`; I re-read Section 5 of the arc
  note and found no other use.
- *Work.* Steps 0-2 `O(m r)`, step 3 `O(n q r)`, step 4 `O(n m)`, step 5
  `4^9*9` per read: at most about `6000 nL` plus the `O(nL)` decoder. The
  gate is an `O(1)` integer comparison. So `O(nL)` on every input, including
  when the gate fails (reject in `O(1)`).
- *Length blindness.* The algorithm reads `n, L, u`; `Bcap` is computed from
  them. Neither `h` nor `B` is an input.
- *Selector budget.* Replacing MARK* by MARK** changes neither `c_q` nor
  `C0` nor the number of scheduled calls; `G = 10^8 <= C1 = 10^10` means the
  internal gate is below the branch's scheduling scale `N_q`. So the
  composition constants (`125 c_q`, `125 C_{0,q}`, Lemma G's `C >= 10^8`)
  are unchanged. It fits.
- *The `L^3` gate against `n`.* At the target scale `C0 N*(L,L,2^-u) =
  Theta(L u)` the gate `10^8 L^3 u` is far larger for large `L`, so at
  `B = L` the soundness statement is non-vacuous only at a sample size far
  above the target. This is exactly why the `B = L` sector is not closed as
  a promise-certified branch: `(P-complete)` at `B = L` is not proved, and
  `N_q = C1 L^3(u+1)` exceeds `c_q N*(L,L,2^-u)` by `(I-X5(34))`'s lower
  bound `N* >= 10^{-8} L(u+ln L)` (since `10^10 L^2(u+1) > 1.05*10^7 (u+ln L)`
  for `L >= 400`). The repair R-B1 changes the note's "closed" wording to the
  soundness half.

## 5. Item 4: scope

- O3 stays OPEN in the note, in the packet's gap-map paragraph and in the
  merged E16 entry; nothing is upgraded.
- The open parts are stated exactly: the general all-words lag lemma, an
  `O(nL)` polynomial-scale implementation of (d), infeasible spans
  (`span + m >= 2L`), `L < 400`, the completeness remainder, and (not
  claimed) `B = L` completeness.
- Section 2.4's work and variance obstacles are labelled method obstructions,
  explicitly not impossibility proofs. OBS-PRIM is labelled conditional on a
  convention. B-L-FAIL refutes a certificate shape, not O3 and not a lower
  bound on `N*` or work.
- Minor: Section 5 item 3 of the note overstated the `B = L` result as
  "closed" (R-B1). The verdict table row 5 and the ledger are accurate.

## 6. Repairs

| # | Location | Repair |
|---|---|---|
| R-B1 | [x10-o3-border-506.md](x10-o3-border-506.md) Section 5, item 3 | "closed for the repaired gate" is corrected: only the `(P-sound)` half is closed; `(P-complete)` at `B = L` is not claimed. |
| R-B2 | [x10-o3-reg-506.md](x10-o3-reg-506.md) Section 5 | Dated correction appended (original text not rewritten): the sentence claiming the same Bernstein bounds at `B = L` for the `K L^2 u` gate is false by Theorem B-L-FAIL; the `B = L` soundness half needs the `10^8 L^3 u` gate of Theorem MARK**. |

## 7. Independent verifier

`python3 docs/research/verify_506_x10_o3_border_audit.py` -- 54,272 checks,
about 12 s, one process. It does not import or run the packet's verifier.
Blocks:

- **A.** Channel `K`, `M = K^{-1}`, the exact `e2` values `3307/3136` and
  `59/3136`, `v0 < 1/150000`, the power bounds, and the endpoint of the
  variance bound (3.2) at `L = 10^7`.
- **B.** ARC-WIDTH: the two integer-forcing steps over exhaustive small
  ranges (`h = c m` from (a); `count_S = c count_g` from (d)).
- **C.** OBS-PRIM at `L = 400, 401`: lengths, primitivity, border `[1]`,
  (a), (b) for all `(x,a)`, all lag pairs for `s < L`, width-9 and width-`L`
  proportionality, the rival run sweep `r = 0..2L` (match iff
  `r in {L-1,L,L+1}`), five direct spectrum spot checks, and the `g^2`
  identity; plus the direct read-law equality `q_S = q_g` at the analogue
  `L0 = 4, 5` by full enumeration.
- **D.** LAG-L at `L = 400, 401, 1000`: primitivity, border, exact lag
  proportionality for `s < L-1`, exactly the four discrepancies at `s = L-1`,
  the two means `0` and `1/(2L)`, and the separation at the `B = 2L` scale.
- **E.** B-L-FAIL at `L = 400, 401`: membership, distinct rotations, fibre,
  count-1 `CCC`, unbordered anchored word, extension gaps (`0` except
  `x = 3`), width-9 gaps, span; then the regime arithmetic on the `(C0,K)`
  grid and the displayed instance (exact `Bcap`, maximality, `Bcap <= L/16`,
  marker Chebyshev, extension and width-9 unions).
- **F.** MARK**: `4363^2 <= G`, `64*23^4 <= G`, `10^12/52500 <= G`,
  `G <= C1`, the extension/width-9 coefficients `250` and `>= 60`, the
  marker coefficient `>= 10`, `c_q`, and the gate at completeness.

Minor observation: Block E of the packet's verifier contains a vacuous
`chk(Fraction(1)*1, "placeholder")` in place of the extension-exponent
algebra. My Block E checks the corresponding exact inequalities. No repair
to the packet verifier is needed for the mathematical claims.

## 8. Ledger

**Question.** Audit packet #506/O3 (gap-map leaf O3, hard repeat band): (1)
are ARC-WIDTH, OBS-PRIM and LAG-L correctly defined, conventionally framed and
proved, with the OBS-PRIM pair and the LAG-L gap recomputed exactly; (2) is
Theorem B-L-FAIL exact (membership, acceptance bound, scale for every
`C0, K`), and does any merged record claim or rely on `VERIFY_ext*`
`(P-sound)` at `B = L`; (3) is Theorem MARK** correct (gate `10^8 L^3 u`,
completeness on `H_mark*`, soundness for all `B >= L`, `O(nL)`, length
blindness, selector constants); (4) is the scope honest? Exactly
`eps = 1/20`; imported audited MARKext Theorem 5.1, MARK*, `(I-X5(2))`,
`(I-X5(34))`.

**Result.** Item 1 PASS: ARC-WIDTH is a correct deterministic lemma; OBS-PRIM
is exact and correctly conditional on the non-operative primitive-only
convention (`q_S = q_g`); LAG-L's counts and gap `1/(2L)` vs `0` recompute.
The general lag lemma stays open. Item 2 PASS with repair R-B2: B-L-FAIL is
exact for every `C0, K`; the merged sentence in x10-o3-reg-506.md Section 5
claiming the same Bernstein bounds at `B = L` is false, and the O3-reg
gap-map paragraph relies on that reading; a dated correction is appended.
Item 3 PASS with repair R-B1: MARK** is correct for the `B = L` soundness
half at the stronger gate, but the sector is not "closed" (no `B = L`
completeness). Item 4 PASS: O3 stays OPEN; nothing upgraded.

**Epistemic class.** Independent audit with exact finite computation; proofs
in this review (the ARC-WIDTH re-derivation, the OBS-PRIM/LAG-L counts, the
`B = L` gate bookkeeping) are labelled proved where they are arguments; the
note's universal statements are accepted only after re-derivation; finite
checks are evidence for the displayed instances.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition P/V;
imported audited Theorem 5.1 (`MARKext`), Theorem MARK* (with R-ARC-1),
`(I-X5(2))` with `c_B = 1/52500`, `(I-X5(34))`; standard Bernstein and
Chebyshev.

**Evidence.** [x10-o3-border-review-506.md](x10-o3-border-review-506.md) and
[verify_506_x10_o3_border_audit.py](verify_506_x10_o3_border_audit.py)
(54,272 checks); the packet's [verify_506_x10_o3_border.py](verify_506_x10_o3_border.py)
(11,466 checks, rerun) and its imported notes.

**Failed approaches.** Treating the primitive-only obstruction as an
obstruction for the operative `C_506`: under the all-words convention the
rival `g^2` excludes `S`, and ARC-WIDTH applies. Treating the `B = L` marker
tolerance as if it were a `1/L`-scale test: it is `1/Bcap`-scaled
(`Bcap ~ L^{3/4}` at the `K L^2 u` gate), which is exactly the failure
mechanism. Reading "the same Bernstein bounds apply" as soundness: Bernstein
concentration is true, but the mean gap is smaller than the tolerance.

**Recommended next packet.** (i) `B = L` completeness: a branch for `h = L`
truths at `c_q N*(L,L)` (or a proof that none is needed in the composition),
and a check whether the repaired gate can be lowered while keeping the
`B = L` soundness proof. (ii) All-words bordered lag lemma, or an all-words
counterexample. (iii) An `O(nL)` implementation of the width-`L` support
tests. (iv) Infeasible-span chaining.

**Branch and commit.** `research/506-s50-o3borderaudit-20261215`, based on
`origin/research/506-s50-o3border-20261215` (`084f0f68`) with
`origin/optimal-noisy` merged first; this review and its verifier are
committed on that branch (signed commits; `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs**.
