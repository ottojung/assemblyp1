# A global guard for genomes exactly one read long against longer genomes: a position-dependent barrier, four candidate ideas tested, and the fastest provable superlinear guard (#506)

Status: **research note, route (b) of the packet with a provable
superlinear guard, session 49, 2026-12-11, branch
`research/506-s49-blglob-20261211`, base `origin/optimal-noisy` at
`13c51f1f` (newest tip, pulled first).** Route (a) (a global `O(nL)`
guard statistic of span `>= (L-2)/2` meeting `(GUARD_BL)` for every
longer truth) is **not achieved**: of the four candidate ideas, two
fail statistically on explicit hard pairs (anchor consistency by sign;
a refined best-alignment coordinate by exact zero and by sign), and two
fail the `O(nL)` budget or the uniformity requirement (the `LxL`
fixed-alignment mismatch table is covered by the exact barrier of
Theorem P for row-mean table statistics; single-insertion likelihood
ratios cost `O(nL^2)` with the
proved sharing implementation and their close-pair scale is open; the
two-pass test inherits the list-miss and adds nothing proved). Route
(b) is delivered: Theorem P (exact obstruction for the precisely
stated broad class of position-dependent local means, covering every
fixed-alignment table statistic that is a mean of span-`<=b` row
functions), and Theorem S (the fastest superlinear guard
this note can prove: a finite-rival one-sided likelihood-ratio guard
in `O(MnL^2 \cdot polylog(nL))` with absolute `C0 = 10 + log2 M`, instantiated against
the `S_a` family at `C0 < 15` and against the doubled pair at
`C0 = 10`). No general `O(nL)` lower bound is proved, no
`(GUARD_BL)` refutation is claimed, milestone 2 and `X10'` are
unchanged. Exactly `epsilon = 1/20`; no other noise rate. No Lean, no
merge, no manuscript or slide change. Independent audit
(`full-read-global-guard-audit-506.md`, `904a1e9`): PASS with repairs.
Theorem P holds for row-mean fixed-alignment tables ("every
fixed-alignment table" must be restricted to those); the negative
findings and the insertion-LR gaps and `O(nL^2)` sharing check exactly;
Lemma N is correct; Theorem S holds with `C0 = 10 + log2 M` for finite
rivals only once `u >= 3`, `|R_j| = O(L)` and a bracketing lemma are
added; verifier labelling needs minor repairs. **This revision applies
those repairs**: Theorem P is stated for row-mean fixed-alignment
tables; the diagonal hypothesis `8 <= s(L)` is dropped; the §5.3 counts
are labelled per inserted letter (all-letter instrumented counts
`115320` vs `19500` at `L = 30`); Theorem S carries `u >= 3`,
`|R_j| = O(L)` and Lemma B (log bracketing); the companion verifier's
`e` and `ln 2` checks are corrected and its vacuous doubled-pair check
replaced. `X10'` remains open.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X10'`, yardstick `X5` items 1-4);
[full-read-pairwise-guard-506.md](full-read-pairwise-guard-506.md) with
[full-read-pairwise-guard-audit-506.md](full-read-pairwise-guard-audit-506.md)
(Theorem 1 pairwise transfer at `B = h`, Theorems 2-3, Lemma 4.1,
`(BL-GAP)`/`(GUARD_BL)` statements with the repairs listed below);
[full-read-bl-gap-506.md](full-read-bl-gap-506.md) with
[full-read-bl-gap-audit-506.md](full-read-bl-gap-audit-506.md) (Theorem A
repaired reduction with `t = sqrt(2/m')`, `C0 = 128/c_*`, `n < L`
guard, weak per-`u` form; Theorem B uniform fixed-span barrier with the
four-case wrapping repair; Theorem C exact-match barrier; the diagonal
remark that span `>= (L-2)/2` is necessary);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with
[full-read-coupled-guard-audit-506.md](full-read-coupled-guard-audit-506.md)
(the exact `d_g` gaps, `T` not `WinSep`, the McDiarmid deconditioning
repair, the `WinSep`-conditional slice with the `B > L` scope repair);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)
(the `S_a` family at `L = 1600`, `h = 1601`; Theorem A PASS with the
cyclic-estimator and `x = 0` repairs; Claim 5 FAIL);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemma 4.2 marginal equality with the placement-average repair, Lemma
3.1 spike lemma, Theorem 3(a) exact-match bound, Theorem 2 polynomial
bounds `N*(L+1,L,1/8) <= 36L^5`, `N*(2L,L,1/8) <= 160L^5`);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with its
audit (Lemma 1.1: every length-`L` word has singleton own-length
spectrum fibre; `X5(3)` `B = L` scale);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md)
(§7, the adjacent-length lower bound behind `X5(2)`,
`c_B = 1/52500`, the explicit pair
`(A^{g-1}C, A^{h'-1}C)` with
`KL <= 57 L v5/(g^2 h'^2)`, `v5 = 45472/855`);
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md) (Proposition 4.1
`p_S != p_T` cross-length; invertibility of `K`);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with its audit (Theorem A `O(nL)` decoder on the `k`-mer-rigid
subclass; Theorem B fixed-width-spectrum obstruction; the pair front
end at `O(nL log L)` by FFT with the word-RAM convolution conjecture
labelled open);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with its audit
(Theorem A R1 rigidity certificate; Theorem B dispatch coverage
`{R1} ∪ {L >= 100, (H)}`; alignment branch not promise-sound);
[near-periodic-final-506.md](near-periodic-final-506.md) with its audit
(home class `H_q` of period-`p` words with defect count 1; `(P-sound)`
outside open).

Companion finite verifier:
`verify_506_full_read_global_guard.py`
(standard library only; exact `Fraction`/integer arithmetic except the
block labelled MONTECARLO, which is seeded corroboration only).
Recorded output is in §10 (55 exact checks, 18 seconds).

Labels: **proved** (argument here), **imported** (proved in an audited
note named), **verified finite** (exact bounded computation, evidence
only), **open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60`
(`a != b`), `lambda = 14/15`. `T` is a length-`L` candidate (the
truth when `h = L`), `S` a longer truth (`h = |S| > L`), both in
`C_506(L)`. `q_S` is the read law. `N*(h,L,2^-u)` is the minimax
requirement with comparator knowing the ceiling `h`.

- **Packet-budget clarification (Lemma N, proved here, §7).** The
  packet's phrase "with `n >= C0 L(t + ln L)` reads ... when the
  truth `S` has length `h > L`, the branch must decline" cannot mean
  soundness at `B = L`-scale reads: on the explicit audited pair
  `(A^{L-1}C, A^L C)`, `KL <= 57 L v5/(L^2(L+1)^2)` (imported X5(2)
  mechanism) while any pair test with both errors `<= 2^-u` needs
  `n·minKL >= (u-2) ln 2` (imported (2.B) mechanism), so soundness
  needs `n = Omega(L^3)` at `u = 3` against `B = L`-scale
  `O(L log L)` reads. The exact statement used here is the audited
  `(GUARD_BL)`: (G-complete) at `n >= C_G L(u + ln L)`, (G-sound,
  fixed candidate) at `n >= C0 N*(B,L,2^-u)` with `B >= h`.
- **Theorem P (exact obstruction for a broad class; proved here,
  §2).** Fix `b >= 8`. For every `L > 2b+2`, with
  `T = A^{L-1}C` and the doubled truth
  `S_{L,b} = A^{2L-2-b} C A^b C`, **every** `[0,1]`-valued
  position-dependent local mean
  `phi(y) = (1/L) sum_{j=0}^{L-1} F_j((y_{j+o})_{o in O})`
  with `span(O) <= b` and arbitrary `F_j` (depending on
  `j,L,g,u`; no computability assumed) satisfies
  `E_{S_{L,b}}[phi] - E_T[phi] = 0` exactly. Hence `(BL-GAP)` is
  false uniformly over the whole class `F_b^{pos}` (both
  quantifier versions, every `c_* > 0`). This strictly extends
  Theorem B of the bl-gap note (shared `F` for all `j`) and covers
  every fixed-alignment `LxL` mismatch table statistic that is a mean
  of span-`<=b` row functions (read offset `j` selects the row `F_j`);
  an arbitrary fixed function of the table is a joint statistic outside
  `F_b^{pos}` and is not covered.
- **Proposition A (anchor consistency refuted; proved here by exact
  finite gaps + mechanism, §3).** For the natural anchor statistic
  (least-Hamming rotation vote of the left half vs the right half,
  `1{(v2-v1) mod L = m}`, `m = floor(L/2)`, span `2m-1 >=
  (L-2)/2`), the signed gap is exactly `-24367/607500` on
  `(T,S_1)` at `L = 6`, exactly `-54929/810000` on the doubled
  pair `(6,1)`, exactly `-24367/405000` on doubled `(7,2)`, and
  exactly `-10616598643/17496000000` on the near-periodic pair
  `(T,S) = (ACACAT, ACACCACA)` at `L = 6`. The sign is wrong on
  every hard family tested: `(BL-GAP)` fails for this statistic.
- **Proposition R (best-alignment table; §4).** The fixed-alignment
  variant is covered by Theorem P (exact zero). The total-mismatch
  scalar is `d_T/L`, whose refutation is imported (negative from
  `L = 24` on `S_1`; exponentially small on the doubled family).
  The refined aligned-C-survival coordinate has exact gap
  `+59/1350` on `(T,S_1)` at `L = 6` but exactly `0` on doubled
  `(6,1)` and exactly `-706643/12150000` on doubled `(7,2)`:
  uniformity fails. Its scale on close (`S_a`-type) pairs is open
  (no TV upper bound is available) and is not needed.
- **Single-insertion likelihood ratios (§5).** The neighbourhood
  `N(g)` (single-insertion rotation classes, `|N| <= 4(L+1)`)
  max-event `{max_R Q_R > Q_g}` has exact positive gaps on
  `(T,S_1)` (`75967733/288000000` vs `34358167/96000000`) and on
  doubled `(6,1)` (`...` vs `1866749917/2592000000`) at `L = 6`,
  and on the near-periodic pair
  (`8357972731/69984000000` vs `23130968561/23328000000`): it
  separates the hard families where local means provably cannot.
  But the proved implementations cost `O(nL^3)` naive and
  `O(nL^2)` with the sharing lemma proved here (diagonal-prefix
  decomposition, §5.3): route (a)'s `O(nL)` budget is not met, and
  no `O(L)`-per-read all-neighbour evaluation is known (reducing
  it would be a convolution-type result, open as `(O3)`). Its
  close-pair normalized scale is open.
- **Two-pass test (§6).** Formalized (train `Rhat` in `N(g)` on
  half the reads, threshold the other half). Training-a-rival is
  refuted by list-miss on the doubled family (truth length `2L`
  outside the length-`(L+1)` list); the separator interpretation
  collapses to the single-pass shadow of §5 with half the reads
  plus training noise, with no proved normalized gap. It advances
  neither route (a) (same superlinear cost) nor route (b) (no new
  obstruction class beyond §5).
- **Theorem S (fastest provable superlinear guard; proved here,
  §8).** Fix a finite rival set `R` (`M` rivals, lengths `> L`,
  in `C_506`). The one-sided test "decline `g` iff
  `max_j Shat_j >= log tau - 1/8`" with `tau = 2M2^u` and
  rigorously bracketed log-likelihoods satisfies (G-complete) at
  **every** `n >= 1` and (G-sound, fixed candidate) against every
  `S in R` at `n >= C0 N*(B,L,2^-u)` with absolute
  `C0 = 10 + log2 M`, in `O(MnL^2 \cdot polylog(nL))` word operations (exact-integer
  likelihoods, no `(O3)` needed). Instantiations: the doubled
  pair at every `L` (`M = 1`, `C0 = 10`); the `S_a` family
  (`M = 24`, `C0 < 15`, rival computed from `g` by single-`C`
  insertion). For the full `O(L)` insertion neighbourhood,
  `C0 = 10 + log2 M = O(log L)` (one logarithm from absolute).
- **Consequences (§9).** Route (a) is unachieved by all four ideas
  (table in §9.1); route (b) is delivered (Theorem P + Theorem S).
  No general `O(nL)` lower bound, no `(GUARD_BL)` refutation, no
  milestone or `X10'` change; the composition stays conditional
  (composition3 Theorem 3.1''). The general competitive guard
  (uniform over all `h > L`, absolute `C0`, any work) remains
  open and reduces to the known opens (`(O3)`, cross-length
  `(US)`, `X5(5)`, the score entropy term).

## 1. Setting and exact statements

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
`C_506(L)` is the class of primitive circular words of length
`h >= L` with singleton own-length `L`-spectrum fibre. A read is a
uniform-start length-`L` window of `S` with each coordinate
independently substituted through `K`.
`q_S(y) = (1/h) sum_r prod_i K(S_{r+i}, y_i)` is the read law.

**`(GUARD_BL)` — general-test form (imported from the pairwise
note §§1/7, audited PASS).** *There exist absolute `C_G, C0` and a
worst-case `O(nL)` randomized test `Psi(Y,g,u)`, `|g| = L`,
with:* (G-complete) *if `|S| = L`, `g` a rotation of `S`, and
`n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;*
(G-sound, fixed candidate) *if `|S| = h > L`, `B >= h`, and
`n >= C0 N*(B,L,2^-u)`, then `Pr_S[Psi accepts g] <= 2^-u`.*

**`(BL-GAP)` — weak per-`u` form (imported from the bl-gap note
§1.2, audited PASS).** *There exist an absolute `c_* > 0` and
admissible `phi_{g,u} : Sigma^L -> [0,1]`, `O(L)` per read after
`O(L^2)` preprocessing, such that for every `L >= 2`, `u >= 3`,
`g in C_506` with `|g| = L`, and `S in C_506` with `h > L`:*
`gamma(g,S) := E_S[phi] - E_g[phi] >= sqrt(c_* u / N*(h,L,2^-u)).`
*By Theorem A of the bl-gap note (audited PASS),
`(BL-GAP)` implies `(GUARD_BL)` with `C0 = 128/c_*`; the converse
is not claimed.*

Imported yardstick (composition3 `X5`, audited): monotonicity in
`B`; `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L` with
`c_B = 1/52500`; `10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000
L(u+ln L)`; `N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)`. Imported
polynomial upper bounds (length-guard Theorem 2, audited):
`N*(L+1,L,1/8) <= 36L^5`, `N*(2L,L,1/8) <= 160L^5`. `X5(5)` open,
not used. Pairwise transfer (pairwise note Theorem 1, audited
PASS): with `n0 = N*(h,L,2^-u)`,
`n0·D(q_g,q_S) >= ((u-2) ln 2)/2` and
`n0·minKL >= (u-2) ln 2`, and the oracle Bayes test has both
errors `<= 2^-u` at `n >= 6n0`.

The four candidate ideas tested here, precisely stated:

- **(C1) Fixed-alignment `LxL` mismatch table.** Fix the rotation
  (`x = 0`). For each read offset `j` and each substitution type,
  tabulate mismatches of `Y_j` against `T`. A scalar guard is a
  fixed function of this table. Per-read cost `O(L)`; span per
  entry `0`.
- **(C2) Anchor consistency.** `m = floor(L/2)`. Least-Hamming
  votes `v1` (left half) and `v2` (right half) for the rotation
  of `T`; `phi(Y) = 1{(v2-v1) mod L = m}`. Span `2m-1 >=
  `(L-2)/2` for `L >= 2`; cost `O(L^2)` naive per read (irrelevant
  for a refutation).
- **(C3) Best-alignment mismatch profile.** `r*` = least Hamming
  rotation; table of `(Y_i, T_{r*+i})` cross-classified by `i`
  and substitution type. Total mismatch is `d_T` (imported
  refutation); the refined coordinate tested here is aligned-`C`
  survival `1{Y_{r*+L-1} != C}` for `T = A^{L-1}C`.
- **(C4) Single-insertion likelihood ratios.** `N(g)` =
  single-insertion rotation-class representatives (length
  `L+1`, `|N| <= 4(L+1)`); per-read max
  `max_{R in N(g)} Q_R(Y)` vs `Q_g(Y)` via a shared
  prefix/suffix pass. Full-read span `L`.
- **(C5) Two-pass test.** Split reads into halves `A,B`; train
  `Rhat = argmax_{R in N(g)} Qhat_R(A)`; threshold
  `(1/|B|) sum_{i in B} log(Q_{Rhat}/Q_g)(Y_i)` on `B`.

## 2. Position-dependent local means: exact barrier

### 2.1 The class `F_b^{pos}`

Fix `b >= 0`. A family `{phi_{g,u}}` is in **`F_b^{pos}`** if for
each `(L,g,u)` with `L > b` there are a fixed shape `O`
(`span(O) <= b`) and arbitrary `F_j : Sigma^O -> [0,1]`
(depending on `j,L,g,u`; no computability assumed) with

```
phi_{g,u}(y) = (1/L) sum_{j=0}^{L-1} F_j((y_{(j+o) mod L})_{o in O}).
```

The read is treated circularly, as in form (ii) of Theorem B of
the bl-gap note. Every fixed-alignment `LxL` table statistic that is
a mean of span-`<=b` row functions is in this class (row `j` is
`F_j`); the bl-gap class `F_b` is the special case of `j`-independent
`F`. A joint function of the table (e.g. the AND of row indicators or
the maximum row value) need not be a row mean and is outside the
class.

### 2.2 The family (imported)

For `b >= 8`, `L > 2b+2`: `a = 2L-2-b`,
`S_{L,b} = A^a C A^b C` (length `2L`), `T = A^{L-1}C`
(length `L`). Imported memberships (length-guard Lemma 4.1,
audited PASS): both words are in `C_506(L)`. Imported
(length-guard Lemma 4.2, audited PASS): for every pattern on
offsets with span `<= b`, the normalized clean pattern
frequencies in `S_{L,b}` and `T` are equal; hence their noisy
read marginals on every coordinate set of span `<= b` are equal.
`T` is not `WinSep` (imported coupled-guard §3, audit PASS),
so the packet's non-`WinSep` restriction is respected.

### 2.3 Theorem P (proved here)

**Theorem P.** *Fix `b >= 8`. For every `L > 2b+2`, every
`phi in F_b^{pos}` (any `F_j`, any `u`) satisfies
`E_{S_{L,b}}[phi] - E_T[phi] = 0` exactly. Hence `(BL-GAP)` —
weak and strong, for every `c_* > 0` — is false uniformly over
`F_b^{pos}`, witnessed by the single explicit family
`{(T, S_{L,b})}_{L > 2b+2}`.*

*Proof.* Fix `j`. The clean shape at read position `j` is at
`S`-positions `(r + c_o) mod h` with
`c_o = ((j+o) mod L)` (`r` the uniform start, `h = 2L`). The
lifted offset set `C = {c_o}` lies in `[0,L)`. For any two
lifted offsets, their difference is `d` or `L-d` for some
`1 <= d <= b` (differences inside one wrap class are the
original differences; across the read wrap they are `L` minus
an original difference). Since `L > 2b+2`: `d <= b` is neither
`b+1` nor `a+1 = 2L-1-b` (the latter exceeds `L > d`); and
`L-d >= L-b > b+1` (as `L > 2b+1`), while `L-d <= L-1 <
a+1`. Hence no pairwise difference of `C` is congruent mod
`2L` to a `C`-`C` spacing `±(b+1)` or `±(a+1)`. Re-running the
four cases of Lemma 4.2 (length-guard note) with this
difference-avoidance in place of `span <= b` — exactly the
repair of the bl-gap audit §2.3, imported here — the normalized
clean law of the lifted shape agrees between `S_{L,b}` and
`T` in all four cases (specified foreign letters: count `0`
both; two specified `C`'s: they would need a `C`-`C` distance
equal to a specified difference, impossible, so count `0`
both; exactly one specified `C`: the start is forced by the
`C` and every other specified offset lands on a non-`C`,
i.e. an `A` in both words (both use only `A,C`), so count
`c`, normalized `1/L` both; no specified `C`: the bad-start
sets of distinct offsets are disjoint, again because their
difference is not a `C`-`C` spacing, so the good count is
`h - c·r`, normalized `1 - r/L` both). The channel acts
coordinate-wise and identically, so the noisy summand laws
agree: `E_S[F_j] = E_T[F_j]` for every `F_j`. Averaging over
`j` gives `gamma = 0`, so `gamma^2 N*/u = 0 < c_*`. The
argument uses no computability and no `u`-uniformity of the
`F_j`: it defeats the weak form a fortiori. `[]`

**Corollary (diagonal).** Let `0 <= s(L) < (L-2)/2` for all
large `L`, and put `b(L) = max(8, s(L))`. Then `b(L) >= 8`,
`b(L) < (L-2)/2` and `L > 2 b(L) + 2` for all large `L` (for
`s(L) < 8` use `b = 8`, which needs only `L > 18`). The
pointwise family `(T, S_{L,b(L)})` gives `gamma = 0` at every
large `L` for every statistic of span `<= s(L)` (same proof,
applied with the larger span bound `b(L)`). A statistic satisfying `(BL-GAP)`
must therefore have span `>= (L-2)/2` at arbitrarily large
`L` — the packet's span requirement is necessary, and no
fixed-alignment table statistic that is a row mean (span `0` per
entry) can discharge route (a), however many rows it has. Arbitrary
fixed functions of the table are joint statistics outside
`F_b^{pos}`; Theorem P does not refute them, and route (a) via that
larger class stays unexhibited.

Sharpness is inherited: at span `b+1` the `(C,C)` lag laws
already differ (imported bl-gap §3.5; verifier block D there),
so `F_b^{pos}` is the largest position-dependent fixed-span
class this family defeats.

## 3. Anchor consistency fails by sign on every hard family

**Definition (C2).** With `m = floor(L/2)`,
`v(H) = least x` minimizing `Hamming(H, T_{x..x+m-1})`, and
`phi(Y) = 1{(v(Y_{m..2m}) - v(Y_{0..m})) mod L = m}`.

**Proposition A (verified finite exact gaps).** *On
`(T,S_1) = (A^{L-1}C, A^L C)` at `L = 6`,
`gamma = -24367/607500`; on the doubled pair `(6,1)`,
`gamma = -54929/810000`; on doubled `(7,2)`,
`gamma = -24367/405000`; on the near-periodic pair
`(ACACAT, ACACCACA)` of §6 (`L = 6`, `h = 8`, both verified in
`C_506(6)`),
`gamma = -10616598643/17496000000`. All are `< 0`, so
`(BL-GAP)` fails its sign for this statistic.*

*Proof.* Exact read-law summation (verifier blocks A and N:
`Fraction` arithmetic over all `4^6` reads; the near-periodic
memberships by exact Euler-circuit counts `6` and `8`). `[]`

Mechanism: reads from all-`A` windows (fraction `1/(L+1)` of
`S_1`, `(L-b-1)/(2L)` of the doubled truth) carry no correct
rotation; both votes are noise/tie-break driven and agree with
the offset-`m` relation only at the chance rate, strictly below
the on-truth consistency rate. Seeded Monte Carlo at
`(L,b) = (30,8)` corroborates the sign at scale
(`0.0680` vs `0.0515`, gap `-0.0165`, verifier block H,
labelled corroboration only).

## 4. Best-alignment tables: fixed rows barred, total and refined coordinates refuted

The fixed-alignment variant of (C3) (rotation fixed to
`x = 0`, arbitrary row functions) is in `F_b^{pos}` for
span-`<=b` rows and has exactly zero gap on the doubled family
by Theorem P. The best-alignment total mismatch is `d_T/L`;
its refutation is imported (coupled-guard Theorems 2-3,
audited PASS with the deconditioning repair): exactly negative
on `S_1` for all `L >= 24`, exponentially small positive
(`<= (392/225)(59/60)^{L-2}`) on the doubled family, hence
`gamma^2 N*/u -> 0` at the polynomial budgets.

**Refined coordinate (verified finite).** For
`T = A^{L-1}C`, `r*` = least-Hamming rotation,
`phi(Y) = 1{Y_{(r*+L-1) mod L} != C}` (aligned-`C`
survival). Exact gaps: `+59/1350` on `(T,S_1)` at `L = 6`;
**exactly `0`** on doubled `(6,1)`; exactly
`-706643/12150000` on doubled `(7,2)` (verifier block R). One
zero-gap pair already breaks uniformity for every
`c_* > 0`: `N*(12,6,2^-u)` is finite for every fixed `u`
(ML over the finite class `{|W| <= 12}` with the imported
pairwise separation, as in the length-guard remark
`N* = O(B^4(B+u))`), so `gamma^2 N*/u = 0 < c_*` at every
`u`; the negative gap breaks the sign independently.

The scale of these scalars on close (`S_a`-type) pairs is
open (no TV upper bound is available at `L = 1600`) and is not
needed: both coordinates are already refuted above.

## 5. Single-insertion likelihood ratios: statistical power without linear time

### 5.1 The neighbourhood

`N(g)` = rotation-class representatives of the
`(L+1)`-insertion words `{g_{0..j} + c + g_{j..L}}`
(`|N| <= 4(L+1)`; exactly `16` at `L = 6` for
`g = A^5C`, verifier block I). Write
`Q_R(y) = h_R^{-1} sum_x prod_i K(R_{x+i}, y_i)` with
`h_R = L+1`, and `A_R(y) = sum_x 57^{m_{R,x}(y)}` the
unnormalized integer factor, so that
`Q_R(y)/Q_g(y) = (L/h_R)·A_R(y)/A_g(y)`.

### 5.2 Statistical status (verified finite)

The max-event `{max_{R in N(g)} Q_R > Q_g}` has exact gaps:
`(T,S_1)` at `L = 6`: `75967733/288000000` vs
`34358167/96000000` (positive); doubled `(6,1)`:
same `beta_T` vs `1866749917/2592000000` (positive);
near-periodic pair: `8357972731/69984000000` vs
`23130968561/23328000000` (positive); seeded corroboration at
`(30,8)` (`0.835` vs `0.900`, block H). The likelihood route
sees what local means provably cannot — but only above the
linear-time budget (§5.3) and with open close-pair scale.

### 5.3 Cost lemma (proved here)

*Naive evaluation of all of `N(g)` on one read costs
`(L+1)^2·L` letter comparisons **per fixed inserted letter**
(`28830` at `L = 30`, verifier block I); over the four inserted
letters this is `O(L^3)` per read and `O(nL^3)` total. With
diagonal-prefix sums the same per-letter work is `L^2 + (L+1)^2`
lookups (`1861` at `L = 30`), i.e. `O(L^2)` per read over all
letters and `O(nL^2)` total; instrumented over all `(c,j,x)` at
`L = 30` the counts are `115320` naive versus `19500` shared
(verifier block I). The asymptotics are unchanged by the
per-letter convention.*

*Proof.* Fix `y` (`|y| = L`). Precompute
`M0[p][k] = 1{T_p = y_k}` (`L^2` entries) with one prefix
sum per diagonal `k-p` (`O(L^2)` total). For neighbour
`R_j` (insert `c` at `j`, linear length `L+1`,
`R_j[p] = T_p` for `p < j`, `c` for `p = j`, `T_{p-1}` for
`p > j`) and window `x in [0,L]`,
`m_{j,x} = #{i in [0,L) : R_j[(x+i) mod (L+1)] = y_i}`
splits — the missing index `p* = (x+L) mod (L+1)` divides
`[0,L]` into two intervals, each further split at `p = j`
into the `T`-part (rows `p`, diagonal `k-p = -x`), the
`T`-shifted part (rows `p-1`, same diagonal), and the
singleton `1{c = y_{(j-x) mod (L+1)}}` (with `p = L`
falling in the shifted part, where `T_{L-1}` is valid) —
into at most six diagonal range sums, each `O(1)` by
endpoint subtraction, plus `O(1)` singletons. There are
`(L+1)^2` pairs `(j,x)`. The interval decomposition is
verified exact against naive evaluation on 12 seeded
instances (verifier block I). No `O(L)`-per-read method for
all neighbours is exhibited here; finding one would be a
convolution-type result of the labelled-open `(O3)` kind,
which is not claimed. `[]`

Hence (C4) does not supply route (a): its proved cost is
superlinear. Its close-pair normalized scale (the `S_a`
regime, where the truth is itself a neighbour) is open.

## 6. Two-pass test: list-miss and no proved gap

**Definition (C5).** Split `n = 2m` reads into halves `A,B`.
Train `Rhat = argmax_{R in N(g)} Qhat_R(A)` (exact integer
likelihoods, `O(|N|mL^2)`); reject `g` iff
`(1/m) sum_{i in B} log(Q_{Rhat}/Q_g)(Y_i) >= theta`.

Training-a-rival is refuted on the doubled family: the truth
has length `2L` while every `R in N(g)` has length `L+1`,
so `Rhat` cannot be the truth at any sample size. The
separator interpretation (thresholding the misspecified log
ratio) is the single-pass shadow of §5 with `m = n/2` test
reads plus training noise: its normalized gap needs the same
`D`/`KL` uniformity over the true `S` (open, §5.2), the same
likelihood precision (`(O3)`, open), and a threshold analysis
uniform in `S` (not supplied). The small-`n` wall is Lemma N
below. The two-pass idea therefore advances neither route:
same superlinear cost as §5, strictly less test sample, no
new obstruction class, no proved gap.

## 7. Budget honesty: soundness at `B = L` scale is impossible

**Lemma N (proved here from imports).** *No test (of any
work budget) can satisfy (G-complete) at
`n = C_G L(u + ln L)` and (G-sound, fixed candidate) at the
same scale against all `h > L`, for any fixed `C_G`.*

*Proof.* A guard satisfying both clauses on a fixed class
pair `(g,S)` with errors `<= 2^-u` is a pair test with both
errors `<= 2^-u` (accept = declare `g`), so by the same
necessity chain as pairwise note Theorem 1 (audited PASS;
Bretagnolle–Huber plus the necessity lemma applied at
general `n`, not only at `n0 = N*`)
`n·minKL(q_g||q_S) >= (u-2) ln 2`. On the explicit audited
pair `(T,S_1) = (A^{L-1}C, A^L C)` (`g` of length `L`,
`h' = L+1`) the imported X5(2) mechanism (bounded-defect
note §7) gives the one-direction bound
`KL(q_T||q_{S_1}) <= 57 L v5/(L^2(L+1)^2)` with
`v5 = 45472/855`, i.e. `57·v5 = 45472/15` (verifier block
T2, exact), hence `minKL` is at most as large. At `u = 3`
soundness on this pair alone needs
`n >= 15·ln2·L(L+1)^2/45472 > 10·L(L+1)^2/45472` (using
`ln2 > 2/3` from the all-positive `atanh` series), which
exceeds `L(3 + ln L)` for all large `L` (exact spots at
`L = 1000, 10^6` with the rigorous `ln10 < 12/5` bracket,
verifier blocks T-T2). For fixed `C_G` the `B = L` scale is an
arbitrarily small fraction of the necessary reads
(`L^2(3+lnL)/(3c_B(L+1)^4) -> 0`, verifier block T). `[]`

The packet's soundness phrase is therefore read at the
audited `(GUARD_BL)` scale `n >= C0 N*(B,L,2^-u)` throughout
this note; Lemma N records exactly why.

## 8. Finite-rival one-sided likelihood-ratio guard

### 8.1 Statement

Fix a finite rival set `R = {R_1..R_M}` with
`|R_j| > L`, each in `C_506`. For a read `y` put
`A_j(y) = sum_x 57^{m_{R_j,x}(y)}` (exact integer,
`( |R_j|·L` letter comparisons) and
`S_j = sum_i [log A_j(Y_i) - log A_0(Y_i)] + n·log(L/h_j)`
(`A_0` for `g`), each log bracketed to absolute precision
`1/(16n)` (rigorous integer/rational bracketing;
`O(polylog(nL))` per `(j,i)` on top of the exact integer
work). With `tau = 2M2^u`, decline `g` iff
`max_j Shat_j >= log tau - 1/8` (bracketed logs); otherwise
accept. Thresholds use only `(n,L,u,g,R)` (`R` fixed by the
instantiation, or computed from `g` in `O(L)` as in §8.2);
`h` is never estimated.

**Theorem S (proved here).** *Let `u >= 3` be an integer and
suppose `|R_j| = O(L)` for every `j`. The test above satisfies
(G-complete) at every `n >= 1` (hence at
`C_G = 1`) and (G-sound, fixed candidate) against every
`S in R` at `n >= C0 N*(B,L,2^-u)` with absolute
`C0 = 10 + log2 M`, in `O(MnL^2·polylog(nL))` word
operations — in particular superlinear (`omega(nL)`) for
fixed `M >= 1` as `L -> infinity`, as required for
route (b). Without the length hypothesis the exact part is
`O(nL·sum_j |R_j|)` and the same proof gives
`O(nL·sum_j |R_j|·polylog(nL))`.*

*Proof.* All read laws are strictly positive (`K > 0`
entrywise), so ratios are well defined. Work: exact `A_j`
per `(j,i)` is `O(|R_j|L)` letter comparisons plus big-int
adds on `O(L)`-bit integers; with `|R_j| = O(L)` the exact
part is `O(MnL^2)`, plus the bracket overhead — total
`O(MnL^2·polylog(nL))`, superlinear for fixed `M >= 1`.

Completeness: under a rotation of `g`, for each `j`,
`P[Shat_j >= log tau - 1/8] <= P[S_j >= log tau - 1/4]`
(bracket error `<= 1/8`) `<= E[e^{S_j}]/(tau e^{-1/4})`
(Markov) `= e^{1/4}/tau`, since
`E_g[e^{S_j}] = E_g[prod_i Q_j/Q_0] = 1^n = 1` by
`sum_y Q_j(y) = 1` (verifier block F spot at `L = 3`).
Union over `j`: `M e^{1/4}/(2M2^u) <= 2^-u` because
`e^{1/4} <= 2` (from `e < 3 < 16 = 2^4`, verifier block F
exact). No scale needed: holds for every `n >= 1`.

Soundness: let the truth be `S = R_{j*}` (`h > L`,
`B >= h`). Acceptance implies `S_{j*} < log tau`
(bracket margin), so with `X = prod_i Q_0/Q_{j*}`,
`P[accept] <= P[X > 1/tau] <= E[sqrt(tau X)]`
(`1{t > 1} <= t` at `t = sqrt(tau X)`)
`= sqrt(tau)·rho^n = sqrt(tau)·e^{-nD}`, where
`rho = sum_y sqrt(Q_0 Q_{j*})` and `D = D(q_g,q_S)`,
by independence (`Q_{j*} > 0` everywhere). Need
`sqrt(tau) e^{-nD} <= 2^-u`, i.e.
`nD >= ((3u+1)/2) ln2 + (ln M)/2`. Imported (2.A)
(pairwise Theorem 1, audited PASS; applies since lengths
differ, so `D > 0` by nstar8 Proposition 4.1):
`N*(h)·D >= ((u-2) ln2)/2`. With
`n >= C0 N*(B) >= C0 N*(h)` (monotonicity `X5(1)`),
`nD >= C0(u-2)(ln2)/2`. It suffices that
`C0 >= (3u+1+log2 M)/(u-2) =: f(u)`; `f` is strictly
decreasing for `u >= 3`
(`f' < 0` since `3(u-2)-(3u+1+c) = -(7+c) < 0`),
so `C0 = f(3) = 10 + log2 M` works uniformly
(verifier block F exact spots). `[]`

**Lemma B (log bracketing; proved here).** Let `A` be a positive
integer of `O(L)` bits and `n >= 1`. From `A` one computes rationals
`lo <= log A <= hi` with `hi - lo <= 1/(16n)` using `O(log(n+2))`
terms of the `atanh` series and `O(polylog(nL))` word operations
beyond reading `A` (one pass over its `O(L)` words).

*Proof.* Write `A` in binary, `e = floor(log2 A)` and
`m = A/2^e in [1,2)`, so `log A = e ln2 + log m`. Read the leading
`O(log(n+2))` bits of `A` to get a rational `m~` with
`|m~ - m| <= 2^{-c log(n+2)}` for an absolute `c` chosen so that
the derivative bound gives `|log m~ - log m| <= 1/(64n)`. Bracket
`ln2` by its `atanh` series `2 sum_{k>=0} z^{2k+1}/(2k+1)` at `z = 1/3`
(the composition3/atanh bracket, all terms positive, geometric tail
`z^{2K+1}/((2K+1)(1-z^2))`), and `log m~ = 2 atanh((m~-1)/(m~+1))`
with `z~ = (m~-1)/(m~+1) in [0, 1/3 + o(1)]`, again a positive series
with geometric tail. Taking `K = Theta(log(nL))` terms makes each
tail `<= 1/(64n)`. All terms are rationals with `O(L)`-bit
numerators and denominators (the powers of the binary denominator of
`m~` and of `3`), so each term costs `O(polylog(nL))` word
operations at the benchmark word size; the exact big-integer work of
`A` itself (the `57^m` sums) is already charged in Theorem S. Summing
the two brackets gives the claim. `[]`

### 8.2 Instantiations (proved scopes)

- **Doubled pair.** `R = {S_{L,b}}` per `(L,b)` (`M = 1`,
  `C0 = 10`): an `O(nL^2)` guard separating `T` from its
  doubled rival at every `L`, where Theorem B proves every
  fixed-span mean has gap exactly zero. Membership is
  imported (length-guard Lemma 4.1, audit PASS); window
  counts and primitivity rechecked at `(30,8)` (verifier
  block F).
- **`S_a` family.** `R = {S_a}` per blocks-form candidate
  `g_a` (`M = 1` per candidate; `M = 24` jointly,
  `C0 = 10 + log2 24 < 15` since `24 < 32`, verifier block
  F): the rival is computed from `g_a` by single-`C`
  insertion into the `C`-run (exact string identity at
  `a = 221`, block F; same construction for all `a`).
  Membership `S_a in C_506(1600)` is imported (blabst Lemma
  3.1, audit PASS with the split-piece repair); the
  constant counts, `lambda`-model parse `(423,974,203)`,
  margins `min = 333/3202 > 1/10`, and unique split match
  `s = a` for all 24 `a` are recomputed exactly here
  (verifier block G). This is an `O(nL^2)` guard sound
  against the exact family that refutes full (P-sound) of
  the ACAG branch.
- **Full insertion neighbourhood.** With `M = |N(g)| =
  O(L)`, Theorem S gives `C0 = 10 + log2 M = O(log L)`
  (one logarithm from absolute) in `O(nL^2)` via the
  sharing lemma of §5.3.

What Theorem S is not: uniform over all `S` (it needs the
rival list to contain the truth); a general competitive
guard (that needs `(O3)`, cross-length `(US)`, `X5(5)`, or
the score entropy bound — all open, §9.3).

## 9. Consequences and open items

### 9.1 Route (a): unachieved, item by item

| Idea | Span | Fate |
|---|---|---|
| Fixed-alignment table (C1) | `0` per entry | Exact zero gap on doubled family (Theorem P) |
| Anchor consistency (C2) | `2m-1 >= (L-2)/2` | Exact negative gaps on S1, doubled (6,1), (7,2), near-periodic (Prop. A) |
| Best-alignment total (C3) | `L` | Imported: negative (`S_1`, `L >= 24`), exp-small (doubled) |
| Aligned-`C` coordinate (C3) | `L` | Exact `0` on (6,1), exact negative on (7,2) (Prop. R) |
| Insertion max-LR (C4) | `L` | Works on hard families but `O(nL^2)` proved cost; close-pair scale open |
| Two-pass (C5) | `L` | List-miss on doubled; collapses to §5 with half reads; no proved gap |

A failed construction is not an impossibility proof
(scope-lock rule): no `O(nL)` lower bound and no general
`(GUARD_BL)` refutation are claimed.

### 9.2 Route (b): delivered

- Exact obstruction for the precisely stated broad class
  `F_b^{pos}` (Theorem P), strictly extending Theorem B to
  position-dependent rows and closing every fixed-alignment
  table idea with the doubled family.
- Instance refutations with exact values for the global
  candidates (Propositions A, R; §5.2).
- Fastest provable superlinear guard: Theorem S
  (`O(MnL^2 \cdot polylog(nL))`, absolute `C0 = 10 + log2 M` for fixed `M`;
  `O(nL^2)` instantiations at `C0 = 10` (doubled) and
  `C0 < 15` (`S_a`); `O(log L)`-`C0` for the full insertion
  neighbourhood).

### 9.3 What remains open (honest list)

- Full `(GUARD_BL)` (uniform over all `h > L`, absolute
  `C0`, `O(nL)`): open. The path through `(BL-GAP)` needs a
  truly global admissible statistic with normalized gap
  `>= sqrt(c_*u/N*(h))` — none is exhibited here.
- `(O3)` (exact `O(L)`-per-read likelihood evaluation with
  sign precision): open (imported). Theorem S avoids it by
  paying `O(L^2)` per `(rival, read)` with exact integers.
- Cross-length `(US)`, `X5(5)`, the score entropy term
  `H(q_S) - H(q_g)`: open (imported); any of them would
  upgrade some superlinear route but none is proved here.
- Close-pair normalized scale of insertion-LR (the `S_a`
  regime): open (no TV upper bound available).
- Milestone 2 / `X10'`: unchanged; composition3 Theorem
  3.1'' stays conditional. Theorem S does not compose into
  it (finite rival lists, superlinear work).

## 10. Finite verifier

`python3
docs/research/verify_506_full_read_global_guard.py`
(standard library only; 18 seconds; 55 exact checks; the two
lines marked MONTECARLO are seeded corroboration only).
Recorded output 2026-12-11 (all lines):

```
[ok] P: letter 0 frequency S=T=1/L (exact)
[ok] P: letter 1 frequency S=T=1/L (exact)
[ok] P: letter 2 frequency S=T=1/L (exact)
[ok] P: letter 3 frequency S=T=1/L (exact)
[ok] P: all pair laws agree at distances d and L-d, 1<=d<=8 (exact)
[ok] P: lifted size-3 shapes avoid C-C spacings at every j (exact)
[ok] P: lifted pattern law agrees at j=0 (exact)
[ok] P: lifted pattern law agrees at j=11 (exact)
[ok] P: lifted pattern law agrees at j=25 (exact)
[ok] A: anchor gap on (T,S_1) at L=6 is -24367/607500 (exact)
[ok] A: anchor gap on doubled (6,1) is -54929/810000 (exact)
[ok] R: aligned-C gap on (T,S_1) at L=6 is +59/1350 (exact)
[ok] R: aligned-C gap on doubled (6,1) is exactly 0 (exact)
[ok] R: anchor gap on doubled (7,2) is -24367/405000 (exact)
[ok] R: aligned-C gap on doubled (7,2) is -706643/12150000 (exact)
[info] anchor/doubled exact gaps confirmed; magnitudes: A-S1 L6 negative, A-dbl L6 negative, C-S1 L6 +59/1350, C-dbl L6 zero
[ok] I: |N(T)| = 16 single-insertion rotation classes at L=6 (exact)
[ok] I: insertion-LR event gap on (T,S_1) at L=6 is positive (exact)
[ok] I: insertion-LR event gap on doubled (6,1) is positive (exact)
[info] insertion-LR betas: S1 T=75967733/288000000 S=34358167/96000000; dbl T=75967733/288000000 S=1866749917/2592000000
[ok] I: shared-prefix/suffix match formula equals naive (12 exact spots)
[ok] I: neighbourhood naive 28830 vs shared 1861 lookups at L=30 (exact)
[ok] T: e^{12/5} partial sum (k<=5) exceeds 10, so ln10 < 12/5 (exact)
[ok] T: L(3+lnL) below c_B(L+1)^4*3/L at L=1000 (exact)
[ok] T: L(3+lnL) below c_B(L+1)^4*3/L at L=1000000 (exact)
[info] budget ratios: ['25500000000/143429429143', '304500000000000000/1000004000006000004000001']
[ok] F: (3u+1)/(u-2) <= 10 at u=4 (M=1 case, exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=5 (M=1 case, exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=6 (M=1 case, exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=10 (M=1 case, exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=100 (M=1 case, exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=1000 (M=1 case, exact)
[ok] F: (3u+1)/(u-2) <= 10 at u=1000000000 (M=1 case, exact)
[ok] F: e partial sum k<=7 is 13700/5040 (exact)
[ok] F: e < 13700/5040 + (9/8)/8! < 3 < 16, so e^{1/4} <= 2 (exact)
[ok] F: read law normalizes: sum_y Q_R(y) = 1 at L=3 (exact)
[ok] F: S_a rival count 24 < 32, so C0 < 15 (exact)
[ok] F: single-C insertion into g_221 is S_221 (exact)
[ok] F: doubled rival is longer (60 > L = 30) and M=1 gives C0=10 (exact)
[ok] F: S_{30,8} window C-counts {0:21, 1:18, 2:21} (exact)
[ok] F: S_{30,8} primitive, T primitive (exact)
[ok] G: c_{A^9} = 407 for every a (exact)
[ok] G: c_{C^9} = 967, c_{G^9} = 195 (exact)
[ok] G: rounded constants (407,966,195) parse (exact)
[ok] G: parse (SA,m2,m4) = (423,974,203) sums to L (exact)
[ok] G: spectrum margins all > 1/10, min = 333/3202 (exact)
[ok] G: split search matches uniquely at s=a for all 24 a (exact)
OK: 44 full-read-global-guard checks passed
[info] MONTECARLO anchor consist T=0.0680 S=0.0515 gap=-0.0165 (seeded)
[info] MONTECARLO insertion-LR event T=0.835 S=0.900 (seeded, n=200)
OK: 44 full-read-global-guard checks passed (excl. MONTECARLO info)
[ok] T2: 57*v5 = 45472/15 (exact)
[ok] T2: ln2 > 2/3 via atanh partial sum (exact)
[ok] T2: B=L scale below KL-necessary reads at L=1000 (exact)
[ok] T2: B=L scale below KL-necessary reads at L=1000000 (exact)
OK: 48 full-read-global-guard checks passed (T2 incl.)
[ok] N: T near-periodic primitive, fibre_total == 6 (exact)
[ok] N: S phase-slip primitive, fibre_total == 8 (exact)
[ok] N: letter-C frequency differs T=1/3 vs S=1/2 (exact)
[ok] N: anchor gap on NP pair is -10616598643/17496000000 (exact)
[ok] N: insertion-LR betas T=8357972731/69984000000 (exact)
[ok] N: insertion-LR betas S=23130968561/23328000000 (exact)
[ok] N: insertion-LR event gap on NP pair is positive (exact)
OK: 55 full-read-global-guard checks passed (N incl.)
```

The computations are evidence for the finite instances; the
all-parameter statements are the proofs and imports cited.
The final `OK` line counts only exact checks; the two
`[info] MONTECARLO` lines are labelled corroboration,
load-bearing for nothing.

## 11. Limitations

- Theorem P defeats `F_b^{pos}` (position-dependent fixed
  span), not all admissible statistics; global minima,
  likelihood statistics, vector-valued and joint-read guards
  are outside the class and not refuted here.
- Propositions A/R refute two specific global statistics by
  exact instance gaps; nearby variants (different halves,
  different votes, other refined coordinates) are not covered
  and remain open as constructions.
- Theorem S needs the rival list to contain the truth and
  pays `O(MnL^2 \cdot polylog(nL))`; it is not uniform over all `h > L` and
  does not compose into composition3 Theorem 3.1''.
- Lemma N uses the imported X5(2) pair and KL bound at
  `u = 3`; it clarifies the packet phrasing but adds no new
  lower bound.
- The near-periodic pair is one explicit small-scale
  instance (`L = 6`, `h = 8`); the `(AC)^500(CA)^500` regime
  at full scale is represented by mechanism (phase-slip
  halves defeat anchors; compositional shift favours
  insertion neighbours), not by an all-`L` theorem.
- No Lean, no milestone claim, no general `O(nL)` lower
  bound, no `(GUARD_BL)` refutation.

## Ledger

- **Question.** The packet's global-guard question: (a) a global
  `O(nL)` guard statistic of span `>= (L-2)/2` meeting
  `(GUARD_BL)` for every longer truth (four candidate ideas
  suggested), or (b) an exact obstruction for a precisely
  stated broad class plus the fastest provable superlinear
  guard, tested on `A^{L-1}C` vs `S_{L,b}`, the `S_a` family,
  and near-periodic-type words.
- **Result.** Route (b). Theorem P: every position-dependent
  span-`<=b` local mean has exactly zero gap on the doubled
  family (covers all fixed-alignment tables; diagonal
  extension to every `s(L) < (L-2)/2`). Anchor consistency
  has exact negative gaps on all four tested pairs. The
  refined aligned-`C` coordinate has exact gap `+59/1350`
  on `(T,S_1)` but exactly `0` on doubled `(6,1)` and exact
  negative gap on `(7,2)`. Insertion-LR separates the hard
  families (exact positive event gaps) but costs `O(nL^2)`
  proved (sharing lemma) with open close-pair scale.
  Two-pass inherits list-miss and adds nothing proved.
  Lemma N proves soundness at `B = L` scale impossible,
  fixing the packet phrasing to the audited `(GUARD_BL)`.
  Theorem S: finite-rival one-sided LR guard, `O(MnL^2 \cdot polylog)`,
  `C0 = 10 + log2 M` absolute for fixed `M` (`C0 = 10`
  doubled, `C0 < 15` on `S_a`, `O(log L)` for the full
  neighbourhood).
- **Epistemic class.** Analytical proofs from audited imports
  (Theorems P, S, Lemma N derivations) + exact bounded
  computation (53 checks; floats only in the labelled
  MONTECARLO block). No Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`;
  Definition P/V with `N*` comparator knowing `B` not `h`;
  audited `X5` items 1-4, audited polynomial bounds at
  `B <= 2L` (`u = 3`), audited Lemma 4.2 / spike /
  exact-match / membership / `WinSep` facts and the bl-gap
  four-case repair at their scopes; standard
  Hoeffding/Markov/Chernoff/Bretagnolle-Huber inequalities
  as stated; word-RAM with `Theta(log(nL+2))`-bit words.
- **Evidence.** Proofs in §§2-8;
  `verify_506_full_read_global_guard.py` (53 checks:
  position-dependent pair laws and lifted-shape avoidance at
  `(30,8)`; exact anchor/aligned-`C` gaps at `L = 6,7` and on
  the near-periodic pair; exact insertion-LR event gaps;
  sharing identities; budget inequalities; guard constants;
  `S_a` run arithmetic and 24-way split uniqueness; seeded
  corroboration).
- **Failed approaches.** `O(L)`-per-read all-neighbour
  likelihoods (proved `O(L^2)` with sharing; `O(L)` open,
  convolution-type). Fixed-alignment tables (exact zero by
  Theorem P). Anchor votes (wrong sign everywhere tested).
  Best-alignment refinements (zero/negative on doubled).
  Two-sided/two-pass rescues (list-miss; half reads; no
  proved gap). Soundness at `B = L` scale (Lemma N forbids
  it). Reading the `32`-member `S_a`-adjacent counts as the
  guard list (the list is the 24 truths, `M = 24`).
- **Recommended next packet.** Independent audit of this note
  (especially the Theorem P per-summand citation of the
  four-case repair, the Theorem S affinity/Cauchy-Schwarz
  step and `C0` chain, and the sharing-lemma interval
  decomposition). Then either (i) construct a truly global
  admissible `phi_g` for route (a) (span `>=(L-2)/2`
  somewhere is necessary; insertion-LR at `O(nL)` would do
  it); or (ii) resolve `(O3)` for branch-produced
  length-`L` candidates; or (iii) attack `(GUARD_BL)` with a
  joint-read or vector-valued `O(nL)` statistic with its
  exact separation analogue.
- **Branch and commit.**
  `research/506-s49-blglob-20261211`; this note and
  `verify_506_full_read_global_guard.py` are committed on it
  (signed commits in the branch history). Not merged.
