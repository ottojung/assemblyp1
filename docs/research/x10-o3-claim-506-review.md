# Independent audit of the O3-CLAIM packet (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit; PASS with repairs R-O3CL-1 and R-O3CL-2.** The
audited packet is [x10-o3-claim-506.md](x10-o3-claim-506.md) with
[verify_506_x10_o3_claim.py](verify_506_x10_o3_claim.py), on
`origin/research/506-s50-o3claim-20261222` (tip `02e75182`, research commit
`6cba9fac`, merged with `origin/optimal-noisy` `a9b5ae67`). Audit branch
`research/506-s50-o3claimaudit-20261222`, based on the packet branch with
`origin/optimal-noisy` merged in. The independent verifier is
[verify_506_x10_o3_claim_audit.py](verify_506_x10_o3_claim_audit.py), written
from scratch for this audit (no code shared with the packet verifier; standard
library only; exact integers; no randomness; no floating point in any
decision). Issue #506, milestone 2, exactly `eps = 1/20`, under the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded and milestone 2
is not complete.

The audit uses the imported results only at their audited scopes and in
repaired form: `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma
E-FIX, Lemma START-VANISH (R-O3KE-1, `q | d`), Theorem K-EDGE and Corollary
CLAIM-S-QK (R-O3KE), Corollary CLAIM-S-BAND (R-O3BD-1), Theorem D-ZERO
(R-O3SY-1, the **full** `D`-system), Theorem LOCUS-ZERO, and Corollary
Q2-COMPLETE / Theorem Z-RHO0 (R-O3ZG) in a remark only. `ID-CUT`, `LIMIT-Z`,
`E-FORCE`, `ROT-CLS-(1)` and `D-IND` are not used.

## 0. Verdicts

| # | Audited item | Verdict |
|---|---|---|
| 1 | The `g_1 < q` part of Claim S: exact statement, proof line by line, or the exact obstruction | **PASS** |
| 2 | The `q | k` case of Z-G-LOCUS in general: exact statement, proof (linear certificate) or exact refutation; every certificate coefficient | **PASS with repair** R-O3CL-1 |
| 3 | Every exact computation: rerun the packet verifier; recompute a meaningful part independently | **PASS with repairs** R-O3CL-1, R-O3CL-2 |
| 4 | Imports at audited scope in repaired form; no removed claim reintroduced | **PASS** |
| 5 | Failed approaches recorded, not used | **PASS** |
| 6 | Scope: O3 OPEN, E16 OPEN, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom/`sorry`/`admit` | **PASS** |
| 7 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, at least 10 further mutations | **PASS** |
| 8 | Gap-map update: accurate, labelled unaudited, no label upgraded | **PASS** |

AUDIT-STATUS: <<Independent audit `o3claimaudit-20261222` (2026-12-22), [x10-o3-claim-506-review.md](x10-o3-claim-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o3_claim_audit.py](verify_506_x10_o3_claim_audit.py), no shared code, standard library only, `OK` `307922` counted checks, `--mutate` `13` caught and `1` expected survivor, `16` further packet mutations with `10` caught and `6` explained survivors, `15` MB peak): item 1 **PASS** (the `g_1 < q` part of Claim S is proved: for `k >= q+1`, K-EDGE-STRAT extends K-EDGE to the stratum, and for `k < q`, CLAIM-S-LOW reduces the step-`q` E-system to the step-`g_1` one and applies the audited `q | k` result at `q' = g_1`; every proof line is re-derived and the case split is complete, with an independent scan `q <= 8`, `D0 <= 3`, all `rho`, all `k` giving `103690` stratum words and `22142` E-zero words with `0` failures); item 2 **PASS with repair** R-O3CL-1 (the `q | k` case at `L = G` is the audited `Z_G = locus(g_12)`, both certificates check out coefficient by coefficient (`cut_rho = -E_K`, `cut_rho = 2 sum E_s`), and the all-`L` strengthening is refuted exactly at `(2,2,17,2,16,01)` with `E_s = 0` for `s <= 13`, `cut_rho = 2` and `b = (-1,1,1,-1)` at `{0,1,17,18}`; the minimality scan is narrowed from "every admissible `L`" to the pinned `L <= G`); item 3 **PASS with repairs** R-O3CL-1, R-O3CL-2 (packet verifier rerun `OK`; my independent engine reproduces every packet pin -- `A 692`, `B 568`, `C 640`, `D 14` with `6` non-constant, `E 488/976`, `F 132/11470/622`, `G 36/600/72`, `H 408` -- and the `408` count is `(tuple, word)` evaluations, not triples); item 4 **PASS** (imports `TWO-ARC-CLASS`, `C2-FORM`/`C2-DEFECT`, the `E`-system, Lemma E-FIX, Lemma START-VANISH, Theorem K-EDGE, Corollary CLAIM-S-QK, Corollary CLAIM-S-BAND, Theorem D-ZERO, Theorem LOCUS-ZERO, Corollary Q2-COMPLETE and Theorem Z-RHO0 at their audited scopes in repaired form; `ID-CUT`, `LIMIT-Z`, `E-FORCE`, `ROT-CLS-(1)` and `D-IND` are not used; no removed claim reintroduced: `LIMIT-FORCE(1)` is false and rotation arguments were refuted at `q = 6`); item 5 **PASS** (the failed approaches are recorded in Sec 10 and none is retried); item 6 **PASS** (`O3` stays **OPEN**, `E16` stays **OPEN**, no leaf upgraded, milestone 2 not complete, exactly `eps = 1/20`, no new axiom, `sorry` or `admit`; Claim S is not a leaf); item 7 **PASS** (counts pinned, every block failure fatal through `check`/`main`, exact integer comparisons, non-vacuous; the verifier's own `9/9` mutations are caught and of `16` further mutations `10` are caught while `6` survivors are explained as semantically equivalent assertions on the scanned family); item 8 **PASS** (the O3/E16 entry is labelled `UNAUDITED` for the packet, upgrades no label -- `O3` and `E16` stay OPEN -- and this `AUDIT-STATUS` is appended); `O3` stays **OPEN**>>

## 1. Item 1: the `g_1 < q` part of Claim S (PASS)

**Exact statement.** Claim S ([x10-o3-kg-506.md](x10-o3-kg-506.md) Sec. 3.1,
after R-O3ID2-1): for every `c = 2` instance with `L = G` and every
`p in locus(g_1)` that is `E`-zero (`E_s = D_{s+q} - D_s = 0` for
`1 <= s <= G-q-1`), one has `b = 0`; equivalently
`Z_L ∩ locus(g_1) ⊆ locus(g_12)` by Theorem D-ZERO. The packet proves the
stronger statement over the whole `g_1`-subcube of the binary `q`-cube
(`p` need not have minimal period `q`), which is a legitimate strengthening:
in the genuine class `minperiod(p) = q`, and for `g_1 < q` the intersection
`locus(g_1) ∩ {minperiod = q}` is empty. The statement is not vacuous: the
`g_1`-subcube has `2^{g_1} >= 2` words.

**Line-by-line check.** I re-derived every new proof and find no gap.

- **Lemma SLIDE** (Sec. 3). `sum_{t<h} F_{s+tg}` telescopes to
  `D_{s+hg}-D_s = D_{s+q}-D_s` with `h = q/g`, `F_r = D_{r+g}-D_r`. No
  stratum hypothesis is used; the identity is exact for every `p`.
- **Lemma TAIL-VANISH-GEN** (Sec. 4.1). For `j = m-r` in the tail,
  `b_{m-r} = -Delta_{-r}` (using `G ≡ rho (mod q)` and `Delta` `q`-periodic);
  `w_{m-r-s} = p_{rho-r-s}`; the wrap `r <= s` gives
  `w_{m-r+s} = p_{rho+s-r} - Delta_{s-r}`, valid because `r+s <= m`
  (`r <= k`, `s <= K+q`, `q <= d`). The partial sums cancel to
  `-sum_r Delta_{-r}(p_{rho-r-s} + p_{s-r})`. The summand is `g`-periodic in
  `r` and `g | k`, so the sum is `(k/g)` full periods; with
  `F_g(a) = sum_{j<g} Delta_j p_{j-a} = R_g(a+rho) - R_g(a)` and `R_g`
  `g`-periodic and even, `F_g(s-rho) + F_g(-s) = 0`. Correct.
- **Lemma CROSS-GEN** (Sec. 4.2). `Q_TS` is empty (`j >= d` in the tail).
  For `s <= K`, `Q_ST` needs `j >= d+K-s >= d`, impossible for `j < d`.
  At `s = K+q`, `j in [d-q,d)` and `j+s < m` because `k >= q`; the position
  `x = j+s-d` lies in `[K,G)`, so `b_{j+s} = e_x = -Delta_{x-rho}` with
  `x-rho ≡ j (mod g)` (`g | q,d,k` and `K ≡ rho-k (mod q)`), hence
  `Q_ST = -sum_{j=d-q}^{d-1} Delta_j^2 = -cut_rho` (one full `q`-period of
  `Delta^2`). Correct. I verified the range claim `j < m-s = d+k-q`: for
  `k >= q` this is `>= d`, so the written range `[d-q,d)` is exact. (At
  `k < q` the range is strictly smaller and the lemma is false as stated:
  e.g. `q = 4, d = 4, G = 25, k = 2, p = 0101` has `Q_ST = -2` but
  `cut_rho = 4`. The packet only states and uses the lemma for `k >= q`, so
  nothing is lost; this is why the `k >= q` hypothesis is essential.)
- **Theorem K-EDGE-STRAT** (Sec. 4.3). START-VANISH (`q | d`, `k >= q`,
  every `q`-periodic `p`) plus TAIL-VANISH-GEN plus CROSS-GEN gives all six
  pieces: `D_s = 0` for `1 <= s <= K`, and `D_{K+q} = -cut_rho`. The
  assembly uses exactly the audited block split and no case is missing.
- **Corollary CLAIM-S-EDGE** (Sec. 4.4). `k >= q+1` gives
  `1 <= K <= G-q-1`, so `E_K = D_{K+q}-D_K = -cut_rho` is in the `E`-system;
  `cut_rho = 0` forces `minperiod(p) | rho` and, with `minperiod(p) | g_1`,
  `Delta = 0`, so `e = 0` on `[K,G)` and `b = 0`. Correct. (The argument does
  not need `G > 5d`; the hypothesis is only stronger.)
- **Theorem CLAIM-S-LOW** (Sec. 5). For `2 <= g < q` and `k < q`, Lemma
  SLIDE gives `E_s - E_{s+g} = F_s - F_{s+q}` for
  `s <= G-q-g-1`; K-EDGE at `q' = g` (legitimate: `d` is a multiple of `g`,
  `k` is a positive multiple of `g` with `k < G`) gives `F_r = 0` for
  `r <= K-g`; `K-g >= G-q-g > 3q > q-1`; and the periodicity propagates the
  zeros to every `r <= G-g-1` because the step `r0+(j+1)q <= r` keeps the
  lower index inside the range. Finally CLAIM-S-QK at `q' = g` (for
  `k >= 2g`) or CLAIM-S-BAND at `q' = g` (for `k = g`, using
  `G > 5d >= 5g > 3g-1`) gives `b = 0`. Both applications have their
  hypotheses (`G > 5d`, `k` a multiple of `g`, `k < G`, the `E`-zero system
  at `q' = g`). Correct.
- **Theorem CLAIM-S** (Sec. 6). The case split is complete:
  `g = 1` trivial; `g = q` audited (CLAIM-S-QK for `k >= 2q`, CLAIM-S-BAND
  for `k = q`); `2 <= g < q` gives `k` not a multiple of `q`, hence either
  `k >= q+1` (CLAIM-S-EDGE) or `k < q` (CLAIM-S-LOW). No circularity: the
  audited results used at `q' = g` do not depend on Claim S.

**Independent computation.** My own engine (explicit word lists, the
`C2-DEFECT` formula checked against the definitional ordered-pair count) is
the committed one; a vectorized engine of mine (integer arrays, the same
formula, cross-checked against it at `658` coordinates with `0` mismatches)
scans a different and wider family than the packet: `q <= 8`, `D0 <= 3`,
`T in {5,6,7,8}`, every `rho`, every `k`, every stratum word --
`5306` instances, `103690` stratum words, `22142` `E`-zero words and `0`
failures of `b = 0` or `cut_rho = 0`. A separate edge probe at the smallest
O3 regime `G = 5d+1..5d+q` and `k = G-1` gives `12656` K-EDGE-STRAT checks
and `4768` `E`-zero Claim S words with `0` failures. The committed verifier
pins `384` Claim S instances (`3272` words, `1524` `E`-zero), the low-`g`
chain (`160` cases, `104` `E`-zero, `3712` propagation steps) and
`82968` K-EDGE-STRAT lags.

## 2. Item 2: the `q | k` case of Z-G-LOCUS (PASS with repair R-O3CL-1)

**Exact statement at `L = G`.** For `q >= 2`, `d = q D0`, `G > 5d`, `k` a
positive multiple of `q` with `k < G`, and
`Z_G = {p in {0,1}^q : E_s(p) = 0, 1 <= s <= G-q-1}`, one has
`Z_G = locus(g_12) = locus(gcd(q,G))`. This is the audited combination of
Corollary CLAIM-S-QK (`Z_G <= {b = 0}`), Theorem D-ZERO
(`{b = 0} = locus(g_12)`) and Theorem LOCUS-ZERO
(`locus(g_12) <= Z_G`), with the `k = q` case from CLAIM-S-BAND. The
statement is correctly labelled as an import at its audited scope; the
equality `locus(g_12) = locus(gcd(q,G))` uses `q | k`.

**Linear certificates, coefficient by coefficient.** At `L = G`, `q | k`,
`rho = G mod q`:
`cut_rho = -E_K = D_K - D_{K+q}` for `k >= 2q` (K-EDGE: `D_K = 0`,
`D_{K+q} = -cut_rho`), and
`cut_rho = 2 sum_{s=K-q+1}^{G-q-1} E_s` for `k = q` (BAND-GEN). Both are
single-coefficient statements (`-1` on `E_K`; `2` on each band form) and I
checked them exactly: on a wider family (`q <= 7`, `D0 <= 3`, four `T`,
every `rho`, every multiple `k` of `q`) the zero-set equivalence
`E-zero <=> cut_rho = 0 <=> b = 0` holds at `654` instances / `37920` words
(`5940` `E`-zero, `31980` with nonzero cut), the single-form certificate at
`32028` evaluations and the band certificate at `5892`, all with `0`
failures. The committed verifier pins `784` single-form and `168` band
evaluations.

**The all-`L` strengthening is refuted exactly.** At
`(q,d,G,k,L,p) = (2,2,17,2,16,01)`: `m = 19`, `5m = 95 < 96 = 6L`,
`L <= m`, `rho = 1`, `g_12 = 1`, `minperiod(p) = q = 2`; I reproduce
`E_s(p) = 0` for every `1 <= s <= 13`, `cut_rho = 2`, and `b` supported at
`{0,1,17,18}` with values `(-1,1,1,-1)`. So `p in Z_L` but
`p not in locus(g_12)`, and the all-`L` strengthening is false while the
`L = G` statement is untouched. This is the exact refutation requested, and
it also shows `q = 2` is not exempt.

**Repair R-O3CL-1 (dated 2026-12-22).** The minimality sentence said "every
admissible `L`", but the packet verifier's scan is `L <= G` only. The
sentence is narrowed to the pinned family in the note. The claim itself is
not false: my audit verifier scans every admissible `L <= m` as well
(`1344` evaluated word instances, `768` `E`-zero) and also finds no witness
for `G < 17`. The repair concerns what is pinned, not the mathematics.

## 3. Item 3: exact computations (PASS with repairs R-O3CL-1, R-O3CL-2)

**Packet verifier rerun.** `python3 docs/research/verify_506_x10_o3_claim.py`
prints `OK [692, 568, 640, 14, 976, 11470, 36, 1]` in `1.45` s, and
`--mutate` prints `OK mutations 9/9`. Peak RSS is `12.4` MB. Every count is
asserted against a literal pin in `PINS`.

**Independent recomputation.** My verifier
[verify_506_x10_o3_claim_audit.py](verify_506_x10_o3_claim_audit.py) is
written from scratch (bit-mask engine, explicitly built words, the defect
formula plus the definitional `2m`-circle count, hand-written block sums) and
prints `OK` `307922` counted checks with its own pins:
`engine 4528`, `slide 704`, `tailcross/tail/split 52606`, `cross 41702`,
`kedgestrat 609` instances / `82968` lags / `3968` edges / `1450` nonzero
cuts, `claim 384` instances / `3272` words / `1524` `E`-zero,
`low 160` cases / `104` `E`-zero / `3712` steps, `cert 51` instances /
`952` words / `352` `E`-zero / `600` nonzero cuts / `784` single /
`168` band, `witness 1344` evaluated words / `768` `E`-zero. It runs in
`3.4` s with `15` MB peak.

**Reproduction of the packet's pins with my engine.** Independent code gives
the same values: `B 568`, `C 640`, `D 14` (`6` non-constant, e.g.
`(q,p) = (8,85)`), `E 488` instances / `976` `E`-zero, `F 132` instances /
`11470` lags / `622` nonzero cuts, `G 36` instances / `600` nonzero cuts /
`72` `E`-zero, `H 408` evaluated words for `L <= G` (and `1344`/`768` for
`L <= m`); `A 692` is the hand sum `28+88+240+336` of `m 2^q` over the four
instances.

**Repair R-O3CL-2 (dated 2026-12-22).** The note described the `408` count as
"evaluated triples"; it counts `(tuple, word)` evaluations. The wording is
narrowed in the note.

## 4. Item 4: imports at audited scope (PASS)

Every imported statement is used at its audited scope and in repaired form:

- `TWO-ARC-CLASS`, `C2-FORM`, `C2-DEFECT`, the `E`-system and Lemma E-FIX:
  the `c = 2` normal form `m`, `d`, `G = m-d`, `q | d`, `w = p^m`.
- Lemma START-VANISH: used only with `q | d` and `k >= q` (R-O3KE-1);
  applied at `q` in K-EDGE-STRAT (where `d = q D0`) and nowhere else.
- Theorem K-EDGE and Corollary CLAIM-S-QK (R-O3KE): applied at `q' = g`
  with `d` a multiple of `g`, `k` a multiple of `g`, `k < G`; CLAIM-S-QK
  only for `k >= 2g`.
- Corollary CLAIM-S-BAND (R-O3BD-1): applied at `q' = g` only for `k = g`,
  with `G > 5d` and `G >= 2k+g-1` discharged by `G > 5d >= 5g > 3g-1`.
- Theorem D-ZERO (R-O3SY-1): only the audited **full** `D`-system form
  `{b = 0} = locus(g_12)`, never the restricted system `1..G-1`
  (R-O3SY-1's counterexample `(5,5,6,3,13)` is not touched).
- Theorem LOCUS-ZERO: `locus(g_12) <= Z_L` at `L = G`.
- Corollary Q2-COMPLETE and Theorem Z-RHO0 (R-O3ZG): mentioned in a remark
  only, not used in any proof.

**No removed claim reintroduced.** The proofs use none of: `LIMIT-FORCE(1)`
(recorded false, R-O3RZ), rotation arguments (refuted at `q = 6`, R-O3SY),
`ID-CUT` (a conjecture in R-O3ID-1/R-O3SB-6/R-O3IC-2), `LIMIT-Z`,
`E-FORCE`, `ROT-CLS-(1)`, `D-IND`, the pure cone argument, plain reversal or
form permutations, the fixed-instance span or the `d`-step periodicity.
They appear only in the "not used" lists and in Sec 10.

## 5. Item 5: failed approaches (PASS)

Sec 10 records the failed approaches and states "None retried": rotation
arguments, the ideal-membership reduction, plain reversal and form
permutations, the pure cone argument, both cuts from `ID-CUT`,
`LIMIT-FORCE(1)`, the fixed-instance span, the `d`-step periodicity, and the
direct "`e = 0` on the stratum" argument. I checked that none is used in
Secs. 3-7. The one argument that is used and could be confused with a failed
one is `e = -Delta(x-rho)` on `[K,G)`, which is the *refutation* of the
direct `e = 0` route and is used only with `Delta = 0`.

## 6. Item 6: scope (PASS)

The packet stays at exactly `eps = 1/20`, `c = 2`, `L = G`, `G > 5d`,
unknown length `h >= L >= 2`, estimator knowing neither `h` nor `B`, target
`N_A <= C N*` uniformly in `B >= L`, `0 < delta <= 1/8`, worst-case `O(nL)`.
It proves no estimator, no lower bound, no runtime bound and no milestone
completion. `O3` stays **OPEN**, `E16` stays **OPEN**, no leaf is upgraded,
and milestone 2 is not complete. Claim S is a stratum statement, not a leaf.
There is no Lean change in the packet commit (`docs/research` only), hence no
new axiom, `sorry` or `admit`; `c = 3` is not started.

## 7. Item 7: the verifier (PASS)

**Properties checked.**
- Counts pinned: every block count (and every scanned family total) is
  asserted against a literal pin in `PINS`; I did not find an unpinned
  decision quantity.
- Fatal failures: `check` raises `CheckError`; `main` has no handler in the
  default mode, so any block failure aborts with a nonzero exit.
- Exact arithmetic: integer comparisons throughout (`bit`, `cut`,
  `minperiod`, `Dlist`, `Ddefinitional`); no floating point and no
  randomness.
- Non-vacuity: the `14` `E`-zero words of block D include `6` non-constant
  ones; block E counts `976` `E`-zero words over `488` instances; blocks F
  and G have thousands of nonzero-cut words; the pins are all positive.

**Further mutations.** Beyond its own `9/9`, I ran `16` textual mutations of
the packet verifier as a black box (each applied to a temporary copy; a
mutation is "caught" when the mutated verifier exits nonzero). `10` are
caught: pin `A`, pin `E`, the bit engine, `cut` shifted, the slide range,
the `E`-zero range in block E, the `K` range in block F, the edge index, the
witness `L` made inadmissible, and the minimality scan extended to `L <= m`
(caught by the `H_small` pin). `6` survive and are explained, not missed
failures:
- `F_period` (`F[s] == F[s+g]` for `F[s] == F[s+q]`): after the chain `F` is
  identically zero on every `E`-zero word, so every in-range period variant
  is true; the mutation changes a proof step, not a checkable statement.
- `cert_split` (`if k >= 2q` to `if k >= q`): at `k = q` both the single-form
  certificate `cut_rho = -E_K` and the band certificate are true identities,
  so the branch split is not semantically distinguishable.
- `witness_word` (`p = 01` to `p = 10`): the packet checks only `b != 0`, and
  the complementary word has the same `E`-zero set and `cut_rho` with `b`
  negated; the exact witness word is not pinned (my verifier pins the exact
  `b` support and catches this mutation).
- `claim_drop_stratum`: in the scanned family every `E`-zero word already
  lies in the stratum (my wider family: `1524/1524`), so dropping the
  stratum restriction changes nothing there.
- `claim_weak_conj` (`and` to `or`) and `cert_zero_only` (dropping `bzero`
  from a chained equivalence): on `E`-zero words `b = 0` and `cut_rho = 0`
  are equivalent, so the weakened assertions are equivalent on the family.
These survivors are limitations of statement-level mutation on a true
theorem, not verifier defects; the exact witness and the stratum are pinned
by my independent verifier and by the wider family.

## 8. Item 8: gap-map update (PASS)

The O3/E16 entry's packet paragraph is labelled `UNAUDITED`, quotes the
verifier's default counts, `9/9` mutations and memory, and upgrades no
label: `O3` stays **OPEN** and `E16` stays **OPEN**. The figures are accurate
(`[692, 568, 640, 14, 976, 11470, 36, 1]`, `9/9`, `1.45` s, `12.4` MB). Its
"every admissible `L`" phrase inherits R-O3CL-1; the note is repaired and
this `AUDIT-STATUS` records it. E16's `AUDIT` field now cites this review's
§0 and the appended `AUDIT-STATUS`, so
`python3 docs/research/verify_506_m2_gap_map.py` prints `OK`.

## Epistemic summary

**Proved (analytical, new here and correct).** Lemma SLIDE,
Lemma TAIL-VANISH-GEN, Lemma CROSS-GEN (for `k >= q`), Theorem
K-EDGE-STRAT, Corollary CLAIM-S-EDGE, Theorem CLAIM-S-LOW and
**Theorem CLAIM-S** (all `g_1`, using the audited `q | k` case).

**Imported, audited at stated scope.** `TWO-ARC-CLASS`, `C2-FORM`,
`C2-DEFECT`, the `E`-system, Lemma E-FIX, Lemma START-VANISH,
Theorem K-EDGE, Corollary CLAIM-S-QK, Corollary CLAIM-S-BAND,
Theorem D-ZERO, Theorem LOCUS-ZERO, Corollary Q2-COMPLETE, Theorem Z-RHO0.

**Computed exact (complete only for stated ranges).** The packet scans and
the independent audit scans; the exact all-`L` witness `(2,2,17,2,16,01)`.

**Open / unchanged.** `Z-G-LOCUS` at `L = G` for `q ∤ k`, `Z-UNION` for
`L < G`, the `L < G` symmetry, `E-FORCE` for `rho != 0`, `ROT-CLS-(1)` for
`h >= 2d`, `O3` proper, `c = 3`.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3CL-1..R-O3CL-2 (`O3` stays OPEN, `E16` stays OPEN, no leaf upgraded, milestone 2 not complete).**
