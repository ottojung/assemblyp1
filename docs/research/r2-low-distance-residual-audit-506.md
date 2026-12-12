# Independent audit of the R2 low-distance residual note (#506 milestone 2)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2l4audit-20261212`, based on `origin/optimal-noisy` at
`e18cebbe`. The auditor wrote neither the audited note nor its verifier nor
the repair commit. Exactly `epsilon = 1/20` throughout; no other noise rate
is considered. No Lean, no manuscript change, no milestone completion;
milestone 2 and full `X8'` remain open.

Audited objects, fetched from `origin/research/506-s49-r2low4-20261212` at
`c2d1569f` (base `origin/optimal-noisy` at `0921f1da`):

* `docs/research/r2-low-distance-residual-506.md` (added in `56ff5e3`,
  strengthened in `c2d1569`);
* `docs/research/verify_506_r2_low_distance_residual.py`;
* the repair commit `e8208697` ("Apply the R2 low-distance final audit's
  display repairs"), which edits `r2-low-distance-final-506.md`,
  `r2-low-distance-next-506.md`,
  `verify_506_r2_low_distance_final.py` and
  `verify_506_r2_low_distance_next.py`.

The audited branch was not edited. Context read on `origin/optimal-noisy`
(newest tip `e18cebbe`): [r2-low-distance-next-506.md](r2-low-distance-next-506.md)
with [r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) with
[r2-low-distance-final-audit-506.md](r2-low-distance-final-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
the `F_L`/`Clust`/`LenCert`/P3 sources cited by the note, and the scope lock
in [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite verifier:
[verify_506_r2_low_distance_residual_audit.py](verify_506_r2_low_distance_residual_audit.py)
(standard library only; exact integer/`Fraction` arithmetic; no Monte Carlo;
it imports neither the audited verifier nor any shipped verifier and
reimplements the definitions from the note text; 223 exact checks, about
5 s).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | `e8208697` matches the final audit's six repairs; both repaired verifiers run and are exact | **PASS** (Sec. 1): all six applied, no new claim. One location correction: the `6.34` occurrence repaired is in the *final* note, not the next note as the audit's repair 2 says. Both verifiers pass. |
| 2 | Explicit `U,V` at `L=400`, `|U|=|V|=480`: `C_506` and `R2`, singleton fibre, equal cyclic `k`-mer counts `k<=3`, different `400`-spectra | **PASS** (Sec. 2): independently recomputed from the definitions, including the singleton-fibre test. |
| 3 | lcm quantisation lemma; `480/488` pair with `h_S/gcd = 60` | **PASS for the lemma and for every listed property of the pair** (Sec. 3), with two corrections: the sentence "the first possibly differing pattern size is at least 4" is **FALSE** (a lag-3 pair frequency already differs, so Corollary 4.2 applies at size `k=2`), and the "ratio unbounded" sentence is not proved. |
| 4 | `F_L` result `C(q_{F_L},q_T) >= (3/16)/h_T^2` for non-rotation `T` with `F_L`'s letter frequencies | **PASS** (Sec. 4): hypotheses, case split and constants re-derived; the imported Lemma 5.5 and Theorem 4.4 are at their audited scopes. |
| 5 | `(LOW-ML'-ALG)` obstructions stated as obstructions only; fastest proved methods and conditions | **PASS with a minor table caveat** (Sec. 5): the text is obstruction-only and explicitly not impossibility; P3, `LenCert`, candidate counts and the two conditional enumeration rows check. The general enumeration row should repeat that the trivial-verifier packaging violates the `O(nL)` work clause (the final note says so). |
| 6 | Verifier runs, exact where claimed; merge safety | **Verifier: runs and is exact, but one claimed finite result is wrong.** Block E does not enumerate `C_506`: it keeps only primitive words whose `(L-1)`-mer graph is a single cycle. Under the stated definition the true minima are `413/1125` (L=2) and `24367/36000` (L=3), not `413/225` and `24241/13500`, and the derived `C*maxh^2 >= 3/2` fails (Sec. 6). **Merge safety: PASS** (clean `merge-tree` into `e18cebbe`, 3 commits, 0 merge commits). |

No error was found in the note's proved main statements (Lemma 4.1,
Corollary 4.2, Theorem 4.5, Proposition 7.1) or in its explicit pairs. The
findings are in a finite-evidence claim and in one consequence remark.

## 1. Item 1: the repairs of `e8208697`

Repair requests from `r2-low-distance-final-audit-506.md` Sec. 9, and the
state at `c2d1569f`:

1. **Holder direction.** Request: keep `BC_s(fine) <= BC_s(coarse)` and do
   not restore the audit's `>=`. Applied: the next note keeps
   `BC_s(fine) <= BC_s(coarse)` (line 839); the only edit is that the
   counterexample is now attributed to "the earlier audit" rather than to the
   final verifier. The final note's meta-discussion keeps the same direction.
2. **Second pruning constant and the pre-seed endpoint.** Request: the
   second constant is `6+8/5-log2 3 = 6.015...`, not `6.34`; the next
   verifier's second integer form should be `400^10 <= 3^5 2^371`. Applied:
   `r2-low-distance-final-506.md` now displays `6.015` (and says the earlier
   `6.34` was loose but valid); `verify_506_r2_low_distance_next.py` line 131
   is `check(400 ** 10 <= 3 ** 5 * 2 ** 371, ...)`. I checked the exact
   equivalence with the displayed exponent form and that the old form
   `(20*400^2)^5 2^8 <= 2^409` is strictly weaker
   (`2^401/20^5 > 3^5 2^371`; verifier block F). **Correction to the audit's
   wording:** the `6.34` occurrence was in the final note, not in the next
   note (the next note never contains `6.34`; `git show e8208697^:` and
   `:` agree). The repair itself is at the right place.
3. **`alpha'`.** Request: `alpha' >= alpha0 + 1/L`. Applied in the final
   note, Theorem 3.2's proof, with "equality is possible when `23L/100` is an
   integer".
4. **Obstruction text.** Request: replace `#C >= L/30` by a true lower-tail
   constant and label the SNR figure heuristic. Applied: `#C >= L/100` w.h.p.
   under `F_L`, with `E #C = L/60 + 14/15`, and "the heuristic
   signal-to-noise figure ... is a heuristic, not an exact computation".
   The mean is exact: with `F_L` letter frequencies `(2L-4,2,1,1)` over `2L`,
   `L * P(Y_0=C) = L/60 + 14/15` (verifier block F).
5. **Final verifier.** Request: use `count_S != count_T` for `m=1`, drop or
   justify the `check(True)` lines, and fix the reported count. Applied:
   the `m=1` check is now `lagcount(S,...) != lagcount(T,...)`, the three
   `check(True)` executions are gone, and the closing line reports
   `CHECKS - 2` exact checks plus 2 labelled Monte Carlo checks. Running it
   gives `r2-low-distance-final checks passed (1201 exact checks + 2 labelled
   Monte Carlo sanity checks)`.
6. **Next note header.** Request: the final note covers all block
   alternatives, `m=1` included. Applied: "for all block alternatives of
   Lemma 5.5 (`m = 1` included)".

Both repaired verifiers run:

```
python3 docs/research/verify_506_r2_low_distance_final.py
  -> r2-low-distance-final checks passed (1201 exact checks + 2 labelled Monte Carlo sanity checks)
python3 docs/research/verify_506_r2_low_distance_next.py
  -> r2-low-distance-next checks passed (171 exact checks + labelled Monte Carlo)
```

Every check in the final verifier except the two labelled Monte Carlo sanity
checks uses `int`/`Fraction`; the next verifier labels its Monte Carlo block.

## 2. Item 2: the explicit equal-length pair

**Proposition 3.2.** `U = X R`, `V = Y R` with `X = AACACCAC`,
`Y = AACCACAC`, `|R| = 472`, `L = 400`. Independent recomputation
(verifier block A):

| Property | Result |
|---|---|
| `|U| = |V| = 480`, `|R| = 472` | holds |
| `X[:2]=Y[:2]`, `X[-2:]=Y[-2:]`, `X,Y` cyclic 3-abelian equivalent | holds |
| `M_k(U) = M_k(V)` for `k=1,2,3` (cyclic `k`-mer multisets) | holds |
| `M_400(U) != M_400(V)` | holds |
| `V` not a rotation of `U` (`canon` differs) | holds |
| `U,V` primitive | holds |
| 480 distinct `399`-mers, and the `399`-mer graph has in=out=1 and is connected, hence a single cycle (singleton fibre) | holds for both |
| `480 = ceil(6*400/5)` and `480^2*3136^400 < 400^2*3307^400` (`R2`) | holds for both |

The singleton-fibre implication is exact: a directed graph with in=out=1 at
every vertex and connected is one cycle, so its Euler circuit is unique up to
rotation. The note's read-law argument is also correct: `K` is invertible, so
`q_U = q_V` would force the uniform window laws, hence the `400`-spectra, to
be equal. This pair answers the consecutive-`k`-mer marginal question
negatively; it does not address the all-offset residual (the note says so in
Sec. 5).

## 3. Item 3: lcm quantisation and the 480/488 pair

**Lemma 4.1 (PROVED, correct).** If
`c_W(P)/h_S != c_{W'}(P)/h_T`, then the numerator
`c_W h_T - c_{W'} h_S` is a non-zero integer multiple of
`g = gcd(h_S,h_T)`, so the difference is at least `g/(h_S h_T) = 1/lcm`.
Verifier block C checks the divisibility and the bound on exact instances
(including `1/480` vs `1/488`, where `1/29280` is attained).

**Corollary 4.2.** The proof is correct in substance. One display slack: for
a pattern with offsets `0=d_0<...<d_{k-1}`, the number of starts is
`N = L-d_{k-1} <= L-k+1`, so the line `Delta >= (L-k+1) lambda^k/lcm` is not
literally derived for a gapped pattern. The conclusion still holds, since
`C >= lambda^{2k}/(4 lcm^2) >= lambda^{2k}/(8 lcm^2)` directly.

**Proposition 4.3.** `U2` (480) and `V2` (488). Independent recomputation
(verifier block B):

* `gcd(480,488) = 8`, `480/8 = 60`, `488/8 = 61`, `lcm = 29280`;
* `freq_k(U2) = freq_k(V2)` exactly for `k=1,2,3`;
* the common `3`-mer count vector is `60` copies of `W = AACACCAC`'s (resp.
  `61`), with `W` having 8 cyclic `3`-mers -- this construction step is
  *not* checked by the audited verifier;
* both primitive, all `399`-mers distinct with a single-cycle graph
  (singleton fibre), both in `R2`;
* for every pattern at `k=4,5,6`, every non-zero frequency difference is at
  least `1/29280` (minimum seen: `1/1464`, `1/2440`, `7/29280`).

**Correction A (minor, FALSE remark).** The note says "The first possibly
differing pattern size is at least `4`, so Corollary 4.2 does not apply at
size `<= 3`". In the all-offset sense used by Corollary 4.2 and Theorem 5.2,
the pair already has differing lag-pair frequencies at lag `d=3`
(e.g. `(C,A)`: `101/480` vs `51/244`), while all letter frequencies agree.
So the first differing pattern size is `2` and Corollary 4.2 applies with
`k=2`, giving `lambda^4/(8 lcm^2) ~ 1.1*10^{-10}` against
`1/h_T^2 ~ 4.2*10^{-6}`. The qualitative lcm-loss conclusion is unchanged;
only the displayed exponent is wrong.

**Correction B (unproved sentence).** The short answer says "the ratio is
unbounded already against the fixed V". Only the single pair with
`h_S/gcd = 60` is proved. Scaling the `60`-fold Euler circuit to `60t` copies
would give `h_S/gcd = 60t` against `V` for `t` coprime to `61` only if the
scaled word is still in `C_506` (singleton fibre), which is not shown; the
scaled spectrum is shared by powers of the original circuit. I do not count
this as proved.

## 4. Item 4: the `F_L` theorem

**Theorem 4.5.** `L >= 400`, `T in C_506`, `h = |T|`, `T` not a rotation of
`F_L`, and `T` has `F_L`'s letter frequencies. Then
`C(q_{F_L},q_T) >= (3/16)/h^2`.

Re-derived:

* `F_L = A^{L-1} C G T A^{L-3} C` has length `2L` and letter counts
  `(2L-4,2,1,1)` for `(A,C,G,T)`; `freq_G = 1/(2L)`, so equal letter
  frequencies force `h = 2Lm` with `m = count_G(T) >= 1` an integer.
* **Case 1 (all lag-1 pair frequencies agree).** Lemma 5.5 of the next note
  (audited scope) classifies `T` as `m` blocks `CGT A^{a_i} C A^{b_i}`; the
  final note's Theorem 4.4 gives `C >= (3/16)/h_T^2` for every block
  alternative, `m=1` included.
* **Case 2 (some lag-1 pair differs).** For the pair statistic at offsets
  `(0,1)`, `N = L-1`; the `|J|<=1` mean terms cancel because letters agree,
  and `Delta = N lambda^2 |freq_F - freq_T|`. Since
  `|freq_F - freq_T| = |m c_F - c_T|/h >= 1/h` (a non-zero integer over
  `h = 2Lm`), Lemma 4.1 (final note) gives `A <= N^2/4`, and the audited
  `Clust` Lemma 5.2 gives
  `C >= Delta^2/(16A) >= lambda^4/(4h^2) >= (3/16)/h^2`
  (`lambda^4/4 = 9604/50625`, `9604*16 = 153664 >= 3*50625 = 151875`).
* The case split is exhaustive: a first difference at a trinucleotide
  implies all pair frequencies agree, hence Case 1.

No gap found. The hypothesis `T in C_506` is used only in Case 1 (to exclude
`T = F_L^m` through Lemma 5.5/Theorem 4.4).

## 5. Item 5: `(LOW-ML'-ALG)`

The note's language is consistently obstruction-only: "These are failed
constructions, not impossibility proofs", "(LOW-ML'-ALG) branch itself
remains open, neither proved nor refuted". The four obstructions check
against the sources:

* (a) `STRUCT`'s tag check is only the shared core (`c = spectrum(g)`);
  Definition V in composition3 explicitly assumes no soundness of
  `VERIFY_u`, and P3 returns a word, not a certificate. Correct.
* (b) A payload verifier would need `(P-sound)` for every truth, which P3's
  bounded-defect `h`-correctness does not supply. Correct as an obstruction.
* (c) The bounded-defect class has `Theta(Bcap^{Q+1})` words, i.e.
  `(nL)^{5/4}` at `Bcap = Theta((nL)^{1/4})` for `Q=4`; exact ML enumeration
  exceeds `O(nL)` and no `O(nL)` optimizer is proved. Correct arithmetic
  (verifier block G).
* (d) `LenCert` certifies length only (`O(nL)` at `65536 B^4 t/L` reads,
  `L >= 2^40`, `h <= L^2`). Correct.

The fastest-method rows match the final note: P3 is `O_Q(nL+L)` at
`n >= C_Q h^4 t/L` for fixed `Q` (decoder only, no certificate); enumeration
ML is `O(4^{Bcap} n Bcap L)` (conditional on `(LOW-D)`) and
`O(4^h n h L)` at certified `(C1)` length (conditional on `(LOW-D-C1)`);
dense-split P1 is `O(nL+L)` at exponential sample scale, not competitive.
**Minor caveat:** the general enumeration row says
"(P-complete)+(P-sound) conditional on `(LOW-D)`" but a trivial accept-all
verifier fails the `O(nL)` work clause of Definition P, so it is not a
Definition-P branch; the final note states this explicitly, the residual
note's row only implies it through the work column. The word "fastest"
should be read as "fastest competitive method at the proved scales"; P3 is
faster in work but is a decoder only.

## 6. Item 6: verifier exactness and merge safety

### 6.1 All verifiers run

| Verifier | Result |
|---|---|
| audited `verify_506_r2_low_distance_residual.py` | `r2-low-distance-residual checks passed (667 exact checks)`, ~4.6 s |
| repaired `verify_506_r2_low_distance_final.py` | `... (1201 exact checks + 2 labelled Monte Carlo sanity checks)`, ~1.1 s |
| repaired `verify_506_r2_low_distance_next.py` | `... (171 exact checks + labelled Monte Carlo)`, ~1.8 s |
| independent audit verifier | `... audit checks passed (223 exact checks)`, ~5 s |

The residual verifier's checks are exact (`int`/`Fraction`; `float` only in
a print); no Monte Carlo.

### 6.2 The finite TV block does not enumerate `C_506`

`C_506` is defined as primitive circular words whose own-length `L`-spectrum
fibre is a singleton: "the multiset of the `h` length-`L` windows determines
`S` up to rotation" (composition3 Sec. 1.1, and the de Bruijn theorem proof
in count-one-witness-profiles speaks of *any* length-`G` word). The fibre is
therefore over all circular words of length `h`, primitive or not.

Block E instead groups only **primitive** words (`if not primitive(w):
continue`), and keeps only those passing `unique_euler_circuit`, i.e. whose
`(L-1)`-mer graph has in=out=1. That is a sufficient condition for the
singleton fibre, not a necessary one, so the block enumerates a strict
subset of `C_506`. Concretely, at `L=2` it finds 20 rotation classes; the
definition gives 640 for lengths `2..6`. The audited values `413/225` and
`24241/13500` are minima over that subset, not over `C_506`.

Exact recomputation under the definition (independent integer arithmetic;
verifier block E):

| Reading of the fibre | `L=2`, `|S|<=6` | `L=3`, `|S|<=5` |
|---|---|---|
| Audited block E (primitive + single-cycle graph) | 20 classes, `413/225 = 1.8355...` | 188 classes, `24241/13500 = 1.7956...` |
| Definition (all words), this audit | 640 classes, **`413/1125 = 0.3671...`** | 284 classes, **`24367/36000 = 0.6768...`** |
| Primitive-only fibre (for comparison) | 652 classes, **`0`** (`AAC` vs `AAACAC`) | `24367/36000` |

The claimed consequence `C*maxh^2 >= 3/2` from Proposition 7.1 fails at the
true minima: `(413/1125)^2/2 ~ 0.0674` and
`(24367/36000)^2/2 ~ 0.2291`. The verifier also only checks
`m3 >= 3/2` at `L=3`, not the displayed exact value. The reduction of
Proposition 7.1 itself is correct; only the finite evidence attached to it
is wrong.

Secondary note: the exact-zero pair `AAC`/`AAACAC` exists if the fibre is
read as primitive-only (`AAACAC`'s 2-spectrum is twice `AAC`'s), but
`AAACAC` is not in `C_506` under the stated definition because its fibre
also contains the non-primitive `AACAAC`. So this is an interpretation
sensitivity, not a counterexample to `(LOW-D)`.

### 6.3 Merge safety (PASS)

With `origin/optimal-noisy = e18cebbe` (newest tip pulled) and the audited
branch at `c2d1569f`:

* `git merge-base origin/optimal-noisy c2d1569f = 0921f1da` (the branch's
  base; the tip has advanced by 5 commits that touch none of the four
  repaired files);
* `git rev-list --count origin/optimal-noisy..c2d1569f = 3`;
* `git log origin/optimal-noisy..c2d1569f --merges | wc -l = 0` (no merge
  commits; the three commits are `e820869`, `56ff5e3`, `c2d1569`);
* `git merge-tree --write-tree origin/optimal-noisy c2d1569f` exits `0`
  with tree `42ae2c3...` and no `CONFLICT` lines.

## 7. Summary of findings

1. Six repairs applied; `6.34` was in the final note (audit wording), and
   both verifiers pass.
2. The `L=400`, `480/480` pair has every claimed property.
3. The lcm lemma and the `480/488` pair are correct; the "first difference
   at size >= 4" sentence is false (it is size 2, lag 3), and the unbounded
   ratio is unproved.
4. The `F_L` theorem is correct.
5. The `(LOW-ML'-ALG)` text is honestly obstruction-only; one table row
   should repeat the `O(nL)` work-clause failure.
6. The finite TV evidence is wrong: `413/1125` and `24367/36000`, not
   `413/225` and `24241/13500`. Merge safety passes.

## Ledger

* **Question.** Independent audit of `r2-low-distance-residual-506.md` and
  its verifier at `c2d1569f`, plus the repair commit `e8208697` and the
  context notes on `origin/optimal-noisy`: the repairs, the explicit
  equal-length pair, the lcm quantisation and `480/488` pair, the `F_L`
  letter-matching result, the `(LOW-ML'-ALG)` obstruction statements, the
  verifier, and merge safety.
* **Result.** Repairs PASS; explicit pair PASS; lcm lemma and `480/488`
  pair PASS with one false consequence remark and one unproved sentence;
  `F_L` theorem PASS; `(LOW-ML'-ALG)` PASS as obstruction-only with a minor
  table caveat; verifier runs and is exact, but its `C_506` TV enumeration
  is wrong (true minima `413/1125`, `24367/36000`); merge safety PASS.
  No error in the note's proved main statements.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their scopes, exact finite
  computations in a standalone verifier, and separate runs of the three
  audited verifiers. No Lean, no lower bound, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`;
  `C_506` as defined in composition3 (singleton fibre over circular words);
  Definition P/V (audited); `X5(2)`, `X5(3)`, `X2'(c)`; the audited
  mgf/Chernoff Lemma (`Clust` Lemma 5.2); `F_L` facts; `LenCert` at
  `L >= 2^40`; P3 at fixed `Q`.
* **Evidence.** The re-derivations in Secs. 1-5; the standalone
  [verify_506_r2_low_distance_residual_audit.py](verify_506_r2_low_distance_residual_audit.py)
  (223 exact checks); separate runs of the audited residual verifier and
  the two repaired verifiers; the git commands of Sec. 6.3.
* **Failed approaches.** Trusting `unique_euler_circuit` as an enumeration
  of `C_506` (it is only sufficient); reading `M_k` equality for
  `k <= 3` as equality of all pattern frequencies of size `<= 3`
  (lag-2/lag-3 pairs are not determined); assuming the `480/488` pair's
  first difference is at size 4 (a lag-3 pair differs); scaling the
  `480/488` construction to prove the ratio unbounded without a
  singleton-fibre argument.
* **Recommended next packet.** (i) Repair block E of the residual verifier
  to use the definition of `C_506` (all words, or state the primitive-only
  reading) and re-derive the TV evidence; then either prove
  `TV >= c/h` by other means or record that the finite evidence no longer
  supports `C*maxh^2 >= 3/2`. (ii) Correct the "first possibly differing
  pattern size" sentence. (iii) Continue the note's own open list: the
  `F_L` letter-mismatch case, the `(LOW-D-C1)` residual, and a
  `(P-sound)` certificate for P3's output or a hardness result.
* **Branch and commit.** `research/506-s49-r2l4audit-20261212`, based on
  `origin/optimal-noisy` at `e18cebbe`; this note and its verifier are
  committed on the branch (signed commits). Not merged.
