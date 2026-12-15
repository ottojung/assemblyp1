# Independent audit of the `#506` milestone-2 `B > L` partial result (`b-gt-l-map-506.md`, `b-gt-l-width9-506.md`): PASS with repairs

Status: **independent audit**, session 50, 2026-12-15, branch
`research/506-s50-bgtlaudit-20261215`. The auditor wrote none of the audited
result. Audited source: `origin/research/506-s50-bgtl-20261215` at
`9f0b781b` (based on `origin/optimal-noisy` at `d7d7dae8`); this branch is
based on that commit with `origin/optimal-noisy` (at `bc56a343`) merged in
first (merge `04b7ede1`). Files audited:
[b-gt-l-map-506.md](b-gt-l-map-506.md),
[b-gt-l-width9-506.md](b-gt-l-width9-506.md),
`verify_506_b_gt_l_map.py` (99 checks, rerun: pass),
`verify_506_b_gt_l_width9.py` (8057 checks, rerun: pass), and the dated
gap-map entry added in `9f0b781b`. Small repairs to the two audited notes
are applied on this branch in commit `499392c1` (signed); §9 lists them.

Companion independent verifier (auditor's code; it imports neither audited
verifier nor any other branch verifier):

    python3 docs/research/verify_506_b_gt_l_audit.py

Standard library and `fractions.Fraction` only; exact arithmetic; no
randomness; no floating point in any decision; **687251 exact checks**,
about 40 s. Exactly `epsilon = 1/20` symmetric substitution; no other noise
rate; no Lean; no milestone completion and no general lower bound claimed.

Context read first: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); on
`origin/optimal-noisy`, [composition3-promise-506.md](composition3-promise-506.md)
§§1–6 with [composition3-audit-506.md](composition3-audit-506.md), the
gap map leaves O1–O8, and every source cited by the two notes at its own
status line and audit (table in §2).

## 0. Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Citations verbatim (99 map checks, 10 width9 citation lines) | **PASS**. Both shipped verifiers rerun green; my block A re-checks all 33 `CITE` lines (note, section, quote) independently |
| 2 | Citations at statement, scope and audit status | **PASS with repair** (§2): every load-bearing import is used inside its audited scope; two labels need the qualifications recorded there (stale "unaudited" headers whose audits pass at the cited proposition; the `middle-band3` filename shorthand) |
| 3 | `h = L` reduction and monotonicity direction (MAP 1–3) | **PASS with repair**. Direction is correct (`N*` nondecreasing in `B` from the definition; `(P-sound)` strongest at `B = |S|`, composition3 §3.2 verbatim). MAP 1 as written over-transferred: it now applies only to `(P-sound)`-type statements; `(P-complete)` transfer is removed |
| 4 | `N*` bounds for `B > L` against sources | **PASS with repair**. Lower `c_B B^4 t/L` with `c_B = 1/52500 ≤ (ln2)/(684 v5)` verified (block D); sharpened bound restated in the audited `(B-1)^4` form (nstar-audit 1b; the `B^4` form needs the `0.998` factor); `4 B^4(B+u)` is Lemma Upoly, audited PASS with R-W4; `O(B^4 t V^L)` now carries its `B ≥ 2L` ledger qualifier; `X5(5)` OPEN is correct |
| 5 | Leaves O1, O2, O3, O7, O8 and the `(P-sound)` part of O4 | **PASS**. Regimes `R1,R2,R3 ⊂ {h > L}` by `X4`; O4's statement does list the full `(P-sound)` for `B > L`; O5/O6 correctly excluded |
| 6 | "`h` is not recoverable from the read law" | **FAIL as stated; PASS with repair**. False on `C_506`: distinct-length class words have distinct read laws (Theorem R(3), audited modulo `(LA-L)`), so the full law determines `h` on the class and class ML recovers `S`. True only scoped: not from low-order marginals (both-in-class pair/degree collisions), not over unrestricted primitive words (my own collision, §4), and not from the width-`k` normalized spectrum (`h_min` only). Text repaired in both notes |
| 7 | A verifier accepting only `|g| = L` cannot be `(P-complete)` for `h > L` | **PASS**. Definitional, and Proposition B-L-CHI is audited PASS (`x10-r1-sound-audit` item: PASS; the same audit's FAIL is on the unrelated BST-GEN tail) |
| 8 | Channel inverse at exactly `1/20` | **PASS**. `M = K^{-1}` diagonal `59/56`, off-diagonal `-1/56`, re-derived by exact inversion; tensor identities checked (block B) |
| 9 | "Exact variance" formula | **FAIL as an equality; PASS with repair as an upper bound**. `E[p_hat_w] = D_w/h` is exact (block C, 12424 cases), and both variance terms are bounded as claimed (`E_r Var(T|r) ≤ β_k/(L-k+1)`, `Var_r E[T|r] ≤ D_w/h`, block C2), but the bound is strict in every enumerated case and is not an equality; the width9 ledger's dropped-`D_w/h` "exact variance" line is corrected |
| 10 | Union bound, constants, `1/(4U^2)` accuracy | **PASS with repair**. Bernstein form and the `9β_k/L` step are correct; the union bound needs `(u+1) ln 2`, not `u ln 2` (leading factor 2). With the correction the exponent still clears the bound in the shipped range (block D, rational `ln 2` interval derived by the atanh series) |
| 11 | `L ≤ 1.6×10^6` range and where it is used | **FAIL for Theorem C as originally stated; PASS with repair (restricted)**. The range enters only through Lemma A's union-bound condition, but Theorem C omitted it. Theorem C now assumes `u ≤ 64` and `L ≤ 1.6×10^6` (any `ti ≥ 3`); the `ti = u` family also passes to `1.6×10^6` at every `u` (block D). Outside, the condition fails (`ti=3, u=200`; `L=10^9`), so nothing is proved for large `L` — the milestone needs all `L ≥ 2` |
| 12 | Corollary B (exact rationals, support, `h_min`) | **PASS**. Separation `1/U^2` of distinct rationals with denominators `≤ U` is correct; `h_min ∣ h` correct |
| 13 | Theorem C: length-blind, never `h`/`B`, worst-case `O(nL)`, every length `L ≤ m ≤ U` | **PASS with repair**. Length-blindness is genuine (`U` from `n,L,ti` only). Repairs: `O(1)` header reject for `m ∉ [L,U]` (Definition V needs every-input bound); deterministic candidate counting (`O(m^2) ≤ nL` via `G U^4 ti ≤ nL`, replacing the expected-hash/`O(mL)` argument, which is not `O(nL)` when `L ≫ n`); mass argument added for windows outside `supp(g)` (the original proof claimed the bound "for every `w`", but `Psi_k` checks only windows of `g`) |
| 14 | "`decides exactly whether `p_k(g) = p_k(S)`" (rounding, ties, failure `2^-u`) | **PASS with repair**. On the Lemma A event (probability `≥ 1-2^-u`, union bound as repaired) the decision is exact including ties: reject is strict `> 1/(4U^2)`, the event gives `≤ 1/(4U^2)`, and acceptance forces gap `≤ 1/(2U^2) < 1/U^2 ≤ 1/lcm(h,m)` hence `0`. Off that event nothing is claimed. The literal windows-only predicate is verified against exact and `ε/2`-perturbed `p_hat` (block H) |
| 15 | In-class pair `S_L, g_L` and `L_0 = 695` | **PASS with repair**. Membership/primitivity `L ≥ 10` audited (psound-wide §4.2, PASS); `D_k(g_L) = 2 D_k(S_L)` all `k ≤ L-1` re-enumerated (block F, also `L=10..25` here); `A^L` counts `6/13`; threshold `V^L ≤ rhs` iff `L ≤ 695` at `C=2×10^15, t=3, c_B=1/52500` checked to `L=3000` with ratio `< V` beyond. Repairs: `h_min(g_L) = L+6`, not `2L+12` (identical normalized spectra ⇒ identical denominators; the §3 remark's gcd inference was wrong); the `2`-standard-deviation derivation now absorbs the `6/h` term and the conclusion is scoped to that criterion for that coordinate |
| 16 | Lemma W stated correctly; nothing claims a closure | **PASS**. Quantifiers (absolute `C`, deterministic `W`, `O(nL)`, per read-dependent `g`, both probability bounds) are the correct certificate form; §6's reduction `p_L(g)=p_L(S)` + `g ∈ C_506` ⇒ `g ∈ [S]` is valid modulo the audited `(LA-L)` import. Both notes and the dated gap-map entry keep O7 **OPEN**; no milestone is claimed anywhere |

After the repairs of §9, no item remains FAIL. The substantive residuals
are scope restrictions, not errors in the surviving claims: Theorem C
holds only for `u ≤ 64`, `L ≤ 1.6×10^6`; the variance is an upper bound;
`h`-identifiability is scoped as in item 6.

## 1. The reductions (MAP 1–3) and the monotonicity direction

`N*(B,L,δ)` is the infimum over `B`-dependent estimators of the least `n`
with worst-case error `≤ δ` over `{S ∈ C_506 : |S| ≤ B}` (composition3
§1.2, quoted verbatim in both notes). Enlarging `B` enlarges the supremum
class, so `N*` is nondecreasing in `B` (`X5(1)`): direction correct.
MAP 2 is then immediate and matches composition3 §3.2 word for word
("(P-sound) ... is strongest at `B = |S|` because `N*` is nondecreasing
in `B`"): for fixed `S` the hypothesis `n ≥ C_0 N*(B,L,2^-u)` is weakest
at `B = |S|`, so the `B = |S|` instance implies the whole clause.
MAP 1's original sentence ("a statement proved at `B = L` ... holds at
`B > L`") was true only for `(P-sound)`-type hypotheses of the form
`n ≥ C_0 N*`; a `(P-complete)` proof at `B = L` need not extend, since
`N_q(B,L,u)` and the dispatch branch change with `B`. The repair scopes
MAP 1 accordingly; the map's §3 tables already read the `B = L`
completeness rows at face value, so no table entry changes. MAP 3's
negative statement (no reduction of `(P-complete)` to `B = |S|`) is
correct.

## 2. Citations: statement, scope, audit status

Verbatim: all 33 `CITE` lines (23 map + 10 width9) resolve (block A); the
counting convention of the shipped map verifier (99) and width9 verifier
(8057) reproduces on rerun. Scope check, source by source:

| Source | Used for | Audited scope | Verdict |
|---|---|---|---|
| composition3 §§1.2, 3.2, X1′, X5, 6.4 | `N*`, Definition P/V, `U ≥ B`, items 1–4 | composition3-audit PASS (conditional composition; X5(1–4) proved from audited imports) | in scope |
| shared-verify-composition §0 Cor. 4.5, §3.1 | `C_BL`, slice soundness | shared-verify audit: central claims stand, no fatal error | in scope |
| m2-gap-map O4/O7/O8, E26 | leaf classification | reconciliation note (labels checked directly against §§2–3 above) | in scope |
| x10-r1-sound §0 Prop. B-L-CHI | `|g|=L`-only obstruction | note header stale ("not yet audited"); its audit passes the proposition, FAILs the unrelated BST-GEN tail | proposition in scope; flagged here |
| nstar-scale §§2, 5 | sharpened bound, ledger | nstar-audit 1a PASS-repairs, 1b PASS-repairs (`(B-1)^4`) | sharpened form repaired (§9 R2) |
| psound-wide §§4.1–4.2 | `4B^4(B+u)`, pair membership | audit PASS with R-W1..R-W8 (Upoly item 1 PASS with R-W4) | in scope |
| psound-lag §0 Lemma Blind | `D_k` equality all `k ≤ L-1` | audit PASS with R-L1 (`order` = span). Width9 uses span wording | in scope |
| psound-noncentral §3 Thm R | `h` determined on class; §6 reduction | audit PASS with R-1, R-3 modulo `(LA-L)` (nstar8 Lemma A, audited) | in scope, modulo named |
| psound-crosslength §0 Lemma A/B3 | gap lemma, collisions | audit + re-audit PASS (Theorem D's separate failure is not cited) | in scope |
| dense-long-read-sound §0 | X6′ `(P-complete)` | audit: Thm 6.1 PASS, Thm 5.1 PASS-with-repairs (applied in the note); conditional on audited #550/551/553 | in scope |
| x7-q3 §§3.2, 4.3; x7-residual/tail/multi | X7′ fixed-`Q` both halves, extended arms | audits PASS with repairs (R1–R5; R1–R10; RA1–RA6; XA1–XA4); tail/multi headers stale | in scope |
| middle-band3 clustering/chernoff; r2-low-distance-next | X8′ on `W_band`, `H_gamma3` | audits PASS with repairs for the cited claims (middle-band3 has FAILed side remarks 3.4a/3.8, not cited; map's filename shorthand `middle-band3-chernoff` = `middle-band3-clustering-chernoff-506.md`) | in scope; naming noted |
| regime-r1-cover-audit §0 | X9′ on `W_R1` | audit PASS with repairs, quote verbatim | in scope |
| alignment-promise-check §§0, 7 | `V`-branch `B=L` slice only | audit item 3 PASS-with-repairs **for the slice**; explicitly not for `h > L` — exactly the map's warning | in scope |
| full-read-bl-guard-long §0 SG-ALL; guard-repair SG-2L | `Psi_long` `h > L` guard, constants `(2^29, 2^200)` | guard-long audit PASS with R-1..R-3 (no FAIL); constants match verbatim | in scope |
| x10-decoder §7 | X10′ remainder OPEN | audited note; OPEN label matches gap map O4 | in scope |
| bounded-defect §7; gap-elimination §6 | lower-bound sources | §7 gives `(ln2)/(684 v5) B^4 t/L`; `1/52500` below it verified by block D from a derived `ln 2` lower bound | in scope |
| coverage-map §1.1 rows P3/P4/P9/P10/P14, §5.2 | `h`-correct subclasses, "certify nothing" warning | evidence grade A per row; §5.2 text matches | in scope |
| pair-length-collision; linear-degree-length-collision | low-order `h` collisions | restricted-scope reviewed/audited; both truths singleton-fibre, marginals only (not full laws) | in scope for the scoped claim (§4) |
| short-read-long-genome §0 `F*` | fixed-`L` R4 branch | audit PASS with repairs (holdout); `C_0(L)` unbounded, `Ω(4^L)` verifier — map's limitation column correct | in scope |

No citation is used outside its audited scope after the repairs. The two
header-level traps (x10-r1-sound, alignment-promise-check, psound-lag,
x7-tail/multi: stale "unaudited" status lines preceding PASS audits at
the cited proposition) are harmless because the notes cite the audited
propositions, but a reader who trusts headers alone would misjudge them;
this audit records the proposition-level verdicts above.

## 3. `N*` bounds and leaves

Lower: bounded-defect §7 proves `N* ≥ (ln2)/(684 v_5) B^4 t/L` from the
adjacent pair `(B-1,B)`; block D verifies `(ln2)/(684 v_5) ≥ 1/52500` from
the atanh-series lower bound for `ln 2`, so `c_B = 1/52500` in the
composition bookkeeping is justified. Sharpened: nstar-audit item 1b is
explicit that the corollary's pair is `(B-1,B)` giving `(B-1)^4`, and the
bare `B^4` form needs a `0.998` factor (for `B ≥ 1000L+1`); the map's
original quote of the unrepaired §2 corollary is corrected (§9 R2).
Upper: `4B^4(B+u)` is Lemma Upoly (psound-wide §4.1), TV chain and ML
union bound audited PASS with R-W4; `O(B^4 t V^L)` is the §5 ledger row
for `B ≥ 2L` only, now qualified. `X5(5)` uniform `C B^4 t/L` is OPEN
everywhere (composition3 §X5, gap-map O8) and correctly unused.
Leaves: `R1,R2,R3 ⊂ {h > L}` by the `X4` partition; gap-map O1/O2/O3
statements are on those regimes for all `B ≥ h`; O4 lists "the full
`(P-sound)` for `B > L`" as remaining; O7 is all-regime; O5 is the
`B = L` slice; O6 closed (E24). The map's §4 table is exact.

## 4. `h` identifiability — own example, and the scope correction

My block E searches binary primitive words by normalized `L`-spectrum
(the first statistic of the read law, since `q = K^{⊗L} p` with `K`
invertible) and finds, at `L = 2`, `S = CACAAA` (`h = 6`) and
`g = CACACAAAA` (`m = 9`), primitive, with `q_S = q_g` checked directly
over all 16 reads. The merged pair `S = AACC`, `g = AAACCCAC` is
re-derived the same way, plus fibre checks: `AACC`'s length-2 fibre over
all DNA words of length 4 is exactly its rotation class (so
`S ∈ C_506(2)`), while `S^2` lies in `g`'s fibre, so `g ∉ C_506(2)`.
Conclusion: over unrestricted primitive words the read law does not
determine `h`. But the map's unscoped sentence is false on the benchmark
class: Theorem R(3) (psound-noncentral §3, audited modulo the audited
unique-mer import `(LA-L)`) proves that no two distinct-length words
both in `C_506(L)` have identical read laws; hence `h` is a function of
the full read law restricted to `C_506`, and class ML (finite class,
positive laws) recovers `S` and therefore `h` at large `n`. The
both-in-class collisions that do exist are for low-order marginals only
(pair signatures at `L = 4k+1`, degree-`r` marginals at `L = 2k+1`):
they show `h` is not determined by those marginals, not by the law.
For the attack the operative fact is narrower and true: the width-`k`
normalized spectrum determines `D_w/h` and `h_min` only (`h = b·h_min`),
so Lemma A's estimator does not recover raw `D_w`. Both notes are
repaired to this scoped form (§9 R4). No proof step in Lemma A/C uses
the unscoped claim.

## 5. Lemma A re-derivation (channel, expectation, variance)

Read law (composition3 §1.1): one read picks `r` uniform in `Z_h`, then
substitutes each letter of the cyclic window `S_{r..r+L-1}` (indices mod
`h`, oriented, single strand) through `K`. Block B inverts `K` exactly:
`M` diagonal `59/56`, off-diagonal `-1/56` (row sums `31/28` in absolute
value; tensor identities at `k = 1,2` checked). The audit enumerates
this literal law for binary truths `h ≤ 6` at `L = 2,3` (plus four-letter
samples at `L ≤ 4`), all `k ≤ L`, all `w` (12424 `(S,L,k,w)` cases):
`E[p_hat_w] = D_w(S)/h` exactly in every case, including wrap-around
windows (the counting `(1/h) Σ_r c_w(r) = (L-k+1) D_w/h` holds because
each cyclic `k`-occurrence lies in exactly `L-k+1` starts, using
`h ≥ L`). Variance: with `T_w` the per-read variable,
`Var(T_w) = E_r Var(T_w|r) + Var_r(E[T_w|r])` splits exactly; block C2
verifies on samples that the first term is `≤ β_k/(L-k+1)` (dependent
pairs `|j-j'| < k` only, each covariance `≤ α^{2k}` since
`|M entries| ≤ α`) and the second is `≤ D_w/h` (via `c_w(r) ≤ L-k+1`),
and that the factorised `E[T^2]` at `k = L` equals enumeration. The
bound is strict in all 12424 enumerated cases: it is an upper bound with
two lossy steps, not "the exact variance". The shipped ledger line
dropping the `D_w/h` term and calling the remainder exact is wrong and
is repaired; Lemma A's statement (an inequality) was already correct.
The `9β_k/L` step (`β_k/(L-k+1) ≤ 9β_k/L` for `k = min(9,L)`) is checked
for `L ≤ 5000` and is elementary for all `L` (case `k = L ≤ 9` trivial;
case `k = 9` needs `L ≥ 9`). Uniformity in `h ∈ [L,U]`: neither term uses
anything about `S` beyond `h ≥ L`. `|T_w| ≤ α^k` is correct.

Union bound (item 10): Bernstein gives per-coordinate
`2 exp(-E)` with `E ≥ G·ti/(32(9β_k+L+b_k/12))` after
`G U^4 ti ≤ nL`, `U ≥ L`. Union over `4^k` coordinates needs
`E ≥ k ln4 + (u+1) ln2`; the notes originally wrote `u ln2`. Block D
derives `ln 2` bounds by the atanh series (width `< 10^-25`) and checks
the corrected condition: it holds for `k ≤ 9`, `u ≤ 64`, every
`ti ≥ 3` (worst `ti = 3`), `L ≤ 1.6×10^6` (LHS decreasing in `L`, so the
endpoint check is the worst case; the shipped verifier's sampled `L`
values are harmless for the same monotonicity reason), and in the family
`ti = u ≥ 3` at every `u` for `L ≤ 1.6×10^6` (slope
`G/(32(9β_k+L+b_k/12)) > ln 2` at `L = 1.6×10^6`, base case `ti=3`).
It fails at `ti = 3, u = 200, L = 1.6×10^6` and at `L = 10^9, ti = u = 3`
(block D), which is exactly where the repaired hypotheses of Theorem C
bite. The `1/(4U^2)` accuracy itself is used correctly downstream:
Lemma G's gap `1/lcm(h,m) ≥ 1/U^2` (block G) exceeds twice the radius.

## 6. Corollary B

Correct as proved: distinct rationals with denominators `≤ U` differ by
`≥ 1/U^2`, so the radius-`1/(4U^2)` ball contains at most one, namely
`p_w(S)` (denominator `≤ h ≤ U`); continued fractions recover it.
Support and `h_min = lcm` of lowest-terms denominators are then exact,
and `h_min ∣ h`. The only error nearby was the §3 remark on the pair
(item 15), now repaired; Corollary B itself is unaffected.

## 7. Theorem C (certificate)

Length-blindness: `Psi_k` uses `n, L, ti` (via `U`), the reads, and `g`;
never `h` or `B`. Runtime after repair: header reject `O(1)`; read
`k`-mer counts into the constant-size `4^k` array `O(nL)` deterministic;
tensor inversion `O(k·4^k) = O(1)` operations on `O(log(nL))`-bit
rationals (`k ≤ 9` fixed); candidate counts `O(m^2)` deterministic with
`m ≤ U`, `G U^4 ti ≤ nL` giving `m^2 ≤ √(nL) ≤ nL`. The original
"hash table `O(1)` expected (or `O(mL)`, which is `O(nL)` because
`m ≤ n+L+1`)" is not a worst-case proof: expected hashing is not
worst-case, and `m ≤ n+L+1` gives `mL ≤ nL + L(L+1)`, not `O(nL)` when
`L ≫ n`. The repaired argument is valid and still `O(nL)` on every input
(including `m > U`, by the header).
Decision: on the Lemma A event, rejection at `w` gives
`|p_w(S) - D_w(g)/m| > 0`; acceptance gives `≤ 1/(2U^2)` on windows of
`g`, Lemma G forces `0` there, and the mass argument (now explicit)
extends equality to windows outside `supp(g)` — without it the proof's
"for every `w`" was unjustified, though the conclusion is true (block H
verifies the literal windows-only predicate decides equality, with exact
and `ε/2`-perturbed `p_hat`, on all binary primitive pairs of lengths
`≤ 7`). Ties: the predicate rejects only on strict `>`, the event
guarantees `≤`, so boundary cases accept the truth and cannot falsely
reject a rotation. Failure probability is exactly Lemma A's
`≤ 2^-u` on the event complement; rotations are accepted on the event.
Scope after repair: `B > L`, `u ≤ 64`, `L ≤ 1.6×10^6`,
`C_0 ≥ (4/3)G/c_B`, `n ≥ C_0 N*(B,L,2^-u)`, `L ≤ m ≤ U`. The
`C_0` condition is what supplies `U ≥ B ≥ h` via `X1′`(3) (which needs
`B > L` for the `X5(2)` lower bound — correctly hypothesised).
`Psi_long`'s guard role and the CHI obstruction (§5 of the map) are
correctly stated: `Psi_long` is the `|g| = L` guard for `h > L` truths,
not a length-`h` accepting certificate.

## 8. The pair, `L_0 = 695`, and Lemma W

Pair: `S_L = A^(L+5)C`, `g_L = A^(L+12) C A^(L-2) C`, `L ≥ 10`. Both
primitive and in `C_506(L)` (psound-wide §4.2, audited PASS; Parikh
argument for `S_L`, Eulerian forcing for `g_L`). Block F re-enumerates:
`D_k(g_L) = 2 D_k(S_L)` for all `1 ≤ k ≤ L-1` (`L = 10..25`, all `k`),
width-9 equality `L = 10..40`, `A^L` counts `6` vs `13` (normalised gap
exactly `1/m`). Since `|g_L| = 2|S_L|`, normalised spectra agree at
every `k ≤ L-1`; by psound-lag Lemma Blind (span form, audited) every
span-`≤ L-1` marginal law agrees, so no width-`≤ L-1` certificate is
complete for `S_L` and sound against `g_L` — Proposition D/E correct,
with `span`, not subset-size, as the audit repair R-L1 requires.
`h_min`: identical normalised spectra give identical denominators, so
`h_min(S_L) = h_min(g_L) = L+6` (block F at `L = 10`); the original
remark inferred `h_min(g_L) = 2L+12` from `gcd` of raw counts `= 2`,
which is false. Repaired; the conclusion (`h_min` does not separate
them) stands.
Width-`L` layer: `E[T^2]` factorisation and `V = 3307/3136`,
`U_0 = 59/3136` verified exactly (block F/`C2`); `E[T^2] ≥ 6V^L/h` and
`Var(T) ≥ 6V^L/h - 36/h^2` correct. Threshold: at
`C = 2×10^15, t = 3, c_B = 1/52500, B = m = 2L+12, h = L+6`,
`V^L ≤ C c_B B^4 t/L · h/(24m^2)` holds iff `L ≤ 695` (checked to
`L = 3000`; for `L ≥ 695` the right side's growth ratio is `< V`, each
factor decreasing, so no later success). The derivation from
`2`-standard-deviation separation now carries the `+6/h` absorber
(negligible at the exponential margin) and the conclusion is scoped to
that criterion for that coordinate: it is not a benchmark lower bound
and does not rule out another span-`L` statistic, as the note says.
Lemma W: statement checked quantifier by quantifier — absolute `C`,
fixed deterministic `W`, worst-case `O(nL)`, every `B > L`, every
`S ∈ C_506` with `h ≤ B`, every `n ≥ C N*(B,L,2^-u)`, every
read-dependent `g` with `L ≤ |g| ≤ U`, acceptance `≥ 1-2^-u` for
rotations and `≤ 2^-u` otherwise. That is exactly a length-`h` accepting
certificate (verifier completeness + soundness for the candidate), and
§6's reduction of the remaining content to a width-`L` decision plus
membership is valid modulo `(LA-L)`. Nothing in either note, in the
dated gap-map entry (`9f0b781b` diff checked), or in Theorem C claims
O7 closed or milestone 2 complete; Lemma W is labelled "not proved".

## 9. Repairs applied on this branch (commit `499392c1`)

- R1 (map §1): MAP 1 scoped to `(P-sound)`-type statements.
- R2 (map §2): sharpened bound restated with `(B-1)^4` / `0.998` factor.
- R3 (map §2): `O(B^4 t V^L)` given its `B ≥ 2L` ledger qualifier.
- R4 (map §5 + ledger; width9 §2 remark + §8): `h`-identifiability scoped
  (low-order marginals / width-`k` spectrum vs full law on `C_506`).
- R5 (width9 §0, §2): union bound corrected to `k ln4 + (u+1) ln2`.
- R6 (width9 Theorem C): hypotheses `u ≤ 64`, `L ≤ 1.6×10^6` added.
- R7 (width9 §4): header reject + deterministic `O(m^2)` candidate
  counting; mass argument for windows outside `supp(g)`.
- R8 (width9 §3): `h_min(g_L) = L+6` corrected.
- R9 (width9 §5): `6/h` absorber in the `2σ` derivation; conclusion
  scoped to that criterion/coordinate.
- R10 (width9 §8): variance restated as the upper bound including
  `D_w/h`, not an exact equality.

Both shipped verifiers still pass after the repairs (99 and 8057);
repairs touch no `CITE` quote. What remains open, unchanged: Lemma W
(the width-`L` decision at `C·N*` with variance below
`lcm(h,m)^{-2}`, plus an `O(mL)` `Phi_L` gate), Theorem C beyond
`L ≤ 1.6×10^6` / `u ≤ 64`, `X5(5)`, and leaves O1–O5/O7. Merging this
branch into `origin/optimal-noisy` is clean (`git merge-tree`, §10).

## 10. Ledger

**Question.** Independent audit of the `#506` milestone-2 partial result
at exactly `epsilon = 1/20` on `origin/research/506-s50-bgtl-20261215`
(commit `9f0b781b`): the `B > L` map and the width-`k` attack.

**Result.** PASS with repairs R1–R10 (applied in commit `499392c1`).
Citations verbatim and in audited scope; MAP reductions correct after
scoping MAP 1; `N*` bounds correct after the `(B-1)^4` and `B ≥ 2L`
repairs; leaves O1, O2, O3, O7, O8 and O4's `(P-sound)` part correctly
identified. Lemma A/Corollary B/Theorem C are correct as restricted
(`u ≤ 64`, `L ≤ 1.6×10^6`, on the Lemma A event with failure `≤ 2^-u`);
the variance formula is an upper bound, not an equality; `h` is
determined by the full read law on `C_506` (Theorem R) but not by
low-order marginals or the width-`k` spectrum. The pair and `L_0 = 695`
are exact at the stated constants; Lemma W is correctly stated and
nothing claims a closure (O7 stays OPEN).

**Epistemic class.** Independent audit: source-by-source scope check
against merged notes and their audits, plus new exact computations
(channel inversion, literal read-law enumeration, union-bound arithmetic
with derived `ln 2` bounds, own collision search, pair/threshold
enumeration, literal predicate tests). Repairs are proof-text corrections
on the audited branch, not new theorems.

**Assumptions.** Scope lock of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly
`epsilon = 1/20`; single-strand oriented uniform-start cyclic reads;
`C_506`, `N*`, Definition P/V as in composition3; word-RAM
`Θ(log(nL+2))`-bit words.

**Evidence.** `verify_506_b_gt_l_audit.py` (687251 exact checks: blocks
A–H as in §0); shipped verifiers rerun (99/8057 pass); status/audit lines
of every cited note (§2 table); merge commit `04b7ede1` (bgtl based on
`9f0b781b` + `origin/optimal-noisy` merged first).

**Failed approaches.** (Audit-side, recorded honestly:) the first draft
of my checker recomputed `K^{-1}` per call and was killed; rewritten
lean (precomputed inverse, cached per-read statistics). Two checker bugs
found and fixed before any verdict (factorised second moment indexed
`w[0]` at every position; `h_min` expectation for `g_L` — the latter
exposed audited-note defect R8). No break found in Lemma A/B, Theorem C
as restricted, the pair, or Lemma W's statement.

**Recommended next packet.** Lemma W's width-`L` piece: pin `E[T^2]`
asymptotics for span-`L` statistics (aggregated triple marginals first,
per psound-triple), or prove an explicit restricted-model obstruction;
in parallel, extend Lemma A's union bound beyond `L ≤ 1.6×10^6` (sharper
second variance term) or record the precise large-`L` limitation.

**Branch and commit.** `research/506-s50-bgtlaudit-20261215`, based on
`origin/research/506-s50-bgtl-20261215` at `9f0b781b` with
`origin/optimal-noisy` merged first; repairs `499392c1`, this audit and
`verify_506_b_gt_l_audit.py` committed on it. Not merged into
`optimal-noisy` or `main` by this packet.
