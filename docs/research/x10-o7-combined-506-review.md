# Independent audit: x10-o7-combined-506 (exact `B = L` reversal-pair ratio, mean constant, KL upper bound, no `o(L)` reads)

Status: **independent audit note.** Session 51, 2026-12-23. Branch
`research/506-s50-o7combinedaudit-20261223`, based on
`origin/research/506-s50-o7combined-20261223` at
`4e67f47ce8cd6218e35d928d2974de2ea84070fc`. That tip already contains a merge of
`origin/optimal-noisy`, so the required merge is a no-op (`Already up to date`)
and both sides of the gap-map entry are kept. Overall **PASS with repairs**.

Target (read from scratch; I did not write it):
- [x10-o7-combined-506.md](x10-o7-combined-506.md)
- [verify_506_x10_o7_combined.py](verify_506_x10_o7_combined.py)

Scope lock (read): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon = 1/20`, primitive circular
singleton own-length-`L`-spectrum fibre truths, unknown `h,B`, common `L`,
`n` iid uniform-start oriented reads, estimator gets neither `h` nor `B`,
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`).

References read (repaired/audited forms, on `origin/optimal-noisy`): the O7/E27
entry of [m2-gap-map-506.md](m2-gap-map-506.md);
[x10-o7-interior-506.md](x10-o7-interior-506.md) and
[x10-o7-interior-506-review.md](x10-o7-interior-506-review.md)
(R-O7IN-1--R-O7IN-5; Remark 6.1 and Corollary 6);
[x10-o7-orient-506.md](x10-o7-orient-506.md) and
[x10-o7-orient-506-review.md](x10-o7-orient-506-review.md)
(R-O7OR-1--R-O7OR-6; Theorem 3, the antipodal endpoint obstruction);
[x10-o7-agg-506.md](x10-o7-agg-506.md) and
[x10-o7-agg-506-review.md](x10-o7-agg-506-review.md)
(R-O7AG-1--R-O7AG-5; Theorem 1, the ZC endpoint structure);
[shared-verify-composition-506.md](shared-verify-composition-506.md)
(Definition V and §3.2); [composition3-promise-506.md](composition3-promise-506.md)
§3.2 (Definition P) and [x10-o7-sep-506.md](x10-o7-sep-506.md) (the ZC
family) as cited by the sources above.

Independent audit verifier (new, stdlib only, no shared code with the target
verifier): [verify_506_x10_o7_combined_audit.py](verify_506_x10_o7_combined_audit.py).
It uses integers and `Fraction`s only (no floating point in any decision) and
carries the read law in a scaled integer form
`q_x(y) = (1/(h 60^L)) sum_w D_w(x) 57^{d(y,w)}` that is a different
computation route from the target's per-position `Fraction` product. Run:
`OK (x10-o7-combined-506 audit, 27374 checks)`, about 26 s, also run under
`ulimit -v 1500000` (peak under 1.5 GB);
`--mutate`: `OK (x10-o7-combined-506 audit, 27381 checks, mutations included)`.

Packet verifier:
- `python3 docs/research/verify_506_x10_o7_combined.py` ->
  `OK (x10-o7-combined-506, 15579 checks)` (about 44 s; child peak RSS 18 MB by
  `resource.getrusage(RUSAGE_CHILDREN)`, the note says 24 MB);
- `--mutate` -> `OK (x10-o7-combined-506, 15587 checks, mutations included)`;
- per block: `[A] 10888`, `[B] 12`, `[C] 26`, `[D] 27`, `[E] 6`, `[F] 4620`,
  `[G] 8` (measured by calling the blocks separately);
- after R-O7CO-4 (below) the same counts rerun OK (`15579` / `15587`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Main claim (here the exact `KL` of the `B = L` reversal pair) correctly stated and proved at the stated scope | **PASS with repairs** (R-O7CO-1--R-O7CO-3) |
| 2 | Checked against ZC and the antipodal family and against Definition P/V at the benchmark budget; interior/orient/agg facts within audited scope; not a retry of ruled-out classes | **PASS** |
| 3 | O7/E27 remains OPEN; exactly `epsilon = 1/20`; no new axiom/sorry/admit | **PASS** |
| 4 | Verifier reruns and is pinned/non-vacuous; independent audit verifier provided | **PASS with repairs** (R-O7CO-4; audit verifier 27374 exact checks) |

## 1. What I checked independently

The note chose branch (b) of the o7interior next packet (the exact KL of the
`B = L` reversal pair, whether `O(1)` reads separate). It proves an upper
bound and no lower bound; the exact limit is explicitly left open. I re-derived
every proved claim and recomputed the finite claims with my own code.

- **Lemma 2.1 / Fact 1.2 (membership).** `[A]` at `L = 2..8`: both words are
  primitive and in distinct rotation classes for `L >= 3`, and for `L <= 6`,
  exhaustively over all `4^L` words, the length-`L` window fibre of `x_L` is
  exactly its `L` rotations (size `L`). At `L = 2`, `CG` and `GC` are
  rotations, as the note says. This is the `h = L` case of the singleton-fibre
  class.
- **Lemma 2.2 (exact ratio).** `[B]` pointwise over every read at `L = 3..6`:
  `q_x(y)/q_g(y) = T(y)/T(rev y)`, `q_x(y) = (1/(L 60^L)) 57^{n_A(y)} T(y)`,
  `q_g(y) = q_x(rev y)`, normalisation, and the ratio is a function of the
  ordered adjacent-pair multiset. The derivation (`A`-count cancels, the `G C`
  orientation becomes `T(rev y)` after reindexing) is correct.
- **Lemma 3.1 (mean constant).** `[C]`: `E_x[T-T^rev] = 36264704/12825` by
  three independent routes - brute force over the full read law at `L = 3..6`,
  the `sum_{u,v} t(u,v) G(u,v)` formula at `L = 3,4,5,6,10,100,1000`, and the
  telescoped form `(14/15)^2 sum_{u,v}(m^x_{uv}-m^x_{vu}) t(u,v)` at the same
  `L` - and `E_i[z] = a` at every hidden rotation `i` for `L = 3..6`. The
  `L`-independence is exact: `m^x - m^g` has no `L`-dependent entry.
- **Theorem 4.2 / Lemma 4.3 (upper bound).** `[E]`: the exact `chi^2` identity,
  `KL <= chi^2` (with rigorous KL enclosures), `chi^2 <= 3249^2 E_g[z^2]/L^2`
  exactly, and `E_g[z^2] <= 10^9 L` at `L = 3..9`. `[H]`: the exact constants
  `S2 = (10562500/3249)^2`, `max_u sum_v t(u,v)^2 = 10562500`, and the exact
  worst conditional second moment `S2/3600 + (28/900) 10562500 + (196/225) 57^4
  = 9526996.7... <= 2.8 x 10^7`; the variance chain `5 L * 4 * 2.8 x 10^7 =
  5.6 x 10^8 L` and `a^2 + 5.6 x 10^8 L <= 10^9 L` are correct.
- **Corollary 4.4 (no `o(L)` reads).** `[I]`: `3249^2 10^9 = 1.0556001 x 10^16
  <= 1.06 x 10^16`, half of it `<= 5.3 x 10^15`, `a^2 <= 8 x 10^6`. `KL`
  tensorises, Pinsker gives `TV <= sqrt(n KL/2)` and the optimal sum error is
  `1 - TV`, so `n = o(L)` gives error `-> 1/2`. Correct.
- **Finite table.** `[E]`: exact rational enclosures at `L = 3..9` with width
  below `2^-80`, each displayed six-decimal value is the correctly rounded one
  (`6.130995 ... 5.951200`), the exact value strictly decreases, the distinct
  ratio counts are `5, 17, 49, 115, 267, 525, 1001`, and the displayed `L KL`
  two-decimal values are correct. `[D]`: `Var_g(T-T^rev) = 2 a L + c_0` with
  `c_0 = 195452779741184/164480625` holds exactly at `L = 4..9` and (as the
  note's range implies) fails at `L = 3` (`1200083.006...` vs `1205251.72...`).
- **`[F]`.** `E_g[T/T^rev] = 1` exactly at `L = 3..5`.
- **Applicability (§0 item 7).** `[G]`: at `h = L` the ratio is pair-class on
  every read at `L = 3..6`; at the antipodal instances and at ZC it is not. The
  exact displayed values are correct: antipodal `h = 6, L = 4`,
  `q_x(AAAC)/q_g(AAAC) = 94279/4903` and `q_x(AACA)/q_g(AACA) = 1`; ZC
  `L = 4`, `1797/1013` and `102429/103213`; and the same witness is checked at
  antipodal `h = 8, L = 5` and ZC `L = 5`. Nothing here transfers to those
  instances.
- **Budget (§6).** `[I]`: at the pinned `L = 19362`,
  `4 C_0 L^4 (L+3) >= 2^20 L (t+2)`; the exact small-`L` threshold at
  `C_0 = 1, t = 3` is `L = 34` (33 fails, 34 holds).

## 2. Repairs

- **R-O7CO-1 (note, Lemma 4.3 proof).** The final step
  `E_g[z^2] = a^2 + E_i[Var_i(z)]` silently identifies `E_g[z^2]` with
  `E_x[z^2]`, and `E_i[z] = a` is computed in the `q_x` representation, where
  in fact `E_g[z] = -a`. Added the one-line justification
  `E_g[z^2] = E_x[z^2]` (from `q_g = rev_* q_x` and `z(rev y) = -z(y)`); no
  claim changes.
- **R-O7CO-2 (note, Lemma 4.3 display).** The cross term is
  `(14/15)^2 t(alpha,beta)^2`, not `3(14/15)^2 t(...)` (the exact expansion has
  coefficient one); the exact maxima of the three terms are `2935.83...`,
  `328611.1...` and `9195449.7...`, so the displayed `328556` is 55 too small
  and `27582002` only bounds the coefficient-one term. Replaced by
  `2936 + 328612 + 9195450 <= 2.8 x 10^7`, which is a true chain and preserves
  the conclusion `E_g[z^2] <= 10^9 L`.
- **R-O7CO-3 (note, §6 budget sentence).** The comparison
  `n = 4 C_0 L^4 (L+3) >= 2^20 L (t+2)` needs `L >= 34` at `C_0 = 1, t = 3`
  (or a larger `L` for larger `t`); "for any fixed `C_0`" alone is false at
  `L = 3, C_0 = 1`. The sentence now states the threshold.
- **R-O7CO-4 (verifier, `[C]`).** The checked inequality was
  `E_g[z^2] <= 10^9 L + a^2`, weaker than the note's `E_g[z^2] <= 10^9 L`.
  Strengthened to the stated form; it holds at `L = 3..9` and the count is
  unchanged (`15579` / `15587`, rerun OK). Also recorded, not changed:
  `[B]`'s `A0 > 0` and `[E]`'s `E_g[z/T^rev] = 0` (implied by
  `E_g[T/T^rev] = 1`) are inert, and `[F]`'s positive pair-class loop has no
  count assertion (it does run 4612 times). The packet verifier does not cover
  Lemma 2.1's membership or Lemma 4.3's constants; the audit verifier does.

## 3. Non-vacuity of the packet verifier

`15579` checks, dominated by `[A]` (`10888` pointwise equalities over every
read at `L = 3..6`, both sides computed) and `[F]` (`4620` pair-class equalities
over every read at `L = 3..6`). `[B]`, `[C]`, `[D]`, `[E]` are small but
substantive (exact equalities against brute force or against a pinned
rational); the inert checks listed in R-O7CO-4 are the only weak ones. No
check is a tautology of the form `x == x` or an unused guard.

## 4. Gap-map / docs checks

- `python3 docs/research/verify_506_m2_gap_map.py` ->
  `OK: 1706 gap-map checks passed` (at the final tip, after the
  `origin/optimal-noisy` merge).
- `python3 scripts/check-research-docs.py` ->
  `research documentation integrity checks passed`.

The O7/E27 entry keeps its OPEN label; only an AUDIT-STATUS paragraph is
added after the `o7combined` paragraph.

## 5. Scope / epistemic boundary

The audited results are: an exact read-law ratio for one `B = L` reversal
pair (Lemma 2.2), an exact mean constant (Lemma 3.1), a `1/L` KL upper bound
(Theorem 4.2, Lemma 4.3) and the resulting non-separation by `o(L)` reads
(Corollary 4.4), at exactly `epsilon = 1/20`. They are not a shared
`(P-sound)` certificate, not a `B`-scaled separation lemma uniform over
truths and candidates, not a matching lower bound and not a milestone
completion. The exact limit `lim L KL` and whether `Theta(L)` reads are
necessary stay **OPEN**; `(O3)`, Lemma W in general, `(H-cov)`, `(6.1)`, the
pair form and O7/E27 are untouched. No statement is made for another noise
rate, and no Readme/manuscript/Lean change is involved.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-O7CO-1--R-O7CO-4: the reflection step in Lemma 4.3, its cross-term display constants, the budget-comparison range and the `[C]` verifier bound; the exact ratio, the mean constant, the `1/L` KL bound, the finite table and the no-`o(L)`-reads conclusion are correct. O7/E27 remain OPEN.**
