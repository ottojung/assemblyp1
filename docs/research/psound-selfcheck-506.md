# A shared `(P-sound)` self-check at 5% noise: what one length-blind check can and cannot discharge (#506, milestone 2, leaf O7)

Status: **research note, new combination proof modulo named audited
imports, independently audited
([psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md)) with no
FAIL; wording repairs R-1, R-2, R-3 and verifier-coverage repair R-4 are
applied here (Section 10) and the repaired version is not re-audited; no
Lean**. Session 50, 2026-12-13, branch
`research/506-s50-psound-20261213`, based on
`origin/research/506-s50-gapmap-20261213` at `902f9003` (which is based
on `origin/optimal-noisy`); repaired on branch
`research/506-s50-psoundfix-20261213`, based on the audit branch
`origin/research/506-s50-psoundaudit-20261213` at `19758859`, with
`origin/optimal-noisy` merged in. It addresses leaf O7 of
[m2-gap-map-506.md](m2-gap-map-506.md) §O7: one length-blind `O(nL)`
certificate self-check discharging the `(P-sound)` halves of several
branch obligations at once (entries E27, and the `(P-sound)` clauses of
E10-E23 there). Exactly `epsilon = 1/20` symmetric substitution; no
other noise rate; no milestone completion is claimed; no general lower
bound is proved. `X5(5)` is open, is not used, and is not assumed
anywhere here (gap map O8, E08). The `X5` notes (in particular any
`X5(5)`-type statement) are not used.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; the estimator gets neither `h` nor
`B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion finite verifier:
[`verify_506_psound_selfcheck.py`](verify_506_psound_selfcheck.py)
(standard library only; integers and `Fraction` only; no floating
point in any decision). It checks the finite constants and finite
counterexamples listed in §9; it does not check any analytical proof.

Labels: **proved here** (argument in this note from the §2 imports),
**imported audited** (named note with an independent PASS audit, at
that scope), **verified finite** (exact bounded computation; evidence
for the listed instances only), **open**, **refuted**.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | One length-blind two-sided self-check for *every* branch output, every `B >= L` | **OPEN**. Not proved here; the obstructions of §§5-6 are exactly what blocks it (cross-length composite separation, candidates of length `> L`). This note does not claim it. |
| 2 | `Psi^sharp` (§2): a length-blind `O(nL)` check for length-`L` candidates, sound for every truth `|S| <= B`, complete on the 9-mer-rigid slice at `B = L` | **PROVED here** (Theorem 1, §3) modulo the audited imports of §2.2, with `C = 2^203` (integer exponent) / `2^206` (general `delta`). This discharges the `(P-sound)` half for any branch wrapped by it, and, for the `Psi^sharp`-wrapped branch, the `B = L` slice `(P-sound)` of gap map O5/E23 for length-`L` candidates (the wrapped `V` half alone already gives `C_0 = 2 x 10^12` there, stronger than `2^203`); it does **not** change O5/E23 for the unwrapped branch, and it does **not** discharge any branch's `(P-complete)` half outside the rigid slice. |
| 3 | Candidate-only score test `s_g = log q_g`, even granting `(O3)` | **REFUTED** exactly (Proposition 2, §4; verifier block D). `(O3)` itself remains **OPEN** as an interface and is never assumed here; `Psi^sharp` bypasses it. |
| 4 | `B`-scaled separation (`kappa L/B^4`) | same-length: **PROVED** at KL level with absolute `kappa = 2 lambda^2` (imported audited, §5). Cross-length: only `kappa = O(1/L)` or exponentially small in `k*` from the inventory; uniform `(US)` **OPEN**. A KL lower bound does not lower-bound Chernoff information; the balanced-second-moment conversion hypothesis is **not established** (imported audit). |
| 5 | Spectrum agreement up to order 9 without rigidity | **REFUTED** (block pair, Proposition 3, §6; verifier block E; also audited Theorem B). |
| 6 | Exact-window / Hamming-ball counting as the self-check signal | **not a uniform route** (mass `<= (19/20)^L`, imported + verifier block F). |
| 7 | `|g| <= B` item | discharged for `Psi^sharp` by its length gate (`\|g\| = L <= B`); for general candidates it must be replaced by the saturated envelope plus separation at `max(B,|g|)` (§4.3) — **open** in general. |

The honest summary for the leaf: a single check *does* exist that is
two-sided on a named slice and sound everywhere for the candidates it
accepts (item 2), and that is the most this packet proves. Every other
branch still needs its own `(P-complete)` decoder and a certificate
check at its own candidate lengths (§7, per branch).

## 1. Setting and the interface

### 1.1 Benchmark (source fact)

Fix `L >= 2`. `C_506 = C_506(L)` is the class of primitive circular DNA
words `S` of length `h = |S| >= L` whose own-length `L`-spectrum fibre
is a singleton. Reads are `n` iid oriented uniform-start length-`L`
windows of `S`, each coordinate independently substituted with
probability `1/20`: `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`;
`lambda = 14/15`. `N*(B,L,delta)` is the minimax requirement with a
comparator that knows `B` but not `h`
([composition3-promise-506.md](composition3-promise-506.md) §1.2).
`t = log2(1/delta) >= 3` for `0 < delta <= 1/8`; `ti = ceil(max(3,t))`.

### 1.2 Definition P / Definition V (imported interface)

From [composition3-promise-506.md](composition3-promise-506.md) §3.2
(audited): a branch `q = (H_q, N_q, out_q)` in worst-case `O(nL)`
word-RAM is *promise-certified* with constants `C_0 >= 1`, `c_q` if

* **(P-complete)** for every `S in H_q`, `B >= |S|`, integer `u >= 3`,
  `n >= N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified
  certificate for a rotation of `S` with probability `>= 1 - 2^-u`;
* **(P-sound)** for every `L >= 2`, `B >= L`, `S in C_506` with
  `|S| <= B`, integer `u >= 3`, `n >= C_0 N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S]
  <= 2^-u`.

`VERIFY_u` is a fixed deterministic `O(nL)` predicate on
`(C, Y_1..Y_n, L)`; **no soundness is assumed of it**. The selector
`X3'` (same note, §3.3, audited) gives error `<= delta` from
`(k+1) 2^-u` when every scheduled branch is promise-certified on its
full home class.

### 1.3 What a candidate-only self-check is (packet goal, restated)

A *self-check* is a fixed deterministic predicate
`Psi(Y_1..Y_n, g, u)` (integer `u >= 3`) that

* is length-blind: it receives only `n, L, u`, the reads, and the
  candidate `g` — never `h` or `B`;
* runs in worst-case `O(nL)` word-RAM on every input (`n >= 1`);
* is two-sided at scale `C N*`: for every truth `S in C_506`,
  `|S| <= B`, every `B >= L`, `n >= C N*(B,L,2^-u)`,
  (accept-correct) `Pr[Psi accepts g] >= 1 - 2^-u` whenever `g` is a
  rotation of `S`, and (reject-wrong) `Pr[Psi accepts g] <= 2^-u`
  whenever `g` is not a rotation of `S` — uniformly over all candidates
  `g`, including read-dependent ones (the strong form, as in
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
  Theorem SG-LONG), or, in the fresh-reads form of the packet, with
  `g` fixed conditionally on an independent branch batch and `Psi` run
  on at most `C N*` fresh reads.

A check satisfying only one half is called one-sided here: soundness
without completeness is the trivial reject-all check, and §7 keeps the
two halves separate for every branch. Theorem 1 below is two-sided
only on its stated slice; its soundness half is general (for the
candidates it can accept).

## 2. The check `Psi^sharp` and its imports

### 2.1 Definition

`Psi^sharp_u(Y, g)` is the conjunction, on the same reads `Y`:

```
Psi^sharp_u  :=  V_{u+2}  AND  Psi_long_{u+2}
```

with a saturated header first: reject unless the encoded length field
of `g` equals `L` (no scan of `g` beyond its header before this test).
The two components are the following imported tests, at integer
exponent `v = u + 2 >= 5`; neither uses `h`, `B`, or any evaluation of
`q_g` (see §4.1).

* **`V_v` (spectrum-rigidity check).** The test `V` of
  [alignment-promise-check-506.md](alignment-promise-check-506.md) §2,
  at exponent `v`: reject unless `|g| = L` and `g` is primitive;
  estimate the cyclic `k_s`-mer spectrum `Dhat`, `k_s = min(9,L)`, by
  the imported order-`<=9` front end at error `2^{-(v+1)}`; accept iff
  `D_{k_s}(g) = Dhat` and `Dhat` is R1 (at most one non-loop out-edge
  per de Bruijn vertex at width `k_s`).
* **`Psi_long_v` (whole-read length guard).** The test `Psi_long` of
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) §3,
  at exponent `v`: the conjuncts `(V)`, `(U')`, `(UM)`, `(BND)`, and
  `(Q)` if `L >= 18` (resp. `(S)` if `L <= 17`), with its step-0 gate
  `n >= 10^7 L(v + ceil(log2 L) + 3)`. Candidate lengths other than
  `L` are already excluded by the header.

### 2.2 Imports (each at its audited stated scope)

| Import | Statement used | Source |
|---|---|---|
| (I-C) exact order-`<=9` recovery | at `n >= 14000 L(t'+ln L)` all order-`<=9` one-hot counts round exactly with probability `>= 1 - 2^{-t'}`, for `h = L` truths | [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §4.1 via [alignment-promise-check-506.md](alignment-promise-check-506.md) §1.1 (C) |
| (I-R1) rigidity | R1 at width `k_s` implies the `k_s`-mer spectrum has a unique rotation-class realization; R1 is decidable from the exact spectrum in `O(L)` | dispatch Theorem A as repaired, via alignment §1.1 |
| (I-Va) `V` accept-correct | on the spectrum-exact event, `V` accepts every `g in [S]` with `S` R1, and nothing else | alignment Lemma 3.1 (deterministic) |
| (I-Vs) `V` reject-wrong | for every `h = L` truth `S` and every `g` (possibly read-dependent) with `g notin [S]`, `Pr[V accepts g] <= 2^{-v}` at `n >= 2x10^12 N*(L,L,2^{-v})` | alignment Theorem 4.1, audited PASS with repairs in [alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md) (status block: `(P-sound)` on the `B=L` class at `C_0 = 2x10^12`, including read-dependent candidates; truths `\|S\| > L` not covered — that half is (I-PL) here) |
| (I-PL) `Psi_long` | completeness at `2^29 L(v+ln L)` when `h=L`, `g in [S]` (failure `<= 2^{-v}`); strong soundness for all `h > L`: `Pr[exists length-L g accepted] <= 2^{-v}` at `n >= 2^200 N*(B,L,2^{-v})`; deterministic, length-blind, `O(nL)` | [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Theorem COMP, Theorem SG-LONG, Corollary SG-ALL (audited PASS with repairs R-1..R-3) |
| (I-STAB) `N*` stability | `N*(B,L,t+s') <= 5^{ceil(s'/2)} N*(B,L,t)` for `s' >= 0` | [composition3-promise-506.md](composition3-promise-506.md) §X2'(c) (audited) |
| (I-MON) `N*` monotonicity + lower bounds | `N*` nondecreasing in `B`; `N*(L,L,delta) >= 10^{-8} L(t+ln L)` | composition3 §X5 items 1,3 (audited) |

No import is used outside its audited scope: in particular (I-Vs) is
never invoked for `h > L`, (I-C) never for `h != L`, and the refuted
`Psi_U` guard route (gap map E21) is never invoked — `Psi_long` is the
repaired test of the guard-long note, whose (SG-2L) half for
`L < h < 2L` is imported through Corollary SG-ALL.

## 3. Theorem 1: `Psi^sharp` is two-sided on the rigid slice and sound for every `B`

**Theorem 1 (proved here modulo the §2.2 imports).**
`Psi^sharp_u` is deterministic, uses neither `h` nor `B`, runs in
worst-case `O(nL)` word-RAM for `n >= 1` on every input (saturated
header first; §3.1), and evaluates no `q_g`. For every integer
`u >= 3`:

* **(completeness, rigid slice)** if `h = L`, `S` is primitive and
  9-mer-R1 at width `k_s = min(9,L)` (every primitive truth when
  `L <= 9`), `g` is a rotation of `S`, and
  `n >= 2^203 N*(L,L,2^-u)`, then
  `Pr[Psi^sharp_u accepts g] >= 1 - 2^-u`;
* **(soundness, all `B`, read-dependent)** for every `B >= L`, every
  `S in C_506` with `|S| <= B`, every candidate `g` (possibly a
  function of the reads) that is not a rotation of `S`, and
  `n >= 2^203 N*(B,L,2^-u)`,
  `Pr[Psi^sharp_u accepts g] <= 2^-u`.

For general `0 < delta <= 1/8`, running `Psi^sharp_{ti}` with
`ti = ceil(max(3,t))` gives both error probabilities `<= delta` at
`n >= 2^206 N*(B,L,delta)` (fresh-reads form: replace the reads by an
independent batch of that size; `g` is then fixed conditionally, and
the same bounds apply a fortiori).

*Proof.* Runtime and length-blindness are §3.1. Fix `u, S, B, g`.

*Completeness.* Let `v = u+2`. `Psi_long_v` fails with probability
`<= 2^{-v} = (1/4) 2^-u` at `n >= 2^29 L(v + ln L)` by (I-PL).
`V_v` fails only on the spectrum-error event, of probability
`<= 2^{-(v+1)} = (1/8) 2^-u` by (I-C) at `t' = v+1` and (I-Va); the
header and primitivity checks pass deterministically for a rotation
of a primitive `S`. Union bound: failure `<= (3/8) 2^-u <= 2^-u`.
Scale: with `x = u + ln L >= 3`, (I-MON) gives
`N*(L,L,2^-u) >= 10^{-8} L x`, while
`2^29 L(v + ln L) = 2^29 L (x+2) <= 2^29 (5/3) L x <= 2^57 N*`
(since `(x+2)/x <= 5/3`), and the `V` scale
`14000 L(v+1+ln L) = 14000 L(x+3) <= 14000 * 2 L x <= 2^57 N*`
(since `(x+3)/x <= 2`); verifier block C checks
`2^29 * 10^8 * 5/3 <= 2^57` and `14000 * 10^8 * 2 <= 2^57` exactly.
Since `2^57 <= 2^203`, the stated scale suffices. (For `L <= 9`,
`k_s = L` and the spectrum graph is a simple cycle, so every primitive
`S` is R1: (I-R1) scope in alignment §3.2.)

*Soundness.* Split on `h = |S|`.

Case `h > L`. Acceptance by `Psi^sharp_u` implies acceptance by
`Psi_long_v`, for some length-`L` word (`|g| = L` by the header;
non-primitive `g` are rejected by both components). By (I-PL) strong
soundness through Corollary SG-ALL, the probability that any such `g`
is accepted is `<= 2^{-v}` provided
`n >= 2^200 N*(B,L,2^{-v})`. By (I-STAB) with `s' = 2`,
`N*(B,L,2^{-v}) <= 5 N*(B,L,2^-u) <= 8 N*`, so
`n >= 2^203 N*(B,L,2^-u)` suffices (verifier block C:
`5 * 2^200 <= 2^203`). The bound is uniform over `g`, hence covers
read-dependent `g`.

Case `h = L` (so `B >= L` arbitrary). Acceptance of a wrong `g`
implies `V_v` accepts it. By (I-Vs) this has probability
`<= 2^{-v} <= 2^-u` provided `n >= 2x10^12 N*(L,L,2^{-v})`. By
(I-STAB) and (I-MON),
`N*(L,L,2^{-v}) <= 5 N*(L,L,2^-u) <= 5 N*(B,L,2^-u)`, so
`n >= 10^13 N*(B,L,2^-u)` suffices, and `10^13 <= 2^44 <= 2^203`
(verifier block C).

*General `delta`.* `2^{-ti} <= 2^{-t} = delta` and the exponent shift
`ti - t <= 1` costs a factor `<= 5` by (I-STAB), so
`2^203 * 5 <= 2^206` (verifier block C) at `n >= 2^206 N*(B,L,delta)`.
`[]`

### 3.1 Runtime accounting

The header test reads one encoded length field and rejects in `O(1)`
words if it is not `L`; a candidate with `|g| = L` is then read in
`O(L)`. Above the header, `V_v` is `O(nL)` for every `n >= 1`
(alignment §2 work paragraph, audited PASS) and `Psi_long_v` is
`O(nL)` for `n >= 1` ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
§3 runtime paragraph, proved there from its imports; all threshold
comparisons are exact by squaring rationals — verifier block G
checks the squaring logic on a grid). The conjunction is therefore
worst-case `O(nL)` with an absolute constant, on every input,
including undersampled ones (both components abstain/reject below
their gates). The remaining constant-factor work of
`Psi_long`'s `(BND)` preprocessing is `O(L^2)` absorbed at its gate as
accounted in the guard-long note; nothing here recharges it.

**Corollary 1 (wrapped branches).** Let `out` be any branch (any work
budget, any randomness, sharing the reads or not) and let `out^sharp`
return a verified pair only when `Psi^sharp_u` accepts the emitted
`g` (abstaining otherwise, in particular when `|g| != L`). Then
`out^sharp` is `(P-sound)` at `C_0 = 2^203` (integer `u`; `2^206` for
general `delta`) for *every* truth `|S| <= B`, with no hypothesis on
`out`. Its `(P-complete)` holds exactly on
`{S : h = L, S R1 at width k_s, out returns a rotation of S with
probability >= 1 - 2^-u}` (intersected with the scale). In particular,
for the `Psi^sharp`-wrapped branch, the `B = L` slice `(P-sound)` (gap
map O5/E23) is discharged for length-`L` candidates; for that wrapped
reading the `V` half alone already gives `(P-sound)` at
`C_0 = 2 x 10^12` (alignment Theorem 4.1), stronger than `2^203`, and
O5/E23 stays open for the unwrapped `X10'`. The `|S| > L` guard half
(gap map E20) that `Psi_long` already supplies is retained.

*Proof.* The wrong-acceptance event of `out^sharp` is contained in
that of `Psi^sharp_u`; Theorem 1 applies. Completeness is the
intersection statement. `[]`

Corollary 1 is the precise sense in which a shared check discharges a
`(P-sound)` half here: soundness is unconditional on the branch, but
completeness is bought only on the rigid slice. A branch whose home
class is disjoint from that slice (all of `X7'`-`X9'` on their home
truths, §7) gains a formally sound wrapper and no usable completeness
from it.

## 4. The `(O3)` and `|g| <= B` items

### 4.1 `(O3)` is bypassed by `Psi^sharp`, and remains open in general

`(O3)` is the interface, recorded open in
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
§6.5: exact `O(L)`-per-read evaluation of
`q_g(y) = 60^{-L} |g|^{-1} sum_x 57^{m_x(y)}`, including finite-word
precision for `log q_g`. `Psi^sharp` never evaluates `q_g`: `V_v`
uses order-`k_s <= 9` counts (a constant-size `4^{k_s}` tensor
inversion, `O(1)` in `L`), and `Psi_long_v` uses letter counts, letter
variances, and the `16(L-1)` lag products `M(a,Y_0) M(b,Y_{L-s})` per
read. So Theorem 1 is unconditional on `(O3)`.

For the record, the *displayed* exact evaluation of `q_g(y)` costs
`|g|` windows times `L` match tests per read, i.e. `n |g| L` in total
— a ratio of `|g|` to the `O(nL)` budget (this is
cost accounting for the displayed algorithm, **not** a lower bound
against other algorithms, and no `O(L)`-per-read method is known to
me in the audited notes). `(O3)` is therefore left open exactly as
the audit leaves it, and nothing in §§3, 5, 6 assumes it.

### 4.2 Even granting `(O3)`, the score test is refuted

**Proposition 2 (verified finite here; verifier block D; also
Proposition 5.1 of [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md),
audited).** At `L = 2`, let `g = 0011` and `S = 01` (embedded in DNA).
Both are primitive with singleton own-length `2`-spectrum fibres
(exhaustive DNA enumeration in the verifier), and the statistic
`T_g(y) = sum_{w in W_g} 57^{#matches(y,w)}` — hence also
`s_g = log q_g = log(60^{-L} T_g / |g|)` — has *exactly the same law*
under `q_g` and under `q_S`, while `q_g != q_S`
(exact `TV > 0`). Consequently every test based on `s_g` alone has
error probabilities summing to `1` on this pair, at every threshold
and every `n`: the constant-threshold score test of the audited
Proposition 5.4 and its `B`-scaled repair are both refuted. The
mechanism is the audited identity
`E_{q_S} s_g - E_{q_g} s_g = -KL(q_S||q_g) - (H(q_S) - H(q_g))`:
the mean shift is not controlled by `KL` alone.

### 4.3 `|g| <= B`: discharged for `Psi^sharp`, open as a general item

For `Psi^sharp`, accepted candidates satisfy `|g| = L <= B` whenever
`B >= L`, so the item is discharged by the gate (verifier block G).
For a general candidate this item cannot be tested length-blindly
(`B` is unknown). The usable substitutes are: (i) the saturated
envelope `|g| <= n + L + 1` of the shared verifier
([shared-verify-composition-506.md](shared-verify-composition-506.md)
§2.2), which keeps `O(|g| L) = O(nL)` when `n >= L` since
`(n+L+1)L <= 3nL` (verifier block F grid); and (ii) any separation
argument must then run at ceiling `max(B, |g|)`, which at
`n ~ N*(B)` is insufficient when `|g| >> B`. A general check for
`|g| > L` must therefore also enforce a computable ceiling such as
the dispatch `U` of [composition3-promise-506.md](composition3-promise-506.md)
§X1' — proposed here as a design requirement, **not** proved sound
in general (see §8).

## 5. The `B`-scaled separation suggestion, checked

Gap map O7 suggests "a proved `B`-scaled separation lemma plus the
`(O3)` and `|g| <= B` items". §§4.1-4.3 dispose of the two items for
`Psi^sharp`. The separation lemma itself, from the audited inventory
([regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) §2,
with [nstar6-same-length-support-506.md](nstar6-same-length-support-506.md)
and [nstar7-cross-length-kstar3-506.md](nstar7-cross-length-kstar3-506.md),
audited), is:

| Case | KL lower bound | Normalised `kappa` in `kappa L/B^4` |
|---|---|---|
| same length, first differing marginal order `m >= 1` | `(1/2)(4 lambda^2)^m / h^2 >= 2 lambda^2 / h^2` | `2 lambda^2 = 392/225`, **absolute** (refined: `8 lambda^4` for `k* >= 2`) |
| cross length, `k* = 1` | `2 lambda^2 / (h^2 h'^2) >= 2 lambda^2 / B^4` | `2 lambda^2 / L` |
| cross length, proportional, `k* >= 2` | `8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2)` | `O((28/31)^{2k*} / L)`; at `k* = L`, `L/kappa > L^2` for `L >= 20` (verifier block B, all `L = 2..200`) |

(`1/h^2 >= L/B^4` because `h <= B` gives `L h^2 <= B^3 <= B^4`.)
So the only case with an absolute `kappa` is the same-length case.
Uniform cross-length `(US)` (`kappa = Omega(1)` for all pairs) is
**OPEN** (nstar7 §6, audited; gap map O8/E08 is the related but
distinct `X5(5)` statement, also open and unused here).

Two warnings, both imported audited, block converting this inventory
into a self-check:

* **KL does not lower-bound Chernoff.** `C(q_S,q_g) <= min(KL, KL')`,
  so a `B`-scaled KL lower bound gives no testing exponent. The
  conversion in [regime-r2-promise-check-506.md](regime-r2-promise-check-506.md)
  Lemma 4.1 needs the balanced second-moment hypothesis
  `max_s f''(s) <= a * kl`; the audit
  ([regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md) §3.3)
  records that this hypothesis is **not established** (`a = 4` fails
  on the exact class pair `q_01, q_0011`). I do not recompute that
  ratio here (it is a labelled float computation in the source).
* **The necessary condition is weaker.** Any branch whose two error
  probabilities are both `<= 2^-u` (e.g. a promise-certified branch) at
  scale `n` forces `KL(q_S||q_g) >= 2(1-2^{1-u})^2 / n`
  (Pinsker, regime-r2 §2.3) — i.e. order `L/(B^4 u)`, below `(US)` by
  a factor `u`. `(P-sound)` alone is one-sided (reject-all satisfies
  it) and gives no such bound. Necessary only; it certifies no test.

The composite statement a general self-check would need —
`n * C(q_S,q_g) >= u ln 2 - O(1)` for every cross pair `(S,g)` at
`n >= C N*` — is the **open** composite Chernoff problem of
regime-r2 §6.3. Theorem 1 does not use it: rigidity (I-R1) replaces
separation at `h = L`, and the KEY-L integrality argument inside
(I-PL) replaces it for `h > L` against length-`L` candidates.

## 6. Two further candidate-only routes that do not work

**Proposition 3 (verified finite here; verifier block E; also
Theorem B of [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md),
audited).** The block pair `S = A^9 C A^9 G A^9 T`,
`S' = A^9 C A^9 T A^9 G` (`L = 30`) are primitive, are not rotations
of each other, and have identical cyclic `9`-mer spectra. Hence
"accept iff the order-9 spectrum matches" accepts the wrong word
with probability `>= 1 - 2^-u` on the spectrum-exact event: the
rigidity step in `V_v` is load-bearing, and no spectrum-only check
at fixed width `9` is `(P-sound)`. (This is a statement about that
check design, not a lower bound.)

The remaining routes suggested in the audit trail fail as follows
(imported, not reproved): pair-marginal-only length determination is
refuted by the collision family of
[pair-length-collision-506.md](pair-length-collision-506.md)
(lengths `7k` vs `14k` with identical normalised pair signatures at
`L = 4k+1`; independently reviewed, restricted scope — a refutation
of that method only); exact-window counting loses `e^{Theta(L)}`
because `q_g(w) <= (19/20)^L` (regime-r2 §5.2; verifier block F
checks `(19/20)^100 < 1/100`); and the `STRUCT` tag of the shared
verifier accepts every spectrum-consistent word, wrong ones included
([shared-verify-composition-506.md](shared-verify-composition-506.md) §5),
so `VERIFY_u` alone is not a self-check.

## 7. Per-branch consequences: exactly what each branch still needs

Candidate lengths are the home-regime lengths of
[composition3-promise-506.md](composition3-promise-506.md) §X4.
"Psi-sharp component" means Corollary 1 applied to that branch.

| Branch | Home candidates | Psi-sharp component | Already audited (gap map) | Still needs |
|---|---|---|---|---|
| `X6'` (`R4`, dense) | `\|g\| >= K4` | none usable: correct outputs are rejected by the length gate | full on `R4` via `G*` (E09) | nothing from this check; stale "(P-sound) OPEN" for `X6'` in composition3 §6.4 is superseded (gap map §4 item 1) |
| `X7'` (`R3`, dense-intermediate) | `K <= \|g\| < K4` | formal `(P-sound)` wrapper only (Corollary 1); no completeness on home truths | `Q=2` slice `H7^2` full (E12, E28); subclass `(D)+(A)-(E)` h-correct (E11) | a correct general `R3` decoder (gap map O1) **first**, then a certificate check for `\|g\| > L` (cross-length separation, §5) |
| `X8'` (`R2`, middle band) | `6L/5 <= \|g\| < K` | formal `(P-sound)` wrapper only | `W_band` (E14), `H_gamma3` (E15) full via their own tags | decoder + check on `R2_open` (gap map O2) |
| `X9'` (`R1`, near-full) | `L < \|g\| < 6L/5` | formal `(P-sound)` wrapper only; its length-`L` guard component is `Psi_long` | `W_R1` covered in the shared composition (E17, E26; Theorem 4.4 of shared-verify) | decoder + check on `R1 \ W_R1` (gap map O3) |
| `X10'` (`R0`, full-read) | `\|g\| = L` | **both halves on the rigid slice** (Theorem 1); `(P-sound)` for all `B` (Corollary 1) — for the wrapped branch this discharges gap-map O5/E23 for length-`L` candidates, and at `B = L` the wrapped `V` half alone gives the stronger `2 x 10^12`; E23 stays open for the unwrapped branch | `H_R1` slice branch (E19, E29); `L < 400` via `SHORT` tag 10 subject to gap-map §4 item 12 | `(P-complete)` on all of `H_10`: an `O(nL)` decoder for every primitive length-`L` word at the sharp scale, including non-R1 truths (block family; the `(H)\R1` witness of alignment §5) — gap map O4/E22 remainder pieces. `Psi^sharp` rejects correct non-R1 outputs by design. |

Two consequences worth stating plainly. First, wrapping `X7'`-`X9'`
branches with `Psi^sharp` does not advance them: their correct
outputs have length `> L` and are rejected, so the wrapped composite
has `(P-complete)` vacuously on their home classes and
`(P-sound)` nowhere vacuous there (for `h > L` every length-`L`
candidate is wrong, and Theorem 1 is exactly what bounds its
acceptance probability by `2^-u`). Second, for `X10'` the remaining
obstruction is now cleanly separated: soundness for length-`L`
candidates is supplied (Theorem 1), so any future `X10'` sub-branch
that decodes a non-R1 piece needs only its own *completeness* signal
(a tag check it can pass), with `Psi^sharp` retained as the guard
against wrong length-`L` outputs and against long truths. The
`H_R1` tag-12 branch (E19/E29) is exactly such a per-piece check,
with `Psi_long` in place of the refuted `Psi_U` route (gap map
§4 item 11).

## 8. What a generalisation to `|g| > L` would need (open, not assumed)

A two-sided check for candidates of length `> L` would need, at
minimum: (i) exact recovery of the order-`<=9` spectrum for truths of
length `h <= B` at the `N*` scale, with the cross-length frequency
gap `1/(h|g|)` respected — the imported (I-C) is stated only at
`h = L`; (ii) a guard integrality lemma generalising KEY-L from
`|g| = L` (where `Var_g(count_a) = 0`) to general `|g|`; and (iii) a
cross-length separation/Chernoff statement (§5). None of (i)-(iii) is
supplied by an audited note at that generality, and none is assumed
here. This is a list of missing inputs, not a lower bound: no
general word-RAM or sample lower bound for a self-check is known or
claimed.

## 9. Finite verifier

`python3 docs/research/verify_506_psound_selfcheck.py` (standard
library only; integers and `Fraction` only; no randomness; no
floating point in any decision) checks:

* **[A]** the `ln 2` bracket `69/100 < ln 2 < 7/10` by the
  `atanh(1/3)` series with geometric tail;
* **[B]** the separation constants: `8 lambda^4 = 307328/50625`,
  `2 lambda^2 = 392/225`, `(28/31)^2 = 784/961`,
  `lambda * 30/31 = 28/31`; monotonicity of
  `(1/2)(4 lambda^2)^m`; the normalisations
  `kappa_cross(k*=1) = 2 lambda^2/L`; and, for every `L = 2..200`, the
  proportional identity `kappa_prop(k*=L) = 32 lambda^4 (28/31)^{2L-4}/L`,
  the monotonicity of `L/kappa_prop`, and `L/kappa_prop > L^2` for
  `L >= 20`;
* **[C]** the `Psi^sharp` constant algebra: `5 * 2^200 <= 2^203`,
  `5 * 2^203 <= 2^206`, completeness allocation `1/4 + 1/8 <= 1`,
  `14000 * 10^8 * 4/3 <= 2x10^12`, `2^29 * 10^8 * 5/3 <= 2^57`,
  `10^13 <= 2^44 <= 2^203`, and `ceil(log2 L)` bounds on a grid;
* **[D]** Proposition 2 exactly: both laws sum to `1`; the `T_g`
  distributions under `q_g` and `q_S` are equal; `TV(q_g,q_S) > 0`
  exactly; singleton fibres by exhaustive DNA enumeration
  (`16` words at length 2, `256` at length 4); primitivity;
* **[E]** Proposition 3 exactly: block-pair lengths, primitivity,
  non-rotation, and identical cyclic `9`-mer multisets;
* **[F]** `(19/20)^100 < 1/100` and monotonicity of `(19/20)^L`; the
  integer form `T_g(y) <= |g| 57^L` of the exact-window mass bound
  `q_g(y) <= (19/20)^L` on exhaustive small instances; the envelope
  `(n+L+1)L <= 3nL` on a grid with `n >= L`;
* **[G]** the quantifier edge cases: `delta = 1/8` gives `t = 3` and
  `ti = 3`; on the grid `t in [3,20]`, `ti = ceil(max(3,t))` satisfies
  `ti >= t` and `ti - t < 1`, so the shift costs at most `5`; for every
  `B >= L`, `h in [L,B]` splits into `h = L` and `h > L`; the exact
  squaring logic for threshold comparisons on a rational grid; and
  disjointness of rotation classes of different lengths;
* **[H]** the regime check that a length-`L` candidate is in `R0` only
  (`L < 6L/5 <= K < K4 = 64K`, so it lies in none of `R1`-`R4`);
* **[I]** the `L <= 9` fact used in Theorem 1's completeness proof:
  every primitive DNA word of length `L <= 9` is `R1` at width `L`
  (exhaustive over all DNA words with `L <= 9`).

Recorded output (2026-12-13, tail):

```
== [F] exact-window mass and saturated envelope ==
[ok] [F] (19/20)^100 < 1/100 (exact-window mass is exponentially small)
[ok] [F] (19/20)^L decreasing for L = 2..200
[ok] [F] q_g(y) <= (19/20)^L on exhaustive small instances (T <= h*57^L, integer form)
[ok] [F] envelope n=2,L=2: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=3,L=2: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=3,L=3: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=10,L=2: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=10,L=3: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=10,L=10: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=100,L=2: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=100,L=3: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=100,L=10: (n+L+1)*L <= 3*n*L
[ok] [F] envelope n=100,L=100: (n+L+1)*L <= 3*n*L
== [G] quantifier edge cases: delta = 1/8, ti = ceil(max(3,t)), B = L vs B > L ==
[ok] [G] delta=1/8: t=3, ti=ceil(max(3,t))=3, 2^-ti = 1/8
[ok] [G] t in [3,20]: ti = ceil(t) satisfies ti >= t and ti - t < 1
[ok] [G] the exponent shift ti-t < 1 costs 5^ceil((ti-t)/2) <= 5
[ok] [G] for every B >= L: h in [L,B] splits into h=L and h>L; L <= B
[ok] [G] q > c+tau iff q>c and (q-c)^2>tau^2 (tau>=0, exact grid)
[ok] [G] rotation classes of different lengths are disjoint
== [H] regime lengths: Psi-sharp length gate vs branch homes ==
[ok] [H] a length-L candidate is in R0 only (L < 6L/5 <= K < K4=64K)
== [I] primitive length-L truths are R1 at width L (L <= 9) ==
[ok] [I] DNA: every primitive word L<=9 is R1 at width L (exhaustive; first failure None)
OK: all psound-selfcheck checks passed
```

The computations are evidence
for the finite instances and exact constants listed; the
all-parameter statements are Theorem 1 and Propositions 2-3 above.

## 10. Repairs after audit

The independent audit
[psound-selfcheck-audit-506.md](psound-selfcheck-audit-506.md)
(branch `research/506-s50-psoundaudit-20261213` at `19758859`) audited
this note and its verifier at `fbb4e31c`. It records no FAIL: the
theorem survives, and the repairs are wording and verifier coverage,
not mathematics (audit §0). All four repairs are applied here; the
repaired version is not re-audited.

1. **R-1 (Section 7, wording).** The wrapped `X7'`-`X9'` composites
   were called "`(P-sound)` vacuously". `(P-sound)` is not vacuous
   there: for `h > L` every length-`L` candidate is wrong, and
   Theorem 1 is exactly what bounds its acceptance. Only
   `(P-complete)` is vacuous on those home classes. The sentence is
   corrected; the conclusion (the wrapper does not advance those
   branches) is unchanged.
2. **R-2 (Section 5, wording).** The Pinsker sentence now assumes both
   error probabilities `<= 2^-u` (e.g. a promise-certified branch),
   not `(P-sound)` alone: `(P-sound)` is one-sided and is satisfied by
   reject-all. The use in the note (the necessary condition is weaker
   than `(US)`) is unaffected.
3. **R-3 (Section 7 and the two earlier statements of the same claim).**
   The O5/E23 discharge is qualified to the `Psi^sharp`-wrapped branch;
   for that wrapped reading the `V` half alone already gives
   `(P-sound)` at `C_0 = 2 x 10^12` (alignment Theorem 4.1), stronger
   than `2^203`. O5/E23 stays open for the unwrapped `X10'`.
4. **R-4 (verifier coverage).** `verify_506_psound_selfcheck.py` now
   also checks the `ti = ceil(max(3,t))` conversion, the `delta = 1/8`
   boundary, the `h = L` / `h > L` split, the `L <= 9` R1 fact
   (exhaustive over DNA words) and the all-`L` monotonicity of
   `L/kappa` (`L = 2..200`); the tautological `[F]` cost accounting,
   `[G]` `|g| = L <= B` grid and `[H]` `L == L` check are replaced by
   real checks (the exact-window mass in integer form, the quantifier
   edge cases, the `R0`-only regime check). Section 9 is updated to
   match; the verifier now has 82 exact checks and runs in about 12 s.

## 11. Ledger

**Question.** At exactly `epsilon = 1/20` and under the #506 scope
lock, can one length-blind `O(nL)` self-check, using at most
`C N*(B,L,delta)` reads uniformly in `B >= L`, `0 < delta <= 1/8`,
accept a branch candidate `g` with probability `>= 1 - delta` when
`g` equals the truth and reject with probability `>= 1 - delta`
whenever it differs — discharging the `(P-sound)` halves of several
branch obligations at once — and what do the `(O3)` and `|g| <= B`
items and a `B`-scaled separation lemma contribute?

**Result.** No single check covering every branch is proved, and the
obstructions are now pinned to named open items. What is proved
(Theorem 1, modulo audited imports): `Psi^sharp = V_{u+2} ∧
Psi_long_{u+2}` is length-blind, `O(nL)` on every input, `(O3)`-free,
sound for every truth `|S| <= B` and every (read-dependent) wrong
candidate at `C = 2^203` (integer `u`) / `2^206` (general `delta`),
and complete exactly on the rigid slice (`h = L`, 9-mer R1; all
primitive truths for `L <= 9`). Wrapping any branch with it gives
`(P-sound)` unconditionally (Corollary 1), discharging the `B = L`
slice `(P-sound)` for `X10'` length-`L` candidates; completeness
outside the rigid slice, and every `X7'`/`X8'`/`X9'` home-class
obligation, still need their own decoders and checks (§7 table).
`(O3)` is bypassed, not resolved; even granted, the score route is
exactly refuted (Proposition 2). `|g| <= B` is discharged by the
length gate for this check and remains open as a general item
(§4.3). The `B`-scaled separation suggestion is proved only
same-length at KL level (`kappa = 2 lambda^2`); cross-length uniform
separation and the Chernoff conversion are open (§5). `X5(5)` is
unused throughout.

**Epistemic class.** New combination proof (Theorem 1, Corollary 1)
modulo audited imports at their stated scopes; two exact finite
refutations recomputed here (Propositions 2-3, also present in
audited notes); imported audited inventory and audits for §5-§6.
Not Lean, not an audit of this note, no lower bound, no milestone
completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented uniform-start common-length
reads; `N*` with a `B`-knowing comparator; `t >= 3` / integer
`u >= 3`; Definition P with Definition V; the §2.2 imports at their
audited scopes (in particular (I-C) only at `h = L`, (I-Vs) only at
`h = L`, (I-PL) via the repaired `Psi_long`); candidate headers carry
an encoded length field (shared-verifier envelope).

**Evidence.** Theorem 1 and Propositions 2-3 above;
`verify_506_psound_selfcheck.py` (86 exact checks, §9); the audited
notes in §2.2, §5 and §6 at `902f9003`/`59dd9363`.

**Failed approaches.** Candidate-only score test at any threshold
scale (Proposition 2: identical distributions). Spectrum agreement
without rigidity (Proposition 3: block pair). Pair-marginal-only
length determination (collision family, imported). Exact-window
counting (mass `<= (19/20)^L`). Deriving a Chernoff exponent from
the KL inventory (wrong direction; conversion hypothesis not
established). Assuming `(O3)`, cross-length `(US)`, `X5(5)`, or the
refuted `Psi_U` guard route. Treating a formally sound wrapper as
useful for branches whose home candidates it rejects (§7).

**Recommended next packet.** (i) Independent audit of this note,
especially Theorem 1's scale conversions and §3.1 runtime charging.
(ii) The `|g| > L` generalisation needs (§8): exact order-9 recovery
for `h <= B` with the `1/(h|g|)` gap, a KEY-L analogue at general
`|g|`, and cross-length separation — attack (i) first, as it is
purely a Bernstein/union-bound strengthening of (I-C). (iii) For
`X10'`, per-piece completeness signals for the non-R1 remainder
(gap map O4), with `Psi^sharp` retained as guard.

**Branch and commit.** `research/506-s50-psound-20261213`, based on
`origin/research/506-s50-gapmap-20261213` at `902f9003`; this note
and `verify_506_psound_selfcheck.py` are committed on it (signed;
see branch history).
