# Focused re-audit of the `R2_open` repairs R1-R4 (#506 milestone 2, `O2`, exactly `epsilon = 1/20`)

Status: **research re-audit note.** Session 50, 2026-12-15, branch
`research/506-s50-r2openreaudit-20261215`, based on
`origin/research/506-s50-r2openaudit-20261215` (tip `7a314852`; repairs
R1-R4 in `f79a32c5`, the audit checker in `d270654c`, the audit note in
`b2b0004a`). Exactly `epsilon = 1/20` symmetric substitution throughout;
no other noise rate is considered. No Lean, no manuscript change, no
milestone completion.
**`(SUP')` on `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.**

This note re-audits only the four repairs applied to
[r2-open-506.md](r2-open-506.md) by the independent audit
[r2-open-audit-506.md](r2-open-audit-506.md), from the definitions, in my
own words. It does not use the author's verifier
(`verify_506_r2_open.py`) or the auditor's verifier
(`verify_506_r2_open_audit.py`) as evidence: every finite fact below is
recomputed by a separate exact checker,
[verify_506_r2_open_reaudit.py](verify_506_r2_open_reaudit.py) (standard
library only; exact integers and `Fraction`s; no floating point in any
decision; no randomness; 131 exact checks in about 3 seconds). The
analytical steps are re-proved here from the definitions and the imported
audited statements. Agreement between workers is not a promotion of a
claim to a stronger epistemic class.

Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly
`epsilon = 1/20`; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`,
including preprocessing and output).

## 0. Verdicts, per repair

| Repair | Subject | Verdict | Where |
|---|---|---|---|
| R1 | the repaired sub-read class: Definition 3.1, Theorem 3.1, Theorem 3.2, Corollary 3.3 | **PASS (proved)**; one further text repair in the abstract, §4 and the ledger, and three in the gap map | §1 |
| R2 | the `345` frontier: necessary only for `m`-full-read branches, not tight | **PASS in the note; FAIL in the `O2` progress entry of the gap map** (unqualified "a certified branch must inspect at least `345` reads"), repaired here | §2 |
| R3 | "not superseded by" wording; Theorem 2.2 at `L >= 400` with `h-L >= 2` | **PASS**; a minor imprecision in the audit note's explanation is flagged | §3 |
| R4 | the replacement instance `L = 9`, `h = 11` is in `R2` | **PASS (exact)** | §4 |
| Status | `O2` stays `OPEN`, no leaf changes status | **PASS**: `verify_506_m2_gap_map.py` reports 680 checks passed | §5 |

No repair is refuted. The R1 theorem is true as repaired; R2 was
incompletely propagated to the gap map; R3 and R4 are correct.

## 1. R1: the repaired sub-read class and the interface theorem

### 1.1 The repaired class, precisely

An **interface** is the producer `out_q` together with the certificate
verifier `VERIFY_u` (Definitions V and P of
[composition3-promise-506.md](composition3-promise-506.md) §3.2, audited).
On a run with read tuple `Y = (Y_1, ..., Y_n)`, let `Q_j(Y)` be the set of
positions of read `Y_j` inspected by the whole interface (producer and
verifier together, over all their queries). The **extent** of a finite set
`P` of positions is `max P - min P + 1` (and `0` for the empty set).

**Definition (sub-read interface; repaired).** An interface is *sub-read*
if, for every read `j` and every run, `extent(Q_j(Y)) <= L-1`. Equivalently:
on every read, the whole interface inspects only positions contained in a
single interval of length `L-1` (the interval may depend on the run).
Randomization and adaptivity are allowed: the condition is required on
every run, and the interval may depend on the letters seen and the coins.
The class is a property of the **whole interface**, not of the producer
and the verifier separately.

The pre-repair reading ("every single query has extent at most `L-1`") is
strictly weaker: two extent-`1` queries at positions `0` and `L-1` have
union extent `L` and recover the two-block statistic. The repaired class
is not a cosmetic rewording; it is the correct hypothesis for blindness.

### 1.2 The theorem, proved from the definitions

**Interval lemma.** Let `S`, `T` be cyclic words of equal length `h`, let
`k0 <= h`, and suppose `N_{k0}(S) = N_{k0}(T)` (equal multisets of length-
`k0` windows). Fix an interval `J` of `k0` positions of a read. Then the
joint law of the read letters on `J` is the same under `S` and under `T`.

*Proof.* A read is a noisy copy of a uniform-start length-`L` window of the
truth. On `J`, as the start runs over the `h` positions, the underlying
window runs over every cyclic `k0`-window of the truth exactly once, and the
substitution channel is applied coordinatewise. So the law is
`(1/h) sum_w P_noisy(w)` over the multiset `N_{k0}`; the multiset is equal.
∎

(This is the per-read blindness statement of
[r2-mass-fp-506.md](r2-mass-fp-506.md) §4.1 at its audited repair
`E <= k0`, used here only for a single position set per read, as audited.)

**Theorem (cross-read blindness for the whole interface; proved here).**
Let `S`, `T` be cyclic words of equal length `h >= L` with
`N_{L-1}(S) = N_{L-1}(T)`. Let `I` be any sub-read interface in the sense
of §1.1 (possibly randomized and adaptive). Then for every `n >= 1` the
law of the complete transcript of `I` on `n` iid reads is the same under
`S` and under `T`. In particular the output law is the same, for every
`n`.

*Proof.* Condition on the coin sequence; it suffices to prove equality for
each fixed deterministic run of coins, since the transcript law is the
mixture over coins.

Induction on the query index, the invariant being that the transcript so
far has the same law under `S` and `T`. Suppose the next query inspects
positions `P` of read `j` (the producer and verifier queries are treated
identically; a verifier call is just more queries). Let `P'` be the set of
positions of read `j` inspected before. By sub-read-ness,
`extent(P' union P) <= L-1`, so there is an interval `J` of `L-1`
positions containing both (extend the span arbitrarily to length `L-1`).
Given the transcript so far, `J` is determined (`P'` and `P` are
deterministic functions of the transcript and the coins). The conditional
law of the answer on `P` given the answers on `P'` is a ratio of
marginals of the read's joint law on `J` (for the new positions) and on
`P'` (for the conditioning); both are marginals of the same joint law on
`J`, which by the interval lemma is identical under `S` and `T` for every
fixed `J`. Hence the conditional law of the answer is identical, and the
transcript invariant is preserved. Different reads are independent, so
conditioning on the whole transcript factorizes over reads; adaptivity
across reads is covered by the same induction because the next query's
read and positions are deterministic functions of the transcript.

After all queries, the transcript law is equal. The output is a function
of the transcript (and the coins), so the output law is equal; averaging
over coins concludes. ∎

The proof covers exactly what was asked: producer and verifier together,
randomized (condition on coins), adaptive (induction on queries), and all
`n` (independence plus the per-read invariant). No step uses more than the
extent bound `L-1` on the union per read.

### 1.3 Finite checks (exact, independent)

* At `L = 400`, `h = 1200` on the pair of §2.1 of the note:
  `N_{399}(S) = N_{399}(T)` as exact multisets of 1200 strings; each
  single-letter marginal agrees; the two-block joint law of positions
  `(0, L-1)` differs (exact `Fraction`s over the kernel with denominator
  `60`).
* Small instance (`L = 6`, `h = 18`, an explicit `v` found by search):
  the joint letter law on each of the two intervals of length `L-1` is
  equal under `S` and `T`; every position family of extent `<= L-1` is
  blind (all of them are checked); the two-block family and the full read
  both separate.
* Brute-force total variation of the full read law equals
  `||R||_1/(2h)` on the small instance (`R` from the exact signed window
  mixture), checking Lemma 4.1's identity independently of the author's
  code.
* A concrete randomized adaptive sub-read interface (a coin picks the
  interval of length `L-1`; three positions are queried adaptively inside
  it) has an identical exact transcript law under `S` and `T` for
  `n = 1, 2, 3`; the non-sub-read two-block interface has different laws.

### 1.4 The repaired class still excludes the two-block and every full-read statistic

The union of the two extent-`1` queries at positions `0` and `L-1` has
extent `L > L-1`, so the two-block statistic is outside the class; a full
read (all `L` positions) has extent `L`, so every full-read statistic is
outside. This is not vacuous: both statistics genuinely separate the pair
(`N_L(S) != N_L(T)`; the two-block law differs, checked exactly at
`L = 400` and on the small instance). So the repaired theorem cannot be
extended to them by extent alone, consistent with Proposition 3.4 of the
note. The class is narrow: it excludes every branch that reads one full
`L`-mer, hence all full-read branches; no general lower bound is claimed.

### 1.5 Remaining text: found and repaired

The repaired theorem is correct, but three formulations in
[r2-open-506.md](r2-open-506.md) still used an ambiguous pre-repair phrase
("never inspect `L` consecutive positions of one read"): the abstract,
§4's opening sentence, and the ledger. A union of positions `{0, L-1}`
contains no `L` consecutive positions yet has extent `L`, so the phrase is
literally satisfied by the two-block interface while the precise class is
not. I replaced all three by "the union of inspected positions on one read
has extent at most `L-1`".

In the `O2` progress entry of [m2-gap-map-506.md](m2-gap-map-506.md) the
same ambiguous phrase appeared, together with two pre-repair claims: that
"read-local de Bruijn-walk certificates with `k <= L-1` cannot certify a
branch (Corollary 3.3)" -- the repaired Corollary 3.3 says the opposite,
that a full de Bruijn walk is **not** sub-read and is not excluded -- and
the unqualified "a certified branch must inspect at least `345` reads as
full `L`-mers". All three are repaired on this branch (§2).

The audit note [r2-open-audit-506.md](r2-open-audit-506.md) mentions the
per-query reading only as the historical pre-repair state, always labelled
("before R1", "the per-query definition", "under the per-query
definition"). That is correct usage and needs no repair.

## 2. R2: the `345` frontier wording

### 2.1 What the note now says

The note states the bound only for `m`-full-read interfaces and calls it
necessary, not tight: in the abstract ("every certified `m`-full-read
branch has `m >= 345` at `u = 3` (Proposition 4.2; a necessary condition,
not shown tight)"), in §4.2 ("it does not exclude full-read verifiers, it
says nothing about branches that are not `m`-full-read for any small `m`,
it is not shown tight (no branch at `m = 345` is constructed)") and in the
ledger. This matches the proof.

### 2.2 Exact arithmetic (recomputed)

`TV = 196/(225L)`; at `L = 400`, `TV = 49/22500`. The obstruction is
`m * TV < 1 - 2^(1-u)`:

```
u = 3:  344 TV = 16856/22500 < 3/4 = 16875/22500 <= 16905/22500 = 345 TV
u = 4:  401 TV < 7/8 <= 402 TV        u = 5:  430 TV < 15/16 <= 431 TV
```

So at `u = 3` every `m <= 344` is obstructed and `m >= 345` is necessary;
the same with `402, 431` at `u = 4, 5`. The threshold is not tight: no
branch at `m = 345` is constructed, and a full-read interface is
`m`-full-read with `m = n`, which for `n >= 345` is not obstructed.

### 2.3 The `m`-full-read coupling

I re-derived the coupling bound of Proposition 4.2. For a read on which
the interface reads an interval of length `L-1`, the interval marginal is
common (the interval lemma), so the read can be coupled identically. For a
fully-read read, condition on the already-seen interval content `u`; the
fibre laws `mu_S,u`, `mu_T,u` have the common marginal `nu` on `u`, and the
maximal within-fibre coupling has disagreement
`integral nu(du) TV(mu_S,u, mu_T,u)`. Since
`nu(u) mu_S,u(x) = mu_S(u,x)` and likewise for `T`, this integral equals
`(1/2) sum_{u,x} |mu_S(u,x) - mu_T(u,x)| = TV(mu_S, mu_T)`, the full read
`TV`. A union bound over at most `m` fully-read reads gives
`Pr[transcripts differ] <= m TV`, hence under `T`
`Pr[E] >= 1 - 2^-u - m TV > 2^-u` when `m TV < 1 - 2^(1-u)`, which
contradicts `(P-sound)` on the verified wrong output. The fibre identity is
the only non-obvious step and it is exact.

### 2.4 The gap-map `O2` entry (repaired here)

The progress entry (commit `7a314852`) said "a certified branch must
inspect at least `345` reads as full `L`-mers (Proposition 4.2)", which is
the unqualified pre-repair wording, and in the same sentence claimed that
read-local de Bruijn-walk certificates with `k <= L-1` cannot certify a
branch. I rewrote the entry to: the union-extent definition of sub-read;
read-local single-interval content excluded while a full de Bruijn walk is
not sub-read and not excluded by this obstruction; and "a certified
`m`-full-read branch must have `m >= 345` (Proposition 4.2; necessary, not
shown tight)". The entry still says `O2` stays **OPEN**.

## 3. R3: "not superseded by", and Theorem 2.2

* **"Not superseded by".** The note now says the obstruction is *not
  superseded by* the blindness statements on record (abstract, §3.2
  remark 1), not that it is *stronger*. The remaining occurrences of
  "stronger" are the packet's own question wording in the verdict table
  and the ledger question, not a claim about the theorem. The wording is
  defensible: the blindness statements bound the law of a statistic,
  while Theorem 3.2 is a statement about the promise-certified interface.
  A minor imprecision remains in the audit note's explanation ("neither
  implies nor is implied"): in fact an interface that queries one
  position set of extent `<= L-1` is sub-read, so the interface theorem
  does imply the statistic-level statement at `k0 = L-1` for this pair.
  The main note's "not superseded" is the accurate formulation; I did not
  rewrite the historical audit note.
* **Theorem 2.2.** It is now stated for `L >= 400`. The parenthetical
  about `L < 400` is a true remark, not a claim that `R2_open` is defined
  there: `W_band` and `H_gamma3` are empty below `L = 400`, `R2` is empty
  for `L <= 8`, and on `R2` one has `h >= 6L/5`, hence `h-L >= 2` (checked
  exactly for `L = 9..11` instances and at `L = 400`). The `dmin` sentence
  now uses `h-L >= 2`; the family argument (unique Eulerian circuit up to
  rotation) is correct.

## 4. R4: the replacement instance `L = 9`, `h = 11`

Checked exactly: `6L/5 = 10.8 <= 11`, and `h < K` in the exact integer
form `h^2 3136^L < L^2 3307^L`, i.e.
`11^2 * 3136^9 < 9^2 * 3307^9`; the smallest integer `K` with
`K^2 3136^9 >= 9^2 3307^9` is `K = 12`, so `h = 11 < 12 = K` and
`(L, h) = (9, 11)` is in `R2`. `R2` is empty for every `L <= 8` (exact
`K`-comparisons) and nonempty at `L = 9` (`h = 11` is the only length).
For `A^{h-1}C = A^{10}C`: the `9`-spectrum is `A^9` with multiplicity
`h-L = 2` plus the nine path words `A^{8-k} C A^k`, each once; the word is
primitive; exhaustive search over all `2^11` words shows the unique
rotation class with this spectrum; `dmin = 0`. So the Block D instance is
a real `R2` instance, as R4 intended.

## 5. Status: `O2` stays `OPEN`, no leaf changes

The note constructs no branch on `R2_open`, does not shrink `R2_open`,
and proves neither half of `X8'`. The repairs are text and theorem
corrections within the same interface obstruction; they do not change any
leaf status. `python3 docs/research/verify_506_m2_gap_map.py` reports
`OK: 680 gap-map checks passed` after the text repairs of this branch.
`(SUP')` on `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain open.

## 6. Finite checker

[verify_506_r2_open_reaudit.py](verify_506_r2_open_reaudit.py) runs 131
exact checks in about 3 seconds, standard library only:

* **Block A** (`L = 400`): `|v| = L-2`, `h = 3L`; `N_{L-1}` equality; six
  signed `L`-windows, each with middle `v` and end pairs
  `+(C,G), +(T,C), +(A,A), -(T,A), -(C,C), -(A,G)`; `R` with six nonzero
  entries `+-3136/3600`; `||R||_1 = 392/75`; `TV = 49/22500 = 196/(225L)`;
  the mixture identity at all `16` words `a+v+b`; the two-block law
  differs while single letters agree; `S` is not a rotation of `T`.
* **Block B** (`L = 6`, `h = 18`): every interval of length `L-1` is
  blind; every family of extent `<= L-1` is blind; two-block and full read
  separate; brute-force `TV = ||R||_1/(2h)`; a randomized adaptive
  sub-read interface has the same law for `n = 1, 2, 3`; the two-block
  interface differs.
* **Block C** (`L = 9`, `h = 11`): `6L <= 5h`; `h^2 3136^L < L^2 3307^L`;
  `K = 12`; `R2` empty for `L <= 8`; `A^{10}C` spectrum, primitivity,
  unique Eulerian circuit up to rotation by exhaustive enumeration,
  `dmin = 0`.
* **Block D**: the frontier arithmetic at `u = 3, 4, 5`, including the
  strict sides.
* **Block E**: text checks that the pre-repair phrases are gone and the
  repaired formulations are present in the note and the gap map.

## Ledger

**Question.** Are the four repairs R1-R4 of
[r2-open-audit-506.md](r2-open-audit-506.md) correctly applied and
sufficient: is the repaired sub-read class precisely defined and does
every interface in it have identical output law on `S` and `T` at every
`n`; does the class still exclude the two-block and full-read statistics;
is the `345` frontier properly qualified; is the "not superseded"
wording honest; is `L = 9`, `h = 11` a real `R2` instance; and does `O2`
stay `OPEN`?

**Result.** R1 **PASS** (the theorem is proved here from the definitions;
the class excludes both the two-block and every full-read statistic). R2
**PASS in the note, FAIL in the gap-map progress entry**: the unqualified
`345` claim and a pre-repair de Bruijn-walk claim were still present and
are repaired on this branch. R3 **PASS** (a minor imprecision in the audit
note's explanation is flagged, not rewritten). R4 **PASS** exactly
(`L = 9`, `h = 11` lies in `R2`; `K(9) = 12`). `O2` stays **OPEN**; no
leaf changes status.

**Epistemic class.** Re-audit: analytical re-derivation from the
definitions plus exact finite computation. The R1 theorem is a
mathematical proof; the finite instances are exact computations; no
branch, no general lower bound, no milestone completion.

**Assumptions.** Exactly `epsilon = 1/20` symmetric substitution; the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
Definitions V and P as in composition3 §3.2; `L >= 400` for the
`R2_open` statements; the audited imports of the note.

**Evidence.** [verify_506_r2_open_reaudit.py](verify_506_r2_open_reaudit.py),
131 exact checks, independent of the author's and auditor's verifiers;
[verify_506_m2_gap_map.py](verify_506_m2_gap_map.py), 680 checks; the
repaired texts of this branch.

**Failed approaches.** The pre-repair per-query reading of sub-read (still
ambiguous in three note sentences and in the gap-map entry; refuted by
the two-block statistic); the claim that a full read-local de Bruijn walk
is sub-read (it is not); the unqualified `345` statement (it holds only
for `m`-full-read interfaces).

**Recommended next packet.** A branch on `R2_open` with `(P-complete)`
and `(P-sound)` is still open; the obstruction is narrow (it excludes
every full-read branch), so the next useful step is a full-read
certificate that is `(P-sound)` on `R2_open`, with the explicit pair
`S`, `T` as the first adversarial instance (the `(SUP)`/`(PSOUND)`
direction of [r2-open-wspec-506.md](r2-open-wspec-506.md) §5.5). A lower
bound for general `O(nL)` algorithms is not supplied by this route.

**Branch and commit.** `research/506-s50-r2openreaudit-20261215`, based on
`origin/research/506-s50-r2openaudit-20261215` at `7a314852`.
