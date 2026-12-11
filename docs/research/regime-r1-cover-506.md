# Regime R1 (`L < h < 6L/5`) decoder coverage, with a self-check (#506)

Status: **analytical note with exact finite checks, independently audited** (see
`regime-r1-cover-audit-506.md`: the coverage inventory, `WIN_R1`, `MARKext`,
(P-complete) on `W_R1`, the `6N*` bound and the Definition-3.1 refutation stand,
with repairs: amplification must be `g = t`, the `MARKext` span cap is `9L/10`,
and `Rem_R1` is already nonempty (`h = 127`, `L = 106..126`); the exact-window-count
"not (P-sound)" conclusion FAILS as stated, since `n >= C_0 N*` there needs the
open `X5(5)`; (P-sound) stays reduced to `(LEN_R1) + (COMP_R1)`), session 49,
2026-12-11, branch `research/506-s49-r1cover-20261211`, base
`origin/optimal-noisy` at `e5df7d2`. No Lean formalization, no milestone
completion. Issue #506, milestone 2, exactly `eps = 1/20` symmetric
substitution, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite verifier:
[`verify_506_regime_r1_cover.py`](verify_506_regime_r1_cover.py)
(standard library only; exact integer/`Fraction` arithmetic, with the
rigorous partial-sum bracket `e > 685/252`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Exact audited `h`-correct coverage in R1 (single-output, `O(nL)`) | **STATED EXACTLY** in Sec. 2: `SEP`, `BA6`, `MARK9`; `(C)` unaudited and candidate lists excluded, with reasons |
| 2 | `WinSep` R1 decoder (`Clust` adaptation) at `192 B^4 t/L`, `O(nL)` | **PROVED HERE** by adaptation (Sec. 4); band lower edge `6L/5<=h` is unused in the imported proof |
| 3 | Degree-`<=3` marker decoder with span extended from `<=9L/10` to `<=19L/20` | **PROVED HERE** by adaptation (Sec. 5); constants explicit (`V'=11720`, `C1=10^10`) |
| 4 | Remainder after (2)+(3) | **DEFINED EXACTLY** (Sec. 2.3); **nonemptiness OPEN** — no witness found in the searched families (Sec. 2.4, finite evidence) |
| 5 | Self-check: (P-complete) on `W_R1` | **PROVED HERE** (Sec. 6.1) |
| 6 | (P-sound) outside home class | **NOT PROVED**. Pairwise oracle bound at `6N*` proved here (Sec. 6.2); composite `O(nL)` length-blind test reduced to the exact open statements `(LEN_R1)`+`(COMP_R1)` (Sec. 6.5) |
| 7 | Length-only cap `phi(|g|,n,L,u)` certifying `|g|<=B` | **REFUTED HERE** (Sec. 6.4, `q=9` m-sequence instance) |
| 8 | Score-only self-check | **REFUTED exactly** at `L=2` (Sec. 6.3a; `L>=400` scope caveat stated) |
| 9 | Exact-window-count self-check at R1 scale | **REFUTED HERE** for `L>=1000` along m-sequences (Sec. 6.3b) |
| 10 | Definition 3.1 (all-input) for R1 | **REFUTED unconditionally at `L>=400`** here (Sec. 7.3, Azuma simple truths + imported Theorem 3.3'); upgrades "mod. R2" |

Sources read: the scope lock; [middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, Theorem 3.3'); [composition3-promise-506.md](composition3-promise-506.md)
with [composition3-audit-506.md](composition3-audit-506.md) (obligations
`X7'`-`X10'`, Definition V, `X5(2)`); [coverage-map-506.md](coverage-map-506.md)
and [selector-composition-506.md](selector-composition-506.md) (dispatch);
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with its audit;
`r2-composite-check-506.md` on `origin/research/506-s49-compchk-20261211` at
`1a092f3` (unaudited; its two-point argument is re-derived in Sec. 6.2, not
imported); [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (Theorem 6.1/2.1,
Algorithm 3.1); and every note cited in the R1 row (`X9'`):
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
(audited), [separated-length-certificate-506.md](separated-length-certificate-506.md)
(audited), [filtered-spectrum-506.md](filtered-spectrum-506.md) (**unaudited**),
[gap-elimination-markers-506.md](gap-elimination-markers-506.md) (audited),
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
(audited, candidate lists). Where a note and its audit disagree, the audit's
corrected statement is used.

## 1. Setting

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
`epsilon = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`; `C_506 = C_506(L)` is the class of primitive circular DNA
words of length `h >= L >= 2` with singleton own-length `L`-spectrum fibre;
`p_S` is the length-`L` window law, `q_S = K^{tensor L} p_S` the read law;
`n` iid uniform-start oriented reads; the estimator gets neither `h` nor `B`.
Regime R1 is `R1 = {h : L < h < 6L/5}` (`X4` of composition3). Throughout,
`B > L` automatically on R1 (a truth has `h <= B` and `h > L`), so the
audited lower bound `X5(2)`, `N*(B,L,2^-u) >= c_B B^4 u/L` with
`c_B = 1/52500`, applies; a decoder at `C B^4 u/L` reads is therefore at
`(C/c_B) N*`. Integer exponent `u >= 3` throughout (Definition P form);
`t` denotes the same integer when the imported decoder is stated at
`t = ceil(log2(1/delta))`.

**Definition P** (middle-band-certified audit Sec. 4.1, quoted in
composition3 Sec. 3.2): a branch `q = (H_q, N_q, out_q)` with `out_q` in
worst-case `O(nL)` word-RAM work using `VERIFY_u` (Definition V) is
*promise-certified* with constants `C_0 >= 1`, `c_q` if (P-complete) holds on
`H_q` at `N_q <= c_q N*` and (P-sound) holds for all `S` with `|S| <= B` at
`n >= C_0 N*(B,L,2^-u)`: `Pr[verified (g,C), g not a rotation of S] <= 2^-u`.

## 2. Task 1: exactly what is covered now, and the exact remainder

"Covered" below means: a single-output, length-blind, worst-case `O(nL)`
word-RAM decoder that is `h`-correct (returns `S` up to rotation with
probability `>= 1-2^-t` at its stated sample count) on the named subclass.
No decoder on record is certified in the sense of Definition P: every
(P-sound) clause is open (composition3 Sec. 6.4), and the verified form
(accepted by a fixed `VERIFY_u`) is open even on the subclasses. The
candidate-list notes and the unaudited note are listed separately and are
**not** counted as covered.

### 2.1 Audited single-output coverage in R1 (before this note)

Notation: `k = h-L`, `b_h = ceil(log2 h)`,
`D_s(S) = Hamming(S, rot_s S)`, `D(S) = min_{s!=0} D_s(S)`,
`a_h = ceil(sqrt(16 h b_h))`.

* **SEP** (separated-length certificate, audited): `5h<6L` and
  `D(S) >= 2k + 5 a_h`. Deterministic single-output at `C_2 L^3 t` reads
  (`B>L`), `O(nL)` work.
* **BA6** (bounded-ambiguity length certificate, audited): for some fixed
  design constant `Q <= 6` there is a subgroup `H0 <= Z_h` of order `<= Q`
  with `D_s(S) >= 2k + 12(Q+1) a_h^{(Q)}` for all `s` outside `H0`, where
  `a_h^{(Q)} = ceil(sqrt(A_Q h b_h))` with
  `A_Q = 47,51,53,56,56,57` for `Q=1..6` (the note's Sec. 5 values).
  Single-output at `O_Q(L^3 t)` reads (`B>L`), `O_Q(nL)` work.
* **MARK9** (gap-elimination markers, audited; proved there for
  `3h<4L`, which contains R1): some labelled pattern on `r<=3` offsets
  `0=d_1<...<d_r<=floor(9L/10)` occurs exactly once cyclically.
  Single-output at `C L^3 t` reads, `O(nL)` work.

Any-h audited results that also intersect R1 (not in the `X9'` row, recorded
for exactness; they are parameterized by fixed design constants `kappa`):
bounded-defect truths with at most `Q` non-background positions (P3) and
sparse-lag truths with `D_p(S) <= Q` for some `p <= min(P,L-1)` (P4).
Increasing `kappa` shrinks the complement but no single fixed `kappa` is
uniform (coverage-map Sec. 4). The remainders below are stated first for
the `X9'` union; the `BD`/`SPARSE` overlap is flagged where it matters.

**Not counted:** `(C)` of [filtered-spectrum-506.md](filtered-spectrum-506.md)
(close-window sets `#{s : Hamming(W_a0,W_s) < 12(Q+1)a} <= Q` for fixed `Q`)
is **unaudited**; [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md)
(`Q<=31`, separation outside an order-`<=Q` subgroup) gives **candidate
lists only**, no selector.

### 2.2 The old remainder and a finite witness in it

The audited `X9'` remainder (before this note) is

```
Rem_X9^old = {S in C_506 : L < |S| < 6L/5} \ (SEP union BA6 union MARK9).
```

Finite witness (verifier Block E, exact): the binary m-sequence of length
`h=127` (recurrence `s[n+7]=s[n+1]^s[n]`, embedded in DNA), at
`L = 106,110,120,126` (all in R1: `5*127 < 6L`), satisfies
`D_s in {63,64}` for all `s!=0`, is primitive and `WinSep`
(minimum window Hamming `50,52,57,63` against thresholds
`2L/5-1 = 41.4,43,47,49.4`), and fails SEP, BA6, MARKext (hence MARK9),
`(C)` at `Q=6`, `BD6`, and `SPARSE6`. In particular it lies in
`Rem_X9^old`. (The SEP/BA6 failures at this size are partly a small-size
artefact — `a_h > h/5` — but the property failures are exact at the stated
parameters; no asymptotic nonemptiness claim is made from this instance.)

### 2.3 New coverage and the new remainder

This note adds (proofs in Secs. 4-5):

* **WIN_R1**: `L >= 400`, `L < h < 6L/5`, `WinSep(2/5-1/L)`
  (`Hamming(W_x,W_y) >= 2L/5-1` for all `x!=y`). Decoder at
  `192 B^4 t/L` reads, `O(nL)` work (Sec. 4).
* **MARKext**: the MARK9 hypothesis with span bound `floor(19L/20)`
  (instead of `floor(9L/10)`). Decoder at `C1 L^3 t` reads with
  `C1 = 10^10`, `O(nL)` work (Sec. 5). MARK9 is the special case
  `span <= floor(9L/10)`.

The remainder after this note (property-level classes; decoders proved at
their stated scopes) is

```
Rem_R1 = {S in C_506 : L < |S| < 6L/5} \ (SEP union BA6 union MARKext union WIN_R1).
```

**Nonemptiness of `Rem_R1` is OPEN.** No witness was found in the searched
families (Sec. 2.4). The set above is the exact complement by definition;
whether some further broad route empties it, or a structured family inhabits
it, is not decided here. Note `WIN_R1` includes the `L>=400` scope: a
`WinSep` truth with `L<400` (such as the `h=127` witness at `L=110`) is in
`Rem_R1` as defined, because no decoder is proved for it here.

### 2.4 Failed witness search (finite evidence only)

The verifier's exploration (recorded in Sec. 8; the shipped verifier checks
the two named instances, not the search) tried, at `L=40,h=43` and related
parameters: (i) 300 seeded period-plus-noise words (periods `3,5,7`, noise
rates `0.15,0.25,0.35`) — every trial satisfied MARKext or WIN (property);
(ii) 3360 gap-constrained defect words (defect counts `6`-`9`, gaps from
multisets with each gap value repeated) at several `(L,h)` in R1 — every
trial satisfied MARKext, WIN, or `SPARSE6`. Illustrative exact instance
(Block F): `h=43,L=40` with `C` at `{0,7,...,42}`, `A` elsewhere, is
primitive with simple (hence singleton-fibre) spectrum, is not `WinSep`
(`Hamming(W_0,W_7)=1`), fails SEP/BA6/`(C)`, but satisfies MARK9 via the
adjacent pair `(C,C)` occurring once (cyclic start `42`). This is evidence
only; it proves no nonemptiness and no emptiness.

## 3. Long overlaps in R1: what they reveal

**Lemma 3.1 (overlap and sandwich; proved here).** Let `L<h<6L/5`,
`k=h-L`. For windows `W_x,W_y`:

1. `|supp W_x cap supp W_y| >= 2L-h = L-k > 4L/5` as subsets of the circle
   `Z_h` (each window misses an arc of length `k`).
2. For `s!=0`, `D_s(S)-k <= Hamming(W_x,W_{x+s}) <= D_s(S)` for every `x`
   (deleting the `k` unseen positions from the rotation comparison).

*Proof.* (1) `|A cap B| = h - |A^c union B^c| >= h-2k`. (2)
`Hamming(W_x,W_{x+s}) = #{i<L : S_{x+i} != S_{x+s+i}}` is a sub-sum of the
`h` terms of `D_s`; the missing `k` terms contribute between `0` and `k`. []

Consequences used below. (a) *Unaligned read comparison is informative:*
two reads of windows at distance `d=Hamming(W_x,W_y)` have per-coordinate
mismatch mean `29/300` on agreeing coordinates and `871/900` on differing
ones (middle-band3 Fact 3.3, audited), so `WinSep` separation `d>=2L/5-1`
separates same-start from different-start read pairs by `Theta(L)` — this
is the `Clust` mechanism (Sec. 4). (b) *Alignment overlaps are long:*
placing two reads on the `h`-circle at a proposed relative shift, their
observed overlap has `>= L-k > 4L/5` coordinates, so overlap scores are
computed on most of a read. (c) *Placement averaging:* a pattern of span
`d` occurs at `q=L-d` positions inside a read; averaging the inverse-channel
statistic over those placements has variance `O(1/q)` (Sec. 5), which is
why `q>=L/20` suffices for length certification and `q=o(L)` does not at
this scale (Sec. 7.2).

## 4. Task 2a: the `WinSep` R1 decoder by adapting `Clust`

**Theorem 4.1 (proved here by adaptation).** Let `L>=400`, `t>=3`, and let
`S` satisfy `WinSep(2/5-1/L)` with `L<|S|<6L/5` (class `WIN_R1`). For every
`B>=|S|` and `n >= 192 B^4 t/L` there is a deterministic length-blind
estimator (Algorithm 3.1 `Clust` of
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with `G=64`, amplified as in its Sec. 3 closing paragraph) receiving
`n,L,t` but neither `h` nor `B`, outputting `S` up to rotation with error
probability at most `2^-t`, using worst-case word-RAM work `O(nL)` including
preprocessing and output.

*Proof (adaptation audit).* The imported proof (middle-band3 Sec. 3,
Theorem 3.7 + amplification; Theorem 2.1) is restated with every use of the
band edge `6L/5<=h` located. The imported steps are: Fact 3.3 (per-position
laws, band-free); Lemma 3.4 (seed process: `q1<=e^{-0.2L}`,
`q2<=e^{-0.1L}` from `d>=2L/5-1` only — audited constants, verified there
at `L=400..1200`); Lemma 3.5 (no misassignment, mgf minimum `-0.206` per
coordinate at `d=2L/5-1`, band-free); Lemma 3.6 (majorities, union over
`h<K` clusters — in R1 the stronger `h<6L/5<K` applies, since
`(6L/5)^2<=L^2 V^L` for `L>=400` (verifier Block A:
`(3307/3136)^400>=36/25`, ratio `>1` thereafter), hence `6L/5<=K`);
Lemma 3.2 (work `O(mUL)=O(nL)` from `mU<=n`, band-free); Lemma 1.4
(`WinSep`, `L>=6`, implies distinct windows/`(L-1)`-mers, primitivity,
singleton fibre, band-free); amplification Lemma 3.8 (band-free).

The two places where the band enters the imported proof are replaced as
follows. (i) *Ceiling:* `U=floor((nL/(Gt))^{1/4})>=B>=h` from
`n>=GB^4t/L` (`G=64`) — unchanged, uses only `B>=h`. (ii) *Per-start
count:* with `m=min(floor(n/U), K ceil(20Lt))`, the imported proof needs
`E J = m/h >= 20Lt`. In R1: `K>=6L/5>h`, so the second term is `>=20Lt*h`;
and `floor(n/U)>=n/U-1>=U^3Gt/L-1>=h^3 G t/L-1` (from `U^4<=nL/(Gt)` and
`U>=h`), which is `>=20Lth` iff `Gt(h/L)^2 >= 20+1/(Lth)` — true since
`Gt>=192` and `h>L` (verifier Block B checks `floor(n/U)>=20LtB` on a grid
at the worst case `h=B`). The logarithmic bounds `(3.1)` in Lemma 3.4 use
`h<K` only through `ln h <= 0.02655L+ln L`; in R1
`ln h < ln(6L/5) <= ln L + ln(6/5)`, stronger. The base-confidence range
`t0=3<=0.02L/ln2` holds for `L>=400` (`3ln2<2.1<=8=0.02*400`; verifier
Blocks B-C: `ln2<7/10` via `e^7>2^10`). Amplification: `g=ceil(t/3)<=t`
blocks, each `n/g>=64B^4*3/L`, Boyer-Moore majority, closes Theorem 3.7 at
`C=3G=192` verbatim. Work is Lemma 3.2. The Euler spelling of the recovered
simple cycle gives `S` up to rotation (Lemma 1.4). []

**Remark 4.2.** The lower band edge `6L/5<=h` in middle-band3 Definition
1.2 is used only to define `W_band` (and in Lemma 1.3's m-sequence
membership, whose proof gives `Hamming(W_x,W_{x+d})>=L-(h-1)/2`, a bound
that also holds in R1 — see Sec. 6.4). No step of Lemmas 3.4-3.6 or of the
amplification uses `h>=6L/5`. This is the adaptation; it is **not** a
re-proof of the imported audited lemmas, whose statements are used at
their audited scopes (constants `0.2,0.1,0.02,-0.206`).

Explicit scale comparison: `192 B^4 t/L <= (192/c_B) N*(B,L,2^-t)` by
`X5(2)`, with `192/c_B = 10080000` at `c_B=1/52500` (verifier Block K).
For `B` large this is the `B>L` scale of the packet; no `B=L` claim is made
(`B>L` is automatic on R1).

## 5. Task 2b: span-extended degree-`<=3` markers

**Theorem 5.1 (proved here by adaptation).** Let `5h<6L` (in particular
R1, where also `3h<4L`). Suppose some labelled pattern `P` on `r<=3`
offsets `0=d_1<...<d_r<=floor(19L/20)` occurs exactly once cyclically
(class `MARKext`). There is a deterministic length-blind estimator with
worst-case `O(nL)` work on every input, returning `S` up to rotation with
probability `>=1-2^-t` (`t>=3`) whenever `n>=C1 L^3 t` with `C1=10^10`.
Hence it is correct at `n>=C1 B^4 t/L` for every `B>L` (since
`B^4/L>L^3`), i.e. at `(C1/c_B)N*` by `X5(2)`.

*Proof (adaptation of [gap-elimination-markers-506.md](gap-elimination-markers-506.md),
audited).* Follow its Secs. 2-6 verbatim with two changes: the span cap
`s_max=floor(19L/10)` is replaced by `s_max=floor(19L/20)`, and the band is
`5h<6L`. (1) *Selection (its Sec. 3):* the pattern family has
`K=4+16 s_max+64*C(s_max,2)<=41L^2` arms for `s_max<=L` (verifier Block J);
good mass `1/h in (5/(6L),1/L]` lies in the test interval
`[11/(16L),5/(4L)]` and bad masses `0` or `>=2/h>3/(2L)` fail it at
tolerance `1/(16L)` — the same arithmetic, using only `h<6L/5`. The
fixed-gap selection lemma (its Sec. 2) is unchanged; block sizes
`m_j=32768 L^2 (t+j+8)` (`R=8`, `u=1/(16L)`). Sample total
`<=32768 L^2 J(t+J+8)` with `J=ceil(log2 K)<=6+2b`, `b=ceil(log2 L)`,
`b<=2 sqrt(L)` (`b^2<=4L`, Block J), hence `<=32768*63 L^3 t` (expanding
the bound: each of the six cross terms is `<=3,14,5.7,19.1,13.3,5.4`
respectively at `L>=2,t>=3`, total `<63`). Work
`sum_j k_j m_j <= 65536 K L^2 (2t+18) <= 2.2*10^7 L^4 t`
(`sum_j (t+j+8)2^{-j}<=2t+18<=8t`). (2) *Length (its Sec. 4):* selected
marker has `q=L-d_r>=L/20` placements. The placement-averaged statistic
`Z` has `E Z=1/h` and, by its variance argument (at most one matching
placement per latent start; each summand overlaps `<=9` others),
`Var(Z)<=9R^2/q+1/q^2<=11520/L+200/L=11720/L=:V'/L` (`R=8`; `1/q^2<=400/L^2
<=200/L` for `L>=2`). Chebyshev with `m=2^14 V' L^3=192020480 L^3` reads
per group gives `P(|mean Z-1/h|>=1/(16L^2))<=256V'L^3/m=1/64` (Block J
identity); reciprocal rounding recovers `h` (using `h<6L/5`: rounded value
accepted only in `[L,6L/5)`), `g=t+4` groups and majority give failure
`<=2^(-t-4)`. Samples `(t+4)m<=(7t/3)m<=4.5*10^8 L^3 t`. (3) *Recovery
(its Sec. 5):* unchanged — degree `<=4` extensions, `4(h-L)<h` since
`h<6L/5` implies `h-L<h/6`; fresh block
`m_rec=512*16^2 L^2(t+ceil(log2(8L))+8)<=4*10^5 L^3 t` (using
`log2(8L)<=3+2sqrt(L)`); work `<=10^7 L^4t`. (4) *Accounting (its Sec. 6):*
total samples `<=10^9 L^3t` and total work `<=10^9 L^4t` on guarded passing
inputs, bounded fallbacks otherwise; `C1=10^10` absorbs both and the
constant comparisons above. Failure `<=2^(-t-4)+2^(-t-4)+2^(-t-7)<2^-t`. []

**Remark 5.2.** The span threshold `19L/20` (any fixed `1-c` in place of
`19/20`) is what the `Var(Z)=O(1/q)` step pays for: `q>=cL`. Extending to
`q=o(L)` with the same statistic needs `Omega(L^4t)` reads by the
Chebyshev bound at `B~L` (Sec. 7.2) — a route insufficiency, not an
impossibility theorem.

## 6. Task 3: self-check

Branch skeleton `B_R1` (same shape as regime-r2-promise-check Sec. 3.1,
with `E` replaced by Theorem 4.1): guard `n<L` abstains; run the amplified
`Clust` estimator at exponent `u`; from the Boyer-Moore winning block take
`(g,M)` (`M` the block's majority-word multiset with counts); apply
deterministic checks (V1)-(V3) below; return `(g,M)` iff all pass. `Psi`
(data test) is **not** supplied: Secs. 6.2-6.5 state exactly what is proved
about soundness without it.

### 6.1 Deterministic checks and (P-complete) on `W_R1`

Checks: **(V1)** `M` is a multiset of DNA `L`-mers, total
`h_g=sum M(w) in [L,U]`, `U=max{u':64 u'^4 u<=nL}`;
**(V2)** the order-`(L-1)` spectrum multigraph with multiplicities `M` is
balanced and connected; **(V3)** every vertex has in-degree=out-degree=`1`,
all multiplicities `1`, and the cycle spelling is a rotation of `g`.

**Proposition 6.1 (proved here).** (V1)-(V3) are decidable in `O(h_g L)`
work, and any passing `g` lies in `C_506` with simple spectrum. On `W_R1`,
for `B>=|S|` and `n>=192 B^4 u/L`, `B_R1` returns a (V1)-(V3)-verified
rotation of `S` with probability `>=1-2^-u` in `O(nL)` work. Hence
`N_q(B,L,u)=192B^4u/L<=(192/c_B)N*(B,L,2^-u)`: (P-complete) holds on
`W_R1` with `c_q=192/c_B`.

*Proof.* Deterministic part: dictionary of `(L-1)`-mers plus cycle walk,
`O(h_g L)`; passing gives distinct windows and `(L-1)`-mers, one directed
cycle, primitivity (a period repeats windows), singleton fibre. Completeness:
Theorem 4.1 gives the exact spectrum (all ones) with probability
`>=1-2^-u`; `WinSep` gives (V2)-(V3) (Lemma 1.4), `h_g=h<=B<=U` by the
ceiling (`X1'`), and a block outputting the correct genome carries the exact
spectrum (its multiset spells that genome). Work: `Clust` `O(nL)` plus
`O(h_gL)=O(nL)`. []

### 6.2 Pairwise bound at `N*` (re-derived; no `(US)` needed)

For laws `P,Q` write `rho=sum sqrt(pq)`,
`D=-ln rho` (Bhattacharyya divergence), `TV` total variation.

**Lemma 6.2 (proved here).** (i) `TV(P,Q)<=sqrt(1-rho^2)` (Cauchy-Schwarz
on `|sqrt p-sqrt q||sqrt p+sqrt q|`), hence
`TV(P^{n},Q^{n})<=sqrt(1-e^{-2nD})`. (ii) The likelihood-ratio test
"declare `Q` iff `q>=p`" has both errors `<=e^{-nD}`. (iii) If the optimal
test has max error `<=2^-u` then `TV_n>=1-2^{1-u}` and
`nD>=((u-2)ln2)/2`.

*Proof.* (i) as stated. (ii) On the acceptance set `sqrt(pq)>=p`, so error
`<=sum sqrt(pq)=rho^n`; symmetric. (iii) Any test's error sum is
`>=1-TV_n`, so `max>= (1-TV_n)/2`; combine with (i):
`e^{-2nD}<=1-(1-2^{1-u})^2=2^{2-u}(1-2^-u)<=2^{2-u}`. []

**Theorem 6.3 (two-point bound at `N*`; proved here).** Let `u>=3`,
`n0=N*(B,L,2^-u)`, `|S|,|T|<=B`, `T` not a rotation of `S`. Then
`n0 D(q_S,q_T) >= ((u-2)ln2)/2`. Consequently a decoder that outputs the
truth's rotation class with error `<=2^-u` at `n0` exists (definition of
`N*`, attainment below), and the pair-knowing Bayes test at `n>=6n0` has
both errors `<=2^-u` (since `6*(u-2)/2>=u` for `u>=3`; verifier Block K).

*Proof.* The class `{|.|<=B}` is finite. Distinct rotation classes have
`D>0`: `D=0` iff `q_S=q_T` iff `p_S=p_T` (`K^{tensor L}` invertible,
eigenvalues `1,lambda`); same length then gives rotations by the singleton
fibre, cross length contradicts the audited `p_S!=p_T`
([nstar8-audit-506.md](nstar8-audit-506.md) Sec. 2.1, Proposition 4.1
there). Hence the feasible set defining `N*` is nonempty (maximum
likelihood over the finite class errs `<=|class|e^{-nD_min}` by Lemma
6.2(ii)) and upward closed, so the infimum `n0` is attained (`n0>=1` by
`X5(3)`). The optimal estimator at `n0` induces a pair test (declare `S`
iff output is the `S`-class) with both errors `<=2^-u`; Lemma 6.2(iii)
gives the bound. At `n>=6n0`, `nD>=u ln2`; Lemma 6.2(ii) concludes. []

This is the full pairwise content: at the competitive promise
`n>=C_0 N*` with `C_0>=6`, every fixed pair `<=B` is separated by its
Bayes test. It is an **oracle** statement (the test knows both laws); it
does not give an implementable `Psi`. With `B` known and unrestricted
work the composite version holds at `C_0=1` (accept iff the optimal
`B`-estimator outputs the `g`-class; both errors are estimator errors) —
statistically settled, computationally open. With a list of `M=O(1)`
rivals containing the truth, all of length `<=B`, pairwise tests give
correctness at `C_0=6*5^{ceil(ceil(log2 M)/2)}` **conditional on interface
`(O3)`** (exact `O(L)`-per-read evaluation of `q_g`, open) by union bound
and `X2'(c)` stability; the list promise itself is unchecked, so this is
not (P-sound). The exact GLR over all rivals of length `<=Bcap(n)` costs
`O(4^{Bcap}nL)` with `(O3)` (counting rivals; an upper bound on the
fastest known exact method, **no lower bound claimed**).

### 6.3 Refuted self-check forms

**(a) Score-only tests.** With `s_g=log q_g`,
`E_{q_S}s_g-E_{q_g}s_g = -KL(q_S||q_g)-(H(q_S)-H(q_g))` (one line from
`E_{q_S}log q_g=-H(q_S)-KL`). At `L=2`, `g=0011`, `S=01` are both in
`C_506(2)` (exhaustive fibre check, verifier Block G) and
`T_g(y)=sum_{w in W_g}57^{matches(y,w)}` (hence `s_g`) has *exactly* the
same law under `q_g` and `q_S` (`{4:1/900, 116:29/450, 3364:841/900}`),
although `s_g` separates neither: every `s_g`-only test has zero power on
this pair at any threshold. Scope caveat (stated, not hidden): this exact
cancelling pair is at `L=2`; no such pair is exhibited at `L>=400` (the
one-`C` pair's gap is large; composition3 audit). What is refuted is the
score-only *principle* and any proof from `KL` alone.

**(b) Exact-window-count tests at the R1 scale (`L>=1000`).** Let
`g_L` be an m-sequence in `W_R1` (`h=2^q-1`, `L=floor(5h/6)+1`, `q>=9` so
`L>=427`; Sec. 6.4 gives WinSep), `B=h`, `u=3`, `n=192h^4*3/L`,
`N_hit=#{i:Y_i in W_{g_L}}`. For any rival law
`Pr[Y in W_{g_L}]<=h(19/20)^L` (each `q_R(w)<=(19/20)^L`). Maximal coupling
of Bernoulli coordinates bounds the TV between the `N_hit` laws under
`q_{g_L}` and under any rival `S_L` (e.g. `A^{h-1}C`, not a rotation by
letter counts) by `2nh(19/20)^L<=2b_L`, `b_L=18432L^4(19/20)^L` (using
`h<2L`). For `L>=400`, `b_{L+1}/b_L=((L+1)/L)^4(19/20)<24/25` (Block H;
`(401/400)^4(19/20)<24/25` and the factor decreases in `L`), and
`b_1000<1/32` exactly (Block H), so `b_L<1/32` for `L>=1000` and
`TV<=1/16`. A count-only test accepting `g_L` with probability `>=7/8`
accepts under `S_L` with probability `>=13/16>1/8`: not (P-sound).
(Match-count/Hamming-distance tests are not refuted by this argument.)

### 6.4 No length-only cap certifies `|g|<=B`

**Lemma 6.4 (proved here).** No deterministic sub-check depending only on
`(|g|,n,L,u)` can pass every `W_R1` home length at its completeness scale
and reject every `|g|>B` at every promise scale `n>=6N*(B,L,2^-u)`.

*Proof.* One instance suffices. Let `h=511` (m-sequence,
`x^9+x^4+1`), `L=427` (`5h<6L`), `u=3`, `n_9=192*511^4*3/427`.
`D_s=256` for all `s!=0` (verifier Block L), so by Lemma 3.1(2) every
window pair has Hamming `>=256-84=172>2L/5-1=169.8`: `WinSep`, hence
simple spectrum (Lemma 1.4), primitive, singleton fibre — a `W_R1` truth
with `L=427>=400`. Completeness at `B=511` forces any length sub-check to
pass `(511,n_9,427,3)`. At the same triple the `B=427` promise holds:
`n_9>=90000*427*(3+ln427)` (Block L, using `ln427<=ln512=9ln2<6.3` via
`ln2<7/10`), while `6N*(427,427,2^-3)<=6*15000*427*(3+ln427)` by `X5(3)`.
Length-only soundness at `B=427` would require rejecting length `511`:
contradiction. (For general fixed `C_0` the same argument along
`L_q=floor(5h_q/6)+1`, `h_q=2^q-1`, `q` odd or even, gives
`Hamming>=L_q-(h_q-1)/2>=2L_q/5-1` since `6L_q>=5h_q-15`, and
`n_q/(L_q(3+ln L_q))->infty`.) The dispatch ceiling `U>=B` points the
wrong way (`h_g<=U` does not imply `h_g<=B`); the decoder-length event
`|g|>B` is therefore a statistical statement, `(LEN_R1)` below. []

### 6.5 The exact missing statements

**(LEN_R1) — OPEN.** There is an absolute `C_0` such that for all
`L>=400`, `B>=L`, `S in C_506` with `|S|<=B`, `u>=3`,
`n>=C_0 N*(B,L,2^-u)`: `Pr[Clust-with-(V1)-(V3) returns g with |g|>B]<=2^-u`.
(Non-class returns are `0` by Proposition 6.1; Theorem 4.1 controls the
decoder only on `W_R1`, where `|g|=|S|<=B` on the success event.)

**(COMP_R1) — OPEN.** There are absolute `C_0` and a worst-case `O(nL)`
test `Psi(Y_1..Y_n,g,u)` such that for all `L>=400`, `B>=L`, `u>=3`:
soundness for all `S,g in C_506` with `|S|,|g|<=B`, `g` simple-spectrum,
`g` not a rotation of `S`, `n>=C_0N*`: `Pr_{q_S}[accept]<=2^-u`;
completeness for all `g in W_R1`, `n>=192B^4u/L`:
`Pr_{q_g}[accept]>=1-2^-u`.

**Proposition 6.5 (proved here).** `(LEN_R1)`+`(COMP_R1)` (run at exponent
`u+1`, absorbing the factor into `C_0` via `X2'(c)`) imply (P-sound) for
skeleton `B_R1` at `n>=C_0'N*`, with (P-complete) on `W_R1` from
Proposition 6.1. *Proof:* split the bad event on `|g|>B` (LEN) and
`|g|<=B` (COMP-soundness, `g` simple by (V3)); union bound. Completeness:
Theorem 4.1 at `u+1` needs `192B^4(u+1)/L<=256B^4u/L<=(256/c_B)N*`
(`u>=3`; Block K). []

**What is proved about soundness outside `W_R1`, exactly:** (i) any
returned `g` is a simple-spectrum member of `C_506` (deterministic, zero
error); (ii) every fixed pair `<=B` is Bayes-separated at `6N*`
(Theorem 6.3); (iii) the composite problem with `B` known is settled at
`C_0=1` information-theoretically, and with an `O(1)` rival list
conditional on `(O3)`; (iv) score-only and exact-window-count forms are
refuted as stated; (v) no length-only cap disposes of `|g|>B`. Nothing
more is claimed: **(P-sound) for `B_R1` is not proved**, and no `O(nL)`
length-blind composite test is exhibited or proved impossible.

## 7. Obstructions to broader extensions (route-level, stated exactly)

### 7.1 Degree-`>=4` markers with the audited schedule

Extending Theorem 5.1 to degree `r<=4` by the same fixed-gap schedule:
the arm count becomes `K_4=Theta(L^3)` (patterns on `<=4` offsets,
`sum_{r<=4} C(s_max,r-1)4^r`), while the first block size is
`m_0=512R^2L^2(t+8)=Theta(L^2t)` (`R=8`, tolerance `1/(16L)`). The
schedule's work is `>=K_4 m_0=Theta(L^5t)`, against the budget
`O(nL)=O(B^4t)=O(L^4t)` at `B~L` (since `B<6L/5` on R1 for the truth, but
`B` is the ceiling and the binding case is `B=L+1`). Hence the audited
Hoeffding schedule verbatim exceeds `O(nL)` by a factor `Theta(L)` in the
worst case. This obstructs **that schedule**, not degree-4 markers:
variance-adaptive (Bernstein) blocks would need instance-dependent
variance bounds for `X_P` (`Var(X_P)` is `Theta(1)` in the worst case,
e.g. near-constant words), and no lower bound is claimed.

### 7.2 Small-placement markers (`q=o(L)`)

The length step of Theorem 5.1 needs `Var(Z)=O(1/L)`; the proved bound is
`Var(Z)<=9R^2/q+1/q^2`, so the Chebyshev-sufficient read count is
`16384*(9R^2/q+1/q^2)L^4`, which is `O(L^3)` iff `q>=cL` and is
`Omega(L^4)` at `q=1`, exceeding `CB^4t/L=O(L^3t)` at `B~L`. This shows
the placement-averaged statistic cannot certify length for full-span
markers at this scale; it does not prove no other length statistic works
(the minimax scale `Theta(B^4t/L)` itself is information-theoretically
sufficient by `X5(2)`'s matching direction being open — `X5(5)` is OPEN).

### 7.3 Definition 3.1 for R1: unconditional refutation at `L>=400`

**Lemma 7.1 (proved here).** For every `L>=400` there is a `WinSep` truth
in R1 (hence simple, primitive, singleton-fibre).

*Proof.* Fix `h=L+1 in R1`, `S` uniform random over the DNA alphabet.
For `x!=y`, `Hamming(W_x,W_y)` is a function of the `h` independent symbols
with mean `3L/4` (each compared pair consists of distinct positions) and
bounded differences `<=2` (one symbol lies in at most two compared pairs).
One-sided Azuma-Hoeffding,
`P(H<=EH-a)<=exp(-2a^2/(4h))` with `a=7L/20`: exponent
`>=49L^2/(800h)>49L/960` (since `h<6L/5`). Union over `<L^2` pairs:
failure `<=L^2 e^{-49L/960}<1` because `2lnL<49L/960` for `L>=400`
(`lnL<=L/40`: endpoint `ln400<10` from `400<e^{10}`, `e>685/252`
(Block C); slope `1/40-1/L>0`; and `2/40=1/20<49/960` since `48<49`;
Block D). Hence a `WinSep` word exists; Lemma 1.4 gives the class
properties. []

Combined with the imported audited Theorem 3.3' (middle-band-certified
audit Sec. 2.4): any branch (any work budget) complete on such a truth
violates all-input soundness (Definition 3.1, R0 reading) on truths
`S_k` with `|S_k|->infty`. So `X9'` under Definition 3.1 is refuted
**unconditionally** (for `L>=400`, which suffices against the universal
statement), upgrading composition3's "mod. R2" for R1. Definition P
remains the usable interface; Sec. 6.5 states its open halves for R1.

### 7.4 Per-length scans do not select the length

Running Theorem 5.1's recovery at every proposed `H` in the band
(`<L/5` values, work `O(L^4t)` in total) does not identify `h`: at wrong
`H`, the extension-pattern expectations are still `0` or `1/h` (the
pattern is a relative-offset pattern on the true circle; `H` only chooses
representative offsets), so the "exactly one letter above threshold"
consistency check can pass at wrong `H`. Selection needs a length
statistic (Sec. 7.2) or a likelihood comparison (`(O3)`), neither proved
at this scale. This obstructs the scan route, not the problem.

## 8. Finite verifier

`python3 docs/research/verify_506_regime_r1_cover.py` (69 blocks) checks:

* **A:** `K>=6L/5>K>L` (`L=2..200`, integer `K`); `(3307/3136)^L>=36/25`
  (`L=400..420`); `|R1|=5,19` at `L=30,100`.
* **B:** `Clust` grid (`L=400,401,1000,2000`; `B=L+1,ceil(6L/5),2L`;
  `t=3,4,10,100`): `U>=B`, `floor(n/U)>=20LtB`, amplification block
  inequalities at `n=ceil(192B^4t/L)`.
* **C:** `e>685/252` (partial sum), `e^7>2^10` (`ln2<7/10`), `e^6>400`,
  `e^10>400` (exact `Fraction` powers).
* **D:** Azuma chain constants (`2/40<49/960`, endpoint slopes).
* **E:** m-sequence `h=127`: `D_s in {63,64}`, primitivity, `WinSep` minima
  at `L=106,110,120,126`, exact failure of SEP/BA6/MARKext/`(C)`/`BD6`/
  `SPARSE6` (tuple-count enumeration for MARKext).
* **F:** defect word `L=40,h=43`: primitivity, `Hamming(W_0,W_7)=1`,
  `D_7=2`, simple spectrum, count-one adjacent pair `(C,C)`.
* **G:** pair `(0011,01)` exact grouped score laws and `C_506(2)` fibres.
* **H:** window-count ratio `<24/25` (`L=400..2000` grid), `b_1000<1/32`,
  `(25/24)^100>32`.
* **I:** length-cap endpoint/derivative arithmetic.
* **J:** MARKext constants (`V'=11720` identity, `K<=41L^2`, `b^2<=4L`).
* **K:** scale constants (`192*52500`, `3(u-2)>=u`, dyadic identity).
* **L:** `q=9` m-sequence (`h=511,L=427`): `D_s in {255,256}`, sandwich
  `WinSep`, cap inequality `n_9>=90000L(3+lnL)`.

Finite checks are evidence for the listed instances; universal statements
are proved in the text. The searches of Sec. 2.4 are not reproduced in the
shipped verifier.

## 9. Ledger

**Question.** For R1 truths (`L<h<6L/5`, `h` unknown, `h<=B`) at
`eps=1/20`: (1) exactly which truths do the current audited decoders cover
and what is the remainder; (2) extend coverage with an `O(nL)` decoder at
`n=CB^4t/L` (`B>L`) with explicit constants, using the long R1 overlaps;
(3) a self-check complete on the home class with an exact statement of
soundness outside it under Definition P; rigorous obstructions where a
route is impossible at this count/speed.

**Result.** (1) Audited single-output coverage is `SEP union BA6 union
MARK9` (Sec. 2.1); `(C)` is unaudited and partial-rotation lists have no
selector, so neither is counted. (2) Two proved extensions: `WIN_R1`
(`Clust` adaptation, `192B^4t/L`, `O(nL)`, `L>=400`) using unaligned
read Hamming separation fed by the `>4L/5` window overlaps (Lemma 3.1),
and `MARKext` (span `<=19L/20`, `C1=10^10`, `O(nL)`) using placement
averaging over `q>=L/20` long-overlap placements. Remainder defined
exactly; nonemptiness open (no witness in searched families). (3)
(P-complete) on `W_R1` proved (Prop. 6.1); (P-sound) reduced to the exact
open `(LEN_R1)`+`(COMP_R1)`, with the pairwise `6N*` Bhattacharyya bound
proved here and score/window-count/length-cap forms refuted as stated.
Definition 3.1 for R1 refuted unconditionally at `L>=400` (Lemma 7.1 +
imported Theorem 3.3').

**Epistemic class.** Analytical proofs by adaptation (Theorems 4.1, 5.1,
Lemma 3.1, Lemma 7.1, Theorem 6.3, Proposition 6.5) importing audited
results at their stated scopes; exact finite computations (verifier,
witness properties, refutation instances); explicit open statements
(`Rem_R1` nonemptiness, `(LEN_R1)`, `(COMP_R1)`, `(O3)`). No Lean, no
lower bound on `N*` beyond imported `X5(2)`, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly `eps=1/20`;
single-strand oriented reads; audited middle-band3 lemmas at their
constants; audited `X5(2)`/`X5(3)`, `X2'(c)`; nstar8 cross-length
`p_S!=p_T` (audited); `(O3)` only where explicitly conditional.

**Evidence.** Proofs in Secs. 3-7; `verify_506_regime_r1_cover.py`
(69 blocks); imported notes/audits cited at section level.

**Failed approaches.** Constant-threshold score self-check (exact pair,
Sec. 6.3a); exact-window counts (Sec. 6.3b); length-only caps (Lemma 6.4);
degree-4 marker extension by the audited schedule (`Theta(L)` work
overflow, Sec. 7.1); full-span markers via placement averaging
(`q=o(L)` budget, Sec. 7.2); per-length scan selection (Sec. 7.4);
deriving composite soundness from pairwise `KL` alone (Sec. 6.2 uses
`D`, re-derived). Witness searches for `Rem_R1` in period+noise and
gap-defect families found no instance (Sec. 2.4).

**Recommended next packet.** Prove or refute `(LEN_R1)` for the `Clust`
decoder off `W_R1`, and attack `(COMP_R1)` via an `O(nL)` approximate
likelihood for simple candidates with uniform fluctuation control
(equivalently `(O3)` restricted to branch-produced simple candidates,
including precision); in parallel, decide nonemptiness of `Rem_R1`
(structured families beyond Sec. 2.4, or a covering theorem for
`SEP union BA6 union MARKext union WIN_R1`). Audit this note before
relying on it.

**Branch and commit.** `research/506-s49-r1cover-20261211`; this note and
its verifier are committed on that branch (signed commits in the branch
history).
