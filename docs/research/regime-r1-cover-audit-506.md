# Independent audit of the R1 coverage note (#506)

Status: **independent audit note with finite exact checks**, written by an
auditor who wrote neither the audited note nor the earlier notes and audits
it cites, 2026-12-11 UTC. Issue #506, milestone 2, exactly `eps = 1/20`
symmetric substitution noise, under the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). This audit
proves no new estimator, no lower bound on `N*`, and no completed milestone.
It audits the mathematical claims it can re-derive and says so when a claim
is only an obstruction estimate.

Materials audited, fetched from `origin` at the stated head:

* `docs/research/regime-r1-cover-506.md` and
  `docs/research/verify_506_regime_r1_cover.py` on
  `origin/research/506-s49-r1cover-20261211` at `fa40936` (the tip).

Context read on `origin/optimal-noisy` at `66928c1` (the audited branch is
based at `e5df7d2`, an ancestor): [middle-band-certified-branch-506.md](middle-band-certified-branch-506.md)
with [middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P, Definition V, Theorem 3.3');
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (`X9'`, `X5`);
[middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
with [middle-band3-audit-506.md](middle-band3-audit-506.md) (`Clust`,
Theorem 6.1, Lemma 1.4, Fact 3.3, Lemmas 3.4-3.6, 3.8);
[gap-elimination-markers-506.md](gap-elimination-markers-506.md);
[separated-length-certificate-506.md](separated-length-certificate-506.md);
[bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md);
[partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md);
[filtered-spectrum-506.md](filtered-spectrum-506.md);
[r2-composite-check-506.md](r2-composite-check-506.md) with
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md);
[regime-r2-promise-check-506.md](regime-r2-promise-check-506.md) with
[regime-r2-promise-check-audit-506.md](regime-r2-promise-check-audit-506.md);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) §7
(`X5(2)`) and [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md)
(`X5(3)`). The accepted notes on `main` were read first. Where a note and its
audit disagree, the audit's corrected statement is used.

Companion finite verifier:
[`verify_506_regime_r1_cover_audit.py`](verify_506_regime_r1_cover_audit.py)
(standard library only; exact integer/`Fraction` arithmetic, independent
re-implementation, does not import the audited verifier). It checks the
corrected statements below, not the audited forms.

## 0. Verdicts

Verdicts are per claim: **PASS**, **PASS with stated repairs**, or **FAIL**
(as stated). "PASS with stated repairs" means the mathematical conclusion
survives after the repair written here; the audited text does not contain
that repair.

| # | Claim of the audited note | Verdict |
|---|---|---|
| 1 | Audited single-output R1 coverage is `SEP union BA6 union MARK9`; `(C)` and the partial-rotation lists are excluded for the stated reasons | **PASS** |
| 2 | The old remainder `Rem_X9^old` and the new `Rem_R1` are defined exactly as complements | **PASS** as definitions |
| 3 | "Nonemptiness of `Rem_R1` is OPEN" | **FAIL as stated**: the note's own `h=127` witness at `L=106..126` lies in `Rem_R1` (its `L<400` text says so at `L=110`). Corrected: nonemptiness at `L>=400` (or for unbounded `h`) is open; the set is nonempty at small `L` |
| 4 | The `h=127` m-sequence witness: primitive, `WinSep`, fails `SEP/BA6/MARKext/(C)/BD6/SPARSE6` | **PASS** (with the sharpening `D_s = 64` exactly, not merely `{63,64}`; the shipped checks pass, but the Sec. 2.4 search is not shipped) |
| 5 | `WIN_R1`: the audited `Clust` proof does not use the band's lower edge, so it adapts to `L<h<6L/5` at `192 B^4 t/L` reads and `O(nL)` work for `L>=400` | **PASS with stated repairs** (amplification `g=t` or the sharper per-copy failure; inherited minor gaps of the middle-band3 audit A.2.5-A.2.8 and the `q2` rate) |
| 6 | Unaligned-Hamming separation and the `>4L/5` window-overlap lemma | **PASS** for both facts; wording repair: `Clust`'s separation is Fact 3.3 + `WinSep`; the support overlap is used for alignment/placement, not for `Clust` |
| 7 | `MARKext` (span `<=19L/20`) at `C1=10^10` reads, `O(nL)`, placement averaging over `q>=L/20` | **PASS with stated repair**: the audited source's span cap is `floor(9L/10)`, not `floor(19L/10)`; with that correction the adaptation and constants check out |
| 8 | (P-complete) on `W_R1` at `N_q=192B^4u/L <= (192/c_B)N*` | **PASS with stated repairs** (same amplification repair; state the `VERIFY_u` interface) |
| 9 | Pairwise `6N*` Bhattacharyya bound | **PASS** |
| 10 | Score-only self-check refuted exactly at `L=2` | **PASS with wording repair** ("zero power" should be "the ROC is the diagonal"; the scope caveat `L=2` is stated) |
| 11 | Exact-window-count self-check refuted at the R1 scale for `L>=1000`, "not (P-sound)" | **FAIL as stated** for the `(P-sound)` conclusion: `n>=C_0 N*` at that `(B,L,u)` is not established and needs the open `X5(5)`. The count-only TV computation at `n=192h^4u/L` is correct |
| 12 | No length-only cap certifies `|g|<=B` | **PASS** |
| 13 | Definition 3.1 for R1 refuted unconditionally at `L>=400` (Azuma simple truths + Theorem 3.3') | **PASS** |
| 14 | (P-sound) reduced to `(LEN_R1)+(COMP_R1)`, not claimed | **PASS** (honest reduction) |

The audited verifier passes unchanged (`OK: regime-r1-cover checks passed
(69 blocks)`, run as a consistency check only). Its `69 blocks` are 69
`ok()` calls, not 69 independent blocks.

## 1. Coverage inventory, exclusions, and the remainder

### 1.1 The three audited classes

Re-derived from the source notes (each source statement is at its audited
scope):

* **SEP** ([separated-length-certificate-506.md](separated-length-certificate-506.md)
  §1): `5h<6L` and `D(S) = min_{s!=0} Hamming(S,rot_s S) >= 2k+5a_h`,
  `k=h-L`, `a_h=ceil(sqrt(16 h b_h))`, `b_h=ceil(log2 h)`. Single output,
  deterministic, `O(nL+L)` bounded-word work, `n>=C_2 L^3 t` for `B>L`.
  It applies on R1 because `h<6L/5` gives `5h<6L`.
* **BA6** ([bounded-ambiguity-length-certificate-506.md](bounded-ambiguity-length-certificate-506.md)
  §1): there is a subgroup `H0<=Z_h` of order `<=Q`, `Q<=6` fixed, with
  `D_s(S)>=2k+12(Q+1)a_h^{(Q)}` for all `s` outside `H0`,
  `a_h^{(Q)}=ceil(sqrt(A_Q h b_h))`, `A_Q=47,51,53,56,56,57` for `Q=1..6`.
  Single output, `O_Q(L^3 t)` reads when `B>L`, `O_Q(nL+L)` work. Band
  `5h<6L`, so it applies on R1.
* **MARK9** ([gap-elimination-markers-506.md](gap-elimination-markers-506.md)
  §1): some labelled pattern on `r<=3` offsets `0=d_1<...<d_r<=floor(9L/10)`
  occurs exactly once cyclically. Single output at `C L^3 t` reads,
  `O(nL+L)` work, in the band `3h<4L`. R1 satisfies `3h<18L/5<4L`.

The statement in the audited note of each premise, band and scale matches
these sources. `B>L` is automatic on R1 (`h>L`, `B>=h`), so the `L^3 t`
scales are `<= c B^4 t/L` there.

### 1.2 The exclusions

* `(C)` of [filtered-spectrum-506.md](filtered-spectrum-506.md) has status
  "unreviewed analytical proof candidate" (its own header), so it is
  correctly **not counted** as audited coverage. Its condition
  `#{s : Hamming(W_a0,W_s) < 12(Q+1)a} <= Q` for every `a0` is what the
  audited note quotes.
* [partial-rotation-ambiguity-506.md](partial-rotation-ambiguity-506.md) is
  independently reviewed, `1<=Q<=31`, and outputs a **guarded candidate
  list**, one candidate per proposed `h`, with **no selector**: correctly
  excluded from single-output coverage.
* `BD`/`SPARSE` intersect R1 but are not in the `X9'` row; the audited note
  flags them separately rather than counting them. Correct.

### 1.3 The remainders

`Rem_X9^old` and `Rem_R1` are exact complements of the named property
classes, so the definitions are exact. Two precision points:

1. `SEP`, `BA6` and `MARK9` are property classes (sets of truths at each
   `L`), while the decoders are proved at their stated scopes. The
   complement is therefore a property-level remainder, as the audited note
   says. `MARKext` contains `MARK9` on R1 (`19L/20 >= 9L/10` and both bands
   hold), so `MARKext` subsumes `MARK9` there.
2. **The nonemptiness claim is wrong as stated.** The audited note proves
   at `L=106,110,120,126` that the `h=127` word fails `SEP`, `BA6` and
   `MARKext`, and it is `WinSep` (hence in `C_506`). Since `WIN_R1` carries
   the `L>=400` scope, the word is not in `WIN_R1`, so it lies in `Rem_R1`.
   The note itself says at `L=110` that it "is in `Rem_R1` as defined",
   which directly contradicts its verdict "nonemptiness OPEN". What is open
   is nonemptiness at `L>=400` (or for unbounded `h`); the set is nonempty
   at small `L`. My verifier records this explicitly.

### 1.4 The `h=127` witness

Independent recomputation (my verifier, not the audited one): the recurrence
`s[n+7]=s[n+1]^s[n]` gives a period-127 m-sequence of weight 64, primitive
as a DNA word, with `D_s = Hamming(S,rot_s S) = 64` **exactly** for every
`s!=0`. The audited note states the weaker `D_s in {63,64}`; the exact value
is 64. At `L=106,110,120,126` (all in R1) the minimum window Hamming
distances are `50,52,57,63`, all above `2L/5-1 = 41.4,43,47,49.4`. The
`SEP`, `BA6`, `MARKext`, `(C)` at `Q=6`, `BD6` and `SPARSE6` failures
recompute exactly; `MARKext` failure was checked by enumerating every
labelled pattern on `r<=3` offsets with span `<= floor(19L/20)` and finding
no tuple value of count one.

The witness is finite evidence, not an asymptotic statement. The note's
sentence that the small-size failures are partly an artefact
(`a_h > h/5` at `h=127`) is correct and appropriately hedged.

The search of Sec. 2.4 (300 period-plus-noise words, 3360 gap-constrained
words) is **not shipped** in the verifier, so it is not independently
reproducible from the branch; the note says so. I treat it as unverified
finite evidence.

## 2. `WIN_R1`: the Clust adaptation

### 2.1 Where the band's lower edge enters

I re-read the proof of [middle-band3-clustering-chernoff-506.md](middle-band3-clustering-chernoff-506.md)
§3 and the audit's §A.1. The lower edge `6L/5<=h` appears in Definition 1.2,
in Lemma 1.3 (m-sequence membership), and in the statements of Theorem 2.1
and Theorem 6.1. In the proof chain it is not used:

* **Ceiling.** `U>=B>=h` from `n>=G B^4 t/L` uses only `B>=h`.
* **Average cluster size.** Capped: `m/h >= K 20Lt/h > 20Lt` uses `K>h`.
  Uncapped: `n/U >= (Gt/L)B^3` gives `m/h >= (Gt/L)h^2 - 1/h >= 20Lt`
  because `h>=L` and `Gt>=192`.
* **Seed/misassignment/majority exponents.** They use `h<K` through
  `ln h <= 0.02655L+ln L`, and `WinSep(2/5-1/L)` for the per-position laws.
* **Base confidence.** `t0=3 <= 0.02L/ln2` at `L>=400`.
* **Amplification.** No band input at all.

In R1, `h<6L/5` and `K>=6L/5` for `L>=400` (checked exactly: `K` is
`ceil(L sqrt(V^L))`, `V=3307/3136`, and `(3307/3136)^L>=36/25` at `L=400`,
with the ratio increasing). Hence `h<K` holds throughout R1 and the imported
chain applies. I agree with the audited note's Remark 4.2 that the lower edge
is not used in Lemmas 3.4-3.6. This is a genuine adaptation, not a re-proof
of the imported lemmas.

### 2.2 The repairs the adaptation inherits

The middle-band3 audit's §A.2 is part of the audited scope, and its repairs
apply verbatim to `Theorem 4.1`:

* **Amplification (A.2.4).** Lemma 3.8 is false as stated with `g=ceil(t/3)`
  and per-copy failure `1/48`: `(2 sqrt(1/48))^g = 2^{-1.7925g}` is only
  `2^{-0.597t}`. The audited note's proof explicitly uses this form
  ("amplification: `g=ceil(t/3)<=t` blocks ... closes Theorem 3.7 at
  `C=3G=192` verbatim"). The repair keeps the constant: take `g=t` blocks;
  then `(2 sqrt(1/48))^t <= 2^{-t}`, and `n/g = 192B^4/L = 64*3*B^4/L` is
  still the base-confidence scale `G B^4 t0/L` at `t0=3`. Alternatively,
  the sharper per-copy failure `4e^{-0.02L}` with `g=ceil(t/3)` gives
  `2^{-3.77g} <= 2^{-1.26t}`. Either way `N_q=192B^4u/L` and `O(nL)` are
  unchanged. This is the same repair as in the R2 promise audit.
* **Minor gaps (A.2.5-A.2.8).** Early first-pass capture is not literally
  "assigned to its own seed"; Lemma 3.6 quotes the mean cluster size where
  only `J_x>=10Lt` is established; the cap interaction is not ordered
  explicitly; `K` needs a computable `K_hat>=K` (`L 2^{L/25}+1` costs
  `O(L)`). None changes the theorem.
* **`q2` rate (A.2.2).** `e^{-0.1L}` is not uniform; the true rate is
  `0.09803...`, but the budget `m q2 <= 2^-t/6` still holds on the base
  range. The audited note's `e^{-0.1L}` is therefore a finite-range constant,
  not a uniform one.

With these repairs, `Theorem 4.1` gives `192B^4t/L` reads and `O(nL)` work.
Without the amplification repair the stated error bound is not established.

### 2.3 Unaligned-Hamming separation and the `>4L/5` overlap

Two separate facts:

* **Read separation (`Clust`).** Fact 3.3 of middle-band3 is exact: for two
  reads of windows at clean distance `d`, the per-position mismatch
  probability is `29/300` on the `L-d` agreeing positions and `871/900` on
  the `d` differing ones. The expected read Hamming gap between different
  windows and the same window is `d(871/900-29/300) = 196d/225`. With
  `d>=2L/5-1` this is `Theta(L)`. `WinSep` supplies `d` directly; no overlap
  count is needed.
* **Window support overlap.** Lemma 3.1 is correct: two length-`L` windows
  on `Z_h` miss arcs of length `k=h-L` each, so their supports meet in at
  least `h-2k=2L-h>4L/5` positions when `h<6L/5`; and
  `D_s-k<=Hamming(W_x,W_{x+s})<=D_s` because the window comparison is a
  sub-sum of the `h` rotation terms. This overlap is what makes alignment
  placements and the marker placement average well-defined on most of a
  read. It is not the source of `Clust`'s separation.

So the ledger phrase "unaligned read Hamming separation fed by the `>4L/5`
window overlaps" conflates two mechanisms; both are correct, but the
attribution should be separated.

## 3. `MARKext`: span extended to `19L/20`

### 3.1 The source and the actual change

[gap-elimination-markers-506.md](gap-elimination-markers-506.md) proves its
theorem for `s_max = floor(9L/10)`, band `3h<4L`, `q = L-d_r >= L/10`,
`V = 90R^2+100 = 5860`, and rounds using `h<4L/3`. The audited note writes
that "the span cap `s_max=floor(19L/10)` is replaced by
`s_max=floor(19L/20)`" (line 275). The source cap is `floor(9L/10)`, not
`floor(19L/10)`: this is a typo in the audit target, not a mathematical
statement. The real change is `9L/10 -> 19L/20`, hence `q>=L/20` instead of
`L/10`, and the band `3h<4L -> 5h<6L`.

### 3.2 Re-derivation of the changed steps

* **Class inclusion.** Sparse-defect words have span `<= (r-1)h/r <= 2h/3`;
  in R1 `2h/3 < 4L/5 < 19L/20`. Fine.
* **Selection masses.** `h<6L/5` gives `1/h in (5/(6L),1/L]`; the test
  interval is `[11/(16L),5/(4L)]`; `5/6-1/16 = 37/48 > 11/16` and
  `1+1/16 < 5/4`. Bad masses are `0` or `>=2/h > 5/(3L) > 5/4L + 1/(16L)`.
  The tolerance `1/(16L)` separates both. Fine.
* **Arm count.** `K = 4+16s+64 C(s,2) = 4+16s+32s(s-1)` at `s=floor(19L/20)`
  is `<=41L^2` (checked for `L=2..2000`; the quadratic is monotone). Fine.
* **Length average.** `q=L-d_r>=L/20`; the conditional mean of the summand
  is `0` or `1/q`; at most `r^2<=9` summands overlap a given one;
  `|X_P|<=R=8`. So `Var(Z)<=9R^2/q+1/q^2<=11520/L+200/L=11720/L` for
  `L>=2`. Fine.
* **Chebyshev.** `m=2^14 V' L^3` per group: `P(|mean Z-1/h|>=1/(16L^2))
  <=256V'L^3/m=1/64`. Fine.
* **Rounding.** The same `|z-1/h|<1/(8h^2)` step uses `h<4L/3`, implied by
  R1; then `|1/z-h|<1/2`, and the accepted rounded value is restricted to
  `[L,6L/5)`. Fine.
* **Recovery.** `4(h-L)<h` because `h<6L/5` gives `h-L<h/6`; the union of
  forbidden translations is `<4h<8L`, and the threshold `1/(2L)` is below
  `1/h>5/(6L)`. Fine.
* **Accounting.** Selection samples `<=2.06*10^6 L^3 t`, certification
  `(t+4)2^14V'L^3 <= 4.48*10^8 t L^3`, recovery `<=1.31*10^5 L^3 t`:
  total `<4.5*10^8 t L^3 < 10^9 L^3 t`. Work: selection `<=2.15*10^7 L^4 t`,
  certification `(t+4)2^14V'L^4 <= 4.48*10^8 t L^4`, recovery
  `<=10^7 L^4 t`: total `<5*10^8 L^4 t < 10^9 L^4 t`. `C1=10^10 L^3 t`
  reads at `L` work per read is `10^10 L^4 t`, which dominates. Fine.

Verdict: PASS with the typo repair. The `19L/20` threshold is exactly what
the `O(1/q)` variance pays for; the note correctly labels the `q=o(L)`
failure as a route insufficiency, not an impossibility theorem.

## 4. The self-check

### 4.1 (P-complete) on `W_R1`

The branch `B_R1` is the R2 skeleton with `E` replaced by the amplified
`Clust`. `(V1)-(V3)` are decidable in `O(h_g L)`: dictionary of `(L-1)`-mers,
cycle walk. A passing `g` has distinct windows and `(L-1)`-mers, one directed
cycle, unit multiplicities, primitivity (a period repeats windows) and a
singleton fibre (unique Euler circuit), so `g in C_506` with simple spectrum;
`h_g>=L` by (V1).

Completeness on `W_R1`: Theorem 4.1 (repaired) returns `S` up to rotation
with probability `>=1-2^-u` at `n>=192B^4u/L`; `WinSep` gives (V2)-(V3);
`h_g=h<=B<=U` because `64B^4u<=nL` (from `n=192B^4u/L`); work `O(nL)`. The
scale comparison `192B^4u/L <= (192/c_B)N*(B,L,2^-u)` is `X5(2)` at `B>L`,
automatic on R1. So `(P-complete)` holds on `W_R1` with `c_q=192/c_B`, with
the same amplification repair. Note this is `(P-complete)` for the promise
class `W_R1`, not for the full `X9'` home class `R1`; the audited note says
`on W_R1` and does not claim the full class.

The `VERIFY_u` interface should be stated explicitly: the structural
`(V1)-(V3)` verifier is a fixed deterministic `O(nL)` predicate, and no data
test `(V4)` is included. With `(V4)` included, `(P-complete)` would also need
`(V4)` to accept under the true candidate (the R2 audit's interface repair).
The audited note here chooses the structural option, which is the clean one.

### 4.2 The pairwise `6N*` Bhattacharyya bound

Re-derived independently:

* `TV(P,Q)<=sqrt(1-rho^2)` by Cauchy-Schwarz, and
  `TV(P^{tensor n},Q^{tensor n})<=sqrt(1-e^{-2nD})` since `rho^n=e^{-nD}`.
* The likelihood-ratio test "declare `Q` iff `q>=p`" has both errors
  `<=e^{-nD}`: on the acceptance set `sqrt(pq)>=p`, so `P(accept)<=rho^n`;
  symmetrically.
* If a test has both errors `<=2^-u`, then `TV_n>=1-2^{1-u}`, hence
  `e^{-2nD}<=1-TV_n^2<=1-(1-2^{1-u})^2=2^{2-u}(1-2^-u)<=2^{2-u}` and
  `nD>=((u-2)ln2)/2`.

At `n0=N*(B,L,2^-u)`, an optimal estimator exists (finite class; distinct
rotation classes have `D>0`; ML errs `<=|class|e^{-nD_min}`; upward
closure), and it induces a pair test, so `n0 D >= ((u-2)ln2)/2`. At
`n>=6n0`, `nD>=3(u-2)ln2>=u ln2` for `u>=3`, so the Bayes test has both
errors `<=2^-u`. The bound is an oracle statement (the test knows both
laws); it is not an implementable `Psi`. PASS.

### 4.3 Refuted forms

**(a) Score-only.** Verified exactly at `L=2`: `g=0011`, `S=01` are both in
`C_506(2)` (exhaustive fibre check), and `T_g(y)=sum_{w in W_g}57^{matches}`
has the identical law `{4:1/900, 116:29/450, 3364:841/900}` under `q_g` and
`q_S`. Hence `s_g=log q_g` has the same law and no `s_g`-only test has power
beyond its size: the ROC is the diagonal. The audited note's phrase "zero
power at any threshold" is imprecise (an always-accepting test has power 1
and size 1); the correct statement is "no separation". The scope caveat
(`L=2`, no such pair at `L>=400`) is stated. PASS with the wording repair.

**(b) Exact-window count.** The TV computation is correct: at
`n=192h^4u/L`, `u=3`, along m-sequences `h=2^q-1`, `L=floor(5h/6)+1`, the
per-read hit probabilities differ by at most `h(19/20)^L`, so the count laws
differ by at most `2nh(19/20)^L<=2b_L`,
`b_L=18432L^4(19/20)^L`, `b_{L+1}/b_L=((L+1)/L)^4(19/20)<24/25` for
`L>=400`, `b_1000<1/32`; a `7/8`-complete count test accepts the rival with
probability `>=13/16>1/8` at that `n`.

But the audited note concludes "not (P-sound)". `(P-sound)` is only tested
at `n>=C_0 N*(B,L,2^-u)`, and at this `(B=h,L,u)` that lower bound on `n` is
**not established**: it needs an upper bound on `N*` for `B>L`, which is
`X5(5)`, explicitly open. The same argument in
[r2-composite-check-506.md](r2-composite-check-506.md) was judged by
[r2-composite-check-audit-506.md](r2-composite-check-audit-506.md) to
"fail as stated, because `n_q>=C0 N*` is not shown (it needs an upper bound
on `N*`)". The R1 version inherits exactly that defect. Corrected statement:
"at `n=192h^4u/L` the exact-window-count test does not separate the
m-sequence from `A^{h-1}C`; whether this refutes `(P-sound)` depends on the
open `X5(5)`." FAIL as stated for the `(P-sound)` conclusion.

Minor: the note says `q>=9` gives `L>=427`; `floor(5*511/6)+1=426`. The
`L>=1000` claim is unaffected (`q>=11`), and `L=426` is still `WinSep` by
the sandwich.

**(c) Length-only cap.** Verified on the explicit instance: `q=9`,
`h=511`, `L=427` is in R1, `D_s=256` exactly, so
`Hamming(W_x,W_y)>=256-84=172>2L/5-1`; `WinSep`, hence a `W_R1` truth.
Completeness at `B=511` forces a length-only sub-check to pass
`(511,n_9,427,3)`, `n_9=192*511^4*3/427`; at the same triple
`n_9>=90000*427*(3+ln427)` while
`6N*(427,427,2^-3)<=6*15000*427*(3+ln427)` by `X5(3)`, so the `B=427`
promise holds and soundness would require rejecting length 511. The general
fixed `C_0` follows along `L_q=floor(5h_q/6)+1` since
`n_q/(L_q(3+lnL_q))->infty`. The dispatch-ceiling remark (`h_g<=U` does not
imply `h_g<=B`) is also correct. PASS.

### 4.4 Definition 3.1 refuted for R1 at `L>=400`

Re-derived Lemma 7.1: take `h=L+1` and `S` uniform on DNA. For `x!=y`,
`H=Hamming(W_x,W_y)` has mean `3L/4` (each compared pair is two distinct
uniform positions) and bounded differences `<=2` (one symbol lies in at most
two compared pairs). Azuma: `P(H<=EH-a)<=exp(-2a^2/(4h))`; at `a=7L/20` the
exponent is `49L^2/(800h)>49L/960` because `h<6L/5`. The union over `<L^2`
pairs fails with probability `<L^2 e^{-49L/960}<1` because
`2lnL<=L/20=48L/960<49L/960` for `L>=400` (`lnL<=L/40`: endpoint
`ln400<10` from `400<e^{10}`, derivative `1/40-1/L>0`). So a `WinSep` truth
exists in R1; by Lemma 1.4 it is primitive with singleton fibre.

The imported audited Theorem 3.3' then gives: any branch complete on such a
truth (any work budget) violates all-input soundness on truths `S_k` with
`|S_k|->infty`. Since `X9'`'s home class is all of R1, `X9'` under
Definition 3.1 is refuted unconditionally for every `L>=400`, which suffices
against the universal statement. This upgrades "mod. R2" for R1. PASS.

## 5. (P-sound) and the reduction to `(LEN_R1)+(COMP_R1)`

`(LEN_R1)` and `(COMP_R1)` are stated exactly as the remaining open
statements. I re-derived Proposition 6.5: on the bad event `(V3)` gives
`g in C_506` simple; split on `|g|>B` (probability `<=2^{-(u+1)}` by
`(LEN_R1)`) and `|g|<=B` (`<=2^{-(u+1)}` by `(COMP_R1)` soundness); union
gives `2^-u`. Completeness runs `Clust` at `u+1`:
`192(u+1)<=256u` for `u>=3`, so `256B^4u/L <= (256/c_B)N*` by `X5(2)`;
`(COMP_R1)` completeness accepts. The `u -> u+1` shift is absorbed into
`C_0` by `X2'(c)` (`N*(u+1)<=5N*(u)`).

The audited note does **not** claim `(P-sound)`: it says explicitly that
`(P-sound)` for `B_R1` is not proved and that no `O(nL)` length-blind
composite test is exhibited or proved impossible. That is honest.

What is proved outside `W_R1` is exactly what the note lists: any returned
`g` is simple-spectrum in `C_506`; every fixed pair `<=B` is Bayes-separated
at `6N*`; the `B`-known composite is information-theoretically settled at
`C_0=1`; the `O(1)` rival list works conditional on `(O3)`; the score-only
form is refuted, and exact-window-count tests are refuted at the stated `n`
but not at the promise scale (as above); no length-only cap disposes of
`|g|>B`.

## 6. Route-level obstructions (recorded, not lower bounds)

The audited note's Secs. 7.1-7.4 are labelled route-level. Rechecked as
scaling statements: degree-`>=4` markers under the same schedule have
`K_4=Theta(L^3)` arms and first block `Theta(L^2t)`, so work
`Theta(L^5t)` against the `O(L^4t)` budget at `B~L`; small-placement markers
have Chebyshev-sufficient reads `O(L^4)` at `q=1` against `O(L^3t)`; the
per-length scan does not select `h`. These obstruct those routes, not the
problem; the audited note says so. I did not independently verify Sec. 7.4's
expectation claim beyond reading it, and it is not used in any verdict
above.

## 7. Finite verifier

`python3 docs/research/verify_506_regime_r1_cover_audit.py` (70 checks)
independently re-implements and checks:

* **A:** the elementary `e`/`ln` brackets; `K>=6L/5` at `L=400..420`;
  `|R1|=5,19` at `L=30,100`; `R1` implies `3h<4L`; `h=L+1` in R1.
* **B:** the `h=127` m-sequence: `D_s=64` exactly, primitivity, the four
  `WinSep` minima `50,52,57,63`, and exact `SEP`/`BA6`/`MARKext`/`(C)`/
  `BD6`/`SPARSE6` failures; the `L=110` remainder witness.
* **C:** the `q=9` m-sequence: `D_s=256`, `WinSep` at `(511,427)`,
  `n_9` against the `B=L` scale; the `L=426` off-by-one.
* **D:** the Azuma arithmetic `49L^2/(800h)>49L/960` and
  `2lnL<49L/960`.
* **E:** the `Clust` constants, the amplification repair (`g=t` works,
  `g=ceil(t/3)` fails at `t=100`), and `K>=6L/5>h`.
* **F:** `MARKext` constants `V'=11720`, the Chebyshev identity, `q>=L/20`,
  `K<=41L^2`, `J` bounds, majority and total-budget inequalities.
* **G:** the pairwise `3(u-2)>=u`, `192(u+1)<=256u` and dyadic identity.
* **H:** the exact `L=2` score-blindness pair and `C_506(2)` fibres.
* **I:** the exact-window-count TV arithmetic, with an explicit printed
  warning that the promise scale is **not** checked (it is the open
  `X5(5)`).
* **J:** the `MARKext` span correction arithmetic.

It does not check the audited note's unshipped Sec. 2.4 search, nor any
probabilistic universal statement.

Minor defects of the audited verifier (finite evidence, not proofs):
Block A's label `K>=6L/5>K>L` is self-contradictory, although its assertion
`5K>=6L and K>L` is correct; Block E asserts only `D_s in {63,64}`, weaker
than the exact `D_s=64`; and Block F checks primitivity, the `D_7` and window
facts and the count-one pair, but not the `SEP`/`BA6`/`(C)` failures that the
note's prose attributes to the same word.

## 8. Ledger

**Question.** Independently audit the R1 coverage note: the audited
single-output inventory and remainder, the `h=127` witness, the `Clust`
adaptation to `L<h<6L/5`, the span-extended markers, the self-check at
`N*`, the refuted forms, and the honest reduction of `(P-sound)`.

**Result.** The coverage inventory (`SEP`, `BA6`, `MARK9`) and the exclusions
of `(C)` (unaudited) and the partial-rotation candidate lists (no selector)
are correct; the remainder is defined exactly, but "nonemptiness OPEN" is
false as stated because the note's own `h=127` witness at `L=106..126` is in
`Rem_R1` - only nonemptiness at `L>=400` is open. The `h=127` witness passes
(the sharper `D_s=64`). `WIN_R1` adapts to R1 because the imported proof
uses only `h<K` and `WinSep`, with `K>=6L/5>h`; it needs the audited
amplification repair (`g=t` or the sharper per-copy failure) and inherits the
minor gaps A.2.5-A.2.8. The unaligned-Hamming separation is Fact 3.3 +
`WinSep`; the `>4L/5` support overlap is a separate correct fact used for
alignment/placement. `MARKext` is correct after correcting the source span
cap typo (`9L/10`, not `19L/10`), with `V'=11720` and `C1=10^10` accounting
re-derived. `(P-complete)` on `W_R1`, the `6N*` Bhattacharyya bound, the
`L=2` score pair, the length-cap obstruction and the unconditional
Definition-3.1 refutation at `L>=400` all pass. The exact-window-count
refutation is **FAIL as stated** for `(P-sound)`: the promise scale
`n>=C_0N*` is not established and needs the open `X5(5)`; the count-only TV
computation at the stated `n` is correct. `(P-sound)` is honestly reduced to
`(LEN_R1)+(COMP_R1)` and is not claimed.

**Epistemic class.** Independent analytical audit with exact finite checks.
The `Clust` and `MARKext` adaptations are analytical given the audited
lemmas; the `h=127`, `q=9`, `L=2` and TV arithmetic are finite computations
(evidence only); the Definition-3.1 refutation is analytical using the
audited Theorem 3.3'. No Lean, no new estimator, no lower bound on `N*`, no
milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly `eps=1/20`;
audited sources at their stated scopes; `X5(2)` and `X5(3)` as audited;
`(O3)` only where explicitly conditional.

**Evidence.** Re-derivations in Secs. 1-6; `verify_506_regime_r1_cover_audit.py`
(70 checks); the audited verifier rerun unchanged (69 checks).

**Failed approaches.** In the audited note: the `g=ceil(t/3)` amplification
(inherited), the `Rem_R1` nonemptiness verdict, the exact-window-count
`(P-sound)` conclusion at an unproved promise scale, and the
`span cap 19L/10` source description. In this audit: an initial `D_s`
assertion copied from the audited note's `{63,64}` (replaced by the exact
`64`), and an initial `2^g(1/48)^{g/2}=2^{-2g}` arithmetic slip (corrected
to `2^{-1.7925g}`).

**Recommended next packet.** Prove or refute `(LEN_R1)` and attack
`(COMP_R1)` (equivalently `(O3)` restricted to branch-produced simple
candidates), decide nonemptiness of `Rem_R1` at `L>=400` (covering theorem
for `SEP union BA6 union MARKext union WIN_R1`), and state explicitly which
amplification repair the imported `Clust` theorem uses.

**Branch and commit.** `research/506-s49-r1caudit-20261211`; this note and
its verifier are committed on that branch (signed commits in the branch
history).
