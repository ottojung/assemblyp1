# Independent audit of the O3-lag note: the `B = L` combinatorial core, the sparse-certificate gate threshold, imported sub-branch coverage, and the all-words bordered lag lemma (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O3)

Status: **independent audit research note, PASS / PASS with repairs / FAIL per
item; repairs R-LAG-1 to R-LAG-4 recorded in Section 6 and applied to
[x10-o3-lag-506.md](x10-o3-lag-506.md) (R-LAG-3 also to the O3-lag paragraph of
[m2-gap-map-506.md](m2-gap-map-506.md)); no closure is claimed, no general
lower bound is proved, and O3 stays OPEN.**

Session 50, 2026-12-15, branch `research/506-s50-o3lagaudit-20261215`, based
on `origin/research/506-s50-o3lag-20261215` (tip `0c00f2a6`) with
`origin/optimal-noisy` merged in first. The audited packet is
[x10-o3-lag-506.md](x10-o3-lag-506.md) and its exact verifier
[verify_506_x10_o3_lag.py](verify_506_x10_o3_lag.py) (20,772 checks; rerun
here: all pass, about 85 s). **I wrote none of it.** Exactly `eps = 1/20`
symmetric substitution; no other noise rate is considered. The scope is the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2) as read through the O3 leaf of
[m2-gap-map-506.md](m2-gap-map-506.md) and
[m2-plan-506.md](m2-plan-506.md) Section 3.4.

Independent exact checker written for this audit:
[verify_506_x10_o3_lag_audit.py](verify_506_x10_o3_lag_audit.py)
(written from scratch; standard library and `fractions.Fraction` only; no
randomness; no floating point in any decision; 20,830 checks, about 100 s
single-process). It does not import, copy or run the packet's verifier.

Labels: **proved** (an argument in this audit), **verified finite** (exact
bounded computation; evidence for the displayed instances), **imported
audited** (a named merged note with an independent audit, at its scope),
**standard** (a named external theorem), **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma B-L-EXACT (the combinatorial core at `B = L` is empty) and Lemma B-L-LEN (length forced at the sharp scale): statements and proofs | **PASS**: B-L-EXACT is correct — at `m = h = L`, exact (a)+(b) at tolerance `1/(16L)` force `S` a rotation of `g` by integrality alone, with no border, fibre, primitivity or lag hypothesis; the tolerance-`1/L` sharpness witness exists (binary `L = 2`: `S = AA`, `g = CA`, `P = C`). B-L-LEN is correct: under the target promise the range `n <= c N*(L,L,2^-u)` forces `B = L` for `L >= L0(c)`, with the explicit `L0(c)` satisfying the displayed threshold by exact squaring. The exhaustive binary check at `L = 3..6` recomputes |
| 2 | Theorem B-L-GATE (exact `1/1024` threshold) and Corollary B-L-CQ (`c_q` lower bound, no fixed `c_q`): recomputation at every `G < 1/1024`, soundness side, and scope | **PASS with repairs** R-LAG-1, R-LAG-2: the refutation for every `G < 1/1024` is exact (integer cap `Bcap <= L/16` iff `G <= 1/1024` at `n = G L^3 u`; `K = ceil(G L) <= L/1024` whenever `L(1/1024 - G) >= 1`). But the boundary itself is also refuted along `1024 \| L` (`K = L/1024`, `L = 1024 K` with equality), so soundness of the family needs `G > 1/1024`, not `G >= 1/1024` (R-LAG-2); no soundness is proved for `1/1024 < G < 10^8`. The `c_q >= L^2/(1024*15000*(1+ln L/u))` bound and its growth recompute, and the claim is correctly scoped to the sparse `VERIFY_ext` family. The Sec. 3.3 marker threshold is `4.52*10^13`, not the printed `4.5*10^5` (R-LAG-1); the qualitative conclusion is unchanged |
| 3 | Imported audited coverage: ANCHOR on `SING cap H^(16)` at `6*10^8 N*`, `H_R1` at `3*10^12`, `k`-mer decoder at `1.4*10^12 N*` — exact quotes, constants and classes | **PASS with repairs** R-LAG-3, R-LAG-4: the constants `6*10^8`, `3*10^12`, `1.4*10^12` recompute from the audited sources (Section 3). Two scope repairs: ANCHOR's `(P-complete)` needs `L >= 17` and `H_SING16` is empty for `L > 3^16+16` (R-LAG-4); the tag-12 branch is `(P-complete)` for every `B >= L` plus slice `(P-sound)` at `B = L`, not unconditional promise-certification in the sense of Definition P/V — full soundness needs the conditional guard composite F12 (R-LAG-3). The `k`-mer decoder is correctly stated as `h`-correct with no fixed certificate. The remainder of the slice is O4, correctly left open |
| 4 | LAG-TILE, LAG-FIBRE (proofs) and the exhaustive binary search `L <= 7` (complete for its stated range?) | **PASS**: both reductions are correct (a counterexample needs a gap `!= m` and `spectrum(S) != c spectrum(g)`; the primitive-only pair has `spectrum(S) = 2 spectrum(g)` with `g^2` an all-words rival, checked at `L = 400, 401`). The search was recomputed independently from scratch over the full stated range (`L = 3..7`, `m in [L, 6L/5)`, `h = c m <= 2L+4`, singleton all-words fibre, primitive `S`): no counterexample. An extended range (`L <= 5`, `h <= 3L`) is also empty. Finite evidence only, as labelled |
| 5 | Scope: O3 OPEN, method obstructions not presented as impossibility, nothing upgraded | **PASS**: O3 stays OPEN everywhere (note, ledger, gap-map entry E16); the Sec. 3.3 variance/work items are labelled method obstructions; the gate refutation is of a certificate shape in the sparse family, not a general lower bound; no leaf status changes; the `h = L` slice is correctly assigned to O4 |

AUDIT-STATUS: <<item 1 **PASS** (B-L-EXACT and B-L-LEN re-derived; the tolerance-`1/(16L)` integer forcing and the explicit `L0(c)` threshold recomputed exactly, the `1/L` sharpness witness exhibited); item 2 **PASS with repairs** R-LAG-1, R-LAG-2 (B-L-GATE exact for `G < 1/1024`; the boundary `G = 1/1024` is also refuted along `1024 | L`, so soundness needs `G > 1/1024`; the `c_q` bound is unchanged and is scoped to the sparse `VERIFY_ext` family; the Sec. 3.3 threshold is `4.52*10^13`, not `4.5*10^5`); item 3 **PASS with repairs** R-LAG-3, R-LAG-4 (ANCHOR `6*10^8 N*` for `L >= 17`, class empty for `L > 3^16+16`; tag-12 is `(P-complete)` plus slice `(P-sound)`, not unconditional promise-certification; `k`-mer `1.4*10^12` with no certificate); item 4 **PASS** (LAG-TILE, LAG-FIBRE proved; exhaustive binary search `L <= 7` recomputed independently, no counterexample; extended range `L <= 5`, `h <= 3L` also empty); item 5 **PASS**; `O3` stays **OPEN**>>

## 1. Sources, imports, scope and the fibre convention

Read at the cited sources, not from the packet's prose.

- **The O3 leaf** E16 of [m2-gap-map-506.md](m2-gap-map-506.md): `X9'` on
  `R1 = {L < h < 6L/5}` is OPEN; only `(P-complete)` on `W_R1` (E17) is
  proved. [m2-plan-506.md](m2-plan-506.md) Sections O3 and 3.4 ask for a fixed
  `O(nL)` branch with both halves on `R1reg \ W_R1` at `C N*`, uniformly in
  `B >= L`. The packet's `B = L` material is the slice the marker route left
  open (remainder item 3 of the arc note); the packet correctly states that
  the `h = L` slice is O4's and that O3 proper is untouched.
- **The predecessors.** [x10-o3-border-506.md](x10-o3-border-506.md) with its
  audit [x10-o3-border-review-506.md](x10-o3-border-review-506.md):
  Theorem B-L-FAIL (the explicit pair `g = B A^{L-4} C^3`, `S = A^{L-3} C^3`,
  `P = CCC`, accepted with probability `>= 997/1000` at `n1 = K L^2 u` for
  every `C0, K`) and Theorem MARK** (gate `G = 10^8` sound at `B = L`).
  [x10-o3-arc-506.md](x10-o3-arc-506.md) with its audit
  [x10-o3-arc-review-506.md](x10-o3-arc-review-506.md): Theorem MARK*
  (`B > L` only) with repair R-ARC-1. [x10-o3-reg-506.md](x10-o3-reg-506.md)
  Section 5 as corrected by the dated correction there (R-B2): the sentence
  claiming the same Bernstein bounds at `B = L` under the `K L^2 u` gate is
  false by B-L-FAIL. The lag packet builds on exactly these.
- **`(I-X5)`** ([composition3-promise-506.md](composition3-promise-506.md)
  Section X5, items 1-4, PROVED audited): `N*` nondecreasing in `B`;
  `N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L` with `c_B = 1/52500`;
  `10^-8 L(t+ln L) <= N*(L,L,delta) <= 15000 L(t+ln L)`; hence
  `N*(B,L,delta) >= 10^-8 L(t+ln L)` for every `B >= L`. At `delta = 2^-u`,
  `t = u`. The packet restates these faithfully; `15000 * 52500 =
  787500000` is the constant in B-L-LEN.
- **`(I-MARK)`** (Theorem 5.1 of [regime-r1-cover-506.md](regime-r1-cover-506.md)
  Section 5, audited PASS with the span-cap repair in
  [regime-r1-cover-audit-506.md](regime-r1-cover-audit-506.md) Section 3):
  if `5h < 6L` and a labelled pattern on `r <= 3` offsets
  `0 = d_1 < ... < d_r <= floor(19L/20)` occurs exactly once cyclically, a
  deterministic length-blind estimator of worst-case `O(nL)` work returns
  `S` up to rotation with probability `>= 1 - 2^-t` for `t >= 3` at
  `n >= C1 L^3 t`, `C1 = 10^10`. The packet restates it faithfully (the
  audited source's span cap is `floor(9L/10)` before the `19L/20`
  extension; the packet's restatement uses the extended cap, which is the
  audited Theorem 5.1 statement).

**Which fibre convention is operative.** [composition3-promise-506.md](composition3-promise-506.md)
Section 1.1 defines `C_506` by the singleton own-length `L`-spectrum fibre
over all rival words. LAG-FIBRE and the Sec. 4.1 statement use exactly this
convention; the primitive-only pair is exhibited only to be excluded by it.
No convention drift found.

## 2. Item 1: B-L-EXACT and B-L-LEN

### 2.1 Lemma B-L-EXACT

**Statement.** `h = |S| = L`, `|g| = L`, `P` a labelled pattern on
`0 = d_1 < ... < d_r` with `count_g(P) = 1`; if the exact frequencies satisfy
(a0) `|count_S(P)/L - 1/L| <= 1/(16L)` and (b0)
`|count_S(Q_{x,a})/L - count_g(Q_{x,a})/L| <= 1/(16L)` for all `x in Z_L`,
`a in Sigma`, then `S` is a rotation of `g`.

**Re-derived proof.** (a0) times `L` gives `|count_S(P) - 1| <= 1/16`, so
`count_S(P) = 1`. For each `x`, with `a = g[x]`, both hypotheses give
`count_g(Q_{x,g[x]}) = 1` and `|count_S(Q_{x,g[x]}) - 1| <= 1/16`, so
`count_S(Q_{x,g[x]}) = 1`. Every `Q`-occurrence is a `P`-occurrence; `S` has
exactly one, at `p`, so `S[p+x] = g[x]` for all `x`, i.e. `S` is the rotation
of `g` read from `p`. No border, fibre, primitivity or lag hypothesis is
used. The proof is correct; the exhaustive binary check (`L = 3..6`, all
`S, g`, every count-1 `P` with `r <= 3`) recomputes in my Block B.

The sharpness remark is also correct: at tolerance `1/L` the integer step
fails. The first binary witness (my search) is at `L = 2`: `S = AA`,
`g = CA`, `P = C` at offset `0`. Then `count_S(P) = 0` and `count_g(P) = 1`,
so (a0) holds with equality, `|0 - 1/2| = 1/2 <= 1/L`; every (b0) difference
is likewise `<= 1/L` (the only nonzero ones are the two with value `1/2`);
yet `S` is not a rotation of `g`. My Block B exhibits this witness and
verifies both hypotheses at tolerance `1/L` exactly.

### 2.2 Lemma B-L-LEN

**Statement.** `L >= 400`, `u >= 3`, `C >= 1`, `c >= 1` fixed, `Cc =
7.875*10^8 c`, `L0(c) = max(400, 2*ceil(sqrt(Cc)), n0(c)+1)` with `n0(c)`
least with `9 n^3 >= 64 Cc^2`. For `L >= L0(c)` and
`C N*(B,L,2^-u) <= n <= c N*(L,L,2^-u)`, one has `B = L`, hence `h = L`.

**Re-derived proof.** By (I-X5) item 3, `n <= 15000 c L (u + ln L)`. If
`B > L`, (I-X5) item 2 and `C >= 1` give `n >= L^3 u/52500`. Both cannot
hold when `15000 c L(u+lnL) < L^3 u/52500`, i.e.
`7.875*10^8 c (1 + ln L/u) < L^2`. With `u >= 3`, `ln L <= 2 sqrt L`, it
suffices `L^2 > Cc (1 + (2/3) sqrt L)`. At `L >= L0(c)`: `L >= 2 sqrt(Cc)`
gives `L^2 >= 4 Cc`, so `Cc <= L^2/4`; and `L >= n0(c)+1 > n0(c)` with
`9 n0(c)^3 >= 64 Cc^2` gives `L^{3/2} > 8Cc/3`, i.e. `(2/3) Cc sqrt L <
L^2/4` (equivalently `9 (L^2 - Cc)^2 > 4 Cc^2 L`). Hence
`Cc (1 + (2/3) sqrt L) < L^2`, `B > L` is impossible, and `h <= B = L`,
`h >= L` give `h = L`. `[]`

My Block B checks the threshold at `L0(c)` by exact squaring for
`c in {1, 10, 10^6, 10^12}` (and `L0 >= 2 sqrt(Cc)`, `9 L0^3 >= 64 Cc^2`).
Correct. The remark that the estimator can then discard `|g| != L` is a
consequence of the promise, correctly stated as such.

## 3. Item 2: B-L-GATE and B-L-CQ

Recall the family: `VERIFY_ext` with `Bcap = max{b >= 1 : 64 b^4 u <= nL}`,
marker tolerance `1/(16 Bcap m)`, extension/width-9 tolerances `1/(8 Bcap)`,
gate `n >= G L^3 u` (resp. `K L^2 u`).

**The cap equivalence.** At `n = G L^3 u`,
`Bcap^4 <= nL/(64 u) = G L^4/64`, so `Bcap <= L/16` iff
`G/64 <= 1/65536` iff `G <= 1/1024`. My Block C checks the equivalence on
both sides of the boundary and computes the exact integer cap at
`G = 1/1024` (`Bcap = L/16` at `L = 10^10`, `u = 10^5`) and just above
(`Bcap > L/16` at `G = 1025/1048576`).

**Unsoundness for `G < 1/1024`.** With `C0 >= 1`, choose `L` large with
`L >= 10^10`, `L(1/1024 - G) >= 1`, `L^2 >= 45000 C0/G`; `u = ceil(sqrt L)`,
`K = ceil(G L)`. Then `K <= G L + 1 <= L/1024` (using `L(1/1024 - G) >= 1`),
so `L >= 1024 K`, and B-L-FAIL (audited, item 2 of the border review)
applies: `n1 = K L^2 u >= G L^3 u >= C0 N*(L,L,2^-u)` and the wrong pair is
accepted with probability `>= 997/1000`. My Block C checks `K <= L/1024`
and `L >= 1024 K` on displayed values. Correct for every `G < 1/1024` and
every `C0`.

**Repair R-LAG-2 (the boundary).** At `G = 1/1024` the same refutation
runs along the subsequence `1024 | L`: there `K = ceil(G L) = L/1024`, so
`L = 1024 K` with equality, `Bcap = L/16`, and B-L-FAIL's hypotheses hold;
the remaining regime inequality `n1 >= C0 * 15000 L (u + ln L)` is
`L^2 >= 15000 C0 (1 + ln L/u)`, satisfied for large `L` (my Block C checks
it at `L = 10^10, 10^14` rounded to multiples of 1024, for `C0 in {1,
10^12}`). So the family is unsound also at `G = 1/1024` (for infinitely
many `L`), and `(P-sound)` in this family requires `G > 1/1024`. The
packet's theorem statement (only `G < 1/1024`) is true but understated,
and its remark "the precise boundary at which the certificate could start
to be sound" must be read with R-LAG-2: applied to the note and to
Corollary B-L-CQ's statement and proof (`G >= 1/1024` becomes `G >
1/1024`; the displayed bound is unchanged since it only uses
`G >= 1/1024`). No soundness is proved for `1/1024 < G < 10^8`; MARK**
(`G = 10^8`, audited) is the proved sound point. This does not affect the
`c_q` conclusion.

**Corollary B-L-CQ.** For `G > 1/1024`, `(P-complete)` at `N_q` needs the
gate to hold whenever the branch runs, so `N_q >= G L^3 u >= L^3 u/1024`,
while `N_q <= c_q N*(L,L,2^-u) <= c_q 15000 L (u + ln L)`. Hence
`c_q >= L^3 u / (1024 * 15000 L (u+lnL)) = L^2 / (1024*15000*(1+lnL/u))
>= L^2 / (1024*15000*(1+lnL/3))` (using `u >= 3`). My Block C recomputes
the bound with a certified `ln` upper bound (`ln L <= 2(isqrt L + 1)`):
it exceeds `10^12` at `L = 10^13` and grows without bound, so no fixed
`c_q` works. The scope is exactly the sparse `VERIFY_ext` family — the
packet says so ("It is an exact obstruction for the Bcap-scaled marker
certificate ... It does not obstruct a different test at `B = L`"), and I
found no general-lower-bound claim. Correct, with R-LAG-2.

**Repair R-LAG-1 (Sec. 3.3 constant).** The placement-averaged marker
variance at `h = L`, `f = 1/L` is `<= 441/L` (arc note (5.1): `(440 + 20 h
f^2)/L = 441/L`), so the standard error at `n` reads is
`<= sqrt(441/(L n))`, below `1/(32L)` once `n >= 441*1024 L = 451584 L`.
With `n >= c N* >= c * 10^-8 L (u + ln L)` this needs
`c (u + ln L) >= 451584 * 10^8 = 4.52*10^13`. The note prints
`4.5*10^5`, which is wrong by the factor `10^8` (my Block C checks
`441*1024 = 451584` and the threshold). The qualitative claim ("for a
fixed constant `c` large enough") survives — `4.52*10^13` is still a fixed
constant — so this is a numeric repair, not a logical gap. Applied.

The remaining Sec. 3.3 items are correct as method statements: the
single-placement second moment is `E[xi^2] = (1/h) sum_s prod_i e2(a_i, s)`,
which is `Omega(1)` when a positive density of starts have exactly one
mismatch (a pattern with a repeated letter), so the standard error is
`Omega(1/sqrt n)`; placement-averaged extensions cost `O(L^2)` per read
(`4L` coordinates, each `O(L)`), i.e. `O(nL^2)`. Labelled method
obstructions, correctly.

## 4. Item 3: imported coverage, quoted exactly

### 4.1 ANCHOR on `SING cap H^(16)`

Audited source: [x10-anchor-506.md](x10-anchor-506.md) Theorem A
(as repaired; audit [x10-anchor-audit-506.md](x10-anchor-audit-506.md)
Section 9):

> *At the slice `B = L`, with `N_q = 4L(u+2)` (`u >= 3`), so
> `N_q <= c_q N*` with `c_q = 6 x 10^8` by (I-YARD), `ANCHOR` is
> `(P-complete)` on `H_SING16` for `L >= 17`: for every `S in H_SING16`
> with `L >= 17` and `n >= N_q` it returns a verified rotation of `S` with
> probability at least `1 - 2^-u`, in worst-case `O(nL)` word-RAM work.*

and Theorem A':

> *At `B = L`, for every `L >= 16`, every `S in H^(16)` (not necessarily
> `SING`) and every `n >= C_0 N*(L,L,2^-u)` with an absolute `C_0`,
> `ANCHOR` returns a verified `g` that is not a rotation of `S` with
> probability at most `2^-u`.*

Constants: `4(u+2) <= 6(u + ln L)` for `u >= 3`, `L >= 2` (since
`ln L >= 1/2` and `4u+8 <= 6u+3` iff `u >= 5/2`... checked exactly in my
Block D for the displayed cases: `4(u+2) = 4u+8 <= 6u+3 = 6(u+1/2)` iff
`2u >= 5`, true for `u >= 3`), so `N_q = 4L(u+2) <= 6*10^8 * 10^-8 *
L(u+lnL) <= 6*10^8 N*` by (I-YARD) = (I-X5) item 4. The packet's
`6*10^8 N*` matches.

**Repair R-LAG-4.** The packet's Sec. 3.3 bullet omits the `L >= 17`
range (and the audit's nonemptiness bound: `SING cap H^(16)` contains a
primitive word iff `2 <= L <= 3^16+16`, audit Claim 1.1). The class is a
named subpart either way; the range is now stated in the note. The
packet's verdict-table row 5 and Sec. 3.3 statement "slice `(P-sound)` on
`H^(16)`" matches Theorem A' exactly (including that `(P-sound)` is *not*
proved on all of `H_10`).

### 4.2 Tag-12 `R1mult` branch on `H_R1`

Audited source: [x10-decoder-506.md](x10-decoder-506.md) Theorems R12-C/R12-S
(audit [x10-decoder-audit-506.md](x10-decoder-audit-506.md), PASS overall
with repairs R-1--R-4):

> *`out12` satisfies `(P-complete)` on `H_R1` with
> `N_R1(B,L,u) = T_R1(u,L) <= 3x10^12 N*(B,L,2^-u)` for all `B>=L`.*

> *`out12` is slice-sound with `C0 = 3x10^12` on `B=L`.*

Constants: `T_R1 <= 28000 L(u+lnL)` (Lemma T(iv) of the audited note) and
`N* >= 10^-8 L(u+lnL)` give `28000 * 10^8 = 2.8*10^12 <= 3*10^12` (my
Block D checks). The packet's `3*10^12` matches both constants.

**Repair R-LAG-3.** The packet called the branch "promise-certified on
`H_R1` with `c_R1 = C_0 = 3*10^12`". In the sense of Definition P/V
(packet Sec. 1), promise-certification requires `(P-sound)` for every
`B >= L` at `n >= C_0 N*(B,L)`. What R12-S proves is the *slice*
`(P-sound)` at `B = L` only; the audited note itself refutes ungated full
`(P-sound)` for this branch shape (its Section 5) and proves full
promise-certification only conditionally (Theorem F12, composite with a
guard `Psi_U` whose audited status has since changed). The unconditional
import is therefore: `(P-complete)` for every `B >= L` at
`c_R1 = 3*10^12`, plus slice `(P-sound)` at `C_0 = 3*10^12`. At `B = L` —
the sector the packet discusses — the two clauses together are exactly
what the slice needs, so no downstream conclusion changes. Applied to
the note (verdict row 5 and Sec. 3.3) and to the gap-map O3-lag paragraph.

### 4.3 The `k`-mer decoder

Audited source: [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
Theorem A (audit PASS A1--A5):

> *Put `k=min(9,L)` and `n=ceil(14000 L (t+ln L))`. There is a
> deterministic estimator, given only `L, delta` and the reads (never `B`
> or `G`), that runs in worst-case `O(nL)` word-RAM time ... recovers
> every exact cyclic `k`-mer count `D_c(S)`. If the multiset `{D_c}` has
> a unique realization up to rotation ... the same estimator outputs a
> representative of `[S]`.*

Constant: `14000 * 10^8 = 1.4*10^12` against `N* >= 10^-8 L(t+lnL)` (my
Block D checks). The packet's `c_10 = 1.4*10^12`, "but it supplies no
fixed `VERIFY_u` certificate at that scale", matches exactly: Theorem A
is `h`-correctness on `k`-mer-rigid truths (all truths for `L <= 9`), not
a promise-certified branch. Correct as imported.

### 4.4 The non-coverage sentence

"None of these home classes contains the whole anchored-unbordered
feasible-span part ... and their intersections with it are not decided
here." Correct: `H_R1`, `H_SING16` and `k`-mer rigidity are defined by
other properties, and no inclusion either way is proved in any audited
source. The remainder is O4's, left OPEN. (For the record: the
anchored-unbordered feasible-span part at `h = L` is a part of `H_10`;
whether it meets these classes is undecided anywhere I could find.)

## 5. Item 4: LAG-TILE, LAG-FIBRE and the search

**Lemma LAG-TILE.** Assume (a), (b) exactly and `h = c m`, `c >= 2`; if
every gap between consecutive `P`-occurrence starts of `S` equals `m`, then
`S = gh^c`, non-primitive. Proof: the `c` arcs of length `m` at distance
`m` tile the circle of length `c m`, each spelling `gh`; the remaining
letters are exactly the tiled contexts. Correct (the contexts-spell-`g`
step is the standard (a)+(b) integrality deduction used in ARC-UNB). My
Block E checks the tiling instance `g = AAAC`, `P = AC`, `S = g^2`: all
gaps `= m`, `S` non-primitive. Hence a counterexample has a gap `!= m`.

**Lemma LAG-FIBRE.** Assume (a), (b) exactly, `h = c m`, and
`spectrum(S) = c * spectrum(g)`. Then `g^c` is an all-words rival with the
same `L`-window multiset as `S` (each window of `g^c` is a window of `g`
with multiplicity `c`, since `m >= L`); singleton fibre makes `g^c` a
rotation of `S`, contradicting primitivity for `c >= 2`. Hence a
counterexample has `spectrum(S) != c spectrum(g)`. Correct. My Block E
checks the primitive-only pair at `L = 400, 401`: `g = A C A^{L-1}`,
`S = A C A^{L-1} C A^L`, `spectrum(S) = 2 spectrum(g)`, both primitive,
`g^2` non-primitive with the identical spectrum — exactly why that pair is
excluded under the operative convention. Lag-0 proportionality
(`multiset(S) = c multiset(g)`) is immediate and also checked.

**The search.** Statement (packet Sec. 4.3): exhaustive binary enumeration,
`g` over circular binary words of length `m in [L, 6L/5]`, `P` over
count-1 patterns with `r <= 3` and span `<= 19L/20`, `S` over words up to
rotation with `h in {2m, 3m, ...}`, `h <= 2L+4`, singleton all-words
`L`-fibre; exact (a), (b) and lag proportionality for all `s < L` checked;
**no counterexample for `L = 3..7`**. I recomputed this independently
(my Block E `search`, written from scratch with necklaces as rotation
classes): for each `L = 3..7`, each `m`, each `h = c m <= 2L+4`, the
singleton-fibre primitive binary `S` are enumerated by grouping all
necklaces by their `L`-spectrum multiset, letter counts are matched
(`count_S = c count_g` is forced by lag 0, used only as a filter), and
(a), (b), all lags are checked exactly. Result: no counterexample
(1,166,632 candidate triples at the prototype stage; the shipped audit
verifier asserts the same). The enumeration in the packet's verifier
(Block G) covers the same range: I checked its range logic against the
statement (`m in [L, floor((6L-1)/5)]`, `h in range(2m, 2L+5, m)`,
span `(19L)//20`, `r <= 3`, fibre classes by spectrum key with
`len == 1` and primitivity) — it is complete for the stated range, modulo
the same standard identification of a circular word with its lexicographic
rotation minimum. An extended range I added (`L <= 5`, `h <= 3L`) is also
empty; that is extra finite evidence, not part of the packet's claim. The
packet correctly labels all of this finite evidence and leaves the lemma
OPEN; the exploratory `L = 8` run is correctly not counted.

## 6. Repairs

| # | Location | Repair |
|---|---|---|
| R-LAG-1 | [x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 3.3, placement-averaged marker bullet | Threshold `c(u + ln L) >= 4.5*10^5` corrected to `>= 4.52*10^13` (`n >= 451584 L` and `n >= c*10^-8 L(u+lnL)`). Qualitative conclusion unchanged. |
| R-LAG-2 | [x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 3.1 remark after Theorem B-L-GATE; Sec. 3.2 statement and proof; verdict row 4 | Boundary clarified: `G = 1/1024` is also refuted along `1024 \| L` (equality `L = 1024 K`); soundness of the family needs `G > 1/1024`. `c_q` bound unchanged. |
| R-LAG-3 | [x10-o3-lag-506.md](x10-o3-lag-506.md) verdict row 5 and Sec. 3.3 `H_R1` bullet; [m2-gap-map-506.md](m2-gap-map-506.md) O3-lag paragraph | "Promise-certified on `H_R1`" corrected to the audited unconditional statement: `(P-complete)` for every `B >= L` at `c_R1 = 3*10^12` plus slice `(P-sound)` at `C_0 = 3*10^12`; full promise-certification needs the conditional guard composite F12. |
| R-LAG-4 | [x10-o3-lag-506.md](x10-o3-lag-506.md) Sec. 3.3 `H_SING16` bullet | `L >= 17` range stated; `H_SING16` empty for `L > 3^16+16` (audit Claim 1.1). |

The O3 gap-map entry (E16) gains a dated audit paragraph with the
`AUDIT-STATUS` quote of Section 0 above; E16's `AUDIT` pointer is updated
to this review following the house precedent (newest audit).

## 7. Independent verifier

`python3 docs/research/verify_506_x10_o3_lag_audit.py` -- 20,830 checks,
about 100 s, one process. It does not import or run the packet's verifier.
Blocks:

- **A.** Channel `K`, `M = K^{-1}` (both orders), exact `e2` values
  `3307/3136` and `59/3136`, cross values `-57/3136`, `-1/3136`, the power
  bounds, and `v0 < 1/150000`.
- **B.** Item 1: B-L-EXACT exhaustive binary `L = 3..6` (all `S, g`, every
  count-1 `P`, `r <= 3`); the tolerance-`1/L` sharpness witness; B-L-LEN's
  exact threshold at the explicit `L0(c)` for `c in {1, 10, 10^6, 10^12}`
  by squaring.
- **C.** Item 2: the cap equivalence `Bcap <= L/16 iff G <= 1/1024`; the
  exact integer cap at and just above the boundary (fourth root by
  `isqrt`); `K <= L/1024` and `L >= 1024 K`; the boundary refutation
  regime at `1024 \| L`; the `c_q` lower bound with a certified `ln`
  upper bound and its growth past `10^12`; the `4.52*10^13` threshold.
- **D.** Item 3 constants: ANCHOR `4L(u+2) <= 6*10^8 N*`, R12
  `28000 * 10^8 = 2.8*10^12 <= 3*10^12`, `k`-mer `14000 * 10^8 =
  1.4*10^12`, MARK** `c_q = 1.05*10^15` and the `G = 10^8` coefficients,
  `15000 * 52500 = 787500000`.
- **E.** Item 5: LAG-FIBRE on the two-`C` pair at `L = 400, 401`
  (spectrum proportionality, primitivity, the `g^2` rival, lag-0);
  LAG-TILE on the small tiling instance; the exhaustive binary search
  `L = 3..7` (stated range) and the extended range `L <= 5`, `h <= 3L`.

## 8. Item 5: scope

- O3 stays OPEN in the note, in its ledger, and in the gap-map E16 entry;
  nothing is upgraded, and milestone 2 is not claimed.
- The Sec. 3.3 work/variance items are labelled method obstructions
  ("not an impossibility proof"); the gate results refute a certificate
  family at `B = L`, not a lower bound on `N*` or on work, and the note
  says so explicitly in Sec. 3.2 ("What this says and does not say") and
  Sec. 0.
- The `h = L` slice is assigned to O4 (Sec. 3.3, ledger); O3 proper
  (`R1reg`) is untouched. The all-words lag lemma is OPEN with the two
  reductions proved and finite evidence labelled as such.
- The packet's status line ("unaudited") is now superseded by this audit;
  no other scope statement needed repair.

## 9. Ledger

**Question.** Audit packet #506/O3 (gap-map leaf O3, hard repeat band):
(1) are Lemma B-L-EXACT and Lemma B-L-LEN correctly stated and proved;
(2) is Theorem B-L-GATE's `1/1024` threshold exact (counterexample at every
`G < 1/1024`, soundness side) and Corollary B-L-CQ's `c_q` bound correct and
scoped to the sparse `VERIFY_ext` family; (3) do the imported coverage
statements (ANCHOR `6*10^8 N*` on `SING cap H^(16)`, `H_R1` at `3*10^12`,
`k`-mer decoder at `1.4*10^12 N*`) match the audited sources exactly;
(4) are LAG-TILE, LAG-FIBRE proved and the binary search `L <= 7` complete
for its stated range; (5) is the scope honest (O3 OPEN, method obstructions
labelled, nothing upgraded)? Exactly `eps = 1/20`; imported audited
MARKext Theorem 5.1, MARK*, MARK**, B-L-FAIL, `X5` items 1-4.

**Result.** Item 1 PASS: B-L-EXACT (integrality at tolerance `1/(16L)`, no
border/fibre/lag hypothesis) and B-L-LEN (explicit `L0(c)`, threshold by
squaring) are correct and recomputed. Item 2 PASS with repairs R-LAG-1,
R-LAG-2: B-L-GATE is exact for `G < 1/1024`; the boundary `G = 1/1024` is
also refuted along `1024 | L`, so the family needs `G > 1/1024`; the `c_q`
bound recomputes and is scoped to the family; the Sec. 3.3 threshold is
`4.52*10^13`, not `4.5*10^5`. Item 3 PASS with repairs R-LAG-3, R-LAG-4:
constants recompute from the audited sources; ANCHOR needs `L >= 17`
(class empty above `3^16+16`); tag-12 is `(P-complete)` plus slice
`(P-sound)`, not unconditional promise-certification; the `k`-mer decoder
has no certificate at its scale, as stated. Item 4 PASS: LAG-TILE and
LAG-FIBRE proved; the search recomputed independently over its full stated
range with no counterexample (extended range also empty); finite evidence
only. Item 5 PASS: **O3 stays OPEN; nothing upgraded.**

**Epistemic class.** Independent audit with exact finite computation; proofs
in this review (the B-L-EXACT/B-L-LEN re-derivations, the boundary
refutation, the constant recomputations) are labelled proved where they are
arguments; the note's universal statements are accepted only after
re-derivation; finite checks are evidence for the displayed instances.

**Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition P/V;
imported audited Theorem 5.1 (`MARKext`), Theorem MARK* (with R-ARC-1),
Theorem MARK** (with R-B1), Theorem B-L-FAIL (with R-B2), `X5` items 1-4;
standard Bernstein and Berry-Esseen (constant `1`, independent centred
form) where the packet uses them.

**Evidence.** [x10-o3-lag-review-506.md](x10-o3-lag-review-506.md) and
[verify_506_x10_o3_lag_audit.py](verify_506_x10_o3_lag_audit.py)
(20,830 checks); the packet's [verify_506_x10_o3_lag.py](verify_506_x10_o3_lag.py)
(20,772 checks, rerun) and its imported notes.

**Failed approaches.** Reading the gate threshold as "`G >= 1/1024` is
sound": at `G = 1/1024` with `1024 | L` the B-L-FAIL hypotheses hold with
equality (`Bcap = L/16`), so the boundary is refuted too (R-LAG-2). Reading
the tag-12 import as unconditional promise-certification: only the slice
clause is unconditional (R-LAG-3). Trusting the printed `4.5*10^5`
threshold: the factor `10^8` from the `N*` lower bound was dropped
(R-LAG-1). Treating the primitive-only pair as an all-words lag
counterexample: `g^2` is an all-words rival with the same spectrum, so the
pair leaves `C_506` (LAG-FIBRE).

**Recommended next packet.** (i) The `h = L` decoder at `c N*` (O4/X10'):
either a new `O(nL)` decoder for all primitive length-`L` truths at the
sharp scale, or an exact obstruction for a wider named class. (ii) An
`O(nL)` implementation of the `1/L`-scale extension tests (correlation
sharing), or a proof that none exists in the word-RAM model. (iii)
All-words bordered lag lemma: prove `spectrum(S) = c spectrum(g)` from the
lag hypotheses, or exhibit a counterexample with singleton fibre.

**Branch and commit.** `research/506-s50-o3lagaudit-20261215`, based on
`origin/research/506-s50-o3lag-20261215` (`0c00f2a6`) with
`origin/optimal-noisy` merged first; this review, its verifier, the packet
repairs R-LAG-1--R-LAG-4 and the O3 gap-map audit paragraph are committed
on that branch (signed commits; `Co-authored-by` per AGENTS.md).

Overall for merge into `optimal-noisy`: **PASS with repairs**.
