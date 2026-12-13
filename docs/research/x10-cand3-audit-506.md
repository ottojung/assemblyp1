# Independent audit of the bounded-lag three-`C` candidate note (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, PASS with repairs overall** (verdicts per item in
Section 1; repairs in Section 2). Session 50, 2026-12-13, branch
`research/506-s50-cand3audit-20261213`, based on
`origin/research/506-s50-cand3-20261213` at `beed88f5`
(`origin/optimal-noisy` at `2b4a438a`). The audited note
[x10-cand3-506.md](x10-cand3-506.md) (with its verifier
[verify_506_x10_cand3.py](verify_506_x10_cand3.py)) was written by another
worker; **this auditor wrote none of it**. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion, no general lower bound.

Companion verifier of this audit:
[verify_506_x10_cand3_audit.py](verify_506_x10_cand3_audit.py) (standard
library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
randomness; no floating point in any decision; about twenty-two seconds).
Recorded output is in Section 6. It does not import or call the candidate's
verifier; the model sums use the law-first summation order and the
structural checks are stated over sampled ranges of the general parameters,
not over the candidate's spot instances.

The scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Definitions (`C_506`, `H_10`, `N*`, Definition P, Definition V) are from
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2, audited in [composition3-audit-506.md](composition3-audit-506.md). The
`Z` test, the `9`-mer front end and the repaired structural lemma are from
[x10-asym-decoder-506.md](x10-asym-decoder-506.md), audited in
[x10-asym-decoder-audit-506.md](x10-asym-decoder-audit-506.md) (PASS with
repairs F-1..F-11) on `origin/optimal-noisy`. The piece decomposition
`(I-PIECE)` and the classes `A_dag`, `SUPERLIN`, `RES`, `COVER_anchor`,
`H_R1`, `NP1-home` are from [x10-decoder-506.md](x10-decoder-506.md)
Section 2/6.2 and [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md)
Sections 2, 5.2.

**Base check.** `origin/optimal-noisy` is now `c2e048e4`, ahead of the note's
base `2b4a438a`; among the files this note imports, only
`composition3-promise-506.md` changed (one sentence in Section 4.5, outside
the imported Sections 1, 1.2, 3.2). `x10-asym-decoder-506.md` and its audit
are identical to the current `origin/optimal-noisy` versions. The note's two
commits (`e871c1dc` verifier, `beed88f5` note) carry valid Otto Jung
signatures.

## 1. Verdicts per item

| # | Item checked | Verdict |
|---|---|---|
| 1 | Every statement and proof (Lemmas 2.1, 2.2, 3.1, 3.2, 3.3, 4.1, 4.2, 4.3, Proposition 6.1, Theorems 5.1, 5.2, 8.1, Propositions 8.2, 8.3) | **PASS with repairs** (A-1, A-5; every mathematical claim stands) |
| 2 | `2000` bounded lags at `O(L)` each fit worst-case `O(nL)`; hidden constant feeds `C` correctly; lag work `O(L)` per read, not `O(L * lags)` | **PASS** (Section 4) |
| 3 | Peak separation and tail bounds with rigorous constants, including the noise-created-`C` background | **PASS with repairs** (A-2: the verifier checks `u+9` while the proof states `u+8`; the stated form is true and verified in the audit verifier) |
| 4 | The `Z` test's hypotheses (`m >= 9`, at most three `C`'s, repaired Lemma 7.1) met for every candidate pair produced | **PASS** (Section 3.4; the `m >= 9` hypothesis belongs to the mirror family of the asym note, not to this branch) |
| 5 | Slice `(P-sound)` covers every length-`L` truth | **PASS** |
| 6 | Closed set and remainder exactly as stated | **PASS with repairs** (A-5 prose; the set statement of Section 7 is exact) |
| 7 | Literal word notation | **PASS** (no use of a literal `A^{L-3}C^3` as a gap-`>= 9` word; `D_3(L)` is a multiset with `L-27 >= 4973` copies of `A^9`) |
| 8 | Status lines overstate? | **PASS** (A-6 is a notation slip only; the header, Section 0 and the ledger correctly say Goal B + C, Goal A not achieved, no lower bound, no milestone completion) |
| 9 | Finite verifier correctness | **PASS with repairs** (A-1: one wrong hard-coded count; all 59 checks rerun clean in 6.1 s) |
| 10 | Imports used only at audited scopes | **PASS** (`(I-C3)` is used only for the `SUPERLIN` step and is labelled a reading) |

Specific constants named in the packet:

| Claim | Verdict |
|---|---|
| Peak failure `<= 2^{-(u+2)}` at `n >= 10^5 L(u+ln L)` | **PASS** exact |
| `N_bnd = 10^5 L(u+ln L) <= 10^13 N*` | **PASS** exact (`10^13 * 10^-8 = 10^5`) |
| `C = 10^13`, `C_0 = 10^13` | **PASS** |
| Slice `(P-sound)` at `B = L` for every `S in C_506`, `|S| = L` | **PASS** |
| `2000` lags at `O(nL)` | **PASS** (constant `2000`, independent of `L`, `n`) |

## 2. Findings and exact repairs

### A-1 (wrong pair count `491505`)

`verify_506_x10_cand3.py` line 256 and the note (line 821 and the recorded
output, line 885) say "all `491505` pairs `9 <= a < b <= 1000`". The loop
executes

```
sum_{a=9}^{999} (1000 - a) = 991 * 992 / 2 = 491536
```

iterations. Audit verifier [E] recomputes the count explicitly. This is a
hard-coded message, not a checked property: the checked ordering and peak
claims hold on all 491536 pairs.

**Repair.** Replace `491505` by `491536` in the three places.

### A-2 (verifier checks the lag-union exponent at `u+9`, the proof states `u+8`)

Lemma 3.3's proof needs

```
(120000/47)(u+8) >= (u+2) ln 2 + ln 4000        (u >= 3),
```

from `n/L >= 10^5(u+ln L)` and `ln L > 8`. The verifier (line 118-121) checks
the stronger `(120000/47)(u+9) >= (7/10)(u+2) + 9`. The stronger statement
does hold and implies the needed one, so there is no gap, but it does not
check the inequality the proof actually states.

**Repair.** Check the `u+8` form (audit verifier [B] checks it: the exact
margin at `u = 3` is `2638825/94` and the slope `120000/47 - 7/10 > 0`), or
state `ln L > 9` where `L >= 18000` - not available at `L = 5000`, so the
first repair is the correct one.

### A-3 (`check_bnd` is `O(L)`, not `O(nL)`, at `n = 0`)

Lemma 4.2 and Theorem 5.2 say `check_bnd` is worst-case `O(nL)` "on every
input". At `n = 0` the verifier still scans `g`, the payload and the spectrum
of `g`, i.e. `O(L)` work. The scope's convention is `O(nL + L)` including
empty inputs, so the claim is fine under that convention but not literally
`O(nL)` at `n = 0`.

**Repair.** Say "`O(nL)` for `n >= 1`, `O(L)` at `n = 0`", matching Lemma 4.1's
wording and the scope lock.

### A-4 (`ln L` gate: refinement termination is not bounded)

Branch step 1 evaluates `n < 10^5 L u + ceil(10^5 L ln L)` from certified
rational bounds for `ln L` "refined until the ceiling is determined", and
Lemma 4.1 claims `O(log L)` bit operations for this. Irrationality of `ln L`
gives termination only; no uniform bound on the number of refinement steps
is proved, and `10^5 L ln L` can be close to an integer a priori.

**Repair (one of).** (i) Use a fixed precision: with a certified upper bound
`ln_hi L` at absolute error `2^-k`, `k = 2 log2 L + 40`, the gate
`n >= 10^5 L u + ceil(10^5 L ln_hi L)` is `O(1)` terms and differs from the
exact one by at most `1`; then `N_bnd + 1 <= 2 * 10^13 N*` (still an absolute
constant `2 * 10^13`), so both theorems keep an absolute constant.
(ii) Prove a refinement bound. This is inherited from the audited F-9 repair
of the asym note, which specified the same exact comparison; it is a
specification gap, not an error in a mathematical claim.

### A-5 (Section 7 prose: "tested bounded range" is `1..2000`, the accept set is `b <= 1000`)

Section 7: "the bounded-lag generator determines the gap multiset only when
two gaps lie in the tested bounded range and are distinct". This is not exact.
The branch tests lags `1..2000` and then caps `b <= 1000`. Example:
`L = 5000`, gaps `(9, 1500, 3491)`: the peaks are `{9, 1500, 1509}`, which do
determine the gap multiset, but the branch abstains because `1500 > 1000`. The
exact characterisation of the branch's acceptance is `9 <= a < b <= 1000`
(with `c = L-a-b`), which audit verifier [G] checks on 653200 (resp. 653301)
gap triples at `L = 5000` (resp. `5001`), and which is exactly the `H_bnd`
condition.

**Repair.** Replace the sentence by "the branch accepts exactly when the two
smallest gaps satisfy `9 <= a < b <= 1000` (so `c > 2000` automatically); the
peak step determines the multiset on a larger set, but the branch's cap is
what defines the remainder."

### A-6 (Section 0 M1 display uses `n`, the theorem uses `n0`)

Section 0 line 112: "`3 n L (19/20)^2 (59/60)^{m-1}`"; Theorem 8.1 (line 640)
has `3 n0 L ...` with `n0 = ceil(10^5 L(3 + ln L))`. At `u = 3` the sample size
is `n0`.

**Repair.** Write `n0` in Section 0.

## 3. Independent re-derivation of the load-bearing claims

### 3.1 The lag mean and variance (Lemma 3.1)

With a uniform start, for one read,
`E[P_d] = sum_x (1/L) sum_r K(S_{r+x},C) K(S_{r+x+d},C)`. Expanding
`K(a,C) = y0 + d0 1_{a=C}` gives
`E[P_d] = L y0^2 + 2|C_S| y0 d0 + d0^2 N_pair(d)`, i.e. `bg_d + d0^2 N_pair(d)`
when `|C_S| = 3`, with `bg_d = L/3600 + 7/75`.

For the second moment, `E[P_d^2] = sum_{x,z} Pr(4 points C)` over the four-slot
multiset `{x, x+d, z, z+d}`. Expanding the `4` slots, for each nonempty subset
`T` of slots the intersection over the offsets in `T` is contained in one
shifted `C`-set, so
`sum_r prod_{i in U} K(S_{r+i},C) <= L y0^4 + 3((y0+d0)^4 - y0^4)` using only
`|C_S| <= 3`. Hence `E[P_d^2] <= L^2 y0^4 + 3(x0^4-y0^4)L`, and
`Var(P_d) <= E[P_d^2] - L^2 y0^4` because `E[P_d] >= L y0^2`; the constant is
`3(x0^4-y0^4) = 2639/1080 <= 3`. Audit verifier [C] recomputes the moments
from the read law `q(y) = W(y)/(L 60^L)` for `L = 6` words with
`|C_S| = 0,1,2,3` and `L = 7` words with `|C_S| = 0,1,2,3`; the `|C_S| <= 3`
scope of the variance and the `|C_S| = 3` scope of the mean are both
confirmed (for other counts the one-factor term is `2|C_S| y0 d0`, so the
displayed mean formula is only used at `|C_S| = 3`).

Bernstein with `Var <= 3L`, bound `L` and deviation `2/5` gives
`(4/25)/(2(3+2/15)) = 6/235` per `n/L`; [A] recomputes the fraction.

### 3.2 The peak union bound (Lemma 3.3)

`Pk = {d in [1,2000] : Pbar_d >= bg_d + 2/5}`. On
`{|Pbar_d - E| < 2/5 for all d}`: if `N_pair(d) >= 1` then
`Pbar_d > bg_d + 196/225 - 2/5 = bg_d + 106/225 > bg_d + 2/5`; if
`N_pair(d) = 0` then `Pbar_d < bg_d + 2/5`. So `Pk = D(S) cap [1,2000]`,
which Lemma 2.1 identifies with `{a,b,a+b}`. The union bound is
`2*2000*exp(-(120000/47)(u+ln L)) <= 4000 exp(-(120000/47)(u+8))` and
`4000 exp(-(u+2)ln2 - ln4000) = 2^{-(u+2)}` needs
`(120000/47)(u+8) >= (u+2)ln2 + ln4000`, true by [B]. The exact integer form
`3600 total_d >= n(L+1776)` is `Pbar_d >= (L+1776)/3600 = bg_d + 2/5` ([A]).

### 3.3 The `Z` test (Lemma 4.3, Theorems 5.1 and 5.2)

For gaps `(g1,g2,g3)`, `P(g) = N(g1) + N(g2) + N(g1+g2) = N(g1)+N(g2)+N(g3)`
using `N(-d) = N(d)`, so `P(g) = P(g')` for the two cyclic orders; hence
`E[F_g - F_{g'}] = d0^3(N_3(g) - N_3(g'))`. For distinct gaps and
`|C_S| = 3`, an anchor is a translate of the 3-set `C_S`, and two anchors
would give a translation symmetry of `C_S` of order `3` (an orbit size
argument: orbit sizes equal the order, `3 = k * ord`, `ord != 2`), forcing
equal gaps; so `N_3(g) <= 1` and `N_3(g) = 1` iff `g` is a rotation of `S`.
Audit verifier [D] checks all this at `L = 30, 60` (including the general
truth-vs-candidate form, not only `S = g`): `P(g) = P(g')`, `N(-d) = N(d)`,
`N_3 <= 1`, anchoring iff rotation, `E[Z] = d0^3` on the rotation and
`E[Z] <= 0` off it.

With `E[Z] = +-d0^3` and `(I-ZC)` at `3/10`, `Pr[Zbar >= 1/2]` is at most
`2 exp(-(200/89)(u+ln L)) <= 2^{-(u+2)}` ([B] checks `(200/89)(u+8) >=
(u+3)ln2`), and `d0^3 - 3/10 = 3463/6750 > 1/2` ([A]).

### 3.4 The slice `(P-sound)` case split and the `Z` hypotheses

Theorem 5.2 is the `B = L` slice of Definition P: `|S| <= B` and `|S| >= L`
give `|S| = L`. On the front-end good event `G`: `D(S) = Dhat = D(g)`
(verifier steps 2-3), and `g` has three `C`'s with gaps `a < b <= 1000 < c`
(verifier caps), so the repaired Lemma 7.1 `(I-SPEC)` forces `S` to have
exactly three `C`'s and all gaps `>= 9`. If `S` does not, the event "`G` and a
verified wrong output" is empty and only `Pr[G^c]` is paid. With three `C`'s,
the anchoring gives `N_3(g) = 0` for a non-rotation, hence `E[Z] <= 0`, and
`Zbar >= 1/2` forces a `1/2 >= 3/10` deviation; `(I-ZC)` applies (`L >= 5000`,
`g` and `g'` have distinct positive offsets). Total
`2^{-(u+2)} + 2^{-(u+2)} = 2^{-(u+1)} <= 2^-u`.

**The `m >= 9` hypothesis.** It is not a hypothesis of the `Z` test; it is the
isolation threshold of the mirror family in the asym note. The analogous
condition here is "all gaps `>= 9`", and it is met for every candidate pair
the branch produces: step 3 accepts only `9 <= a < b <= 1000`, so
`c > 2000`; and in the soundness direction it is met for the accepted `g` by
the verifier caps. The repaired Lemma 7.1 is applied only to an accepted `g`
(three `C`'s, all gaps `>= 9`). This is the item the packet asks about, and it
passes.

### 3.5 Where the subfamily sits (Proposition 6.1)

`H_bnd` words are primitive (distinct gaps). `SUPERLIN` via `C3neq`
(count-3 non-equilateral) is under the reading `(I-C3)`, as labelled. For
`COVER_anchor = H_V u H_ACAG^bal u NP1-home`:

- `H_R1`/`H_V`: gaps `>= 9` give `A^8C` exactly three times, so the non-loop
  out-multiplicity at `A^8` is `3 > 1`; `R1mult` fails, and `H_V subseteq R1`
  for `L >= 100`.
- `H_ACAG^bal`: `G`-count `0 < ceil(L/8)`.
- `NP1-home`: one defect gives `D_p(S) <= 2` for some divisor period
  `p <= sqrt(L/lnL)`; but `D_p(S) = 6 - 2N_pair(p) >= 4` for every `p`,
  because the six directed distances are distinct (Lemma 2.1). No divisor
  enumeration is needed.
- `A_dag`: no unique `9`-mer, since every entry of `D_3(L)` is at least `3`
  for `L >= 5000`.

Audit verifier [F] checks, at several `H_bnd` instances including
`L = 10^6`, the spectrum `D_3(L)`, `D_p >= 4` for all `p`, `A^8C`
multiplicity `3` and the absence of a unique `9`-mer. This part is PASS.

### 3.6 The remainder (Section 7)

For `L >= 5000` and a three-`C` word, "not in `H_bnd`" means: `g1 <= 8`, or
`g1 = g2`, or `g2 > 1000` (sorted gaps) - exactly items 2-4 (item 1 is
`L < 5000`), and item 3's "equivalently, the second-smallest gap exceeds
`1000`" is right. In the `L >= 5000` range two equal gaps must be the two
smallest or involve the largest; the largest can only coincide with a small
gap if two gaps exceed `1000`, so item 3 also covers those cases. The
set statement is exact; only the prose sentence repaired in A-5 is not.

## 4. The `2000`-lag question: `O(nL)` and the constant `C`

For one lag `d`, `P_d` is computed in one pass over the reads: `O(L)` per read,
`O(nL)` for all reads. There are `2000 = 2B0` lags, `B0 = 1000` an absolute
constant, so the total is `2000 * O(nL) = O(nL)` with absolute constant
`2000 * kappa` for a small per-position constant `kappa`. The lag loop is
`2000` passes of one `O(nL)` pass; it is not `O(nL * L)` like the all-lags
histogram, and the per-lag work is `O(L)` per read.

The hidden constant does not enter the sample constant `C` incorrectly: the
only place the lag count enters the statistics is the union bound
`4000 exp(...)`, i.e. `ln 4000 < 9`, which is one of the terms in
`(120000/47)(u+8) >= (u+2)ln 2 + ln 4000`; that inequality holds with an
enormous margin ([B]) and is independent of the runtime constant `2000`.
`C = 10^13` comes from `N_bnd = 10^5 L(u+lnL)` and
`N* >= 10^-8 L(u+lnL)`, i.e. `10^13 = 10^5 / 10^-8` ([A], [J]), not from the
runtime. Even a much larger fixed lag budget would be absorbed.

## 5. Goal C obstructions

- **(M1).** The event "the candidate list contains the truth" implies
  "`supp(H)` meets `{m,2m,3m}`"; for each read, start and true gap the
  consecutive-pair probability is at most
  `(19/20)^2 (59/60)^{g-1}` (endpoint `C`-probability at most `19/20`;
  interior no-`C` probability at most `59/60`, with equality at a true `A`,
  and at a true `C` the no-`C` probability is `1/20 <= 59/60`). Union over
  `n0` reads, `L` starts, `3` gaps. Audit verifier [H] recomputes the exact
  bound and checks it is `< 1/8` at `L = 18000`, and that it decreases with
  `L`. Correct.
- **(M2).** `sum_r f_r(f_r-1)` increments; `f_r = L` on the all-`C` input;
  `E[f(f-1)] = sum_{x != z} Pr(C,C) >= L(L-1)/3600`. Correct, and correctly
  scoped as a statement about the enumeration implementation.
- **(M4).** "Exactly two observed `C`'s" implies at most two false `C`'s, and
  the false-`C` count is `Bin(L-3, 1/60)` given the start; the tail bound and
  the union over `n0` reads give the display. Correct.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_cand3_audit.py` (standard library and
`fractions.Fraction` only; exact arithmetic; no randomness; no floating
point; about twenty-two seconds). Blocks: [A] channel algebra and every
constant; [B] certified `e`/`ln` brackets and the exponent conversions in the
forms the proofs state; [C] the lag mean, second moment and variance from the
read law for `|C_S| = 0,1,2,3`; [D] `P(g) = P(g')`, anchoring and the `E[Z]`
sign rule for general truths and candidates; [E] Lemma 2.1 over all pairs at
`L = 5000` and sampled larger `L`, including the pair count; [F] the spectrum
`D_3(L)`, `D_p >= 4`, `A^8C` multiplicity, the gap-8 threshold and the
repaired Lemma 7.1 for `L = 27..33`; [G] the exact accept set of branch step 3
over 1.3 million gap triples; [H] the M1/M4/M2 obstruction arithmetic; [I] the
integer gate; [J] the ledger constants.

Recorded output 2026-12-13:

```
[ok] [A] K rows sum to 1, K symmetric, K M = I (M = 59/56 diag, -1/56 off)
[ok] [A] d0 = x0 - y0 = 14/15
[ok] [A] 3(x0^4-y0^4) = 2639/1080 < 3 (lag variance constant)
[ok] [A] Bernstein coefficient for the lag average = 6/235
[ok] [A] (6/235) 10^5 = 120000/47
[ok] [A] 10^5/44500 = 200/89
[ok] [A] lag signal margin d0^2 - 2/5 = 106/225 > 0
[ok] [A] d0^3 = 2744/3375 > 7/10
[ok] [A] d0^3 - 3/10 = 3463/6750 > 1/2
[ok] [A] 10^13 * 10^-8 = 10^5
[ok] [A] 10^5(u+s) >= 14000(u+2+s) for u>=3, s>=0
[ok] [A] 3600 (bg_d + 2/5) = L + 1776 exactly
[ok] [A] 3 * 2^-(u+2) = (3/4) 2^-u <= 2^-u
[ok] [B] e^8 < 5000, hence ln L > 8 for L >= 5000
[ok] [B] e^9 > 6000, hence ln 4000 < 9
[ok] [B] e^12 > 18000, hence ln 18000 < 12
[ok] [B] 69/100 < ln 2 < 7/10 (atanh(1/3) bracket)
[ok] [B] ceil(10^5 L ln L) determined at L = 5000, 6000, 18000
[ok] [B] lag union: (120000/47)(u+8) >= (u+2)ln2 + ln4000 for u >= 3 (stated form)
[ok] [B] the candidate verifier's stronger u+9 form also holds
[ok] [B] Z test: (200/89)(u+8) >= (u+3)ln2 for u >= 3
[ok] [C] L=6 AAAAAA: |C_S|=0; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=6 CAAAAA: |C_S|=1; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=6 CCAAAA: |C_S|=2; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=6 CCCAAA: |C_S|=3; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=6 CACACA: |C_S|=3; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=7 AAAAAAA: |C_S|=0; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=7 CAAAAAA: |C_S|=1; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=7 CCAAAAA: |C_S|=2; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=7 CCCAAAA: |C_S|=3; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [C] L=7 CACAAAC: |C_S|=3; mean (when 3 C), E[P^2] and Var bounds for all d
[ok] [D] L=30: P(g)=P(g'), N(-d)=N(d); anchoring iff rotation and the E[Z] sign rule
[ok] [D] L=60: P(g)=P(g'), N(-d)=N(d); anchoring iff rotation and the E[Z] sign rule
[ok] [E] L=5000: 491536 pairs 9<=a<b<=1000 (the candidate says 491505)
[ok] [E] the same ordering and peak set at L = 5001, 7777, 12000 (sampled)
[ok] [F] H_bnd instances at L=5000,5001,10^6: spectrum D_3, D_p>=4 all p, A^8C x3, no unique 9-mer
[ok] [F] a gap of 8 leaves the D_3 closed form (threshold sharp)
[ok] [F] L=27..33: D(S)=D_3(L) iff all gaps >= 9 over every three-C word (repaired Lemma 7.1)
[ok] [G] L=5000: 653200 gap triples, step-3 accepts iff 9<=g1<g2<=1000 (H_bnd)
[ok] [G] L=5001: 653301 gap triples, step-3 accepts iff 9<=g1<g2<=1000 (H_bnd)
[ok] [H] M1 bound < 1/8 at L=18000, u=3 (exact)
[ok] [H] M1 bound decreases at L = 6000, 12000, 18000 (and is < 1/8 only at the last)
[ok] [H] M4 bound < 1/8 at L=6000, u=3 (exact)
[ok] [H] M4 bound decreases from L=6000 to L=12000
[ok] [H] M2: all-pairs increments on an all-C read = L(L-1), ratio L-1 unbounded
[ok] [I] n >= 10^5 L u + ceil(10^5 L ln L) iff n >= 10^5 L (u + ln L), ceilings certified
[ok] [J] H_bnd is nonempty for every L >= 5000 (a=9, b=10)
[ok] [J] N_bnd = 10^5 L(u+lnL) <= 10^13 N* from N* >= 10^-8 L(u+lnL)
OK: all x10-cand3 audit checks passed (48 checks)
```

The candidate's own verifier was rerun in a fresh process: 59 checks, all
passing, about 6 seconds; its recorded output matches except for the
`491505` message of A-1.

## 7. What remains open (not claimed by the note, not claimed here)

`H_bnd` is a proper subfamily of the three-`C` middle piece: the remainder
`L < 5000`, a gap `<= 8`, at least two gaps `> 1000`, or equal gaps is not
closed. Full `(P-sound)` at `B > L` is not proved. Goal A (an `O(nL)`
candidate generator for every three-`C` word of the piece) is not achieved,
and no lower bound is claimed. This audit does not promote any of this to a
milestone completion.

## Ledger

- **Question.** Independent audit of `x10-cand3-506.md` (#506 milestone 2,
  exactly `eps = 1/20`): every statement and proof; the `2000`-lag `O(nL)`
  accounting and the constant `C`; the peak separation and tail bounds; the
  `Z` test's hypotheses for every candidate pair; the slice `(P-sound)`
  coverage; the closed set and remainder; literal word notation; the status
  lines.
- **Result.** **PASS with repairs** overall. The two theorems stand:
  `(P-complete)` on `H_bnd` with `N_bnd = 10^5 L(u+lnL) <= 10^13 N*`, and
  slice `(P-sound)` at `B = L` with `C_0 = 10^13`, both in `O(nL)` for
  `n >= 1`. `H_bnd` is in the middle piece under the reading `(I-C3)`
  (unconditionally in `H_10 \ (COVER_anchor u A_dag u H_R1)`). Repairs:
  A-1 (pair count `491505` -> `491536`), A-2 (verifier checks `u+9` not the
  stated `u+8`), A-3 (`O(L)` at `n = 0`), A-4 (`ln L` refinement bound),
  A-5 (Section 7 prose), A-6 (`n` -> `n0`).
- **Epistemic class.** Independent analytical audit with exact finite
  verification. The audit verifier is finite evidence for the listed
  instances; the pair count is an exact sum, so its correction is general.
  The judgement that the lemmas and theorems are correct
  is an analytical audit, not a kernel check. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `B = L`
  slice for `(P-sound)`; primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented reads; `N*`, Definition P and V as in composition3;
  audited imports at their audited scopes; the reading `(I-C3)` where noted.
- **Evidence.** Re-derivations in Section 3; audit verifier output in
  Section 6 (48 exact checks, about 22 s); the candidate's verifier rerun
  (59 checks, about 6 s); the base and commit check of Section 0.
- **Failed approaches.** Searching for a genuine gap in the two theorems
  (none found: the mean/variance scopes, the union bound, the `Z` mean sign
  rule and the soundness case split all re-derive); treating the `(I-SPEC)`
  representation at `L = 27` as a counterexample (a zero-count entry `A^9: 0`
  is absent from a multiset; the statement holds, as the audit verifier
  checks at `L = 27..33`); trusting the hard-coded `491505`.
- **Recommended next packet.** The author applies A-1..A-6 on the candidate
  branch. Scientifically: equal bounded gaps (`a = b`) and one-bounded-gap
  words via a second-stage anchored lag search; a rigorous variance lower
  bound for block-aggregated pair statistics (or a refutation); full
  `(P-sound)` at `B > L` via a length guard; gaps `<= 8` from the exact
  `9`-mer spectrum.
- **Branch and commit.** Branch `research/506-s50-cand3audit-20261213`,
  based on `origin/research/506-s50-cand3-20261213` (`beed88f5`, itself on
  `origin/optimal-noisy` at `2b4a438a`). This note and
  `verify_506_x10_cand3_audit.py` are the only files added; no merge into
  `main`; no GitHub post.
