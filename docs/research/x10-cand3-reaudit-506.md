# Independent re-audit of the A-4 fixed-precision gate repair in the X10' three-`C` note (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent re-audit; overall PASS with one proof-detail repair
(O-3).** The mathematical content of repair A-4 is correct and uniform: the
fixed-precision `ln L` upper bound with `k = 2 bit_length(L) + 40` and
`k + 10` `atanh` terms has error `<= 2^-k` for every `L`, its ceiling slack
is at most one unit, and the doubled constant `c_bnd = C_0 = 2 * 10^13`
covers that unit in both theorems. The displayed error inference needs the
sharp tail constant `3/8` (or the corrected coefficient `2(e+1)`), which is
O-3 in Section 2.7; two further non-blocking observations (O-1, O-2) are
recorded there. None changes a theorem, a constant or a runtime claim. The
five bookkeeping repairs A-1, A-2, A-3, A-5, A-6 are applied as the audit
asked, and the one-line `composition3-promise-506.md` addition is accurate
in its slice sense (Section 4).

Session 50, 2026-12-13, branch `research/506-s50-cand3reaudit-20261213`,
based on `origin/research/506-s50-cand3fix-20261213` at `d6012932`. The
re-audited material is [x10-cand3-506.md](x10-cand3-506.md) and
[verify_506_x10_cand3.py](verify_506_x10_cand3.py) at `d6012932`. The audit
text is `x10-cand3-audit-506.md` at `aad74892` on
`origin/research/506-s50-cand3audit-20261213`; that commit is a sibling,
not an ancestor, of the repair branch, so the audit note was read with
`git show` rather than from the working tree. **I wrote none of the audited
note, the audit, or the repairs.** Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion, no general lower bound.

The scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length `L`-spectrum
fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; the estimator gets
neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`
and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including
preprocessing and output).

Companion verifier of this re-audit:
[verify_506_x10_cand3_reaudit.py](verify_506_x10_cand3_reaudit.py) (standard
library and `fractions.Fraction` only; exact integer/Fraction arithmetic;
no randomness; no floating point in any decision; about nine seconds). It
is independent of the note's verifier. Recorded output is in Section 5.

## 1. Verdicts per item

| Item | What was checked | Verdict |
|---|---|---|
| A-1 | pair count `491505 -> 491536` in the verifier, the note list and the recorded output | **PASS** |
| A-2 | the lag-union exponent is checked in the form the proof states (`u+8`), the stronger `u+9` form kept | **PASS** |
| A-3 | `check_bnd` is `O(nL)` for `n >= 1` and `O(L)` at `n = 0` (`O(nL+L)` overall) | **PASS** |
| A-4 | fixed precision `k = 2 bit_length(L)+40`, uniform error proof, gate slack, doubled constant, `O(nL)` time | **PASS with one proof-detail repair** (O-3; O-1, O-2 cosmetic) |
| A-5 | Section 7 prose replaced by the exact accept set `9 <= a < b <= 1000` | **PASS** |
| A-6 | Section 0 writes `n0`, matching Theorem 8.1 | **PASS** |
| composition | the one added `X10'` sentence in `composition3-promise-506.md`, and no other change | **PASS** (slice and reading qualifications in Section 4) |

## 2. Repair A-4 in full

### 2.1 The two versions

The audited note (at `aad74892`) evaluated the gate
`n < 10^5 L u + ceil(10^5 L ln L)` from certified rational bounds for
`ln L` "refined until the ceiling is determined". Irrationality of `ln L`
gives termination but no uniform bound on the number of refinement steps:
`10^5 L ln L` can a priori be arbitrarily close to an integer. The audit's
repair (i) was to use a fixed precision, at the cost of at most one unit in
the threshold and hence a doubled absolute sample constant.

The repaired note uses

```
k = 2 bit_length(L) + 40,     t = k + 10  atanh terms,
ln_hi L >= ln L,   0 <= ln_hi L - ln L <= 2^-k,
gate:  abstain if L < 5000 or n < 10^5 L u + ceil(10^5 L ln_hi L),
c_bnd = C_0 = 2 * 10^13.
```

The note states `k >= 2 log2 L + 40`; this holds because
`bit_length(L) > log2 L`, so the precision is at least the audit's
suggested `k = 2 log2 L + 40`.

### 2.2 The error proof (re-derived independently)

Write `L = 2^e r` with `e = floor(log2 L)` and `r in [1,2)`, and
`x = (r-1)/(r+1) in [0,1/3]`. Then

```
ln L = e ln 2 + ln r = 2e atanh(1/3) + 2 atanh(x).
```

For `0 <= x <= 1/3` and `t` terms, the `atanh` tail is

```
sum_{j>=t} x^{2j+1}/(2j+1)
  <= x^{2t+1}/((2t+1)(1-x^2))
  <= (1/3)^{2t+1} * (9/8)/(2t+1)
  <= (3/8) (1/3)^{2t} <= (1/3)^{2t}.
```

Hence, with the same `t` terms for `atanh(1/3)` and `atanh(x)`, the error of
`ln_hi L` is at most

```
2 (3/8)(1/3)^{2t} + 2e (3/8)(1/3)^{2t}
  = (3/4)(e+1)(1/3)^{2t} <= (e+2)(1/3)^{2t}.
```

The factor `3/8` matters. The note displays only the weaker tail
`(1/3)^{2t}`; with that weaker bound alone the sum would be
`(2e+2)(1/3)^{2t}`, which is not `<= (e+2)(1/3)^{2t}` for `e > 0`. The final
bound `2^-k` still follows either way, because `2(e+1) <= k <= 2^k`; this
is O-3, a proof-detail repair, not a change of the result.

Now `t = k + 10`, so `(1/3)^{2t} = 3^{-2k-20} <= 2^{-3k-30}` because
`9^{k+10} >= 8^{k+10}`. Also `e + 2 <= log2 L + 3 <= k`, `k <= 2^k`, and
`k >= -30`. Therefore

```
(e+2)(1/3)^{2t}
  <= (log2 L + 3) 2^{-3k-30}
  <= k 2^{-3k-30}
  <= 2^{-2k-30}
  <= 2^{-k}.
```

Every step is uniform in `L`: only `e` and `k` enter, and the three links are
`e+2 <= k`, `k <= 2^k`, `4^k < 9^{k+10}` (the last is `(4/9)^k < 9^10`).
My verifier checks the chain exactly for every `L in 5000..5100` and at
`L = 4^9, 10^6, 10^12, 2^100, 10^100`, and checks the links at
`e = 0, 1, 2, 10, 100, 1000, 5000`; the argument above is the general proof.

### 2.3 Uniformity in `L`, `B` and `delta`

- `L`: the error chain above has no `L`-specific step. `ln L` is computed
  from `L` alone, and `k` grows with `L`; the number of terms is
  `O(log L)`.
- `B >= L`: the algorithm never reads `B`. The only use of `B` is
  `N*(B,L,delta) >= N*(L,L,delta)` by monotonicity in `B` (imported
  `X5(1)`), which is used in Theorem 5.1's scale line.
- `0 < delta <= 1/8`: at the branch level `delta = 2^-u` with `u >= 3`, so
  `2^-u <= 1/8` exactly at `u = 3`. The general-`delta` rounding to an
  integer `u` is the composition's `X2'` job, not this branch's.

### 2.4 Gate separation

Let `x = 10^5 L (u + ln L)`. Since `10^5 L u` is an integer,

```
T_exact = 10^5 L u + ceil(10^5 L ln L) = ceil(x).
```

With `0 <= ln_hi L - ln L <= 2^-k` and `10^5 L 2^-k < 1`
(which holds since `2^k > 2^40 L^2 >= 10^5 L`),
the fixed-precision threshold is

```
T_fp = 10^5 L u + ceil(10^5 L ln_hi L),
T_exact <= T_fp <= T_exact + 1.
```

The theorems state `n >= N_A = x + 1`. For integer `n`,
`n >= x + 1` implies `n >= ceil(x) + 1 = T_exact + 1 >= T_fp`, so the gate
passes at the stated sample requirement. Equivalently the least integer
`n >= N_A` is `ceil(x)+1`, and `T_fp <= ceil(x)+1`. My verifier checks
`T_fp <= ceil(N_A)` exactly (with certified brackets) at
`L = 5000, 5001, 6000, 18000, 10^6` for `u = 3, 4, 7, 30`.

### 2.5 The doubled constant

`N_A = x + 1 <= 2x` for `x >= 1`, and

```
2x = 2 * 10^5 L(u+ln L) = 2 * 10^13 * 10^-8 L(u+ln L)
   <= 2 * 10^13 N*(B,L,2^-u)
```

by the imported lower bound `N* >= 10^-8 L(t+ln L)` (`X5(3)`, `t = u`).
The same bound gives `n >= 2 * 10^13 N* >= 2x >= x + 1` for the soundness
theorem, and `2x >= 14000 L(u+2+ln L)` (the front-end scale). The doubling
is exactly what pays `+1`: without it the statement `x <= 10^13 N*` is
what the audit accepted, and `x + 1` needs the factor `2`.

The union bounds are **not** changed by the gate slack. They bound failure
events at `n >= x`: the front end `2^{-(u+2)}`, the `2000`-lag peak union
`2^{-(u+2)}`, and the `Z` event `2^{-(u+2)}`. Their total in Theorem 5.1 is
`3 * 2^{-(u+2)} = (3/4) 2^-u <= 2^-u`, and in Theorem 5.2 it is
`2 * 2^{-(u+2)} = 2^{-(u+1)} <= 2^-u`. The one-unit slack changes only
whether the branch runs, never a probability inside a union bound. In the
composition, `C` contains `125 C_0`, so doubling `C_0` doubles that term;
`C` remains an absolute constant.

I checked that every occurrence of the constant in the note is the doubled
one (`c_bnd = C_0 = 2 * 10^13` in Sections 0, 5, 7 and the ledger), with no
remaining `10^13` in this branch's note or verifier.

### 2.6 Time

Step 1 computes `ln_hi L` with `t = O(log L)` series terms; steps 2-4 are
`O(nL)` (`(I-FE)`, `2000` lag scans, `O(L)` per read for `Z`). Hence
`O(nL)` for `n >= 1`, and at `n = 0` step 1 still does `O(poly(log L))`
work before abstaining, which is `O(L)` for `L >= 5000`; `check_bnd` is
likewise `O(L)` at `n = 0`. The `2000 = 2B0` lag count is an absolute
constant.

### 2.7 Observations

**O-3 (the error coefficient; the one proof-detail repair).** In Lemma 4.1
the inference to `(e+2)(1/3)^{2t}` uses only the loose tail
`(1/3)^{2t}`; with that bound the sum is `(2e+2)(1/3)^{2t}`. The claimed
`(e+2)` is valid with the sharp bound `(3/8)(1/3)^{2t}` (giving
`(3/4)(e+1)`), or one can keep `2(e+1)` and use `2(e+1) <= k <= 2^k`.
Either route gives `(e+2)(1/3)^{2t} <= 2^-k`, so the theorem is unchanged.
Suggested repair: write the sharp tail, or the corrected coefficient
`2(e+1)`.

**O-1 (a proof parenthetical).** Theorem 5.1's proof says the gate threshold
is "at most `N_bnd + 1`". Literally the bound proved is
`T_fp <= ceil(N_bnd) + 1`, which can exceed `N_bnd + 1` when `N_bnd` is not
an integer. The conclusion is unchanged because `n` is an integer:
`n >= N_bnd + 1` implies `n >= ceil(N_bnd) + 1`. Suggested wording:
"threshold at most `ceil(N_bnd) + 1`, and integer `n >= N_bnd + 1` gives
`n >= ceil(N_bnd) + 1`".

**O-2 (a bit-operation count).** Lemma 4.1 says step 1 is `O(log^2 L)` bit
operations. With exact rationals of `O(log L)` bits per term and
`O(log L)` terms, a schoolbook count is `O(log^3 L)`; a fixed-point
implementation with `O(log L)`-bit words likewise needs more than
`O(log L)` word operations unless multiplication is counted as a unit.
`O(log^3 L) <= L` for `L >= 5000`, so the `O(nL)`/`O(L)` conclusions are
unaffected. This is a count, not a correctness gap.

### 2.8 Verdict

**A-4: PASS with one proof-detail repair (O-3).** The repair's mathematical
claim is valid, uniform in `L`, and the doubled constant covers the
one-unit slack in both theorems. O-3 is a one-line sharpening of the
displayed error bound (the final `2^-k` is true either way); O-1 and O-2
are wording/counting details with no effect on any statement.

## 3. The bookkeeping repairs

- **A-1.** `491505` is replaced by `491536` in the note's list, the recorded
  output and the verifier, and the verifier now checks the exact sum
  `991 * 992 / 2 = 491536`. No `491505` remains.
- **A-2.** The verifier checks the stated `u+8` form with exact margin
  `2638825/94` at `u = 3` and positive slope, and keeps the stronger `u+9`
  form as a separate check. The note's proof uses `ln 2 < 7/10`,
  `ln 4000 < 9`, `ln L > 8`.
- **A-3.** Lemma 4.1, Lemma 4.2 and Theorem 5.2 now say `O(nL)` for
  `n >= 1` and `O(L)` at `n = 0`, i.e. `O(nL+L)` on every input, matching
  the scope lock. The verifier records the convention `nL+L = L` at `n = 0`
  and `nL+L <= 2nL` for `n >= 1`.
- **A-5.** Section 7 now states the exact accept set
  `9 <= a < b <= 1000` (with `c = L-a-b > 2000` automatic) instead of the
  inexact "two gaps in the tested bounded range" sentence. The verifier's
  [G] block checks the equivalence on sampled triples at `L = 5000, 5001`;
  my verifier checks all triples with gaps `<= 1200` at those `L`.
- **A-6.** Section 0's M1 display now uses `n0`, as Theorem 8.1 does. The
  verifier confirms `n0 = ceil(10^5 L(3+ln L)) = 23036628667` at
  `L = 18000` from an exact bracket.

## 4. The `composition3-promise-506.md` sentence

At `d6012932` exactly one line of
[composition3-promise-506.md](composition3-promise-506.md) changed
(`git show --stat`: one file, one insertion, one deletion). The added
sentence is:

> On the three-`C` part of the middle piece, the bounded-gap subfamily
> `H_bnd` is closed (audited with repairs), with the remainder as stated in
> [x10-cand3-506.md](x10-cand3-506.md).

**Accuracy.** The note proves `(P-complete)` on `H_bnd` for every `B >= |S|`
and slice `(P-sound)` at `B = L` with `C_0 = 2 * 10^13`, in `O(nL)`. That is
what "closed" means in the neighbouring `H_T` sentence and in the
`x10-res-506.md` status ("unconditional slice `(P-sound)`"). It is accurate
in that slice sense. At `B > L` the note explicitly does not claim
`(P-sound)`; the `X10'` section begins "At `B = L` the read count is
compared...", so the sentence should be read at that slice. The placement
"three-`C` part of the middle piece" is under the reading `(I-C3)` recorded
in the note (unconditionally `H_bnd` is only in
`H_10 \ (COVER_anchor u A_dag u H_R1)`, i.e. one of two pieces); the closure
itself does not depend on the placement. The preceding `H_T` sentence is
unchanged. **Verdict: PASS**, with those two inherited qualifications.

## 5. Finite verifier

`python3 docs/research/verify_506_x10_cand3_reaudit.py` (standard library
and `fractions.Fraction` only; exact integer/Fraction arithmetic; no
randomness; no floating point; about nine seconds). It checks [A] the
`atanh` tail bound, [B] the uniform error chain, [C] the gate slack with
certified `ln` brackets, [D] the doubled constant, the union bound and the
exponent margins, [E] the work convention, and [F] the `H_bnd` accept set.
The general statements are the proofs of Section 2; the sweep is exact
finite evidence for the listed instances.

Recorded output 2026-12-13:

```
[ok] [A] atanh tail <= (3/8)(1/3)^(2t) and <= (1/3)^(2t) at x in {0,1/3,gap ratios}, t=10,50,100
[ok] [A] ln brackets are positive and ordered at L=5000,5001,6000,8192,18000,10^6
[ok] [B] uniform A-4 chain holds for every L in 5000..5100
[ok] [B] uniform A-4 chain holds at L=4^9, 10^6, 10^12, 2^100, 10^100
[ok] [B] chain links for all e>=0: e+2<=k, k<=2^k, 4^k<9^(k+10) (checked at e=0,1,2,10,100,1000,5000)
[ok] [B] 3^2 > 2^3 and 3^20 > 2^30 (the note's two power comparisons)
[ok] [B] O-3 coefficient: (3/4)(e+1) <= e+2 and 2(e+1) <= 2^k (checked at e=0,1,2,10,100,1000,5000)
[ok] [B] 2^(bl-1) <= L < 2^bl, hence k = 2 bl + 40 > 2 log2 L + 40
[ok] [C] ln error <= 2^-k and ceiling slack <= 1 for L=5000..5050,6000,8192,18000,10^6,4^9
[info] observed ceiling-slack values on the sweep: [0]
[ok] [C] at n = ceil(N_bnd+1) the fixed-precision gate passes (u=3,4,7,30)
[ok] [D] 2*10^13 * 10^-8 = 2*10^5 >= 10^5 + 1 (the doubled constant covers the unit)
[ok] [D] N_bnd+1 <= 2N_bnd and ceil(x)+1 <= 2x for x = 10^5 L(u+ln L) at the low corner
[ok] [D] 2*10^5 L(u+ln L) >= 10^5 L(u+ln L)+1 and >= 14000 L(u+2+ln L) (low corner)
[ok] [D] 3*2^-(u+2) <= 2^-u for u=3..11 (constant ratio 3/4)
[ok] [D] 3*2^-(u+2) = (3/4) 2^-u <= 2^-u exactly
[ok] [D] peak (120000/47)(u+8) and Z (200/89)(u+8) exponent forms for u=3..11
[ok] [D] exact margins at u=3 and positive slopes: peak 2638825/94, Z 9131/445
[ok] [D] u >= 3 is exactly 0 < delta = 2^-u <= 1/8; N_bnd is independent of B
[ok] [E] log^3 L <= L at L=5000,10^6; n=0: nL+L=L; n>=1: nL+L<=2nL
[ok] [E] the 2000 = 2*1000 lag passes are an absolute constant
[ok] [F] all 491536 pairs 9<=a<b<=1000 at L=5000: peaks are exactly {a,b,a+b}
[ok] [F] L=5000: 720600 triples with gaps <= 1200, step 3 accepts iff H_bnd
[ok] [F] L=5001: 720600 triples with gaps <= 1200, step 3 accepts iff H_bnd
[ok] [F] H_bnd is nonempty at L=5000 (gaps 9,10,4981)
OK: all x10-cand3 re-audit checks passed (24 checks)
```

The note's own verifier was rerun in a fresh process: 65 checks pass and
its output matches the recorded block in Section 10 of
[x10-cand3-506.md](x10-cand3-506.md) line for line. (It takes about 33 s
wall on the loaded machine, not the recorded 24 s; that is a timing note,
not a check.)

`python3 scripts/check-research-docs.py` passes (it only checks required
files, skill indexing and local links; this note's links all resolve in the
branch).

## 6. What remains open

Full `(P-sound)` at `B > L` for `out_bnd`, Goal A (an `O(nL)` generator for
every three-`C` word of the piece), the remainder items of Section 7 of the
note, and the other open pieces/components. Nothing here promotes any of
that to a milestone completion.

## Ledger

- **Question.** Re-audit repair A-4 of [x10-cand3-506.md](x10-cand3-506.md)
  (#506 milestone 2, exactly `eps = 1/20`): the fixed precision
  `k = 2 bit_length(L)+40`, the uniform error proof, the one-unit gate slack,
  the doubled constant `2 * 10^13`, `O(nL)` time, and the accuracy of the one
  added `composition3-promise-506.md` sentence; also check A-1, A-2, A-3,
  A-5, A-6 against the audit text.
- **Result.** **PASS with one proof-detail repair.** A-4 is correct and
  uniform; the gate is at most one unit stricter and the doubled constant
  covers it in `N_A <= 2 * 10^13 N*` and in the union-bound totals
  (`3 * 2^{-(u+2)} <= 2^-u`, `2 * 2^{-(u+2)} <= 2^-u`); time is `O(nL)` for
  `n >= 1` and `O(L)` at `n = 0`. A-1, A-2, A-3, A-5, A-6 are applied. The
  composition sentence is accurate at the `B = L` slice. Repair O-3: the
  displayed error inference needs the sharp tail `(3/8)(1/3)^{2t}` (or the
  coefficient `2(e+1)`); the final `2^-k` is true either way. Cosmetic
  O-1/O-2: the threshold parenthetical is `ceil(N_bnd)+1`, and
  `O(log^2 L)` bit operations is optimistic (`O(log^3 L)` is safe and still
  `O(L)`).
- **Epistemic class.** Independent analytical re-audit with exact finite
  verification. The general statements are proofs in Section 2; the
  verifier's sweep is finite evidence for the listed instances. Not a kernel
  check. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`; the `B = L`
  slice for `(P-sound)`; primitive circular singleton-fibre truths; `n` iid
  uniform-start oriented reads; Definition P/V and `N*` from
  [composition3-promise-506.md](composition3-promise-506.md) with the
  audited import `N* >= 10^-8 L(t+ln L)`; the reading `(I-C3)` where noted.
- **Evidence.** My independent re-derivation in Section 2; the exact
  verifier in Section 5 (24 checks); the note's own verifier rerun (65
  checks, output matching the record); the per-item comparison with the
  audit text at `aad74892`.
- **Failed approaches.** Searching for a uniform gap in the A-4 error proof
  (none: the tail bound, the `e ln 2` term, the `3^2 > 2^3` step and the
  `k >= log2 L + 3` step all re-derive uniformly); a first pass that used
  the loose tail `(1/3)^{2t}` for both series and obtained `2(e+1)`, which
  is how O-3 was found (the sharp `3/8` factor restores the printed
  `(e+2)`); treating the gate's one unit as uncompensated (it is
  compensated twice: by integer rounding and by the doubled constant);
  reading "closed" as full `(P-sound)` at `B > L` (the note claims only the
  slice, and the composition sentence must be read the same way).
- **Recommended next packet.** Apply O-3 (one line) and, if desired,
  O-1/O-2 as wording; then the scientific next steps are the note's own:
  full `(P-sound)` at `B > L` via a length guard, equal bounded gaps,
  one-bounded-gap anchored search, gaps `<= 8` from the exact spectrum, and
  a rigorous block-aggregation variance lower bound.
- **Branch and commit.** Branch `research/506-s50-cand3reaudit-20261213`,
  based on `origin/research/506-s50-cand3fix-20261213` at `d6012932`; this
  note and `verify_506_x10_cand3_reaudit.py` are the only files added; no
  merge into `main`; no GitHub post.
