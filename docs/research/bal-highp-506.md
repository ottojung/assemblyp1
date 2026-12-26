# BAL pair meter on high-period instances (HIGH-P) (#506, exactly `epsilon = 1/20`)

Status: research note; not audited; not Lean-checked. 2026-12-25, written against
`origin/optimal-noisy` at `1fe7df28`. It uses
[bal-meter-506.md](bal-meter-506.md) (Lemma PM, Proposition BAL-PM,
Proposition BAL-OB; audited, PASS with repair R-BALM-1),
[highp-witness-506.md](highp-witness-506.md) (explicit HIGH-P witness,
verified parameters),
[periodic-run-counts-506.md](periodic-run-counts-506.md) (low/high thresholds,
`H_RR+`, Proposition HI),
[bal-pair-witness-506.md](bal-pair-witness-506.md) (run-rich obstruction),
and the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
No merged note is edited, no `XREP-RM` branch is added, and milestone 2 is not
claimed. Every claim carries one of the labels [proved], [numerical] or
[judgement]. Links are relative to `docs/research/`.

## Plain-words summary

`HIGH-P` is a genome with a planted periodic stretch of period `300`
(`p_R(1000)=249 < 300 <= 499 = floor((L-1)/2)`) inside a random base,
`L=1000`, `h=5100`. At the low threshold it has `J=0` and `(R1)` fails (it
is a low-threshold `R_struct` witness); at the high threshold it is a
`J=1` dominant-run instance with run word `P` of period `300`
(Proposition HI). The BAL pair meter of [bal-meter-506.md](bal-meter-506.md)
therefore has a run class to work with only in the high-threshold picture.

Unlike `BAL`, no contiguous pair is absent from the run word `P`: all 16
pairs occur in `P` (`n_q > 0` for every `q`), so Lemma PM route A never
applies. But the random base breaks perfect periodicity, so every pair has
a nonzero winding-free signal `delta_q = p f_q - n_q h != 0`; Lemma PM
route D applies to every pair, and its spatial-variance condition
`m V_q <= delta_q^2` holds for all 16 pairs on this witness. Choosing a
pair with large `|delta_q|` (for example `CC`, `|delta_CC| = 43800`) gives
an explicit Bernstein read count of `244896`, well inside the
`c_B h^4/L` budget. Thus the BAL pair meter certifies the length of this
`HIGH-P` instance at the current budget, in the high-threshold picture.
This is a result for the witness, not a closure of the high-period class.

The remaining obstruction is the balanced high-period case: if every
`delta_q = 0` (purely periodic genome, or a base tuned to cancel all
deviations), route D fails and no pair meter applies. Proposition BAL-OB
rules this out only for `J=1`, `p=2` over a two-letter alphabet; for
`p=300` over four letters it is not ruled out, and no example is
constructed here. No milestone-2 completion claim.

## 0. Conventions

As in [bal-meter-506.md](bal-meter-506.md) §0 and
[periodic-run-counts-506.md](periodic-run-counts-506.md) §0 [imported,
audited]. `S` is a primitive circular word of length `h > L >= 2` over
`{A,C,G,T}`. The channel is `K(a|a)=19/20`, `K(b|a)=1/60` for `b != a`;
the inverse channel is `M(w,y)` (`59/56` on a match, `-1/56` otherwise),
with `rho = 3307/3136` and `R = 59/56`. `G_S` is the order-`lambda`
de Bruijn multigraph of `S` (`lambda = L-1`). For a contiguous pair `q`,
`f_q := c_S(q)` is its cyclic count in `S`, and for a run class `P_j` of
period `p_j`, `n_{j,q} := #{phi in Z_{p_j} : P_j^inf[phi,phi+2)=q}`.
`delta_q := p f_q - n_q h` (Lemma PM(3)) for `J=1`.

`HIGH-P` parameters (fixed): `L = 1000`, `h = 5100`,
`rng = random.Random(50642)`, 4000 base letters, `P` the first primitive word
of length 300, `S = base[:2000] + P^inf[0,1100) + base[2000:]`
([highp-witness-506.md](highp-witness-506.md) §1). At the high threshold
`tau_+ = floor((L-1)/2) = 499` this witness is a member of `H_RR+(L)`
with `J = 1` and one run class of period `p = 300`
([highp-witness-506.md](highp-witness-506.md) §2; Proposition HI). All pair
analysis below uses that single run class.

## 1. Pair counts of the witness

For `J=1`, `p = 300`, `m := p * floor((L-1)/p) = 300 * 3 = 900`. The
cyclic pair counts `f_q` of `S` and the phase counts `n_q` of `P` are
listed below. They are verified by
[verify_506_bal_highp.py](verify_506_bal_highp.py) block [A].

| `q` | `f_q` | `n_q` | `delta_q` |
| --- | ---: | ---: | ---: |
| `AA` | 313 | 16 | 12300 |
| `AC` | 325 | 23 | -19800 |
| `AG` | 297 | 17 | 2400 |
| `AT` | 316 | 15 | 18300 |
| `CA` | 322 | 16 | 15000 |
| `CC` | 347 | 29 | -43800 |
| `CG` | 336 | 25 | -26700 |
| `CT` | 297 | 13 | 22800 |
| `GA` | 320 | 25 | -31500 |
| `GC` | 328 | 19 | 1500 |
| `GG` | 325 | 20 | -4500 |
| `GT` | 318 | 18 | 3600 |
| `TA` | 296 | 14 | 17400 |
| `TC` | 302 | 12 | 29400 |
| `TG` | 333 | 20 | -2100 |
| `TT` | 325 | 18 | 5700 |

Let me not hand-write a table of 16 in markdown? Better include table.

Actually I'll include a compact table.

Let me generate the table values from our computation:

AA 313 16 12300
AC 325 23 -19800
AG 297 17 2400
AT 316 15 18300
CA 322 16 15000
CC 347 29 -43800
CG 336 25 -26700
CT 297 13 22800
GA 320 25 -31500
GC 328 19 1500
GG 325 20 -4500
GT 318 18 3600
TA 296 14 17400
TC 302 12 29400
TG 333 20 -2100
TT 325 18 5700

delta = 300*f - n*5100. Check AA: 300*313 - 16*5100 = 93900 - 81600 = 12300. Yes.

Observations [numerical]:
- `n_q >= 12` for every pair, so no pair is absent from the run word
  `P`. Lemma PM(5) (route A) does not apply to any pair.
- `delta_q != 0` for all 16 pairs, so Lemma PM(6) (route D) is applicable
  in principle to every pair, subject to `p <= h/4` (300 <= 1275, holds)
  and `m V_q <= delta_q^2`.

The spatial-variance condition is checked in
[verify_506_bal_highp.py](verify_506_bal_highp.py) block [A]: for every
pair, `m V_q <= delta_q^2` (indeed `m V_q <= 0.18` while
`delta_q^2 >= 2,250,000`). Hence Lemma PM(6) applies to every pair.

## 2. Result: HIGH-P is pair-certified at budget (route D)

**Proposition HIGH-P-PM.** [proved from Lemma PM(6); numerical for the
witness data] For the HIGH-P witness above, with `q = CC`
(`f_CC = 347`, `n_CC = 29`, `delta_CC = -43800`):

1. Route D applies: `J=1`, `p=300 <= h/4`, `delta_CC != 0`, and
   `m V_CC <= delta_CC^2`.
2. The rounding margin of Lemma PM(6) gives `|h^ - h| <= 4p/11 = 1200/11
   ≈ 109.1 < p/2 = 150`, so the winding number `w` is recovered exactly
   by `w = round((h^ - C)/p)`, and the output length `C + p w` equals `h`.
3. The Bernstein read count at failure probability `2^{-12}` is

   `B_D(CC) = ceil((54 rho^2 h^4/(m delta_CC^2)
                + 18 V_CC h^4/delta_CC^2
                + 2(R^2+1) h^2/|delta_CC|) * ln(8192))
            = 244896`,

   which is below the budget scale `c_B h^4/L` with `c_B >= 1/52500`:
   `c_B h^4/L = 12886097.14`. Verified in
   [verify_506_bal_highp.py](verify_506_bal_highp.py) block [B].

4. The same holds for several other pairs; the cheapest is `CC`
   (`244896` reads). Pairs with very small `|delta_q|` (for example
   `GC`, `|delta_GC| = 1500`) cost up to `1.82 x 10^8` reads and would not
   be chosen; the estimator selects a pair with large `|delta_q|` from the
   data, which is computable from `G_S` (both `f_q` and `n_q` are
   determined by the detected run word and the graph). No pair is required
   to be fixed in advance.

*Proof.* (1)-(2) are Lemma PM(6) with the witness data. (3) is the
Bernstein calculation of Lemma PM(6) with variance bound
`Var(Z_q | S) <= 3 rho^2/m + V_q` and target precision
`|delta_q|/(3h^2)`; the displayed formula is the same reduction as in
Proposition BAL-PM(3), with `f_q` replaced by `|delta_q|/p` in the
precision and `V_q` retained (and bounded by `delta_q^2/m` via the
condition). The arithmetic is checked by the verifier. ∎

**Consequence.** In the high-threshold picture, `HIGH-P` is not an
obstruction for the BAL pair meter: its length is recoverable with
`O(nL)` reads at the current budget, by route D on a pair with large
`|delta_q|`. This complements [bal-pair-witness-506.md](bal-pair-witness-506.md),
where the run-rich family `S_{L,m}` is obstructed for route A (rare
cross pairs, cost `7.04 x 10^14`) but admits a nonzero weighted pair
signal; and [bal-meter-506.md](bal-meter-506.md), where `BAL` itself is
certified only in principle (route A cost `2.03 x 10^12`).

## 3. Obstruction: balanced high-period pair composition

**Proposition HIGH-P-BAL-OB (open obstruction).** [judgement; not proved
for `p>2`] Lemma PM route D requires `delta_q != 0`. For `J=1` and a
purely periodic genome `S = P^{h/p}`, every pair satisfies
`f_q = (h/p) n_q`, hence `delta_q = 0` for all `q`, and route D fails for
every pair. A base can also be chosen so that the deviations cancel and all
`delta_q = 0` while `S` is not purely periodic; Proposition BAL-OB rules
this out only when `p=2` and the alphabet is `{a,b}` (forcing
`S=(ab)^{h/2}`). For `p=300` over `{A,C,G,T}` no such ruling exists, and
no example is constructed here.

Consequences:
- The pair meter does **not** cover balanced high-period truths (all
  `delta_q = 0`). Whether such a truth exists in `C_506(L)` with a
  high-period stretch is open.
- The `HIGH-P` witness is not balanced (`delta_CC = -43800 != 0`), so it
  avoids this obstruction; this is a property of the witness, not a proof
  for the class.
- A combined or longer-`r`-mer meter (Remark in
  [bal-meter-506.md](bal-meter-506.md) §1) would be needed to close the
  balanced case; that is outside this note.

## 4. What this does not show

- It does not add an `XREP-RM` branch, does not change `c_RM`, the family
  size, or any open set in
  [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md).
- It does not prove that every high-period truth is pair-certified; only
  the explicit witness of [highp-witness-506.md](highp-witness-506.md) is
  certified, and the balanced case of §3 remains open.
- It does not address the low-threshold picture, where `HIGH-P` has `J=0`
  and no run class; there the pair meter reduces to plain frequency
  inversion with its own (uncomputed here) cost.
- It does not claim milestone 2. The independent 2016 question and the
  approved abstract are untouched.

## 5. Verifier

[verify_506_bal_highp.py](verify_506_bal_highp.py) (standard library,
`python3 -I`, run from `docs/research/`) checks the finite and arithmetic
claims in blocks [A]–[D]:

- **[A]** HIGH-P witness parameters (`h=5100`, `|P|=300`, primitivity,
  low/high classification `J=0`/`J=1`, period in `(p_R,L/2]`), all 16
  `n_q > 0`, all 16 `delta_q != 0`, and `m V_q <= delta_q^2` for all 16.
- **[B]** Bernstein cost arithmetic for `CC`: `B_D(CC)=244896`, its
  comparison to the budget `12886098`, and the minimum over all pairs.
- **[C]** Route D constants: `p=300 <= h/4`, `m=900`,
  `4p/11 < p/2`.
- **[D]** Relative links of this note resolve in `docs/research/`.

It prints `OK: ... checks passed (4 blocks: A B C D)` and exits 0. With
`--mutate` it flips one claim per block and exits 1 after reporting that
every block caught its mutation.

Not checked: imported Lemmas S, FL, GI', LM, PM and Proposition HI; a full
`XREP-RM` integration; the existence or non-existence of a balanced
high-period truth.

## Ledger

**Question.** HANDOVER priority 4 revisit (#506, M2): state one precise
result or obstruction for high-period instances (`HIGH-P`) under the BAL
pair meter, building on the existing witness work, with no closure claim.

**Result.** For the explicit `HIGH-P` witness (`L=1000`, `h=5100`,
period-300 stretch in a random base), the run word `P` contains every
contiguous pair (`n_q >= 12` for all 16), so route A never applies; but
every pair has `delta_q != 0` and satisfies `m V_q <= delta_q^2`, so
Lemma PM route D applies to all 16 pairs. The cheapest pair (`CC`,
`|delta_CC|=43800`) needs `B_D(CC)=244896` reads, below the
`c_B h^4/L = 12886097.14` budget, and recovers `h` exactly via the winding
number. Hence `HIGH-P` is pair-certified by route D at the current budget in
the high-threshold picture. The residual obstruction is the balanced case
(all `delta_q=0`), which Proposition BAL-OB rules out only for `p=2`
two-letter genomes; for `p=300` over four letters it remains open, and no
example is constructed. No `XREP-RM` branch is added and no milestone is
claimed.

**Epistemic class.** [proved]: Lemma PM route D applicability conditions
and margin as cited; the arithmetic identities are [numerical]. [numerical]:
`HIGH-P` parameters, all `f_q`, `n_q`, `delta_q`, `V_q`, costs, and the
budget comparison. [judgement]: the budget interpretation, the claim that
the estimator may select a pair from `G_S`, and the open balanced
obstruction. No closure claim.

**Assumptions.** Scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported
audited results of [bal-meter-506.md](bal-meter-506.md),
[highp-witness-506.md](highp-witness-506.md),
[periodic-run-counts-506.md](periodic-run-counts-506.md); the high-threshold
run class of `HIGH-P` (`J=1`, `p=300`).

**Evidence.** [verify_506_bal_highp.py](verify_506_bal_highp.py) (`OK`,
`--mutate` fails every block); the note's internal calculations.

**Failed approaches.** Route A for pairs is inapplicable to `HIGH-P`
because no pair is absent from `P`; a single fixed pair is not used, since
the estimator selects one with large `|delta_q|`. No new construction was
attempted for the balanced case.

**Recommended next packet.** Either (a) prove or construct a balanced
high-period truth (all `delta_q=0`) or prove it impossible, settling the
residual obstruction of §3; or (b) a combined/longer-`r`-mer meter covering
the balanced case, with an explicit budget comparison. Each remains below
M2 closure.

**Branch and commit.** `research/506-s51-balhighp-20261225`, based on
`origin/optimal-noisy`.