# Independent audit of the O1 arm-union refutation: a pair-balanced `J = 1` truth with a heavy cycle at `L = 400` (#506, milestone 2, leaf O1)

Status: **independent audit; PASS with repairs R1-R4, applied on this
branch to [x7-o1-arm-506.md](x7-o1-arm-506.md) and its verifier; no Lean;
no manuscript change.** Session 50, 2026-12-15, branch
`research/506-s50-o1armaudit-20261215`, based on
`origin/research/506-s50-o1arm-20261215` at `0c72be9f` (which already
contains the merge of `origin/optimal-noisy` at `7c6f9fc4`). Audited
object: [x7-o1-arm-506.md](x7-o1-arm-506.md) with
[verify_506_x7_o1_arm.py](verify_506_x7_o1_arm.py), against leaf O1 of
[m2-gap-map-506.md](m2-gap-map-506.md),
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md),
[m2-plan-506.md](m2-plan-506.md) §3.3, and the audited notes
[x7-q3-506.md](x7-q3-506.md), [x7-residual-506.md](x7-residual-506.md),
[x7-tail-506.md](x7-tail-506.md), [x7-multi-506.md](x7-multi-506.md),
[x7-balance-506.md](x7-balance-506.md) and
[x7-sparse-506.md](x7-sparse-506.md) with their audits. Exactly
`epsilon = 1/20`; milestone 2 is **not** claimed and O1 stays **OPEN**.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start
oriented reads of common length `L`; estimator gets neither `h` nor `B`;
target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`, including
preprocessing and output).

Companion independent verifier (own code, standard library only; exact
integers and `Fraction`s; no floating point in any decision; shares no
function with the author's verifier):
[`verify_506_x7_o1_arm_audit.py`](verify_506_x7_o1_arm_audit.py) (91
checks, passes). It re-derives the word and spectrum structure of `C W`
at `L = 400`, the insertion identity for the window multiset, pair
balance and the junction identity, exhausts the Euler circuits at
`m = 1, 2, 3`, searches the small-`p` family, and recomputes `K`, `K4`,
`h`, `m`, `D = 4^400`, `N_7`, the eligibility boxes, every arm guard,
the gcd and `Res*` membership.

Labels: **proved here** (my own argument), **imported audited**,
**verified finite** (exact bounded computation), **open**, **refuted**
(for the named object only).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | `Res*`, `R3`, `(D)`, `J`, heavy cycle, eligible, pair-balanced and every tag-0 guard used exactly as the audited notes define them | **PASS** (one documentation refinement, Sec. 1.1) |
| 2 | Membership: `S in C_506` (bouquet argument), `S in Res*`, `gcd = 401`, `D <= n/4` at `N_7` | **PASS with repair R1** (the bouquet claim is true; one sentence of the proof is inexact) |
| 3 | Pair balance at every lag `t < L`, exact at `p = 401`, the junction identity extending it to every `m`, and `J = 1` | **PASS** |
| 4 | Every tag-0 guard fails separately, the arm union abstains at every `n >= N_7`, and it is not `(P-complete)` on `Res*` | **PASS with repair R2** (the abstention is on `E`; the wording of Theorem 3.1(4) is too strong) |
| 5 | Scope: the arm-union half only, not O1, not a lower bound, nothing upgraded | **PASS with repair R3** (dated correction added to the plan) |

Overall: PASS with repairs R1-R4; the arm-union refutation is correct
and O1 stays OPEN.

The repairs, all applied on this branch:

* **R1 (note, Theorem 2.4 proof).** The sentence "the `X` part ... hence
  equals `C^m`; the resulting cyclic word is `W C^m`" is not exact: the
  lap spelling `x` of `X` is a rotation of `C` but `x != C`, and `y` is a
  rotation of `W` but `y != W` (verifier [C1b]). The conclusion is true
  and is now proved directly: every excursion at `v*` is a full lap, the
  `m` laps of `X` all spell the same `x`, there is one `Y` lap `y`, so
  every Euler circuit spells the same cyclic word `y x^m`, and `S` is one
  of them.
* **R2 (note, Theorem 3.1(4)).** "the branch `ABSTAIN`s at every
  `n >= N_7`" holds on `E`; since `Pr[E^c] <= 2^{-u-7}`, the success
  probability is at most `2^{-u-7}`, which is what refutes
  `(P-complete)`.
* **R3 (plan §3.3).** A dated correction records that the arm-union
  statement is refuted and points here; the goal is unchanged.
* **R4 (author's verifier [A7b], check count 71 -> 72).** The verifier
  checked that `Y` is balanced with degrees one but not that `Y` is a
  single cycle; the added check `len({x[:-1] for x in Y}) == p` closes
  that. (This is a verifier-coverage repair: the mathematical claim was
  already true.)

## 1. Definitions

### 1.1 The named objects

I compared each term with the audited source named in the O1 entry and the
imports of the note.

* **`R3`, `K`, `K4`, `V`, `D`, `(D)`.** `R3 = {K <= h < K4}`,
  `K = ceil(L sqrt(V^L))`, `K4 = max(64K, ceil((D K L)^{1/4}))`,
  `V = 3307/3136`, `D = 4^L`, `(D): h^4 >= L D and h^2 >= L^2 V^L`
  ([x7-q3-506.md](x7-q3-506.md) Sec. 2, [composition-506.md](composition-506.md)
  "`(D)`"). The note's Sec. 1.1 and its "On `R3`, `not (D) <=> h^4 < L 4^L`"
  are the audited form (the second clause is automatic on `R3`). Same.
* **Eligible.** `H` with `7/8 <= H z_min <= 9/8`, `sum c_H = H`, `c_H`
  balanced, `c_H(w) = floor(H z_w + 1/2)`
  ([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md)
  Sec. 3, imported in [x7-multi-506.md](x7-multi-506.md) Sec. 1.2). Same.
* **Heavy cycle / `P(S)`.** A heavy edge has window multiplicity at
  least two; `P(S)` is the set of lengths of simple directed cycles of
  heavy edges ([x7-multi-506.md](x7-multi-506.md) Sec. 1.1). Same.
* **`J`.** The number of varying cycles of `c_{H+} - c_{H-}`
  ([x7-multi-506.md](x7-multi-506.md) Sec. 2.1). Same.
* **`Delta`, `L0`.** `Delta` the minimum gap between consecutive eligible
  lengths, `L0 = lcm(len C_1,...,len C_J)` saturated at `L`
  ([x7-tail-506.md](x7-tail-506.md) Sec. 2.1). Same.
* **Pair-balanced.** `M_t(S)/h = M_t(C)/p` for every `0 <= t <= L-1` and
  every letter pair, for `S = C^m W` ([x7-balance-506.md](x7-balance-506.md)
  Sec. 1.1). Same (the note checks `t = 0` as part of the range).
* **Tag-0 guards.** `(A)`, `(B)`, `(C_Q)`, `(E)` as in
  [x7-q3-506.md](x7-q3-506.md) Sec. 2; the arm order singleton,
  large-gap, `(B)`/`(C_Q)` pattern, span-`p`, strip, general single-cycle,
  multi-cycle, strengthened single-cycle, abstain, as recorded in
  [x7-multi-506.md](x7-multi-506.md) Sec. 1.3,
  [x7-tail-506.md](x7-tail-506.md) Secs. 2-3 and
  [x7-balance-506.md](x7-balance-506.md). Same.

One refinement, not an error: the note's displayed `Res*` is a union of
five clauses (the plan's residual, with the pair-balanced `gcd > 1` and
`L > 87381` clauses split out of the general sub-threshold clause, and
`D <= n/4` imposed globally). The gap-map residual lists four clauses
([x7-tail-506.md](x7-tail-506.md) Sec. 6, quoted in the O1 entry). The
two pair-balanced/sub-threshold clauses are subsets of the gap map's
third clause, so the note's `Res*` is the same residual minus the
`not (D)`, `D > n/4` part of part (iv); the instance below lies in the gap
map's third clause directly.

### 1.2 The audited imports

Each import in the note's Sec. 1.2 is cited at the scope recorded in the
gap map: dense coarse stage and monotone chain
([monotone-lap-certificate-506.md](monotone-lap-certificate-506.md),
[x7-residual-506.md](x7-residual-506.md) Sec. 4), branch assembly
([x7-q3-506.md](x7-q3-506.md), [x7-tail-506.md](x7-tail-506.md),
[x7-multi-506.md](x7-multi-506.md), [x7-balance-506.md](x7-balance-506.md)),
`(P-sound)` of the arm union, the pair-balance gcd theorem and the
divisibility theorem, and the template exclusion. The four audits record
PASS with repairs RA1-RA6, XA1-XA4, R1-R3 and R1-R3/F1 respectively;
none of those repairs changes a definition used here. No import is used
outside its audited scope in the note.

## 2. Membership

### 2.1 The spectrum structure at `p = 401`

My verifier recomputes, from the words alone:

* `C` and `W` have length `401` and are primitive; `W` is not a rotation
  of `C` [A1-A4].
* The `401` windows of `C` are distinct [A5], and the `802` windows of
  `C W` are distinct [A6].
* The `401` windows of `C W` that are not `C` windows, call them `Y`,
  are distinct [A8], and their `401` start vertices are distinct: `Y` is
  **one** simple directed cycle [A13-A14].
* The `C` windows form one simple directed cycle `X` on `401` distinct
  vertices [A11], and `X`, `Y` share exactly one vertex `v*` [A15], the
  unique vertex of out-degree and in-degree two; every other vertex has
  degree one and in = out [A9-A10].

The author's verifier checked the last item except that `Y` is one cycle;
that is R4.

### 2.2 The window multiset for every `m`

`mult(C W) = mult(C) + mult(Y)` by construction. For every `m >= 1`,
compare the start positions of `C^{m+1} W` with those of `C^m W`: windows
not starting within `L-1` of a junction are `m` or `m+1` copies of the
same residue class of `C^infty`; at a junction both words have the same
`L-1`-letter neighbourhood on the relevant side because `L-1 <= p-1`, so
the junction windows agree and the only difference is one extra interior
window per residue. Hence

```
mult(C^{m+1} W) = mult(C^m W) + mult(C),
mult(C^m W) = m 1_C + 1_Y          for every m >= 1.
```

This is the note's insertion sentence, made explicit. The verifier checks
the insertion step for `m = 1..4` [A18] and the resulting multiset for
`m = 2..5` [A19].

### 2.3 The fibre

The spectrum graph of `S = C^m W` is the bouquet with `m` copies of `X`
and one of `Y`. Every vertex other than `v*` has in-degree and out-degree
one, so every excursion of an Euler circuit at `v*` is a complete lap.
Each `X` lap spells the same word `x` (a simple directed cycle has one
spelling from `v*`), the `Y` lap spells `y`, and every Euler circuit
spells the same cyclic word `y x^m`; `S` itself is an Euler circuit of its
own spectrum, so the fibre is the single rotation class of `S`.

The verifier exhausts all Euler circuits at `m = 1, 2, 3` (cap 2, exactly
one rotation class found) [C2], checks that there is exactly one cyclic
order of `m` `X`-laps and one `Y`-lap for `m = 1..6` [C3], and repeats the
exhaustive search for `p = 7..12`, `L = p-1`, `m = 2` [C4]. A second word
with the same spectrum was looked for and does not exist for these cases;
for general `m` the argument above forbids one. Note `x` is a rotation of
`C` but not `C`, and `y` a rotation of `W` but not `W` [C1b], which is
exactly the inexactness repaired in R1.

### 2.4 Primitivity

Lemma 2.5 is correct as stated for `m >= 3`. I re-read the proof: if
`S = T^k`, `k >= 2`, `|T| = d <= h/2`, then `C^m` has periods `p` and `d`
(Fine-Wilf applies since `mp >= p + d`), so `gcd(p,d)` is a period of `C^m`
and `C` primitive gives `p | d`; then `T = C^{d/p}` (a prefix of length
`d <= mp` of `S`), `T` primitive gives `d = p`, and `S = C^k` contradicts
`W != C`. The verifier checks the hypotheses and `C^2 W`, `C^3 W`
primitive [C5]; the instance has `m >= 3` [D5].

### 2.5 `Res*`, the gcd and `D <= n/4`

* `S in Res*` by clauses 3 and 4 of the note's display: `J = 1`,
  `p = 401 >= 400`, all degree-`<=2` numerators zero (Sec. 4) and
  `gcd(p, h-mp) = 401 > 1`; this is also the gap map's third residual
  clause [G4-G6].
* `gcd(p, h-mp) = gcd(401, 401) = 401` since `h - mp = (m+1)p - mp = p`
  [G1].
* `D = 4^400`, `N_7 = ceil(C' h^4 3 / L)` and `N_7 >= 4D`, so `D <= n/4`
  at `n = N_7` [D9, G6]; `N_7` is increasing in `u`, so this covers every
  `u >= 3`.

Verdict: PASS with repair R1.

## 3. Pair balance and `J = 1`

* At `p = 401`, `M_t(C W) = 2 M_t(C)` holds exactly for every `t < 400`
  and every letter pair [B1].
* The junction identity of Lemma 2.1 holds as a matrix identity for
  `m = 1, 2, 3` and every `t < 400` [B3].
* The cut and cross terms of the identity for `X = C^m` equal those for
  `X = C` when `t <= L-1 < p` [B4], which is the exact content of Lemma
  2.2; consequently `M_t(C^m W) = (m+1) M_t(C)` for every `m >= 1`. The
  verifier confirms this at `m = 2, 3, 4` [B2].
* `J = 1`: on `E` the eligible lengths `h`, `h-p`, `h-2p` all occur
  (Sec. 3 below), `c_H = c_h - k 1_C`, and the heavy graph is the single
  cycle `C`, so `c_{H+} - c_{H-}` is a positive multiple of `1_C`; the
  varying cycle is `C` alone.

Verdict: PASS.

## 4. Every tag-0 guard fails

The eligible box is checked exactly over the whole event `E`: with
`u_tol = 1/(64U) <= 1/(64h)`, for `k = 0, 1, 2` and `H = h - kp` the
rounded value `floor(H z_w + 1/2)` is `c_h(w) - k` on `C` windows and
`c_h(w)` elsewhere, for **every** `z` on `E`; windows outside the support
round to zero; `7/8 <= H z_min <= 9/8`; the total is `H`; `c_H` is
balanced; `H >= L` [E4-E9]. Hence `h`, `h-p`, `h-2p` are eligible, so the
chain is not a singleton and, by Sec. 3, `J = 1`.

On `E`, each guard fails separately:

| Guard | Why it fails | Check |
|---|---|---|
| `(A)` | `P(S) = {401}`: the heavy windows are exactly the `C` windows, a simple cycle | [F1-F2] |
| `(B)` | no `q <= 200` is divisible by `401` | [F3] |
| `(C_Q)` | `|P(S)| = 1 <= 2`, but `4*401+2 = 1606 > 400` | [F4] |
| `(E)` | `401^2 < 400 V^400` | [F5] |
| `lcm P(S) <= 127L/128` | `401 > 127*400/128 = 396.875` | [F6] |
| singleton arm | the eligible list contains `h` and `h-p` | [F7] |
| large-gap arm | `Delta <= p = 401` and `401^2 < L V^L` | [F8] |
| span-`p` arm | `L0 = min(401, 400) = 400 > min(127L/128, L-1)` | [F9] |
| strip arm | `L0 = 400 > L-1 = 399` | [F10] |
| general single-cycle arm | `N_P = p |e_Y - e_P| = 0` for all `4 + 16*399` degree-`<=2` patterns | [F11] |
| strengthened single-cycle arm | same, and `560 Var_P L/C' < 1` | [F11-F12] |
| multi-cycle arm | `J = 1` | [F13] |

The `(B)`/`(C_Q)` pattern arm cannot fire because those two truth guards
fail; the `(A)`/`(E)` arms are the singleton and large-gap arms. So on `E`
every arm fails and the branch abstains, at every `n >= N_7`
(`U >= h` holds for every `n >= N_7` [D10], and the box only improves as
`U` grows). Since `Pr[E^c] <= 2^{-u-7}`, the success probability is at
most `2^{-u-7} < 1 - 2^{-u}` for every `u >= 3`: the branch is not
`(P-complete)` on `Res*`, and the arm-union half of the plan statement is
false. This is the first named risk of the plan settled positively:
pair-balanced `J = 1` truths with `gcd > 1` exist at `L >= 400`.

Verdict: PASS with repair R2.

## 5. Scope

* **Refuted:** the arm-union half of the plan §3.3 statement ("the tag-0
  arm union (strip + degree-`<=2` + multi-cycle) is `(P-complete)` at
  `n <= c_eff N*` on `Res*`"), by an explicit truth in `Res*`.
* **Not refuted:** O1 as a whole. Part (iv) (`not (D)` with `D > n/4`) is
  untouched and open; the `J >= 2` clauses and the `L > 87381`
  sub-threshold truths are unchanged. No lower bound is proved: the
  refutation is of a method union, and a new arm for pair-balanced
  single-cycle truths is what remains.
* **Nothing upgraded:** the note claims no milestone completion, no Lean
  result and no manuscript change; `S in C_506` is a mathematical
  statement about the word, not a kernel-checked one.

The plan needs a dated correction: its §3.3 "Statement to prove" is now
false for the current arm union. R3 adds a short note there pointing to
the refutation and to this audit, keeping the goal (a length-blind
`O(nL)` branch decoding `R3`) unchanged.

Verdict: PASS with repair R3.

## 6. Verifier

[`verify_506_x7_o1_arm_audit.py`](verify_506_x7_o1_arm_audit.py), 91 exact
checks, passes in about six seconds: structure [A1-A19], pair balance and
junction identity [B1-B5], fibre [C1-C5], parameters [D1-D11],
eligibility [E1-E10], guards [F1-F14], `Res*`/gcd [G1-G6] and the promise
exclusion [H1]. It shares no function with the author's verifier and does
not import it.

## Ledger

**Question.** Independently audit the claim that the tag-0 arm union is
not `(P-complete)` on the exact residual `Res*` of O1, via an explicit
pair-balanced `J = 1` truth `S = C^m W` at `L = 400`, `p = 401`,
`C = A^397 C A C C`, `W = A^397 C C A C`, with a huge `m`, a unique heavy
cycle, `gcd(p, h-mp) = 401`, eligible `h, h-p, h-2p` and every arm guard
failing; and to decide the verdicts, repairs and scope.

**Result.** All five items pass. The structure at `p = 401` is a bouquet
of two simple cycles sharing one vertex; the window multiset is
`m 1_C + 1_Y` for every `m`; every Euler circuit spells the same word, so
the fibre is a singleton; pair balance holds at every lag and extends to
every `m`; `J = 1`; every guard fails; the branch abstains on `E` at every
`n >= N_7`, so it is not `(P-complete)` on `Res*`. Repairs R1 (proof
wording), R2 (abstention wording), R3 (plan correction) and R4 (author's
verifier coverage) are applied. O1 stays OPEN; part (iv) is untouched.

**Epistemic class.** Independent audit with exact finite computation
(my verifier) over the note's analytical proofs; no Lean; no manuscript
change. The word-theoretic and combinatorial arguments are re-derived
here, not merely re-run.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; the audited imports at their stated scopes; fixed
`Q <= 1021` with `C = 2^4149`.

**Evidence.** This note; `verify_506_x7_o1_arm_audit.py` (91 checks,
passes); rerun of the repaired `verify_506_x7_o1_arm.py` (72 checks,
passes); `verify_506_m2_gap_map.py` (OK).

**Failed approaches.** Trying to find a second word with the same
`L`-spectrum by exhaustive Euler search at `m = 1, 2, 3` and in the
small-`p` family: none exists. Trying to break the eligibility box by
pushing `z` to the boundary of `E`: the attainable floor is constant on
the whole interval. Trying to make `Delta > p` or `L0 < L`: the chain
contains `h` and `h-2p`, so `Delta <= p` and `lcm` is `p`.

**Recommended next packet.** A new tag-0 arm for pair-balanced
single-cycle truths (degree-`>=3` patterns, or the divisibility of
[x7-balance-506.md](x7-balance-506.md) Theorem 2.1), then the `J >= 2`
clauses and the `L > 87381` sub-threshold truths; part (iv) remains the
separate `D > n/4` coarse-stage obligation.

**Branch and commit.** `research/506-s50-o1armaudit-20261215`, based on
`origin/research/506-s50-o1arm-20261215` at `0c72be9f` (which already
merges `origin/optimal-noisy` at `7c6f9fc4`); this note, the audit
verifier, the R1-R2 repairs to [x7-o1-arm-506.md](x7-o1-arm-506.md), the
R4 repair to [verify_506_x7_o1_arm.py](verify_506_x7_o1_arm.py), the R3
correction to [m2-plan-506.md](m2-plan-506.md) and the O1 update of
[m2-gap-map-506.md](m2-gap-map-506.md) are committed on it (signed).
