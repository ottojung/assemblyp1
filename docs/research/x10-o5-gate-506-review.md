# Independent audit of the O5 gate packet: the exact located mass on `133..206` by an independent CRT, the `{P <= 1/3}` certificate from `133` on, and the majority-route wall (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit research note, PASS / PASS with repair per
item; one repair applied on this branch (R-GATE-1, in
[x10-o5-gate-506.md](x10-o5-gate-506.md)); no closure is claimed, no
general lower bound is proved, the universal O5 statement stays OPEN, and
it is not Lean-checked.**

Session 50 audit, 2026-12-16, branch
`research/506-s50-o5gateaudit-20261216`, based on
`origin/research/506-s50-o5gate-20261216` (tip `39461677`, which already
merges `origin/optimal-noisy`) with `origin/optimal-noisy` an ancestor
(no merge commit needed). The audited object is the packet
[x10-o5-gate-506.md](x10-o5-gate-506.md), its exact verifier
[verify_506_x10_o5_gate.py](verify_506_x10_o5_gate.py) and the updated O5
entry of [m2-gap-map-506.md](m2-gap-map-506.md); I wrote none of them.

Exactly `eps = 1/20` symmetric substitution; no other noise rate is
considered. The scope is that of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2, primitive circular singleton own-length `L`-spectrum
fibre truths, `n` iid uniform-start oriented reads of common length `L`,
estimator given neither `h` nor `B`), at the slice `B = L`,
`L >= 400`. No Lean, no manuscript or slide change.

Independent exact checker:
[verify_506_x10_o5_gate_audit.py](verify_506_x10_o5_gate_audit.py),
written from the definitions for this audit and sharing no code with the
packet's verifier (standard library, `fractions.Fraction`, and numpy
float64 modular matmuls only where the exactness bound is checked;
threads pinned to 1; no randomness). It has its own Aho-Corasick
construction, its own run-length DP for the near/joint law, and **its own
prime list**: 875 primes below `5 x 10^6` (the packet uses 865 primes
below `6 x 10^6`), so the packet's moduli are not reused. Every modulus
satisfies `208 p^2 < 2^53` and the product has 19471 bits against 19470
for `60^3296`.

Labels: **proved** (my own argument), **verified finite** (exact bounded
computation; evidence for the displayed instances), **imported audited**
(a statement of another note at its audited scope), **open**,
**repaired** (a repair applied on this branch).

## 0. Verdicts

| Item | Claim re-audited | Verdict |
|---|---|---|
| 1 | the exact total located mass `P(k)` on `133..206` by CRT traces (865 primes; regular-origin sum + near block - `L` no-hit trace), `P(133) = 0.186871...` down to `P(206) = 0.080085...`, all `<= 1/3`; the decomposition is an identity; enough primes and the right bound | **PASS** |
| 2 | the Pup upper bound and its exact crossing at `k = 206`, valid for every `k >= 206` up to and beyond `413` | **PASS** |
| 3 | the use of the imported gate theorem: hypotheses exactly met at its audited scope, the gate statistic computable in `O(nL)` without `h` or `B`, the sample bound inside the scope lock | **PASS** |
| 4 | the combination with the audited far packet: no gap at the seam `126..133`, the `u >= 92` figure | **PASS** |
| 5 | the majority-route measurement: `P - 1/10` crossing at `k = 188`, class 0 at about 98%, the `Bworst16` union bound at `u = 3` to `159`, the gate failing at `k = 25` | **PASS with repair** R-GATE-1 (the "every other class `<= 0.000041`" display at `k = 133`; every audited decision is unchanged) |
| 6 | scope: O5 OPEN, the family only, no other leaf touched, `[G]` float evidence only | **PASS** |
| 7 | the verifier: rerun, and whether its 547 checks test the stated claims and are not vacuous | **PASS with remarks** (Section 8: a few text-only or sanity checks; no check is vacuous) |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R-GATE-1 (applied on this review branch); every packet item passes after the repair, and the universal O5 statement stays **OPEN**.>>

No counterexample was found to any proved claim of the packet.

## 1. Setting and imports re-used

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for
`a != b`, `L >= 400`, `u >= 3`. At the slice `B = L` every truth has
`h = L`, `C_506(L) = H_10(L)` is the set of primitive length-`L` words,
and one read has law `q_S(y) = (1/L) sum_x prod_i K(S_{x+i}, y_i)`.

The family is `S_k = (A^15 C)^k` with the `A` at position `7` replaced by
`G`, `L = 16k`, `c* = G` at `p = 7`; `Z[v] = S[(7+v) mod L]`, the anchor
windows are `W_j = Z[-j..-j+15]` (`j = 0..15`), a hit is an occurrence of
some `W_j` at `t` with origin `t + j`, `P_d = P[located at d]`,
`f(sigma) = P[hit at sigma]`, `J(u,v) = P[hit at u and hit at v]`,
`p_loc = f(0)`, `bad(r) = {d != 0 : S[p+r-d] != S[p+r]}` and
`B_r = sum_{d in bad(r)} P_d`.

I use, at their audited scopes: Definition P/V and `N*`
([composition3-promise-506.md](composition3-promise-506.md)); the
`ANCHOR`/`SING` definitions and the `O(nL)` length-blind work
([x10-anchor-506.md](x10-anchor-506.md)); the vote/gate theorem
([x10-o5-vote-506.md](x10-o5-vote-506.md) Theorem 4.1 as repaired
R-O5V-1, audited in [x10-o5-vote-review-506.md](x10-o5-vote-review-506.md));
the residual family `S_k in RES'` for `k >= 25`
([x10-o5-res-506.md](x10-o5-res-506.md)); the Pup bound
([x10-o5-next-506.md](x10-o5-next-506.md) Proposition 4.1, as repaired
R-O5N-1--4); the trace formula `P_d = (T_d - W)/60^L` and `P_0` values
([x10-o5-trace-506.md](x10-o5-trace-506.md) as repaired R-TRA-1--2); and
the far certified range with its thresholds
([x10-o5-far-506.md](x10-o5-far-506.md) as repaired R-O5F-1--4,
[x10-o5-far-506-review.md](x10-o5-far-506-review.md)). I re-checked the
statement each import is used at against its source note; I do not
re-audit their interiors.

Two constants recomputed exactly here: `p_loc =
2019089894973348173767/2621440000000000000000` (equals the imported
fraction) and `f_0 = f(16) = 106267889209123588093/7864320000000000000000 =
0.013512660879659...`.

## 2. Item 1: the decomposition identity and exact `P(k)` (PASS)

**The decomposition is an identity, not a bound.** Lemma 2.1 (regular
origins) writes `T_sigma = trace(Bno Q^{a-1} M_r Q^{k-a-2})` and sums over
`a` to `trace(Bno Top_{k-3})` with `Top_n = sum_{x+y=n} Q^x Msum Q^y`;
Lemma 2.2 (the 32 near origins) sums to `trace(Anear Q^{k-2})`; the
(I-TRA) formula `P_sigma = (T_sigma - W)/60^L` with
`W = trace(Bno Q^{k-1})` gives Corollary 2.3
`P(k) = [trace(Bno Top_{k-3}) + trace(Anear Q^{k-2}) - L W]/60^L`.
I re-read the three proofs: the block split of the cycle is correct
(`Pre_r S_r Post_r` in cycle order, no trace cyclicity needed in Lemma
2.1; the rotation is cyclic-invariant in Lemma 2.2), the counts
`16(k-2) + 32 = L` are right, and the formula is an equality.

I also validated it mechanically with my own code at `k = 3`
(`L = 48`), where every origin is explicit: for the modulus `1000003`,
the recurrence residue `(farT + nearT - L W) mod p` equals the direct sum
`sum_sigma T_sigma - L W` over all 48 origins computed step by step from
the literal read law (`48` per-origin shape comparisons, each matching
the direct trace); and in exact big-integer arithmetic the no-hit trace
over the 48 literal steps equals the mod-`p` engine's `W` and lies in
`(0, 60^48)`. (The packet's own `[B]` does the same at `k = 3, 5` for two
primes plus ten per-origin spot checks; my check differs in modulus,
prime set and code.)

**Exact `P(k)` reproduced independently (verified finite).** My CRT
sweep over my own 875 primes reconstructs `N_k` against the a priori
bound `60^L` for every `133 <= k <= 206`; each reconstruction satisfies
`M > 60^L` (uniqueness), `0 <= N_k <= 60^L`, and `N_k` matches **all 875
residues**; `N_k > 0` and `3 N_k <= 60^L` hold exactly at every `k`. The
numerator bound is justified a priori because `P(k)` is a probability, so
`0 <= N_k <= 60^L`; the denominator `60^L` is exact by construction
(step weights `57`/`1` over `L` positions). The exact values (9 decimals)
are strictly decreasing, maximal at `k = 133`:

| k | P(k) | k | P(k) |
|---|---|---|---|
| 133 | 0.186870504 | 170 | 0.122123729 |
| 134 | 0.184757399 | 175 | 0.115223505 |
| 140 | 0.172544811 | 188 | 0.098984924 |
| 146 | 0.161098194 | 200 | 0.085962036 |
| 150 | 0.153870872 | 206 | 0.080084838 |

(every `133 <= k <= 206` was evaluated; the table is a sample). These
agree with the packet's exact values and with its float block to `1e-9`,
and the note's displays are the same numbers rounded to 6 decimals
(`P(133) = 0.186871...`, `P(146) = 0.161098...`,
`P(175) = 0.115224...`, `P(188) = 0.098985...`,
`P(206) = 0.080085...`).

**The packet's prime list.** I regenerated the packet's list (descending
odd numbers from `5999999`) in a matmul-free run: it is exactly **865
primes**, product 19476 bits, against 19470 for `60^3296` - the note's
`865` and `19476` displays are right. The exactness of the float64
matmuls is `208 p^2 < 2^53` at `p < 6 x 10^6` (and at my `p < 5 x 10^6`),
checked.

## 3. Item 2: the Pup bound and the exact crossing at `k = 206` (PASS)

(I-NEXT) Proposition 4.1 gives
`P(k) <= Pup(m) = (1-f_0)^m + m f_0 (1-p_loc)(1-f_0)^{m-1}` with
`m = m(k) = floor((16k-31)/32)`; `m(206) = 102` exactly. My exact
`Fraction` checks:

* `Pup(102) = 0.329799842... <= 1/3` (exact; the note's display
  `0.329800...` is its 6-decimal rounding);
* `(1-f_0)^m` is strictly decreasing on `m >= 102` (exact, all `m` in
  `102..219` checked and `1-f_0 < 1` gives the rest);
* `h(m) = m (1-f_0)^{m-1}` has `h(m+1)/h(m) = (1+1/m)(1-f_0) <=
  (103/102)(1-f_0) < 1` for every `m >= 102` (the factor is exact at
  `m = 102` and `1+1/m` decreases);
* hence `Pup(m) <= Pup(102) <= 1/3` for **every** `m >= 102`, and since
  `m(k)` is nondecreasing this covers every `k >= 206` with no upper
  limit - in particular the whole range `413` and beyond, where `m`
  keeps growing;
* the crossing is exact: `Pup(101) > 1/3` (exact), and `m(205) = 101`,
  so `k = 206` is the first `k` with `P(k) <= Pup(m(k)) <= 1/3`.

No monotonicity is assumed from floats: every step above is exact
rational arithmetic.

## 4. Item 3: the imported gate theorem (PASS)

(I-GATE) is Theorem 4.1 of [x10-o5-vote-506.md](x10-o5-vote-506.md) as
repaired by R-O5V-1 and audited: *let `L >= 400`, `S in C_506(L) cap
SING`, `u >= 3`, `n = 4L(u+2)`; if `P <= 1/3` then `ANCHOR` returns no
verified output with probability `>= 1 - 3 x 2^{-(u+2)} >= 1 - 2^-u`,
hence slice `(P-sound)` on `{P <= 1/3}` with `C_0 = 6 x 10^8`.*

Hypotheses on `S_k`, `k >= 133`: `L = 16k >= 2128 >= 400`; `S_k` is
primitive (`C_506(L) = H_10(L)`) and `S_k in SING` by (I-RES)
(imported audited); `u >= 3`; `n = 4L(u+2)`; and `P <= 1/3` is
Theorem 3.1 (exact, `133..206`) joined to Theorem 3.2 (Pup, `>= 206`), so
it holds at every `k >= 133`. The conclusion is exactly the slice
`(P-sound)` with the same `n` as the majority route.

`C_0` inside the scope lock: `4L(u+2) <= 6 x 10^8 N*` follows from
(I-YARD) `N* >= 10^-8 L (u ln 2 + ln L)` and `4(u+2) <= 6(u ln 2 + ln L)`,
which is worst at the corner `u = 3`, `L = 2128`: `20 <= 6(3 ln 2 + ln
2128) = 58.4...` with rigorous rational log brackets; and
`n = 4L(u+2) >= 8000` at `L >= 400`, `u >= 3`, as the theorem's proof
requires.

Operational computability in `O(nL)` without `h` or `B`: the estimator
does not evaluate `P`. It counts the located reads `n'` (hit origins) of
each read and abstains when `n' < n/2`; that is the form of `ANCHOR`
already implemented, its work is `O(nL)` and length-blind by (I-DEF), and
neither `h` nor `B` enters. `P` is only the analysis-side probability
that the hypothesis is about. The sample bound claimed is
`N_A <= C_0 N*` at `B = L` on the family - a slice statement, not the
milestone; the note says so and leaves O5 OPEN.

## 5. Item 4: the seam with the far packet and `u >= 92` (PASS)

The far packet certifies `S_k` for `25 <= k <= 126` at every `u >= 3` and
`k = 127..132` exactly at `u >= 5/6/9/14/27/92`; this packet certifies
every `k >= 133` at every `u >= 3`. The seam `126 -> 133` has no gap:
`126` at every `u`, `127..132` at thresholds, `133` on at every `u`.

`u >= 92` everywhere: the largest far threshold is `92` (at `k = 132`),
so at `u >= 92` every `k >= 25` is covered. I re-derived the `k = 132`
threshold independently from the far packet's displayed values
`P_0(132) = 0.121555506`, `Bworst16(132) = 0.007947348` (each a 9-decimal
rounding, hence known within `+-5 x 10^-10`): with `Psi* = P_0 - Bworst16
- 1/10`, `A = 2L Psi*^2` and `u_min = ceil((ln L + 3 ln 2 - 2A)/(A - ln 2))`,
rigorous interval arithmetic with rational log brackets gives
`u_min in [92, 92]`. The other five thresholds are `5, 6, 9, 14, 27`,
all below `92`. The far packet's repairs R-O5F-1--R-O5F-4
are present in the far note on this branch.

## 6. Item 5: the majority-route measurement (PASS with repair R-GATE-1)

* **`P - 1/10` crosses zero at `k = 188` (exact).** `P(187) =
  0.100151793 > 1/10` and `P(188) = 0.098984924 <= 1/10`, exact; since
  `P(k)` is strictly decreasing on `133..206` (exact), `188` is the first
  crossing. Hence for every `k >= 188` in the exact range the true
  margin `P - 2 B_r - 1/10 <= P - 1/10` is negative at every counter.
* **Class 0 carries about 98%.** Float evidence (my own engine):
  `class0/P = 0.98729` at `k = 133` (`0.184497` of `0.186871`), `0.9848`
  at `206`; class 8 is `0.001793`/`0.000983`; the class-sum identity
  `sum_e classes[e] = P` holds at every sampled `k` to `1e-9`.
* **`Bworst16` union bound at `u = 3` to `159`.** Exact: the lower bound
  `P - 2 Bworst16 - 1/10` satisfies the Hoeffding union condition
  `2L(u+2) Psi^2 >= ln L + (u+3) ln 2` at every `k` in `133..159` and
  fails at `k = 160` (rigorous log brackets); the lower bound itself is
  positive through `k = 174` and negative from `175`.
* **The gate alone fails at `k = 25`.** `P(25) >= P_0(25)` (since
  `P_d >= 0`) and `P_0(25) = 0.548783258... > 1/3` exactly: my own CRT
  for `P_0(25) = trace(Bspec Q^24) - trace(Bno Q^24)` over 130 primes of
  my list (product exceeding `60^400`, all residues checked). The
  imported display `P_0(25) = 0.548783257...` of the trace packet agrees:
  it truncates at the 9th decimal where I round (`0.548783258`, exact
  value `0.5487832577...`).
* **Repair R-GATE-1.** Section 0(c) and the float table of Section 4
  say "every other residue class contributes at most `0.000041` at
  `k = 133`". My independent class sums give `class 4 = 0.00004145` as
  the largest "other" class, so the display was rounded **down**. I
  narrowed the sentence to `0.000042` with a dated repair note in the
  packet. The statement is float evidence only; no decision changes.

## 7. Item 6: scope (PASS)

The packet commit `8e832737` touches exactly three files (the gate note,
its verifier, the O5 gap-map entry): no Lean, no manuscript, no slide,
no other leaf. The note states O5 OPEN, makes the result for the
periodic-defect family only, and says nothing about general `RES'`
truths. `[G]` is labelled "computed float ... evidence only" and no proof
line uses a float value: Theorems 3.1-3.2 and Proposition 4.1 rest on the
imports, the exact `P(k)`, and exact rational arithmetic.

## 8. Item 7: the packet verifier rerun (PASS with remarks)

I reran `python3 docs/research/verify_506_x10_o5_gate.py` on this branch:
it prints `547 checks, 0 failed` and `OK` (`1820.8s`, maxrss `652 MB`,
single-threaded with threads pinned to 1, far inside the 2 GB budget).
Two earlier foreground attempts were terminated by the harness's
per-call time limit at the machine load of the moment (they had covered
about a quarter of the `[D]` pass, using at most `234 MB`), so the full
rerun was executed detached; it completed.

Are the 547 checks the stated claims, and non-vacuous? The bulk is block
`[D]`'s five per-`k` checks over the 74 values of `k` (370: reconstruction
modulus, value in range, match against every used residue,
`3N_k <= 60^L`, positivity), plus its two setup checks; these are
meaningful, and my independent CRT reproduces the same values from a
different prime set.
`[B]` compares the decomposition against direct per-origin traces (a real
identity test), `[E]`/`[F]` test exact predicates at every `k` of their
ranges, and `[C]` cross-checks `chain_fast` against its brute-force
definition and `Bworst16` against a brute-force worst counter at
`k = 25, 26`. Remarks, not failures: the four `[H]` checks are
text-only (`O5 OPEN` still in the note, a substring `206`, the gap-map
citation); `[G]` is evidence by its own label; primality of only the
first 50 of the 865 moduli is checked (the list is generated by the same
Miller-Rabin test, and my independent sweep uses a different list);
`Pval[133] > 0.18` and `Pval[206] < Pval[133]` are sanity brackets, not
claims. Nothing in the summary is vacuous in the sense of testing an
always-true predicate.

## 9. Repairs applied on this branch

* **R-GATE-1** ([x10-o5-gate-506.md](x10-o5-gate-506.md) Sections 0(c)
  and 4): "every other residue class contributes at most `0.000041` at
  `k = 133`" is narrowed to `0.000042` (the independent class sums give
  `0.00004145` at class 4). Float evidence only; no decision changes.

## 10. What this audit does not establish

Nothing here upgrades O5, and nothing here touches general `RES'`
truths, `(P-complete)` on `U \ E_16`, `B > L`, or composition into
`X10'`. The gate certificate is a statement about the family `S_k` at
`B = L`; its `P <= 1/3` needs the exact trace decomposition of the
periodic word plus the imported Pup bound, and neither transfers to a
general `RES'` truth. The exact `P(k)` values are finite computations on
`133..206`; beyond `206` only the Pup upper bound is proved.

## Ledger

- **Question.** Does the O5 gate packet's case check out: the exact
  located-mass decomposition and CRT values, the Pup join at `k = 206`,
  the gate theorem's use, the far-packet seam, the majority measurement,
  the scope, and the verifier?
- **Result.** Yes on all seven items, with one display repair
  (R-GATE-1). Independent exact reproduction of `P(k)` for every
  `133 <= k <= 206` (875 different primes), exact `Pup(102) <= 1/3`
  plus the monotonicity step for all `m >= 102`, exact crossing at
  `206`, the seam covered with the `k = 132` threshold re-derived as
  `92`, `P - 1/10` crossing exactly at `188`, the union bound at `u = 3`
  exactly to `159`, `P_0(25) = 0.548783258 > 1/3` exactly, and the
  packet verifier rerun to `547 checks, 0 failed`.
- **Epistemic class.** Independent audit of an unaudited research note:
  exact finite computations plus re-read proofs; not Lean-checked; no
  closure.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 400`; Definition P/V; the imports of Section 1 at
  their audited scopes.
- **Evidence.** Sections 2-8;
  `verify_506_x10_o5_gate_audit.py` (stages setup / ident / joints /
  seam / crt chunks / exact / floats / reruninfo; `[G]`-type float
  evidence is labelled).
- **Failed approaches.** Running the packet verifier as one foreground
  call: it did not complete within the per-call limit at the machine load
  of the moment, so it was run detached to completion (`547 checks, 0
  failed`, 1820.8 s, maxrss 652 MB); and my first `P_0(25)` block used
  `Q^25` for the no-hit trace instead of `Q^24`, caught by the residue
  check (fixed, not a packet error).
- **Recommended next packet.** (a) Exact `P(k)` past `206` by the same
  decomposition to replace the Pup bound, or (b) a `RES'`-general
  gate/majority dichotomy, which is what the universal O5 statement
  needs.
- **Branch and commit.** `research/506-s50-o5gateaudit-20261216`, based
  on `origin/research/506-s50-o5gate-20261216`.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-GATE-1 (applied on this review branch); every packet item passes after the repair, and the universal O5 statement stays **OPEN**.
