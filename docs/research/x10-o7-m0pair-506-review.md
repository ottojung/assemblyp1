# Independent audit of `x10-o7-m0pair-506.md` (#506, milestone 2, leaf O7, E27): PASS with repairs R-O7MP-1--R-O7MP-7

Status: **independent audit review; PASS with repairs; O7 stays OPEN and E27
keeps its label; no milestone completion.** Session 50, 2026-12-21, branch
`research/506-s50-o7m0pairaudit-20261221`, based on
`origin/research/506-s50-o7m0pair-20261221` at `ad6d66a3` with
`origin/optimal-noisy` (`8d49ecb9`) merged in. I wrote none of the audited
material and reused none of its code: my independent exact verifier is
[verify_506_x10_o7_m0pair_audit.py](verify_506_x10_o7_m0pair_audit.py)
(standard library only, integers and `fractions.Fraction` only, no
randomness, no floating point in any decision, no code shared with the
packet verifier or any other 506 verifier). Exactly `epsilon = 1/20`; no
Lean.

Scope lock and benchmark:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) and issue
#506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`. No other noise rate is considered.
This audit proves no general lower bound, closes no leaf and does not claim
milestone 2.

Labels: **PASS**, **PASS with repair**, **FAIL**; the repairs are
R-O7MP-1--R-O7MP-7, applied inline to the audited note with dated markers.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | The exact statement attacked and the decided `L` ranges and side conditions | **PASS with repair** R-O7MP-1 |
| 2 | Every theorem and lemma: statement and proof line by line, nothing overclaimed | **PASS with repairs** R-O7MP-4, R-O7MP-7 |
| 3 | Every exact computation: verifier rerun and a meaningful part recomputed independently | **PASS** |
| 4 | Imports at their audited scopes in repaired form; no removed claim reintroduced | **PASS with repair** R-O7MP-5 |
| 5 | The failed approaches recorded, not used | **PASS with repairs** R-O7MP-2, R-O7MP-3 |
| 6 | The recommended next packet follows from the proved facts | **PASS** |
| 7 | Scope: O7 OPEN, E27 label, milestone 2 not claimed, exactly `epsilon = 1/20`, no axiom/sorry/admit | **PASS** |
| 8 | The verifier: counts pinned, every block failure fatal, exact parsing, non-vacuous, further mutations | **PASS with caveat** (10 of 15 further mutations survive as statement-level weakenings, recorded) |
| 9 | The gap-map update: accurate, labelled unaudited, no label upgraded | **PASS with repair** R-O7MP-1 (the "pair window" phrase) |

AUDIT-STATUS: <<Independent audit `o7m0pairaudit-20261221` (2026-12-21), [x10-o7-m0pair-506-review.md](x10-o7-m0pair-506-review.md) §0. Verdicts (audit verifier [verify_506_x10_o7_m0pair_audit.py](verify_506_x10_o7_m0pair_audit.py), `OK (19964 exact checks)` by default and `OK (20030 exact checks)` with `--long --mutations`, no shared code): overall **PASS with repairs** (R-O7MP-1--R-O7MP-7; O7 remains **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not claimed complete, exactly `epsilon = 1/20`, no `axiom`/`sorry`/`admit`): item 1 **PASS with repair** R-O7MP-1 (`L in [11,24]` is undecided for `(M0)` and was missing from the "exactly" list and the ledger; the recorded `L >= 601` window is the one narrowed to `L >= 2001`); item 2 **PASS with repairs** R-O7MP-4, R-O7MP-7 (Theorem A and Lemma 1 re-derived line by line, Theorems B-D and Corollary C not overclaimed; the joint `u_g` convention is recorded and the block indexing of Lemma 1 is unified); item 3 **PASS** (the packet verifier reruns both counts; an independent from-scratch exact sweep reproduces every pin exactly - `601 w_0 805/107062`, `640 w_1 94831/102093` - exactly `L = 465` failing on `[4,600]`, all of `[601,2000]` and `5000, 10000, 15000` certified, and `L = 20000` obstructed with `d_lo <= 0` at `w_1, B, A^L` and `E = 0.0017...` at `w_0`); item 4 **PASS with repair** R-O7MP-5 ((JC) is Lemma 2.1 of lemmaw-chern, not Theorems D1-D2 of anti2; every other import at its audited scope, no withdrawn claim reintroduced - Theorem Q and Corollary M0-7 stay withdrawn); item 5 **PASS with repairs** R-O7MP-2, R-O7MP-3 (the five failed approaches are recorded and used in no proof; the Hellinger/TV and product-comparison scopes `L >= 10^5` are added); item 6 **PASS** (the next packet follows: the orthant lower bound and the joint anti-concentration input are the two open directions, TopLag/TriLag are audited separating cells, and a uniform-in-`L` proof is what O7 needs); item 7 **PASS** (O7 OPEN, E27 label kept, milestone 2 not claimed, exactly `epsilon = 1/20`, no new axiom/sorry/admit); item 8 **PASS with caveat** (counts pinned, every block failure fatal, no text parsing at all so no substring tests, non-vacuous; 15 further mutations tried, 5 killed, the 10 survivors all statement-level weakenings recorded in the review); item 9 **PASS with repair** (the O7 paragraph is accurate once "pair window" is read as the recorded `L >= 601` window, is labelled unaudited and upgrades no label; R-O7MP-1; this AUDIT-STATUS is added).>>

## 1. Item 1 - the exact statement and the decided ranges

The target attacks the route review's rank 5
([m2-route-review3-506.md](m2-route-review3-506.md) §3): decide
`(M0) u_g(7/8) < v_S(1/8)` at the two-run pair's inert upper side for
`L >= 601`. The note's §0 and ledger state, and my audit reproduces:

- the pair `S_L = A^{L+5}C` (`h = L+6`) and `g_L = A^{L+12} C A^{L-2} C`
  (`m = 2L+12 = 2h`), with `K_L = floor(L/25)`, `eta_L`, `B_L` and `n_L`;
- `(6.1)` holds at `n = n_L` for every `L in [4,2000] \ {465}` and at
  `L = 5000, 10000, 15000`; hence `(M0)` is false at every such `L >= 25`;
- `(6.1)` is refuted at `L = 465`, so `(M0)` holds there;
- at `L in [11,24]` only `(6.1)` is concluded (the upper box side is not
  inert), so `(M0)` is **not** decided there;
- the single-coordinate certificate is obstructed at `L = 20000`, so
  `(M0)` stays open for `L >= 2001` outside the pins.

The side conditions are checked. Theorem A needs `eta_L < p_g(w*)`, supplied
by Lemma 1 for `L >= 25`; the `(6.1)`-to-`(M0)` passage needs the inert upper
side; `465` is handled by the refutation, not by the certificate. The one
defect is that the paragraph headed "What remains open, exactly" and the
ledger omitted `[11,24]`, although Corollary C itself says only `(6.1)` is
concluded there. Repair R-O7MP-1 adds the range. The phrase "the pair window
for `(M0)` therefore starts at `L = 2001`" is correct for the recorded
`L >= 601` window only; it is narrowed in the same repair. (At `L in [4,10]`
the upper side is also inert and `(6.1)` holds, so `(M0)` is false there too;
the note does not claim it, which is an underclaim, not an error.)

## 2. Item 2 - theorems and lemmas

**Theorem A (one-coordinate extension).** Re-derived line by line. The box
`I = prod_w [p_g(w)-tau_w, p_g(w)+tau_w]` with `tau_{w*} = p_g(w*) - t` and
`tau_w = p_g(w) + eta_L` has lower sides `t` at `w*` and `-eta_L` elsewhere,
and upper sides `2p_g(w*) - t` and `2p_g(w) + eta_L`. Since
`|A(w)| <= eta_L` pointwise, the lower sides never bind; since
`t <= max_g A(w*) <= eta_L` and `p_g(w*) > eta_L`, the upper side at `w*` is
`>= 2p_g(w*) - eta_L > eta_L`, and elsewhere it is `>= eta_L`; so all upper
sides are inert and `A in I` iff `A(w*) >= t`. Both probabilities are then
the two hypotheses. The threshold need not be the exact quantile. Correct.

The closing sentence "`u_g(7/8) >= v_S(1/8)` and `(M0)` is false" relies on
the joint `u_g` of Lemma 3 of [x10-o7-sparse-506.md](x10-o7-sparse-506.md).
The maximum of a down-set need not exist: for
`P = {(0,0): 3/4, (1,-1): 1/8, (-1,1): 1/8}` the marginal `7/8`-quantiles are
`(0,0)` but the joint mass at `(0,0)` is `3/4` (the example recorded as
R-O7PQ-1 in [x10-o7-qpair-506-review.md](x10-o7-qpair-506-review.md)), so
`u_g` can lack a greatest element; R-O7SP-10 handled only `v_S`. Every
result actually proved in the note is the box statement `(6.1)`, which is
convention-free. Repair R-O7MP-4 records this in §0.

**Theorem B (the be certificate).** The four window types and the three
conditions match Theorems QT, CH and CERT of
[x10-o7-be-506.md](x10-o7-be-506.md) with R-O7BE-1--4: `d_lo` is a lower
bound for `mu_g - (6/5) sigma_g/sqrt(n) - mu_S` (upper `sigma` bracket and
`isqrt(n)`), `eps` an upper bound for `rho_g/(sigma_g^3 sqrt n)` (the
factor-2 step `rho <= 2 f sigma^2` and a lower `sigma` bracket), and `E` the
exact saddle exponent. The ranges: `[4,600] \ {465}` is Corollary SWEEP,
`[601,640]` and `5000` are the `--long` extension, which the be audit
independently reproduced (be review item 6). Not overclaimed.

**Corollary C.** The range is the union of the audited `[4,600] \ {465}`,
Theorem B at `[601,640]` and `5000`, and the verifier at `[641,2000]`,
`10000`, `15000`; the `465` sentence follows from the refutation of `(6.1)`
(`(6.1)` is necessary for `(M0)` false, so its refutation gives `(M0)`).
Correct.

**Theorem D.** Independently recomputed: at `L = 20000`, `d_lo <= 0` at
`w_1, B, A^L`, `d_lo > 0` and `E = 0.001739...` at `w_0`. Correct as a
statement about the certificate (not about `(6.1)`).

**Lemma 1.** The statement `eta_L (2L+12) < 1` for `L >= 25` is correct, and
the ratio argument is valid, but the proof mixed two block indexings
(`L = 25q+r` with `K_L = q` in the first sentence, `L = 25q-1` in the later
ones, so `L = 24` was called the end of block `q = 1` and `L = 49` of
`q = 2`). Repair R-O7MP-7 rewrites it with a single index `Q` for the block
`[25Q, 25Q+24]`. The statement is unchanged.

## 3. Item 3 - the exact computations

Packet verifier rerun (this branch, `ulimit -v 1500000`):

```
python3 docs/research/verify_506_x10_o7_m0pair.py          OK (8343 exact checks)   10.2 s
python3 docs/research/verify_506_x10_o7_m0pair.py --long   OK (303093 exact checks) 4m51s
```

Its `--long` peak RSS measured by `resource.getrusage` is `39212` KB, so the
"well under 1.5 GB" claim holds.

Independent recomputation, with my own code and the direct definition of
`P_d` (no recurrence, no shared function):

- `P_d` normalisation and exact mean `L/20 + 14d/15` for every `L = 2..40`,
  `d <= min(3,L)`;
- `G_d, G2_d` against a full enumeration of all `4^L` reads at `L = 3, 4`
  for every `d`;
- the `L = 4` window moments `mu_g, mu_S, e2_S` against the full read law of
  both truths, and `Var_S > 0`;
- `Phi_lower(6/5) = 9706129/10981250`, and `(100/251)^2 * 2 pi < 1` from
  `pi < 22/7`;
- the certificate at **every** `L = 4..2000` and at `5000, 10000, 15000,
  20000`: exactly `465` fails on `[4,600]`, none of `601..2000` fails, the
  three pins certify, and all four windows fail at `20000`;
- the two pinned rows, parsed exactly from the note's table:
  `601 w_0 805 107062` and `640 w_1 94831 102093`;
- the inert upper side `59^{L-K-1}(2L+12) < 56^L` for every `L = 25..2000`.

My audit verifier prints `OK (19964 exact checks)` by default and
`OK (20030 exact checks)` with `--long --mutations`, the latter at `46940`
KB peak RSS.
No displayed value of the note disagrees with my computation.

## 4. Item 4 - imports

Every import was read at its repaired scope:

- Lemma 3 of [x10-o7-sparse-506.md](x10-o7-sparse-506.md) with R-O7SP-9
  (the inert upper side is a hypothesis) and R-O7SP-10 (the `v_S`
  convention); the `u_g` side is the inherited convention issue of
  R-O7MP-4.
- The exact range `[4,464] u [466,600]` and the failure at `465`
  ([x10-o7-anti2-506.md](x10-o7-anti2-506.md),
  [x10-o7-anti3-506.md](x10-o7-anti3-506.md),
  [x10-o7-anti6-506.md](x10-o7-anti6-506.md)); my independent sweep proves
  `(6.1)` at every `L in [4,600] \ {465}` by the be certificate and fails at
  `465`, corroborating the range by a different route.
- The per-read closed forms ([x10-o7-mw-506.md](x10-o7-mw-506.md) Lemmas
  3.3, 4.1-4.3, R-O7MW-4 restoring `1/|x|` in the variance), validated
  against full read enumeration at `L = 3, 4`.
- The be certificate with R-O7BE-1--4 (the `Phi/eps` hypothesis, the `(M0)`
  direction, the numeric displays, the `[D]` block description).
- `(H-cov)` for `L >= 20000` ([x10-o7-quant-506.md](x10-o7-quant-506.md)
  Theorem HC, audited R-O7Q-1--R-O7Q-7; the repairs do not change HC).
- The mean-shift barrier ([x10-o7-qpair-506.md](x10-o7-qpair-506.md)
  Theorem 4.3, R-O7PQ-1--5).
- Theorem J2 of [x10-o7-joint-506.md](x10-o7-joint-506.md) (R-J2: the proved
  statement is about the product law) and Corollary S4 of
  [lemmaw-saddle-506.md](lemmaw-saddle-506.md) - both scoped `L >= 10^5` in
  their proved parts (R-O7MP-2, R-O7MP-3).

No claim removed by an earlier audit is reintroduced: Theorem Q is used
only as an explicitly open implication, Corollary M0-7 stays withdrawn
([x10-o7-m0-506.md](x10-o7-m0-506.md) §5 R-O7M0-8), the coordinatewise
maximal vector is not used as a witness (R-O7PQ-1), Theorem P is not used,
and `(H-cov)` is used only as a refuted hypothesis. The one defect is
provenance: §1 attributed `(JC)` to Theorems D1-D2 of anti2, whereas `(JC)`
is immediate from `|F_w| <= eta_L` and is Lemma 2.1 of
[lemmaw-chern-506.md](lemmaw-chern-506.md) (audited), which anti2 uses at its
own scope. Repair R-O7MP-5.

## 5. Item 5 - the failed approaches

All five are recorded in §8 and used in no proof or verifier block:

- the marginal lower bound at `u_g(w,7/8)` as a `(M0)` certificate (invalid:
  the joint `S`-mass is at most each marginal);
- the pair form of Theorem Q `(M1) => (M0)` (general form refuted
  R-O7TQ-4--R-O7TQ-8, pair form open; the mean-shift barrier explains where a
  box witness can exist);
- the `(H-cov)` second-moment route (refuted for `L >= 20000`);
- the Hellinger/TV route (closed for `L >= 10^5`);
- the product-of-marginals comparison (obstructed for `L >= 10^5`).

The last two had their scopes missing; repairs R-O7MP-2 and R-O7MP-3 add
them. No failed approach is silently used: the verifier uses only the be
certificate, the exact moments and the box identity.

## 6. Item 6 - the recommended next packet

(a) a multi-coordinate lower-orthant bound at `L = 20000`, where Theorem D
obstructs the single-coordinate route; (b) a box witness at moderate `B`,
for which the span-`L` aggregated cells are the known separating ones
(Theorem TopLag of [psound-lag-506.md](psound-lag-506.md), Theorem TriLag of
[psound-triple-506.md](psound-triple-506.md), both audited); (c) a
uniform-in-`L` proof, which is what O7 needs. Each follows from the proved
facts: (a) and (c) from Theorem D and the open statement, (b) from the
recorded separation. The parenthetical "span-`L`" is loose (the top-lag cell
is at lag `L-1`, the triple at `(0,1,L-1)`), but the cited theorems do
separate the pair.

## 7. Item 7 - scope

O7 is stated **OPEN** in the Status, §6 and the ledger; E27 keeps its label;
milestone 2 is not claimed; exactly `epsilon = 1/20` is used throughout and
no other noise rate is considered; no new `axiom`, `sorry` or `admit` is
introduced (searched in the note and both verifiers). No general lower bound
is claimed.

## 8. Item 8 - the verifier

Rerun: `OK (8343)` default, `OK (303093)` `--long`. The per-block counts are
asserted (`expected_blocks`), the total is asserted, and every `check` raises
`SystemExit` on failure, so every block failure is fatal. There is no text
parsing at all - the verifier reads no file - so there are no substring tests;
all pins are exact `Fraction` comparisons. It is non-vacuous: the sweep, the
pins, the `L = 4` moments and the joint-law block all test computed values.

Fifteen further mutations, each applied once to a copy of the packet
verifier and run (my audit verifier's `--mutations`, block `[J]`):

Killed (5): `m1` eps factor 2 dropped; `m6` recurrence coefficient
`59 -> 58`; `m12` the `B` g-profile changed with the sum preserved; `m14`
`Phi_lower` shifted; `m15` the total count off by one.

Survived (10), all statement-level weakenings: `m2` sigma upper bracket
replaced by the lower one; `m3` the `E >= 21/10` threshold weakened to
`E > 0`; `m4` the `L = 24` failure assertion removed; `m5` the `G` pin
weakened to nonzero; `m7` the joint-equals-marginal identity weakened to a
tautology; `m8` `|T(g)| = L+2` weakened to `>= L+1`; `m9` the `[D]` `E` pin
weakened; `m10` the upper direction of the sqrt bracket dropped; `m11` the
block-end `L = 49` assertion removed; `m13` the sweep failure assertion
removed.

The killed mutations are exactly those whose change reaches a pinned value
or the total count; the survivors are all assertion weakenings with no
backstop - the same pattern recorded in R-O7M0-7 and in the qpair audit
(R-O7PQ item 7). No contradiction of the note's claims; it is a coverage
caveat, not a wrong result.

## 9. Item 9 - the gap-map update

The new O7 paragraph is labelled "unaudited" and upgrades no label. Its
statements (the box construction, the pins, the `[4,600] \ {465}` range, the
three further pins, `465`, `[11,24]`, the `L = 20000` obstruction, the open
routes, O7 OPEN, E27 label) are accurate. One phrase needs reading: "the
pair window is now `L >= 2001`" is true for the recorded `L >= 601` window
only, `[11,24]` being undecided for `(M0)` (R-O7MP-1). Following the
repository convention I left the historical packet paragraph in place and
recorded the correction in the AUDIT-STATUS added below it.

## Repairs (R-O7MP-n)

All applied in [x10-o7-m0pair-506.md](x10-o7-m0pair-506.md) on this audit
branch, each with a dated note in its §9.

**R-O7MP-1 (2026-12-21).** `L in [11,24]` is undecided for `(M0)` (only
`(6.1)` is concluded, the upper box side not being inert) and was missing
from "What remains open, exactly" and the ledger. Added; "the pair window
starts at 2001" is narrowed to the recorded `L >= 601` window.

**R-O7MP-2 (2026-12-21).** Corollary S4 of the saddle note is `L >= 10^5`;
the Hellinger/TV closure is scoped accordingly in §5 and §8.

**R-O7MP-3 (2026-12-21).** Theorem J2 of the joint note is `L >= 10^5` in
its proved part (J2(b)); the finite table is `L = 4..8` (J2(a)). Scoped in §5
and §8.

**R-O7MP-4 (2026-12-21).** The joint `u_g` maximum need not be attained (the
qpair review's observation; R-O7SP-10 handled only `v_S`). A remark in §0
records that every result here is the convention-free box statement
`(6.1)`.

**R-O7MP-5 (2026-12-21).** `(JC)` is immediate from `|F_w| <= eta_L` and is
Lemma 2.1 of [lemmaw-chern-506.md](lemmaw-chern-506.md) (audited), not
Theorems D1-D2 of anti2. Citation corrected in §1.

**R-O7MP-6 (2026-12-21).** §0 said the companion verifier checks the inert
upper side for every `L >= 25`; it checks the pinned block ends and the
end-to-end ratio, and Lemma 1 proves the rest. Narrowed.

**R-O7MP-7 (2026-12-21).** Lemma 1's proof mixed two block indexings
(`L = 25q+r` with `K_L = q`, and `L = 25q-1`); rewritten with one index.
The statement is unchanged.

## Independent verification

- `python3 docs/research/verify_506_x10_o7_m0pair_audit.py`:
  `OK (19964 exact checks)`, 3m05s, 47 MB peak (also under
  `ulimit -v 1500000`); `--long --mutations`:
  `OK (20030 exact checks)`, 6m41s, `46940` KB peak.
- `python3 docs/research/verify_506_x10_o7_m0pair.py`:
  `OK (8343 exact checks)`; `--long`: `OK (303093 exact checks)`,
  `39212` KB peak.
- `python3 docs/research/verify_506_m2_gap_map.py`: OK after the
  AUDIT-STATUS.
- `python3 scripts/check-research-docs.py`: passes.

## Scope

Exactly `epsilon = 1/20` throughout. No new axiom, `sorry` or `admit`. No
claim removed by an earlier audit is reintroduced. O7 stays **OPEN**; E27
keeps its label; no leaf upgraded; milestone 2 not claimed complete.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O7MP-1--R-O7MP-7** (applied on this audit branch); the box extension is correct, the pins and both sweeps are independently reproduced, the obstruction at `L = 20000` is exact, the imports are at their audited scopes, the verifier is exact and fatal but has recorded statement-level mutation survivors, and O7 stays **OPEN**, E27 keeps its label, no leaf upgraded, milestone 2 not complete, exactly `epsilon = 1/20`.
