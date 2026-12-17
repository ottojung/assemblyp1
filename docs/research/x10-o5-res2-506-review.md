# Independent audit of the O5 res2 packet: majority-margin reduction, far/near coupling and `RES''` witnesses (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O5, slice `B = L`)

Status: **independent audit, PASS with repairs R-A1--R-A6** (repairs applied on
this audit branch). The universal O5 statement stays **OPEN**; no leaf is
upgraded; no general lower bound is claimed; no milestone completion is claimed.

Session 50, 2026-12-17, branch `research/506-s50-o5resaudit-20261217`, based on
`origin/optimal-noisy` (merged into the packet branch
`research/506-s50-o5res-20261216` at tip `f7315d94`).

Audited: [x10-o5-res2-506.md](x10-o5-res2-506.md),
[x10-o5-res2-506.md](x10-o5-res2-506.md)'s verifier
[verify_506_x10_o5_res2.py](verify_506_x10_o5_res2.py), and the O5 progress
entry of [m2-gap-map-506.md](m2-gap-map-506.md).

Audit verifier: [verify_506_x10_o5_res2_audit.py](verify_506_x10_o5_res2_audit.py)
(my own, 396 exact checks, no code shared with the packet verifier; 7 s and
16 MB peak RSS, far below the 2 GB cap).

Method (independent of the packet's). In `Z`-coordinates the read is a product
measure, `P[Z[t] = S[p+t]] = 19/20`, `P[Z[t] = b] = 1/60` otherwise. A hit at
origin `o` is the same as a run of 16 consecutive positions matching the
shifted truth `d_o(t) = S[p+t-o]` on `[o-15, o+15]`; I compute the hit and joint
probabilities with integer run DPs over `60^span` (no Aho-Corasick, no shared
code), `F_J` from its defining event with a delayed-decision DP, and the
`R`-profile from the literal `K`-product definition. Every DP is validated
against brute-force enumeration at generalised window length `K = 2, 3, 4`
before it is used at `K = 16`.

## Verdicts

| item | verdict |
|---|---|
| 1. classification of `RES'` and reductions of named classes | **PASS with repairs** R-A5, R-A6 |
| 2. Lemma 4.1 (far/near coupling) and its constant | **PASS with repair** R-A4 |
| 3. the four exact `RES'` witnesses and `RES''` | **PASS with repairs** R-A1, R-A2 |
| 4. no universal gate/majority dichotomy as a certificate | **PASS with repair** R-A3 |
| 5. the two pre-commit bugs | **PASS** (both absent from the committed code) |
| 6. imports at audited scopes; `res2` naming | **PASS** |
| 7. failed approaches; scope | **PASS with repair** R-A3 |
| 8. the packet verifier (217 checks) | **PASS with a recorded non-vacuity caveat** |

All exact values of the note reproduce on my independent code: `p_loc`, `S(25)`,
`T`, the `R` of all nine candidates, their `S_sum`, `S_near`, `S_far`,
`J_near`, `Sig0`, `P0l`, `Phi` and `Pupper`, the `F`/`Fclean` thresholds, and
the union conditions. No mathematical error is found; the repairs are textual
narrowings.

## Repairs (2026-12-17)

* **R-A1 (displays).** `XGEN` `Pupper = 1.042226536...` rounds to `1.042227`
  (the note printed `1.042226`, a truncation); `4000 Phi^2` on `R4050` is
  `169.368812...` (the note printed `169.4...`, a one-decimal display). No
  decision changes.
* **R-A2 (`RES''` nonemptiness).** The four witnesses lie in `RES' \ RED`
  with the gate undecided (`P0l <= 1/3 < Pupper`). Membership in
  `RES'' = RES' \ RED \ {P <= 1/3}` needs `P > 1/3`, which is **not proved**
  for any witness; the note's "nonempty (the four witnesses)" is narrowed.
  `RES''` nonemptiness stays open.
* **R-A3 (dichotomy wording).** The witnesses refute the majority certificate
  (`Phi <= 0` exactly) and leave the gate certificate undecided; they do not
  refute a gate/majority dichotomy (that would need `P > 1/3`). "refuted as a
  certificate claim" is narrowed to "not established". This concerns the
  certificate only: O5 is unchanged and stays OPEN.
* **R-A4 (Section 4 gloss).** The proved constants are `S_far < 0.5673` and
  `S_near > 0.1030` (sharply `> p_loc - 1/10 - 0.5673 = 0.102921...`); the
  prose values `0.5672` and `0.1031` do not follow and are replaced.
* **R-A5 (symmetry wording).** `S_sum` and `Phi` are exactly equal on
  `R6050`/`R8030` and on `R4050`/`R6030`; on the tested grid the exact value
  depends only on `a + g`. That is an observation, not a proof, and not an
  "`A/G`-run swap"; the description is narrowed.
* **R-A6 (dominance-door threshold).** A dominance-door `RES'` member needs
  `R - S_sum > 3/8 - S_sum(S_25) = 0.038688...`, not `>= 0.04`; the printed
  `0.04` was rounded up.

## 1. Classification of `RES'` and the reductions of named classes

`RES'` is Definition 6.1 of [x10-o5-res-506.md](x10-o5-res-506.md):
`S` at `B = L`, `L >= 400`, `S in SING \ H^(16)`, `R(S) > 3/8`, ARC fails, and
the general `SPLITF'`/`SPLITCLEAN'` conditions fail. The note's classification
by the two routes' statistics is correct and matches the res packet: the gate
route needs `P <= 1/3` by (I-GATE); the majority route needs `Phi > 0` plus the
union condition by (I-RES-CERT) (Theorem 3.1 of the res note, whose exact
statement I re-read: `2 L (u+2) Phi^2 >= ln L + (u+3) ln 2` at `n = 4L(u+2)`,
`C_0 <= 6 x 10^8`).

* **Lemma 3.1 (dominance).** `Phi = p_loc - S_sum - 1/10` and `p_loc` is a
  constant: `p_loc = P[hit at 0] = (19/20)^16 (7/4)` for **every** truth at
  every `L >= 31` (my independent closed form; the run DP's match probability
  at origin 0 is `19/20` at every position regardless of `S`). Hence
  `S_sum(S) <= S_sum(S')` gives `Phi(S) >= Phi(S')`, and
  `2L(u+2)Phi^2` is increasing in `Phi > 0`: the proof is correct.
* **Dominance instance.** `S_sum(R4030) = 0.309881... <= S_sum(S_25) =
  0.336312...` exactly (recomputed; `S(25)` equals the audited
  `214234406872718773040899/637009920000000000000000`). The family certificate
  used is the far packet's `k = 25 <= 126` at every `u >= 3`, whose exact `u`
  threshold at `k = 25` is `0` after R-O5F-2, so `u >= 3` is at the audited
  scope. `R4030` is not in `RES'` (`R = 0.318788... <= 3/8` exact), and it is
  independently in the audited `R <= 3/8` piece (I-GEN); the note says both.
* **`RED` (Definition 3.2).** `Phi > 0` plus the union condition at an explicit
  `u >= 3` is exactly the hypothesis of (I-RES-CERT), so slice `(P-sound)`
  holds on `RED` with `C_0 <= 6 x 10^8`. Exact members (recomputed):
  `R4050`, `R6030` at `Phi = +0.205772...` and `R6050`, `R8030` at
  `Phi = +0.051204...`; `4000 Phi^2 = 169.368...` and `10.487...` against
  `ln 400 + 6 ln 2 < 10.151` (my own atanh-series brackets, 80 terms).
* **The four `RED` members are in `RES'`.** All are `SING` with `c* = C` at
  `p = a`, primitive, outside `H^(16)` (repeated `A^16`), with `R > 3/8`
  (`0.475977`/`0.475977`/`0.633165`/`0.633165`), adjacent runs `(15,0)`/`(0,15)`,
  longest `A`/`G` runs below `292 = M(15,0) = M(0,15)` (re-derived:
  `F(291) > 1/3 >= F(292)`), `W_15 = A^15 C`, `W_0 = C G^15`,
  `F(maxA)F(maxG) > 1/3`, and `SPLITCLEAN'` vacuous.
* **Gate-fail classes.** On `R6050`/`R8030`, `P >= P0l = 0.334418.../0.334421...
  > 1/3` exactly (the lower bound `P_0 >= p_loc - Sigma0` of the res note's
  Theorem 3.1 proof, with `P >= P_0`), so the gate's hypothesis provably fails
  there. Correct.

## 2. Lemma 4.1 (coupling)

The proof is correct: `P0l = p_loc - Sig0 > 1/3` gives `Sig0 < p_loc - 1/3`;
subtracting `J_near >= 0` and dividing by `p_loc > 0` gives
`S_far < (p_loc - 1/3 - J_near)/p_loc <= (p_loc - 1/3)/p_loc`. The constant is
`0.567224156... < 0.5673` exactly (`p_loc = 0.770221670140...`). The
contrapositive (`S_far >= 0.5673` implies `P0l <= 1/3`) and the second sentence
(`S_sum >= 0.6703 > p_loc - 1/10` and `S_far < 0.5673` give `S_near > 0.1030`)
are correct arithmetic. The bound is on the proved lower bound `P0l`, not on
the true `P`: the note states it that way. The six coupling instances
(`FAM25`, `R4030`, `R4050`, `R6030`, `R6050`, `R8030`) all have `P0l > 1/3`,
`S_far` below the exact bound and below `0.5673`, recomputed exactly. The
Section 4 prose constants `0.5672`/`0.1031` are repaired by R-A4; the lemma's
own constants are correct.

## 3. The four exact `RES'` witnesses and `RES''`

Recomputed independently, in exact arithmetic, for
`X8050 = A^80 C G^50 T^269`, `X10030 = A^100 C G^30 T^269`,
`X6080 = A^60 C G^80 T^259`, `XGEN = A^80 C G^80 T^239`:

* all four are `SING` with `c* = C` at `p = a`, primitive, outside `H^(16)`;
* `R = 0.790353/0.790353/0.868947/1.026135 > 3/8` (exact values, 6-decimal
  agreement);
* ARC fails (`(15,0)`/`(0,15)` with longest runs `<= 100 < 292`);
  `SPLITF'` fails (`F(maxA)F(maxG) > 1/3`: `F(80)F(50)`, `F(100)F(30)`,
  `F(60)F(80)`, `F(80)^2` all checked exactly); `SPLITCLEAN'` vacuous;
  hence all four are in `RES'`;
* the majority margin is absent: `Phi = -0.103364376...` (`X8050` and
  `X10030` exactly equal), `-0.180648523...`, `-0.335216818...` (all `<= 0`),
  so no union condition at any `u` can hold;
* the gate is undecided by every proved bound: `P0l =
  0.215366/0.215369/0.155840/0.036788 <= 1/3` and the best proved upper bound
  `Pupper = p_loc + S1 = 0.988952/0.988955/1.006710/1.042227 > 1/3` (R-A1 for
  the last), with `S1 = S_sum - Sig0`.

`RES''` (Definition 5.1) is exactly defined as a set difference of defined
classes. **Nonemptiness is not proved**: the witnesses are in `RES' \ RED`,
but whether they lie in `{P <= 1/3}` (and hence are excluded from `RES''`) is
exactly the open question `P > 1/3`; only `P0l <= 1/3 < Pupper` is known. The
note is narrowed by R-A2. It claims no wrong accepted output, and none is
exhibited: correct.

## 4. No universal gate/majority dichotomy

The four witnesses prove that the majority certificate fails (`Phi <= 0`) and
that the gate certificate is not decided by any proved bound. They do **not**
refute the dichotomy (that needs `P > 1/3` on a witness, which is open). The
note's "refuted as a certificate claim" is narrowed by R-A3 to "not
established". This is a statement about the two certificates only: it does not
touch O5, and the note says O5 stays OPEN.

## 5. The two pre-commit bugs

* **`F_J` end-decision `b0`/`b1` swap.** The committed end decision is
  `if act: tot_le1 += b0` else `tot_le1 += b0 + b1`, which is correct: a
  pending `c*` that is `J`-active moves `found 0 -> 1` (still `<= 1`, counted in
  `b0`) and `found 1 -> 2` (not counted). The swap is absent. My independent
  `F_J` agrees at every checked threshold, and a simulated swap makes 4 of the
  packet's own checks fail, so both the code and its test are sound here.
* **Joint-DP window off-by-15.** The committed scan is
  `[min(0,s)-15, max(0,s)+15]`. Origin `0` can only register at `t in [0,15]`
  and origin `s` at `t in [s,s+15]`, so the low end is 15 positions wider than
  needed; each extra position multiplies numerator and denominator by exactly
  `60`, so the value is unchanged (confirmed: extending the scan by another 15
  changes no check). The committed joint values agree exactly with my
  independent joint DP on all 60 near offsets for all ten words. No off-by-15
  error remains in the committed values.

## 6. Imports at audited scopes; naming

Every import of Section 1 is a statement of an audited note, and the repaired forms are the ones used: (I-GATE) uses the R-O5V-1 repaired abstention bound `3 x 2^{-(u+2)}`; (I-RES-CERT) the R-O5R-1--4 repaired Theorem 3.1; (I-GEN) the R-O5G-1 repaired `RES'`; (I-NEXT-U) the R-O5N-1--4 repaired Lemma 2.1; (I-Z) the mass note Section 2 as audited; (I-R) the anchor-su definitions and lemmas as audited; (I-P0B) the res note Section 4. The far and gate ranges are used only where their audits leave them valid: the family at `k = 25` (R-O5F-2 threshold `0`, so every `u >= 3`), and
[x10-o5-gate-506.md](x10-o5-gate-506.md) is cited only for the `k >= 133` gate route, which R-GATE-1 (a float display) does not change. No claim of the far or gate packet is used in a repaired-away form.

Naming is consistent: the note is `x10-o5-res2-506.md`, the verifier
`verify_506_x10_o5_res2.py`, and the gap map cites both. The Dec 15
[x10-o5-res-506.md](x10-o5-res-506.md) and
[verify_506_x10_o5_res.py](verify_506_x10_o5_res.py) are untouched by the
packet commit (`git show --stat f7315d94` adds only the two new files and the
gap-map paragraph).

## 7. Failed approaches and scope

The ledger's failed approaches match the note: the exact `P_0`/cyclic trace for
generic `RES'` words (family-specific per-origin reduction; consistent with
[x10-o5-next-506.md](x10-o5-next-506.md) Section 5), `P <= 1/3` on the
witnesses (best upper bound stays above), and dominance-door `RES'` members in
the `(a,g)` grid (threshold repaired by R-A6). The dichotomy entry is repaired
by R-A3. Scope is correctly stated: O5 OPEN, the O5 label unchanged, no
milestone completion, no general lower bound, exactly `eps = 1/20`, slice
`B = L`, `L >= 400`.

## 8. The packet verifier

Rerun: `217 checks, 0 failed`, `OK` (22 s, 16 MB). Its checks are exact
(`Fraction`/integer, rigorous log brackets) and non-vacuous for the read model,
`F_J` and the union arithmetic: perturbing `p_loc`, the union threshold or the
`F_J` end decision makes checks fail (1, 5 and 4 failures respectively in my
mutation runs). **Caveat:** the `[D2]`/`[E]` checks are inequality-based and do
not pin the exact displayed values - a neighbouring witness word
(`G^50 T^269 -> G^49 T^270`) and `M150 = 292 -> 291` pass all 217 checks. The
displays themselves are correct (they are pinned by my audit verifier), so
this is a coverage caveat, not a false claim.

## What is not checked

The all-`L` arguments are checked as proofs on paper, not machine-checked; the
imported statements ((I-RES-CERT), (I-GATE), (I-GEN), (I-Z), (I-R), ...) are
taken at their audited scopes, not reproved. No Lean is involved. The exact
`P` and `B_r` of the witnesses stay open, as the note says.

Overall for merge into `optimal-noisy`: **PASS with repairs** R-A1--R-A6 (applied on this audit branch); every packet item passes after the repairs and the universal O5 statement stays **OPEN**.
