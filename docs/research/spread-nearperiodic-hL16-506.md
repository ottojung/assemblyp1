# h=L spread near-periodic: class extension of hL12/hL13 full-law separation and signed exact-match certificate to all 6 L=8 all-lag collision pairs (finite-sample certificates) (#506 M2)

Status: research note; not audited; not Lean-checked. 2027-01-02, written
against `origin/optimal-noisy` (packet branch
`research/506-s51-spread-nearperiodic-hL16-20270102`). It is one concrete
follow-up step to
[spread-nearperiodic-hL15-506.md](spread-nearperiodic-hL15-506.md) and
[spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md). hL12 proved
full noisy read-law separation for the single hL11 witness pair
`P1 = (ACAGTCTG, ACTGTCAG)` and hL13 gave a known-candidate O(L) signed
exact-match Hoeffding certificate for that same pair. hL15 extended the
hL14 order-2 obstruction / contiguous-order-3 separation boundary to all 6
hL11 `L=8` balanced-primitive all-lag pair-collision classes but explicitly
left "no full-law identity/separation claim for the 5 new pairs" and no
hL13-style certificate for them. This note closes that explicit class gap:
for every one of the 6 pairs the full noisy read laws are separated with the
same explicit constants as hL12, and the hL13 known-candidate signed
exact-match O(L) separator has the same explicit gamma and Hoeffding
certificate. The full-law separation is already logically implied for these 6
pairs by the hL15 order-3 mean separation (different expectations force
different laws); this note records the direct full-law constants/witnesses.
This is a finite class certificate only: it does not give a blind/uniform M2
algorithm, does not compare to `N*(B,L,delta)`, does not lift to larger `L`,
and does not rule out other blind statistics. No merged note is edited, no
leaf label is changed, and milestone 2 is not claimed.

Scope lock (M2): exactly `epsilon = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output.
No other noise rates. No closure claim.

Labels: **[proved]** (proved here / direct finite-exact check),
**[numerical]** (none), **[open]**.

Companion verifier:
[verify_506_spread_nearperiodic_hL16.py](verify_506_spread_nearperiodic_hL16.py)
(stdlib only; `python3 -I`; exact integer/Fraction arithmetic; exhaustive
`4^8` full-law/mean cross-check for every pair; `--mutate` flips one
assertion and exits 1).

## Question

hL15 left open / unrecorded for the 5 new L=8 all-lag collision pairs:
explicit full-law separation constants (hL12 shape) and the known-candidate
signed exact-match O(L) Hoeffding certificate (hL13 shape). Are all 6 pairs
separated at full-law level with explicit constants, and does the hL13
certificate extend to the whole class?

## Setup (inherited)

Alphabet `Sigma = {A,C,G,T}`, `|Sigma|=q=4`, circular strings of length
`L=h=8`. A read is `Y_j = S_{R+j}` with `R` uniform on `Z_L`, iid symmetric
substitution `epsilon=1/20`. The estimator receives neither `h` nor `B`.

Symmetric channel: `f_x(a)=P(Y_j==x|S_j=a)=19/20` if `x==a` else `1/60`.
[proved, hL8 Lemma 1.] Exact one-read law

```
P_S(y) = (1/L) * sum_{r=0}^{L-1} prod_{j=0}^{L-1} f_{y_j}(S_{r+j})
       = W_S(y) / (L * 60^L),   W_S(y) := sum_{r=0}^{L-1} 57^{m(r,y)},
m(r,y) := #{j in Z_L : y_j == S_{r+j}},   L*60^L = 8*60^8 = 1343692800000000.
```

[proved by substitution.]

## 1. The full L=8 all-lag collision class (inherited, rechecked)

The 6 non-rotation balanced-primitive all-lag pair-collision classes from hL11
Proposition 5 are (representatives):

```
P1: S1a = ACAGTCTG,  S1b = ACTGTCAG
P2: S2a = ACATGCGT,  S2b = ACGTGCAT
P3: S3a = ACGCATGT,  S3b = ACGTATGC
P4: S4a = ACTCAGTG,  S4b = ACTGAGTC
P5: S5a = AGATCGCT,  S5b = AGCTCGAT
P6: S6a = AGCGATCT,  S6b = AGCTATCG
```

For every pair `(Sa,Sb)`: `L=8`, histogram `(2,2,2,2)`, `D_eff=6=3L/4`,
primitive, non-rotation, and `m(d,Sa)=m(d,Sb)` for every `d in {1,...,7}`
(all-lag cross-symbol pair-count mean matrices collide). [proved by hL11
Prop 5; rechecked by verifier.]

## 2. Full-law separation for the whole class (proved)

**Proposition 1 (class full-law separation, explicit constants).** [proved,
exhaustive exact computation over `4^8` reads for every pair]

For every pair `(Sa,Sb)` in `P1..P6`, `P_{Sa} != P_{Sb}` as distributions on
`Sigma^8`. Moreover the exact separation profile is identical across the class:

- `32080` read strings have `W_{Sa}(y) != W_{Sb}(y)`, `33456` have equality;
- the maximum absolute numerator difference is `111360564224000`, attained at
  `y0 = Sa` (the exact source string);
- at `y0 = Sa`,
  ```
  W_{Sa}(Sa) = 111429167674504,
  W_{Sb}(Sa) = 68603450504,
  P_{Sa}(Sa) = 13928645959313 / 167961600000000,
  P_{Sb}(Sa) = 8575431313    / 167961600000000,
  P_{Sa}(Sa) - P_{Sb}(Sa) = 108750551 / 1312200000.
  ```

By the same channel/start symmetry (and verified exhaustively),
`P_{Sa}(Sa)=P_{Sb}(Sb)` and `P_{Sa}(Sb)=P_{Sb}(Sa)` for every pair.
[proved by exhaustive exact integer arithmetic; verifier checks every pair.]

**Relation to hL15.** hL15 already implies full-law separation for all 6 pairs
indirectly, because its Proposition 2 gives a contiguous-order-3 statistic with
different expectation under `Sa` and `Sb` for each pair; identical
distributions would force identical expectations. Proposition 1 makes the
separation explicit at full-law level with the hL12-style constants.

## 3. Known-candidate signed exact-match certificate for the whole class (proved)

Define the signed exact-match indicator

```
g_{a,b}(Y) := [Y == Sa] - [Y == Sb]  in  {-1, 0, 1}.
```

**Computability.** Evaluating `g_{a,b}(Y)` compares the length-`L` read to the
two candidate strings: at most `2L = 16` character comparisons, `O(1)`
auxiliary memory. This is `O(L)` per read and `O(nL)` total for `n` reads,
word-RAM. [proved by definition.]

**Exact separation constants.** [proved] For every pair `(Sa,Sb)` in `P1..P6`,

```
E[g_{a,b} | Sa] = P_{Sa}(Sa) - P_{Sa}(Sb) =  108750551 / 1312200000 =: gamma,
E[g_{a,b} | Sb] = P_{Sb}(Sa) - P_{Sb}(Sb) = -gamma,
gamma ~ 0.082876505868.
```

(Exhaustive cross-check: summing `g_{a,b}(y) * W_S(y) / (L*60^L)` over all
`4^8` read strings gives the same means for every pair.) [proved.]

**Assumption (known-candidate subclass).** The true source is in `{Sa,Sb}` and
both candidate strings are given. This is a restriction; the M2 estimator does
not receive `h` or `B`, and this note does not remove the known-candidate
assumption.

Let `Y_1,...,Y_n` be iid reads and `G_n := (1/n) * sum_{i=1}^n g_{a,b}(Y_i)`.
**Decision rule:** declare `Sa` if `G_n > 0`, else declare `Sb`.

**Hoeffding certificate.** [proved] Since `g_{a,b}(Y_i) in [-1,1]` has range 2
and `E[g_{a,b}|Sa]=gamma`,

```
P_{Sa}(G_n <= 0) <= exp(-n * gamma^2 / 2),
P_{Sb}(G_n >= 0) <= exp(-n * gamma^2 / 2).
```

For `0 < delta <= 1/8`, using the rational bound `ln(8) <= 52/25`,
it suffices that

```
n >= 2 * (52/25) / gamma^2 = 550998028800000000 / 909744795600277
  = 605 + 601073797200185/909744795600277,
```

so `n = 606` reads suffice for `delta <= 1/8`. The Hoeffding error bound at
`n=606` is `<= exp(-606 * gamma^2 / 2) < 0.124786 < 1/8`; `n=605` does not
satisfy this rational sufficient condition. [proved by exact rational
arithmetic plus the rational upper bound for `ln(8)`.]

## 4. Boundary / what this does NOT prove

- This is a **known-candidate two-element** certificate per pair (candidate
  identities used by the statistic/decision rule). It is not a blind/uniform
  M2 selector.
- No comparison to `N*(B,L,delta)` is made (and `N*` is not computed here).
- No uniform-in-`B` / uniform-in-`L` / unknown-length claim.
- No parametric family lift.
- No blind O(L) separator without candidate knowledge.
- No lower bound against all O(L) statistics.
- The identical constants across all 6 pairs are an observed exact fact in this
  finite class; no general symmetry theorem is claimed.
- No M2 closure.

## Boundary

- [proved] For every one of the 6 hL11 L=8 balanced-primitive all-lag
  pair-collision pairs, the full noisy read laws differ, with identical
  explicit profile: 32080/65536 strings differ, max numerator difference
  `111360564224000` at `y0=Sa`.
- [proved] For every such pair, the known-candidate signed exact-match
  statistic `g_{a,b}(Y)=[Y==Sa]-[Y==Sb]` is O(L)-computable and has exact mean
  gap `gamma=108750551/1312200000`.
- [proved] The known-candidate decision rule (`G_n>0 => Sa`, else `Sb`) has
  Hoeffding error `<= exp(-n*gamma^2/2)`; `n=606` reads suffice for
  `delta<=1/8`.
- [open] Fully blind/unknown-candidate O(L) separator for any of these pairs
  (no pair-specific calibration) within M2 budget, compared to `N*(B,L,delta)`.
- [open] Parametric larger-L family lift of this class/boundary
  (hL12/hL15 recommendation ii).
- [open] No all-L / all-B uniform claim; no lower bound against all O(L) blind
  statistics; no milestone 2 closure.

## Evidence

- `python3 -I docs/research/verify_506_spread_nearperiodic_hL16.py` (prints
  `verify_506_spread_nearperiodic_hL16: OK`; `--mutate` flips one assertion and
  exits 1).
- `python3 scripts/check-research-docs.py` passes (to be run).

## References

- [spread-nearperiodic-hL15-506.md](spread-nearperiodic-hL15-506.md)
- [spread-nearperiodic-hL14-506.md](spread-nearperiodic-hL14-506.md)
- [spread-nearperiodic-hL13-506.md](spread-nearperiodic-hL13-506.md)
- [spread-nearperiodic-hL12-506.md](spread-nearperiodic-hL12-506.md)
- [spread-nearperiodic-hL11-506.md](spread-nearperiodic-hL11-506.md)
- [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)

## Ledger

**Question:** Do the hL12 full-law separation constants and the hL13
known-candidate signed exact-match O(L) Hoeffding certificate extend from pair
P1 to the full `L=8` balanced-primitive all-lag pair-collision class (all 6
hL11 pairs)?

**Result:** Yes, finite class certificate (no closure claim). (A) [proved,
hL11 precondition rechecked] The 6 pairs `P1..P6` are exactly the
balanced-primitive non-rotation all-lag pair-collision classes at `L=8`.
(B) [proved] For every pair, the full noisy read laws differ with identical
profile: `32080/65536` strings differ, max numerator difference
`111360564224000` at `y0=Sa`, and
`P_{Sa}(Sa)=P_{Sb}(Sb)=13928645959313/167961600000000`,
`P_{Sa}(Sb)=P_{Sb}(Sa)=8575431313/167961600000000`. This makes explicit the
full-law separation already implied indirectly by hL15's order-3 mean
separation. (C) [proved] The known-candidate signed exact-match statistic
`g_{a,b}(Y)=[Y==Sa]-[Y==Sb]` is O(L)-computable with exact mean
`gamma=108750551/1312200000` under `Sa` and `-gamma` under `Sb` (exhaustive
`4^8` cross-check per pair). (D) [proved] Known-candidate Hoeffding
certificate (`G_n>0 => Sa`): error `<= exp(-n*gamma^2/2)`; `n=606` reads
suffice for `delta<=1/8` (Hoeffding bound `<0.124786`).

**Epistemic class:** proved finite exact computation + standard Hoeffding bound
(exact rational constants; exhaustive 4^8 full-law/mean cross-check per pair).

**Assumptions:** M2 scope lock; $h=L=8$; symmetric substitution $epsilon=1/20$;
uniform start; oriented reads; **known-candidate subclass** `{Sa,Sb}` per pair
(candidate strings given); no comparison to $N*(B,L,\delta)$.

**Evidence:** `python3 -I docs/research/verify_506_spread_nearperiodic_hL16.py`;
`python3 scripts/check-research-docs.py`.

**Failed approaches / not claimed:** no blind/uniform M2 algorithm; no unknown-
candidate separator; no comparison to $N*(B,L,\delta)$; no parametric large-$L$
family lift; no lower bound against all $O(L)$ statistics; no general symmetry
theorem explaining identical constants across the class; no all-$L$/all-$B$
uniform claim; no milestone 2 closure.

**Recommended next packet:** either (i) give a fully blind (no candidate
identity / no pair-specific calibration, or calibration derived from the read
stream alone) $O(L)$ separator for at least one of these pairs with explicit
constants compared to $N*(B,L,\delta)$ where feasible, or (ii) lift the
order-2 obstruction + separation boundary to a parametric larger-$L$ family
containing one of these pairs (making the boundary non-artifact-of-$L=8$).
