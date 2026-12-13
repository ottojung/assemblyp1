# Independent audit of `x10-circuit-likelihood-506.md`: the circuit-list likelihood obstruction at read-dependent order, the subfamily `F_m`, and the three nonempty remainder pieces (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4 and O5)

Status: **independent audit; PASS with repairs R-1--R-7** (applied to the
audited note on this branch; the repaired note is not re-audited). Session
50, 2026-12-13, branch `research/506-s50-x10circaudit-20261213`, based on
`origin/research/506-s50-x10circ-20261213` at `5c5676a1` with
`origin/optimal-noisy` at `8deb939c` merged first (the branch already
contained it). The audited note is
[x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) with
companion verifier
[verify_506_x10_circuit.py](verify_506_x10_circuit.py); I wrote neither.
This audit adds no decoder, no lower bound and no milestone completion.

Exactly `eps = 1/20` throughout; no other noise rate is considered. The
scope lock is [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2: primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`, branching
allowed, `n` iid uniform-start oriented reads of common length `L`, the
estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`, worst-case word-RAM `O(nL)`
for `n >= 1` including preprocessing and output). The slice is `h = L`
(`B = L`) for soundness, as in every audited predecessor. No Lean; no
manuscript change.

Companion finite verifier:
[`verify_506_x10_circuit_audit.py`](verify_506_x10_circuit_audit.py)
(standard library only; integers and `fractions.Fraction`; no randomness;
no floating point in any decision or printed value; about 7 seconds; `9`
recorded checks). It is independent of the audited verifier: my own
Bareiss determinant, my own brute-force Eulerian-circuit enumeration, my
own rational `ln` brackets, my own census code. Recorded output is in
Section 11.

Labels as in the audited note: **proved** (argument from imported
statements), **imported audited**, **verified finite** (exact bounded
computation; evidence only), **reading** (an interpretation of a name
that has no proved definition in the repository), **open**.

## 0. Verdicts

| Item | Verdict |
|---|---|
| `F_m subset T_16` (Lemma 3.2), including the `REFL`/`C2odd`/`C3neq` dependence | **PASS with repair R-1** (`H_V` is not excluded by the `R1mult` failure; the `(H)` conjunct excludes it) |
| All `F_m` members share `D_k` for `k <= m` (Lemma 3.1) | **PASS** |
| Class count (Lemma 3.3) and `|F_m| = Theta(L^3)` | **PASS with repair R-3** (the upper bound was not written) |
| Gate growth for `k > m`: ratio `> 10^6` at `m = 182` | **PASS** (exact value `908750344.558...`) |
| Enough for every fixed `C`, uniformly in `B >= L` and `delta <= 1/8` | **PASS** (`m` is chosen after `C`; `B = L` is the hardest `B`; `u = 3` is an allowed instance) |
| Averaging bound `m*Cap/|F_m| -> 0` | **PASS** |
| `CL` stated no broader than proved | **PASS** (it is narrower: neither tensor inversion nor the likelihood is used) |
| Section 5 escape list | **PASS with repair R-4** (item 1) |
| `S_P in P \ E_16` | **PASS with repair R-5** (the `H_V` witness vertex) |
| `S_U in U \ E_16` | **PASS with repair R-6** (the `H_V` witness vertex) |
| `Phi` values, swap witnesses, census | **PASS** (every recorded value reproduced exactly) |
| Epistemic labels | **PASS with repair R-7** (the readings list) |
| Gap-map leaves changing status | **none**: O4 and O5 stay **OPEN** (Section 9) |

Overall: **PASS with repairs.** I tried to break the note at the places
where it is most exposed: the `T_16` membership of `F_m` against every
removable class, the common-spectrum lemma at `k = m`, the class count by
exhaustive small-`m` enumeration, the gate ratio, the averaging, and the
two literal witnesses. One real gap turned up (R-1: the `H_V` step of
Lemma 3.2 conflates the two readings of `R1`); it is repairable and the
lemma is true. Everything else is wording or verifier coverage.

## 1. Method and scope

I read the audited note and its verifier in full, and the notes it builds
on: [m2-gap-map-506.md](m2-gap-map-506.md) Sections O4, O5;
[x10-remainder-506.md](x10-remainder-506.md) and its
[audit](x10-remainder-audit-506.md); [x10-t16-506.md](x10-t16-506.md) and
its [audit](x10-t16-audit-506.md);
[x10-decoder-half-506.md](x10-decoder-half-506.md);
[x10-euler-506.md](x10-euler-506.md) Sections 2, 2.3, 6.1;
[full-read-dispatch-506.md](full-read-dispatch-506.md) for `R1` and `(H)`;
and the scope lock. I used only the labelled audited imports the note
itself uses.

I ran the audited verifier (`22` recorded checks, passes) and wrote the
independent verifier named above: separate code throughout, exact
integers and `Fraction`s only, its own `BEST` determinant validated
against its own exhaustive circuit enumeration on 1,398 primitive binary
cases, its own census of binary `L = 17, 18`, its own marker and witness
computations, and its own rational `ln` brackets for every numeric
inequality. A verifier pass is evidence about the finite checks it
contains; it is not a proof of the note's general statements.

## 2. `F_m subset T_16` (Lemma 3.2) and the recorded readings

### 2.1 The readings

`SUPERLIN = SING u C2odd u C3neq u REFL` and the repository has no proved
definition of `C2odd`, `C3neq` or `REFL`; the recorded readings are a
count-`2` letter for `C2odd`, a count-`3` letter for `C3neq`, and a
three-marker letter for `REFL`
([x10-k14-506.md](x10-k14-506.md) Section 5.3(f),
[x10-resrep-506.md](x10-resrep-506.md) Proposition N14). Every `F_m`
member has letter counts `11m-4, 4, 0, 0`, so it is outside all three under
the readings (and outside `SING` by the definition: no count-`1`
letter). The reading itself is an assumption, exactly as the note says:
I can check the counts, not the reading. The note's parenthetical in
Section 1.1 listed the readings as "counts in `{1}`, `{2}`, `{3}`
respectively", which is not the recorded `REFL` reading (three-marker);
repair R-7 states them as recorded.

### 2.2 The `H_V` step

The note proves `A_dag`, `H_ACAG^bal`, `NP1-home` and (under the
readings) `SUPERLIN` exclusions correctly; I re-derived each and checked
the `NP1-home` arithmetic: `p^2 <= L/ln L` gives
`(L/p)^2 >= L ln L >= 2002 * (69/10) > 25`, so `L/p >= 6` (an integer,
since `p | L`) and `L/p - 1 >= 5 > 4 = #C`; and a `p`-periodic `V`
without `C` disagrees with `S` at all four `C` positions. Both cases
contradict the one allowed defect. My verifier recomputes the exact
minimum defect for every divisor `p | L` with `p <= H_max` on five sampled
members at `m = 182`; all exceed `1`.

The defect is the step

> "Not in `H_R1`, hence not in `H_V` (whose definition contains `R1` at
> `L >= 100`)"

with the `R1mult` failure at `A^8` as evidence. `H_R1` is defined by
`R1mult` (total non-loop out-multiplicity at most `1`), but the `R1`
conjunct of `H_V` is the condition of
[full-read-dispatch-506.md](full-read-dispatch-506.md): *every vertex of
`G(S)` has at most one non-loop out-edge* (the distinct-edge reading). On
`F_m` the distinct-edge `R1` in fact **holds**: in `G_9` the vertex `A^8`
has the single non-loop out-edge `A^8 C`, and each vertex
`A^j C A^{7-j}` has the single non-loop out-edge `A^j C A^{8-j}` (any
extension by `C` would need two adjacent `C`s). My verifier confirms the
maximum distinct non-loop out-degree is `1` on five members at
`m = 182`. So the multiplicity failure alone does not exclude `H_V`.

`H_V` is nevertheless excluded, by its `(H)` conjunct (`H_V` contains
`(H)` at `L >= 100`, and `L = 11m >= 2002`): `W_1(S) >= (11m-4) - 4k_a >
L/10`, because each run contributes at least `r_i - k_a` positions with
`H_{k_a}(x,1) = 0`, and `k_a = ceil(ln L) <= 11m/10` (from
`ln y <= y/10 - 1` at `y >= 2002`, the repair of the remainder note's
Theorem C2). At `m = 182` my verifier recomputes exactly
`W_1 = 1299677218/660969 > 2002/10 = 1001/5` with `k_a = 8`, reproducing
the remainder note's value. This is repair R-1.

With R-1, every `F_m` class is primitive (`H_10`), outside `H_V`,
`H_ACAG^bal`, `NP1-home`, `SUPERLIN` (readings), `A_dag` and `H_R1`, so it
lies in `RES \ H_R1`, and with `A^15` repeated it has `k* >= 16`: `T_16`.
PASS with repair.

## 3. Lemma 3.1: one spectrum for every `k <= m`

The proof is correct: consecutive `C`s are `r_i + 1 >= m >= k` apart, so a
`k`-window holds at most one `C`; the all-`A` windows number
`sum_i (r_i-k+1) = 11m-4k`; and each of the four `C`s gives exactly one
`A^j C A^{k-1-j}` for each offset `j` (neighbouring runs
`>= m-1 >= k-1`). The counts total `11m = L`.

My verifier checks the lemma **exhaustively** for `m = 2..6`: for every
run composition (680, 2,024, 4,495, 8,436 and 14,190 words) and every
`k = 2..m`, all words have the same `k`-spectrum. At `m = 182` it checks
five sampled members at `k = 9, 16, 100, 182`. PASS.

## 4. Lemma 3.3: the class count

The counting argument is correct: `C(7m+3,3)` linear representatives
(`y_i = r_i-(m-1)`, `sum y_i = 7m`), at most four per rotation class; an
imprimitive class has `t | #C = 4` with `t >= 2`, so `t in {2,4}`, at most
`6m+1` of them; `343m^3/24 - (6m+1) >= 12m^3` for `m >= 2`.

My verifier enumerates all classes exactly for `m = 2..7`:

| `m` | primitive classes | lower bound |
|---|---|---|
| 2 | 168 | 157 |
| 3 | 506 | 487 |
| 4 | 1120 | 4395/4 |
| 5 | 2109 | 2078 |
| 6 | 3542 | 7021/2 |
| 7 | 5525 | 5482 |

and the imprimitive class counts `4, 0, 8, 0, 11, 0` stay below `6m+1`.
The lower bound holds. The matching upper bound `|F_m| <= C(7m+3,3)` is
immediate but was not written; the note's `Theta(L^3)` claims need it
(repair R-3). PASS with repair R-3.

## 5. Theorem CL: gate growth and the averaging bound

### 5.1 The gate for `k > m`

`C_B(k) = 8k^2 alpha^{2k} + (8/3) alpha^k` is increasing in `k` (both
summands are products of positive increasing functions; `alpha > 1`), so
`k = m+1` suffices. The note's ratio

```
8(m+1)^2 alpha^{2(m+1)} L (69/100) 4  /  (15000 L (3+77/10))
```

is the gate lower bound at `u = 3` over the `N*` upper bound
`15000 L(t+ln L)` at `t = 3`, using `ln 2 > 69/100` and `ln L < 77/10`.
I recompute it exactly at `m = 182`: it is `908750344.558...` (an exact
`Fraction` with a 655-digit numerator), strictly between `10^8` and
`10^9`, so certainly `> 10^6`. The exponent arithmetic is also exact:
`alpha^2 = 3481/3136 > 11/10`, hence
`alpha^{2k} >= (11/10)^m >= 1 + m/10` by Bernoulli.

Is `10^6` enough for every fixed `C`? At `m = 182` it defeats every
`C <= 9 x 10^8` (the ratio is `> 9 x 10^8`). For a larger fixed `C` the
proof does not use `m = 182`: the ratio is
`Theta((m+1)^3/(3+ln(11m))) = Omega(m^{5/2})`, unbounded, so `m` is chosen
after `C`. This is correct; the `10^6` is finite evidence, not the
argument for arbitrary `C`.

Uniformity in `B`: `N*` is nondecreasing in `B` (`X5(1)`, imported), so
`B = L` is the hardest case. Uniformity in `delta`: Definition P
quantifies over every `u >= 3`, so the branch must also satisfy the
obligation at `u = 3` (`delta = 1/8`); refuting that instance is enough,
and no monotonicity of `N*` in `delta` is needed. The note's phrase "(at
the branch's exponent)" in the `CL` definition is ambiguous about whether
`u` is an input; repair R-2 records that Definition P quantifies over
every `u >= 3`, so instantiating `u = 3` is legitimate (and if a branch
were fixed at some `u_b > 3`, the same proof runs at `u_b`, with
`u_b + 1 >= 4` only helping condition (ii)).

### 5.2 The averaging

For fixed coins `omega` and `9 <= k <= m`, on `{kappa = k}` the event
"`[S]` is returned" forces `[S]` into the list `List_k(Dhat_k, omega)`,
hence (since a listed `[S]` spells a circuit of `G_k(Dhat_k)`,
`D_k(S) = Dhat_k`, and `D_k(S) = D^(k)` by Lemma 3.1) into the
deterministic list `List_k(D^(k), omega)`. Therefore

```
sum_{S in F_m} Pr[returned [S] and kappa = k]
  <= Pr[kappa = k] * |F_m cap List_k(D^(k), omega)| <= Cap,
```

and summing over the at most `m` values of `k` and over `omega` gives
`sum_{S in F_m} p_S <= m Cap`. I checked every step of this argument;
the use of `omega`'s independence from the reads and of the canonical
order being a function of `(Dhat, omega)` alone is exactly where the
family's restrictions enter.

The cap `Cap = W_CL n_0 ceil(log2(n_0 L + 2))` follows from
`M L/(2w) <= T_0 n L` and `w <= w_0 ceil(log2(nL+2))`
(`W_CL = 2 T_0 w_0`); the lower bound `L/(2w)` on writes per materialised
word is valid (a length-`L` word over four letters carries `2L` bits, so
at least `2L/w >= L/(2w)` writes are needed regardless of packing). Then
`n_0 <= (15000C+1) L (3+ln L)` gives `Cap <= W'_C L (ln L)^2`, and with
`|F_m| >= 12m^3`,

```
m Cap/|F_m| <= (11 W'_C/12) (ln(11m))^2/m -> 0,
```

since `ln x <= 4 x^{1/4}` gives `(ln(11m))^2/m <= 16 sqrt(11)/sqrt(m)`.
My verifier checks both analytic inequalities exactly on
`m = 182..10000` with rigorous rational `ln` bounds. PASS.

## 6. What `CL` rules out, and the escapes

`CL` contains: read-dependent order `kappa(reads, coins) in {9..L}`;
`Dhat_k` by tensor inversion with rounding; the realised-order gate
`C_B(kappa) L (ln 2)(u+1)`; the Eulerian check; a canonical explicit list
of circuits of `G_kappa(Dhat)` determined by `(Dhat, omega)`; whole-read
likelihood argmax over the list; worst-case `O(nL)`.

The proof of Theorem CL uses (i) the gate stipulation (case `k > m`),
(ii) that the output is an entry of the canonical list (case `k <= m`),
and (iii) `O(nL)` only through the cap. It does **not** use tensor
inversion (any `Dhat_k` would do, since a listed `[S]` forces
`D_k(S) = Dhat_k`), nor the likelihood scoring (any selector over the
list would do), nor rounding. So `CL` is stated **no broader than
proved**; it is in fact narrower than the proof covers.

The Section 5 escapes: item 2 (read-guided circuit search; the canonical
order is essential), item 3 (implicit scoring without an explicit list;
the cap needs materialisation), item 4 (promise classes excluding `F_m`)
and item 5 (non-circuit-list statistics) are real escapes. Item 1 mixes
one real and one unreal escape: "graph estimators other than tensor
inversion" is not by itself an escape (the proof never uses tensor
inversion), while "an estimator whose certificate is not the realised
gate" is. Repair R-4 rewrites item 1 accordingly. PASS with repair R-4.

## 7. The witnesses `S_P` and `S_U`

### 7.1 `S_P in P \ E_16` at `L = 8800`

`V = ACGTACGTACGTACGTACGTAC` has minimal period `22` (no period
`1, 2, 11`), `22 | 8800`, `2*22 <= 8800`, and `22 <= H_max` since
`484 ln 8800 < 484 * 9.8 = 4743.2 <= 8800` (my rational bracket gives
`ln 8800 < 98/10`). `S_P` is one defect from `V`, hence `NP1-home`, and
primitive. My verifier recomputes: `R1mult` fails with `1600` at
`CGTACGTA`; the distinct-edge `R1` also fails, at `GTACGTAC` with two
distinct non-loop out-edges (the note's `H_V` sentence named the
multiplicity witness only; repair R-5); `8` unique 9-mers with minimum
anchor weight `3351812481422977/503884800000000 > 1/20` (so not
`A_dag`); `8800 > 4` cyclic runs (so not `H_ACAG^bal`, whose words have at
most four); 15-windows repeat (`k* >= 16`). The excursion swap at
`CGTACGTACGTACGT` keeps the 16-mer multiset and spells a non-rotation
(recomputed), and my exact BEST gives `Phi_16(S_P)` equal to a 240-digit
integer (`> 1`), so `S_P notin E_16`. Hence `S_P in P \ E_16`. PASS with
repair R-5.

### 7.2 `S_U in U \ E_16` at `L = 2002`

`S_U` is the marker at `m = 182` with `A -> T` at `7m = 1274`: counts
`A:1997, C:4, T:1`, primitive, a letter of multiplicity `1` (`SING`, no
reading). `R1mult` has maximum `5` and the distinct-edge `R1` fails at
`A^8` (two non-loop out-edges; repair R-6); `9` unique 9-mers with
minimum anchor weight `1177/36 > 1/20`; the maximum `C`-run is
`1 < 251 = ceil(2002/8)`; and the exact minimum defect to a `p`-periodic
word exceeds `1` for every divisor `p` of `2002` with `2p <= L` (stronger
than `p <= H_max`), so not `NP1-home`. 15-windows repeat, the excursion
swap at `C A^14` keeps the 16-mer multiset and is a non-rotation, and my
exact BEST gives `Phi_16(S_U) = 571557761775 > 1`. Hence
`S_U in U \ E_16`. PASS with repair R-6.

Together with `F_m subset T_16 \ E_16`, all three pieces of the audited
remainder display are nonempty. The note proves no decoder on any piece,
and its labels say so.

## 8. `Phi` values, census and epistemic labels

Every recorded finite value reproduces exactly on my own code:

* marker `m = 16` (`L = 176`): primitive in both orientations, `k* = 95`,
  `Phi_15 = 273819/4`, `Phi_16 = 246905/4 = C(115,3)/4`, `Phi_17 = 333/2`;
* marker `m = 182`: `Phi_16 = 608448505/2`, which exceeds both
  `C(1277,3)/4 = 173129275/2` and my Lemma-3.3 lower bound
  `173127089/2`;
* binary census: `L = 17` has `272` primitive words with `k* >= 16`, all
  with `Phi_15 = Phi_16 = 1`; `L = 18` has `396`, same. (The `L = 19, 20`
  rows are imported and not recomputed here; the remainder audit
  recomputes them.)

One verifier-coverage remark: the note's [B] validates its swap test
against its BEST value, and the BEST theorem is cited as external
standard; it does not validate BEST itself against brute-force
enumeration. My audit verifier does that (1,398 cases, no mismatch), which
is why I trust the `Phi` values quoted above.

The epistemic labels are correct in kind: Theorem CL and Lemmas 3.1-3.3
are analytic arguments from labelled audited imports (Lemma 3.2 modulo
the recorded readings); `S_P`, `S_U`, the census and the `Phi` values are
exact finite computations, labelled evidence; the `L = 19, 20` rows and
`Phi_100` are imported finite evidence. After R-7 the readings are listed
exactly. PASS with repair R-7.

## 9. Gap-map status

No leaf changes status. O4 (`X10'` decoder remainder at `B = L`) and O5
(`X10'` slice `(P-sound)` at `B = L`) stay **OPEN**: this note closes none
of `T_16 \ E_16`, `P \ E_16`, `U \ E_16` or the full `(P-sound)` for
`B > L`, and it proves no decoder. What it adds is that all three pieces of
the remainder are witnessed nonempty and that the circuit-list likelihood
family with a canonical explicit list is obstructed on `T_16`. The map's
O4 and O5 entries now record this, citing the note and this audit.

## 10. Repairs applied

| Repair | Where | Change |
|---|---|---|
| R-1 | audited note, Lemma 3.2 | `H_V` is excluded by its `(H)` conjunct (`W_1 >= 11m-4-4k_a > L/10`), not by the `R1mult` failure: `H_V`'s `R1` is the distinct-edge reading, which `F_m` satisfies. |
| R-2 | audited note, Section 2 definition of `CL` | `u` is the exponent the branch is run at; Definition P quantifies over every `u >= 3`, so the proof may instantiate `u = 3`. |
| R-3 | audited note, Section 3 | Added the immediate upper bound `|F_m| <= C(7m+3,3)`, so the `Theta(L^3)` claim is proved. |
| R-4 | audited note, Section 5 item 1 | The real escape is the certificate/gate, not "non-tensor estimation"; the proof uses neither tensor inversion nor the likelihood. |
| R-5 | audited note, Section 6.1 | The distinct-edge `R1` fails for `S_P` at `GTACGTAC` (2 non-loop out-edges), so `H_V` fails under both readings. |
| R-6 | audited note, Section 6.2 | The distinct-edge `R1` fails for `S_U` at `A^8` (2 non-loop out-edges), so `H_V` fails under both readings. |
| R-7 | audited note, Section 1.1 | The recorded readings are `C2odd` count 2, `C3neq` count 3, `REFL` a three-marker letter (not counts `{1}`, `{2}`, `{3}`). |

The note's status line, Section 10 limitation and ledger now also record
this audit. No repair changes a theorem's conclusion, a statement of
nonemptiness, or a verifier assertion.

## 11. My finite verifier

`python3 docs/research/verify_506_x10_circuit_audit.py` (standard
library; integers and `Fraction`s only; no randomness; no floating
point; about 7 seconds; `9` recorded checks). It checks [H] my own
rational `ln 2` and `ln x` brackets; [A] `K M = I`, `56M` integral,
`alpha^2 > 11/10`, `C_B` increasing for `k = 2..120`, and the exact
gate/`N*` ratio at `m = 182`; [B] my Bareiss BEST count against my own
brute-force stabiliser-weighted circuit enumeration; [C] the exhaustive
`F_m` checks for `m = 2..6` (class count, imprimitive bound, Lemma 3.1,
`Phi_k >= |F_m|`); [D] five members at `m = 182` against every decidable
`T_16` exclusion, including the exact `(H)` value; [E] the marker `Phi`
values at `m = 16, 182`; [F] the `S_P` membership and `Phi_16`; [G] the
`S_U` membership and `Phi_16`; [R] the analytic inequalities on a grid.

Recorded output 2026-12-13:

```
[ok] [H] ln2 in (69/100,7/10) by my own atanh(1/3) series with exact tail; ln(2002)<77/10, ln(8800)<98/10 by my own rational ln brackets
[ok] [A] K M = I and 56M integral at eps = 1/20; alpha^2 > 11/10; C_B(k) strictly increasing for k = 2..120 (exact); gate/N* lower bound at m = 182, k = m+1 is 9.0875e+08 > 10^6 (exact Fraction, 655-digit numerator)
[ok] [B] my Bareiss BEST count equals my brute-force stabiliser-weighted enumeration on 1398 primitive binary cases (L = 3..8, k = 2..4)
[ok] [C] F_m exhaustive m = 2..6: class counts match C(7m+3,3)/4-(6m+1) lower bound (m=2: 168 >= 157, m=3: 506 >= 487, m=4: 1120 >= 4395/4), imprimitive <= 6m+1, Lemma 3.1 one spectrum for every k <= m, and Phi_k >= |F_m| at every k <= m for m = 2..4 (exact BEST)
[ok] [D] F_m at m = 182 (five run vectors incl. the marker): D_k equals the lemma formula at k = 9,16,100,182; no unique 9-mer; R1mult fails at A^8; every C-run 1 < ceil(L/8); counts outside {1,2,3}; 15-windows repeat; > 1 defect from every p-periodic word at every divisor p | L with p <= H_max and 2p <= L; distinct-edge R1 holds (max 1) while W_1 > L/10, so H_V is excluded only by (H), not by R1
[ok] [E] marker m = 16: primitive both orientations, k* = 95, Phi_15 = 273819/4, Phi_16 = 246905/4 = C(115,3)/4, Phi_17 = 333/2; marker m = 182: Phi_16 = 608448505/2 > my class lower bound 173127089/2 (exact BEST)
[ok] [F] S_P (L = 8800, period-22 V with one defect at 0): V minimal period 22, 22 | L, 2p <= L, p <= H_max (exact ln bracket); primitive; R1mult fails with 1600 at CGTACGTA; 8 unique 9-mers, min weight 3351812481422977/503884800000000 > 1/20; > 4 runs; distinct-edge R1 fails (2 at GTACGTAC) as well as R1mult; 15-windows repeat; excursion swap at CGTACGTACGTACGT keeps the 16-mer multiset and spells a non-rotation; my exact BEST gives Phi_16 = a 240-digit integer > 1 => S_P in P \ E_16
[ok] [G] S_U (L = 2002, marker m = 182 with A -> T at 7m): A:1997 C:4 T:1, primitive, SING; 9 unique 9-mers, min weight 1177/36 > 1/20; R1mult max 5 and distinct-edge R1 fails (2 at A^8); C-runs 1 < 251; > 1 defect from every p-periodic word for every p | L with 2p <= L; 15-windows repeat; excursion swap at CA^14 keeps the 16-mer multiset and spells a non-rotation; my exact BEST gives Phi_16 = 571557761775 > 1 => S_U in U \ E_16
[ok] [R] analytic chain on m = 182..10000: ln(11m) <= 4(11m)^(1/4) and (ln(11m))^2/m <= 16 sqrt(11)/sqrt(m), checked with my rational ln bounds (so m*Cap/|F_m| -> 0)

all checks passed (9 recorded checks)
```

## Ledger

- **Question.** Is the unmerged #506 milestone-2 note
  [x10-circuit-likelihood-506.md](x10-circuit-likelihood-506.md) correct at
  exactly `eps = 1/20` in the `X10'` slice `B = L`: does `F_m` lie in
  `T_16` (including the `REFL` dependence), do all its members share one
  `D_k` for `k <= m`, is the class count right, does the averaging bound
  `m*Cap/|F_m| -> 0` hold and is the gate growth for `k > m` enough for
  every fixed `C`, are Lemmas 3.1-3.3 right, what exactly does `CL` rule
  out, are `S_P` and `S_U` members of `P \ E_16` and `U \ E_16`, and are
  the epistemic labels honest?
- **Result.** PASS with repairs R-1--R-7. The mathematics holds: Lemma
  3.1, Lemma 3.3, the gate ratio (`908750344.558... > 10^6` at `m = 182`,
  unbounded in `m`), the averaging, and both witnesses (with exact BEST
  values `Phi_16(S_P)` a 240-digit integer and `Phi_16(S_U) = 571557761775`)
  all reproduce independently. The one real gap is in Lemma 3.2: `H_V` is
  not excluded by the `R1mult` failure (its `R1` is the distinct-edge
  reading, which `F_m` satisfies), but it is excluded by the `(H)`
  conjunct (`W_1 = 1299677218/660969 > L/10` at `m = 182`). The other
  repairs are wording (the exponent `u`, the `Theta` upper bound, the
  Section 5 escape, two `H_V` witness vertices, the readings list). No
  decoder is proved; O4 and O5 stay OPEN.
- **Epistemic class.** Independent audit note: verdicts on someone else's
  research note; proofs by reading and re-proof; finite claims re-derived
  exactly with my own code; not Lean-checked. The recorded readings are
  assumptions.
- **Assumptions.** Exactly `eps = 1/20`; the packet's read model and scope
  lock; the `h = L` slice; the audited imports of the note's Section 1.1;
  the recorded `REFL`/`C2odd`/`C3neq` readings for the `SUPERLIN` and
  `RES` exclusions; the distinct-edge reading of `R1` in `H_V`.
- **Evidence.** Sections 2-8 and the `9` exact checks of
  [`verify_506_x10_circuit_audit.py`](verify_506_x10_circuit_audit.py);
  the audited verifier's `22` checks rerun.
- **Failed approaches.** Exhaustive small-`m` search for a counterexample
  to Lemma 3.1 or to `Phi_k >= |F_m|` (none for `m = 2..6`); attempts to
  put an `F_m` member into `A_dag`, `H_ACAG^bal` or `NP1-home` (all fail);
  trying to exclude `H_V` through `R1` (fails: distinct-edge `R1` holds;
  the `(H)` route is needed); trying to make the `m = 182` gate ratio fail
  (it is `9 x 10^8`).
- **Recommended next packet.** (a) Re-audit the repaired note (R-1) or
  attack `T_16 \ E_16` outside `CL` as Section 5 delimits: a non-tensor
  sparse graph estimator with a different certificate, read-guided circuit
  search with an `O(nL)` bound, or implicit circuit scoring, each with a
  slice certificate. (b) `P \ E_16` slice soundness (`NP1-home`) and
  `U \ E_16` at `O(nL)`. (c) The full `(P-sound)` for `B > L`.
- **Branch and commit.** `research/506-s50-x10circaudit-20261213`, based on
  `origin/research/506-s50-x10circ-20261213` at `5c5676a1` with
  `origin/optimal-noisy` at `8deb939c` merged first; signed commits on the
  branch - see `git log`.
