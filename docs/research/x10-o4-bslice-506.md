# The `B > L` slice half of `(P-sound)`: the exact reduction to the `B = L` slice, the necessity of the strong guard, and the exact O5 remainder (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/E22 and O5/E23)

Status: **research note; partial and unaudited.** It states exactly what
`(P-sound)` requires at `B > L` for a branch of `X10'` (Definition P: every
truth `|S| <= B`, one `B`-free constant, `n >= C_0 N*(B,L,2^-u)`), proves that
for every branch whose verified output has `|g| = L` and passes the strong
whole-read guard `Psi_long` the `B > L` clause is **equivalent** to the
`B = L` slice clause,
imports the audited guard (E20: `SG-ALL`, all `h > L`) and the audited `B > L`
refutation of the unguarded anchor branch, and records that the slice clause
is exactly the open O5 statement with its exact obstruction. It proves no
decoder and closes no leaf: O4 stays **OPEN**, E22 stays **OPEN**, O5 stays
**OPEN**. Not Lean-checked. Exactly `eps = 1/20` symmetric substitution; no
other noise rate is considered. No general lower bound and no milestone
completion is claimed.

Session 50, 2026-12-22, branch `research/506-s50-o4bslice-20261222`, based on
`origin/optimal-noisy` (`4e6eebca`).

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506; milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented
reads of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1`, including preprocessing and
output). This packet works on the `B > L` half of `(P-sound)` (E22 item 4,
the slice half of which is O5/E23).

Companion exact verifier:
[verify_506_x10_o4_bslice.py](verify_506_x10_o4_bslice.py) (standard library
only; exact integers and `fractions.Fraction`; rigorous rational brackets for
`ln 2` and square roots; no randomness; no floating point in any decision;
`--mutations` applies statement-level mutations of this note and requires each
to be rejected; every block failure is fatal and every total is asserted).

Labels: **proved here** (argument from the definitions and the labelled
audited imports), **imported audited** (proved in a named merged note with an
independent audit PASS at that scope, with its repairs in force), **computed
exact** (exact bounded computation; evidence only for the displayed
instances), **computed float** (evidence only; none is used), **open**,
**conjecture** (labelled; none is used as a premise).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `h = |S|`, `u >= 3` an integer, `delta = 2^-u` unless stated
otherwise, and `C_506`, `C_506(B) = {S in C_506 : |S| <= B}`, `N*`,
Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1, 1.2,
3.2 (imported audited).

* **What `(P-sound)` at `B > L` requires, exactly (Section 1).** One absolute
  constant `C_0`, one length-blind branch `out_q`, and for **every** `L >= 2`,
  `B >= L`, `S in C_506(B)`, integer `u >= 3` and `n >= C_0 N*(B,L,2^-u)`:
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.
  The constant is independent of `B`, `L`, `h`, `delta`; the branch receives
  neither `h` nor `B`. Uniformity in `B` is therefore a property of the
  constant and of the quantifier, not an extra parameter: the same `C_0` must
  serve every `B >= L`, and since `N*` is nondecreasing in `B` (X5(1)) the
  `h = L` instance at `B > L` is *weaker* (it allows more reads) than the
  same instance at `B = L`.
* **Theorem 2.1 (exact reduction; proved here from Definition P, (I-SHIFT),
  (I-GUARD-S)).** Let `q` be a branch whose verified output has
  `|g| = L` and implies `Psi_long_{u+3}` acceptance of the same `g`. Then for every
  `C_0 >= 25 * 2^200`:
  `(P-sound) for every B >= L at C_0` **iff** `(P-sound) at B = L at C_0`.
  In the general-`delta` form the same holds with `C_0 >= 2^205`. Hence
  `B > L` adds **no** obligation beyond the slice clause once the strong
  guard is present. The direction `=>` is the `B = L` instance; the
  direction `<=` splits the truths at `h = L` (the slice at the larger
  benchmark `N*(B,L,2^-u) >= N*(L,L,2^-u)`) and `h > L` (the guard).
* **The guard half is audited (E20; imported audited).** `Psi_long`
  satisfies the strong `(GUARD)` for all `h > L`: at
  `n >= 2^200 N*(B,L,2^-u)`,
  `Pr[exists length-L g : Psi_long_u accepts g] <= 2^-u`
  (Corollary SG-ALL of
  [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) from
  Theorem SG-LONG (`h >= 2L`) and Theorem SG-2L of
  [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
  (`L < h < 2L`)), and at `n >= 2^205 N*(B,L,delta)` with `delta` in place
  of `2^-u`. The exact constant comparison is `25 * 2^200 < 2^205`
  (`25 < 32`).
* **The guard is necessary (Theorem 3.1; imported audited refutation,
  restated with its exact values).** Without it the reduction fails: the
  tag-11 anchor branch (and the tag-8 Euler branch) is `(P-sound)` at `B > L`
  for **no** finite `C_0`. Exact witness of
  [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
  (independently audited): `L = 400`, `S = A^9 C^392` (`h = 401`),
  `S' = A^9 C^391` (`h' = 400`), `u = 3`,
  `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`, and
  `Pr[out_10 returns a tag-11-verified (g,C) with g not a rotation of S] > 7/8`.
* **The remaining slice clause is exactly O5 (Section 4).** O5 is
  `(P-sound)` at `B = L` for `X10'`; it is **OPEN**. Its residual is
  `RES'''`, and on the far-singleton subclass the remaining inequality is
  `Psi_0 > s`. Exact values: `s(400) = sqrt(ln 2/800) =
  0.029435250562...`, `c = 2 - 2 p_loc + 1/10 = 0.559556659718820...`,
  `z_need = (c+s-1/3)/2 = 0.127829288474...`, the covering
  `RES''' <= {1/3 < P <= c - 2 z_0 + s} <= {P <= 0.588869560347}`, and
  `Q > (7/30 - s)/2 = 0.101949041385...` on the far-singleton class. The
  recorded-inequality box is satisfiable with `Psi_0 = -1/20 < s`, and exact
  `RES'` far-singleton words have `Psi_0 > s`; neither proves nor refutes
  the universal statement.

O4 stays **OPEN**; E22 stays **OPEN**; O5 stays **OPEN**; milestone 2 is not
complete; `(Info-Upper)` stays a **conjecture**.

## 1. The exact interface

**The truth class (imported audited).** `C_506 = C_506(L)` is the set of
primitive circular DNA words `S` with `h = |S| >= L` whose own-length
`L`-spectrum fibre is a singleton (the multiset of the `h` length-`L` windows
determines `S` up to rotation); branching is allowed. The estimator receives
`(n, L, delta)` and the reads, not `h` and not `B`
([composition3-promise-506.md](composition3-promise-506.md) Section 1.1).

**The read law (imported audited).** A read is a uniform-start oriented
length-`L` window of `S`, each coordinate substituted independently through
`K`; `q_S` is its law and the `n` reads are iid.

**Definition P, `(P-sound)` clause (imported audited; quoted in quantifier
form).** A branch `q = (H_q, N_q, out_q)` returning `ABSTAIN` or a
`VERIFY_u`-verified `(g,C)` is promise-certified with constants `C_0 >= 1`,
`c_q` if, for every `L >= 2`, every `B >= L`, every `S in C_506` with
`|S| <= B`, every integer `u >= 3` and every `n >= C_0 N*(B,L,2^-u)`,

```
Pr[ out_q returns a verified (g,C) with g not a rotation of S ] <= 2^-u .
```

`H_q` is the promise class. `(P-sound)` quantifies over all truths `<= B`,
including truths outside `H_q`, and "it is strongest at `B = |S|` because
`N*` is nondecreasing in `B`" (composition3 Section 3.2, quoted). No
soundness of `VERIFY_u` is assumed (Definition V).

**The slice instance.** `B = L` is one of the `B`'s. There `|S| <= L` and
`h >= L` force `h = L`, so `C_506(L) = H_10(L)` is the primitive length-`L`
words (I-SPEC) and the clause is exactly O5's statement.

**The strong guard (imported audited).** `Psi_long_u(reads, g, u)` is a
deterministic test on a length-`L` candidate `g` using neither `h` nor `B`,
worst-case `O(nL)` ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
Theorem SG-LONG statement and Section 3). Its completeness is at `h = L` for
a fixed rotation; its **strong soundness** is existential:
`Pr[exists length-L g : Psi_long accepts g] <= 2^-u` for every `S in C_506`
with `|S| <= B` and `h > L`, at `n >= 2^200 N*(B,L,2^-u)` (Corollary SG-ALL).

**The shift.** (I-SHIFT) (`X2'(c)`, imported audited):
`N*(B,L,2^{-(u+s')}) <= 5^{ceil(s'/2)} N*(B,L,2^-u)`; at `s' = 3` the factor
is exactly `25`.

## 2. The exact reduction for guarded branches

**Theorem 2.1 (exact reduction; proved here from Definition P, (I-SHIFT),
(I-GUARD-S)).** *Let `q` be a branch at exponent `u` whose verifier accepts a
certificate only if `|g| = L` and `Psi_long_{u+3}` accepts `g`.
Let `C_0 >= 25 * 2^200` (integer-`u` form) or `C_0 >= 2^205`
(general-`delta` form). Then the following are equivalent:*

1. *(P-sound) for every `B >= L` at `C_0` (Definition P);*
2. *(P-sound) at `B = L` at `C_0` (the slice clause, O5's statement).*

*Proof.* (1) `=>` (2): `B = L` is one of the instances of (1).
(2) `=>` (1): fix `B >= L`, `S in C_506(B)`, `u >= 3` and
`n >= C_0 N*(B,L,2^-u)`, and write `W` for the event of a verified wrong
output. If `h = |S| = L`, then `N*(B,L,2^-u) >= N*(L,L,2^-u)` by monotonicity
of `N*` in `B` (X5(1)), so `n >= C_0 N*(L,L,2^-u)` and (2) gives
`Pr[W] <= 2^-u`. If `h > L`, a verified output `(g,C)` has `|g| = L < h`, so
`g` is automatically not a rotation of `S`; moreover `Psi_long_{u+3}` accepted
`g`, so `W` is contained in
`E_guard = {exists length-L g : Psi_long_{u+3} accepts g}`. By (I-SHIFT) at
`s' = 3`, `N*(B,L,2^{-(u+3)}) <= 25 N*(B,L,2^-u)`, hence
`n >= 2^200 N*(B,L,2^{-(u+3)})` because `C_0 >= 25 * 2^200`; (I-GUARD-S) at
`v = u+3` gives `Pr[E_guard] <= 2^{-(u+3)} <= 2^-u`. []
In the general form, `n >= 2^205 N*(B,L,delta)` is directly the hypothesis of
the general `(GUARD)` clause, so `Pr[E_guard] <= delta`. []

**Remark 2.2 (uniformity in `B`, and what the equivalence does not say).**
The constant in Theorem 2.1 is `C_0` itself: the reduction never changes it
with `B`. It is an equivalence of clauses, not a proof of either: clause 2 is
O5, which is **OPEN in general** (Section 4). The length cap `|g| = L` is the
standard tag cap of the slice branches (it is what makes a guarded output at
`h > L` automatically wrong). It does not apply to a branch
whose verifier does not enforce the strong guard; for such a branch clause 1
is genuinely stronger than clause 2 (Theorem 3.1). It says nothing about
`(P-complete)`, which is the other half of Definition P.

**Remark 2.3 (which branches are in which case, imported audited).** The
registered full-`(P-sound)` branches of the current composition `G*`,
`B_R1*`, `B*`, `B_gamma3`, `out_7^{(2)}` satisfy clause 1 directly
([shared-verify-composition-506.md](shared-verify-composition-506.md)
Section 3.1 table, "full"; (I-CUR) of
[x10-o4-reg-506.md](x10-o4-reg-506.md)). The guarded branches
`PAIRWG2` (tag `15`) and `ADMG` (tag `21`) satisfy clause 1 at
`C_0 = 2^205`/`2^210` (imported audited: [x10-o4-next-506.md](x10-o4-next-506.md)
Theorems GCW2/GSW2 with R2-R3, and [x10-o4-adm-506.md](x10-o4-adm-506.md)
Theorem GS with R-O4A-1-R-O4A-6; the guard half is E20). The anchor tag `11`
and Euler tag `8` do not (Theorem 3.1).

## 3. The strong guard is necessary at `B > L`

**Theorem 3.1 (imported audited refutation; restated here with its exact
values).** *Let `L = 400`, `S = A^9 C^392` (`h = 401`) and
`S' = A^9 C^391` (`h' = 400`). Both are in `C_506(L)`. For every finite
`C_0`, with `u = 3` and `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`,*

```
Pr[ out_10 returns a tag-11-verified (g,C) with g not a rotation of S ] > 7/8 > 2^-3 ,
```

*the returned word being `g = S'`. Hence the tag-11 anchor branch satisfies
`(P-sound)` for no finite `C_0`; the same witness refutes the tag-8 Euler
branch, and tag 9 is exposed but unproved either way.*

Source: [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
Section 0 (Theorem 1), independently audited in
[full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md)
(the witness, the mixture, admission, tag 11 and plurality PASS; the exact
average false-match weight is `W0 + 9/(401*60^9)`, a non-blocking correction).
The mechanism is an exact spectrum collision: the cyclic `9`-mer front end on
length-`L` reads of the length-`h` truth has expectation equal to the average
of the cyclic `9`-spectra of the `h` circularized clean reads,

```
E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^{L-8})) / (L+1) ,
```

which rounds to `D(S')` with probability `>= 1 - 1/32` at `n >= 10^14`; the
alignment then reconstructs the length-`L` word `S'`. The formula is checked
exactly at small scale (`L = 10..20`) in the companion verifier (computed
exact; evidence only for those instances).

**Remark 3.2 (what this decides).** Together with Theorem 2.1 it pins the
role of the guard exactly: for a guarded branch the `B > L` clause costs
nothing beyond the slice; for an unguarded branch it can be unprovable at
every constant. It does not defeat the slice clause at `B = L` (the witness
uses `h = L+1`), the `(P-complete)` clause at `h = L`, or `O(nL)` work, and
it is not a general lower bound.

**Remark 3.3 (population obstruction; imported from the `PAIR300` note).**
Even before any probability bound, the slice argument's spacing step fails at
h > L on the population means: for the length-(L+1) word with singleton
T, C, G on an A background (gaps 100, 200), every letter mean is within
tau_L of the slice target and the present lags exceed the midpoint, so the
population classification would output the length-L gap word, which is not a
rotation of the truth ([x10-o4-hguard-506.md](x10-o4-hguard-506.md) Section 2,
proved there, audit PASS with R1). This is a statement about the `604` means,
not a lower bound; it shows why an `h`-sensitive test (the guard) is needed.

## 4. The remaining slice clause is exactly O5, with its exact obstruction

**The statement (O5/E23, gap map).** `(P-sound)` at `B = L` for `X10'`: for
every `S in C_506` with `|S| <= L` (hence `h = L`) and
`n >= C_0 N*(L,L,2^-u)`, a verified output is a rotation of `S` with
probability `>= 1 - 2^-u`. It is **OPEN** (the universal statement), for
`L >= 400`; `L < 400` is the `SHORT` tag range.

**What is proved on it (imported audited).** The decoded slice classes
(`U_aud'''`, `WIDE2`, `H_adm(D)`, `H_chain(D)`, `NP1-home` at branch level,
`E <= 1` under tag 22, ...) and the exact method obstructions are as recorded
in the O5 and O4 entries of [m2-gap-map-506.md](m2-gap-map-506.md). None of
them is a proof of the universal clause.

**The residual, exactly (imported audited, repaired forms).** For
`S in SING` with least singleton `c*` at `p`, `Z`-coordinates
`Z[t] = S[p+t]`, located masses `P_d = P[all hit origins = d]`,
`P = sum_d P_d = P[N = 1]`, `P_0 = P[N = 1, origin 0]`, `Q = P - P_0`,
`Psi_0 = 2 P_0 - P - 1/10`, `Psi = min_{|r| >= 16} (P - 2 B_r - 1/10)` and
`s = sqrt(ln 2/(2L))`:

* `RES''' = {S in RES' : P > 1/3, Psi <= s}` (res8 Corollary 2.2,
  R-O5R8-1--R-O5R8-7 in force);
* every `RES'''` member has `1/3 < P <= c - 2 z_0 + s` with
  `c = 2 - 2 p_loc + 1/10` and `z_0 = (1/20)(59/60)^{L-1}`, hence
  `P <= 0.588869560347` (res12; the displayed covering end),
  `P[N = 0] < z_need = (c+s-1/3)/2` (res12 Theorem 2.3), and
  `Q > (7/30 - s)/2` on the far-singleton class (far2 Proposition 2.4);
* on the far-singleton subclass (a singleton letter at cyclic distance
  `>= 16` from `p`): `T_exact = 0`, `Psi = Psi_0` and
  `RES''' = RES' cap {P > 1/3, Psi_0 <= s}` (res8 Theorem 3.2), so the task
  is the single inequality `Psi_0 > s`, equivalently
  `Q < (P - 1/10 - s)/2` (fs Lemma 2.1);
* at the far counter the res9 Corollary 3.2 condition is exactly
  `Psi_0 <= s` (fs Lemma 2.2), so it is saturated on `RES'''` and adds
  nothing;
* the exact obstruction: the tuple
  `(P, P_0, S_sum, Sigma0, S1, P[N=0]) = (7/20, 1/5, 73/100, 29/50, 3/20, 7/100)`
  satisfies every recorded inequality (including the far-singleton
  constraints) and has `Psi_0 = -1/20 < s` (far2 Proposition 2.5 and
  Theorem 2.6), so no conjunction of the recorded inequalities implies the
  target.

**Exact constants at `L = 400` (computed exact here from the definitions).**

| quantity | exact value |
|---|---|
| `p_loc` | `2019089894973348173767/2621440000000000000000 = 0.770221670140...` |
| `s = sqrt(ln 2/800)` | `0.029435250562...` (the R-O5R9-1 value) |
| `c = 2 - 2 p_loc + 1/10` | `0.559556659718820...` |
| `z_need = (c+s-1/3)/2` | `0.127829288474...` |
| `(7/30 - s)/2` | `0.101949041385...` |
| `c - 2 z_0 + s` | `0.588869560346... <= 0.588869560347` |

**Exact finite frontier (imported from the audited far2 row; computed
exact there).** `F1_140 = A C A^140 G T^257` is in `RES'` with a far
singleton, `P = 0.335228692430462 > 1/3` and `Psi_0 = +0.047897227815795 >
s`. No above-gate word with `Psi_0 <= s` is known, and none is excluded.

**Status.** `Psi_0 > s` on the far-singleton subclass of
`RES' cap {1/3 < P <= c - 2 z_0 + s}` is **OPEN**; `RES''' = empty` is
neither proved nor refuted; O5 stays **OPEN**. This note adds no proof of
that inequality and retries no recorded failed route.

## 5. Accounting for O4/E22 item 4 and for O5

E22 item 4 is "the full `(P-sound)` (`B > L`) for the new slice branches".
By Theorem 2.1, for every guarded branch it is exactly the slice clause plus
the audited guard:

| half | statement | status |
|---|---|---|
| guard half (`h > L`) | `Pr[exists g accepted by Psi_long] <= 2^-u` at `2^200 N*(B,L,2^-u)` / `2^205 N*(B,L,delta)` | **PROVED-AUDITED** (E20, SG-ALL) |
| slice half (`h = L`) | O5: `(P-sound)` at `B = L` | **OPEN** (Section 4) |

For an unguarded branch the guard half is not available and the `B > L`
clause can fail (Theorem 3.1), so the guard (or a full-`B` soundness proof) is
necessary.

**O4 stays OPEN**: the full O4 statement (an `O(nL)` slice decoder with a
`VERIFY_u` certificate on all three E22 pieces plus full `(P-sound)`
uniformly in `B >= L`) is not proved and not audited. E22 stays **OPEN**
(`LABEL: OPEN`). O5 stays **OPEN**. Milestone 2 is not complete.
`(Info-Upper)` stays a **conjecture**.

## 6. Finite verifier

`python3 docs/research/verify_506_x10_o4_bslice.py` (standard library only;
exact integers and `Fraction`s; rigorous rational brackets; no randomness; no
floating point in any decision; `--mutations` adds the statement-level
mutations; every block failure is fatal and every total is asserted):

* `[A]` the constants: a rigorous `ln 2` bracket by the `atanh(1/3)` series
  with a geometric tail; `p_loc = (19/20)^16 (7/4)` exactly; brackets for
  `s(400)`, `c`, `z_need`, `(7/30 - s)/2` and the covering end
  `c - 2 z_0(400) + s <= 0.588869560347`; the exact integer inequalities
  `25 * 2^200 < 2^205`, `25 * 10^13 <= 2^205`, `5 * 2^205 <= 2^208`,
  `125 * 2^208 < 2^4148`, `2^4148 + 1 <= 2^4149`, `2^29 >= 3 * 10^7`,
  `2^28 > 10^8`, `3 * 2^29 * 10^8 <= 10^18`, and `e^2 < 400`;
* `[B]` the exact witness mechanism at small scale (`L = 10..20`):
  `S = A^9 C^{L-8}`, `S' = A^9 C^{L-9}`; both primitive and both with a
  singleton `L`-spectrum fibre (all `(L-1)`-mers distinct, so the successor
  map is a single cycle through all `h` vertices); the average of the cyclic
  `9`-spectra of the `h` circularized clean reads equals
  `((L-8) D(S') + 9 D(A^8 C^{L-8}))/(L+1)` exactly; `S'` is not a rotation
  of `S`; and `A^9` occurs once in `S'`, with the exact `W(A^9)` in `D(S')`
  below `1/20` for `L >= 11` (for `L >= 17` the window multiset is `A^9`,
  `A^{9-j} C^j` and `C^j A^{9-j}` for `j = 1..8`, and `L-17` copies of
  `C^9`, so `W(A^9) = 2 sum_{j=1}^{8} 60^{-j} + (L-17) 60^{-9}`; at
  `L = 10` it is `3/20`).
  *Repair note (2026-12-22, independent audit R-O4BS-1).* The earlier text
  gave `W(A^9) = sum_{j=1}^{9} 60^{-j} + (L-10) 60^{-9}` and the window
  multiset `A^{9-j} C^j`, `j = 0..9`, plus `L-10` copies of `C^9`. Both are
  wrong for `D(S')` at every displayed `L`; the exact value at `L = 10` is
  `3/20 > 1/20`. The verifier now computes `W(A^9)` exactly from the
  spectrum.
* `[C]` the O5 box: the res14 tuple against every recorded inequality used
  in Section 4, with `Psi_0 = -1/20 < s`, `P = 7/20 > 1/3`,
  `Q = 3/20 > (7/30 - s)/2`, `P_0 = P - S1`, `S1 = S_sum - Sigma0`,
  `P_0 >= p_loc - Sigma0`, `Q <= 1 - p_loc - P[N=0]`, the four res10 floors,
  and `P_0 <= min(P, p_loc)`; the identity
  `1 - p_loc - z_need = (7/30 - s)/2`; and the far2 `Q` window at the
  `F1_140` decimals with its width `(P-1/3)/2`;
* `[D]` statement pins of this note with exact occurrence counts, and
  statement-level mutations (`O4` `OPEN` to `CLOSED`, `O5` `OPEN`, the guard
  constant `2^200` to `2^199`, the shift `25` to `125`, `B > L` to `B = L`,
  the witness length `401` to `400`, `s` to a wrong value, `Psi_0 = -1/20` to
  `+1/20`), each required to be rejected.

## 7. Honesty

**Proved here** (from the definitions and the labelled audited imports):
Theorem 2.1 and Remarks 2.2-2.3.

**Imported audited** (at their scopes, repairs in force): Definition P/V,
`C_506`, `N*` and (I-PV)/(I-SPEC)/(I-SHIFT) from composition3; the strong
guard SG-ALL (E20, full-read-bl-guard-long with full-read-bl-guard-repair
Theorem SG-2L); the anchor `B > L` refutation (full-read-bl-anchor-soundness,
audited); the `PAIR300` population example (x10-o4-hguard, audit R1-R2); the
O5 residual statements with R-O5R8/R-O5R9/R-O5R10/R-O5R12 and R-O5F-2 in
force; `PAIRWG2` and `ADMG` full `(P-sound)` (x10-o4-next with R2-R3,
x10-o4-adm with R-O4A-1-R-O4A-6).

**Computed exact (evidence only):** the verifier blocks `[A]`-`[C]` (the
small-scale mechanism instances are finite evidence for the displayed
`L`-values, not the general formula; the general formula is the audited
proof).

**Open:** the slice clause (O5), the far-singleton inequality `Psi_0 > s`,
`RES'''` emptiness, the rest of E22, O4, and milestone 2. **This note is not
independently audited and not Lean-checked. No leaf is upgraded; O4 stays
OPEN; E22 stays OPEN; O5 stays OPEN; `(Info-Upper)` stays a conjecture; no
general lower bound and no milestone completion is claimed.**

## Ledger

- **Question.** At exactly `eps = 1/20`, gap-map leaves O4/E22 and O5/E23,
  the `B > L` slice half: state exactly what `(P-sound)` needs at `B > L`
  with the uniform-in-`B` requirement, and prove the slice statement or give
  the exact obstruction with exact values.
- **Result.** `(P-sound)` at `B > L` is Definition P with one `B`-free
  constant: for every truth `|S| <= B` and `n >= C_0 N*(B,L,2^-u)`, a
  verified output is wrong with probability at most `2^-u`. For any branch
  whose verified output has `|g| = L` and passes `Psi_long_{u+3}`, Theorem 2.1
  proves that this clause is **equivalent** to the `B = L` slice clause at the
  same `C_0` whenever `C_0 >= 25 * 2^200` (`2^205` for general `delta`): the
  `h = L` case uses `N*` monotonicity in `B`, the `h > L` case uses the
  audited strong guard SG-ALL (E20). Hence `B > L` adds no obligation
  beyond O5 once the guard is present. The guard is necessary: the audited
  witness `S = A^9 C^392` (`L = 400`, `h = 401`) makes the tag-11 anchor
  (and tag-8 Euler) branch return the length-`L` word `A^9 C^391` with
  probability `> 7/8` at `u = 3` for every finite `C_0`. The slice clause is
  O5, **OPEN**: the residual is `RES'''` and on the far-singleton subclass
  the single inequality `Psi_0 > s`; the exact obstruction is the res14
  tuple with `Psi_0 = -1/20 < s`, and no above-gate word with `Psi_0 <= s`
  is known.
- **Epistemic class.** Analytical research note: one interface reduction
  proved from audited imports, with exact bounded computation as evidence
  for the displayed instances; not Lean-checked; unaudited.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; the contiguous
  circular uniform-start read model; `L >= 2` (`L >= 400` for the O5
  statements); `u >= 3`; Definition P/V; the imports of Section 1 at their
  audited scopes with their repairs in force. No claim removed by an earlier
  audit is reintroduced.
- **Evidence.** Sections 2-4; `verify_506_x10_o4_bslice.py` blocks
  `[A]`-`[D]`.
- **Failed approaches.** Retrying the slice argument at `h > L` (the
  population spacing step fails, Remark 3.3); using an unguarded slice-only
  branch at `B > L` (refuted, Theorem 3.1); closing O5 from the recorded
  inequalities (the box is satisfiable with `Psi_0 < s`) or from the run
  structure (saturated) or from the no-hit route (disjoint from `RES'''`).
  None is retried here.
- **Recommended next packet.** The slice clause is O5: prove `Psi_0 > s` on
  the far-singleton subclass by a new joint-law lower bound
  (`Q <= 1/10` would suffice), or exhibit an above-gate word with
  `Psi_0 <= s`; separately, audit Theorem 2.1 and register the guarded
  branches' `B > L` clauses in the selector bookkeeping.
- **Branch and commit.** `research/506-s50-o4bslice-20261222`, based on
  `origin/optimal-noisy` (`4e6eebca`); signed commits per `AGENTS.md`,
  pushed by the ssh URL `git@github.com:ottojung/assemblyp1.git`.
