# Independent audit of the R2 low-distance closure note (#506 milestone 2, `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2l5audit-20261212`, based on `origin/optimal-noisy` at
`784542a` (the newest tip was pulled; the audited branch itself is based on
`aae3480`, an ancestor of the tip). The auditor wrote neither the audited
note nor its verifier. The audited objects are `docs/research/r2-low-distance-closure-506.md`
and `docs/research/verify_506_r2_low_distance_closure.py`, fetched from
`origin/research/506-s49-r2low5-20261212` at
`c0ae31860e707cc8e9f142c8f9d5581b2bf781b4` (one commit, signed, on top of
`aae3480`). The audited branch was not edited. Exactly `epsilon = 1/20`
throughout; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion; full `X8'` and milestone 2 remain open.

Context read on `origin/optimal-noisy` at `784542a`:
[r2-low-distance-next-506.md](r2-low-distance-next-506.md) with
[r2-low-distance-next-audit-506.md](r2-low-distance-next-audit-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md) with
[r2-low-distance-final-audit-506.md](r2-low-distance-final-audit-506.md),
[r2-low-distance-residual-506.md](r2-low-distance-residual-506.md) with
[r2-low-distance-residual-audit-506.md](r2-low-distance-residual-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
with [long-read-branches-shared-verify-audit-506.md](long-read-branches-shared-verify-audit-506.md),
[short-read-shared-verify-506.md](short-read-shared-verify-506.md) with
[short-read-shared-verify-audit-506.md](short-read-shared-verify-audit-506.md),
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) with
[nstar6-audit-506.md](nstar6-audit-506.md),
[middle-band4-c1-length-506.md](middle-band4-c1-length-506.md) with
[middle-band4-audit-506.md](middle-band4-audit-506.md), and the scope lock
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion finite verifier:
[`verify_506_r2_low_distance_closure_audit.py`](verify_506_r2_low_distance_closure_audit.py)
(standard library only; exact `int`/`Fraction` arithmetic in every check; no
Monte Carlo; it imports neither the audited verifier nor any shipped
verifier and reimplements the `C_506` enumeration, the TV computation and the
support-lemma instances from the definitions). It prints
`r2-low-distance-closure audit checks passed (557283 exact checks)` in well
under a minute on this host.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Repairs: exact `C_506` TV minima `413/1125` (`L=2`, 640 classes), `24367/36000` (`L=3`, 284 classes), first difference at size 2, withdrawn unbounded-ratio sentence | **PASS** (Sec. 2): all four reproduced by an independent enumeration; the old subset values `413/225`, `24241/13500` also reproduce |
| 2 | `F_L` mismatch bound `C >= 49g^2/(450L^2h^2)`, `g = gcd(2L,h)`, and the first-marginal obstruction at `g = 1` | **PASS** (Sec. 3): the algebra is exact and follows from the support/TV theorem at `m=1`; the `1/lcm` quantum is attained; the uniform `c/h^2` bound is honestly left open |
| 3 | `(LOW-D-C1)` with `c_D = 98/225` for all same-length pairs, equal-length `(LOW-D)` follows, unequal lengths open | **PASS** (Sec. 4): Theorem 3.1, Corollary 3.2 and Theorem 3.3 re-derive; the support lemma is imported audited and finitely corroborated; unequal lengths are correctly left open |
| 4 | `(LOW-ML'-ALG)` blockers stated as blockers of these candidates only; fastest proved methods; `(C1)`-length method statistically unconditional | **PASS** (Sec. 5): the language is candidate-only, the four rows are correct, and the `(C1)` union bound closes with an explicit absolute `C` now that `(LOW-D-C1)` is proved |
| 5 | `X8'` restatement: exactly what is discharged at which scope | **PASS with one scope clarification** (Sec. 6): the `L < 400` slice is in the shipped `SHORT` branch, `H'` is a Definition-P branch (the shipped tag 5 still schedules the older `H_gamma3`), `R2_open'` is not discharged |
| 6 | Verifier runs and is exact; merge safety | **PASS with one minor exactness note** (Sec. 7): it runs in ~19 s and ends `442325 exact checks`; all proof checks are `int`/`Fraction` except one float comparison at line 188; `git merge-tree` into the current tip is clean, with one non-merge commit in `origin/optimal-noisy..c0ae3186` |

Headline: **no mathematical error was found in the audited note's proved
statements.** The exact TV enumeration, the equal-length support/TV theorem,
`(LOW-D-C1)`, the `F_L` mismatch bound with its obstruction, and the
`(LOW-ML'-ALG)` blocker list survive independent re-derivation. The notes
below are one verifier exactness remark and one `X8'` scope clarification.
The residual unequal-length `(LOW-D)`, the uniform `F_L` mismatch bound,
`(LOW-ML'-ALG)`, the `(C1)` word and full `X8'` stay open.

## 1. Method

I re-derived every analytic claim of the audited note from the definitions
and the cited audited statements, without using the audited text's arithmetic
as an input. I then wrote an independent exact verifier for the finite
computations and endpoint inequalities, including a from-scratch `C_506`
enumeration (group all circular words by their `L`-window multiset; keep a
primitive word iff its whole fibre is one rotation class). I ran the audited
verifier separately:
`python3 verify_506_r2_low_distance_closure.py` ends
`r2-low-distance-closure checks passed (442325 exact checks)` in about 19 s.
No verdict rests on agreement between agents: each is either a
re-derivation recorded here or an exact computation in
[`verify_506_r2_low_distance_closure_audit.py`](verify_506_r2_low_distance_closure_audit.py).

## 2. Item 1: the repairs (Sec. 2 of the note)

**Exact enumeration.** The residual verifier's TV block enumerated only
primitive words with a single-cycle `(L-1)`-mer graph; that is sufficient for
a singleton fibre, not necessary. The audited note instead groups **all**
circular words of each length by their `L`-window multiset and keeps a
primitive word only when every word in the fibre is a rotation of it. My
independent implementation of exactly this definition gives

| read length | classes | minimum `TV·max(h_S,h_T)` | argmin (lengths) |
|---|---|---|---|
| `L=2`, lengths `2..6` | **640** | **`413/1125`** | `AAAAC`/`AAAAAC` `(5,6)` |
| `L=3`, lengths `3..5` | **284** | **`24367/36000`** | `AAAC`/`AAAAC` `(4,5)` |

and, for the old restricted reading (primitive plus single-cycle graph,
deduplicated by rotation class), `20` classes with `413/225` at `L=2` and
`188` classes with `24241/13500` at `L=3`. These are exactly the four old
values and the two reprinted old classes. The argmin TV values were also
recomputed from direct `Fraction` read laws (`413/6750 = (413/1125)/6` and
`24367/180000 = (24367/36000)/5`), not only from the integer numerators.
The claimed consequence `C·maxh^2 >= 3/2` of the residual note indeed fails
at the exact minima: `(413/1125)^2/2 = 170569/2531250 < 3/2` and
`(24367/36000)^2/2 = 593750689/2592000000 < 3/2`.

**First difference at size 2.** For the `480/488` pair (`U2`, `V2`) I
recomputed: all cyclic `k`-mer frequencies agree for `k = 1,2,3`; all letter
frequencies agree; the lag-3 pair `(C,A)` has counts `101/480` in `U2` and
`51/244` in `V2`, which differ. A two-position pattern at offsets `(0,3)`
has size `2`, so the residual sentence "the first possibly differing pattern
size is at least `4`" is false and the audited note's correction is right.
The qualitative lcm-loss conclusion is unchanged: Corollary 4.2 at `k=2`
gives `lambda^4/(8·29280^2) = 4802/(50625·29280^2)`, far below
`1/488^2`.

**Withdrawn unbounded-ratio sentence.** The audited note withdraws the
residual short-answer sentence "the ratio is unbounded already against the
fixed `V`". I checked the recorded reason: `U2` is primitive but `U2^t` is
imprimitive for `t = 2,3,5` (in general it has period `|U2|`), so the power
scaling leaves `C_506`; at `t=2` the length-400 de Bruijn graph of `U2^2`
has 480 distinct edges with multiplicity 2 and in-degree = out-degree `2`
at every vertex. The audited note's statement that no family with
`h_S/gcd -> infinity` in `C_506` is proved, and that the question is open,
is correct. The history is not edited: the residual note keeps the
withdrawn sentences, and the closure note says so.

Verdict: **PASS**.

## 3. Item 2: the `F_L` mismatch bound (Sec. 4 of the note)

`F_L = A^{L-1}CGT A^{L-3}C` has length `2L` and letter counts
`(2L-4,2,1,1)`. If `T in C_506` has `h = |T|` and different letter
frequencies, then the first non-zero marginal of `D = p_{F_L} - p_T` has
order `m = 1` (all one-coordinate marginals are the letter-frequency
difference). Theorem 3.1 at `m=1` gives

```
C >= lambda^2/(2·lcm^2) = (98/225)/lcm^2,   lcm = 2Lh/g, g = gcd(2L,h),
   = 49 g^2/(450 L^2 h^2) >= 49/(450 L^2 h^2),
```

which I checked exactly on several `(L,h)` pairs, including `h = 2L`
(where it is `98/(225h^2)`, the equal-length constant). The statement
"uniform `c/h^2` exactly when `g/L` is bounded below" is correct.

**First-marginal obstruction.** The `G`-frequency difference is
`|1/(2L) - c_T/h| = |h - 2L c_T|/(2Lh)`, an integer multiple of `1/lcm`.
At `g = 1`, `h = 2L+1`, `c_T = 1`, it equals `1/(2Lh) = 1/lcm` exactly
(checked for `L = 2,400,1000` and by the displayed algebra for all `L`).
Hence no argument that uses only the first marginal can improve the
`L^{-2}` factor: the quantum itself is `1/(2Lh) = 1/lcm`, not `1/h`. The note records
this as a method obstruction, not an impossibility proof, and states that
the uniform bound for mismatch rivals is open with no `C_506` rival
exhibited. That is honest and correct.

Minor: the note says the same argument at `m=2,3` improves Lemma 5.4's other
cases; this is right, but those cases are already uniform when letters match
(Sec. 4.2), so nothing rests on it.

Verdict: **PASS**.

## 4. Item 3: `(LOW-D-C1)` and equal-length `(LOW-D)` (Sec. 3 and 5)

This is the strongest new claim and I re-derived it in full.

**Theorem 3.1.** Let `S,T` be circular words of lengths `h_S,h_T >= L` with
`p_S != p_T`, and let `m` be the least order of a non-zero marginal of
`D = p_S - p_T`, with `D_J != 0`, `|J| = m`. Data processing gives
`TV(q_S,q_T) >= TV((q_S)_J,(q_T)_J)`. The marginal collapse
`K^{⊗m} D_J = lambda^m D_J` is correct: expanding
`K^{⊗m} = sum_{T subseteq J} lambda^{m-|T|}(1-lambda)^{|T|} Pi_T`, every
`Pi_T D_J` with `T != J` is a marginal of `D` of order `< m` (zero), and
`Pi_J D_J` is the total mass of `D_J` (zero) times the uniform law. The
entries of `D_J` are `(c_S lcm/h_S - c_T lcm/h_T)/lcm`, integer multiples of
`1/lcm`. The support lemma (imported, audited in
[nstar6-same-length-support-506.md](nstar6-same-length-support-506.md) via a
Fourier induction) gives `|supp D_J| >= 2^m`, hence
`||D_J||_1 >= 2^m/lcm` and
`TV >= (2lambda)^m/(2lcm)`. Finally
`C >= TV^2/2` by the re-proved reduction
(`C >= -log BC_{1/2} = -log(1-H^2) >= H^2` and
`TV^2 <= 2H^2` by Cauchy-Schwarz), giving
`C >= (2lambda)^{2m}/(8lcm^2) >= 98/(225lcm^2)`
because `4lambda^2 = 784/225 > 1`.

The one imported ingredient is the support lemma. My verifier corroborates it finitely
(exhaustive `m=1,2` over a 3-letter alphabet with values in `{-1,0,1}`; parity
and tensor families at `m=3`; and exact-rank injectivity of the marginal map
on every support of size `< 2^m` for `(m,q) = (2,4)` and `(3,2)`, all sizes
for `(3,3)` up to 3 and sampled sizes 4-7). The collapse was checked exactly
on explicit `m=1` (`AAC`/`AAG`) and `m=2` (`AACC`/`ACAC`) instances.

**Corollary 3.2 (equal lengths).** For same length `h`, `lcm = h`, and
`p_S != p_T` follows from the singleton fibre: if the window laws agreed,
`T` would lie in `S`'s fibre and be a rotation of `S`. So
`C >= 98/(225h^2)` and `TV >= lambda/h`. The equal-length case of
`(LOW-D)` follows with `c_D = 98/225`. (The constant is not optimised; the
`m`-dependent form `(2lambda)^{2m}/(8h^2)` is better for `m >= 2`. The
nstar6 KL bound does not give this: Chernoff information is at most KL, so a
KL lower bound does not imply a `C` lower bound. The TV route is the new
ingredient.)

**Theorem 3.3 (`(LOW-D-C1)`).** Since `(C1)` truths are in `C_506`, Corollary
3.2 applies to every same-length `(C1)` pair, with no residual case: the
final note's residual `m >= 4` case is included with the stronger
`C >= (2lambda)^8/(8h^2)`. The `(C1)` hypothesis is indeed unnecessary
beyond `S in C_506`. I also note the bound in fact extends to every
same-length `T` not a rotation of `S`, not only `T in C_506`, because the
singleton fibre is taken over all circular words; the note states the
weaker, safe form.

**Unequal lengths.** Theorem 3.1 gives
`C >= (98/225)/(h_T^2 (h_S/gcd)^2)`, so `(LOW-D)` follows exactly when
`h_S/gcd` is bounded, and the quantisation `1/lcm` is attained in general
(e.g. `|1/480 - 1/488| = 1/29280`). The note correctly leaves the unbounded
case open with no proof and no counterexample. This is a method obstruction,
not an impossibility proof.

**Independently recomputed finite ingredients.** For every equal-length pair
in the exact `C_506` classes at `L=2` (lengths `<=6`, 87836 pairs) and `L=3`
(lengths `<=5`, 22666 pairs): `|supp D_J| >= 2^m`, `D_J` entries in
`(1/h)Z`, `TV >= (2lambda)^m/(2h)` (hence `TV >= lambda/h`), and
`TV^2/2 >= 98/(225h^2)`. The minima of `TV·h` are `217/225` and
`13433/13500`, matching the audited verifier.

Verdict: **PASS**.

## 5. Item 4: `(LOW-ML'-ALG)` (Sec. 6 of the note)

The note states, for each of six candidate certificates, the exact failing
clause: (a) `STRUCT`+P3 fails at `(P-sound)` (P3 proves nothing outside its
bounded-defect subclass; the note explicitly does not claim P3 outputs a
wrong word); (b) the `Sep` tags fail at `(P-complete)` on `F_L` and the
low-separation `(C1)` family (`dmin(F_L) = 2` is below every tier
threshold); (c) uncapped `SHORT` fails at work (`4^L` words at `n = L`);
(d) the sparse-payload tag fails at `(P-sound)` for want of a proved
separation at the promise scale (at `B = h = 2L+1`, `g=1`, the proved
exponent is `Theta(u/L)`, which I recomputed as
`~(16·49/1800)u/L`); (e) the exact-ML tag fails at work; (f) the `(C1)` tag
fails at the missing word decoder. Every one is phrased as a failure of that
construction, and the note says "failed constructions, not impossibility
proofs" and "neither proved nor refuted". That is the honest reading.

**Fastest proved methods.** The four rows are correct:
enumeration ML `O(4^{Bcap} n Bcap L)` (competitive conditional on general
`(LOW-D)`; the trivial-verifier packaging violates the `O(nL)` work clause,
so it is not a Definition-P branch), `(C1)` ML at the `LenCert` length
`O(4^h n h L)` with `h <= L^2`, the P3 `F_L` decoder `O_Q(nL+L)` at fixed
`Q=4` (decoder only, no certificate), and dense-split P1 `O(nL+L)` at
exponential sample scale (not competitive). `sum_{h<=Bcap}4^h <= (4/3)4^{Bcap}`
and `n h L >= nL^2` are checked exactly.

**The `(C1)` row is now statistically unconditional.** This is the one
status change I re-checked in detail. With `(LOW-D-C1)` supplied by Theorem
3.3 (`c_D = 98/225`), the fixed-length union bound is
`4^h exp(-n c_D/h^2)` at
`n >= C N* >= C c_B h^4 u/L` (`B >= h`, `X5(2)`), hence an exponent
`>= C c_B c_D (6/5) h u` (using `h >= 6L/5`), which dominates
`h ln 4 + (u+1) ln 2` once `C` is large. With the explicit absolute
`C = 2^18 = 262144` I checked
`C c_B c_D (6/5) >= ln4 + ln2` exactly (`c_B = 1/52500`,
`c_D = 98/225`, `ln4 <= 7/5`, `ln2 <= 7/10`), with a large margin at
`h >= 480`, `u >= 3`. The remaining conditionality is only on the audited
imports (`LenCert`, `X5(2)`, `X2'(c)`), not on an open conjecture. One
display point: the union as written is over `4^h` words while
`(LOW-D-C1)` is stated for `T in C_506`; this is harmless because Theorem
3.1 gives `c_D/h^2` for every length-`h` `T` not a rotation of `S` once
`S in C_506` (singleton fibre), but the note should cite that stronger form
rather than `(LOW-D-C1)` alone.

Verdict: **PASS**.

## 6. Item 5: `X8'` restated (Sec. 7 of the note)

`X8'` under Definition P asks for `out_8` with home class
`H_8 = R2 = {S in C_506 : 6L/5 <= |S| < K}`, absolute `c_8, C_{0,8}`,
`N_8 <= c_8 N*`, `(P-complete)` on the full `H_8`, `(P-sound)` for every
truth `|S| <= B`, `O(nL)` work. The note's restatement is:

* **`L < 400` slice: discharged at the `SHORT` branch's audited scope.**
  `SHORT` (tag 10) is promise-certified with home class the union over
  `L < 400` of `H(L) = {|S| < K4(L)} = R0 ∪ R1 ∪ R2 ∪ R3`, constants
  `C_0 = 2^4096`, `c_q = 2^4140`. Since `K4 = max(64K, ...) > K`, the
  `L < 400` part of `R2` is inside `H(L)`. I checked the definitional
  inclusion and the `c_q` arithmetic (`2^4096·400^2·10^8 < 2^4140`). This is
  the shipped branch.
* **`L >= 400`, tier classes `H'`: discharged as a Definition-P branch.**
  `H' = {400<=L<410, dmin>=8L/25-1} ∪ {410<=L<4000, dmin>=29L/100-1} ∪
  {L>=4000, dmin>=13L/50-1}` is the home class of `B_gamma3` with tier B
  extended to `L >= 410` (final note Theorem 3.4, audited PASS), constants
  `C_0 = 10^13`, `c_q = 1.4·10^13`. One clarification: the shipped tag-5
  composition at the current tip still schedules the older
  `H_gamma3` (tier B from `L = 1000`); the `H'` extension is a proved branch
  theorem, not yet wired into that composition. Also, the tier classes are
  written without the `S in R2` qualifier (the final audit noted this); the
  branch guards supply it. Neither point changes the mathematical status.
* **`R2_open'`: not discharged.** `R2_open' = R2 \ H'` at `L >= 400` is the
  three-range set displayed in the note (the set algebra is exact once
  `H'` carries `S in R2`). It contains `F_L` for every `L >= 400` (`F_L` is
  in `R2` for `L >= 27` and `dmin = 2` is below every threshold, all of
  which are `>= 103` at `L = 400`) and the low-separation `(C1)` family
  (`dmin <= L/5`). Missing there: general unequal-length `(LOW-D)`, the
  uniform `F_L` mismatch bound, and any `O(nL)` promise-certified branch.
* **Full `X8'`: OPEN. Milestone 2: OPEN.** Correct, no completion claimed.

Verdict: **PASS with the scope clarification above**.

## 7. Item 6: the audited verifier and merge safety

**Run.** `python3 verify_506_r2_low_distance_closure.py` completes in about
19 s and ends
`r2-low-distance-closure checks passed (442325 exact checks)`. The
enumeration output is `640`/`413/1125` and `284`/`24367/36000`, matching my
independent enumeration; the equal-length ingredient output is `87836`
pairs with minimum `TV·h = 217/225` and `22666` pairs with `13433/13500`.

**Exactness.** The proof checks use integers and `Fraction`s (TV via integer
numerators, the support and collapse checks, the `F_L` constants, the
enumeration arithmetic). One check is not exact: line 188,
`check(-math.log(1 - float(h2)) >= float(h2), ...)`, compares floats; the
docstring's "no floating point in any check" is therefore one line too
strong. The inequality is true and the check is harmless, but it should be
replaced by an exact rational partial-sum bound or labelled approximate.
There is no Monte Carlo block. The count `442325` is dominated by block F:
`110502` equal-length pairs times four inequalities is `442008`, leaving
`317` other checks; the count is honest but mostly one repeated family of
checks.

**Merge safety.** With `origin/optimal-noisy` at
`784542a66aff0c75678fbeffea36c75e3a899040` and the audited branch at
`c0ae3186`:

* `git merge-base origin/optimal-noisy c0ae3186 = aae3480` (the branch base);
* `git rev-list --count origin/optimal-noisy..c0ae3186 = 1`;
* `git log --merges origin/optimal-noisy..c0ae3186` is empty (0 merge
  commits; the single commit is `c0ae318`);
* `git merge-tree --write-tree origin/optimal-noisy c0ae3186` exits `0`
  with tree `158e6b7ee8ed8275a5ed61bab7f62b9c2e26d9e9` and no conflicts.

Verdict: **PASS with the verifier exactness note; merge safety PASS.**

## 8. Non-blocking repairs and remarks

1. Verifier line 188: replace the float comparison by an exact rational
   lower bound for `-log(1-x)` (e.g. `x + x^2/2 + x^3/3`), or label it
   approximate; the docstring's exactness claim should then match.
2. `X8'` Sec. 7: say explicitly that the `H'` discharge is at the
   Definition-P branch level and that the shipped tag 5 still schedules
   `H_gamma3`, and add the `S in R2` qualifier to the `H'` display.
3. `(C1)` row of Sec. 6.3: cite the all-`T` form of Theorem 3.1 (or
   Corollary 3.2) for the `4^h` union, not only `(LOW-D-C1)`.
4. Sec. 2.3/3.3 are precise; Sec. 7's phrase "general `(LOW-D)` for unequal
   lengths" could repeat that the bounded-ratio case is proved and only the
   unbounded-ratio case is open.
5. No change is needed for the exact TV minima, the first-difference
   correction or the withdrawal: they are correct as written.

## Ledger

* **Question.** Independent audit of the R2 low-distance closure note and
  its verifier at `c0ae3186`: the four residual-audit repairs (exact `C_506`
  TV enumeration, first-difference size, unbounded-ratio sentence), the
  `F_L` mismatch bound and its first-marginal obstruction, `(LOW-D-C1)`
  with `c_D = 98/225` and the equal-length case of `(LOW-D)`, the
  `(LOW-ML'-ALG)` blocker statements and fastest proved methods, the `X8'`
  restatement, the verifier and merge safety.
* **Result.** All six items pass; one `X8'` scope clarification and one
  verifier exactness remark are non-blocking. The exact minima are
  independently `640`/`413/1125` and `284`/`24367/36000` (old subset
  `20`/`413/225`, `188`/`24241/13500`); the first difference is at size 2
  (lag-3 `(C,A)`); the unbounded-ratio sentence is correctly withdrawn.
  `C >= 49g^2/(450L^2h^2)` is correct with the `g=1` quantum obstruction
  exact. Theorem 3.1, Corollary 3.2 and Theorem 3.3 re-derive; `(LOW-D-C1)`
  is proved with `c_D = 98/225`, equal-length `(LOW-D)` follows, unequal
  lengths stay open. The blockers are candidate-only and the `(C1)`-length
  statistical prerequisite is now unconditional modulo audited imports.
  The audited verifier runs in ~19 s with 442325 checks (one float check);
  the branch merges cleanly into `784542a` with no merge commits.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their scopes, exact finite
  computations in my 557283-check verifier, and a separate run of the
  audited verifier. No Lean, no general lower bound, no milestone
  completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`;
  `C_506` as the primitive circular singleton own-length `L`-spectrum fibre
  class over all circular words; Definition P/V (audited); the audited
  support lemma (nstar6) and collapse; `X5(2)` with `c_B = 1/52500`,
  `X5(3)`, `X2'(c)`; `LenCert` at `L >= 2^40`, `h <= L^2`; P3 at fixed `Q`
  (source fact); `B_gamma3` at its audited tiers including final Theorem
  3.4 for `H'`; the `SHORT` branch for `L < 400`.
* **Evidence.** The re-derivations in Secs. 2-7;
  [`verify_506_r2_low_distance_closure_audit.py`](verify_506_r2_low_distance_closure_audit.py)
  (557283 exact checks, no Monte Carlo); the audited verifier run separately
  (442325 checks); the git commands of Sec. 7; the notes cited in the
  header.
* **Failed approaches.** Enumerating `C_506` through the single-cycle-graph
  criterion (a strict subset, as the residual audit found); treating
  `M_k` equality for `k <= 3` as equality of all pattern frequencies of size
  `<= 3` (the lag-3 pair differs); scaling `U2` to make `h_S/gcd` unbounded
  (the powers are imprimitive); transferring the nstar6 KL bound to
  Chernoff information (`C <= KL`, so the direction is wrong); removing the
  `L^{-2}` factor from the `F_L` mismatch bound with a first-marginal
  argument (the `1/lcm` quantum is attained at `g=1`); reading the shipped
  tag 5 as already implementing the `H'` extension.
* **Recommended next packet.** (i) Unequal-length `(LOW-D)` with unbounded
  `h_S/gcd`: a statistic with `1/h_T` quantisation, or a `C_506`
  counterexample with `C h_T^2 -> 0`. (ii) `F_L` mismatch rivals: a
  higher-order separation at `1/h` when `g = 1`, or a rival family proving
  the `L^2` loss necessary. (iii) `(LOW-ML'-ALG)`: an `O(nL)` `(P-sound)`
  certificate for P3's output, or a hardness result; a sub-exponential
  `(C1)`-word decoder. (iv) Wire the audited `H'` extension into tag 5 and
  audit the integration. (v) Apply the four non-blocking repairs of Sec. 8.
* **Branch and commit.** `research/506-s49-r2l5audit-20261212`, based on
  `origin/optimal-noisy` at `784542a`; this note and its verifier are
  committed on the branch (signed commits). Not merged.
