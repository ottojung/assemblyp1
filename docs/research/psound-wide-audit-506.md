# Independent audit of psound-wide-506.md (#506, milestone 2, leaf O7): PASS with repairs R-W1..R-W8

Status: **independent audit**, session 50, 2026-12-13, branch
`research/506-s50-psound5audit-20261213`. The auditor wrote neither the
audited note nor its verifier. Audited source, fetched from
`origin/research/506-s50-psound5-20261213` at `45335f29` (its stated base
is `origin/optimal-noisy` at `5872bdda`); this branch is based on that
commit and merged `origin/optimal-noisy` (at `e20fe384` when this audit
started) into it first. Files audited:
`docs/research/psound-wide-506.md` and
`docs/research/verify_506_psound_wide.py`.

Companion independent verifier (auditor's code; it imports neither the
audited verifier nor any other branch verifier):

    python3 docs/research/verify_506_psound_wide_audit.py

It uses only the standard library, integers and `Fraction`, no randomness
and no floating point in any decision; it runs 6841 exact checks. Exact
integer/`Fraction` arithmetic is used for every structural, algebraic or
arithmetic claim.

Context read first: the scope lock in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); on
`origin/optimal-noisy`, [m2-gap-map-506.md](m2-gap-map-506.md) §O7, the
self-check, cross-length (with audit and re-audit), non-spread and
noncentrality notes with their audits; and the imports at their sources:
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md) (Lemmas A, 5.1, 5.2,
Proposition 4.1), [composition3-promise-506.md](composition3-promise-506.md)
§1.2, §X1', §X5 with [composition3-audit-506.md](composition3-audit-506.md).

Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is
considered. No Lean, no milestone completion, no benchmark lower bound is
claimed or found here.

## 0. Verdict summary

Notation as in the audited note: `K(a,a) = 19/20`, `K(a,b) = 1/60`
(`a != b`), `lambda = 14/15`, `p_S` the normalised `L`-spectrum of `S`,
`q_S = K^{tensor L} p_S`, `N*` the `B`-knowing minimax requirement of
composition3 §1.2, `D_J` the `J`-marginal of `p_S - p_T`.

| # | Item | Verdict |
| --- | --- | --- |
| 1 | Lemma Upoly `N*(B,L,2^-u) <= 4 B^4 (B+u)`: TV bound, audited nstar8 imports, ML union bound, quantifiers in `B,L,u` | **PASS with repair R-W4** (the same-length `p_S != p_T` step cites (N8-4.1), which is audited for cross-length pairs only; the same-length case is immediate from the singleton-fibre definition). The TV chain, the Bhattacharyya/Hellinger step, the `4^{B+1}` union bound and the log inequality are correct |
| 2 | Proposition 4.1: `S_L, g_L in C_506(L)` for `L >= 10`, `S_L` non-spread, `D_9(g_L) = 2D_9(S_L)`, width-`L` gap `1/m` at `A^L`, primitivity | **PASS**. The Parikh argument for `S_L`, the Eulerian forcing argument for `g_L` and the run-length primitivity argument are all correct; independently recomputed for every `L = 10..32` (complete fibre enumeration, not the shipped Euler backtracking) |
| 3 | Theorems W(a)/N(a) completeness (no spread) and W(b)/N(b) soundness under an explicit noncentrality condition | **PASS with repair R-W5**: the statements are correct, but Lemma W1's explicit computation uses `15/14` for the diagonal of `K^{-1}`, while `K^{-1} = (15/14) I - (1/56) J` has diagonal `59/56`. Corrected: range `(59/56)^L*60/59 <= b_L`, variance base `(871/784)(19/20) = 16549/15680 < (21/20)^2`, exact `sigma_W^2(A^10) = 0.516031...`, not `0.778371...`. Every stated bound and every downstream use survives |
| 4 | §3 thresholds for the `L = 10` pair `S = A^15 C`, `g = A^22 C A^8 C`: rejection for all `n >= 13,484,419` (`Psi_W`) and `n >= 3,888,421` (`Psi_N`) | **PASS with repairs R-W1 and R-W2**: both statements are true and the two numbers are correct, but the proof applies Theorem W(b)/N(b) at `n` where the length header `m <= U` fails (`U = 1 < 32` at `n = 13,484,419`; `m <= U` returns only at `n >= n_hdr = 2,638,827,906,663`); the missing case split is easy. The inference `N*(32,10,1/8) >= 6` from (X5-2) is not valid (`N*` is an infimum; the bound is `131072/21875 = 5.9918...`), so the sufficient constants become `2,250,456` and `648,951` |
| 5 | Theorem Obstruction: for every fixed `C > 0` there are `L`, `B = 2L+12`, `n >= C N*(B,L,1/8)` with `Pr_S[Psi_W accepts g_L] >= 7/8` (likewise `Psi_N`, `Psi_W and Phi_L`) | **PASS with repair R-W3** (the proof fixes `u = 3`; the statement should say so). The quantifier order is exactly the negation of the scope-lock target's "exists C forall B,L,..."; the header and acceptance inequalities are correct and are independently reproduced at the exhibited `(C,L)` |
| 6 | `Phi_L` local Lemma-A conditions: necessary on the census, not sufficient | **PASS with repair R-W6** (the `L = 5` witness named in the note is `AAACACAAC`; the note's verifier rechecks `AAACAACAC` instead -- both are valid witnesses, independently checked here). The census table is reproduced by a direct Parikh-fibre enumeration |
| 7 | `U < L` branch reduces (mod (X1'-3)) to `B = L = h`, where the truth's own length header fails | **PASS** (the constant condition `C c_B >= (4/3)G'` is stated in §5 but not in the §0 verdict row) |
| 8 | Statements no broader than proved, in particular the obstruction does not rule out lag-aggregated checks or every width-`L` method | **PASS with repairs R-W7 and R-W8**: the obstruction is correctly confined to `Psi_W`, `Psi_N`, `Psi_W and Phi_L`; the lag-`(L-1)` pair-marginal remark is not proved in the note and should be labelled heuristic; "finite grid `L <= 24`" is really `L in {4..16,18,20,24}` |

No item is a FAIL. The note's main new results (Lemma Upoly, Proposition
4.1, Theorem Obstruction) are correct. The two substantive errors are in
the proof of Lemma W1 (the inverse-kernel diagonal) and in the `N* >= 6`
inference; both have exact, small repairs, and neither changes a proved
inequality or a theorem.

## 1. Lemma Upoly (load-bearing, new)

### 1.1 Re-derivation

Let `[S] != [T]` be classes in `C_506(L)` with `|S|,|T| <= B`. Then
`p_S != p_T`: for distinct lengths this is (N8-4.1), audited in
[nstar8-audit-506.md](nstar8-audit-506.md) for cross-length class pairs;
for equal lengths it is immediate, because `p_S = p_T` would put `T` in the
singleton fibre of `S`, so `[T] = [S]`. The note cites (N8-4.1) for both
(repair R-W4); the conclusion is correct.

Choose `J` minimal with `D_J != 0`, `m = |J| >= 1`; all proper marginals of
`D_J` vanish and its total mass is zero, so (N8-5.2) gives the exact
collapse `K^{tensor m} D_J = lambda^m D_J`. Data processing for TV and this
collapse give

    TV(q_S,q_T) >= (1/2) ||K^{tensor m} D_J||_1 = (1/2) lambda^m ||D_J||_1.

`D_J` is a nonzero signed measure on `Sigma^m` with all marginals of order
`< m` zero, so (N8-5.1) gives `|supp D_J| >= 2^m`. Every entry of
`D = p_S - p_T` is an integer combination of `1/h` and `1/h'`, hence a
multiple of `unit = gcd(h,h')/(h h')` at distinct lengths and of `1/h` at
equal lengths; in both cases `unit >= 1/B^2`. Therefore
`||D_J||_1 >= 2^m/B^2` and, since `2 lambda = 28/15 > 1`,

    TV(q_S,q_T) >= (1/2)(2 lambda)^m / B^2 >= 14/(15 B^2).        (TV)

For the error bound, put `a = sqrt(q_S)`, `b = sqrt(q_T)`,
`H^2 = sum (a-b)^2 = 2(1-BC)` with `BC = sum sqrt(q_S q_T)`. For one read,
`Pr_S[q_T >= q_S] <= E_S sqrt(q_T/q_S) = BC` (Markov), hence `BC^n` over `n`
reads. Cauchy-Schwarz on `|a-b|(a+b)` gives

    2 TV = sum |a^2-b^2| <= sqrt(H^2) sqrt(4-H^2) <= 2 sqrt(H^2),

so `H^2 >= TV^2` and `BC = 1 - H^2/2 <= exp(-H^2/2) <= exp(-TV^2/2)
<= exp(-98 n/(225 B^4))`. The maximum-likelihood estimator over the
`<= sum_{h<=B} 4^h < 4^{B+1}` classes errs with probability at most
`4^{B+1} exp(-98n/(225 B^4))`. At `n = 4B^4(B+u)` the exponent is at least
`(392/225)(B+u)` and the left side `(B+1) ln 4 + u ln 2` is at most
`(7/5)(B+1) + (7/10)u`; the difference is

    (77/225) B + (469/450) u - 7/5 >= 1085/450 > 0

(verifier [A11][A12]; `ln 2 < 7/10` is the exact atanh-series bound
[A1][A2]). Hence the error is `<= 2^-u` at that `n`, i.e.
`N* <= 4B^4(B+u)`.

### 1.2 Quantifiers and scope

* The statement is `for all B >= L >= 2 and integers u >= 3`; the proof uses
  `B` only through `|S|,|T| <= B` and the class count, and `u` only through
  `delta = 2^-u`, so it is uniform in both. `L` enters only through the
  class.
* `N*` is an infimum over estimators that may know `B` (composition3
  §1.2); the ML estimator above is exactly such an estimator, so the bound
  is an upper bound on the infimum. No integrality of `N*` is used here
  (contrast R-W2 in §4.2).
* (N8-5.1) and (N8-5.2) are general statements about signed measures on
  `Sigma^m`; they are used at exactly that scope. (N8-4.1) is the only
  import whose citation is one step too wide (R-W4).
* The bound is deliberately weaker than `X5(5)` (`N* <= C B^4 t/L`, still
  OPEN): `4B^4(B+u)` has the extra `(B+u) L/t` factor. `X5(5)` and uniform
  cross-length `(US)` are not used.

Independent finite checks (my verifier [D]): for `L = 2` and `L = 3` and all
pairs of class words with `h <= 8` (1081 pairs at `L = 3`), I recomputed the
minimal nonzero marginal, `|supp D_J| >= 2^m`, the unit divisibility, the
exact collapse `K^{tensor m} D_J = lambda^m D_J`, and the exact TV over all
`4^L` reads with `TV >= 14/(15B^2)`. All pass.

## 2. The family (`L >= 10`)

`S_L = A^(L+5) C` (`h = L+6`), `g_L = A^(L+12) C A^(L-2) C`
(`m = 2L+12 = 2h`).

* **Primitivity.** `S_L` has one `C`. For `g_L` the cyclic run lengths are
  `(L+12, 1, L-2, 1)`. If `g_L = T^r` with `r >= 2` and `T` primitive, then
  `T`'s circular last and first runs are different letters, so `g_L` has
  exactly `r` times `T`'s run count; a non-monochromatic `T` has `2s` runs,
  so `2sr = 4`, and `r >= 2` forces `(s,r) = (1,2)` and run lengths
  `(x,y,x,y)`, contradicting `L+12 != L-2` (and `y = 1`). A monochromatic
  period is impossible. The note's argument is this, compressed; it is
  correct.
* **`S_L in C_506(L)`.** Any word with the same cyclic `L`-spectrum has the
  same length (the total window count) and, summing letter counts over
  windows, the same Parikh vector `(L+5,1,0,0)`; all such words are
  rotations of `S_L`.
* **`g_L in C_506(L)`.** The order-`(L-1)` spectrum graph has vertices
  `X = A^(L-1)` and `v_j = A^(L-2-j) C A^j` (`0 <= j <= L-2`) and edges
  `A^L` (loop at `X`, 13), `e_0 = A^(L-1)C` (`X -> v_0`, 1),
  `e_j = A^(L-1-j) C A^j` (`v_{j-1} -> v_j`, 2, `1 <= j <= L-2`),
  `e_{L-1} = C A^(L-1)` (`v_{L-2} -> X`, 1), and `b = C A^(L-2) C`
  (`v_{L-2} -> v_0`, 1); total `13+3+2(L-2) = m`. I re-derived the forcing:
  `X` is left once (only `e_0` leaves it) and entered once (only `e_{L-1}`
  enters it, and it must be last, since after it only loops at `X` remain
  and no unused edge elsewhere is reachable); the trail from `v_0` to
  `v_{L-2}` uses two copies of each `e_j` and one `b`, so `b` is forced
  between the two indistinguishable strands. The edge-type sequence is
  therefore forced up to rotation, and all 13 identical loops at `X` form
  one block; the unique rotation class is `[g_L]`.
* **Spectra.** `D_9(g_L) = 2 D_9(S_L)` for `L >= 10` (the short run
  `L-2 >= 8` gives every single-`C` 9-mer once at each `C`), `A^L` counts
  `6` and `13`, and the normalised gap at `A^L` is
  `13/(2L+12) - 6/(L+6) = 1/(2L+12) = 1/m`.
* **Non-spread at width 9.** `Q_{S_L}(A^9) >= p(A^9)(19/20)^9
  = ((L-3)/(L+6))(19/20)^9 >= (2/5)(19/20)^9 > 1/9 >= 1/L` for `L >= 9`.

My verifier [B] recomputes all of this for **every** `L = 10..32` with a
complete enumeration of the forced Parikh fibre for both words (not the
shipped capped Euler backtracking), plus every edge multiplicity of `g_L`'s
spectrum.

## 3. Theorem Obstruction

### 3.1 Quantifier order

The scope-lock target is: *there exist* an absolute constant `C` and one
length-blind estimator `A` such that for every `L`, `B >= L`,
`0 < delta <= 1/8`, `S in C_506` with `|S| <= B`, and every
`n >= C N*(B,L,delta)`, the error is `<= delta`. For a fixed proposed check
the theorem proves: *for every* fixed `C > 0` *there exist* `L`, `B`,
`delta = 1/8`, `S = S_L`, `n >= C N*(B,L,1/8)` and a wrong candidate `g_L`
that the check accepts with probability `>= 7/8 > 1/8`. That is exactly the
negation, so no constant `C` can work for the named check. The theorem does
not claim failure at one fixed `B` independent of `C`; `B = 2L+12` and `L`
depend on `C`. This matches the quantifier discipline of the noncentrality
note (audit R-2 there).

### 3.2 Acceptance

Take `u = 3`, `eps = 1/8`, `z = ln(32 m_L)`, `n_L = ceil(4 C B^4 (B+3))`.
Lemma Upoly gives `n_L >= C N*(B,L,1/8)`. On the Lemma W1 event (probability
`>= 1 - eps = 7/8`), for every `x in supp(p_{g_L})`,

    |P_dec(x) - p_{S_L}(x)| <= sqrt(2 sigma_x^2 z/n_L) + (2/3) b_L z/n_L,

`|p_{S_L}(x) - p_{g_L}(x)| <= 1`, and `tau_x >= 3 b_L z/n_L`. Hence
acceptance follows once

    sqrt(2)(147/155)^L sqrt(n_L/z_L) + n_L/((31/28)^L z_L) <= 7/3,     (W)

using `sigma_x^2 <= (21/20)^{2L}` (valid after R-W5) and
`(21/20)/(31/28) = 147/155`. With `n_L/z_L <= K_C L^5/4`,
`(155/147)^L >= binom(L,3)(8/147)^3` and
`(31/28)^L >= binom(L,6)(3/28)^6`, the two terms are `O_C(L^{-1/2})` and
`O_C(L^{-1})`, so (W) holds for all large `L` (exact binomial inequalities
checked in [A17][A18]). The header `m_L <= U` needs
`3*2^23*m_L^4 <= n_L L`, which follows for large `L` from
`n_L >= 4 C m_L^4(m_L+3)`. The noisy variant replaces `sigma` by
`(19/20)^{L/2}`, the gap by `2(19/20)^L` and `b_L` by `1`, giving the same
conclusion with the binomial bases `40/39` and `20/19`. `Phi_L(g_L)` holds
by Proposition 4.1, so `Psi_W and Phi_L` accepts on the same event.

Two remarks on exactness:

* the `1/m` width-`L` gap is *not* used in the acceptance inequality (the
  trivial gap bound `1` is); the gap matters as the reason the check is the
  natural one, and the theorem's point is precisely that the studentised
  threshold at `C N*` dwarfs it. The note says this;
* the finite instances `(C,L) = (1,1770)`, `(10^6,472)` for `Psi_W` and
  `(10^6,1035)` for `Psi_N` are reproduced exactly in my [C17]/[C18].

The theorem should state `u = 3` (repair R-W3): `Psi_W` is defined with an
explicit `u`, and `1/8 = 2^-3` appears in `N*` but does not by itself fix the
check's parameter.

## 4. The width-`L` checks and the `L = 10` pair

### 4.1 Theorems W and N

Theorem W(a) (completeness for every truth with `h <= U`, no spread) is
correct: for `g in [S]`, `p_g = p_S`, and on the Lemma W1 event the mean
deviation is at most `tau_x` in both regimes (`sigma^2 >= 16 b^2 z/n`:
`tau >= sqrt(3 sigma^2 z/n) + 3 bz/n >= sqrt(2 sigma^2 z/n) + (2/3)bz/n`;
`sigma^2 < 16 b^2 z/n`: the mean bound is `< 7 bz/n <= (sqrt(48)+3)bz/n <= tau`).
Theorem W(b) is the contrapositive with `2 tau <= 14 sqrt(sigma^2 z/n)
+ 26 bz/n` (`192 <= 196`, `384 <= 400`; [A13][A14]). Theorem N is the same
with `b = 1`. These are correct.

### 4.2 Repairs

**R-W1 (header case in Proposition 3.1).** At `n0 = 13,484,419` (or
`3,888,421`), `L = 10`, `u = 3`, the dispatch ceiling is `U = 1 < 32 = m`,
so Theorem W(b)/N(b), which hypothesise `m <= U`, cannot be applied there;
for `n < n_hdr = 2,638,827,906,663 = ceil(3*2^23*32^4/10)` the check rejects
every candidate by its length header. For `n >= n_hdr` both noncentrality
inequalities still hold (they are monotone in `n`; [C14]), so the
proposition's statement is true after the case split. The shipped proof
omits it.

**R-W2 (`N*` is an infimum).** (X5-2) gives
`N*(32,10,1/8) >= 32^4*3/(52500*10) = 131072/21875 = 5.9918... > 5`, but
`N* = inf { n >= 0 : ... }` is real-valued (composition3 §1.2 and its
remark "N* is an infimum"), so `> 5` does not give `>= 6`. The sufficient
constants for the `L = 10` pair are `C >= ceil(n0 * 21875/131072)`, i.e.
`2,250,456` (`Psi_W`) and `648,951` (`Psi_N`), not the note's
`2,247,404`/`648,071`.

**R-W5 (the diagonal of `K^{-1}`).** `K^{-1} = (15/14) I - (1/56) J`, so
`K^{-1}(a,a) = 15/14 - 1/56 = 59/56` and `K^{-1}(a,b) = -1/56` for `a != b`;
indeed `(19/20)(59/56) + 3(1/60)(-1/56) = 1`. The note's Lemma W1 writes
`kappa = 15/14` on a match. Corrected consequences:

* the range is `(59/56)^L (1 + 1/59) = (59/56)^L * 60/59 <= (31/28)^L`
  (the note's `(15/14)^L * 61/60 <= (31/28)^L` is true but not the range);
* `sum_y c(x,y)^2 = [(59/56)^2 + 3(1/56)^2]^L = (871/784)^L`, so
  `sigma_x^2 <= (871/784 * 19/20)^L = (16549/15680)^L < (441/400)^L`;
* the claimed value `(68457/62720)^L` is a valid but loose upper bound,
  so every use of it (Lemma W1's statement, §3's threshold, Theorem W(b)'s
  condition, the obstruction's `sigma <= (21/20)^L`) survives;
* the exact deconvolved variance at `A^10` is
  `47471896249406740434347552349833183/91994219715833035312262062828158976
  = 0.516031...`, not `0.778371...`; the shipped verifier's [C4] computed
  the wrong exact value (repaired).

The same diagonal error is *not* present in the merged sources:
psound-nonspread and psound-crosslength use the absolute row sum
`59/56 + 3/56 = 31/28`, and the cross-length verifier's `Kinv` is correct.
It is introduced in this note.

## 5. `Phi_L` and the `U < L` branch

**Census.** I reproduced the table by a direct Parikh-fibre enumeration of
all binary words (primitive or not -- imprimitive members of a fibre must be
counted; my first attempt restricted the group to primitive necklaces and
disagreed with the note, which is a bug in my first attempt, not in the
note):

| `L` | `Phi & local` | `Phi & not local` | `not Phi & local` | `not Phi & not local` |
|---|---|---|---|---|
| 2 | 74 | 0 | 14 | 657 |
| 3 | 135 | 0 | 279 | 330 |
| 4 | 349 | 0 | 335 | 58 |
| 5 | 610 | 0 | 127 | 2 |

Necessity has no counterexample (consistent with the audited Lemma A);
sufficiency fails. The note names `AACACC` (`L = 2,3`), `AAACAACC`
(`L = 4`) and `AAACACAAC` (`L = 5`); its verifier's first `L = 5` witness is
`AAACAACAC`. Both `L = 5` words do pass the local conditions with
non-singleton fibre (checked directly here); only the parenthetical
"(verifier [E], each rechecked directly)" is inaccurate for
`AAACACAAC` (repair R-W6).

**`U < L`.** Import (X1'-3) with `G = G' = 2^23` and `C c_B >= (4/3)G'`:
at `n >= C N*`, `B > L` would give `U >= B > L`; hence `U < L` forces
`B = L`, and `h <= B = L <= h` gives `h = L`. Then `m = h = L > U`, so the
length headers of both the width-9 and the width-`L` checks reject every
rotation of the truth itself: neither is complete there. The reduction is
correct. The constant condition is stated in §5 but omitted from the §0
verdict row.

## 6. No broader than proved

The obstruction is stated for `Psi_W`, `Psi_N` and `Psi_W and Phi_L` with
the definitions of §2.1, and the note says explicitly that it is not a
benchmark lower bound and says nothing about other statistics. This is
accurate. In particular:

* it does not rule out lag-aggregated marginals. The note's remark that
  the lag-`(L-1)` both-`C` marginal separates this family polynomially is
  not proved there. My verifier [G] checks the exact pair marginals: the
  clean both-`C` count is `0` in `S_L` and `1` in `g_L`, and for
  `L = 10..59,100,200,500,1000` the noisy gap `q_g(CC) - q_S(CC)` is
  positive with `(gap) L` between `0.27` and `0.44` on that grid (tending to
  about `0.433`) while the per-read variance is at most `q = O(1/L)`
  (`q <= 0.03` and `q L <= 0.3` on that grid). So the remark is numerically well supported, but it
  should be labelled heuristic (repair R-W7), not a proved separation;
* the family grid is `L in {4..16,18,20,24}` in the shipped verifier, not
  `L <= 24` (repair R-W8);
* the `a >= 16` width-9 scaling pairs of the noncentrality note are indeed
  untouched: their normalised 10-spectra agree, so their read laws are
  identical, and `Phi_L` rejects the longer word by Theorem R of that note;
* the note does not claim an `O(nL)` implementation of either check.

## 7. Repairs applied to the note

All in `docs/research/psound-wide-506.md`, signed commits on this branch;
the audited commit `45335f29` is not rewritten.

* **R-W1**: §3, Proposition 3.1's proof: added the header case split at
  `n_hdr = ceil(3*2^23*32^4/10)`.
* **R-W2**: §3, the `N* >= 6` inference replaced by
  `N*(32,10,1/8) >= 131072/21875` and the constants
  `2,250,456`/`648,951`; §7 item [C] wording.
* **R-W3**: Theorem Obstruction: `u = 3` stated.
* **R-W4**: Lemma Upoly: same-length `p_S != p_T` derived from the
  singleton fibre; (N8-4.1) cited for distinct lengths only.
* **R-W5**: §1.2 (Kinv) entry description; Lemma W1's range and variance
  computations; §3's exact variance sentence; §7 [A]/[C] wording.
* **R-W6**: §5: `L = 5` witness aligned with the verifier's first witness.
* **R-W7**: §4.3: the lag-marginal remark labelled heuristic.
* **R-W8**: §4.2: the finite grid described exactly.

The companion verifier `verify_506_psound_wide.py` is repaired in the same
commit for [A4]-[A6], [A9], [C4] and [C12] (it still runs 196 checks and
ends `OK: all 196 psound-wide checks passed`); the corrected statements are
also checked independently in `verify_506_psound_wide_audit.py` ([A9],
[A10], [C4a]-[C4g], [C15], [C16]).

## 8. What is now proved, and what remains

Proved by the audited note (after the repairs above, modulo the audited
imports):

* `N*(B,L,2^-u) <= 4B^4(B+u)` for all `B >= L >= 2`, `u >= 3`
  (Lemma Upoly);
* `Psi_W`/`Psi_N` are complete for every truth with `h <= U` (no spread),
  and sound under their explicit noncentrality conditions (Theorems W/N);
* for every fixed `C > 0`, at `n >= C N*(2L+12,L,1/8)` the checks
  `Psi_W`, `Psi_N` and `Psi_W and Phi_L` accept `g_L` with probability
  `>= 7/8` under `S_L` (Theorem Obstruction), so their noncentrality at
  `C N*` fails for the two named checks;
* `Phi_L`'s Lemma-A local conditions are necessary on the `h <= 12`
  binary census but not sufficient.

Remains open (O7 stays OPEN): a beyond-width-9 check with uniform `C N*`
noncentrality (e.g. aggregated lag marginals, or a likelihood-ratio test
against a best competitor of another length) and an `O(nL)`
implementation; an `O(mL)` decision for `Phi_L`; `U < L`/`B = L` slice
completeness; and the previously recorded items (`KEY-L` positivity at
`|g| > L`, the general Chernoff conversion, `X5(5)`, uniform `(US)`).

## 9. Ledger

**Question.** Is the unmerged milestone-2 result `psound-wide-506.md`
(branch `origin/research/506-s50-psound5-20261213` at `45335f29`) correct
at exactly `epsilon = 1/20` under the #506 scope lock: the new `N*` upper
bound, the Obstruction `S_L = A^(L+5)C` vs `g_L = A^(L+12) C A^(L-2) C`,
Theorems W/N and the `L = 10` thresholds, the `Phi_L` census, the
`U < L` reduction, and the breadth of every statement?

**Result.** PASS with repairs R-W1..R-W8. Lemma Upoly and Theorem
Obstruction are correct; Proposition 4.1 and the census are reproduced
exactly; Theorems W/N are correct. Repaired: Lemma W1's inverse-kernel
diagonal (`59/56`, not `15/14`), the `N* >= 6` inference (`N*` is an
infimum), Proposition 3.1's missing header case, the unnamed `u = 3`, the
same-length (N8-4.1) citation, the `L = 5` witness attribution, the
unproved lag-marginal remark and the grid wording. O7 remains OPEN.

**Epistemic class.** Independent audit of a research note: analytical
re-derivation plus exact finite computation (`6841` checks, no shared
code). No Lean, no benchmark lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; `N*` as the infimum of composition3 §1.2 (comparator
knows `B`, not `h`); the audited imports of the note's §1.2 at their
audited scopes.

**Evidence.** This note; `verify_506_psound_wide_audit.py`; the audited
sources cited above; the audited note's own verifier (run as a
consistency check: `OK: all 196 psound-wide checks passed`).

**Failed approaches.** (i) Trying to break Lemma Upoly with small exact
pairs: the TV lower bound held on all 1081 `L = 3` pairs and the `L = 2`
pairs; no counterexample. (ii) Trying to find an `L in 10..32` where the
family's fibre is not singleton or where `D_9(g_L) != 2D_9(S_L)`: none.
(iii) Trying to break the census with a primitive-only grouping: this was
a bug in my attempt, not in the note (the fibre can contain imprimitive
words, e.g. `AACAAC` in the `L = 2` fibre of `AAACAC`). (iv) Trying to
rescue the `L = 10` threshold via the header: the header fails there, but
it fails in the direction that makes rejection trivial, so the repair
works. (v) Reading the note's `K^{-1}` diagonal as `15/14`: it fails
`K K^{-1} = I`, so the reading is wrong, not the inverse.

**Recommended next packet.** (i) An aggregated lag-marginal beyond-width-9
check with a `B`-scaled separation proof at `C N*` (or an exact
obstruction for the lag-pair family; pairs with minimal marginal order
`>= 3` are the test case). (ii) An `O(mL)` decision for `Phi_L` via BEST +
arborescence uniqueness (dominators), or a proof that Lemma-A conditions
plus a segment-order condition decide it. (iii) `U < L` / `B = L` slice
completeness (gap map O5).

**Branch and commit.** `research/506-s50-psound5audit-20261213`, based on
`origin/research/506-s50-psound5-20261213` at `45335f29` with
`origin/optimal-noisy` merged first; this note and
`verify_506_psound_wide_audit.py` are committed on it (signed; see branch
history).
