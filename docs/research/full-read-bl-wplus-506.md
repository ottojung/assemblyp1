# `Psi_W+` and the all-zero-gap case: the letter second moment collapses to zero under all-zero `Delta` + order-1 equality, so sub-case (i) of `R_W^{tiny}` is empty for every `d,e` (vacuous soundness at `C=2^60`, completeness/runtime/`Theorem R` unchanged), and the LET letter-mean bypass provably cannot be made uniform as a non-vacuous letter-mean argument (#506 milestone 2)

Status: **research note. Result, exactly scoped:** (1) **New proved collapse lemma** (Section 3): all-zero `Delta` plus order-1 equality implies same-lag equality (Lemma SL, re-proved here), and then for every letter `a` the variance over uniform starts of the length-`L` window count of `a` in `S` is `0`; hence `W_block(S)=0` and `gamma_Let=0`. (2) **Corollary (proved): sub-case (i) of `R_W^{tiny}` is empty for every `d=gcd(L,h)` and every `e=h1-L1`.** Constant window counts force `S_{i+L}=S_i` for all `i`, hence shift-by-`d` invariance (Bezout), i.e. `S` is a nontrivial repetition, contradicting primitivity in `C_506`. No case split by `d` or `e`, and no import from the classification notes on other branches, is used. (3) `Psi_W+` is defined in Section 2 as `Psi_W` with its letter component written out explicitly as an untruncated median-of-means test (the statistic already tests the untruncated letter mean; only the (FEAT) definition truncates it). Its acceptance set is **identical** to `Psi_W`. Hence completeness at the unchanged constant `C_G=3*10^7`, runtime `O(nL)`, and every soundness result already proved for `Psi_W` transfer verbatim (Section 5, table). (4) **Soundness on sub-case (i) (proved, vacuous):** for every pair in sub-case (i) — there are none — `Psi_W+` rejects with probability `>=1-2^-u` at `n>=2^60 N*` (indeed at every `n`); the explicit constant is `C_W^+=2^60`, the same as `Psi_W`. (5) **Obstruction to a non-vacuous uniform letter-mean bypass (proved here modulo the named imports in Section 4):** under all-zero `Delta` + order-1 equality the letter-mean signal is exactly `gamma_Let=0`, so no rescaling of the letter-mean threshold creates a population mean gap; and the LET inequality of the tiny3 note, driven only by `gamma_Let>=98/(225L)`, holds uniformly in `h` only for `L<=30605` and fails for every `h<2L` once `L>=489690` (exact algebra). The imported defect-family scale computation (guard4 Proposition 7.1, at the certified scale) is recorded as the matching Theta(1/L)-signal / Theta(L^2)-variance obstruction for the letter mean on `R_W` in general. `(GUARD)` for `L<h<2L` stays **OPEN** (sub-cases (ii)/(iii) are untouched). No Lean, no milestone claim, no general lower bound.** Exactly `eps=1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-wplus-20261212`, based on `origin/optimal-noisy` at `1bfe210f`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps=1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A<=C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Sources read and used, at their stated scopes (nothing beyond the labelled items is imported):
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) on `origin/optimal-noisy` (audited, audit at `full-read-bl-wholeread-audit-506.md`: definition of `Psi_W` in its Section 2, runtime Section 3, completeness Section 4, `Phi_eff`/(FEAT) Section 5.2, Theorem R Section 6, classes (A)-(C) Section 7, residual `R_W` Section 8 — imported at those scopes in Sections 2 and 5 below);
[full-read-bl-rw-506.md](full-read-bl-rw-506.md) on `origin/optimal-noisy` (definitions of `R_W`, `R_W^{tiny}` and sub-cases (i)-(iii) in its Section 6, Lemma Q quantization, Lemma B50, certified pair and its rejection in Sections 4-5 — restated where used);
[full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md) on `origin/optimal-noisy` (Lemma SL same-lag equivalence re-proved in Section 3.1 below, Lemma TS background only, conditional (FEAT)-failure statement in its Section 4, sub-case (iii) boundary condition in its Section 5);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) on `origin/optimal-noisy` (`Psi_2` Definition 2.0 and Theorem C completeness, Section 4.1 letter identity `E_S[Z]=29L/300+gamma_Let` labelled (I-Zmean) below, Lemma 4.1 `W_block>=1/h` labelled (I-W) below where used only as a quantitative alternative, Lemma 4.2 variance bound, Proposition 7.1 defect-family letter scale labelled (I-DEF) below).
Context read on other branches, **not imported** (their audit status is pending there and no statement below depends on them): the tiny2 note on `origin/research/506-s50-rwtiny2-20261212` (sub-case (i) empty for `d<=9`), the tiny3 note on `origin/research/506-s50-rwtiny3-20261212` at `01d7ff55` (letter bypass (LET) for `L<=30605`), and the tiny4 note on `origin/research/506-s50-rwtiny4-20261212` at `8fa60fc2` (`d=10` empty, private-letter figure-eight class empty). Section 3.3 states exactly which of their all-zero statements the collapse lemma subsumes and which broader statement it does not.

Companion finite verifier:
[`verify_506_full_read_bl_wplus.py`](verify_506_full_read_bl_wplus.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 7.

Labels: **proved** (argument here, modulo named audited imports at their stated scope where explicitly said), **proved modulo named audited imports**, **conditional** (hypothesis in the same sentence), **open**, **verified finite** (exact bounded computation; evidence for listed instances only).

Claim-status summary:

| Claim | Status |
|---|---|
| Lemma SL (all-zero iff same-lag, under order-1) | proved here (Section 3.1, reproof) |
| Collapse: all-zero + order-1 `=> W_block(S)=0`, `gamma_Let=0`, constant window counts | proved here (Section 3.2) |
| Sub-case (i) empty for every `d,e` | proved here (Section 3.3, from collapse + primitivity in `C_506`) |
| `Psi_W+` acceptance `=` `Psi_W` acceptance; completeness `C_G=3*10^7`, failure `<=2^-u` | proved modulo (I3),(I4),(I6) as in wholeread Section 4, audited (Section 5) |
| Runtime `O(nL)`, no `h`/`B` | proved modulo (I4) cost, as in wholeread Section 3, audited (Section 5) |
| Soundness of `Psi_W+` on sub-case (i) at `n>=2^60 N*` | proved here, vacuous by emptiness (Section 3.4) |
| Transfer of Theorem R and classes (A)-(C)/families to `Psi_W+` | proved modulo (I1)-(I5) as in wholeread Theorem R, audited; transfer by acceptance identity (Section 5) |
| LET ceiling (`L<=30605` uniform; impossible for `L>=489690`, all `h<2L`) | proved here, exact algebra (Section 4.1) |
| Letter-mean signal `=0` under all-zero + order-1 (no rescaling creates a mean gap) | proved modulo (I-Zmean) (Section 4.2) |
| Defect-family Theta(1/L) letter scale at certified scale | imported (I-DEF), conditional at certified scale (Section 4.3) |
| (FEAT) / soundness on sub-cases (ii),(iii); strong form; `(GUARD)` | open (Section 6) |

## 1. Definitions restated

Throughout `eps=1/20`, `lambda=14/15`, `lambda^2=196/225`. For a word `X` of length `N`, `R_X(t;a,b)=#{i:X_i=a,X_{i+t}=b}/N` (indices mod `N`), `A_X(t)` the matrix `(R_X(t;a,b))_{a,b}`, `p_a(X)` the letter-`a` frequency, `c_a(X)` its count. Symmetry: `A_X(N-t)=A_X(t)^T`, `A_X(0)=diag(p(X))`. For `L<h<2L`, `g0=h-L`, `Delta_{s,a,b}(S,g)=R_S(g0+s;b,a)-R_g(s;b,a)`, `1<=s<=L-1`. Write `d=gcd(L,h)`, `L=dL1`, `h=dh1`, `e=h1-L1>=1`.

Sub-case (i) of `R_W^{tiny}` (rw Section 6(i), restated): `(S,g)` with `S in C_506(L)` (in particular `S` primitive, per the scope lock and wholeread Section 1.1), `g` primitive of length `L`, `E_9(S,g)` (equal cyclic order-1 and order-9 frequencies; order-1 equality is used below), `gamma_Let<1/(250 sqrt L)`, all `|Delta|<1/(50h)` (tiny), and in sub-case (i) specifically `Delta_{s,a,b}=0` for every `s=1..L-1`, `a,b`. Here
```
W_block(S) = sum_a Var_R(count_a(W_R)),   W_R = length-L window of S starting at uniform R in Z_h,
gamma_Let  = lambda^2 [ W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2 ].
```
The letter statistic (guard4, restated): for a read `Y` with letter counts `X_a(Y)` and candidate `g`, `mu_a(g)=lambda c_a(g)+L/60`, `Z(Y)=sum_a (X_a(Y)-mu_a(g))^2`. Imported identity (I-Zmean) (guard4 Section 4.1, audited): `E_S[Z]=29L/300+gamma_Let` for every truth `S` and candidate `g`. The untruncated letter expression used in Section 4 is `Phi_Let^untr=gamma_Let^2/[L^2(1+3gamma_Let)]` for all `gamma_Let>=0` (the (FEAT) definition in wholeread Section 5.2 instead sets `Phi_Let=0` below `gamma_Let>=1/(250 sqrt L)`; that truncation is a definition in the (FEAT) analysis, not in the statistic — see Section 2).

## 2. The guard `Psi_W+` (definition; acceptance identical to `Psi_W`)

`Psi_W+` is `Psi_W` (wholeread Section 2) with the letter component written out explicitly. Input reads `Y_1..Y_n` (length `L>=2`), candidate `g` (`|g|=L`), integer `u>=3`; neither `h` nor `B` is used.

0. Gate: if `n<10^7 L(u+ceil(log2 L)+3)` reject.
1. Primitivity: reject non-primitive `g` (as in wholeread step 1).
2. `2<=L<=17`: run guard3's `Psi_{L-1}` at exponent `u` (imported (I6)).
3. `L>=18`: accept iff all of the following accept:
   - (a) `Psi_9` at exponent `u+3` (UM and LIN9 components, imported (I3));
   - (b) **letter component, untruncated:** with `Z_i` as in Section 1 computed from `Y_i` and `g`, partition reads into `G=6u+19` groups, let `Zmed` be the median of group means; reject unless `|Zmed-29L/300|<=tau_L`, `tau_L^2=49L^2(u+1)/n`. No threshold on `gamma_Let` is applied: the test is against the fixed centre `29L/300` at every `gamma_Let>=0`, exactly the letter sub-test inside guard4's `Psi_2` at exponent `u+1`;
   - (c) lag components `s=1..8` of `Psi_2` at exponent `u+1` (threshold `64(u+1)/n`);
   - (d) all-boundary-lag component of wholeread Section 2(b): every `s=1..L-1`, `a,b`, `|xibar_{s,a,b}-R_g(s;b,a)|<=tau_B`, `tau_B^2=64(u+4+ceil(log2(16L)))/n`.

**Acceptance identity (proved here by unfolding definitions).** Components (a)+(b)+(c) are exactly guard4's `Psi_2` at exponent `u+1` (its Definition 2.0(i)-(iii): `Psi_9` at `u+3` relative to that exponent, letter median-of-means with `G=6(u+1)+13=6u+19` and `tau_L^2=49L^2(u+1)/n`, lags `1..8`; the `Psi_2` gate at exponent `u+1` is implied by step 0, as in wholeread Section 2), and (d) is wholeread step 3(b). Hence the conjunction (a)-(d) at steps 0-2 is step-for-step wholeread Section 2. Therefore `Psi_W+` and `Psi_W` have the identical acceptance set for every input, exponent and gate outcome. In particular the word "plus" adds no new rejection condition beyond naming the letter sub-test that `Psi_2` already contains; Section 4 proves that no rescaling of that letter-mean test can supply a *non-vacuous* uniform signal on sub-case (i), which is why this identity form is the honest strengthening available from the letter moment. `[]` (Verifier [A]-[G] do not test acceptance; the identity is by definition unfolding against the two cited definitions.)

## 3. The collapse lemma and emptiness of sub-case (i) (proved here)

### 3.1 Lemma SL (re-proved)

**Lemma SL.** *Assume order-1 equality `p(S)=p(g)`. All-zero `Delta` (all `s=1..L-1`, all `a,b`) iff `A_S(t)=A_g(t)` for all `t=1..L-1`.*

*Proof.* Renaming `(a,b)` shows `Delta=0` at `s` for all `a,b` iff `A_S(g0+s)=A_g(s)`. (i)=>(ii): for `1<=t<=L-1`, `A_S(t)^T=A_S(h-t)` and `h-t=g0+(L-t)` with `1<=L-t<=L-1`, so by (i) at `s=L-t`, `A_S(h-t)=A_g(L-t)`; transposing and using `A_g(L-t)^T=A_g(t)` gives `A_S(t)=A_g(t)`. (ii)=>(i): for `1<=s<=L-1`, `A_S(g0+s)^T=A_S(h-g0-s)=A_S(L-s)=A_g(L-s)` by symmetry and (ii) at `L-s`; transposing gives `A_S(g0+s)=A_g(s)`. `[]` (Order-1 equality is part of the stated hypothesis from `E_9`; the displayed transposition argument is the tiny-note proof, re-derived here so that Section 3.2 imports nothing from it.)

### 3.2 Lemma COLLAPSE (proved here)

**Lemma COLLAPSE.** *Let `L<h<2L`, `S` of length `h`, `g` of length `L`, `p_a(S)=p_a(g)` for all `a`, and `Delta_{s,a,b}=0` for all `s=1..L-1`, `a,b`. Then:*
```
(i)   A_S(t)=A_g(t) for 1<=t<=L-1;
(ii)  for every letter a, Var_R(count_a(W_R))=0 (R uniform in Z_h, W_R the length-L window);
      hence W_block(S)=0 and gamma_Let=0;
(iii) count_a(W_R)=c_a(g) for every R,a, and S_{i+L}=S_i for every i in Z_h.
```

*Proof.* (i) is Lemma SL. For (ii), fix a word `X` of length `N>=L` and a letter `a`. With `R` uniform in `Z_N` and `count_a` the count in the length-`L` window starting at `R`,
```
E[count_a^2] = sum_{i,j=0}^{L-1} Pr[X_{R+i}=a, X_{R+j}=a].
```
The diagonal `i=j` contributes `L*R_X(0;a,a)`. For `i<j`, putting `U=R+i` (uniform in `Z_N`), the probability is `R_X(j-i;a,a)`; for `i>j` it is `R_X(i-j;a,a)`. Hence the triangular identity, for every such `X`,
```
E[count_a^2] = L*R_X(0;a,a) + 2 * sum_{t=1}^{L-1} (L-t) * R_X(t;a,a).        (*)
```
Apply (*) to `X=g` (`N=L`): every length-`L` window of `g` is a rotation containing each position once, so `count_a=c_a(g)` identically and the left side of (*) is `c_a(g)^2`. Apply (*) to `X=S` (`N=h`): by (i) and `R_S(0;a,a)=p_a(S)=p_a(g)=R_g(0;a,a)`, the right side for `S` equals the right side for `g`, i.e. `E_S[count_a^2]=c_a(g)^2`. Also `E_S[count_a]=L*p_a(S)=c_a(g)` by order-1 equality. Therefore `Var_R(count_a(W_R))=c_a(g)^2-c_a(g)^2=0` for every `a`. Summing over `a` gives `W_block(S)=0`, and `gamma_Let=lambda^2[0+L^2*0]=0`. This proves (ii), and the constant value in (iii) is the mean `c_a(g)`. For the last claim of (iii), the count vectors of `W_R` and `W_{R+1}` are both the constant vector `(c_a(g))_a`; they differ by `e_{S_{R+L}}-e_{S_R}` (the second window drops position `R` and adds `R+L` mod `h`), so `e_{S_{R+L}}=e_{S_R}` and `S_{R+L}=S_R` for every `R`. `[]` (Verifier [A] checks (*) exactly on exhaustive binary words at `N=8,L=5` and listed alphabet-4 samples; [B] checks (ii)-(iii) on periodic instances below. The all-parameter statement is the proof above.)

Remark (quantitative form, modulo (I-W)). Guard4 Lemma 4.1 (I-W) gives, for primitive `S` with `L<h`, `W_block(S)>=1/h`, hence `gamma_Let>=98/(225L)` under order-1 equality and `h<2L` (algebra in verifier [F]). Lemma COLLAPSE gives `gamma_Let=0` under all-zero `Delta` + order-1 equality, with no primitivity assumption. The two are contradictory under primitivity — this is the same contradiction as Corollary EMPTY below, reached quantitatively. The tiny note's Section 4 interval `[98/(225L),1/(250 sqrt L))` for a hypothetical sub-case (i) pair is the (I-W) side alone; it does not incorporate the collapse side. Neither side is in error; their conjunction is impossible, which is the emptiness proof.

### 3.3 Corollary EMPTY(i) (proved here, every `d,e`)

**Corollary.** *Sub-case (i) of `R_W^{tiny}` is empty. In fact there is no pair `(S,g)` with `L<h<2L`, `S` primitive (in particular `S in C_506`), `p(S)=p(g)`, and all-zero `Delta`, for any `d=gcd(L,h)` or `e=h1-L1`.*

*Proof.* By Lemma COLLAPSE(iii), `S_{i+L}=S_i` for all `i in Z_h`: `S` is invariant under shift by `L`. The shifts by multiples of `L` in `Z_h` form the subgroup `dZ_h` (`d=gcd(L,h)`; Bezout: some integer `k` has `kL=d` in `Z`, hence `kL=d (mod h)`, verifier [D] samples), so invariance under `+L` iterated `k` times gives `S_{i+d}=S_i` for all `i`. Since `0<d<=L<h`, `S` is the `h1`-fold repetition of its length-`d` first block, with `h1=h/d>L/d=L1>=1`, hence `h1>=2`: a nontrivial repetition, contradicting primitivity of `S`. `E_9` is used only through order-1 equality; `C_506` membership, gamma-smallness, and `d,e` play no further role. `[]`

Precise relation to the classification notes on other branches (context only, nothing imported): the collapse corollary subsumes, for the all-zero conclusion, the tiny2 Theorem BT single-`P` conclusion and the tiny4 Theorem FG period conclusion *for `S`* (both assume all-zero `Delta`; the corollary gives `S` period `d` for every template, every `d,e`), and the `d<=9`/`d=10` all-zero emptiness statements. It does **not** subsume tiny2's broader Theorem D9 (`E_9` + `d<=9` forcing period `<=d` without assuming all-zero `Delta`), which is neither used nor reproduced here. The packet's "instead of classifying words" is met in the following exact sense: the proof above is uniform in `d,e` and in the 9-mer template, uses only order-1 equality (not the full `E_9` template structure), and does not case-split on `d<=9`, `d=10`, branching, or excursions.

Finite instances (verified finite, in [B][C]): periodic pairs `S=B^{h1}`, `g=B^{L1}` satisfy all-zero `Delta`, same-lag equality, `W_block=0`, `gamma_Let=0` and period `d`, and are non-primitive — the boundary case showing COLLAPSE is sharp without primitivity. Exhaustive binary search at `(L,h) in {(4,5),(4,6),(6,8),(6,9),(6,10)}` finds no primitive same-lag order-1-equal pair (finite evidence only; the proof needs no search).

### 3.4 Soundness of `Psi_W+` on sub-case (i) (proved, vacuous)

**Theorem W+ (i).** *For every `(S,g)` in sub-case (i) of `R_W^{tiny}`, every `B>=h` and `u>=3`, `Psi_W+` rejects `g` under `S` with probability `>=1-2^-u` at `n>=2^60 N*(B,L,2^-u)`. The explicit constant is `C_W^+=2^60`.*

*Proof.* By Corollary EMPTY(i) there is no such pair, for any `d,e`; a universal statement over the empty class holds at every `n` (in particular at `n>=2^60 N*`). `[]` **Proved here (vacuous).** This discharges packet item (b) in its universal form. It is *not* a non-vacuous conditional rejection proof via a letter signal: Section 4 proves that under all-zero `Delta` + order-1 equality the letter-mean population signal is exactly zero, so no letter-mean statistic can reject a hypothetical pair by its mean; the vacuity is essential to the letter route and is stated plainly here rather than hidden.

## 4. Why the LET letter-mean bypass cannot be made uniform (obstruction)

The tiny3 letter bypass (on `origin/research/506-s50-rwtiny3-20261212`, context only) proves: if `(S,g) in R_W` satisfies the exact inequality
```
(98/225)^2 * 250 * 10^9 * h^4 >= 253 * 6125 * L^5        (LET)
```
then `Psi_W` rejects via its letter component at `n>=2^60 N*`, in particular for `L<=30605`. This section proves the exact sense in which making that bypass uniform in `L` by un-truncating or rescaling the letter-mean component is impossible. Nothing here is used for Theorem W+(i) above.

### 4.1 LET ceiling (proved here, exact algebra)

**Proposition LETCEIL.** *Let `(LET)` be as displayed. Then:*
```
(i)  (LET) is equivalent to theta * h^4/L^5 >= 1 with theta = 627200000/20493 (exact Fraction);
(ii) the uniform bound obtained from h>=L alone is L<=30605, sharp for that h>=L argument at the algebraic extreme h=L (floor(theta)=30605; for integer h>=L+1 the threshold shifts by O(1) and sharpness is not claimed);
(iii) if L>=489690 then (LET) fails for every h<2L.
```
*Proof.* Clearing denominators in (LET) gives `theta*h^4/L^5>=1` with `theta=(98/225)^2*250*10^9/(253*6125)=627200000/20493` (verifier [E] asserts the Fraction equality and the floor `30605`). If `h>=L` then `h^4/L^5>=1/L`, so `L<=theta` suffices, i.e. `L<=30605` uniformly in `h`; at the algebraic extreme `h=L` (outside the `L<h` scope, used only to show sharpness of the `h>=L` argument) (LET) is exactly `L<=theta`, failing at `L=30606,h=L` (verifier [E]). For integer `h>=L+1` the uniform threshold is larger by `O(1)`; no sharp integer threshold is claimed. If `h<2L` then `h^4/L^5<16/L`; for `L>=489690>16*theta` (`16*theta=10035200000/20493`, floor `489689`, verifier [E]) this is `<1/theta`, so (LET) fails for every admissible `h`. `[]`

Hence a uniform-in-`h` LET guarantee from the sole lower bound `gamma_Let>=98/(225L)` via `h>=L` stops at `L=30605` (integer `h>=L+1` shifts this by `O(1)`), and no pair whatsoever with `h<2L` satisfies (LET) beyond `L=489689`. Rescaling `tau_L` by an absolute constant does not change the exact ceiling (i)-(iii), which is the proved content here. (Scaling heuristic, labelled: the letter-mean argument needs simultaneously `tau_L<=gamma_Let/2` and completeness fluctuations `O(L*sqrt(u/n))` below `tau_L`, with `gamma_Let` only known `>=98/(225L)` and `n` at the `N*` scale `>=h^4u/(52500L)` via imported `X5(2)`, wholeread (I1); verifier [G] records exact sample ratios `Phi_Let^untr/(kappa*Mcap)<1` at `gamma=1/L`, `h=L+1`, large `L`, samples only.)

### 4.2 Zero letter-mean signal under all-zero (proved modulo (I-Zmean))

**Proposition ZSIG0.** *Under all-zero `Delta` + order-1 equality (no primitivity assumed), `E_S[Z]=29L/300` exactly; equivalently `Phi_Let^untr=0`.*

*Proof.* Lemma COLLAPSE(ii) gives `gamma_Let=0`. By (I-Zmean), `E_S[Z]=29L/300+gamma_Let=29L/300`, the same centre as under a true rotation candidate (`gamma_Let=0` there). And `Phi_Let^untr=0^2/[L^2*1]=0`. `[]` **Proved modulo (I-Zmean).**

Consequently any acceptance rule of the form "accept iff the letter median/mean is within `tau` of `29L/300`", for any rescaling `tau`, has zero population mean gap on all-zero pairs: the (FEAT) truncation `Phi_Let=0` below threshold is not the obstruction on sub-case (i) — the untruncated signal itself is zero. A non-vacuous conditional rejection on a hypothetical all-zero pair would have to use a statistic beyond the letter mean (e.g. a variance/higher-moment functional of `Z`, or a higher-order within-read statistic); no uniform gap for such a functional on sub-case (i) is proved here, and none is needed, because the class is empty (Section 3.3). This is the exact obstruction to the "LET bypass made uniform via the letter mean" route.

### 4.3 Imported scale obstruction on `R_W` in general (imported, conditional)

Guard4 Proposition 7.1 (I-DEF, audited at its stated scope): for its defect family (`b>=22` even, length `L=2b`, `h=3b`), `gamma_Let=3136/(675L)`, `L^2/400<=Var_S(Z)<=L^2/25` for `L>=102`, and the letter component accepts with probability tending to `1` at the certified scale `n_1=Theta(B^4 u/L)` (`B=3L/2` there). That family has `Delta_{1}=1/h!=0` (it is in wholeread class (B), not in `R_W^{tiny}` sub-case (i)), and guard4 labels the identification of the certified scale with `C*N*` conditional on the unresolved `N*` exponent. It is recorded here only as the matching Theta(1/L)-gap versus Theta(L^2)-variance scale obstruction for the letter mean on `R_W`-type pairs in general; it is **not** load-bearing for Sections 3-4.2, and no claim is made that it certifies failure at `n=C*N*` (no upper bound on `N*` is proved here — imported conditional).

## 5. Completeness, runtime, and transfer (item (d): exactly what transfers, and why)

Because `Psi_W+` and `Psi_W` have the identical acceptance set (Section 2), every statement about the acceptance event of `Psi_W` transfers to `Psi_W+` verbatim, with the same constants and the same imported inputs. Itemised:

- **Completeness (a) — proved modulo (I3),(I4),(I6), unchanged.** If `|S|=L`, `g` a rotation of `S`, `n>=3*10^7 L(u+ln L)`, then `Pr[Psi_W+ accepts g]>=1-2^-u`, failure `<=2^{-(u+1)}+2^{-(u+2)}` split exactly as in wholeread Section 4 (`Psi_2` at exponent `u+1` via (I4) Theorem C; all-boundary component via Bernstein + union over `16(L-1)` components; `L<=17` via (I6) `Psi_{L-1}` at `C_G=10^6`, dominated by `3*10^7`). Constant `C_G=3*10^7` is unchanged; the analysis imports are (I3) `Psi_9` completeness/variance, (I4) `Psi_2` Theorem C and Lemma 4.2, (I6) small-`L`, at their audited scopes (wholeread Section 1.2, audited PASS in the wholeread audit Section 2).
- **Runtime (c) — proved modulo (I4) cost, unchanged.** `Psi_W+` is deterministic `O(nL)` worst-case word-RAM for `n>=1` including the gate, primitivity divisor check, `O(L^2)` candidate preprocessing above the gate, per-read `O(L)` work (the letter component reuses the per-read counts `X_a(Y_i)` already computed for `Psi_2`; writing it out separately adds at most a constant factor), comparisons, and one-bit output; it uses neither `h` nor `B` (wholeread Section 3 accounting, audited PASS). Unbundling (b) from `Psi_2` does not change any term in that accounting.
- **Theorem R / (FEAT) reduction — transfers unchanged.** Wholeread Theorem R (Section 6 there): (FEAT) with `kappa=1/10^9` at `(S,g)` implies `Pr_S[accept]<=2^-u` at `n>=2^60 N*`, proved modulo (I1)-(I5). `Phi_eff`, `M(S,g)`, `kappa`, `T_w`, `T_B` are unchanged for `Psi_W+` (the untruncated letter expression of Section 4 is used only in the obstruction, not substituted into (FEAT)); the maximising-component argument is about the acceptance event, hence identical. **Proved modulo (I1)-(I5)** at the audited scopes.
- **Classes (A),(B),(C) and families — transfer unchanged.** Order-1-differing pairs (class (A), wholeread Section 7.1), boundary-gap `>=1/h` pairs (class (B), Section 7.2; improved threshold `>=1/(50h)` in rw Lemma B50, audited), letter-large pairs (class (C), Section 7.3), hierarchy sparse families, estar/MI 490-template families, and the guard4 defect family (Section 7.6 there, gap imported (I9)) are all rejected by `Psi_W+` exactly as by `Psi_W` at `n>=2^60 N*`, by Theorem R + the cited (FEAT) proofs. The rw certified pair (Section 4 there, in `R_W` with lag-2 gap `(A0-1)/(A0h)`) is likewise rejected by the unchanged boundary component at `n>=2^60 N*` (rw Section 5, modulo its named `(I-X5),(I-Bern)`).
- **Sub-case (iii) boundary sufficient conditions — transfer as `Psi_W` statements.** Tiny Section 5 (sufficient condition `d*10^9>=214375*T_B^{max}(L)*L1` for (FEAT) via boundary, modulo its named imports) and the tiny3 (BND)/(LIN) conditions (context, other branch) are statements about `Psi_W`'s components; by the acceptance identity they hold verbatim for `Psi_W+` at their stated scopes. They are not reproved here and their remaining ranges stay open (Section 6).
- **Small `L` and `h>=2L` — unchanged.** `L<=17` is (I6); `h>=2L` strong guard is guard2 Proposition 3.2 (imported context in wholeread Section 9). `Psi_W+` changes neither.
- **What does not transfer / is not claimed.** (FEAT) on `R_W^{tiny}` sub-cases (ii) and (iii) in their remaining ranges; the strong form (uniformity over all length-`L` candidates `g`); any composition tag upgrade; `(GUARD)` for `L<h<2L`. The new emptiness of sub-case (i) removes exactly that one sub-case from the residual (vacuously); it does not prove (FEAT) false/true anywhere else, and — per the tiny Section 4 caveat, restated — (FEAT) failure at a pair would not by itself prove acceptance there.

## 6. What remains open (no claim beyond this section)

- Sub-case (ii) (`R_W^{tiny}\E_9`) and the remaining range of sub-case (iii) (`E_9`, some tiny nonzero gap at `s>8`, failing the tiny/tiny3 boundary sufficient conditions with `d>=10`): **open**, exactly as in rw Section 6 and tiny Sections 5-6. `Psi_W+` adds nothing there beyond `Psi_W`.
- A non-vacuous conditional rejection statistic for a hypothetical all-zero pair (dropping primitivity of `S`): **open** as a statistic question (letter-mean signal is proved zero, Section 4.2; variance/higher-order functionals have no proved uniform gap here). It is not needed for sub-case (i) soundness, which is vacuous by emptiness.
- `(GUARD)` for `L<h<2L`, weak or strong: **OPEN**. No general lower bound is claimed; Sections 4.1-4.3 are ceilings/obstructions for the letter-mean route specifically, at their labelled scopes.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_wplus.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] triangular identity (*) for `W_block`: exhaustive binary words at `N=8,L=5` and listed alphabet-4 samples; [B] periodic all-zero instances: `Delta=0`, same-lag, `W_block=0`, `gamma_Let=0`, constant window counts, `S_{i+L}=S_i`, period `d`, non-primitive; [C] exhaustive binary primitive same-lag order-1-equal pairs at `(L,h) in {(4,5),(4,6),(6,8),(6,9),(6,10)}`: none (finite evidence only); [D] Bezout solvability `kL=d (mod h)` on samples; [E] LET ceiling algebra: `theta=627200000/20493`, floor `30605`, `16*theta` floor `489689`, (LET) false at `(30606,30606)` and at `L0=489690` for `h=2L-1`; [F] `(196/225)(1/h)>98/(225L)` samples and `Phi_Let^untr=0` at `gamma=0`; [G] letter-scale samples `gamma=1/L`, `h=L+1`: `Phi_Let^untr/(kappa*Mcap)<1` at `L=200000,1000000,5000000` (exact Fractions).

Recorded output 2026-12-12:

```
[ok] [A] triangular W_block identity: exhaustive binary N=8 L=5 and listed alphabet-4 samples (exact Fractions)
[ok] [B] periodic all-zero instances: Delta=0, same-lag, W_block=0, gamma_Let=0, S period d, non-primitive (exact)
    NUMERIC-INT binary primitive same-lag pairs L=4 h=5: 0 (g-words=12 S-words=30, order-1 equal filtered)
    NUMERIC-INT binary primitive same-lag pairs L=4 h=6: 0 (g-words=12 S-words=54, order-1 equal filtered)
    NUMERIC-INT binary primitive same-lag pairs L=6 h=8: 0 (g-words=54 S-words=240, order-1 equal filtered)
    NUMERIC-INT binary primitive same-lag pairs L=6 h=9: 0 (g-words=54 S-words=504, order-1 equal filtered)
    NUMERIC-INT binary primitive same-lag pairs L=6 h=10: 0 (g-words=54 S-words=990, order-1 equal filtered)
[ok] [C] exhaustive binary primitive same-lag pairs at listed (L,h): none (finite evidence only)
[ok] [D] Bezout: k*L=d mod h solvable on samples (shift-by-L invariance implies shift-by-d invariance)
    NUMERIC-INT LET coeff thresh(h=L)=627200000/20493 floor=30605; 16*thresh floor=489689 L0=489690 (exact)
[ok] [E] LET ceiling: uniform-over-h threshold 30605; impossible for any h<2L beyond 16*thresh (exact Fractions)
[ok] [F] (196/225)(1/h)>98/(225L) for h<2L on samples; Phi_Let^untr=0 when gamma_Let=0 (exact)
    NUMERIC-INT letter-scale sample L=200000 h=L+1 gamma=1/L: Phi_untr/(kappa*Mcap)=1600032000240000800001/1960029400000000000000 <1 (exact Fraction)
    NUMERIC-INT letter-scale sample L=1000000 h=L+1 gamma=1/L: Phi_untr/(kappa*Mcap)=1000004000006000004000001/6125018375000000000000000 <1 (exact Fraction)
    NUMERIC-INT letter-scale sample L=5000000 h=L+1 gamma=1/L: Phi_untr/(kappa*Mcap)=625000500000150000020000001/19140636484375000000000000000 <1 (exact Fraction)
[ok] [G] letter-mean scale: gamma=Theta(1/L) gives Phi_untr<kappa*Mcap at large sample L (exact samples)
OK: all wplus checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements (Lemma SL reproof, Lemma COLLAPSE, Corollary EMPTY(i), Theorem W+(i), Propositions LETCEIL/ZSIG0) are the proofs in Sections 3-4, with [A] exhaustive over binary length-8 words for the identity instances and [C] exhaustive over the listed binary pairs.

## 8. Failed approaches (recorded)

- *Un-truncating `Phi_Let` inside (FEAT) as a fix for sub-case (i).* The truncation is not the obstruction there: `Phi_Let^untr=0` under all-zero + order-1 by COLLAPSE/ZSIG0. Replacing the truncated definition by the untruncated expression leaves (FEAT) false (vacuously, since no pair exists) at every hypothetical such pair.
- *Rescaling `tau_L` (or the letter gate) to make LET uniform.* Quantitatively capped by Proposition LETCEIL (uniform ceiling `L<=30605`; impossible for `L>=489690` at any `h<2L`) driven only by `gamma_Let>=98/(225L)`; qualitatively capped by ZSIG0 (zero mean gap under all-zero). A constant rescaling changes neither the `L`-scaling nor the zero signal.
- *Letter-mean rejection conditional on existence.* Impossible by ZSIG0: the population centre is identical under `S` (all-zero) and under `g`. Any conditional proof must use a functional beyond the letter mean; none with a proved uniform gap is obtained here (open, Section 6 — and unnecessary by emptiness).
- *Classifying all-zero pairs by `d` (tiny2 `d<=9`, tiny4 `d=10`/figure-eight).* Subsumed for the all-zero conclusion by COLLAPSE+EMPTY (uniform in `d,e`, template-free); retained in the literature only for the broader `E_9`-without-all-zero statement (tiny2 D9), which this note does not use or subsume. The earlier packets' necessary conditions (divisibility, period `g0`, (S1)) are all consistent with, and weaker than, the constant-window-count conclusion here.
- *Importing the defect-family letter failure as an `n=C*N*` lower bound.* Not claimed: guard4 Proposition 7.1 is at the certified scale with the `N*` identification conditional (I-DEF, Section 4.3); it obstructs the letter-mean route at that scale on its family (not in sub-case (i)), and is not a general lower bound.

## 9. Limitations

- Theorem W+(i) is vacuous soundness from proved emptiness of sub-case (i); it is not a non-vacuous rejection proof conditional on existence, which Section 4 proves impossible for the letter mean and leaves open for other functionals.
- Completeness, runtime, Theorem R and classes (A)-(C)/families are transferred modulo the named audited imports (I1)-(I9) at their wholeread scopes (Section 5); this note does not re-audit them. Lemma SL/COLLAPSE/EMPTY and Propositions LETCEIL/ZSIG0 are proved here from the restated definitions, modulo (I-Zmean) only where labelled (ZSIG0, and the `E_S[Z]` formula wherever quoted).
- Sub-cases (ii)/(iii) of `R_W^{tiny}`, (FEAT) on `R_W` in general, the strong form, and `(GUARD)` remain open. No Lean claim, no milestone-completion claim, no general lower bound.

## Ledger

- **Question.** Close the all-zero-gap case of the whole-read length guard (#506 milestone 2, exactly `eps=1/20`) by strengthening the statistic instead of classifying words: define `Psi_W+` (e.g. `Psi_W` plus an un-truncated/rescaled letter second-moment component) with (a) completeness at the composition's sample sizes, (b) soundness on all of sub-case (i) of `R_W^{tiny}` for every `d,e` whether or not all-zero pairs exist, at `n>=C N*` with explicit `C`, (c) `O(nL)` runtime without `h`/`B`, (d) all existing `Psi_W` results preserved — or give the exact obstruction. Base `origin/optimal-noisy` at `1bfe210f`.
- **Result.** **`Psi_W+` delivered with (a)(c)(d) by acceptance identity and (b) vacuously by a new uniform emptiness proof; LET-made-uniform via the letter mean proved impossible.** New Lemma COLLAPSE (proved): all-zero `Delta` + order-1 equality `=>` same-lag equality `=>` every length-`L` window of `S` has the same count vector (`W_block(S)=0`, `gamma_Let=0`, `S_{i+L}=S_i`), hence `S` period `d`. Corollary: sub-case (i) is empty for every `d,e` (primitivity contradiction; no `d`-classification, no tiny2/tiny4 import). `Psi_W+` = `Psi_W` with the untruncated letter sub-test written out (identical acceptance): completeness `C_G=3*10^7` failure `<=2^-u`, runtime `O(nL)`, Theorem R/classes/families and rw rejection transfer verbatim; soundness on (i) at `C_W^+=2^60` vacuous. Obstruction (proved modulo (I-Zmean); LET algebra exact): letter-mean signal under all-zero is exactly `0` (rescaling cannot help), and the LET lower-bound route is capped at uniform `L<=30605` / impossible for `L>=489690` (all `h<2L`); imported defect scale (I-DEF, conditional at certified scale) matches Theta(1/L) vs Theta(L^2). Sub-cases (ii)/(iii) and `(GUARD)` remain **OPEN**.
- **Epistemic class.** New proved collapse/emptiness lemmas (self-contained modulo definitions; ZSIG0 modulo (I-Zmean)); proved exact LET-ceiling algebra; transfer claims proved modulo named audited imports (I1)-(I9) by acceptance identity; one imported conditional scale statement (I-DEF) labelled, not load-bearing; finite verifier evidence labelled by instance. No Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; imports (I1)-(I6),(I9) via wholeread audited scopes for transferred completeness/runtime/Theorem R/families, (I-Zmean) for ZSIG0 and quoted letter means, (I-W) only for the quantitative remark in Section 3.2, raw `X5(2)` only in the LET-ceiling discussion via wholeread (I1), (I-DEF) only in Section 4.3 as labelled. Tiny2/tiny3/tiny4 (other branches, under audit) read as context, not imported.
- **Evidence.** Proofs in Sections 2-5; `verify_506_full_read_bl_wplus.py` recorded in Section 7 ([A] triangular identity exhaustive binary `N=8`; [B] periodic all-zero/collapse instances; [C] exhaustive binary primitive same-lag pairs none at listed `(L,h)`, finite only; [D] Bezout samples; [E] LET ceiling exact thresholds `30605`/`489689`; [F] lower-bound algebra + `Phi_Let^untr=0` at `gamma=0`; [G] Theta(1/L) letter-scale exact samples).
- **Failed approaches.** Un-truncating `Phi_Let` in (FEAT) (signal itself zero under all-zero); rescaling `tau_L`/letter gate for uniform LET (exact `L`-ceiling + zero-signal obstruction); letter-mean conditional rejection (population centres identical); `d`-by-`d` classification of all-zero pairs (subsumed uniformly by COLLAPSE; broader tiny2 D9 not subsumed/not used); promoting the defect-family certified-scale letter failure to an `n=C*N*` lower bound (conditional identification, not claimed).
- **Recommended next packet.** (i) Independent audit of this note (priority: Lemma COLLAPSE triangular identity at the `g`/`S` boundary lags, Corollary EMPTY Bezout step, acceptance-identity unfolding against guard4 Definition 2.0, and the vacuous-vs-conditional labelling of Theorem W+(i) against packet item (b)). (ii) Decide sub-case (iii) remaining range and sub-case (ii) (LIN9 or sharper boundary via actual `D_B`), as in rw/tiny — `Psi_W+` adds nothing there. (iii) If a non-vacuous all-zero statistic is still wanted outside primitivity, study variance/higher-moment functionals of `Z` on periodic all-zero pairs (where `gamma_Let=0` is proved) — labelled open here, not needed for (i).
- **Branch and commit.** Branch `research/506-s50-wplus-20261212`, based on `origin/optimal-noisy` at `1bfe210f`; verifier commit `21f19357`, note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
