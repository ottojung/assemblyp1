# Independent audit: nearpercontest-506.md (B=L near-periodic close-pair contest, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `docs/research/nearpercontest-506.md` and
`docs/research/verify_506_nearpercontest.py` at
`d28519f88d8dc992833f040925c44aa797379d5b`
(`origin/research/506-s51-nearpercontest-20261224`), audited on
`research/506-s51-nearpercontestaudit-20261224`.
**Scope lock:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2 only: exactly `epsilon = 1/20`, `B = L = h >= 2`, primitive
circular singleton own-length `L`-spectrum fibre truths, unknown `h,B`,
`N_A <= C N*` uniformly in `B>=L` and `0 < delta <= 1/8`, worst-case
word-RAM `O(nL)` for `n>=1`).
**Model:** `P_g(Y) = (1/L)(1/60)^L S_g(Y)`, `S_g(Y)=sum_{theta=0}^{L-1} 57^{M_theta(Y,g)}`,
`M_theta(Y,g)=|{j: Y_j == g_{j+theta}}|`, uniform rotation, iid symmetric
substitution, `K(a,a)=19/20`, `K(a,b)=1/60`.

## Method

Read the target note and verifier from scratch against the cited repaired
notes (scope lock; tournament-bl-sep/logsep; tournament-composition TC §4.4;
near-twin-narrow Lemma S / Theorem T, R-NT-1..9; tournament-bgl Lemma R /
TOUR2_B, R-BG-1..10; x10-fastlr + audit R-FLR-1..10; m2-gap-map).
Re-derived the Lemma L truncation bound, Proposition LT error accounting,
Lemma CP/Proposition CP identity and coset walk, Proposition BL budget
arithmetic/crossover, and Corollary LT-TC. Wrote an independent checker
[verify_506_nearpercontest_audit.py](verify_506_nearpercontest_audit.py)
(stdlib only, no code reuse from the target verifier). Ran the target
verifier default and `--mutate`, the audit verifier, the gap-map verifier,
and `scripts/check-research-docs.py`.

## Item-by-item verdicts

### 1. Budget/threshold arithmetic / near-twin use — **PASS after repair R-NPC-1**

The X5(4) budget use is correct and scoped: `N*(L,L,delta) >= 10^-8 L (t+ln L)`
(PROVED-AUDITED, E07), `C>=3*10^14`, `n_2>=n/2`, so
`m'=floor(n_2/L) >= 1.5*10^6 (t+ln L) - 1`. The two-sided Chernoff/Markov
split is the standard one used by Lemma R / Theorem T: `Pr_S[Lambda(g,S)>=eta]
<= e^{-(eta-1)} <= e*delta''` and
`Pr_S[Lambda(S,g) <= eta] <= e^{(eta+1)/2} e^{-m' D_B(q_S,q_g)}` (accuracy
`|Lambda^-Lambda|<=1`). The `eta`/`t` inequality is correct at the stated
4.14 bound (`1.5*eta+0.5 <= 9.278 + 1.03973*t <= 4.14*t` for `t>=3`,
`t=3,k=16` gives `<12.398 < 12.42`).

The uniform threshold `D_B >= 2.76*10^-6` is correct: `4.14*t/(1.5e6*(t+ln L)-1)`
is increasing in `t` and decreasing in `L`, with limit `4.14/1.5e6 = 2.76e-6`.
Lemma S (near-twin-narrow, PASS R-NT-1..9) gives
`D_B(q_S,q_g) >= lambda^2/(2*lcm(h,h')^2) = (98/225)/L^2 >= 0.435555/L^2` for
distinct same-length rotation classes in `C_506(L)`, correctly scoped.

**R-NPC-1 (repaired).** The note text claimed the exact $t=3$ crossover as
`L<=688` in several places and `L<=710` in the summary, while the actual
crossover is `L=709` (`D_B=0.435555/L^2` vs threshold `4.14*3/(1.5e6*(3+ln L)-1)`
gives `709: 8.66464e-7 >= 8.65760e-7`, `710: 8.64025e-7 < 8.65632e-7`).
The proof bound and the conservative $2.76e-6$ consequence were already safe;
the stated crossover was inconsistent. Repaired to the exact $t=3$ crossover
$L<=709$ and aligned the summary/proof/constants.

### 2. Periodic-defect decomposition / profile identity / cost — **PASS**

Lemma CP is correct. With `M_theta(Y,g)=sum_j 1[Y_j==g_{j+theta}]`,
`Delta_phi = M_{phi+s}-M_phi = sum_j (1[Y_j==g_{j+phi+s}] - 1[Y_j==g_{j+phi}])`,
and the summand is zero unless `i:=j+phi mod L` lies in
`Def(g,s)={i: g_i!=g_{i+s}}`, giving
`Delta_phi = sum_{i in Def(g,s)} (1[Y_{i-phi} == g_{i+s}] - 1[Y_{i-phi} == g_i])`.
This matches the repaired x10-fastlr defect indexing (R-FLR-4): the
contribution is at read position `j=i-phi`, i.e. the candidate position
`i=j+phi` is in the defect set. The index arithmetic is mod `L` and uses the
same `M_theta` convention as Lemma 1/2 of x10-fastlr.

Proposition CP is correct: `Z_L` is partitioned into `g0=gcd(s,L)` cosets of
the subgroup `s Z_L`, each of size `L'=L/g0`; a base `M_r` costs `O(L)`;
each step updates by `D` indicator terms; total `g0*(L + L'*D)=O(L(g0+D))`
word operations and `O(L)` workspace (profile array plus defect list). The
`g0=1` coprime case gives `O(L(1+D))`; near-square `g0=L/2` gives
`Theta(L^2)$, as stated.

### 3. Bit-sliced / word-RAM remark — **PASS (sketch only; not a proved bound)**

The `O(L + D log D * L / w) = O(L log log L)` claim is presented only as a
remark and is explicitly disclaimed: "This note does not formalize that
bit-sliced variant; the proved bound used below is Proposition CP." The
arithmetic `D log D / w = O(ln L * ln ln L / log(nL)) = O(log log L)` under
`w=Theta(log(nL+2))` and `D=O(ln L)` is plausible, but a bit-packed counter
representation for signed `{-1,0,1}` contributions would need a carry/offset
layout proof (a standard but nontrivial transdichotomous detail). The note's
synthesis does not use this bound; it uses Proposition CP and the FFT profile.
No proved claim is overstated.

### 4. Log-truncated comparison / TC compatibility — **PASS after repair R-NPC-2**

Lemma L is correct: $K=ceil(log_{57}(16 m L^2))$ gives $57^K >= 16 m L^2$ and
$T-T_K = sum_{k>K} r_k 57^{-k} <= L*57^{-(K+1)} <= 1/(912 m L) <= 1/(16 m L)$;
since $T_K>=r_0>=1$, $ln T-ln T_K <= (T-T_K)/T_K <= 1/(16 m L)$. Also
$N_K=57^K T_K = sum_{k<=K} r_k 57^{K-k} <= L*57^K <= 912*m*L^3$ has
$O(log(mL))$ bits, fitting $O(1)$ words.

Corollary LT-TC is correct as a two-sided TC form: with
$\phi=1[Lambda^(g,g')>0]$, $\phi=0 => Lambda<=1$ gives
$Pr_g[Lambda<=1] <= e sum_y min(P_g^m,P_{g'}^m)$; $\phi=1 => Lambda(g',g)<1$
gives the symmetric term, total $<=2e*sum_y min(P_g^m,P_{g'}^m)$ ($C'=2e$,
using the $m=n_2$ reads, $C''$ in the note's informal sense).

**R-NPC-2 (repaired).** Proposition LT's error accounting computed
`-ln L - L ln 60 + M* ln 57 + ln(N_K) - K ln 57` by evaluating four base
logarithms to absolute accuracy $1/(64 m L)$ each and charged $4/(64 m L)$.
This is insufficient because the integer coefficients $L$ and $M*-K$ have
magnitude up to $L$: the naive coefficient blow-up gives error up to
$M* * 1/(64 m L) = 1/(64 m)$, which fails the $1/(8 m L)$ target (the audit
verifier found 60/60 concrete failing cases for $L\in\{20,50,100\}, m=10$).
The fix is to evaluate the four *terms* $ln L$, $L*ln 60$, $(M*-K)*ln 57$,
$ln(N_K)$ to absolute accuracy $1/(64 m L)$ each (equivalently compute the
base logs/products to $O(log(mL^2))$-bit fixed-point precision, still
$O(1)$ words, $O(1)$ operations after the existing log table/range reduction
of Lemma R R-BG-2). The note was repaired accordingly.

The total $O(nL log L)$ claim is honest where made: Proposition CP gives
$O(L(g0+D))$ per read; with $D=O(ln L)$ and $g0=O(ln L)$ this is
$O(L log L)$ per read and $O(nL log L)$ per contest (all $n_2$ reads). The
note does not claim $O(nL)$ for this case. The direct $O(L^2)$-per-read
phase is $O(m' L^2)=O(nL)$ and is separately stated.

### 5. Scope / honesty — **PASS**

The note states the open remainder explicitly: no $O(nL)$ worst-case for all
near-periodic/large-$gcd$ cases; no exact-sign $O(nL)$ big-integer comparison;
large-$gcd$/near-square obstruction open; read budget ample up to $L$ of order
$6*10^5$ but profile evaluation is the obstruction. No leaf/milestone closure
is claimed. Scope is exactly $\epsilon=1/20$, $B=L=h$, and the cited
PROVED-AUDITED dependencies (X5(4)/E07, Lemma S R-NT-1..9, non-SEP*
R-LS-1..8, Lemma R/Theorem T R-BG-1..10, TC R-TC-1..8, x10-fastlr R-FLR-1..10)
are named. No axiom/sorry/admit, no Lean change.

### 6. Verifier / independent audit verifier — **PASS with weakness noted**

Target verifier default:
`python3 docs/research/verify_506_nearpercontest.py` ->
`OK: 10862 checks passed; peak_rss=16.8MB`.
Mutation mode:
`python3 docs/research/verify_506_nearpercontest.py --mutate` ->
`OK: mutations caught (truncation=39, noMstar=19, sanity=20)`.

The target verifier is pinned and mostly non-vacuous for its stated checks
(exact profile identity checks, truncation inequality, end-to-end truncation
error, crossover arithmetic, small exact BC/D_B and TC two-sided bound).
Weaknesses: the mutation mode is ad hoc (only 3 mutations; mutation 3 is a
sanity non-mutation), check_F uses the high-precision reference path rather
than the truncated decision in a way that stresses the coefficient accounting,
and it does not catch R-NPC-2.

Independent audit verifier (new, stdlib only, no code reuse):
[verify_506_nearpercontest_audit.py](verify_506_nearpercontest_audit.py) ->
`OK: 28699 checks passed`, `PEAK_RSS_MB=10.6`.
It independently checks Lemma L integer arithmetic, concrete truncation error
bounds, the R-NPC-2 naive-coefficient counterexamples (60 cases), Lemma CP
coset identity/defect formula on random and structured words, Proposition BL
2.76e-6 limit and exact $t=3$ crossover 709, and a tiny exact two-sided
Corollary-LT-TC bound using the truncated `l^` path.

## Required checks

- `python3 docs/research/verify_506_nearpercontest.py`: PASS (`10862` checks).
- `python3 docs/research/verify_506_nearpercontest.py --mutate`: PASS (`truncation=39, noMstar=19, sanity=20`).
- `python3 docs/research/verify_506_nearpercontest_audit.py`: PASS (`28699` checks, peak 10.6 MB).
- `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1788 gap-map checks passed`.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## Repairs applied

- **R-NPC-1:** fixed $t=3$ crossover inconsistency (`L<=688` / `L<=710` text
  vs actual crossover $L<=709$) and aligned the $4.132*t$ proof line to the
  safe $4.14*t$ bound used by the verifier.
- **R-NPC-2:** fixed Proposition LT fixed-point error accounting to scale by
  integer coefficients ($L$, $M*-K$) / evaluate the four linear-combination
  terms to $1/(64 m L)$ each; documented the naive-coefficient failure.
- **R-NPC-3:** made the Proposition LT wording explicitly use the same
  `ln q_g = ln P_g` value already defined in §1 (notation consistency).
- **R-NPC-4:** added independent audit verifier
  `verify_506_nearpercontest_audit.py` covering Lemma L/CP/BL arithmetic and
  a truncated-path LT-TC tiny exact check.

## Scope statement

This audit does not claim milestone 2, does not change any leaf label, and
does not claim an $O(nL)$ worst-case contest for all $B=L$ near-periodic /
large-gcd cases. It confirms the log-truncated TC-compatible reduction,
the coset-profile identity/cost, and the $X5(4)$ cheap-phase budget
arithmetic after the repairs above; the $O(nL)$ $B=L$ contest remains OPEN.

## Ledger

**Question:** Is nearpercontest-506.md mathematically correct and honest about
scope/cost for the $B=L$ near-periodic close-pair contest?

**Result:** PASS with repairs R-NPC-1..R-NPC-4 applied on this audit branch.
The Lemma CP profile identity/cost and Lemma L truncation bound are correct;
Proposition LT is correct after coefficient-scaled fixed-point error
accounting (R-NPC-2); Proposition BL budget/crossover arithmetic is correct
after the $t=3$ crossover/proof-constant repair (R-NPC-1, exact crossover
$L=709$); Corollary LT-TC gives the claimed $C'=2e$ two-sided form. The
bit-sliced $O(L log log L)$ remark remains an unformalized sketch and is not
used as a proved bound. The $O(nL)$ worst-case $B=L$ near-twin/large-gcd
contest remains OPEN.

**Epistemic class:** audited elementary identities/cost bounds + exact finite
checks; cited PROVED-AUDITED dependencies used by reference; open remainder.

**Assumptions:** scope lock; exactly $\epsilon=1/20$; $B=L=h$; noisy
full-rotation reads; word-RAM $Theta(log(nL+2))$ bits; $X5(4)$ (E07);
Lemma S of near-twin-narrow (R-NT-1..9); Lemma R / TC shape (R-BG-1..10,
R-TC-1..8, R-NT-4); non-SEP* structure (R-LS-1..8); x10-fastlr profile
stage (R-FLR-1..10).

**Evidence:** repaired [nearpercontest-506.md](nearpercontest-506.md);
[verify_506_nearpercontest.py](verify_506_nearpercontest.py);
[verify_506_nearpercontest_audit.py](verify_506_nearpercontest_audit.py);
`python3 docs/research/verify_506_nearpercontest.py` (`OK: 10862`);
`--mutate` (`truncation=39, noMstar=19, sanity=20`);
`python3 docs/research/verify_506_nearpercontest_audit.py` (`OK: 28699`);
`python3 docs/research/verify_506_m2_gap_map.py` (`OK: 1788`);
`python3 scripts/check-research-docs.py` (pass).

**Failed approaches / not claimed:** no $O(nL)$ worst-case profile for all
near-square/large-$gcd$ near-periodic candidates; no exact-sign $O(nL)$
comparison; no claim that non-SEP* pairs have large $D_B$; no claim that the
$n/L$-read cheap phase covers all large $L$.

**Recommended next packet:** (a) formalize the log-truncated profile-to-contest
reduction as a small audited lemma (independent of near-periodic structure),
including coefficient-scaled fixed-point evaluation; (b) attack the large-gcd
near-periodic profile (an $O(L)$ word-RAM method for $D=O(ln L)$ shifted
indicator sums, or a lower-bound/obstruction); (c) upper/lower bound $D_B$ for
explicit close near-periodic same-length pairs to test whether the $n/L$-read
budget gap is real.

Overall for merge into `optimal-noisy`: **PASS with repairs R-NPC-1..R-NPC-4 (applied on this audit branch); O(nL) B=L contest remains OPEN.**
