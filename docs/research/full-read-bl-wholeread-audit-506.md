# Independent audit of the whole-read length guard `Psi_W` (#506 milestone 2, exactly `epsilon = 1/20`): PASS with textual repairs; `(GUARD)` remains OPEN on `R_W`

Status: **independent audit. Verdicts per packet item: (1) Runtime PASS; (2) Completeness PASS; (3) Theorem R algebra/constants PASS; (4) (FEAT) on classes (A)–(C) and the family re-proofs PASS with repair; (5) Labels / `R_W` statement / shipped-verifier reproduction / merge PASS with repair. Repairs R1–R4 below are textual only: no constant, gap, count or membership statement used below was found false, and no exact word-pair counterexample to any load-bearing claim was found. The residual class `R_W` and (FEAT) there remain OPEN exactly as the wholeread note states (with the route correction R1); `(GUARD)` for `L<h<2L` stays OPEN. No Lean, no milestone claim, no general lower bound.** The audited objects are `docs/research/full-read-bl-wholeread-506.md` (286 lines) and `docs/research/verify_506_full_read_bl_wholeread.py` (380 lines) on `origin/research/506-s49-wholeread-20261212` at `3cac2f5c` (verifier commits `69f3c544`, `27414b31`), based on `82220fbd`. This audit was written independently of that note; the auditor wrote none of it.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B>=L`, `0<delta<=1/8`; worst-case word-RAM `O(nL)` for `n>=1` including preprocessing and output).

Accepted inputs read on `origin/optimal-noisy` and used at their audited scope:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md);
[full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) (Lemma 2.1, Theorem A, Proposition 3.2 as context);
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) (Theorem G1c, Lemma 3.1, Proposition 3.3, Corollary 3.4c);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) (`Psi_2` Definition 2.0/Lemma 2.2, Theorem C at the implemented gate, Sections 4.1–4.2, Lemma 4.2, defect family Section 5);
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) (Section 6.3 template/family identification);
[full-read-bl-estar-506.md](full-read-bl-estar-506.md) and [full-read-bl-hierarchy-506.md](full-read-bl-hierarchy-506.md) (audited integrated versions; template strings and sparse-family parameters compared literally against the wholeread verifier, Section 4 below);
[composition3-promise-506.md](composition3-promise-506.md) (`X5` items 1–4, in particular `X5(2)` with `c_B=1/52500`, via guard4 Section 1.1).

Companion finite verifier (this audit's own):
[`verify_506_full_read_bl_wholeread_audit.py`](verify_506_full_read_bl_wholeread_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 6. Labels below: **PASS** / **PASS with repair** are verdicts on the wholeread note's claims; **proved** means re-derived here or in the wholeread note at the stated imported scope; **verified finite** means exact bounded computation in [A]–[I] of the audit verifier; **open** is unchanged from the wholeread note.

**Summary verdicts.**

| Item | Verdict | Load-bearing content |
|---|---|---|
| 1 Runtime `O(nL)`, no `h`/`B` | PASS | Sections 2–3 of wholeread note re-checked; gate order, absorption and exact comparison identity verified [B] |
| 2 Completeness at `C_G=3*10^7` | PASS | Gate conversion, `Psi_2` at `u+1`, boundary Bernstein + union over `16(L-1)` verified [A][B] |
| 3 Theorem R, `C_W=2^60`, `kappa=10^-9`, `8750 ln2` vs `X5(2)` | PASS | Both `n*M` cases and cases (i)–(iv) re-derived [C] |
| 4 (FEAT) on (A)/(B)/(C); families | PASS with repair (R2, R3) | Dichotomy, boundary gap/variance, lag-17/lag-`k+1`/lag-1 counts and both decoders verified [D]–[H] |
| 5 Labels, `R_W`, reproduction, merge | PASS with repair (R1, R4) | Shipped output reproduced byte-identically; merge into newest `optimal-noisy` clean; route sentence R1 corrected below |

## 1. Runtime: `Psi_W` is worst-case `O(nL)` for every `n>=1` — PASS

`Psi_W`'s steps use only `n, L, u, g` and the reads: the Gate_W compare, the primitivity divisor test on `g`, imported `Psi_{L-1}` (`L<=17`) or `Psi_2` at `u+1` plus the all-boundary-lag component (`L>=18`). Neither `h` nor `B` occurs in any step; they occur only in the analysis (`Phi_eff`, `M`, `N*`). Deterministic: no coins anywhere.

Absorption re-checked case by case. `L<=17`: step 1 is an absolute constant (trial division to `sqrt L<=5`, each divisor test `O(L)<=17`) and `Psi_{L-1}` is `O(nL)` by guard3 Proposition 3.3 (I6) including its gate; output is one bit. `L>=18` below Gate_W: step 0 runs first and rejects in `O(1)` parameter compares, `O(1)<=O(nL)` since `n>=1`, `L>=2`. Above Gate_W, `n>=10^7 L(u+ceil(log2 L)+3)>=10^7 L`: primitivity `O(L^{3/2})<=O(L^2)<=O(nL)`; component (a) `O(nL)` by guard4 Lemma 2.2 at exponent `u+1` (its gate `10^7L((u+1)+ceil(log2 L)+1)` is implied by Gate_W's `+3`); component (b) preprocessing `O(L^2)` (`L` lags × `L` starts, 16 letter pairs) absorbed as `L<=n`; per read `16(L-1)` products `N(a,Y_0)N(b,Y_p)` into accumulators, `O(nL)`; comparisons `16(L-1)` exact integer compares. The comparison identity was re-verified exactly [B]: with `Acc` the integer numerator sum, acceptance `|Acc/(3136n)-Cnt_g/L|<=tau_B` is equivalent to `|Acc*L-3136*n*Cnt_g|^2 <= 3136^2 L^2 n * 64(u+4+ceil(log2(16L)))`, and the squaring is legitimate since both sides are nonnegative rationals with `tau_B^2` rational. Word size: the note asserts `O(log(nL))`-bit integers; this follows above the gate because `u+4+ceil(log2(16L))<=2(u+ceil(log2 L)+3)<=n/(5*10^6 L)`, so the right side is `O(n^2 L)` and the left arguments are `O(nL)` before squaring — a constant number of words. (Minor expository note: this one-line gate consequence for `u` is implicit in the wholeread Section 3; it is not a gap.) Total constant is independent of `n,L,u,B,h`. **PASS.**

## 2. Completeness at `C_G=3*10^7` — PASS

Hypothesis `n>=3*10^7 L(u+ln L)`, `u>=3`, truth `g` a rotation. Gate conversion re-derived: `ceil(log2 L)<=log2 L+1=(ln L)/(ln2)+1<=2 ln L+1` (using `ln2>69/100>1/2`, bracket re-proved [A] with an independent `N=10` atanh tail), so `u+ceil(log2 L)+3<=u+2 ln L+4<=3(u+ln L)` (as `4<=2u+ln L`); hence `n>=Gate_W` and a fortiori the `Psi_2(u+1)` gate. `L<=17`: imported (I6) at `C_G=10^6`, dominated by `3*10^7`. `L>=18`: component (a) fails with probability `<=2^{-(u+1)}` by guard4 Theorem C at exponent `u+1`. Component (b): each `xi_{s,a,b}` lies in `{3481,-59,1}/3136` (range `3540/3136<2` [A]), `Var<=E[xi^2]<=(3307/3136)^2<4` (Section 3 below), mean `R_g(s;b,a)` under completeness, `tau_B<=1/500` above the gate (`tau_B^2<=128/(10^7 L)<=128/(10^7*18)<1/500^2`, using `ceil(log2(16L))<=ceil(log2 L)+4` [B]). Bernstein denominator `<=8+(4/3)tau_B<9`; exponent `>=n tau_B^2/9=(64/9)(u+4+C)>=(u+3+C)ln2` with `C=ceil(log2(16L))` (`64/9>7/10>ln2` [A][B]); per-component failure `<=2exp(-(u+3+C)ln2)=2^{-(u+2+C)}<=2^{-(u+2)}/(16L)` since `2^C>=16L`. Union over the `16(L-1)<16L` components (all `s=1..L-1`, all `a,b`) gives `<=2^{-(u+2)}`. Total `<=2^{-(u+1)}+2^{-(u+2)}=(3/4)2^-u<=2^-u`. The `2^-u` budget is met with the stated split; no hidden `L` factor survives because `C` was chosen with `16L` inside the logarithm. **PASS.**

## 3. Theorem R: algebra and constants — PASS

Statements re-derived independently [A][C]; imports checked against guard2 Lemma 2.1 / Theorem A, guard4 Section 1.1 (`X5(2)`, `c_B=1/52500`) and composition3 `X5`.

*Pair and `M`.* `L>=18`, `L<h<2L`, `S in C_506`, `B>=h`, `g` primitive length `L`. `D_B(q_S,q_g)>0`: the `L` rotations of primitive `g` are distinct, so `p_g(w)=1/L` on its support; `p_S=p_g` would force `S`-multiplicity `h/L`, impossible for `L<h<2L` (`L∤h`). Finite illustration [E] (all binary primitive pairs at the sampled `(L,h)` differ; all binary primitive words of length `<=12` have distinct `(n-1)`-mers, supporting the imported "`g` in the minimax class" step via (I8), the same step audited in guard3 Proposition 3.3 and hierarchy (I3)). Hence (I5) applies to `(S,g)`, both lengths `<=B`.

*The two lower bounds on `n`.* (i) `X5(2)` at `B>=h>L`, `delta=2^-u` (`t=u`): `N*>=B^4 u/(52500L)>=h^4u/(52500L)`. (ii) Two-point: `ln(1/(1-(1-2^-u·2)^2))/(2D_B)`. The inside is `4·2^-u(1-2^-u)<4·2^-u`, so the logarithm exceeds `(u-2)ln2` and the bound exceeds `(u-2)ln2/(2D_B)>=u·ln2/(6D_B)` exactly when `3(u-2)>=u`, i.e. `u>=3` [C]. Therefore `n>=C_W max(h^4u/(52500L), u ln2/(6D_B))`.

*`n*M>=C_W u ln2/6` in both min cases.* `M=min{D_B,8750(ln2)L/h^4}`. If `M=D_B`, use (ii). If `M=8750(ln2)L/h^4`, use (i): `n*M>=C_W·h^4u/(52500L)·8750(ln2)L/h^4=C_W·u·ln2·(8750/52500)=C_W·u·ln2/6`, since `8750/52500=1/6` **exactly** [C]. This is the `8750 ln2 L/h^4`-against-`X5(2)` check: the constant `8750` is exactly `52500/6`, no slack hidden there.

*Exponent.* For a maximising mean component, `n·Phi_X>=n·kappa·M>=C_W kappa u ln2/6>=(u+1)ln2` because `C_W kappa=2^60/10^9>=8` (in fact `≈1.15·10^9`) and `8u/6>=u+1` for `u>=3`; acceptance then forces a deviation `>=gamma/2` from the `S`-mean (triangle inequality once `tau<=gamma/2`), bounded by `2exp(-(u+1)ln2)=2^-u`. For LIN9/boundary `Phi_X>=kappa M T_X>=kappa M` since `T_X>=1`. Below Gate_W acceptance is empty (acceptance implies the gate passed and the component ran), so the reduction is valid there too.

*Case (i) letter.* `tau_L^2/(gamma_Let^2/4)=196(u+1)/(n·(gamma^2/L^2))<=196(u+1)/(n Phi_Let)<=1568/(C_W kappa ln2)<1` [C] (`gamma^2/L^2>=Phi_Let`, `(u+1)/u<=4/3`). Per-group Chebyshev `4Var/(m gamma^2)=4/(m Phi_Let)<=8G/(n Phi_Let)<=592/(C_W kappa ln2)<=1/4` with `G=6u+19<=37u/3` (`37u-3G=19(u-3)>=0`) and `m>=n/(2G)` above the gate; median step `exp(-G/8)<=2^{-(u+1)}` since `(6u+19)/8>=7(u+1)/10>=(u+1)ln2`. Acceptance (`|Zmed-29L/300|<=tau_L<=gamma/2`, `E_SZ=29L/300+gamma`) forces at least half the `G` (odd) groups `<=Zmed<=E_S-gamma/2`. Uses (I4) verbatim at exponent `u+1`.

*Case (ii) UM.* `Phi_UM<=(gamma^2/4)/(2sigma^2)`, so `gamma^2/sigma^2>=8kappa M`. `sigma_a^2>=59/(3600L)` re-derived: `Var(X_a/L)>=E[Var(X_a|W)]/L^2>= (59L/3600)/L^2` (per-position Bernoulli variance is `19/400` or `59/3600`, minimum the latter; `E[X_a|W]=lambda·count_a(W)+L/60`). Threshold `tau_1^2<=gamma^2/4` iff `nL gamma^2>=1024(u+3)`; and `nL gamma^2>=n kappa M·59/450>=C_W kappa u ln2·59/2700>=1024(u+3)` by `C_W kappa·59·ln2>=2048·2700` [C] (using `u+3<=2u`). Bernstein denominator `2sigma_a^2+gamma/3` is exactly guard3's MI-UM form.

*Case (iii) LIN9.* `gamma^2/(f+1/L)>=1600 Phi_LIN9>=1600 kappa M T_w`; `F_w<=f_w+gamma_w` splits the threshold ratio into `term1+term2` with `term1<=25u/(kappa nM)<=150/(C_W kappa ln2)<1/2` and, for a differing `w`, `gamma>=1/(Lh)` (nonzero integer numerator over `Lh`), `n gamma/u>=C_W h^3/(52500L^2)>=C_W L/52500`, and `T_w/L<=2/L+1/3<=4/9` at `L>=18` (from `B_w<=ceil(log2(2L))<=L`, using `F_w>=1/L` on `supp_9(g)` and `2L<=2^L` [B]), giving `term2<=40000(T_w/L)52500/C_W=2.1·10^9(T_w/L)/C_W<1/2` [C]. Total `<1`. Denominator `400(f+1/L)+(17/30)gamma` is guard3's MI-9 form.

*Case (iv) boundary.* `gamma^2>=32 Phi_BND>=32 kappa M T_B`; ratio `256uT_B/(n gamma^2)<=8u/(kappa nM)<=48/(C_W kappa ln2)<1` [C].

All four cases use only (I1)–(I5) at their stated scopes plus the Section 5.1 identities re-checked in Section 4.1 below. **PASS.**

## 4. (FEAT) on (A), (B), (C), and the families — PASS with repair (R2, R3)

Throughout `M<=K0L/h^4<=6125L/h^4`, `K0=8750ln2<6125` (from `ln2<7/10` [A]).

### 4.1 Boundary-lag identity, gap, variance (used in (B) and Theorem R(iv))

Re-derived: positions `0` and `L-s` are distinct; conditional on the clean window the two noises are independent and `sum_y K(y,alpha)M(a,y)=1[a=alpha]`, so `E_S[xi_{s,a,b}]=R_S(L-s;a,b)=R_S(g0+s;b,a)` (reindexing `R_S(h-t;a,b)=R_S(t;b,a)`), candidate `R_g(s;b,a)`, gap `Delta_{s,a,b}`. `E[xi^2]=E_W[e_1e_2]<=(3307/3136)^2<4` with `e` the match/mismatch values recomputed by direct summation over `Y` [A]; centred bound `<=3540/3136<2`. Nonzero `|Delta|` is a multiple of `1/(Lh)` (denominators `h` and `L`), used only in Section 5 discussion. **PASS.**

### 4.2 Class (A): order-1 differs — Section 7.1 dichotomy

Let `gamma_Let=lambda^2[W_block+L^2 sum_a(p_a(S)-p_a(g))^2]`.

*Letter-large subcase* (`gamma_Let>=1/(250√L)`, also class (C)): if `gamma_Let<=1/3`, `Phi_Let>=gamma^2/(2L^2)>=1/(125000L^3)` (`250^2·2=125000`); if `gamma_Let>1/3`, `1+3gamma<6gamma` gives `Phi_Let>1/(18L^2)>=1/(125000L^3)` [D]. Ratio `Phi_Let/M>=h^4/(125000·6125·L^4)>1/(125000·6125)=1/765625000>kappa` using `h>L` [D].

*UM subcase* (`gamma_Let<1/(250√L)`): `W_block<=gamma_Let/lambda^2`, and `sigma_a^2<=19/(400L)+lambda^2W_block/L^2<19/(400L)+1/(250L^{5/2})<=1/(20L)` since `400<=250L^{3/2}` iff `(8/5)^2<=L^3`, true already at `L=2` and increasing [D]. For the differing letter `gamma_a>=lambda/(Lh)`. `Phi_UM(gamma,sigma^2)` is increasing in `gamma` (cross-multiplied numerator `8sigma^2(gamma_2^2-gamma_1^2)+(4/3)gamma_1gamma_2(gamma_2-gamma_1)>0`; grid-checked [D]) and decreasing in `sigma^2`, so it is at least its value at `(lambda/(Lh),1/(20L))`: denominator `<=1/(10L)+1/(3L^2)<=1/(8L)` for `L>=18` (`40<=3L`), numerator `lambda^2/(4L^2h^2)`, giving `Phi_UM>=2lambda^2/(Lh^2)` and ratio `>=392/(225·6125)>kappa` [D]. Hence (FEAT) via letter or UM. **PASS** in the Theorem R scope `L>=18` (see R2).

*Dominant-run inclusion — repair R3.* The wholeread text adds "(p_A differs by `g0/(Lh)!=0`)". The qualitative inclusion in class (A) is correct, but that exact value holds only in subcases. For a deletion pair (`T` = `S` with `g0=h-L` letters deleted from a run of letter `X` with `S`-count `c_X(S)`): `p_X(S)-p_X(T)=c/h-(c-g0)/L=g0(h-c_X(S))/(Lh)`, nonzero iff `c_X(S)<h` (true for primitive nonconstant `S`), of absolute value `>=g0/(Lh)`, with equality iff `c_X(S)=h-1`. The stated `p_A` formula is the `X=A`, `c_A=h-1` subcase. Repair: replace the parenthetical by the displayed general value (or "`|p_X(S)-p_X(T)|>=g0/(Lh)!=0` for the run letter `X`"). No conclusion changes: order-1 differs, so class (A) applies.

### 4.3 Class (B): some `|Delta|>=1/h`

`Phi_BND(gamma)=gamma^2/(32+(8/3)gamma)` is increasing for `gamma>0` (derivative numerator `gamma(64+(8/3)gamma)>0`; grid [D]), `gamma∈[1/h,1]`, so `Phi_BND>=(1/h^2)/(32+8/(3h))>=1/(33h^2)` (`32+8/(3h)<=33`). `T_B=1+(4+ceil(log2(16L)))/u<=(7+ceil(log2(16L)))/3<=L` using `ceil(log2(16L))<=L` (`16L<=2^L`, `L>=8`, induction step identity checked [B]) and `u>=3`. Ratio `(Phi_BND/T_B)/M>=h^2/(33·6125·L^2)>=1/202125>kappa` [D]. **PASS** (scope `L>=18`, R2).

### 4.4 Class (C): letter-large

Exactly the first subcase of 4.2 with no order-1 hypothesis; ratio identical. The imported remark that for `L<=11856` the letter gap is always `>=98/(225L)>=1/(250√L)` (guard4 Corollary 6.4) is context only and changes nothing. **PASS.**

### 4.5 Hierarchy families (lag `k+1`)

Offset table re-derived and brute-forced [F]: with `d=k+1`, `q1=d`, `q2=2d`, `M=4k+8`, only first-endpoint offsets `0,q1,q2` can fail to give `(A,A)` at lag `d` (destination site iff offset `0` or `q1`); `g` (own block) gives `(C,C)` count `0`, `S` (next block, cyclic pairs `Q→Q` `a-1` times, `Q→P`, `P→Q`) gives exactly `1`, hence `Delta_{d,C,C}=1/h` (also `Delta_{d,A,C}=Delta_{d,C,A}=-1/h`, `Delta_{d,A,A}=1/h` at samples [F]). Orders/lags `<=k` agreement, primitivity, `W_block=4d/h` brute-forced at `(k,a)=(1,3),(2,3),(3,3),(5,3),(8,3),(8,4),(20,3)` [F]. Membership: the auditor implemented the audited hierarchy Section 4.2 `C`-spacing decoder (unique `M-d`/`M+d` spacings, then phase cases (3A)/(3C) with the interval `[m*-M,c*]`) and it recovers **every** start `r` at all samples above [F]; distinct `(L-1)`-mers also brute-forced. The wholeread condensation states the same interval step in compressed form; the no-wrap justification is the one spelled out in the audited hierarchy note and is confirmed by the decoder implementation. `a_k` letter bound: `ratio^2=coeff_k·a/(a+1)^2<coeff_k/a<1` for `a=a_k>coeff_k`, identity and samples checked [F]. **PASS.**

### 4.6 Estar and MI 490-templates (lag 17)

Transcription checked literally: the auditor compared the wholeread verifier's two 490-strings against `QSTR` in the integrated estar and MI verifiers on `origin/optimal-noisy` — byte-identical for both templates (estar differs from MI only at offsets `29..45` region). Counting table re-derived: special first-endpoint offsets are exactly `3` (second endpoint site 20, pair `(Q[3]=C,v1(dest))`), `20` (pair `(v1(i),v2(dest))`), `37` (pair `(v2(i),C)` since `Q[54]=C`); all other offsets contribute a common per-block `(C,C)` count `F_CC` independent of block type and destination shift (wrap offsets `o>=473` land at non-site offsets `0..16`). Contributions: `o=3`: exactly the `P` destinations, count `1` in both words; `o=37`: `Q` blocks, `a-1` in `g_a`, `a` in `S_a`; `o=20`: `0` in `g_a` (own block `(A,C)/(C,A)`), `1` in `S_a` (adjacent-pair table). Totals `C_g=aF_CC+a`, `C_S=(a+1)F_CC+a+2`, so `Delta_{17,C,C}=[F_CC+(a+2)/(a+1)]/490-[F_CC+1]/490=1/h`. Brute-forced [G]: `F_CC=131` (estar), `120` (MI); counts and gap at `a=2,3,4`; lags `s<=8` all zero at `a=2,3`; `W_block=68/h` brute-forced; primitivity and distinct `(L-1)`-mers at `a=2,3`. Membership: the auditor implemented the unified marker decoder (`K=Q[54:78]` phase, site-1 unique-`C`/site-2 unique-`A` cases, else interval `[p2-490,p1]` of `474` residues with the explicit no-wrap exclusions) and it recovers every start for both templates at `a=2,3` [G]. Estar `E*` identification: orders `1,9` agree [G] and radius-8 neighbourhoods identical [G], so the audited estar block attribution gives `Delta_{s<=8}=0`; letter threshold `a0=447556` minimal by exact squaring, with `ratio^2` proportional to `a/(a+1)^2` (identity checked at samples including `a0-1,a0`) [G]. MI identification: the MI template string equals the MI note's verifier `QSTR` exactly, so the Section 6.3 family (`a>=A1` subset of `a>=2`) is rejected via lag 17 as claimed, bypassing MI. **PASS.**

### 4.7 Defect family (lag 1)

Imported audited gap (guard4 Section 5.4: `Delta_{1,A,A}=Delta_{1,C,C}=1/(3b)=1/h`, `b` even `>=22`) re-checked finitely [H] at `b=22,40,62` including distinct `(L-1)`-mers. Class (B) applies. **PASS.**

## 5. Labels, `R_W`, reproduction, merge — PASS with repair (R1, R4)

*Labels generally.* Proved/imported/conditional/open are kept distinct in the wholeread Sections 0–12: Theorem R is labelled modulo (I1)–(I5); completeness modulo (I3)(I4)(I6); Section 9 composition is explicitly conditional with "no tag is upgraded"; Section 10 heuristics are labelled scaling remarks, not lower bounds; `L<=11856` letter context is imported. The auditor found no load-bearing label upgrade. Two exact-statement repairs follow.

*Repair R1 (route enumeration on `R_W` — the one substantive textual error).* Wholeread Section 0 and Section 8 (second bullet) state that on `R_W` "(FEAT) would have to be supplied by the LIN9 component". That is not entailed by the definitions and contradicts the note's own Section 8 first bullet. On `R_W` the UM and letter signals are indeed `0` (order-1 equal; `Phi_Let=0` by the indicator), but `Phi_eff` also contains the boundary term `Phi_BND/T_B` with gaps in `[1/(Lh),1/h)`, and `M=min{D_B,cap}` is pair-specific. Abstract rational check [I] (no word pair claimed): `h=200, L=100, gamma=1/(2h)=1/400<1/h, T_B=10` gives `Phi_BND/T_B>=kappa·8750(ln2)L/h^4>=kappa·M`, so a sub-`1/h` boundary gap of order `1/h` can supply (FEAT) through the cap side alone; likewise through `M=D_B` when `D_B` is small. Correct statement: on `R_W`, (FEAT) could only be supplied by the LIN9 term **or** by a subthreshold boundary term; neither is proved on all of `R_W`, and that corrected open statement is what Section 8's conclusion amounts to. Required textual fix at integration: in Section 0, Section 8 second bullet, and the Section 12/ledger shorthand "via LIN9", replace the exclusive LIN9 wording accordingly. The openness verdict itself is unchanged.

*Repair R2 (scope of Section 7).* The (FEAT) proofs in Sections 7.1–7.2 use `L>=18` (denominator step `40<=3L`, `h>=18` for `T_B`/`Phi_BND` bounds) — the Theorem R universe. For `L<=17` unconditional soundness is imported (I6), but the Section 7.1 UM estimate is not stated/proved there. Fix: add "`L>=18` (the Theorem R range; `L<=17` is (I6))" to the Section 7 heading sentence and to the definition of `R_W` in Section 8 (which as written does not bound `L` below). No mathematical claim changes.

*Repair R4 (provenance at integration).* The wholeread source list describes the hierarchy/estar notes by their pre-audit branch commits (`82220fbd`/`35488e54`, "unaudited") and guard5 as unaudited context. On newest `origin/optimal-noisy` those notes are the audited integrated revisions (same templates/parameters — verified in Sections 4.5–4.6 — and guard5 is now integrated audited context still unused). At integration, update those provenance lines to the integrated audited versions; the historical statement about the versions actually used remains accurate. This audit's branch is based on `efb5d7c2` (newest `optimal-noisy` at audit start); on re-fetch during the audit the tip had advanced to `020b8c51` by guard5/mi-truescale integrations only (12 added files, none of guard2/3/4, hierarchy, estar, MI or composition3 changed), and the merge test below was rerun against `020b8c51`.

*Shipped verifier reproduction.* The auditor ran `verify_506_full_read_bl_wholeread.py` as extracted from `3cac2f5c` (exit 0). Its output is **byte-identical** to the recorded output in wholeread Section 11 (diff empty). The shipped [A]–[I] checks are genuine but thinner than this audit's in places (e.g. [C] checks the threshold constants without the per-case chains of Section 3 above, and [F]/[G] check distinctness without implementing the decoders); the parametric arguments are in the text and were re-derived above, so this is not a defect in the note.

*Merge.* `git merge-base` of the two tips is `82220fbd`; `git merge-tree --write-tree origin/optimal-noisy(020b8c51) origin/research/506-s49-wholeread-20261212(3cac2f5c)` exits `0` with no conflicts, and the merged tree differs from `optimal-noisy` by exactly the two added wholeread files (286+380 lines), retaining the audited estar/hierarchy notes and audits. **PASS with repairs R1, R4** (R1 required for exactness; R4 at integration).

## 6. Finite verifier output (this audit)

`python3 docs/research/verify_506_full_read_bl_wholeread_audit.py`:

```
[ok] [A] KM=I, lambda^2=196/225, alpha^9<17/10, E[M^2] recomputed by summing over Y, lag values/range, 69/100<ln2<7/10 (exact)
[ok] [B] gate/tau_B algebra, 16L<=2^L and 2L<=2^L induction recurrences, runtime absorption shapes, boundary comparison identity, union-bound arithmetic (exact)
[ok] [C] Theorem R constants re-derived: 8750/52500=1/6, (u-2) step, CW=2^60 kappa=1/10^9 against every case-(i)-(iv) inequality (exact)
[ok] [D] (FEAT) ratios letter/UM/boundary >kappa with K0<=6125; sigma^2 inputs; Phi_UM/Phi_BND monotone on grids (exact)
[ok] [E] window laws of primitive pairs always differ (finite); primitive binary words n<=12 have distinct (n-1)-mers (exact)
    NUMERIC-INT hier k=1 a=3: L=36 h=48 Delta_d(C,C)=1/48 (exact)
    NUMERIC-INT hier k=2 a=3: L=48 h=64 Delta_d(C,C)=1/64 (exact)
    NUMERIC-INT hier k=3 a=3: L=60 h=80 Delta_d(C,C)=1/80 (exact)
    NUMERIC-INT hier k=5 a=3: L=84 h=112 Delta_d(C,C)=1/112 (exact)
    NUMERIC-INT hier k=8 a=3: L=120 h=160 Delta_d(C,C)=1/160 (exact)
    NUMERIC-INT hier k=8 a=4: L=160 h=200 Delta_d(C,C)=1/200 (exact)
    NUMERIC-INT hier k=20 a=3: L=264 h=352 Delta_d(C,C)=1/352 (exact)
[ok] [F] hierarchy lag-(k+1) gap, orders/lags<=k, distinct mers, W_block, and full decoder recovery at samples (exact)
    NUMERIC-INT hier k=1: a_k=630000 letter-ratio^2=4302592000000/10716334020027 (exact Fraction<1)
    NUMERIC-INT hier k=2: a_k=770000 letter-ratio^2=2958032000000/5336113860009 (exact Fraction<1)
    NUMERIC-INT hier k=3: a_k=910000 letter-ratio^2=44746956800000/67076247420081 (exact Fraction<1)
    NUMERIC-INT hier k=8: a_k=1610000 letter-ratio^2=2473990400000/2592103220001 (exact Fraction<1)
    NUMERIC-INT hier k=20: a_k=3802796 letter-ratio^2=1431664469132800/1431665237297691 (exact Fraction<1)
[ok] [F] hierarchy a_k letter inequality at sample k (exact)
    NUMERIC-INT estar a=2: L=980 h=1470 F_CC=131 C_g(17;CC)=264 C_S=397 Delta17=1/1470 (exact)
    NUMERIC-INT estar a=3: L=1470 h=1960 F_CC=131 C_g(17;CC)=396 C_S=529 Delta17=1/1960 (exact)
    NUMERIC-INT estar a=4: L=1960 h=2450 F_CC=131 C_g(17;CC)=528 C_S=661 Delta17=1/2450 (exact)
[ok] [G] estar template: sites, marker, lag-17 gap/counts, lags<=8 zero, W_block=68/h, distinct mers, marker decoder (exact)
    NUMERIC-INT mi a=2: L=980 h=1470 F_CC=120 C_g(17;CC)=242 C_S=364 Delta17=1/1470 (exact)
    NUMERIC-INT mi a=3: L=1470 h=1960 F_CC=120 C_g(17;CC)=363 C_S=485 Delta17=1/1960 (exact)
    NUMERIC-INT mi a=4: L=1960 h=2450 F_CC=120 C_g(17;CC)=484 C_S=606 Delta17=1/2450 (exact)
[ok] [G] mi template: sites, marker, lag-17 gap/counts, lags<=8 zero, W_block=68/h, distinct mers, marker decoder (exact)
[ok] [G] estar orders 1 and 9 agree at a=2,3 (exact)
[ok] [G] estar radius-8 neighbourhoods of sites 20/37 identical (exact)
    NUMERIC-INT estar a0=447556: ratio^2=16224871720960/16224888728169 (exact Fraction<1)
[ok] [G] estar a0=447556 letter threshold minimal, ratio^2~a/(a+1)^2 (exact)
    NUMERIC-INT defect b=22: L=44 h=66 Delta_1(A,A)=Delta_1(C,C)=1/66 (exact)
    NUMERIC-INT defect b=40: L=80 h=120 Delta_1(A,A)=Delta_1(C,C)=1/120 (exact)
    NUMERIC-INT defect b=62: L=124 h=186 Delta_1(A,A)=Delta_1(C,C)=1/186 (exact)
[ok] [H] defect family lag-1 gaps 1/h, distinct (L-1)-mers (exact)
[ok] [I] 2^65 bookkeeping; abstract sub-1/h boundary route not excluded by definitions alone (exact rational example, no pair claimed)
OK: all whole-read audit checks passed
```

The computations are evidence for the finite instances/templates and the finite constant inequalities; the all-parameter statements are the re-derivations in Sections 1–5 above, modulo the named audited imports. Block [I]'s rational example is explicitly **not** a word pair and proves no realizability in `R_W`; it only refutes the exclusive route wording (R1).

## 7. Limitations

- Modulo the same audited imports (I1)–(I9) at their stated scopes. This audit re-derived the wholeread note's new arguments (runtime absorption, boundary component, Theorem R cases, Section 7.1–7.2 ratios, family counting tables and both decoders) and finite-checked them; it did not re-audit guard2/guard3/guard4 themselves.
- Repairs R1–R4 are textual and must be applied to the wholeread note at integration (that note is not on this audit branch, by packet scope). R1 is required for exactness of the `R_W` route statement; R2–R4 are scope/provenance clarifications. No repair changes any constant, class or family conclusion.
- `R_W`, (FEAT) on `R_W` (via LIN9 or subthreshold boundary), `R_W∩E_9` emptiness/membership, strong-form uniformity, and `(GUARD)` for `L<h<2L` remain **OPEN**. (FEAT) failure at a pair would not prove `Psi_W` (or any guard) fails there; no general lower bound is claimed here or in the audited note.

## Ledger

- **Question.** Independent audit of the whole-read length-guard note (#506 milestone 2, exactly `eps=1/20`): runtime `O(nL)` for all `n>=1` without `h`/`B`; completeness at `C_G=3*10^7`; Theorem R constants (`C_W=2^60`, `kappa=10^-9`, `8750 ln2 L/h^4` vs `X5(2)`); (FEAT) on classes (A)–(C) including the Section 7.1 dichotomy, boundary-lag gap/variance and the hierarchy/estar/MI/defect family re-proofs; labels, exact `R_W` statement, shipped-verifier reproduction and clean merge into newest `optimal-noisy`. PASS / PASS with repair / FAIL per item, exact counterexamples for any FAIL.
- **Result.** **PASS with textual repairs; no FAIL.** (1) Runtime PASS. (2) Completeness PASS. (3) Theorem R PASS (`8750/52500=1/6` exact; both `n*M` cases and cases (i)–(iv) re-derived). (4) (FEAT) classes and families PASS with repairs R2 (state `L>=18` scope of Section 7 / `R_W`) and R3 (dominant-run parenthetical: general run-letter difference is `g0(h-c_run)/(Lh)!=0`, equality `g0/(Lh)` only if `c_run=h-1`). (5) Labels/`R_W`/reproduction/merge PASS with repairs R1 (on `R_W`, (FEAT) could come from LIN9 **or** sub-`1/h` boundary — exclusive LIN9 wording in wholeread Sections 0/8/ledger must be corrected; openness unchanged) and R4 (update hierarchy/estar/guard5 provenance to audited integrated versions at integration). Shipped verifier output reproduced byte-identically; merge into `020b8c51` clean (exactly the two wholeread files added). `(GUARD)` stays OPEN; residual `R_W` open.
- **Epistemic class.** Independent audit: re-derivations of the wholeread note's new proofs modulo named audited imports, plus exact finite computations (own verifier [A]–[I], including full decoder implementations not in the shipped verifier). Repairs R1–R4 are textual; no new guard, lower bound, Lean claim or milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps=1/20`; imports (I1)–(I9) as in wholeread Section 1.2 at audited scope (guard2 Lemma 2.1, guard3 Theorem G1c/Lemma 3.1/Proposition 3.3, guard4 `Psi_2` Theorem C/Lemma 4.2/defect family, `X5(2)`, exponent shift, distinct-`(L-1)`-mer criterion). Hierarchical/estar parametric facts were re-checked against the audited integrated notes, not merely the pre-audit branch versions.
- **Evidence.** Sections 1–5 re-derivations; `verify_506_full_read_bl_wholeread_audit.py` output in Section 6 ([A] channel/ln2 with independent `N=10` bracket; [B] gate/runtime/comparison/union arithmetic and induction recurrences; [C] Theorem R constants; [D] (FEAT) ratios/monotonicity; [E] primitive finite checks; [F] hierarchy gaps/orders/decoders/`a_k`; [G] both 490-templates lag-17 counts, marker decoders, estar `a0`; [H] defect gaps; [I] `2^65` bookkeeping and abstract route example). Shipped verifier rerun: byte-identical to wholeread Section 11. Merge: `merge-tree` vs `020b8c51` exit 0, diff = two added files.
- **Failed approaches.** None of the audit's attempted refutations succeeded: the offset tables for hierarchies (offsets `0,q1,q2`) and 490-templates (special offsets `3,20,37`) close exactly; both decoders recover every start at samples; every Theorem R threshold chain closes with the stated constants (margins are large, but each algebraic step also checks exactly). Two statements failed as *worded*: the exclusive LIN9 route sentence on `R_W` (R1, abstract rational refutation of the wording only, no word pair) and the dominant-run exact-difference parenthetical (R3, general formula above). No exact word-pair counterexample to any load-bearing claim was found.
- **Recommended next packet.** (i) Integrate the wholeread branch with repairs R1–R4 applied to its text. (ii) Decide (FEAT) on the corrected residual: LIN9 **or** subthreshold-boundary route on `R_W` (equivalently a `D_B`-normalised MI-9/boundary inequality in the residual), or construct a primitive pair in `R_W∩E_9` / violating (FEAT) via both routes. (iii) Strong-form uniformity over `g` for `Psi_W` (still needed for full `(GUARD)` even if (FEAT) closes).
- **Branch and commit.** Branch `research/506-s49-wraudit-20261212`, based on `origin/optimal-noisy` at `efb5d7c2` (newest at audit start; rechecked against `020b8c51` during the audit, Section 5). Verifier commit `d3c0c817`; note commit recorded in the push (see git log on the branch). Not merged; no GitHub post.

