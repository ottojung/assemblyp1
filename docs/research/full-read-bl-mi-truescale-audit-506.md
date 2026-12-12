# Independent audit of the true-scale note on the MI counterexample family (#506 milestone 2, exactly `eps = 1/20`): item (ii) FAIL as stated (exact counterexample; `/16` repair), items (iii)/(v) PASS with repair, item (iv) PASS

Status: **independent audit note (this note is the audit; the target note remains UNAUDITED pending the repairs in Section 7).** Target: `docs/research/full-read-bl-mi-truescale-506.md` and `docs/research/verify_506_full_read_bl_mi_truescale.py` on `origin/research/506-s49-truescale-20261212` at `4e0f9400` (verifier `06a341e6`), based on `origin/research/506-s49-mi-20261212` at `3a508d92`. This audit was written independently of both notes (no shared authorship of the audited text) and re-derives every constant below from the definitions with its own exact verifier. `(GUARD)` for `L < h < 2L`, `X10'`, and milestone 2 remain **OPEN**; no general lower bound and no milestone completion is claimed here or endorsed from the target note.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources used, at their audited statements unless flagged:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[composition3-promise-506.md](composition3-promise-506.md) with [composition3-audit-506.md](composition3-audit-506.md) (Definitions P/V, `C_506`, `N*`, `X5` items 1-4 at `c_B = 1/52500`, `X10'`, the shift `X2'(c)`);
[noisy5-lower-bound-assembly-lean-506.md](noisy5-lower-bound-assembly-lean-506.md) (kernel-checked `X5(2)` at the exact constant `ln2/(684 v5) >= 1/52500`, reviewed in [noisy5-lower-bound-assembly-lean-review-506.md](noisy5-lower-bound-assembly-lean-review-506.md));
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) (`Psi_9` Definition 2.0, Lemma 3.1, MI in Section 3.2, Theorem G1c);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) (`Psi_2` Definition 2.0, Section 3 completeness machinery, Section 4.1/4.2 population identities and Lemma 4.2 ingredients, Lemmas 6.2-6.3 proof form);
[full-read-length-guard-506.md](full-read-length-guard-506.md) (Lemma 2.1 pairwise Bhattacharyya separation and the ML union-bound argument of its Theorem 2);
the target files above in code spans only (they are not on this branch, `origin/optimal-noisy` at `ec1642b0`, so they are deliberately not markdown-linked).

Companion finite verifier:
[`verify_506_full_read_bl_mi_truescale_audit.py`](verify_506_full_read_bl_mi_truescale_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point anywhere). Recorded output is in Section 8.

Labels: **proved** (argument here, modulo clearly named imported inputs), **conditional** (hypothesis stated in the same sentence), **imported** (proved in a named note at its stated scope), **verified finite** (exact bounded computation, evidence only unless it is the whole content of a realisable witness), **open**, **counterexample** (exact parameters refuting a stated claim).

## 0. Verdict summary

| Item | Claim audited | Verdict |
|---|---|---|
| (ii) | Exact `Psi_2` thresholds; MI-9 exponent never binds; letter ratio `<= 16`; Theorem A | **FAIL as stated.** `n_thr`, exponent, letter variance/ratio, and Theorem A(ii) rejection are correct. Theorem A(i) acceptance with `N_acc = min(n_thr_min, n_letter_acc)` is **false** (exact counterexample, Section 2.3). Repaired `N_acc^rep = min(n_thr_min/16, n_letter_acc)` restores a true Theorem A' (Section 2.4); then `N_rej = 16 * N_acc^rep` exactly. |
| (iii) | `N*_lo <= N* <= N*_hi` at `B = h_a` straddle both thresholds for all `a >= A1`, `u >= 3`; verdict = open adjacent-length inequality | **PASS with repair.** Both bounds are valid at `B = h_a` (Section 3.1). The straddle arithmetic against the *original* thresholds is correct, but after the `/16` repair `C_0^{(2)} N*_lo < N_acc^rep` fails at `(A1,3)` (exact ratio, Section 3.2). The repaired conclusion — bounds straddle `N_crit = N_rej/C_0^{(2)}`, so neither a true-scale obstruction nor a rescue is proved for `a >= A1` — survives. The upper bound must be scoped to `B = h_a` (Section 3.3). |
| (iv) | Rejection at the true scale for `a <= A_rej(u)` (`A_rej(3) = 67345087`) from `X5(2)` | **PASS.** Exact constants and algebra re-derived (Section 4); only the `N*` input is `X5(2)`. |
| (v) | Studentized colour-0 `Psi*` at `w* = AACCCCCAC` distinguishes the pair at the true scale, `O(nL)` | **PASS with repair.** Definition needs no `h`/`B`; variance bounds `[9/(1000L), 5/L]` under both truths are true; error `2^-u` at `n >= C_0^{(2)} N*` and `O(nL)` hold; general completeness/soundness is correctly labelled **open** (Sections 5-6). The Section 5.2 mean-part proof as written is incorrect (exact identity counterexample, Section 5.3); the spliced residue enumeration in verifier [G] repairs it (range `<= 11`/`<= 4`, hence the stated `13`/`6`). |
| Labels | Proved/conditional/open labelling, status line, shipped verifier outputs | **FAIL as shipped for the status line** (it asserts (ii) and the (iii) straddle as proved; ledger shorthand "acceptance iff" overstates a sufficient-condition dichotomy). **PASS on reproduction:** the shipped verifier's output is byte-identical to the target note's Section 7 (Section 7.2). Required status-line corrections are listed in Section 7. |

Supporting item (i), the family `S_a = Q^aP`, `g_a = Q^{a-1}P` itself (template, `Delta = 0`, 36 differing 9-mers, `W_block = 68/h`, `C_506` membership sketch): **PASS** at the level re-checked here (verifier [B]: template properties, lag cancellation for `s = 1..8`, marker occurrences, brute force at `a = 2,3` including distinct `(L-1)`-mers and `W_block`, plus the per-block attribution algebra in the target Section 2.2, which this audit re-read line by line). The separate audit of the MI note may scrutinise the membership argument further; nothing in items (ii)-(v) below depends on refuting it.

## 1. Notation and imports checked

As in the target: `M0 = 490`, `C_0 = 2^40`, `C_0^{(2)} = 5 * 2^40`, `Lambda_9 = 10^4`, `Lambda_1 = 256`, `u >= 3`, `u' = u + 2`, `lambda = 14/15`, `eps = 1/20`. `g_a = Q^{a-1}P` has `L = a M0`; `S_a = Q^aP` has `h = (a+1) M0`; `a >= 2`.

Two imported-scope points were checked against the source proofs, not only their statements:

- **(G1c proof-level import, target (I2).)** Theorem A(ii)'s MI route uses guard3's Theorem G1c *proof* at arbitrary `n` above the `Psi_9` gate with MI assumed, without the statement's extra hypothesis `n >= C_0 N*`. The guard3 proof (its Section 3.2, soundness paragraph) indeed uses only: below-gate rejection, the MI threshold (`tau_w <= gap_w/2`), and the MI Bernstein exponent at the differing coordinate. The `n >= C_0 N*` hypothesis there is used for the *unconditional* UM threshold part, which is not needed when the differing coordinate is a 9-mer satisfying MI-9. This import is therefore valid as the target's (I2) states, provided the `Psi_9` gate at exponent `u'` holds — which the `Psi_2` gate implies (Section 2.4). **PASS.**
- **`X5(2)` constant.** Composition3's main `X5(2)` statement leaves `c_B > 0` existential; the numeric value `1/52500` is the audited sample constant (composition3 audit; kernel-checked exact form `ln2/(684 v5)`, `v5 = 45472/855`, with `1/52500 <= ln2/(684 v5)`, reviewed PASS). All explicit constants below (`A1`, `A_rej`, straddle coefficients) legitimately use `1/52500`. **PASS**, with the citation chain as just stated (the target's bare "composition3 Section 4" pointer is thin but the audited numeric statement exists).

## 2. Item (ii): exact thresholds and Theorem A — FAIL as stated

### 2.1 MI-9 threshold and exponent — PASS

For a differing `w` (`36` patterns, `q_w in [2,5]`, `delta_w = +-1`, verifier [B]): `F_w = (a q_w + delta_w)/(a M0)`, `gap_w = 1/(M0 a (a+1))`. The algebra
`Lambda_9 (F_w + 1/L)(u' + B_w)/n <= gap_w^2/4  <=>  n >= 40000 (a q_w + delta_w + 1) M0 a (a+1)^2 (u' + B_w)`
is exact (verifier [C] spot-checks the Fraction identity). `B_w(a) = ceil(log2(2aM0/(a q_w + delta_w)))`: the ratio `980/(q_w + delta_w/a)` is monotone in `a`, both endpoints (`a = 2` and the limit) lie in `(128, 1024]` for every occurring pair, so `B_w in [8,10]` for all `a >= 2`; for `a >= 12` the `a = 12` and limit endpoints lie in one dyadic interval, so `B_w` is constant there (verifier [C]). For `w*` (`q = 2`, `delta = +1`) the ratio lies in `(256,512]` (endpoints `392`, `490`), so `B_{w*} = 9` for all `a >= 2`.

Exponent part: with `D_w = 400(f_w + 1/L) + (17/15)(gap_w/2)` and `ln2 < 1`, MI-9's exponent condition is implied by `n >= n_exp1 := (u'+1) D_w/(gap_w/2)^2`, and
`n_exp1/n_thr = (u'+1) D_w / (Lambda_9 (F_w+1/L)(u'+B_w)) <= [400*(13/12) + 17/360]/10^4 <= 1/20`,
using `gap_w/(F_w+1/L) = 1/((a+1)(a q_w+delta_w+1)) <= 1/12` (denominator `>= 3 * 2a >= 12` for `a >= 2`), `f_w + 1/L <= (F_w+1/L)(1 + 1/12)`, `(u'+1)/(u'+B_w) <= 1`, and `400*13/12 + 17/360 = 156017/360 <= 500 = 10^4/20` (verifier [C]). Hence **MI-9(`w`) holds iff `n >= n_thr(w)`**: the exponent part never binds. **PASS.**

### 2.2 Letter component — PASS (ratio is exactly 16)

`E_{S_a}[Z] = 29L/300 + gap_L(a)`, `gap_L(a) = lambda^2 * 68/h = 13328/(225h)` (target Sections 2.2/3.2; `W_block = 68/h` re-verified in [B]). The family variance bound `Var_{S_a}(Z) <= L^2/100 + 236L` re-derives correctly from the imported guard4 ingredients: `Var(||H||^2|W) <= L/5 + L^2/100`; `E[4Var(M.H|W)] <= (116L/300) gap_L(a) <= L/50` for `a >= 2` (`gap_L` decreasing, maximum at `a = 2`); `|4Cov| <= (532/1125) lambda * 490 L <= 217L` using `sum_a count_a |dev_a| = L|dev_A| <= 490L` (missing-block form `dev_A(W) = nA_Q - count_A(B) in [-M0, M0]`, Section 2.2 of the target — checked here); `Var(E[Z|W]) <= (lambda^2 * 2 * 490^2) gap_L(2) <= 17640 <= 18L` for `L >= 980` (verifier [D]). Sum of the `L`-coefficients: `1/5 + 1/50 + 217 + 18 = 235.22 <= 236`.

Acceptance (`a >= 4`): `V(a) = 1/100 + 236/L <= V(4) <= 147/992 <= 49u/(32G)` for all `u >= 3` (last step is the linear inequality `20384u >= 61152`), so Chebyshev per group plus two-sided median failure `<= 2exp(-G/8) <= 2^{-(u+1)}` gives component acceptance `>= 1 - 2^{-(u+1)}` whenever `tau_L >= 2 gap_L`, i.e. `n <= n_letter_acc := 49L^2u/(4 gap_L^2)` (and `n >= 2G`, implied by the gate). Rejection: `n >= n_letter_rej := max(32GL^2V/gap_L^2, 196L^2u/gap_L^2)` gives `gap_L >= 2 tau_L` and per-group probability `<= 1/4`, median failure `<= 2^{-(u+2)}`. Moreover the maximum is always the second term: `32GV/(196u) <= 32*(13/50)*(31/3)/196 < 1` using `V(a) <= 13/50` (`a >= 2`) and `G/u = 6 + 13/u <= 31/3` (`u >= 3`). Hence **`n_letter_rej = 16 * n_letter_acc` exactly** (the target's `<= 16` is correct but not sharp). **PASS.**

### 2.3 Theorem A(i) as stated is false — exact counterexample

Target Theorem A(i): for `a >= 4`, `n >=` gate, if `n <= N_acc := min(n_thr_min(a,u'), n_letter_acc(a,u))` then `Pr[Psi_2 accepts g_a under S_a] >= 1 - 2^-u`.

The proof in target Section 3.3 asserts that `n <= n_thr_min` gives `gap_w <= tau_w/2` for every differing `w`. This is an algebra slip: `n <= n_thr(w)` is equivalent to `tau_w >= gap_w/2`, i.e. `gap_w <= 2 tau_w`, **not** `gap_w <= tau_w/2`. LIN9 acceptance needs deviation `>= tau_w - gap_w >= tau_w/2`, which requires `gap_w <= tau_w/2`, i.e. `tau_w >= 2 gap_w`, i.e. `n <= n_thr(w)/16`.

**Counterexample (exact, verifier [C]).** Take `a = A1 = 502843320`, `u = 3`, `u' = 5`, `n = n_thr(w*)`. Verifier [C] checks exactly:

- `w*` minimises `n_thr` at these parameters: `n_thr(w*) = n_thr_min(A1,5)`;
- `n >=` Psi_2 gate `10^7 L(u + ceil(log2 L) + 1)` at `L = A1 * 490`;
- `n <= n_letter_acc(A1,3)` (exact Fraction comparison), hence `n <= N_acc` as defined in the target;
- `Pr[Psi_2 accepts] <= Pr[|fhat_{w*} - F_{w*}| <= tau_{w*}] <= Pr[fhat_{w*} - f_{w*} <= -tau_{w*}] <= Var(T_{w*})/(n tau_{w*}^2) <= 13/8400 < 7/8 = 1 - 2^-3`,

where the last steps use `mean = F_{w*} + gap_{w*}`, `tau_{w*} = gap_{w*}/2` at `n = n_thr(w*)`, Chebyshev, and guard3 Lemma 3.1(2) `Var(T_w) <= 200(f_w + 1/L)` with `f_w + 1/L <= (13/12)(F_w + 1/L)` and `u' + B_{w*} = 14`: `200*(13/12)/(10^4 * 14) = 13/8400`. Theorem A(i) claims acceptance probability `>= 7/8` at this `n`; the true probability is `<= 13/8400 ≈ 0.0016`. **Theorem A(i) as stated is false.** (Intuition: at `n = n_thr` the population mean is `2 tau_w` from the candidate centre, many standard deviations away, so `Psi_9` rejects with probability near 1 — the opposite of the claimed acceptance.)

Theorem A(ii) (rejection) is **not** affected: if `n >= N_rej = min(n_thr_min, n_letter_rej)`, then either the minimum is `n_thr_min`, MI-9 holds at the minimising pattern (Section 2.1), and guard3's Bernstein argument (Section 1 import check) gives `Psi_9` acceptance `<= 2^{-(u+2)}`; or the minimum is `n_letter_rej`, and Section 2.2 gives letter rejection `>= 1 - 2^{-(u+2)}`. Both give `Psi_2` acceptance `<= 2^-u`. **PASS for (ii).**

### 2.4 Repaired Theorem A' — PASS

Replace `N_acc` by `N_acc^rep(a,u) := min(n_thr_min(a,u+2)/16, n_letter_acc(a,u))`. Then `N_rej = 16 * N_acc^rep` exactly (Section 2.2: `n_letter_rej = 16 n_letter_acc`, and `min(x,16y) = 16 min(x/16, y)`). For `a >= 4`, `u >= 3`, `n >=` Psi_2 gate (which implies the `Psi_9` gate at `u'` and the lag/UM bounds below):

- UM: means equal (order-1 equality), `sigma_a^2 <= 19/(400L) + 34/(hL^2) <= 1/(20L)`, `tau_1 <= 3/(40L)` above the gate, Bernstein exponent `>= (5120/3) u'`; failure `<= 8 * 2^{-1706u'}` (verifier [E]).
- LIN9 (acceptance): for differing `w`, `n <= n_thr(w)/16` gives `tau_w >= 2 gap_w`, deviation needed `>= tau_w/2`; exponent `>= Lambda_9(u'+B_w)/[1600*(13/12) + 4*(121/1000)] >= 5(u'+B_w)` using `tau_w/(F_w+1/L) <= 121/1000` (from the gate and `(u'+B_w)/(u'+lnL) <= 29/20`, via `1/ln2 < 100/69 < 29/20`; verifier [E]); union over `supp_9(g_a)` with `sum F_w = 1` gives failure `<= 2^{-5u'-3}` (the target prints `-4`; the correct exponent from its own display is `-3`, still `<< 2^{-(u+3)}` — a harmless slip, not load-bearing).
- Letter: Section 2.2, failure `<= 2^{-(u+1)}`.
- Lag: population gaps zero, imported guard4 Section 3 machinery above the gate, failure `<= 2^{-(u+2)}`.

Total acceptance failure `<= 2^{-(u+1)} + 2^{-(u+2)} + 2^{-(u+3)} + 2^{-(u+3)} = 2^-u` (UM and LIN9 are in fact `<< 2^{-(u+3)}`). So repaired Theorem A'(i) holds, and A'(ii) is the target's (correct) A(ii). **Item (ii) verdict: FAIL as stated; the repaired statement above is proved modulo the same imports.** The target's gate-at-true-scale lemma (`C_0^{(2)} N*_lo >=` gate2 for `a >= 2`) was also re-derived independently (verifier [D]: `ceil(log2 L) <= L`, `u+L+1 <= u(L+4)/3`, crude ratio `>= 15*2^40*490*3/(525*10^9) > 1`): **PASS**.

## 3. Item (iii): two-sided `N*` bounds and the straddle — PASS with repair

### 3.1 The bounds themselves — PASS at `B = h_a`

Lower: `N*_lo(a,u) := h_a^4 u/(52500 L_a) <= N*(h_a, L_a, 2^-u)` is `X5(2)` at `B = h_a > L_a` (Section 1 import check). Upper: at `B = h_a < 2L_a`, ML over `{T in C_506 : |T| <= B}` errs only if a non-rotation rival wins; Lemma 2.1 gives `D(q_{S_a}, q_T) >= (98/225) unit^2` with `unit = gcd(h_a,|T|)/(h_a|T|) >= 1/B^2`; at most `sum_{h'<=B} 4^{h'} <= 4^{B+1}` rivals; pairwise winning probability `<= exp(-nD)`; union bound gives error `<= 2^-u` for `n >= (225B^4/98)((B+1)ln4 + u ln2)`, hence with `ln2 < 7/10`,
`N*(h_a,L_a,2^-u) <= N*_hi := ceil(225 B^4 (7(B+1)/5 + 7u/10)/98)` at `B = h_a`.
Every step re-checked; Lemma 2.1's scope (`S,T in C_506`, lengths `<= 2L`, non-rotations) covers all rivals at `B = h_a`. **PASS.**

### 3.2 Straddle arithmetic, before and after the `/16` repair

Against the target's original `N_acc`, the lower-straddle inequalities are arithmetically correct: `n_thr_min/(C_0^{(2)}N*_lo) >= Coeff * [a^3/(a+1)^2] * [(u+10)/u]` with `Coeff*(A1-2) > 1` exact (value `1.6000...`), `a^3/(a+1)^2 >= a-2`, and `n_letter_acc/(C_0^{(2)}N*_lo) = C_ltr * a^3/(a+1)^2` with `C_ltr*(A1-2) > 1` (verifier [F]). The upper straddle `C_0^{(2)}N*_hi > N_rej` for `a >= A1` is also correct, uniformly: ratio `>= Cup/7 > 1` with `Cup = 5*2^40*225*7*M0^3/(98*10*40000)`, `(u+12)` cancelling (verifier [F]).

But `N_acc` was the wrong acceptance threshold (Section 2.3). Against the repaired `N_acc^rep = min(n_thr_min/16, n_letter_acc)`:

- `C_0^{(2)} N*_lo < N_acc^rep` **fails at `(a,u) = (A1,3)`**: exact verifier [F] gives `C_0^{(2)}N*_lo / (n_thr_min/16) = 539923904676757504/251964489465703125 ≈ 2.14 > 1`. (For large `a` it holds eventually, since `n_thr_min/(C_0^{(2)}N*_lo)` grows linearly in `a`.)
- `C_0^{(2)} N*_lo < N_rej` for all `a >= A1`, `u >= 3` still holds: `N*_lo` is below both `n_thr_min` (coefficient check above) and `n_letter_acc < n_letter_rej = 16 n_letter_acc`, hence below their minimum `N_rej`.
- `C_0^{(2)} N*_hi > N_rej` unchanged.

So the correct repaired statement is: **the proved bounds straddle `N_crit(a,u) := N_rej(a,u)/C_0^{(2)}`** (`C_0^{(2)}N*_lo < N_rej < C_0^{(2)}N*_hi`) for all `a >= A1`, `u >= 3`, at `B = h_a`; they straddle the full factor-16 window `[N_acc^rep/C_0^{(2)}, N_crit]` only for sufficiently large `a` (depending on `u`). Consequently the target's headline conclusion survives in repaired form: **for `a >= A1` at `B = h_a`, neither a true-scale obstruction (which would need `C_0^{(2)}N*_lo >= N_rej`) nor a rescue (which would need `C_0^{(2)}N*_hi <= N_acc^rep`) is proved**; by Theorem A' the verdict is rejection if `N*(L+M0,L,2^-u) >= N_crit`, acceptance (guaranteed) if `N* <= N_acc^rep/C_0^{(2)}` (a case that does not occur at `(A1,3)` since `N*_lo` already exceeds it), and undecided by these lemmas inside the window. The adjacent-length question is correctly identified; it is the `X5(5)` direction at fixed gap `M0`, **open**, and no `X5(5)`/`(US)` assumption is used anywhere. The Section 6.1 conditional ("`N* <= K h^4u/L` for fixed `K` would give acceptance for large `a`") also survives the repair, because `N_acc^rep/(C_0^{(2)}N*_lo) -> infinity` linearly in `a` on both branches (with `Coeff/16` on the LIN9 branch); only the required `a(K,u)` grows.

### 3.3 Scope correction for the upper bound

Target Section 4.1 displays `N*_lo(a,u) <= N*(B,L_a,2^-u) <= N*_hi(h_a,u)` for `B >= h_a`. The right-hand inequality is **not** proved for `B > h_a`: `N*` is nondecreasing in `B`, so an upper bound at `B = h_a` does not upper-bound larger `B` (and Lemma 2.1 as imported requires lengths `<= 2L`). The repair is one line: the two-sided bound is at `B = h_a`; for `B > h_a` only the lower bound transfers (`N*(B) >= N*(h_a) >= N*_lo`), and the derivation gives `N*(B) <= N*_hi(B,u)` only where Lemma 2.1's scope applies. This does not affect the `B = h_a` straddle or the "neither proved" conclusion (for `B > h_a`, `C_0^{(2)}N*_hi(B) > N_rej` still holds a fortiori where the formula applies, and the lower bound still does not reach `N_rej`). **Item (iii) verdict: PASS with repair** (restated straddle against `N_crit`; `B = h_a` scope on the upper bound).

## 4. Item (iv): rejection for `a <= A_rej(u)` — PASS

With `w*` (`B_{w*} = 9` for all `a >= 2`, Section 2.1):
`C_0^{(2)}N*_lo / n_thr(w*) = C_rej * (a+1)/a^2 * u/(u+11)`, `C_rej = 5*2^40*M0^2/(52500*80000)` — exact identity (verifier [F] checks it as a Fraction equality at sample parameters and the values `A_rej(3) = 67345087`, `A_rej(5) = 98211585`, `A_rej(10) = 149655749`, `A_rej(100) = 283132498` by exact integer division). Since `(a+1)/a^2 >= 1/a`, `a <= A_rej(u) := floor(C_rej u/(u+11))` implies the ratio is `>= 1`, i.e. `C_0^{(2)}N*_lo >= n_thr(w*) >= N_rej`. At the true scale `n2 = C_0^{(2)}N*(B,L,2^-u)` with `B >= h_a`, monotonicity in `B` plus `X5(2)` at `B = h_a` gives `n2 >= C_0^{(2)}N*_lo >=` gate (Section 2.4), and Theorem A(ii) (correct side, Section 2.3) gives rejection with probability `>= 1 - 2^-u`. Uniformity in `u >= 3` is the displayed algebra (`(a+1)/a^2 >= 1/a` and `a <= C_rej u/(u+11)`); `A_rej(u) < C_rej < A1` for all `u`, so the range is disjoint from `a >= A1`. Minor scope note: Theorem A is stated for `a >= 4`; the rejection proof extends verbatim to `a = 2,3` (MI exponent needs only `a >= 2`; letter rejection needs no `a >= 4`; gate needs `a >= 2`), so `(iv)` as stated for the family `a >= 2` is correct. "From `X5(2)` alone" correctly describes the `N*` input; the MI/letter/gate machinery modulo imports is still used, as the target's Section 1.2 states. **PASS.**

## 5. Item (v): the statistic `Psi*` — PASS with repair (proof repair in Section 5.2 of the target)

### 5.1 Well-defined without `h` or `B`; cost `O(nL)` — PASS

`Psi*` (target Section 5.1) rejects `g` iff the `Psi_2` gate fails at `n` (computed from `L, u` only; for `n <= 1` reject, which also resolves the `n-1` denominator) or `|Tbar - F_{w*}(g)| > sqrt(2 Vhat kappa/n) + 7kappa/(n-1)` with `kappa = 5(u+12)`. Inputs used: the reads (hence `L`), the candidate `g` (hence `F_{w*}(g) = c_9(w*;g)/L` by an `O(L)` cyclic scan), `w*` fixed, `u` from the target error. **No `h`, no `B`, no `a` is needed.** Cost: per read, colour-0 windows are disjoint, so at most `L` scaled multiplications (products bounded by `59^9`; sums over `<= L` terms) — `O(nL)`; aggregates `O(n)`; candidate scan `O(L) <= O(nL)` for `n >= 1`; gate `O(log L)`; the square-root comparison is exact rational squaring. This is under the same word-size conventions the target invokes from `Psi_9` Lemma 2.2 (imported). There is no `4^9` tensor sweep for a single pattern. **PASS.**

### 5.2 Conditional variance — PASS

Summands at `x in c0` involve disjoint clean windows, hence are independent given `W`, with `E[Z_x|W] = 1[window_x = w*]`. `E[Z_x^2|W] = prod_j e(clean_j, w*_j)`, `e = 3307/3136` (match) or `59/3136` (mismatch) — recomputed exactly in verifier [A]. Averaging over uniform `W` and subtracting `f_{w*}`:
`(1539/3136) f_{w*} <= E_W Var(Z_x|W) <= (17/10) f_{w*} + 3/50`
(the target's upper display omits the `-f` subtraction in one line; the bound used afterwards, `(17/10)(1/190) + 3/50 <= 7/100`, is valid regardless). With `f_{w*} >= 1/490` and `f_{w*} <= 1/196 <= 1/190` under both truths (`S_a`: `(2a+3)/(490(a+1))`; `g_a`: `(2a+1)/(490a)`; linear equivalences in `a >= 2` checked in [G]) and `m0 = ceil((L-8)/9) <= L/9`, `m0 >= (L-8)/9`:
`9/(1000L) <= E Var(T^(0)|W) <= (1/m0)(7/100) <= 64/(100L)` for `L >= 980` (lower: `(1/490)(1539/3136)*9 = 13851/1536640 >= 9/1000`; upper: `63L <= 64(L-8)` iff `L >= 512`). **PASS.**

### 5.3 Mean-part variance: target proof incorrect as written; statement true after splice repair — PASS with repair

The target claims `N_{c0}(W)` has range `<= 13` under `S_a` (`<= 6` under `g_a`) via `N_{c0}(W) = total_{r mod 9} - (excluded count)`, where `total_phi` counts `w*` occurrences in the canonical period `[0,h)` with `s % 9 = phi`. **This identity is false as stated**, because colour-0 starts `r + 9k` wrap modulo `h`: a wrapped start `s = r + 9k - h` has residue `phi - h (mod 9)`, not `phi`. The correct full-period count is the *spliced* count `T(r)` over the unwrapped interval `[r, r+h)`, and `N_{c0} = T(r) - E(r)` with `E` the excluded-arc count. Exact counterexample to the printed identity: `S_2`, `r = 125` (`phi = 8`): `N_{c0} = 1`, canonical `total_8 = 1`, spliced `E = 1`, so canonical-minus-excluded gives `0 != 1` (verifier [B] occurrence computation; same phenomenon at `a = 3,4,5`, both truths).

Repair (verifier [G], proved there for all `a`): split occurrences by block (`490b + o`, `o in O^Q = {122,208}` or `O^P = {18,122,208}`) and by the spliced residue condition (`s >= r`: `4b + o = r (mod 9)`; `s < r`: `4b + o + h = r (mod 9)`). Each block segment is an interval of consecutive `b`'s; its count in a residue class is `floor(N/9)` plus an explicit `0/1` extra depending only on `N mod 9` and residues (brute-validated in [G]). Hence `T(r) - 2a/9` (`S_a`) resp. `T(r) - 2(a-1)/9` (`g_a`) depends only on `(a mod 9, block-of-r mod 9, R mod 9, R-region)`. Enumerating that finite superset (all residues and all `R`-regions determined by the offsets) gives **spliced-`T` range `<= 3` under both truths for every `a`** (stronger than the target's canonical `<= 5`), and the fluctuation formulas are validated against brute-force `T(r)` for `a = 2..12`, all `r`, in [G]. The excluded counts are as the target argues: under `S_a` the length-`498` arc meets at most 3 consecutive blocks, at most one of them `P`, so `E_S <= 7 <= 8` (range `<= 8`); under `g_a` the length-`8` excluded arc contains at most one step-9 position, `E_g <= 1`. Therefore `N_{c0}` range `<= 3 + 8 = 11 <= 13` (`S_a`) and `<= 3 + 1 = 4 <= 6` (`g_a`), for all `a`. Popoviciu then gives `Var(E[T^(0)|W]) <= (13/2)^2/m0^2 <= 4/L` (`S_a`, `L >= 980`; base case `169*81*980 <= 16*972^2`, `(L-8)^2/L` increasing) and `<= 9/m0^2 <= 1/L` (`g_a`). Total: **`9/(1000L) <= Var(T^(0)) <= 64/(100L) + 4/L <= 5/L` under both truths, all `a >= 2`** — the stated variance bounds are correct; only the target's counting proof needed the splice repair. Exact finite values at `a = 2,3` (both truths, verifier [B]) lie inside, as evidence. **PASS with repair.**

### 5.4 Distinguishing at the true scale — PASS

At `n >= C_0^{(2)}N*(B,L,2^-u)` (`B >= h_a`), `n >= C_0^{(2)}N*_lo` (Section 3.1) and the gate passes (Section 2.4). Rejection under `S_a` and acceptance under `g_a` follow by the target's Bernstein arguments, whose constants this audit re-derived cleanly (verifier [G] conditions R1, R2, R3, A1, A2, A3): centred bound `|T^(0) - mu| <= 3` (in fact `<= 17/10 + 1`), `Var((T^(0)-mu)^2) <= 9 Var(T^(0))`, rejection exponents `>= nVar/24 >= kappa + u + 2` and `>= nL gap^2/44 >= kappa` with `gap = 1/(490a(a+1))`, threshold `<= gap/4` on the intersection via `n >= 1280 kappa/(L gap^2)` and `n >= 56 kappa/gap + 1`; acceptance via lower-tail `>= nVar/84`, `t = sqrt(Var kappa/(2n))` with `t/Var <= 1/1000`, `Vhat >= Var/4`. All needed inequalities hold with the exact crude-constant checks in [G] (the shipped verifier's [G] reductions reach the same conclusions but through several `or`-disjunction asserts noted in Section 7.2; the repaired checks above supersede them). Failure allocations sum to `<= 2^-u` in both directions. **PASS.**

### 5.5 Labelling of general completeness/soundness — PASS

The target is careful here: Section 5.1 scopes `Psi*` to this candidate/pair, Section 5.3 states "**Not claimed:** completeness of `Psi*` (or of its all-pattern studentized extension) for arbitrary truths/candidates", labels the Maurer-Pontil route conditional on an external theorem not imported from the repo, and Section 8 repeats that general completeness/soundness is open. This audit endorses that labelling exactly: Theorem P is proved only for the pair `(S_a, g_a)` in both directions, using the two-sided family-specific variance bounds of Section 5.3 above. No general guard completeness is proved or should be inferred.

## 6. What survives, after repairs

- `Psi_2` on this family: rejection is proved at the true scale iff `n2 >= N_rej` (sufficient, via MI-9 at the minimising pattern or the letter route); acceptance is proved iff `n2 <= N_acc^rep = N_rej/16` (sufficient). For `a <= A_rej(u)` rejection is unconditional via `X5(2)` (item (iv)). For `a >= A1` at `B = h_a` the proved `N*` bounds straddle `N_crit`: the verdict there is exactly the open adjacent-length inequality `N*(L+M0, L, 2^-u)` vs `N_crit(a,u)` (within the exact factor-16 window), with neither obstruction nor rescue proved. For `A_rej(u) < a < A1` neither side is proved either (`C_0^{(2)}N*_hi > N_rej` there by the same Cup factor, and `C_0^{(2)}N*_lo < N_rej` is not known in that range from [F]'s coefficients — the target's Section 0 sentence for this interval should be reworded accordingly, see Section 7).
- `Psi*`: distinguishes `(S_a, g_a)` at the true scale in both directions in `O(nL)` word-RAM, needing neither `h` nor `B` (Theorem P, repaired proof). General studentized-guard completeness/soundness remains open.
- `(GUARD)` for `L < h < 2L`, `X10'`: **OPEN**, unchanged. No tag upgrade is endorsed.

## 7. Labels, status line, shipped verifier

### 7.1 Status line and ledger — FAIL as shipped (corrections required)

The target status line asserts (ii) including the `N_acc` acceptance statement and (iii) the straddle of "the thresholds" as proved. Per Sections 2-3 above, the status line must be corrected to: (ii) Theorem A with `N_acc^rep = min(n_thr_min/16, n_letter_acc)` (and `N_rej = 16 N_acc^rep`); (iii) bounds straddling `N_crit` at `B = h_a` (upper bound scoped to `B = h_a`), with `lo < N_acc^rep` asserted only for sufficiently large `a`, not all `a >= A1`. The target ledger's "acceptance iff `n2 <= N_acc`" shorthand also overstates a sufficient-condition/window dichotomy and should be aligned with its own Section 6.1 wording. The proved/conditional/open distinctions elsewhere (conditional `K` consequence in Section 6.1, open `Psi*` generality, open `(GUARD)`/`X10'`, no `X5(5)` assumption) are correct and are endorsed.

### 7.2 Shipped verifier outputs — PASS on reproduction, with sloppy asserts noted

The shipped verifier at `06a341e6` was run independently: exit code 0 in about 4 seconds, and its stdout is **byte-identical** to the recorded output in the target's Section 7 (3089 bytes, exact diff empty). However, reproduction is not proof of the sloppy lines: [A] has a conditional-expression assert that is true under either branch; [C] has `assert ... or True` for the `A_rej` crossing spot-check (the crossing is in fact proved by the ratio algebra in Section 4 above, not by that line); [E] quotes the LIN9 union exponent as `2^{-5u'-4}` where the display gives `2^{-5u'-3}` (harmless, Section 2.4); [G] has `or`-disjunction asserts in (v)/(vii) whose second disjuncts are the true ones. This audit's verifier [C]-[G] rechecks all of these points cleanly, including the two genuine failures (Sections 2.3, 3.2, 5.3).

### 7.3 Merge check

`origin/research/506-s49-truescale-20261212` (`4e0f9400`) merges cleanly into the newest `origin/optimal-noisy` at audit time (`ec1642b0`): `git merge-tree --write-tree origin/optimal-noisy origin/research/506-s49-truescale-20261212` exits 0 (tree `034247b3aa399672bb86e8e1b5c20aa7bee39c88`; merge base `69d374ad`). The target branch adds only the two new files (`full-read-bl-mi-506.md` via its base, `full-read-bl-mi-truescale-506.md`, and the two verifiers), none present on `origin/optimal-noisy`. Cleanliness is not endorsement: merge should wait for the Section 7.1/2.4/3.3/5.3 textual repairs (or an erratum commit on the target branch) and the separate MI audit.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_mi_truescale_audit.py` (standard library and `fractions` only; exact arithmetic; runs in about 13 s). Recorded output 2026-12-12:

```
[ok] [A] KM=I; E[M^2]=3307/3136 (match), 59/3136 (mismatch); (3307/3136)^9<17/10, >=1+1539/3136; mismatch product<=3/50 (exact)
[ok] [A] 69/100 < ln2 < 7/10 (exact atanh series, geometric tail); e>8/3>2
[ok] [B] template: sites 20 (A->C), 37 (C->A), spacing>=17/>=9; mixed/swapped neighbours; lag variations cancel for s=1..8 (exact)
[ok] [B] marker K=Q[54:78] occurs in QQ, QPQ exactly at aligned starts (exact)
[ok] [B] per-block 9-mer data: 36 differing patterns, q in [2,5], pairs as in note; w*=AACCCCCAC (q,delta)=(2,+1), O^Q=[122,208], O^P=[18,122,208] (exact)
    EXACT a=2 truth=S_a: Nc0 range [0,2], Var(T0)*L=1137600057440136954983634182866727/15275097069251613234019461507317760
    EXACT a=2 truth=g_a: Nc0 range [0,2], Var(T0)*L=239733307197764334690227550998075/3055019413850322646803892301463552
[ok] [B] a=2: Delta=0 all s,a,b; order-1 equal; 9-mer formulas; distinct (L-1)-mers; marker/P uniqueness; W_block=68/h; exact Var(T^(0)) in [9/(1000L),5/L] (exact)
    EXACT a=3 truth=S_a: Nc0 range [0,3], Var(T0)*L=20211107356903601750823637005417069/278356690008879363521716785176903680
    EXACT a=3 truth=g_a: Nc0 range [0,3], Var(T0)*L=62750764222917608062699781200555847/835070070026638090565150355530711040
[ok] [B] a=3: Delta=0 all s,a,b; order-1 equal; 9-mer formulas; distinct (L-1)-mers; marker/P uniqueness; W_block=68/h; exact Var(T^(0)) in [9/(1000L),5/L] (exact)
[ok] [B] a=2..12: Nc0 ranges within 13 (S_a) / 6 (g_a), spliced-T ranges <=5, excluded counts E_S<=8, E_g<=1 (exact, evidence; proof in [G])
[ok] [C] B_w(a) in [8,10] (a>=2), constant for a>=12; B_{w*}=9 throughout (exact)
[ok] [C] MI-9 exponent: n_exp1 <= n_thr/20 (factor (13/12) and 17/360 exact)
[ok] [C] n_thr(w)=40000(aq+d+1)M0 a(a+1)^2(u'+B_w) identity (exact spot checks)
[ok] [C] certified scale: a>=A1 => MI-9 threshold ratio>1 at n0, uniform u>=3 (exact)
    COUNTEREXAMPLE (exact): a=A1, u=3, n=n_thr(w*)=n_thr_min<=N_acc_orig, n>=gate2, but Pr[Psi_2 accepts] <= 13/8400 < 7/8 = 1-2^-3. Hence Theorem A(i) as stated (with N_acc=n_thr (no /16)) is FALSE; LIN9 acceptance needs tau>=2*gap, i.e. n_thr/16.
[ok] [C] exact counterexample to Theorem A(i) as stated (see printed bound)
[ok] [D] Var(Z) <= L^2/100+236L: cov<=217L, E[4Var]<=L/50, Var(E[Z|W])<=18L (exact)
[ok] [D] V(2)<=13/50, V(4)<=147/992<=49u/(32G) (u>=3); median exponent; letter rej/acc = 16 exactly (exact)
[ok] [D] Psi_2 gate <= C02*Nlo(a,u) for a>=2, u>=3 (exact crude-constant check)
[ok] [E] UM sigma/exponent, LIN9 denom+tau/(F+1/L) bound, lag range/tau (exact)
[ok] [F] A_rej(u)=floor(Crej*u/(u+11)): u=3:67345087, 5:98211585, 10:149655749 (exact)
[ok] [F] C02*Nlo/n_thr(w*) = Crej*(a+1)/a^2*u/(u+11) >= 1 at a=A_rej(u) (exact)
[ok] [F] lower straddle vs ORIGINAL thresholds: Coeff*(A1-2)>1, Cltr*(A1-2)>1 (exact)
    EXACT (repaired thresholds): at (A1,3), C02*Nlo > n_thr_min/16 (ratio C02Nlo/(n_thr_min/16) = 539923904676757504/251964489465703125), yet C02*Nlo < Nrej. So 'lo < Nacc' is false after the /16 repair at A1.
[ok] [F] repaired-threshold check at (A1,3): C02*Nlo > Nacc_rep, C02*Nlo < Nrej (exact)
[ok] [F] upper straddle: C02*Nhi(B=h_a) > Nrej for a>=A1 (Cup/7>1 uniform; exact)
[ok] [G] conditional-variance constants and mean-part L=980 bases (exact)
[ok] [G] interval residue-count formula (brute-validated N<=40, exact)
[ok] [G] spliced-T range <= 3 for both truths, all a (residue enumeration superset, exact)
[ok] [G] spliced-T fluctuation formulas match brute T(r) for a=2..12, all r (exact)
[ok] [G] Psi* Bernstein/threshold conditions (R1,R2,R3,A1,A2,A3) at n>=C02*Nlo (exact)
OK: all truescale-audit checks passed (including the exact Theorem A(i) counterexample in [C])
```

The computations are evidence for the finite instances, except where a parametric formula is the whole content of a claim (interval residue-count formula and its finite residue enumeration [G]; threshold/coefficient identities [C][D][F] reduced to boundary cases by the stated monotone/linear factors; the exact counterexamples in [C][F], which are single explicit parameters). The all-parameter statements are the proofs in Sections 2-6 above.

## 9. Required repairs to the target note (erratum list)

1. Define `N_acc^rep = min(n_thr_min/16, n_letter_acc)` everywhere `N_acc` is used for acceptance (status line, Sections 0, 3.3, 4.2, 6.1, ledger); correct the Section 3.3 sentence to `tau_w >= 2 gap_w`; note `N_rej = 16 N_acc^rep` exactly.
2. Restate the straddle (Sections 0, 4.2, 6.1): bounds straddle `N_crit` for all `a >= A1`; `lo < N_acc^rep` only for large `a` (false at `(A1,3)`, ratio `≈2.14` the other way). Reword the `A_rej(u) < a < A1` sentence: neither side is proved there because `C_0^{(2)}N*_lo < N_rej` is not established by the [F] coefficients below `A1` and `C_0^{(2)}N*_hi > N_rej` (hence `> N_acc^rep`) — without asserting `lo < N_acc^rep`.
3. Scope the upper bound: displayed two-sided inequality at `B = h_a` only; for `B > h_a` state only the lower-bound transfer (and `N*_hi(B,u)` only within Lemma 2.1's scope).
4. Replace the Section 5.2 mean-part counting with the spliced unwrapped-interval argument (Section 5.3 above; ranges `<= 11`/`<= 4` suffice for the stated `13`/`6` and the `5/L` bound).
5. Fix the LIN9 union exponent display (`2^{-5u'-3}`), the ledger "iff" shorthand, and the shipped verifier's tautological asserts ([A] conditional, [C] `or True`, [G] `or`-disjunctions) or annotate them as non-load-bearing.
6. After repairs 1-5, the status line may claim: exact thresholds with repaired acceptance, `N*` bounds straddling `N_crit` at `B = h_a` (neither obstruction nor rescue for `a >= A1`), rejection for `a <= A_rej(u)`, and `Psi*` pair-distinguishing at the true scale — all modulo the named imports, with `(GUARD)`/general `Psi*` completeness open.

## Ledger

- **Question.** Independent audit of the true-scale note (`4e0f9400`/`06a341e6` on `research/506-s49-truescale-20261212`, based on the MI note at `3a508d92`): are (ii) exact `Psi_2` thresholds/Theorem A, (iii) the `N*_lo`/`N*_hi` straddle at `B = h_a`, (iv) rejection for `a <= A_rej(u)` from `X5(2)`, (v) the studentized colour-0 `Psi*` (well-definedness, two-sided variance, true-scale error, `O(nL)`, open generality), and the proved/conditional/open labelling including shipped-verifier reproduction, correct at exactly `eps = 1/20`?
- **Result.** (ii) **FAIL as stated** — Theorem A(i) acceptance with `N_acc = min(n_thr_min, letter_acc)` is refuted exactly at `(a,u,n) = (A1, 3, n_thr(w*))` (acceptance `<= 13/8400 < 7/8`); MI-9 exponent, `n_thr`, letter variance/ratio (`=16` exactly), Theorem A(ii), and the repaired `N_acc^rep = min(n_thr_min/16, letter_acc)` with `N_rej = 16 N_acc^rep` are correct. (iii) **PASS with repair** — bounds valid at `B = h_a`; after repair they straddle `N_crit` for all `a >= A1` (not both window endpoints at `A1`: `C_0^{(2)}N*_lo/(n_thr_min/16) ≈ 2.14` at `(A1,3)`), so neither obstruction nor rescue is proved and the verdict is the open adjacent-length inequality; upper bound scoped to `B = h_a`. (iv) **PASS** — `A_rej(3) = 67345087` exact, rejection from `X5(2)` via the (correct) rejection side. (v) **PASS with repair** — `Psi*` needs no `h`/`B`, is `O(nL)`, `Var(T^(0)) in [9/(1000L), 5/L]` under both truths (mean-part proof needs the spliced-interval repair; exact identity counterexample `S_2, r=125`), reaches `2^-u` at `n >= C_0^{(2)}N*` both directions for the pair, and general completeness/soundness is correctly labelled open. Labels: status line **FAIL as shipped** (repairs in Section 9); shipped verifier output reproduces byte-identically (3089 bytes). Target branch merges cleanly into `origin/optimal-noisy` at `ec1642b0` (`git merge-tree` exit 0). `(GUARD)`, `X10'`, milestone 2 remain OPEN.
- **Epistemic class.** Independent audit: exact counterexamples (proved refutations of stated claims), repaired proofs modulo named audited imports (I1)-(I7) at their stated scopes, finite exact computations as evidence except the parametric residue enumeration and single-parameter counterexamples noted in Section 8. No Lean, no milestone claim.
- **Assumptions.** Scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); exactly `eps = 1/20`; Definition P/V; audited `X5(1)`-`X5(4)` at `c_B = 1/52500`, guard3 `Psi_9`/MI/G1c (proof-level scope checked), guard4 `Psi_2` machinery, length-guard Lemma 2.1 + ML argument, each at stated scope. No `X5(5)`/`(US)` assumption anywhere.
- **Evidence.** This note Sections 1-7; `verify_506_full_read_bl_mi_truescale_audit.py` recorded in Section 8 (exact checks: channel/`E[Z^2]`/`ln2`; template and `a=2,3` brute force incl. exact `Var(T^(0))`; colour-0/spliced ranges `a=2..12`; `B_w`/exponent/`n_thr` identities; Theorem A(i) counterexample `13/8400`; letter/gate constants; `A_rej`/straddle coefficients incl. repaired-threshold ratio at `(A1,3)`; spliced-T enumeration `<=3` all `a`); shipped verifier rerun byte-identical to target Section 7; merge-tree clean.
- **Failed approaches.** Accepting the target's Section 5.2 canonical-`total_phi` identity (refuted at `S_2, r=125` by the wrap splice); accepting Theorem A(i) at `n = n_thr_min` (refuted by Chebyshev at `(A1,3)`); treating the shipped verifier's `or True`/`or`-disjunction asserts as evidence (replaced by clean checks); a crude spliced-range bound by per-offset segment counting gives only `<=17`, insufficient for `5/L` — the joint residue enumeration (range `<=3`) is needed.
- **Recommended next packet.** (i) Erratum/repair commit on `research/506-s49-truescale-20261212` implementing Section 9 items 1-5, then a short re-audit of the repaired statements only. (ii) Adjacent-length `N*` at `B = L + M0` against `N_crit(a,u)` (decides the `Psi_2` verdict for `a > A_rej(u)`). (iii) General completeness/soundness of a studentized colour-0 LIN9 guard (empirical Bernstein without external import, or variance lower bounds for arbitrary truths).
- **Branch and commit.** `research/506-s49-tsaudit-20261212`, based on `origin/optimal-noisy` at `ec1642b0`; verifier commit `28309638`, this note in the following commit on the same branch. Signed, pushed to origin via SSH (HTTPS credential unavailable in this environment). Not merged.
