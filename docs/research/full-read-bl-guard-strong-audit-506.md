# Independent audit of the strong whole-read length guard note: `Psi_U`, `(GUARD)` strong at `(2^29, 2^200)`, `X10'` reduction (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with repairs (R-1 to R-6); no FAIL and no exact counterexample to any load-bearing claim of the audited note.** **Superseded in part (2026-12-13):** Lemma CV of the audited note is **REFUTED** for the repository's contiguous-window read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (`S = A^13 C^14`, `L = 18`, `h = 27`: `Var(X_A) >= 6664/675 > 243/50`; the instance is in `C_506(18)`). Hence the `(UM)` and `(Q)` steps of Proposition CONC, the error bound of `Psi_U` and Theorem SG are **OPEN**; on `L < |S| < 2L` the `(L,2L)` part is restored for the modified test `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L (after its audit repairs R-1..R-8), while `h = 2L` and `h > 2L` remain open. This audit did not independently re-derive Lemma CV's variance input; it treated it as proved in the audited note. See [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md). The original verdict follows. The audited Theorem SG is a correct argument modulo its labelled audited imports: `Psi_U` is deterministic, length- and `B`-blind, worst-case `O(nL)`, complete at `C_G = 2^29`, and strongly sound at `C_0 = 2^200` (`2^205` for general `delta`), because a single candidate-independent good event covers every length-`L` word at once. The composition consequences at `C_0 <= 2^208`, the unchanged `U_aud'''` roster and `C = 2^4149` are consistent, and the `X10'` reduction is correct in its sufficient direction (the displayed "iff" is repaired in R-2). No Lean, no milestone-completion claim, no general lower bound. Exactly `eps = 1/20`; no other noise rate is considered. **Update 2026-12-13:** the `h >= 2L` half of the guard, open after the Lemma CV refutation recorded here, is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited PASS with repairs R-1..R-3 and verifier items V-1..V-2); with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` for the contiguous circular uniform-start read model, with `B >= |S|` in soundness. `X10'`'s decoder/slice half remains open.

Audited material: `docs/research/full-read-bl-guard-strong-506.md` (233 lines) and `docs/research/verify_506_full_read_bl_guard_strong.py` (184 lines) at `cdcef49d` on `origin/research/506-s50-gstrong-20261212`. Those files are not on this audit branch, so they are cited by branch and commit in plain text rather than by local link. Context read but not imported: the weak-form reconciliation at `34a2d8ef` on `origin/research/506-s50-guardrec-20261212` and its independent audit on `origin/research/506-s50-gcaudit-20261212`; the audited notes and audits on `origin/optimal-noisy` listed in Section 6.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion verifier:
[`verify_506_full_read_bl_guard_strong_audit.py`](verify_506_full_read_bl_guard_strong_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 10 s). It was written independently of the audited note's verifier and shares no code with it. Recorded output is in Section 7.

Labels: **PASS**, **PASS with repair**, **FAIL** are verdicts on the audited note's claims; **proved here** means re-derived in this note; **imported audited** means a named note with an independent audit at that scope; **verified finite** means exact bounded computation, evidence for the listed instances only; **open** is unchanged from the source notes.

## 0. Verdict table

| # | Packet item | Verdict |
|---|---|---|
| 1 | Uniformity: concentration simultaneous over all candidates with `O(L)` statistics; no hidden union over the median, the centring, lags or letters | **PASS** |
| 2 | Deterministic three-way split exhaustive for every primitive `S`, `|S| > L`, not a rotation of `g`, including `L <= 17`, `h >= 2L`, boundary cases | **PASS with repair R-1** |
| 3 | Completeness at `C_G = 2^29` for the true genome, including `(V)` at `u+2` and `Psi_{L-1}` at `u+34` | **PASS** |
| 4 | Every constant `2^29, 2^200, 2^205, 2^208`; what the composition absorbs; `U_aud'''` with `C = 2^4149`; the `X10'` reduction | **PASS with repairs R-2, R-3** |
| 5 | Length-blindness, `B`-blindness, worst-case `O(nL)` including the median and the all-lag boundary statistic | **PASS** |
| 6 | Every import inside its audited scope; status labels; finite checks evidence only; shipped verifier output reproduced | **PASS with repairs R-4, R-5, R-6** |

Overall: **PASS with repairs.** No repair changes a theorem, a constant, a class, or an open/proved label; R-1, R-2, R-3 are textual, R-4, R-5 are labelling, R-6 is a verifier line.

## 1. Uniformity (item 1) — PASS

**The event is candidate-independent.** Fix `L >= 18`, `u >= 3`, `S in C_506` with `L < h < 2L`, and `n >= 2^200 N*(B,L,2^-u)`. The audited note defines

- `E_BND = {for all s,a,b: |xibar_{s,a,b} - R_S(g0+s;b,a)| <= tau_B}`,
- `E_UM  = {for all a: |Xbar_a/L - (lambda p_a(S) + 1/60)| <= tau_UM}`,
- `E_Q'  = {Wlet(S) >= 1/(500 sqrt L)  =>  Qmed > 29L/300 + tau_Q}`,

and Proposition CONC gives `Pr[E_BND^c] <= 2^{-(u+2)}`, `Pr[E_UM^c] <= 2^{-(u+2)}` and `Pr[E_Q'^c] <= 2^{-(u+2)}`. **The `E_UM` and `E_Q'` bounds are now OPEN** (2026-12-13) for `h >= 2L`: their proofs use Lemma CV, which is refuted for the contiguous-window read model; only the `E_BND` bound survives. For `L < |S| < 2L` under `D <= L/4`, Lemma CV_cond and Theorem SG-2L of [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restore both bounds for `Psi_U'`. See [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md). Every quantity in these three definitions is a function of `S`, the reads and `(L,u)` only: `R_S`, `p_a(S)`, `Wlet(S) = lambda^2 W_block(S)` with `W_block(S) = sum_a Var_W(count_a(W))`, and the read statistics `xibar`, `Xbar`, `Qmed`. None contains `g`.

**The deterministic step is per candidate.** Let `g` be primitive with `|g| = L`. On `E = E_BND cap E_UM cap E_Q'`:

- if Lemma SPLIT gives the boundary case, `|Delta_{s,a,b}| >= 1/(50h) > 1/(100L)` while acceptance and `E_BND` give `|Delta| <= 2 tau_B < 1/(100L)` (the last inequality is verifier `[C]`, using `n >= 2^200 L^3 u/52500`, `ceil(log2(16L)) <= L` for `L >= 8`, and `(u+4+L)/(Lu) <= 1/2`);
- if it gives a letter-mean case, `gamma_a <= 2 tau_UM` while `gamma_a^2` is at least `49/(225L^4)` or `1/(2000L^3)`; both give `4 tau_UM^2/gamma_a^2 < 1` (verifier `[C]`);
- if it gives `Wlet(S) >= 1/(500 sqrt L)`, acceptance by `(Q)` is `Qmed <= 29L/300 + tau_Q`, contradicting `E_Q'`.

So on `E` no primitive `g` is accepted, and non-primitive `g` are rejected by step 1. Hence `{exists length-L g : Psi_U accepts g} subset E^c` and the probability is at most `3*2^{-(u+2)} <= 2^-u` (verifier `[C]`). This is a uniform bound, not a union over `g`.

**Attempt to defeat it.** The only places where `g` enters `Psi_U` are the targets `c_a(g)`, `p_a(g)` and `R_g(s;b,a)`, the primitivity pre-check, and guard2's `(V)` variance threshold `V_a(g)`. A family `{g_k}` cannot make `E` fail differently for different members: `E` does not depend on the family. The letter-variance median `(Q)` is centred at the *group mean* `Xbar_j`, not at `mu(g)`; the groups are a fixed consecutive partition; the letter set is all four letters; the boundary set is all `s = 1..L-1` and all letter pairs. Replacing any of these by a candidate-dependent choice (as `Psi_W`'s per-candidate letter median does with the centre `mu(g)`) would put `g` into the event, and then a union over the `O(L^3)` centre grid would be needed. Here it is not needed. The one candidate-dependent component, `(V)`, is used only in the `h >= 2L` case, where guard2's Proposition 3.2 is itself an already-audited strong candidate-union statement. I found no family that defeats the bound, and the argument above shows none can exist on `E`.

The concentration constants themselves are re-checked in verifier blocks `[C]` and `[G]`: the per-coordinate BND exponent, the UM exponent `(19200/41)(u+3) >= (u+5) ln 2`, `tau_Q < Wlet/4`, the Q-group Chebyshev ratio `<= 1/8`, the Q-correction Bernstein exponent `> ln 64`, and the exact median binomial tail `Pr[Bin(6u+25,1/4) >= (6u+26)/2] <= 2^{-(u+2)}` for `u = 3..30` (`[G]`; the note's `exp(-G/8)` route is also valid).

## 2. The deterministic three-way split (item 2) — PASS with repair R-1

**The split.** For `L >= 18`, `L < h < 2L`, `S` primitive and `g` primitive length-`L`:

- `(BND) Dmax(S,g) >= 1/(50h)`, or
- `(UM) some a has gamma_a^2 >= 49/(225 L^4)` or `gamma_a^2 >= 1/(2000 L^3)`, where `gamma_a = lambda |p_a(S)-p_a(g)|`, or
- `(Q) Wlet(S) >= 1/(500 sqrt L)`.

**Exhaustiveness re-derived.** If `Dmax < 1/(50h) < 1/(2h)` and `gamma_Let < 1/(250 sqrt L)` and `p(S) = p(g)`, then the pair contradicts the audited (I-TINY) theorem ([full-read-bl-e9word-506.md](full-read-bl-e9word-506.md), Theorem EMPTY-TINY-E2 and its Section 4.3 corollary for `e = 1`). Hence, under `gamma_Let < 1/(250 sqrt L)`, `p(S) != p(g)`; then some coordinate difference is a nonzero integer multiple of `1/(Lh)`, so `gamma_a >= lambda/(Lh) > lambda/(2L^2)` and `gamma_a^2 > 49/(225 L^4)`. If `gamma_Let >= 1/(250 sqrt L)`, then `gamma_Let = Wlet + Pdiff` gives either `Wlet >= gamma_Let/2 >= 1/(500 sqrt L)` or `Pdiff >= gamma_Let/2`; in the latter case `sum_a (p_a(S)-p_a(g))^2 >= 1/(500 lambda^2 L^2 sqrt L)`, so some letter has squared gap at least a quarter of that and `gamma_a^2 >= 1/(2000 L^2 sqrt L) >= 1/(2000 L^3)`. This is exhaustive at the boundaries because the cases use `>=` (at `Dmax = 1/(50h)` the boundary case holds; at `Wlet = 1/(500 sqrt L)` the Q case holds; at `gamma_a^2 = 49/(225L^4)` the UM case holds).

**Exact finite check (verified finite).** My verifier `[D]` enumerates every primitive pair on the binary alphabet at `L = 2..6`, `h = L+1..2L-1` (241428 pairs, independently reproducing the shipped verifier's count), and on the ternary alphabet at `L = 2..4` (232272 pairs). For every pair it checks in integer arithmetic: `(BND) or (UM) or (Q)`, or else that the residual is exactly `p(S) = p(g)`, `gamma_Let < 1/(250 sqrt L)` and `Dmax < 1/(50h)`; it also checks that `p(S) != p(g)` always implies the UM quantum. The residual is empty in both enumerations (`tiny_bad = 0`), which is the finite instance of (I-TINY). The all-parameter statement is the audited (I-TINY) theorem, not the enumeration.

**Boundary and scope cases.** `h = 2L` is not a case of Lemma SPLIT (the note states it for `L < h < 2L`); it is routed to `(V)`, whose audited strong soundness is stated for `|S| >= 2L` and includes `h = 2L`. For `L <= 17` the split is not used at all: `L<h<2L` is routed to `Psi_{L-1}` at `u+34` with the `4^L <= 2^34` union. The split's proof would in fact remain valid for `L <= 17` (nothing in it uses `L >= 18`), and my `[D]` includes `L = 2..6`; at `h >= 2L` the `1/(Lh) >= 1/(2L^2)` quantum and the tiny theorem's `h < 2L` hypothesis both fail, which is exactly why the note does not use it there.

**Repair R-1 (wording).** In Lemma SPLIT's proof the sentence "If `gamma_Let < 1/(250 sqrt L)` and `p_a(S) = p_a(g)` for all `a`, the pair contradicts (I-TINY); hence some `a` has `p_a(S) != p_a(g)`" draws the conclusion outside the hypothesis. Replace it by the two explicit cases: *if* `gamma_Let < 1/(250 sqrt L)`, then `p(S) != p(g)` by (I-TINY), hence the UM quantum; *if* `gamma_Let >= 1/(250 sqrt L)`, then the `Wlet`/`Pdiff` dichotomy gives Q or UM. No statement changes.

## 3. Completeness at `C_G = 2^29` (item 3) — PASS

Assume `|S| = L`, `g` a rotation of `S`, `n >= 2^29 L(u+ln L)`, `u >= 3`.

**Gate.** `u + ceil(log2 L) + 3 <= 3(u + ln L)` from `ln 2 >= 69/100` (verifier `[H]`: `ceil(log2 L) <= log2 L + 1 = lnL/ln2 + 1 <= (100/69) lnL + 1`, then `4 <= 2u` and `100/69 <= 3`). Hence `n >= 10^7 L(u + ceil(log2 L) + 3)` since `2^29 >= 3*10^7` (verifier `[B]`).

**Four conjuncts, each `<= 2^{-(u+2)}` (three in the `L <= 17` branch).**

- `(V)` at `u+2`: guard2's Proposition 3.2 completeness needs `n >= 2^28 L(u+2+ln L)`; `2^29 L(u+ln L)` gives it because `2(u+ln L) >= u+2+ln L` (as `u+ln L >= 2`).
- `(S)` at `u+34` (`L <= 17`): guard3's Proposition 3.3 needs `n >= 10^6 L(u+34+ln L)`; it follows from `u+34+ln L <= 14(u+ln L)` (as `34 <= 13*3`) and `14*10^6 <= 2^29` (verifier `[B]`).
- `(UM)` and `(BND)` (`L >= 18`): the same Bernstein computations as in Proposition CONC, which use only the gate and, for UM, Lemma CV at `h = L`; both are `<= 2^{-(u+2)}` (verifier `[C]`).
- `(Q)` (`L >= 18`): at `h = L` and `g` a rotation, `mu(g) = muS` and `Wlet(S) = 0`, so `Z*` is guard4's `Z(g)`, `Qhat_j = A_j - corr_j <= A_j`, and `Qmed <= median_j A_j`. Guard4's Theorem C letter passage at exponent `u+2` (its `G = 6(u+2)+13 = 6u+25`, `tau_L^2 = 49L^2(u+2)/n`, gate exactly step 0's) gives failure `<= 2^{-(u+4)}` (verifier `[C]` for the median exponent at `u+4`).

The sum is `3*2^{-(u+2)} + 2^{-(u+4)} <= 2^-u`. The unproved strong form for `Psi_W` is irrelevant: `Psi_U` is a different test, and no step here uses a candidate-dependent union.

## 4. Constants, `U_aud'''`, `X10'` (item 4) — PASS with repairs R-2, R-3

**Every constant (verified finite in `[B]`).**

- `C_G = 2^29 >= 3*10^7` (gate) and `>= 14*10^6` (the `(S)` shift).
- `2^28 * 25 <= 2^200`: the variance test at `u+2` inside the integer-form soundness constant.
- `2^44 * 5^17 <= 2^200`: the order-`(L-1)` test at `u+34` with the `2^34` union.
- `25*2^200 <= 2^205`: the general-`delta` conversion (X2'(c) with `s' = u - t in [2,3)`, so the factor is at most `5^2 = 25`).
- `5*2^205 <= 2^208`: the tag mechanism's `u -> u+1` shift (X2'(c), factor 5).
- `125*2^208 < 2^4148 < 2^4149`: the composition theorem needs `C >= 125 C_{0,q}` (X2'(c) with `s' <= 6`), so the new soundness constant fits the existing budget with no change to `C = 2^4149`.
- `2^205*10^{-8} >= 2*2^29`: completeness is absorbed in the general-`delta` form (`N*(B,L,delta) >= 10^{-8}L(t+ln L)` by X5(3) and monotonicity in `B`, and `u = ceil(t)+2 <= t+3`).

The read-count constant is `c_U = 2^29/10^{-8} = 2^29*10^8 <= 2^56` (X5(4) with `t = u`), also far below the budget. No constant of the composition grows.

**`U_aud'''` (repair R-3).** `U_aud''' = {L<400} u R4 u W_R1 u H_gamma3 u W_band u H7^2` with `C = 2^4149` is [x9-word-soundness-506.md](x9-word-soundness-506.md) Theorem 6.1. The audited note's statement "unchanged because the covered set does not grow" is not the right justification: the tag upgrades can only *add* promise-certified branches, so the set of truths on which the selector is unconditionally correct may *grow*. What is correct is the conservative statement: the old `U_aud'''` roster remains valid, no new branch enters `k`, and every constant in `C` is dominated by `2^4148`, so `C = 2^4149` is unchanged. I found no contradiction with Theorem 6.1; only the justification needs the repair.

**`X10'` (repair R-2).** By Definition P, `(P-sound)` quantifies over all `S in C_506` with `|S| <= B`, so for the `H_10 = {|S| = L}` branch the guard supplies the `|S| > L` half and the branch's own verifier must supply the `|S| = L` half. The sufficient statement is correct: `(P-complete)` on the full `H_10` plus a certificate verifier that is slice-sound at `B = L` plus Theorem SG gives `(P-sound)` at `C_0 = max(2^200, C_0^{slice})` (or `5 max` if the guard is run one exponent up, `<= 2^208`). But "is discharged iff" overstates the necessary direction: `(P-sound)` at `|S| = L` requires only that the branch never *outputs* a wrong verified word, which does not force the verifier itself to reject every wrong `g` (the branch may simply never emit it). The correct form is "is discharged if"; the necessary half is `(P-complete)` on `H_10` plus `(P-sound)` on the slice `B = L`. The note's conclusion that `X10'` remains open is unaffected, and it correctly records that no `O(nL)` decoder for all primitive length-`L` words is known.

## 5. Length-blindness, `B`-blindness and worst-case `O(nL)` (item 5) — PASS

`Psi_U` reads `(Y_1..Y_n, g, u)` with `L = |g|`; neither `h` nor `B` appears in any component. `(V)` uses `c_a(g)`; `(UM)` uses `p_a(g)`; `(BND)` uses `R_g(s;b,a)`; `(Q)` uses no `g`; `(S)` is guard3's test at order `L-1`; primitivity is a property of `g`.

Work, with `n >= 1` and the step-0 gate `n >= 10^7 L(u + ceil(log2 L) + 3)` above which the test does anything beyond reading `g`:

- below the gate: `O(L)` to read `g`, which is `O(nL)` for `n >= 1`;
- primitivity: `O(L^{3/2})` trial division, `<= O(L^2) <= O(nL)`;
- `(V)`: `O(nL)` letter counts and squares;
- `(S)` (`L <= 17`): `O(nL)` with a constant depending on the bounded `L`;
- `(UM)`: one letter-count pass, `O(nL)`, four exact rational comparisons;
- `(BND)`: candidate preprocessing `O(L^2)` (all `s,a,b` counts), which is `O(nL)` above the gate; per read `16(L-1)` integer products accumulated into `16(L-1)` integers, `O(nL)`; `16(L-1)` exact comparisons of `O(log(nL))`-bit integers, `O(L)`;
- `(Q)`: per-group `S1,S2` in the same letter-count pass (`O(nL)`); `Qhat_j` exact rationals of `O(log(nL))` bits; median by deterministic linear-time selection is `O(G_Q) = O(u)`, and `n >= 10^7 L u > 6u+25` above the gate, so `O(u) <= O(nL)`; one exact comparison using `q > c + tau  iff  q > c and (q-c)^2 > tau^2`.

Total `O(nL)` with an absolute constant (a sum over the fixed components), including preprocessing and writing the `O(1)` accept/reject output. The median and the all-lag statistic are exactly the two cost items the packet names, and both are within the bound.

## 6. Imports, labels, finite evidence and the shipped verifier (item 6) — PASS with repairs R-4, R-5, R-6

Each import was checked against the statement and audit status on this branch:

| Import | Used for | Audited source on `origin/optimal-noisy` | Verdict |
|---|---|---|---|
| (I1) X5 items 1-4 | `N*` monotone in `B`; lower bounds; `N* >= 1` (immediate from `delta <= 1/8` and `B >= L >= 2`, not itself an X5 item) | [composition3-promise-506.md](composition3-promise-506.md) X5, audited | in scope |
| (I7) X2'(c) | `N*` stability under exponent shifts | composition3 X2', PROVED, audited | in scope; factor `<= 25` for a shift `< 4`, `5^17` for 34 |
| (I2) Bernstein | BND/UM/Q corrections | standard form, re-derived in `[C]` | in scope |
| (I-BND) | boundary mean/identity, `Var <= 4`, range `< 2` | [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Sections 4, 5.1, audit PASS with R1-R4 | in scope; `E_S xi = R_S(g0+s;b,a)` re-derived (`L-s = -(g0+s) mod h`) |
| (I-UM) | `E_S[X_a/L] = lambda p_a(S)+1/60` | wholeread Section 5.1, audited | in scope |
| (I-VAR) | `Var(C_a)`, `E[X_a|C_a]`, `Var(X_a|C_a)` | [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Lemma 3.1(1) and its proof, audited | in scope |
| (I-VTEST) | variance test at `u+2` | guard2 Proposition 3.2, audited PASS after N1-N3 | in scope |
| (I-SMALL) | `Psi_{L-1}`, `L <= 17`, `C_G = 10^6`, `C_0 = 2^44` | [full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) Proposition 3.3, audited/re-audited (non-primitive `g` case repaired) | in scope |
| (I-LET1) | letter moments at centre `muS` | [full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) Sections 3, 4.1-4.2, Lemma 4.2, audit PASS | see R-4 |
| (I-LET2) | median step, group arithmetic | guard4 Theorem C proof, Definition 2.0, Lemma 2.2, audited | in scope |
| (I-TINY) | tiny emptiness | [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) Theorem EMPTY-TINY-E2 + Section 4.3, audited PASS with R-E1-R-E3 | in scope; the `e=1` corollary is audited at full scope (e9word audit item 5, Section 5) |
| (I-MECH) | tag mechanism | guard2 Section 5 conditional table, audited at that scope | in scope |
| (I-LN2) | `69/100 < ln 2 < 7/10` | rw/wholeread verifier `[A]` | re-checked independently in `[A]` |

**R-4 (scope label).** `(I-LET1)` is displayed for an arbitrary centre `p^mu`, but guard4's audited Lemma 4.2 states it for `p^mu = p(g)`. The general-centre identity is elementary and I re-derived it: `E[X_a|W] = lambda count_a(W) + L/60`, so `E[X_a|W] - mu_a(p^mu) = lambda(count_a(W) - L p^mu_a)` for every `p^mu` with `sum_a p^mu_a = 1`, and the variance terms (in `H` and `Mvec`) involve `p^mu` only through `sum_a Mvec_a = 0`, which holds for every such `p^mu`. My verifier `[F]` checks the resulting Lemma Q0 exactly for the real 4-letter channel on all binary `S` at `L = 2..4`, `h = L..2L-1` (308 instances): `E[Z*] = 29L/300 + Wlet` and `Var(Z*) <= L^2(1+3Wlet)` both hold. The note should either restrict the import to `p(g)` and add this one-line derivation for `p(S)`, or label the general-centre part "proved here from guard4's displayed identities".

**R-5 (labelling).** Section 8 item 2 says the slice-sound certificate "dispos[es] also of the `|g| <= B` condition `(O3)`". These are two different conditions: `|g| <= B` follows because the guard is only ever run on `|g| = L <= B`, while `(O3)` (exact `O(L)`-per-read evaluation of `q_g(y)`) is a property of a likelihood-based verifier that a generic certificate verifier does not automatically supply. Remove the parenthetical or state them separately.

**R-6 (verifier line).** In the shipped verifier `[C]` the UM exponent check is `F(19200,41)*3 >= LN2_HI*8`, but the `u = 3` value of the claimed inequality `(19200/41)(u+3) >= (u+5) ln 2` is `(19200/41)*6 >= 8 ln 2`. The check as written only tests the slope at a smaller left side; it is not false, but it does not check the claimed boundary. Replace `*3` by `*6` (the statement is true; my `[C]` checks the `*6` form).

**Finite evidence only.** The audited note's Section 9 correctly labels its computations as evidence for the listed instances; its `[D]` covers binary `L = 2..6` and only the tiny-instance and quantum comparisons, which my `[D]` extends to the full residual on binary `L = 2..6` and ternary `L = 2..4`. The note's status line says "not independently audited", and it does not treat any finite check as a proof.

**Shipped verifier reproduction.** I extracted and reran `verify_506_full_read_bl_guard_strong.py` at `cdcef49d`: its 31 output lines match the recorded block of the note byte-for-byte (`diff` empty, `EXACT-MATCH`), including `NUMERIC-INT binary pairs checked=241428 tiny_bad=0 quantum_bad=0` and `OK: all guard-strong checks passed`.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_strong_audit.py` (standard library and `fractions.Fraction` only; exact arithmetic; no randomness; no floating point in any decision; about 10 s). It checks: `[A]` `69/100 < ln2 < 7/10` by the alternating harmonic series with exact tail (a different series from the shipped verifier's `atanh(1/3)`); `[B]` every constant of the note and the general-`delta` completeness absorption; `[C]` every ratio/exponent inequality of Sections 4-7 in worst-case form (BND, UM-small, UM-Pdiff, `tau_Q`, Q Chebyshev, Q correction, UM exponent, `tau_B`, BND exponent, Q median, `G/u`, `16L <= 2^L`, `Var(Z*)` constants, union bound); `[D]` the exhaustive full-split residual on 241428 binary and 232272 ternary primitive pairs with integer arithmetic; `[E]` the group partition arithmetic and oddness of `G_Q`; `[F]` exact Lemma Q0 on 308 binary instances of the real channel; `[G]` the exact binomial median tail against `2^{-(u+2)}`; `[H]` the gate conversion from rational `ln 2` bounds.

Recorded output 2026-12-12:

```
[ok] [A] ln2 > 69/100 by alternating harmonic series (exact)
[ok] [A] ln2 < 7/10 by alternating harmonic series (exact)
[ok] [B] C_G=2^29 >= 3*10^7 (gate conversion)
[ok] [B] C_G=2^29 >= 14*10^6 (small-L shift absorption)
[ok] [B] 2^28*25 <= 2^200 (variance test at u+2)
[ok] [B] 2^44*5^17 <= 2^200 (order-(L-1) at u+34)
[ok] [B] 25*2^200 <= 2^205 (general delta)
[ok] [B] 5*2^205 <= 2^208 (tag mechanism)
[ok] [B] 125*2^208 < 2^4148 (composition budget)
[ok] [B] ceil(2^4148 N*) <= 2^4149 N* for N* >= 1
[ok] [B] general-delta completeness absorption: 2^205*10^-8 >= 2*2^29
[ok] [C] BND ratio: 256*10000*52500/2 < 2^200
[ok] [C] (u+4+L) <= Lu/2: u(L-2) >= 2L+8 holds at (u,L)=(3,18) and is monotone
[ok] [C] UM small-letter ratio: 230400*52500*2/49 < 2^200
[ok] [C] UM Pdiff ratio: 2048000*52500*2/18 < 2^200
[ok] [C] tau_Q < Wlet/4: 196000000*52500*5/3 < 2^200
[ok] [C] Q-group Chebyshev <= 1/8: 8*2003000*52500*43/3 < 2^200
[ok] [C] Q-correction exponent coeff*2^200 > 42/10 > ln64
[ok] [C] UM exponent (19200/41)(u+3) >= (u+5)ln2 (slope + u=3 value)
[ok] [C] tau_B^2 <= 128/(10^7*18) < 1/500^2
[ok] [C] (64/9)(u+4+C) >= (u+3+C)ln2 (slope + u=3,C=1)
[ok] [C] Q median: (6u+25)/8 >= (u+2)ln2 (slope + u=3)
[ok] [C] Q median at u+4: (6u+25)/8 >= (u+4)ln2 (slope + u=3)
[ok] [C] G/u <= 43/3 for u >= 3 (75 <= 25u)
[ok] [C] 16L <= 2^L for L=8..2000 (induction for all L>=8)
[ok] [C] Var(Z*) constant part <= L^2 at L=18 (monotone)
[ok] [C] Var(Z*) Wlet coefficient (116/300)L + 2L^2 <= 3L^2 at L=18
[ok] [C] 3*2^{-(u+2)} <= 2^-u
[ok] [C] Lemma CV refuted: (196/225)(34/3) = 6664/675 > 243/50 = (27/100)18
[ok] [C] historical: 955/3600 <= 27/100, conditional on the refuted hypergeometric Var(C_a)
    NUMERIC-INT binary pairs checked=241428 tiny_bad=0
[ok] [D] binary: the split residual (p equal, gamma small, Dmax<1/(50h)) is empty
    NUMERIC-INT ternary pairs checked=232272 tiny_bad=0
[ok] [D] ternary: the split residual (p equal, gamma small, Dmax<1/(50h)) is empty
[ok] [D] binary pair count reproduces the shipped enumeration 241428
[ok] [D] ternary enumeration nonempty
[ok] [E] partition: balanced sizes and min >= n/(2G) for n>=2G
[ok] [E] G_Q = 6u+25 is odd for u=3..20
[ok] [F] Lemma Q0 exact on 308 binary instances: E[Z*]=29L/300+Wlet, Var<=L^2(1+3Wlet)
[ok] [G] exact binomial tail at 1/4 <= 2^{-(u+2)} for u=3..30 (median step consequence)
[ok] [H] u+ceil(log2 L)+3 <= 3(u+lnL) from ln2>=69/100 (exact rationals)
OK: all guard-strong audit checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements are the propositions of the audited note, re-derived in Sections 1-5.

## 8. Exact repairs

- **R-1.** Lemma SPLIT proof: make the `gamma_Let < 1/(250 sqrt L)` hypothesis explicit before "hence some `a` has `p_a(S) != p_a(g)`"; add the `gamma_Let >=` case (Q or UM) separately. No statement changes.
- **R-2.** Section 8 item 2 (and the title/status phrase "reduces to its decoder half"): replace "is discharged iff" by "is discharged if", and state the necessary half as `(P-complete)` on `H_10` plus `(P-sound)` on the slice `B = L` (a slice-sound certificate verifier is sufficient for the latter, not necessary).
- **R-3.** Section 8 item 3: replace "the covered set does not grow" by "we do not recompute `U_aud'''`; the old roster remains valid, the tag upgrades can only add certified branches, and `C = 2^4149` is unchanged because every constant is dominated by `2^4148`".
- **R-4.** Import `(I-LET1)`: either restrict the displayed statement to `p^mu = p(g)` (guard4's audited Lemma 4.2) and derive `p^mu = p(S)` in one line from `E[X_a|W] = lambda count_a(W) + L/60`, or label the general-centre part "proved here".
- **R-5.** Section 8 item 2: separate `|g| <= B` (immediate from `|g| = L <= B`) from `(O3)` (exact per-read evaluation of `q_g`), which a generic certificate verifier does not supply.
- **R-6.** Shipped verifier `[C]`, UM exponent line: use `F(19200,41)*6 >= LN2_HI*8` (the `u = 3` value) instead of `*3`.

## 9. Attempts to break the claim (all failed)

- *Candidate family defeating uniformity.* The good event does not mention `g`, and on it every primitive `g` is rejected by the deterministic split; a family can only differ in the candidate-dependent targets, which the contradiction compares against the same event. No family found, and none can exist on the good event.
- *Boundary cases.* `Dmax = 1/(50h)`, `Wlet = 1/(500 sqrt L)` and `gamma_a^2 = 49/(225L^4)` all fall in the corresponding case because the split uses `>=`; the contradictions use strict `< 1` ratios. Checked in `[C]`.
- *`h = 2L` and `L <= 17`.* The split is not applied there; `(V)` covers `h >= 2L` (audited for `|S| >= 2L`) and `(S)` covers `L <= 17`. My ternary/binary enumeration confirms the split itself has no residual at small `L`.
- *`e = 1` in the tiny import.* The `e=1` corollary is audited at full scope in the e9word audit (item 5 and Section 5), so the import does not silently use an unaudited part.
- *Lemma Q0 at the centre `muS`.* Re-derived exactly and checked on 308 small instances `[F]`; the audited Lemma 4.2 machinery carries over because the variance terms do not depend on the centre.
- *Q median.* Exact binomial tails at `p = 1/4` are `<= 2^{-(u+2)}` for `u = 3..30` `[G]`; the group partition is balanced and `G_Q` is odd `[E]`.
- *Constants.* Every inequality has an enormous margin; no constant is tight. The only near-boundary is `5*2^205 <= 2^208` (`5 <= 8`), which holds.
- *`X10'` "iff".* The necessary direction is the one real logical gap found (R-2): a branch can be `(P-sound)` at `|S| = L` without its verifier being slice-sound. It does not affect the open status.

## Ledger

- **Question.** Independent audit of the strong (uniform) whole-read length guard note (#506 milestone 2, exactly `eps = 1/20`): is `Psi_U` really uniform over all `4^L` candidates with only `O(L)` statistics, is the deterministic three-way split exhaustive, is it complete at `C_G = 2^29` and strongly sound at `C_0 = 2^200`, are the constants `2^205`, `2^208`, `C = 2^4149`, `U_aud'''` and the `X10'` reduction right, and is it length-blind, `B`-blind and worst-case `O(nL)`?
- **Result.** **PASS with repairs R-1 to R-6; no FAIL, no exact counterexample.** The uniformity argument is genuinely candidate-independent (`E_BND`, `E_UM`, `E_Q'` mention only `S` and the reads; the median `Q` is centred at group means and uses no `g`). The split is exhaustive (`(I-TINY)` plus the `Wlet`/`Pdiff` dichotomy) and its residual is empty in an independent exhaustive check on 241428 binary and 232272 ternary pairs. Completeness at `2^29` holds for `(V)` at `u+2`, `(S)` at `u+34`, and `(UM)/(BND)/(Q)` at the gate. All constants and the composition budget check, `C = 2^4149` is unchanged, and `X10'` remains open with the guard half supplied. Repairs: R-1 split-proof wording, R-2 `X10'` "iff" to "if", R-3 `U_aud'''` justification, R-4 `(I-LET1)` centre scope, R-5 `(O3)` conflation, R-6 one verifier line.
- **Epistemic class.** Independent audit: all-parameter arguments re-derived here; audited imports accepted only at their labelled scopes; exact finite computations as evidence for the listed instances only. No Lean, no milestone-completion claim, no general lower bound.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the imported audited statements of Section 6 at their stated scopes; `N*` as in composition3; `B >= |S|` in soundness.
- **Evidence.** Sections 1-6; `verify_506_full_read_bl_guard_strong_audit.py` recorded in Section 7 (independent `ln2` bracket, all constants, full-split residual enumeration, partition, exact Lemma Q0, median tail, gate); the shipped verifier rerun at `cdcef49d` and reproduced byte-for-byte.
- **Failed approaches.** Candidate family against the uniform event; boundary-case attacks; trying to make the split fail outside the tiny residual; a counterexample to Lemma Q0 at the `muS` centre; a median-tail failure; a constant that exceeds the budget; reading `X10'`'s "iff" as proved.
- **Recommended next packet.** Apply R-1 to R-6, then the `X10'` decoder half: an `O(nL)` `(P-complete)` decoder on the full `H_10` with a slice-sound certificate at `B = L`, which is the sole remaining item between Theorem SG and `X10'`.
- **Branch and commit.** Branch `research/506-s50-gsaudit-20261212`, based on `origin/optimal-noisy` at `91a84687`; verifier commit `7f940f16` (signed); note commit recorded in the push. Not merged; no GitHub post.
