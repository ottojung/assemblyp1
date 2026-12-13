# Whole-read length guard for `L < h < 2L`: the weak form closes at `(C_G, C_0) = (3*10^7, 2^60)` (general `delta`: `2^65`), while the strong form stays open (#506 milestone 2)

Status: **research reconciliation note, independently audited** (`full-read-bl-guard-close-audit-506.md` on branch `research/506-s50-gcaudit-20261212`, audit note commit `c6fed553`): PASS with repairs R-A to R-E, no FAIL, and the repairs are applied here. It assembles already audited notes into the weak form of `(GUARD)` for `L < h < 2L` and states exactly what remains for the strong form. Result: the weak form of `(GUARD)` for `L < h < 2L` is **proved** for the whole-read guard `Psi_W` at `(C_G, C_0) = (3*10^7, 2^60)` in integer-exponent form (`2^65` for general `0 < delta <= 1/8`), modulo the named audited imports of Section 2.1. The three transfer items listed by the e9word audit (B50/`(I-W)` alignment, complement classes (A)-(C), Theorem R transfer) are each proved here as propositions; the fourth (strong-form uniformity) is supplied by [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs). Consequently the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half (the weak form alone is a candidate verifier and does not discharge it). No new axiom, no Lean, no milestone-completion claim, no general lower bound. Exactly `eps = 1/20`; no other noise rate is considered. Session 50, 2026-12-12, branch `research/506-s50-gcfix-20261212`, based on `origin/research/506-s50-guardrec-20261212` with `origin/optimal-noisy` merged in; the audit repairs R-A to R-E and the R-D status refreshes are applied here.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_full_read_bl_guard_close.py`](verify_506_full_read_bl_guard_close.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision). Recorded output is in Section 7.

Labels: **proved here** (argument in this note, from imported statements), **imported audited** (proved in a named note that has an independent audit with PASS, at that scope), **conditional**, **open**, **verified finite** (exact bounded computation; evidence for the listed instances only).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`), `lambda = 14/15`, `u >= 3` an integer, `L >= 2`, `h = |S|`, and `C_506 = C_506(L)` is the #506 truth class of [composition3-promise-506.md](composition3-promise-506.md).

`(GUARD)` is the statement of [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1, restated in Section 1.1 below: there are absolute `C_G, C_0` and a randomized worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) with completeness at `|S| = L` and **strong** soundness `Pr[exists length-L g : Psi accepts g] <= 2^-u` against `|S| > L` at `n >= C_0 N*(B,L,2^-u)`. The **weak** form fixes `g` in the soundness clause.

- **Weak form for `L < h < 2L`: PROVED (Theorem GC, Section 4).** `Psi_W` (the whole-read guard of [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Section 2) is deterministic, uses neither `h` nor `B`, runs in worst-case `O(nL)` word-RAM, and with `C_G = 3*10^7`, `C_0 = 2^60` satisfies: for every `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with `|S| <= B`, every length-`L` word `g`, if `L < |S|` and `n >= C_0 N*(B,L,2^-u)` then `Pr_S[Psi_W accepts g] <= 2^-u`. For general `0 < delta <= 1/8` the same holds with `C_0 = 2^65`. The verifier-side completeness constant is `c_10 = 3*10^15`; the general-`delta` verifier constant is `C_{0,10} = 2^65`, conditional on the strong form for `(P-sound)` (`2^60` in the integer-exponent form). Both are far below `2^4148`.
- **Weak form for all `h > L`: PROVED by conjunction (Corollary GC+, Section 4).** `Psi_W` conjoined with guard2's letter-count variance test satisfies the weak form for every `|S| > L` at `C_G = 2^28` (`= max(3*10^7, 2^28)`) and `C_0 = 2^65` (general `delta`).
- **Strong form for `L < h < 2L`: OPEN (Section 5).** The per-candidate exponent is `Theta(u)` and a union bound over the `4^L` candidates costs `2L` in the exponent, which no absolute constant pays (and `4^2075 = 2^4150 > 2^4149`, verifier [E]); the `2074` comparison is bookkeeping, not where the union bound fails (the per-candidate coefficient is `> 10^8` and `L`-independent; Section 5, verifier [H]). Guard2's strong form covers only `|S| >= 2L`. No counterexample is constructed; no impossibility is proved.
- **Composition: unchanged.** `U_aud'''` and `C = 2^4149` are unchanged. The weak form does not discharge `X10'`: a branch that selects its candidate from the data needs the strong form, or a separate bound on its candidate set, to avoid the `2L` union (guard note Sections 4.2 and 4.4; guard3 Section 6.4). `X10'` stays open.

## 1. The exact statements

### 1.1 `(GUARD)`, weak and strong

From [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1 (imported audited; restated in [full-read-bl-guard-506.md](full-read-bl-guard-506.md) Section 4.1).

**(GUARD).** *There exist absolute constants `C_G, C_0` and a randomized worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) such that for all `L >= 2`, `B >= L`, integers `u >= 3`, and `S in C_506` with `|S| <= B`:*

- *(completeness) if `|S| = L`, `g` a rotation of `S`, and `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;*
- *(soundness, strong form) if `|S| > L` and `n >= C_0 N*(B,L,2^-u)`, then `Pr[exists length-L g : Psi accepts g] <= 2^-u`.*

The **weak form** replaces the second clause by: *for every length-`L` word `g`, if `|S| > L` and `n >= C_0 N*(B,L,2^-u)`, then `Pr[Psi accepts g] <= 2^-u`.* The strong form implies the weak form; the guard note records that a weak guard is a **candidate verifier** while the strong form is a **length decision** (guard note Sections 4.1-4.2), and that `(GUARD)` is sufficient, not necessary, at `B = L`.

### 1.2 Universe and notation

`S in C_506(L)`: primitive circular DNA word of length `h >= L` with a singleton own-length `L`-spectrum fibre. Reads are uniform-start oriented length-`L` windows through `K^{⊗L}`; `q_X` is the noisy length-`L` read law of `X`; `D_B(q_S,q_g) = -ln sum_y sqrt(q_S(y) q_g(y))`; `N*(B,L,delta)` is the minimax requirement of [composition3-promise-506.md](composition3-promise-506.md) Section 1.2 (comparator knows `B`, not `h`).

For `L < h < 2L`: `g0 = h - L`, `d = gcd(L,h)`, `L = d L1`, `h = d h1`, `gcd(L1,h1) = 1`, `e = h1 - L1 >= 1`. For a word `X` and lag `t`: `C_X(t;a,b) = #{i : X_i = a, X_{i+t} = b}` (cyclic), `R_X(t;a,b) = C_X(t;a,b)/|X|`, `A_X(t) = (R_X(t;a,b))_{a,b}`, `p_a(X) = R_X(0;a,a)`. Boundary gaps: `Delta_{s,a,b}(S,g) = R_S(g0+s;b,a) - R_g(s;b,a)`, `1 <= s <= L-1`. Letter gap: `gamma_Let = lambda^2 [W_block(S) + L^2 sum_a (p_a(S)-p_a(g))^2]`, `W_block(S) = sum_a Var_R(count_a(W_R))` over uniform cyclic length-`L` windows `W_R` of `S`.

**Residual class** `R_W` ([full-read-bl-rw-506.md](full-read-bl-rw-506.md) Section 1; the wholeread version adds `L >= 18`):
```
R_W = { (S,g): S in C_506, L<h<2L, g primitive length L, p(S)=p(g),
        gamma_Let<1/(250 sqrt L), |Delta_{s,a,b}|<1/h for all s,a,b },
R_W^{tiny} = { (S,g) in R_W : |Delta_{s,a,b}|<1/(50h) for all s,a,b }.
```

**(FEAT).** With `M(S,g) = min{D_B(q_S,q_g), 8750(ln2) L/h^4}`, `kappa = 10^-9`, and
```
Phi_Let     = gamma_Let^2/[L^2(1+3 gamma_Let)]  if gamma_Let >= 1/(250 sqrt L), else 0,
Phi_UM,a    = (gamma_a/2)^2/[2 sigma_a^2 + gamma_a/3],
Phi_LIN9,w  = (gamma_w/2)^2/[400(f_w+1/L) + (17/30) gamma_w],   w in supp_9(g),
T_w         = (u+3+ceil(log2(2/F_w)))/u,
Phi_BND,sab = (Delta_{s,a,b}/2)^2/[8+(2/3)|Delta_{s,a,b}|],   T_B = (u+4+ceil(log2(16L)))/u,
Phi_eff = max{Phi_Let, max_a Phi_UM,a, max_w Phi_LIN9,w/T_w, max_{s,a,b} Phi_BND,sab/T_B},
```
(FEAT) is `Phi_eff(S,g;u) >= kappa M(S,g)` ([full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Section 5.2).

## 2. The chain from `Psi_W` to the weak `(GUARD)` for `L < h < 2L`

### 2.1 Links with source and audit status

| # | Link | Source | Audit status |
|---|---|---|---|
| L0 | `Psi_W` definition: gate, primitivity, `Psi_{L-1}` for `L<=17`, for `L>=18` the `Psi_2` component (at `u+1`) plus the all-boundary-lag component | wholeread Section 2 | audited, PASS; textual repairs R1-R4 applied in the note (wholeread audit) |
| L1 | `Psi_W` deterministic, `O(nL)` worst-case word-RAM for `n>=1`, no `h`/`B` | wholeread Section 3 | audited, PASS (imports (I4) cost, (I6) cost) |
| L2 | Completeness at `C_G = 3*10^7` | wholeread Section 4 | audited, PASS (imports (I3),(I4),(I6)) |
| L3 | Theorem R: `(FEAT)(S,g;u)` implies `Pr_S[Psi_W accepts g] <= 2^-u` at `n >= C_W N*(B,L,2^-u)`, `C_W = 2^60`, `kappa = 10^-9`, `L>=18` | wholeread Section 6 | audited, PASS (imports (I1)-(I5)) |
| L4 | `(FEAT)` on classes (A) order-1 differs, (B) some `|Delta|>=1/h`, (C) `gamma_Let>=1/(250 sqrt L)` | wholeread Section 7 | audited, PASS with textual repairs R2 (state `L>=18`), R3 |
| L5 | `R_W => L > 11856` | rw Section 2 | rw audited PASS (repairs R1a-R6c applied); uses (I-W) |
| L6 | `(FEAT)` on `R_W \ R_W^{tiny}` (some `|Delta|>=1/(50h)`) | rw Section 3 (Lemma B50) | rw audited PASS; uses (I-ln2), Lemma Q |
| L7 | `R_W^{tiny}` is empty | e9word Theorem EMPTY-TINY-E2 (`e>=2`) and Section 4.3 corollary (`e=1`) | e9word audit PASS with repairs R-E1-R-E3 (no claim refuted; applied on `origin/optimal-noisy` (e9fix), textual/coverage repairs only, `EMPTY-TINY-E2` unchanged) |
| L8 | `(FEAT)` for every pair in the Theorem R universe | this note, Proposition D (Section 3.2), from L4-L7 | proved here from L4-L7 |
| L9 | Weak soundness for `L < h < 2L` at `C_W = 2^60` | L3 + L8 | proved here (Proposition E) |
| L10 | `L <= 17` branch: both weak clauses at `C_G = 10^6`, `C_0 = 2^44` | guard3 Proposition 3.3 = (I6) | imported audited |
| L11 | `h >= 2L` strong form | guard2 Proposition 3.2 | **superseded:** its variance inputs are refuted under the contiguous-window model ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8); the `h >= 2L` half is supplied for `Psi_long` by that note (new, audited) at `(2^29, 2^200)`/`2^205` |
| L12 | General `delta` conversion `C_0 = 2^65` | guard3 Corollary 3.4c = (I7), and wholeread Section 9 | imported audited; guard3 states it conditional on `X2'`, which is PROVED in [composition3-promise-506.md](composition3-promise-506.md) |
| L13 | Composition budget: `125 max(C_0, c_10) < 2^4148`, hence `C = 2^4149` unchanged | this note, Section 4 | proved here (exact arithmetic, verifier [A]) |

### 2.2 The chain, step by step

The target is the weak soundness clause: fix `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with `|S| <= B`, `|S| > L`, and a length-`L` word `g`; assume `n >= C_0 N*(B,L,2^-u)`.

1. **`g` non-primitive (L0):** `Psi_W` step 1 rejects deterministically; `Pr[accept] = 0 <= 2^-u`. Hence assume `g` primitive below.
2. **`L <= 17` (L10):** the branch is `Psi_{L-1}`, and (I6) gives both weak clauses at `C_G = 10^6`, `C_0 = 2^44`; since `2^60 >= 2^44`, `Pr[accept] <= 2^-u`. Hence assume `L >= 18` below.
3. **Theorem R (L3):** it suffices to prove `(FEAT)(S,g;u)`, since `n >= 2^60 N*` is exactly its hypothesis.
4. **`(FEAT)` for every pair (L8, Section 3.2):** case split on `R_W`.
   - not in `R_W`: L4 (classes (A)-(C));
   - in `R_W`, non-tiny: L6 (Lemma B50);
   - in `R_W`, tiny: L7 (empty class).
5. **Conclusion (L9):** `Pr_S[Psi_W accepts g] <= 2^-u`.
6. **General `delta` (L12):** at `u = ceil(log2(1/delta)) + 2`, `2^-u <= delta/4`, `N*(2^-u) <= 25 N*(delta)` by (I7), and `25*2^60 <= 2^65`; completeness at `2^65 N*(delta)` follows from `N*(delta) >= 10^-8 L(t+ln L)` and `u+ln L <= 2(t+ln L)` for `t >= 3` (wholeread Section 9; verifier [A]).

## 3. The three transfer items proved

### 3.1 B50 / `(I-W)` alignment

**Lemma A (R_W range; proved here from imported audited statements).** *Every `(S,g) in R_W` has `L >= 11857 > 11856 >= 18`.*

*Proof.* `R_W` gives `S in C_506` (so `S` is primitive) and `L < h < 2L`, and order-1 equality, so `gamma_Let = lambda^2 W_block(S)`. By (I-W) (guard4 Lemma 4.1, audited: for primitive `S`, `L < h`, `W_block(S) >= 1/h`) and `h < 2L`,
```
gamma_Let >= (196/225)(1/h) > (196/225)(1/(2L)) = 98/(225L).
```
`R_W` also gives `gamma_Let < 1/(250 sqrt L)`. Hence `98/(225L) < 1/(250 sqrt L)`, i.e. `L > (24500/225)^2`. Exactly (verifier [B]): `225^2*11856 = 600210000 <= 600250000 = 24500^2 < 600260625 = 225^2*11857`, so `L >= 11857`. Finally `11856 >= 18`. `[]`

This is the alignment the e9word audit listed: it supplies the `L >= 18` hypothesis of Theorem R and of Lemma B50 on `R_W` from `(I-W)` alone, and it uses the wholeread `R_W` (`L >= 18`) and the rw `R_W` (no `L` clause) interchangeably, since the two agree for `L >= 18`.

**Lemma B (exact tiny/non-tiny partition; proved here).** *For `(S,g) in R_W`, exactly one of (a) `(S,g) in R_W^{tiny}` (all `|Delta_{s,a,b}| < 1/(50h)`) and (b) some `|Delta_{s,a,b}| >= 1/(50h)` holds.*

*Proof.* Lemma Q ([full-read-bl-rw-506.md](full-read-bl-rw-506.md) Section 1, audited) gives `Delta_{s,a,b} = m_{s,a,b}/(L1 h)` with integer `m_{s,a,b}`. Hence `|Delta| < 1/(50h)` iff `50 |m_{s,a,b}| < L1`, an exact dichotomy on integers; the threshold is `|m| <= floor((L1-1)/50)` versus `|m| >= ceil(L1/50)`, and `floor((L1-1)/50)+1 = ceil(L1/50)` (verifier [D]). No approximation is involved. `[]`

**Proposition C (`(FEAT)` on `R_W`; proved here from L5-L7).** *For every `(S,g) in R_W` and every `u >= 3`, `(FEAT)(S,g;u)` holds.*

*Proof.* Lemma A gives `L >= 18`. If the pair is non-tiny, Lemma B gives `|Delta_{s,a,b}| >= 1/(50h)` for some entry, and Lemma B50 ([full-read-bl-rw-506.md](full-read-bl-rw-506.md) Section 3, audited) gives `Phi_BND,sab/T_B >= kappa M(S,g)` there (it uses `M <= 6125 L/h^4` from `(I-ln2) = ln2 < 7/10`, `T_B <= L`, and `L >= 18`); hence `(FEAT)`. If the pair is tiny then `(S,g) in R_W^{tiny}`, which is empty (L7: e9word Theorem EMPTY-TINY-E2 for `e >= 2` and Section 4.3 corollary for `e = 1`; the audit confirms the ambient proof for every `d,e` and sub-case (i)/(ii)/(iii)); the statement is vacuously true. `[]`

Note that L7's theorem assumes only `S` primitive, order-1 equality, `gamma_Let < 1/(250 sqrt L)` and `max|Delta| < 1/(2h)`, all implied by membership in `R_W^{tiny}` (`1/50 < 1/2`), so no `E_9`, `g`-primitivity or `C_506`-specific hypothesis is missing. The e9word audit's repairs R-E1-R-E3 are textual (import label, notation, shipped-verifier coverage); none touches EMPTY-TINY-E2.

### 3.2 The complement classes (A)-(C)

**Proposition D (`(FEAT)` in the Theorem R universe; proved here from L4, L5, L8).** *Let `L >= 18`, `u >= 3`, `S in C_506` with `L < h < 2L`, and let `g` be primitive of length `L`. Then `(FEAT)(S,g;u)` holds.*

*Proof.* By Lemma A the wholeread `R_W` (with its `L >= 18` clause) and the rw `R_W` define the same class in this universe. If `(S,g) in R_W`, apply Proposition C. Else at least one of the following holds by the definition of `R_W`: `p(S) != p(g)` (class (A)); some `|Delta_{s,a,b}| >= 1/h` (class (B)); or `gamma_Let >= 1/(250 sqrt L)` (class (C)). Wholeread Section 7.1 (class (A); the section header carries the `L >= 18` scope of repair R2), Section 7.2 (class (B) at `>=1/h`), Section 7.3 (class (C)) give `(FEAT)` in each case, modulo the imports of that note. `[]`

The three classes cover the complement of `R_W` exactly (not merely jointly): `R_W` is the conjunction of order-1 equality, the letter bound and all `|Delta| < 1/h`, so its complement is the disjunction of the three negations. The wholeread note records this in Section 8; verifier [C] checks the equivalence on all binary pairs at small `(L,h)` as a finite instance.

### 3.3 Theorem R transfer

**Proposition E (weak soundness, `L < h < 2L`; proved here from L3 and D).** *Let `L >= 18`, `B >= h`, `u >= 3`, `S in C_506` with `L < h < 2L`, `g` primitive of length `L`, and `n >= 2^60 N*(B,L,2^-u)`. Then `Pr_S[Psi_W accepts g] <= 2^-u`.*

*Proof.* Proposition D gives `(FEAT)(S,g;u)`; Theorem R (L3, wholeread Section 6, audited PASS modulo (I1)-(I5)) gives the conclusion at `n >= C_W N*` with `C_W = 2^60`. `[]`

Theorem R's hypotheses are exactly: `L >= 18`, `S in C_506`, `L < h < 2L`, `B >= h`, `g` primitive, `n >= C_W N*`; Proposition D supplies `(FEAT)` for these, and the note's Section 5.1 supplies `D_B > 0` for primitive `g` (via the distinct-`(L-1)`-mer criterion (I8)), needed for the `M = D_B` case. No further transfer step is hidden: Theorem R is the only probabilistic step, and it was re-derived independently in the wholeread audit.

### 3.4 Small `L`, `h >= 2L`, and the general-`delta` form

**Proposition F (all `L`, weak form).** *Let `Psi_W` be as in L0. Then for `2 <= L <= 17` the weak clauses hold at `(C_G, C_0) = (10^6, 2^44)` (I6). For `L >= 18` they hold at `(3*10^7, 2^60)`. Hence for all `L >= 2` the weak form holds at `(3*10^7, 2^60)` for `L < h < 2L`.*

*Proof.* The first sentence is (I6) (guard3 Proposition 3.3, imported audited: `Psi_{L-1}` is deterministic `O(nL)` and satisfies both weak clauses unconditionally). The second combines L2 (completeness) with Proposition E (soundness); `2^60 >= 2^44`. `[]`

**Corollary F+ (all `h > L`, weak form; proved here from F and L11).** *Let `Psi_G` be the conjunction of `Psi_W` with the letter-count variance test of [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Proposition 3.2. Then `Psi_G` is deterministic, `O(nL)`, uses neither `h` nor `B`, and at `C_G = 2^28`, `C_0 = 2^65` (general `delta`; `2^60` integer-exponent form) satisfies the completeness clause and the weak soundness clause for every `|S| > L`.*

*Proof.* Both factors are deterministic `O(nL)` and length-blind. Completeness: `Psi_W` at `C_G = 3*10^7` (L2), the variance test at `2^28` (L11); `max(3*10^7, 2^28) = 2^28` (verifier [A]). Soundness, fixed `g`: if `L < h < 2L` use `Psi_W` (Proposition F) at `2^60` (or `2^65`); if `h >= 2L` use the strong form of `(GUARD)` for `Psi_long` (L11, superseded: guard2 Proposition 3.2's variance inputs are refuted under the contiguous model, [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8; that note supplies the `h >= 2L` half, audited, at `C_0 = 2^200`/`2^205`). The old `max(2^65, 2^28) = 2^65` constant is therefore not current at that scope; with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` for `Psi_long` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness). The weak-form `L < h < 2L` result of this note is unchanged. Completeness of the conjunction: wholeread failure `<= (3/4)2^-u` (components `2^{-(u+1)}` and `2^{-(u+2)}`), guard2 failure `<= 16e^{-14u} <= (1/4)2^-u` for `u >= 3` (`e >= 27/10`), total `<= 2^-u` (verifier [I]). `[]`

The general-`delta` form `C_0 = 2^65` uses (I7) (guard3 Corollary 3.4c, audited; it is conditional on `X2'`, a proved lemma of the composition at audited scope) exactly as in wholeread Section 9: at `u = ceil(log2(1/delta)) + 2`, `25*2^60 <= 2^65` and `2^-u <= delta/4`.

## 4. The guard theorem the composition can cite

**Theorem GC (weak whole-read guard, `L < h < 2L`; proved here from audited imports).** *There is a deterministic test `Psi_W(Y_1..Y_n, g, u)` (`|g| = L`, neither `h` nor `B` used), worst-case `O(nL)` word-RAM for `n >= 1` including preprocessing and output, such that for all `L >= 2`, `B >= L`, integers `u >= 3`, `S in C_506` with `|S| <= B`, and every length-`L` word `g`:*

- **(completeness)** *if `|S| = L`, `g` a rotation of `S`, and `n >= 3*10^7 L(u + ln L)`, then `Pr[Psi_W accepts g] >= 1 - 2^-u`;*
- **(weak soundness)** *if `L < |S| < 2L` and `n >= 2^60 N*(B,L,2^-u)`, then `Pr[Psi_W accepts g] <= 2^-u`; for general `0 < delta <= 1/8`, `n >= 2^65 N*(B,L,delta)` suffices.*

*Constants:* `C_G = 3*10^7`, `C_0 = 2^60` (integer-exponent form) / `2^65` (general `delta`); verifier-side completeness constant `c_10 = C_G/10^-8 = 3*10^15` using `N*(B,L,2^-u) >= 10^-8 L(u+ln L)` (I1); `C_{0,10} = 2^65` is the general-`delta` verifier constant, conditional on the strong form for `(P-sound)`; in the integer-exponent form `2^60` suffices. Both `125*2^65 < 2^4148` and `125*3*10^15 < 2^4148` (verifier [A]), so a branch with these constants fits the composition budget `C = 2^4149` (L13; `ceil(2^4148 N*) <= 2^4149 N*` since `N* >= 1`).

**What this does and does not certify.** It supplies the completeness-verifier half on `H_10 = {S : |S| = L}` at `c_10 = 3*10^15`, given a decoder that outputs a rotation of `S`; the existing `X10'` subclasses supply decoders only on their classes. It also supplies, for each fixed candidate `g`, the rejection of `(S,g)` for every longer truth `S` at the `N*` scale. It does **not** certify `(P-sound)` for a branch whose emitted candidate depends on the data: that event is a union over candidates, and the weak form is per candidate. The strong form (Section 5) is the clean sufficient statement, and it is open for `L < h < 2L`. Therefore `X10'` is not discharged, `U_aud'''` and `C = 2^4149` are unchanged, and no tag is upgraded by this note.

## 5. The strong (uniform) form: statement and status

**Strong form for `L < h < 2L`.** *For every `S in C_506` with `L < |S| < 2L`, every `B >= |S|`, every `u >= 3`, and `n >= C_0 N*(B,L,2^-u)`,*
```
Pr_S[ exists length-L g : Psi_W accepts g ] <= 2^-u.
```

**Status: OPEN.** What is known:
- `h >= 2L`: **superseded.** It was claimed in the strong form by guard2 Proposition 3.2 at `C_G = C_0 = 2^28` (imported audited at the time), but that proof's variance inputs are refuted under the contiguous-window model ([full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) Section 8). The `h >= 2L` half is now supplied for `Psi_long` by that note (new, independently audited) at `(2^29, 2^200)`/`2^205`; with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness).
- `L < h < 2L`: only the weak form (Theorem GC) is proved. The obstruction is the union bound: per-candidate exponents are `Theta(u)` at the `N*` scale (constant in `L`), while there are `4^L` candidates; the union costs `2L` in the exponent (guard3 Section 6.4; guard note Section 4.4; composition3 audit Section 4.2). An absolute constant cannot absorb it: `4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075` (verifier [E]), so even the composition's `2^4149` covers the union only for `L <= 2074`. The `2074` comparison is bookkeeping, not where the union bound fails: it says only that the final constant `2^4149` cannot absorb a factor `4^L`. The per-candidate coefficient `A = 2^60*10^-9*ln2/6 > 10^8` is independent of `L`, so the union-bound strategy closes for `L` of order `10^8 u` and fails only for all sufficiently large `L` because `A` is fixed (verifier [H]).
- No counterexample to the strong form is constructed, and no lower bound against it is proved. The guard note's obstructions are for named guard classes, not for all `O(nL)` tests. Guard2 Theorem A shows pairwise separation at `C(delta) N*` for every pair with `q_S != q_T`, so the obstruction is composite/candidate-uniform, not pairwise.

The strong form is exactly equivalent to deciding `h = L` against `h > L` at the `N*` scale with error `2^-u` uniformly over `C_506` (guard note Section 4.2). Proving it would make tags 7, 8, 11 `(P-sound)` at `C_0 = 5 max(C_0^{slice}, C_0^g) <= 2^68` (guard2 Section 5 mechanism, imported), keeping their home classes; `U_aud'''` and `C = 2^4149` would still be unchanged and `X10'` would still need `(P-complete)` on `H_10` beyond `H_V u H_ACAG^bal`.

## 6. Exactly which status lines elsewhere change

Only status lines that the proved weak form actually moves are listed. This packet (R-D) refreshes the top Status line of `rw`, `wholeread`, `guard`, `guard4`, `guard5`, `length-guard` and `stable` only; it does not edit their bodies or verifiers. The refresh record is at the end of the list.

1. [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md): Status line and Section 0 "Residual and verdict" bullet (`(GUARD)` for `L<h<2L` stays OPEN), Section 8 verdict, and the ledger Result line: `(GUARD)` weak form now **proved** (Theorem GC); strong form unchanged **OPEN**.
2. [full-read-bl-rw-506.md](full-read-bl-rw-506.md): Status line (`(GUARD)` for `L<h<2L` stays OPEN), Section 6 Verdicts, Section 9 Limitations, ledger: same change for the status line only; **`R_W^{tiny}` emptiness is not recorded in rw's status line** (the e9word status line records it), and the `B50`/emptiness alignment is now done.
3. [full-read-bl-rw-tiny-506.md](full-read-bl-rw-tiny-506.md): Status and ledger (`e>1` open for sub-case (i), (ii)/(iii) open): sub-case (i) closed by COLLAPSE (wplus/stable, already recorded in the status line); (ii)/(iii) now empty by e9word (EMPTY-TINY-E2); remaining-range statements superseded.
4. [full-read-bl-rw-tiny2-506.md](full-read-bl-rw-tiny2-506.md): Status and ledger (`d>=10` open): superseded by COLLAPSE (already recorded in the status line).
5. [full-read-bl-rw-tiny3-506.md](full-read-bl-rw-tiny3-506.md): Status and Section 6-7 remaining ranges: the remaining ranges are now empty (e9word EMPTY-TINY-E2); the sufficient conditions `(LET)/(BND)/(LIN)` remain valid but are no longer needed for closure.
6. [full-read-bl-rw-tiny4-506.md](full-read-bl-rw-tiny4-506.md): Status and ledger (`d >= 11` open): superseded by COLLAPSE.
7. [full-read-bl-wplus-506.md](full-read-bl-wplus-506.md): Status line and Section 6 bullets (sub-cases (ii)/(iii) open; `(GUARD)` OPEN): the `(GUARD)` weak form is now proved; sub-cases (ii)/(iii) empty by e9word.
8. [full-read-bl-stable-506.md](full-read-bl-stable-506.md): Status/Claim table last rows and Section 8 (remaining range open): the remaining range is empty by e9word; the matrix shadow's `(FEAT)`-route obstruction is superseded (the shadow is unrealizable, e9word Section 3).
9. [full-read-bl-e9word-audit-506.md](full-read-bl-e9word-audit-506.md): Section 5 items 1-3 (B50/`(I-W)` alignment, complement classes, Theorem R transfer) are now supplied by Section 3 of this note; item 4 (strong form) remains open. The audit itself is unchanged; it listed them as the remaining chain.
10. [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md): Section 8 last bullet and ledger Recommended-next-packet (i)/(ii) ("reconciliation packet ... explicitly not claimed here"): the reconciliation is now done in the weak form; its own repairs R-E1-R-E3 are applied on `origin/optimal-noisy` (e9fix).
11. [full-read-bl-guard-506.md](full-read-bl-guard-506.md): Section 0 bullet `(GUARD): OPEN`, Section 4.5 verdict and Section 6: weak form proved for `L<h<2L`; the `(GUARD)` with strong soundness remains OPEN, so the statement that `X10'` is not discharged stands.
12. [full-read-length-guard-506.md](full-read-length-guard-506.md): Section 6.1 `(GUARD) - OPEN` and the status/ledger: the weak form is now proved for all `h != L` by the conjunction `Psi_G` of Theorem GC with guard2 Proposition 3.2, the strong form remains open exactly for `L < h < 2L`.
13. [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md): its own `h >= 2L` claims do not change; its status line `(GUARD) for L < h < 2L stays OPEN` and the remark that the weak form for all `h != L` would follow are superseded in the weak form only (the remark is now unconditional).
14. [full-read-bl-guard3-506.md](full-read-bl-guard3-506.md), [full-read-bl-guard4-506.md](full-read-bl-guard4-506.md), [full-read-bl-guard5-506.md](full-read-bl-guard5-506.md), [full-read-bl-hierarchy-506.md](full-read-bl-hierarchy-506.md), [full-read-bl-mi-506.md](full-read-bl-mi-506.md), [full-read-bl-mi-truescale-506.md](full-read-bl-mi-truescale-506.md), [full-read-bl-estar-506.md](full-read-bl-estar-506.md): each status line `(GUARD) for L < h < 2L ... OPEN` (or `... stays OPEN for L >= 11857`) is superseded by `weak (GUARD) for L < h < 2L proved by full-read-bl-guard-close-506.md (audited, with repairs); strong form open`; this packet refreshes guard4 and guard5 only. Their own soundness/obstruction results are unchanged; guard3's `MI` route, guard5's studentized `MI*` route, and guard4's `E*`-emptiness route are no longer needed for the weak form (they remain valid partial results).
15. [composition3-promise-506.md](composition3-promise-506.md) and [x9-word-soundness-506.md](x9-word-soundness-506.md): **no change**. `X10'` remains open (it needs `(P-sound)` for the branch and `(P-complete)` on `H_10`), `U_aud'''` and `C = 2^4149` are unchanged, and no tag is upgraded.

**Refresh record (R-D, this packet).** Refreshed top Status lines: `rw`, `wholeread`, `guard`, `guard4`, `guard5`, `length-guard` (weak form) and `stable` (weak form; the shadow question of Section 7 is recorded as answered negatively by the audited e9word note: the shadow is not realizable by words). Already carrying update lines before this packet: `e9word`, `stable`, `rw-tiny`, `tiny3`, `tiny4` (and `tiny2` where relevant). `rw`'s status line does **not** record `R_W^{tiny}` emptiness (correcting item 2). Not edited in this packet: `wplus` (its Section 6 still calls (ii)/(iii) open), `guard2`, `guard3`, `hierarchy`, `MI`, `truescale`, `estar`.

## 7. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard_close.py` (standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; no randomness; no floating point in any decision; about 23 s). It checks: [A] the constant arithmetic of the chain (`C_G=3*10^7 >= 10^6`, `2^60 >= 2^44`, `25*2^60 <= 2^65`, `2^28 >= 3*10^7`, `125*2^65 < 2^4148`, `125*3*10^15 < 2^4148`, `2^4148+1 <= 2^4149`, `1/50 < 1/2`, `98/225 > 1/250`, `35*6125=214375` and `1/535937500 > 10^-9`, `8750*(7/10)=6125`, `10^8*3*10^7=3*10^15`); [B] the exact `R_W` range transition `225^2*11856 <= 24500^2 < 225^2*11857`, `11856 >= 18`, and `(196/225)(1/h) > 98/(225L)` for `h<2L` on a grid; [C] all binary pairs at `L=2..5`, `h=L+1..2L-1` (`34720` pairs), checked exactly: `in R_W` iff not (order-1 differs or some gap `>=1/h` or letter-large), the exact tiny/non-tiny partition, `|m|<L1/50` implies `m=0` when `L1<=50`, COLLAPSE's conclusions (`S_{i+L}=S_i`, period `d`, non-primitive `S`) on every tiny `R_W` pair, and no primitive-`S` tiny `R_W` pair; [D] the exact integer threshold `floor((L1-1)/50)+1 = ceil(L1/50)` and the `m`-space partition for `L1<=500`; [E] the `2L` union cost against the fixed constant (`4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075`) and the trivial tiny/non-tiny partition of every rational `Delta`; [F] `16L <= 2^L` for `L=8..5000`; [G] the repaired constant labels (`2^60 <= 2^65`, and `2^65/10^8 >= 2*3*10^7`); [H] the `2074` bookkeeping (`4^L = 2^(2L)`, the exact powers, and the `L`-independent per-candidate coefficient `2^60*10^-9*ln2/6 > 10^8` using `ln2 > 2/3`); [I] the two-factor completeness union bound (`2*(10/27)^14 < 1`, `16*(10/27)^42 <= (1/4)2^-3`, and `(3/4)2^-u + (1/4)2^-u = 2^-u`).

Recorded output 2026-12-12:

```
[ok] [A] C_G=3*10^7 dominates the small-L import C_G=10^6
[ok] [A] C_0=2^60 dominates the small-L import C_0=2^44
[ok] [A] general-delta shift: 25*2^60 <= 2^65 (guard3 Cor 3.4c)
[ok] [A] all-h conjunction: max(3*10^7, 2^28) = 2^28
[ok] [A] 125*C_0=125*2^65 < 2^4148 (composition budget)
[ok] [A] 125*c_q=125*3*10^15 < 2^4148 (composition budget)
[ok] [A] ceil(2^4148 N*) <= 2^4149 N* for N* >= 1
[ok] [A] R_W^{tiny} (1/(50h)) is inside the PER threshold (1/(2h))
[ok] [A] e9word dichotomy bound 98/225 exceeds 1/250
[ok] [A] B50 denominator: 35*6125 = 214375
[ok] [A] B50 at the threshold: 1/535937500 > 10^-9 = kappa
[ok] [A] cap 8750*(7/10) = 6125 from ln2 < 7/10
[ok] [A] implied branch constant c_q = C_G/10^-8 = 3*10^15 (N* >= 10^-8 L(t+ln L))
[ok] [B] exact transition: 225^2*11856 <= 24500^2 < 225^2*11857
[ok] [B] L > 11856 lies in the Theorem R range L >= 18
[ok] [B] h<2L: (196/225)(1/h) > 98/(225L) on the grid L<200
[ok] [C] finite binary pairs: in R_W iff not (order-1 differs or gap>=1/h or letter-large)
[ok] [C] finite binary pairs: R_W = tiny (all gaps < 1/(50h)) disjoint-or non-tiny
[ok] [C] finite binary pairs: non-tiny R_W has some |Delta| >= 1/(50h)
[ok] [C] finite binary pairs: tiny R_W with L1<=50 has all Delta = 0 (Lemma Q quantum)
[ok] [C] finite binary pairs: every tiny R_W pair has S_{i+L}=S_i, period d, non-primitive S
[ok] [C] finite binary pairs: no primitive-S tiny R_W pair (finite instance of EMPTY-TINY)
    NUMERIC-INT pairs checked=34720 R_W=24 tiny=24 primitive-tiny=0
[ok] [D] exact partition in m-space: 50|m|<L1 iff |m|<L1/50, threshold floor((L1-1)/50)+1=ceil(L1/50)
[ok] [E] 4^2074 = 2^4148 < 2^4149
[ok] [E] 4^2075 = 2^4150 > 2^4149
[ok] [E] a 2L union exponent is unbounded in L while the composition constant is fixed
[ok] [E] tiny/non-tiny are an exact partition of every Delta
[ok] [F] 16L <= 2^L on L=8..5000 (the induction proof is in the notes)
[ok] [G] C_{0,10}=2^65 is conservative: the integer-exponent value 2^60 is no larger
[ok] [G] C_{0,10}=2^65 dominates twice the verifier constant 3*10^7 in N* units
[ok] [H] 4^L = 2^(2L)
[ok] [H] 2074 bookkeeping: 4^2074 = 2^4148 < 2^4149 < 2^4150 = 4^2075
[ok] [H] per-candidate coefficient A = 2^60*10^-9*ln2/6 > 10^8 (ln2 > 2/3), L-independent
[ok] [I] 2*(10/27)^14 < 1 (the slack improves with u, using e >= 27/10)
[ok] [I] 16*(10/27)^42 <= (1/4)*2^-3 (guard2 failure at u=3)
[ok] [I] (3/4)2^-u + (1/4)2^-u = 2^-u, so the conjunction completeness holds

OK: all guard-close checks passed
```

The computations are evidence for the finite instances and exact constant identities in the listed ranges; the all-parameter statements are the propositions in Section 3, built from the imported audited theorems listed in Section 2.1.

## 8. Import ledger and limitations

**Imports, each at its audited stated scope.**

| Import | Source | Audit |
|---|---|---|
| `Psi_W`, `Phi` components, `(FEAT)`, `R_W` | [full-read-bl-wholeread-506.md](full-read-bl-wholeread-506.md) Sections 1-2, 5.2, 8 | [full-read-bl-wholeread-audit-506.md](full-read-bl-wholeread-audit-506.md): PASS with textual repairs R1-R4, applied |
| Theorem R (`C_W=2^60`, `kappa=10^-9`) | wholeread Section 6 | same audit: PASS |
| Completeness `C_G=3*10^7`, runtime `O(nL)` | wholeread Sections 3-4 | same audit: PASS |
| Classes (A)-(C) `(FEAT)` | wholeread Section 7 | same audit: PASS with repairs R2, R3 |
| `R_W`, `R_W^{tiny}`, Lemma Q, Lemma B50, Lemma D>0 | [full-read-bl-rw-506.md](full-read-bl-rw-506.md) Sections 1-3, 6 | [full-read-bl-rw-audit-506.md](full-read-bl-rw-audit-506.md): PASS with repairs R1a-R6c, applied |
| `(I-W)` `W_block>=1/h` | [full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) Lemma 4.1 | guard4 audit/re-audit: PASS |
| `(I-E9int)` (not used in the closure proof) | guard4 Lemma 4.3 | guard4 audit: PASS |
| `(I-ln2)` `ln2<7/10` | rw verifier [A] (atanh series with geometric tail) | finite exact bracket, audited |
| `(I6)` small `L` | [full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) Proposition 3.3 | guard3 audit: PASS |
| `(I7)` exponent shift | guard3 Corollary 3.4c (conditional on the proved lemma `X2'`) | guard3 audit: PASS at that scope |
| `h>=2L` strong form `2^28` | [full-read-bl-guard2-506.md](full-read-bl-guard2-506.md) Proposition 3.2 | guard2 audit/re-audits: PASS after repairs |
| `EMPTY-TINY-E2` and `e=1` corollary | [full-read-bl-e9word-506.md](full-read-bl-e9word-506.md) Sections 4.2-4.3 | [full-read-bl-e9word-audit-506.md](full-read-bl-e9word-audit-506.md): PASS with repairs R-E1-R-E3, no claim refuted; applied on `origin/optimal-noisy` (e9fix) |
| `(GUARD)` statement | [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 6.1 | [full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md): audited |

**No new axiom** is introduced: every import is a theorem of an audited note, and the only probabilistic ingredient is Theorem R (L3).

**Limitations.**

- This note is independently audited (`full-read-bl-guard-close-audit-506.md` at `c6fed553`: PASS with repairs R-A to R-E, applied here). Its result is a reconciliation: it is as strong as the weakest audited link, and it inherits every scope condition of the imports (in particular `(I-W)`, `(I-ln2)`, `(I6)`, `(I7)` and Theorem R's `(I1)-(I5)`).
- The weak form is per fixed candidate. It is a candidate verifier, not a length decision; `X10'` is not discharged. The strong form for `L < h < 2L` remains open.
- The e9word audit's repairs R-E1-R-E3 are applied on `origin/optimal-noisy` (e9fix); they are textual/coverage repairs and do not change EMPTY-TINY-E2 (the audit's verdict). If a later repair changed that theorem, L7 and Proposition C would need re-checking.
- No lower bound, no milestone completion, no Lean claim. Exactly `eps = 1/20`.

## 9. Failed approaches (recorded)

- *Strong form by a union bound over the `4^L` candidates.* Per-candidate exponents are `Theta(u)` at the `N*` scale; the union costs `2L` in the exponent, and an absolute constant cannot pay it for all `L` (`4^2075 > 2^4149`, verifier [E]). The `2074` comparison is bookkeeping, not the failure point: the per-candidate coefficient is `> 10^8` and `L`-independent, so the union bound closes for `L` of order `10^8 u` (Section 5, verifier [H]). This is the guard3 Section 6.4 proof-technique gap, not an impossibility.
- *Closing the residual by `E*`-emptiness (guard4 route).* `E*`-emptiness is a labelled conjecture for `L >= 11857`; the e9word route instead proves `R_W^{tiny}` empty, bypassing `E_9` template analysis.
- *Closing it by MI (mutual information).* MI-9 is only conditional off `E_9` (Theorem S), and the MI certified-scale family is outside `R_W`; no direct translation to `(FEAT)` was proved.
- *The letter-mean bypass as a uniform closure.* The wplus note's Proposition LETCEIL proves the untruncated letter route stops at `L <= 30605` via `h >= L` alone (exact integer threshold `30609` for `h > L`), and its Proposition ZSIG0 proves the letter-mean signal is exactly zero under all-zero gaps; so the letter route cannot close large `L`.
- *The stable note's matrix-shadow obstruction as a barrier.* The e9word note shows the shadow violates the elementary word symmetry `C_X(r*)=C_X(r)^T` at 16/20 residues, and the symmetry-plus-orbit argument empties every tiny pair; the obstruction is to the pair-lag route only, not to the class.

## Ledger

- **Question.** Put the whole-read length-guard pieces together (#506 milestone 2, exactly `eps=1/20`, scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)) and state exactly what `(GUARD)` for `L < h < 2L` is now: write the chain from `Psi_W` to the weak form used by the composition (`U_aud'''`, `C = 2^4149`), prove or refute each missing link (B50/`(I-W)` alignment, complement classes (A)-(C), Theorem R transfer), state the strong form separately, and if the weak form closes give the guard theorem the composition can cite and the status lines that change.
- **Result.** **Weak form `(GUARD)` for `L < h < 2L` PROVED; strong form OPEN; `X10'` unchanged.** `Psi_W` is deterministic `O(nL)`, length-blind, complete at `C_G = 3*10^7`, and weakly sound with `C_0 = 2^60` (integer exponent) / `2^65` (general `delta`): `R_W` implies `L >= 11857 >= 18` via `(I-W)`; `R_W` splits exactly into non-tiny (Lemma B50 gives `(FEAT)`) and `R_W^{tiny}` (empty by e9word EMPTY-TINY-E2 + the `e=1` corollary, audited PASS); the complement of `R_W` is classes (A)-(C) (wholeread Section 7); Theorem R then gives the per-candidate bound. Conjoined with guard2's variance test (`h >= 2L`, strong, `2^28`), the weak form holds for all `h > L` at `C_G = 2^28`, `C_0 = 2^65`. The verifier-side completeness constant `c_10 = 3*10^15` and the general-`delta` verifier constant `C_{0,10} = 2^65` (conditional on the strong form; `2^60` integer form) satisfy `125 max(C_0,c_10) < 2^4148`, so `U_aud'''` and `C = 2^4149` are unchanged. The strong form (`exists g`) fails to follow because the `4^L` union costs `2L` in the exponent; no counterexample and no lower bound.
- **Epistemic class.** Reconciliation proof from independently audited notes (each import labelled in Section 8), plus exact finite arithmetic (Section 7). Independently audited (`full-read-bl-guard-close-audit-506.md` at `c6fed553`: PASS with repairs R-A to R-E, applied here). No new axiom. No Lean, no milestone claim, no general lower bound.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; the audited imports of Section 8 at their stated scopes; `N*` as in composition3; `B >= |S|` in the soundness clause.
- **Evidence.** Proofs in Sections 2-5; `verify_506_full_read_bl_guard_close.py` recorded in Section 7; the independent audit `full-read-bl-guard-close-audit-506.md` at `c6fed553` (PASS with repairs R-A to R-E, applied); the source notes and audits listed in Section 2.1 (wholeread audit PASS incl. Theorem R; rw audit PASS; e9word audit PASS with R-E1-R-E3, applied; guard2/guard3/guard4 audits).
- **Failed approaches.** Strong form by candidate union bound (2L exponent, not payable by any absolute constant); `E*`-emptiness route (conjecture for `L >= 11857`); MI route (conditional off `E_9`, family outside `R_W`); letter-mean uniform bypass (capped at `L <= 30605` via `h >= L`, zero mean signal under all-zero); the stable matrix-shadow obstruction (shadow unrealizable by word symmetry; class emptied by the e9word argument).
- **Recommended next packet.** (i) Done: the independent audit of this reconciliation is `full-read-bl-guard-close-audit-506.md` at `c6fed553` (PASS with repairs R-A to R-E, applied). (ii) Done: the e9word repairs R-E1-R-E3 are applied on `origin/optimal-noisy`. (iii) Strong form for `L < h < 2L`: prove candidate uniformity (chaining/covering over the `4^L` candidates, or a composite lower bound), or construct a certified obstruction; this is the only item between the weak form and `X10'`. (iv) If the strong form lands, re-check the tag upgrades (7, 8, 11) at `C_0 = 5 max(C_0^{slice}, C_0^g)` and the `X10'` `(P-complete)` obligation on `H_10`.
- **Branch and commit.** Branch `research/506-s50-gcfix-20261212`, based on `origin/research/506-s50-guardrec-20261212` with `origin/optimal-noisy` merged in; the audit repairs R-A to R-E and the R-D status refreshes are applied here. Not merged; no GitHub post.
