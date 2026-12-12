# Independent audit of the `E*`-inhabitation note estar (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit, not the author's note. Overall verdict: PASS with repair (textual/verifier-evidence repairs only; no statement in Theorems 1–2 or the Corollary is refuted, and no load-bearing mathematical repair is needed).** Session 50, 2026-12-12, branch `research/506-s49-esaudit-20261212`, based on `origin/optimal-noisy` at `9d582c0e`. Audited packet, read out of the object store (off-branch files cited by branch and commit, not linked): `docs/research/full-read-bl-estar-506.md` at `35488e54` (blob `3ac425bd`) and `docs/research/verify_506_full_read_bl_estar.py` at `fec3f65a` (blob `744a43ac`) of `origin/research/506-s49-estar-20261212`. I wrote none of it. Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no merge into `main`, no GitHub post, no milestone claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used at their stated scope:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope lock);
[full-read-bl-guard4-506.md](full-read-bl-guard4-506.md) on `origin/optimal-noisy` (`E*` in Section 0; `Psi_2` in Section 2; population identities in Sections 4.1–4.2; defect family and Section 5.4 in Section 5; Corollary 6.4; `(E*-emptiness)` in Section 8.1), with [full-read-bl-guard4-audit-506.md](full-read-bl-guard4-audit-506.md) and [full-read-bl-guard4-reaudit-506.md](full-read-bl-guard4-reaudit-506.md) (the `Miss` `b+2` repair; the `18 <= L <= 11856` range);
[full-read-bl-guard3-506.md](full-read-bl-guard3-506.md) (Proposition 5.1: the distinct-`(L-1)`-mer de Bruijn-cycle argument at its source);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (Lemma 1.1: singleton fibre at `h = L`);
[full-read-bl-mi-506.md](full-read-bl-mi-506.md) and its verifier on `origin/optimal-noisy` (Section 6.3 template, provenance check only);
[composition3-promise-506.md](composition3-promise-506.md) (Definition P/V, `C_506`, `N*`, `X5` items 1–4, in particular `X5(1)` monotonicity and `X5(2)` with `c_B = 1/52500`).

Companion finite verifier:
[verify_506_full_read_bl_estar_audit.py](verify_506_full_read_bl_estar_audit.py)
(standard library and `fractions.Fraction` only; exact integer/Fraction arithmetic; imports nothing from the shipped verifier; no randomness, no floating point in any decision). Recorded output is in Section 5.

Labels: **proved** (argument re-derived here or in the audited note and checked line by line), **imported** (proved in a named accepted note at its stated scope), **verified finite** (exact bounded computation in the companion verifier), **finding** (audit observation), **open**. Decimal printouts in the verifier output are labelled `NUMERIC-INT` and are exact fractions/integers.

## 0. Verdict summary

| Item (packet) | Verdict | One-line reason |
|---|---|---|
| 1. Template and all-`a` claims (`E_9`, `Delta_{s<=8}=0`, `W_block`, primitivity, `C_506`) | **PASS with repair** | Every statement is true for all `a >= 2` (proofs re-derived in Sections 1.2–1.5; finite checks in verifier [B][C][C2]); repair R1 only: the shipped verifier's printed order-10 message overstates its two order-10 assertions (Section 4). |
| 2. Membership in `E*` at `a_0` and all `a >= a_0`, exact `a_0, L_0` | **PASS** | Every guard4 condition rechecked with guard4 constants; `a_0 = 447556`, `L_0 = 219302440` re-solved independently (Section 2). |
| 3. Lag-10 gap and rejection at `n >= 5*2^40 N*`; no `Psi_2`-accepts claim | **PASS** | Gap `-1/(490a(a+1))` re-derived; threshold/Bernstein/`X5(2)` chain exact; the note explicitly leaves `Psi_2` acceptance at the true scale open (Section 3). |
| 4. Labels/status; shipped-verifier reproduction; clean merge | **PASS with repair** | Shipped output reproduced byte-identically; branch is a fast-forward over the current `origin/optimal-noisy`; repairs R1–R3 are textual/verifier-message only, including one exact counterexample to an unqualified shorthand sentence (Section 4). |

No `FAIL` item arises, so no counterexample to a load-bearing statement of the note exists in this audit. The single exact counterexample below (R2) refutes only an unqualified reading of a non-load-bearing contrast sentence in estar Section 7(i).

## 1. Item 1: the template and the all-`a` claims

Notation as in estar Section 2: `M0 = 490`, `Q` the length-490 `{A,C}` template, sites `q1 = 20` (`A`), `q2 = 37` (`C`), `P` the swap at the sites, `S_a = Q^a P`, `g_a = Q^(a-1) P` for `a >= 2`.

### 1.1 Finite template (Lemma T rechecked; verifier [B], [B]-provenance)

Rebuilt from scratch: `|Q| = 490`, counts `242A/248C` for both `Q` and `P`, `P` differs from `Q` exactly at `{20,37}`, `q2 - q1 = 17`, sites at distance `>= 9` from both block ends (common 9-prefix/9-suffix), and `Q[q1+t] = Q[q2+t]` for `1 <= |t| <= 9`. Marker `K = Q[54:78]` (also in `P` at 54) occurs in `QQ, QP, PQ, QPQ` only at starts `54 mod 490`, with `[54]` the only start `< 490` (the audit verifier also finds `PP` aligned; `PP` never occurs in `S_a, g_a` and is unused). Per-block attributed `k`-mer counters are identical for `Q` and `P` against either following block for `k = 1, 9, 10`; for `k = 11` the `P`-first-block counter differs from `Q`'s (remark only).

Provenance (non-load-bearing, but exact): parsing the MI template string out of [verify_506_full_read_bl_mi.py](verify_506_full_read_bl_mi.py) on this branch, estar's `Q` agrees with MI's `Q` outside `29..45`, agrees at offset `37`, and on `29..45 \ {37}` equals MI's `Q` shifted by `-17` — i.e. precisely the radius-8 neighbourhood overwrite estar Section 2 describes. MI's template has the swapped-mixed neighbourhoods (`Qmi[q2-s] = Qmi[q1+s]`, `Qmi[q1-s] != Qmi[q1+s]`, `s = 1..8`) and non-cancelling order-9 variations, as stated.

### 1.2 `E_9`: Lemma 3.1 re-derived

Attributing each cyclic 9-window to the block of its start: crossing windows (`o >= M0-8`) meet only the common suffix/prefix (no sites in offsets `0..7` or `M0-8..M0-1`), internal windows (`o <= M0-9`) lie in one block and meet at most one site (site distance `17 > 8` = window span). A `P`-window covering `q1` (centre `C`) has all other letters `Q[q1+t] = Q[q2+t]`, hence equals the `Q`-window covering `q2`; symmetrically for `q2`. So the attributed multiset per block is block-type independent, `C_X(w) = n F_w`, frequency `F_w/M0` for every block word. Order 1 is the equal letter counts; orders `2..8` follow by marginalisation (each `k`-window is the prefix of the unique 9-window at the same start) — and are in any case enumerated directly in verifier [C]. The proof is correct for every `a >= 2` (indeed every block count/composition); verifier [C2] checks arbitrary 3-block words against the formula.

### 1.3 `Delta_s = 0` (`s <= 8`) and the lag decomposition: Lemma 3.2 re-derived

For `t = k*M0 + s`, `1 <= s <= 9`, partitioning lag pairs by the first endpoint's offset `o`: at most one endpoint is at a site offset (site-offset differences mod `M0` are `17` and `473`, neither equal to `s`); neither-endpoint pairs contribute the common `Common_s`; first-endpoint-at-site pairs contribute `(v_j, Q[q_j+s])` with no wrap (`q_j+s <= 46`); second-endpoint-at-site pairs have origin `q_j-s >= 11`, no wrap, destination block `i+k`, and sum over all blocks by the permutation `i -> i+k`. The site sum is `Site_s(v) = sum_j [e_(L_s,v_j) + e_(v_j,R_s)]` with `L_s, R_s` site-independent by identical neighbourhoods, and `Site_s(P) = Site_s(Q)` termwise swapped — verified finite for `s = 1..9` in [B], with the offset partition (`M0-4` common offsets plus `{q1,q2,q1-s,q2-s}`) asserted. Hence every lag frequency at `t = k*M0+s` is `F_s/M0` independent of composition and of `k`. For `(S_a,g_a)`: `t = M0+s` (in `S_a`) and `t = s` (in `g_a`) give `Delta_{s,a,b} = 0` for all `s = 1..8` and all letters `a,b in {A,C,G,T}` (pairs involving `G,T` are `0 = 0`). Verifier [C2] brute-checks this attribution on all eight 3-block words for `s <= 10`, `k = 0,1,2`; [C] checks `a = 2,3,4` directly, including `s = 9` (zero gap, the Section 6.3 remark).

### 1.4 `W_block = 68/h`: Lemma 4.1 re-derived

Missing blocks have length `g0 = M0 = 490`; a length-490 window meets each offset mod 490 exactly once, so its count vector is `c(Q) = (242,248,0,0)` except `e_C-e_A` if it contains `p1 = a*M0+20`, `e_A-e_C` if it contains `p2 = p1+17`, cancelling if it contains both. The containing-start sets `I_1, I_2` each have `490` starts, `I_2` is `I_1` shifted by `17`, so `|I_1 \cap I_2| = 473` and each difference has `17` starts; mean deviation `0`, each nonzero deviation of squared norm `2`, hence `W_block = (17*2 + 17*2)/h = 68/h` for every `a >= 2`. Brute force at `a = 2,3,4` in [C] agrees (`34/735`, `17/490`, `34/1225`).

### 1.5 Primitivity and `C_506`: Lemma 4.2 and the imported criterion (I3) rechecked at its source

*(K)/(U).* A length-24 window of `S_a` (resp. `g_a`) lies in two consecutive blocks, which are only `QQ, QP, PQ` cyclically (`PP` never occurs: exactly one `P` block); by Lemma T(3) every `K` occurrence starts at `54 mod 490`. An occurrence of the string `P` forces a `K` at `start+54`, hence an aligned block start; only one aligned block is `P`, so `P` occurs exactly once in each word. A nontrivial rotation period would move that occurrence — both words are primitive for all `a >= 2`. ([C] enumerates unique-`P` and aligned markers at `a = 2,3,4`; primitivity is also checked by first-repeat search.)

*(D) Distinct `(L-1)`-mers.* The decoder proof is correct. Let `W_r` be the length-`L-1` window at `r`. Its first `K` is at offset `d = (54-r) mod 490`, fully inside since `d+24 <= 513 <= a*490-1` for `a >= 2`, so `W_r` determines `r mod 490` and hence the site-phase index sets. If `W_r` contains `p1` (the unique `C` at a site-1-phase index), `r = p1 - o1 mod h`. Else if it contains `p2` (unique `A` at site-2-phase), similarly. Else both `p1,p2` lie in the complementary arc of `M0+1` positions starting at `c = r+L-1 mod h` (representative in `[0,h)`); any `c > p1` (integer representative) puts `p1` at forward distance `>= p1+1 = a*M0+21 > M0`, impossible, so `c <= p1`, and `p2` in the arc forces `c >= p2-M0`; thus `c` lies in the `474`-interval `J = [p2-M0, p1]` with distinct residues mod 490, and `c = r-1 mod 490` recovers `c`, hence `r`. Precedence (case 1 before case 2) is harmless: decoding via `p1` is valid whether or not `p2` is also present. Verifier [C] implements exactly this decoder and recovers **every** `r` at `a = 2,3,4`, with case counts `(L-1, 17, 474)` summing to `h` — finite confirmation of each proof branch, including the wrap-exclusion.

*(I3) at its source.* Guard4 Section 5.1 (`docs/research/full-read-bl-guard4-506.md:168`) asserts the criterion in one sentence; its content is guard3 Proposition 5.1 (`docs/research/full-read-bl-guard3-506.md:583`): distinct `(L-1)`-mers give indegree=outdegree=1 and a single de Bruijn cycle. Expanded proof (rechecked here): the `L`-spectrum multiset is the edge set of the order-`(L-1)` de Bruijn graph (vertices = cyclic `(L-1)`-mers, edges = `L`-mers by prefix/suffix); distinct vertices make `S`'s closed trail a directed `h`-cycle using every edge once, and any word with the same spectrum yields an Eulerian circuit in that same graph, which is forced at every vertex (outdegree 1) up to rotation. Hence the own-length `L`-spectrum fibre is `{[S]}` and `S in C_506(L)`. Verifier [C] instantiates this at `a = 2,3`: the successor map on the `h` distinct vertices is a permutation consisting of one `h`-cycle. (Lemma 1.1 of [full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) — every length-`L` word, primitive or not, has singleton own-length fibre — covers the `g_a` remark; estar's "every primitive length-`L` word" is the weaker true form and is not load-bearing.)

**Item 1 verdict: PASS with repair** — repairs R1 (Section 4) only; the mathematical statements, including order-10 equality, are true and proved (order-10 by the same attribution with radius 9 and span `9 < 17`, estar Section 6.3; confirmed for all following-block pairs in [B]).

## 2. Item 2: membership in `E*`, exact `a_0` and `L_0`

Guard4 defines (Section 0 and Theorem S context, Section 6.1) `E*` by: `S in C_506(L)`, `L < h < 2L`, `E_9(S,g)`, `Delta_{s,a,b} = 0` for `s = 1..8`, all `a,b`, and letter gap `< 1/(250 sqrt L)`, with letter gap `lambda^2 W_block(S)` (Section 4.1). Audit against `(S_a,g_a)` for general `a >= 2`, with guard4 constants `lambda = 14/15` (from `eps = 1/20`: verifier [A] rebuilds `K`, checks `K*M = I` for `M` diagonal `59/56`, off-diagonal `-1/56`, and `lambda^2 = 196/225`):

- `S_a in C_506(L)`, primitive: Section 1.5. `|g_a| = L = 490a`, `L < h = 490(a+1) < 2L = 980a` iff `a > 1`. `L >= 18` (indeed `>= 980`) throughout. `g_a` primitive: Section 1.5 (extra; `E*` itself needs only `|g| = L`).
- `E_9` and `Delta_{s<=8} = 0`: Sections 1.2–1.3.
- Letter gap: on `E_9` the order-1 term in guard4's full expression `lambda^2[W_block + L^2 sum_a (p_a(S)-p_a(g))^2]` vanishes (`p_a(S) = p_a(g)`), so both readings of "letter gap" in guard4 Section 4.1 coincide with `lambda^2 * 68/h` here. The condition is `(196/225)*(68/h) < 1/(250 sqrt L)`.

Exact threshold solve (verifier [D], independent of the shipped binary-search-style check): squaring (both sides positive) gives `C0 * a/(a+1)^2 < 1` with `C0 = 36252160/81` exactly. Since `a/(a+1)^2` strictly decreases for `a >= 1` (`a(a+2)^2 - (a+1)^3 = a^2+a-1 > 0`), and `81(a+1)^2 - 36252160a = 81a^2 - 36251998a + 81`, the larger quadratic root (integer-sqrt of the discriminant in [D]) gives minimal `a_0 = 447556`: the inequality **fails** at `a_0-1` (squared ratio `> 1`) and **holds** at `a_0` (ratio `16224871720960/16224888728169 < 1`). Hence the letter condition holds iff `a >= a_0`, with `L_0 = 447556*490 = 219302440`, `h_0 = 219302930`, `L_0 < h_0 < 2L_0`, `gcd(L_0,h_0) = 490`, `L_0 >= 11857`. Combined with the all-`a` claims, `(S_a,g_a) in E*` for every `a >= a_0`, in particular at `a_0`; for `2 <= a < a_0` the pair satisfies every `E*` condition except the letter inequality. This refutes guard4 Section 8.1's labelled `(E*-emptiness)` conjecture for `L >= 11857` (existence at one `L >= 11857` suffices; here there are arbitrarily large such `L = 490a`).

**Item 2 verdict: PASS.**

## 3. Item 3: the lag-10 gap and rejection; no `Psi_2`-accepts claim

*Gap.* Repeating the Section 1.3 attribution at `s = 10` (site offsets differ by `17`/`473`, neither `10`; neighbours `q_j +/- 10` at offsets `10,30,27,47` are not sites): the only change is `Site_10(P) != Site_10(Q)`. With neighbours `(A,A)` at site 1 and `(C,A)` at site 2, `Site_10(Q) = {AA:2, CC:1, CA:1}`, `Site_10(P) = {AC:1, CA:2, AA:1}`, so `D = Site_10(P)-Site_10(Q) = {(C,A):+1, (A,A):-1, (A,C):+1, (C,C):-1}` (verifier [B]). Hence `C_{g_a}(10) = a*F_Q + D`, `C_{S_a}(M0+10) = (a+1)*F_Q + D`, and for every ordered pair `Delta_{10} = -D_(pair)/(490*a*(a+1))`; in particular `Delta_{10,A,C} = R_{S_a}(M0+10;C,A) - R_{g_a}(10;C,A) = -1/(490*a*(a+1)) != 0` for all `a >= 2`. ([C] checks every ordered letter pair at `a = 2,3,4`; [C2] checks the attribution on all 3-block words.)

*Mean and statistic.* For `xi_i = M(A,Y_{i,0}) M(C,Y_{i,L-10})` the two read positions are distinct, noise is independent given the clean window, and `sum_y K(y,alpha)M(a,y) = 1[a=alpha]`, so `E_{S_a}[xi] = R_{S_a}(g0+10;C,A)` and `E_{g_a}[xi] = R_{g_a}(10;C,A)`, differing by the gap above. The component uses positions `0, L-10` and `O(L)` candidate preprocessing (no `h`, no `B`); as a component of a guard it is worst-case `O(nL)` for `n >= 1`.

*Rejection at `a_0`.* With `tau = 8 sqrt(u/n)`, `d = gap10/2`: acceptance implies `|xibar - mean_S| >= gap10 - tau`. Threshold `tau <= d` iff `256u <= n*gap10^2`. By (I1) — `X5(1)` monotonicity in `B` plus `X5(2)` at `B' = h > L`: `N*(B,L,2^-u) >= h^4 u/(52500 L)` for `B >= h` — `n >= 5*2^40 N*` gives `n >= K*u`, `K = 5*2^40*h^4/(52500*L)`. Verifier [E] checks exactly at `a_0`: `K*gap10^2 = 12044384327927758585856/105056623986627675 >= 256` (so `256 <= K*gap10^2` suffices for the threshold) — value `>= 256` is the needed inequality, both asserted as exact `Fraction` comparisons. Bernstein (I2) with `Var(xi) <= (3307/3136)^2 < 4` and centred bound `<= 2` (values in `{3481,-59,1}/3136`, interval length `3540/3136 <= 2`; [A] recomputes `E[M^2|clean]` in match/cross cases as `3307/3136` and `59/3136`): denominator `8 + (4/3)d < 9`, exponent `>= n*gap10^2/36 >= K*u*gap10^2/36`; `K*gap10^2/36 >= 4/3 >= ((u+1)/u)*ln2` for `u >= 3` using `ln2 < 1` ([A]: `e > 8/3 > 2`) and `(u+1)/u <= 4/3`, so acceptance probability `<= 2^-u`. Theorem 6.2 is correct as stated, at `a_0` only — exactly the scope estar's Limitations record. (The completeness-side remark in estar Section 6.2 is the same Bernstein calculation at `s = 10` as guard4 Section 3; it is labelled there as an imported calculation with no full-guard claim, and Theorem 6.2 does not use it.)

*No `Psi_2`-accepts claim.* The status line, Section 0 (`(GUARD)` stays OPEN), Section 7 ("not decided here … might still reject at the true scale"), and Section 9 all state this correctly. `E*` membership shows only that guard4's *sufficient* lag-integrality and letter-threshold routes do not apply; the letter fluctuation scale at `n >= C_0 N*` is not analysed, and no such analysis is smuggled in. The precise meaning of "lag-9/order-10 extensions do not reject" is zero population gap (estar Section 6.3), rechecked in [B]/[C]/[C2] (`Delta_9 = 0`, order-10 equality) — see repair R3 for the shorthand.

**Item 3 verdict: PASS.**

## 4. Item 4: labels, status line, reproduction, merge; repairs R1–R3

*Labels/status.* The label list (estar Section 1, line 20) is honoured in substance: inhabitation/rejection are "proved modulo (I1)–(I3)" with (I1) `X5(2)`+monotonicity, (I2) Bernstein, (I3) Section 1.5 — all at their audited scopes; template facts are "verified finite"; the hierarchical generalisation (estar Section 7, Conjecture) is labelled conjecture and load-bearing nowhere; `(GUARD)`, true-scale `Psi_2` acceptance, `MI`-everywhere and uniformity are open, with no tag upgrade and no milestone claim. The title's "`E*` is non-empty for `L >= 11857`" is the existential negation of guard4's emptiness conjecture, clarified by the Corollary (`L_0 = 219302440`, all `a >= a_0`).

*Repairs (none changes a statement of Theorems 1–2 or the Corollary):*

- **R1 (shipped verifier evidence/message, order 10).** Shipped verifier lines 170–171 assert order-10 equality only for the following block `Q` (`blockk(P,Q,10) == blockk(Q,Q,10)`), while its printed message claims "10-mer contributions Q==P for every following block". The statement is true (proof: estar Section 6.3 attribution extension; all four following-block pairs in audit verifier [B]), but the shipped finite evidence should be repaired at integration by adding the `QP` and `PP` order-10 assertions or softening the message.
- **R2 (estar Section 7(i) shorthand).** "…with spacings in `[b-2,b+2]`, `Delta_1 != 0` unless periodic" needs guard4 Section 5.4's hypothesis *even average spacing `b`*. Without it the sentence is false: exact counterexample — even `b >= 22`, two defects at starts `0, b` on `Z_{2b+2}` (spacings `b, b+2`); flip-pair counts `P_S(1) = 2` and `P_S(b+1) = 2` (one A-flip→C-flip pair across the spacing-`b` step, one C-flip→A-flip pair across the spacing-`b+2` step), so `Delta_1^{eq} = (2/H)(-1)[P_S(b+1)-P_S(1)] = 0`, yet the word is primitive/non-periodic (a stabilising shift must permute `{0,b}`, and neither `b` nor `b+2` does). With even average spacing `b` the sentence is true (`Delta_1^{eq} = 0` forces no spacing `b-2`, and the average then forces no spacing `b+2`). Non-load-bearing contrast only; the `b = 22` recheck ([A]) is exact.
- **R3 (status shorthand).** "the lag-9 and order-10 extensions provably do not [reject]" (status line) should be read, as Section 6.3 states precisely, as *zero population gap* on this template (no systematic rejection), not as probability-zero rejection. Recommend carrying Section 6.3's wording in the status line at integration.

*Reproduction.* The shipped verifier was extracted from `fec3f65a` (`git show origin/research/506-s49-estar-20261212:docs/research/verify_506_full_read_bl_estar.py`) and run standalone: output is **byte-identical** to the recorded output in estar Section 8 (lines 220–236; `diff` empty), including the exact values `16224871720960/16224888728169` and `12044384327927758585856/105056623986627675`, both independently reproduced by audit verifier [D]/[E].

*Merge.* At audit time `origin/optimal-noisy` is `9d582c0e`, which is also the merge-base of `origin/research/506-s49-estar-20261212` (`35488e54`); the branch adds exactly the two new files (257 + 285 lines) and merges by fast-forward — `git merge-tree` of the merge-base reports no conflicts. The audited branch merges cleanly into the newest `origin/optimal-noisy`.

**Item 4 verdict: PASS with repair (R1–R3 textual/verifier-message only).**

## 5. Finite verifier

`python3 docs/research/verify_506_full_read_bl_estar_audit.py` (standard library and `fractions` only; exact arithmetic). It checks: [A] channel inverse/`lambda^2`, the `11856/11857` boundary, `ln2 < 1`, lag values/range/`E[M^2]`, Bernstein denominator, guard4 defect `Delta_1` at `b = 22`; [B] template (counts, sites, radius-9, marker in all occurring two-block words, per-block orders 1/9/10 equality for all following blocks and order-11 difference, lag decomposition `s = 1..10`) and the MI provenance relation; [C] `a = 2,3,4` (orders 1..9, `Delta_{s<=9} = 0`, exact lag-10 vector for all letter pairs, `W_block = 68/h`, distinct `(L-1)`-mers, Lemma 4.2 decoder on every window, primitivity, unique `P`, aligned markers) and the single-cycle de Bruijn graph at `a = 2,3`; [C2] all eight 3-block words against the attribution formulas; [D] `a_0 = 447556` by integer quadratic solve with boundary failure; [E] lag-10 threshold/Bernstein inequalities at `a_0`.

Recorded output 2026-12-12:

```
[ok] [A] K rows sum to 1, K*M=I for M=(59/56,-1/56), lambda=14/15, lambda^2=196/225 (exact)
[ok] [A] guard4 boundary 225^2*11856<=24500^2<225^2*11857 (exact integers)
[ok] [A] ln2<1 via e>8/3>2 (exact)
[ok] [A] lag values/range, E[M^2|clean]=3307/3136 or 59/3136, Var<4, Bernstein denom<9 (exact)
[ok] [A] guard4 defect family b=22: Delta_1(eq)=4/(3L)=1/33 (exact rebuild)
[ok] [B] template: 490, 242A/248C, sites 20(A)/37(C) swapped in P, common 9-prefix/suffix, radius<=9 equal (exact)
[ok] [B] marker K only at starts 54 mod 490 in QQ,QP,PQ,QPQ (PP also aligned, unused) (exact)
[ok] [B] per-block orders 1,9,10 identical for Q/P x Q/P; order-11 P-block differs (exact)
[ok] [B] lag decomposition: Site_P=Site_Q for s=1..9; s=10 D={CA:+1,AA:-1,AC:+1,CC:-1} (exact)
[ok] [B] provenance: estar Q is MI Q with offsets 29..45 (except 37) overwritten by the q1 neighbourhood (exact)
    NUMERIC-INT a=2: L=980 h=1470 W_block=34/735 decoder cases={1: 979, 2: 17, 3: 474} (exact)
    NUMERIC-INT a=3: L=1470 h=1960 W_block=17/490 decoder cases={1: 1469, 2: 17, 3: 474} (exact)
    NUMERIC-INT a=4: L=1960 h=2450 W_block=34/1225 decoder cases={1: 1959, 2: 17, 3: 474} (exact)
[ok] [C] a=2,3,4: orders1..9, Delta(s<=9)=0, lag-10 vector, W=68/h, distinct (L-1)-mers, decoder all r, primitive, unique P (exact)
[ok] [C] a=2,3: (L-1)-mer de Bruijn graph of the spectrum is a single cycle; Eulerian circuit forced (exact)
[ok] [C2] all 8 three-block words: order<=10 and lag t=k*490+s (s<=10,k<=2) attribution formulas match brute force (exact)
    NUMERIC-INT a0=447556 L0=219302440 h0=219302930 letter-gap^2*62500*L0=16224871720960/16224888728169 (exact Fraction<1)
[ok] [D] a0=447556 minimal by integer quadratic solve; L0=219302440; fails at a0-1 (exact)
    NUMERIC-INT K*gap10^2 at a0 = 12044384327927758585856/105056623986627675 (exact Fraction)
[ok] [E] lag-10 at a0: K*gap^2>=256, K*gap^2/36>=4/3, Bernstein denom<9 (exact)
OK: all estar-audit checks passed
```

The all-`a` statements are the block-lemma proofs (Sections 1.2–1.5), with the finite template checks as their inputs and [C]/[C2] as independent finite confirmation of the proof mechanisms (attribution on every 3-block composition, decoder on every window at `a <= 4`). The certified word at `a_0` (length `219302440`) is not materialised by either verifier; certification is parametric, as estar Section 9 records.

## 6. Limitations of this audit

Imports are used at their audited scopes: `X5(1)`–`X5(2)` (composition3/guard4 Section 1.1) for Theorem 6.2, and the standard Bernstein form (I2) as used in guard3/guard4. The `(I3)` criterion is no longer merely imported on trust: Section 1.5 supplies its proof and [C] instantiates it. No claim is made about `Psi_2` acceptance at the true scale, `(GUARD)`, `MI`-everywhere, uniformity, or any general lower bound; none is proved or refuted here beyond confirming estar leaves them open. Repairs R1–R3 should be applied to the estar files at integration; this packet adds only the audit note and verifier and edits neither estar file.

## Ledger

- **Question.** Packet `esaudit`: independently audit the estar note (`35488e54`/`fec3f65a`) claiming `E*` non-empty at `a_0 = 447556`, `L_0 = 219302440` (and all `a >= a_0`), with a lag-10 rejection theorem — items 1–4 of the packet, verdicts PASS / PASS with repair / FAIL with exact counterexamples for any FAIL.
- **Result.** **Overall PASS with repair.** Item 1 PASS with repair (all statements true for all `a >= 2`; R1 verifier order-10 evidence/message); Item 2 PASS (`a_0, L_0` exact, every `E*` condition with guard4 constants); Item 3 PASS (lag-10 gap and rejection at `n >= 5*2^40 N*` exact; no `Psi_2`-accepts claim); Item 4 PASS with repair (R1–R3 textual only; shipped output byte-identical; fast-forward merge over `9d582c0e`). One exact counterexample is given, to the unqualified reading of estar Section 7(i) only (R2; even-average-spacing hypothesis needed); no counterexample to any load-bearing statement exists.
- **Epistemic class.** Independent audit: re-derived proofs (block attribution, decoder, criterion), exact finite recomputation in an independent verifier, and textual/label review against guard4 at `9d582c0e`. Not the author's note, no Lean, no milestone claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P/V via guard4 Section 1.1 / composition3; `X5` items 1–2 (I1); Bernstein (I2); distinct-`(L-1)`-mers criterion (I3), whose proof is supplied in Section 1.5.
- **Evidence.** This note Sections 1–5; `verify_506_full_read_bl_estar_audit.py` recorded in Section 5 ([A] constants/defect recheck; [B] template + provenance; [C] `a = 2,3,4` with decoder on every window and single-cycle spectrum graph; [C2] all 3-block attributions; [D] `a_0` quadratic solve; [E] lag-10 arithmetic); shipped verifier output reproduced byte-identically; merge-base `9d582c0e` = current `origin/optimal-noisy`, two-file fast-forward.
- **Failed approaches.** None of the audited claims failed. The only refuted reading is the unqualified Section 7(i) shorthand (R2 counterexample above), which is a contrast sentence, not load-bearing. Candidate concerns checked and cleared: destination-block permutation in Lemma 3.2 at `s = 10`; decoder case-3 wrap exclusion; `W_block` interval overlap; `X5` monotonicity direction `(B >= h)`; Bernstein centred bound.
- **Recommended next packet.** (i) Apply R1–R3 when integrating estar. (ii) The estar hierarchy question: inhabit the lag-`<=10`/order-`<=11` analogue of `E*` with radius-10 identical neighbourhoods, or prove a barrier at some fixed lag/order. (iii) Whether `Psi_2`'s letter component rejects `(S_{a_0},g_{a_0})` at the true scale. `(GUARD)`, `MI`-everywhere and uniformity remain open exactly as guard4/estar leave them.
- **Branch and commit.** Branch `research/506-s49-esaudit-20261212`, based on `origin/optimal-noisy` at `9d582c0e`; verifier commit recorded in the push (see git log on the branch). Not merged; no GitHub post.
