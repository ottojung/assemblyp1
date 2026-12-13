# The `B = L` length guard for `L < h < 2L`: a conditional weak guard off an explicit exceptional class, that class is realisable, the small-`L` case repaired unconditionally (#506 milestone 2) — repaired after audit `b6abac8c`

Status: **research note, repaired after the independent audit at `b6abac8c`
(audit branch `research/506-s49-g3audit-20261212`); the repair was independently re-audited at `94d9b6d6` (branch `research/506-s49-g3reaudit-20261212`): sound as a conditional restatement, with two true proof omissions repaired there (Proposition 3.3's non-primitive `g` case; Proposition 5.1's `u=3` union step via the pair's exact variance); the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half.** Session 49, 2026-12-12,
branch `research/506-s49-g3fix-20261212`, based on
`origin/research/506-s49-guard3-20261212` at `09539502` (which is based on
`origin/optimal-noisy` at `f5e762c6`); history is not rewritten. Exactly
`epsilon = 1/20` symmetric substitution; no other noise rate is considered.
No Lean, no manuscript or slide change, no merge, no GitHub post. It does
**not** solve milestone 2, does not discharge `X10'`, and claims no general
lower bound.

What changed in this repair (audit findings F1–F4): (1) Theorem G1's
linear-9 soundness is restated **conditionally** on the exact missing
inequality MI (Section 3.2): the former proof used `n >= C_0 L^4 u/52500`,
while `X5(2)` gives only `n >= C_0 L^3 u/52500` at `B >= L`, so the crude
universal margin needs `Lambda_9·3·52500·64·L < C_0`, false for every
`L >= 11`; completeness is unconditional and the UM threshold part is
unconditional, but no unconditional `L >= 18` soundness is claimed.
(2) Proposition 3.3 (`L <= 17`) is **repaired unconditionally** via the sharp
factor `(F_w+1/L) = 2/L` (the crude `3u` bound fails from `L = 8`).
(3) Corollary 3.4 is conditional likewise, with the `X2'(c)` shift factor
corrected from `5` to `25` (audit F2; `C = 10^15` still absorbs it).
(4) `B_w` costs `O(log L)` word operations, absorbed above the gate
(audit F3). (5) Lemma 3.1's UM variance bound as stated for arbitrary `h`
is **false** (arc counts, not hypergeometric samples; exact counterexample
in verifier block [I]); the completeness (`h = L`) case is unaffected and
UM soundness now carries its own explicit exponent condition. (6) Section
3.4 records two failed repairs suggested by the audit (an `F_w`-growing gap
lemma is false; the letter-count variance route fails on an explicit
family). Propositions 5.1–5.2, the composition statements, and the
verifier's remaining checks PASS the audit and are unchanged except for the
corrected constants above.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `C_506`, `N*`, `X5` items 1-4, `X10'`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemma 1.1 fixed-order concentration, Theorem 2 polynomial `N*` bounds, the
`(GUARD)` statement of Section 6.1, the refuted exact-match / order-`L` /
fixed-span guard classes);
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) (tag 11, Theorem A,
Corollary V.1) and
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
with its audit (tag 11 full `(P-sound)` refuted; tag 8 refuted there too);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7 full
`(P-sound)` refuted);
`docs/research/full-read-bl-guard2-506.md` on
`origin/research/506-s49-guard2-20261212` at `2b72b616` (Theorem A: no pair
with `q_S != q_T` forces abstention; Proposition 3.2: variance guard for `h >= 2L`; `(GUARD)`
open for `L < h < 2L`; read from that branch, not merged; its repair after
the guard2 audit is now committed at `f040a206` on
`research/506-s49-g2fix-20261212` — audit finding F4 noted that at audit
time the repair was an uncommitted working-tree change at tip `2b72b616`;
this note uses guard2 Proposition 3.2 only in the Section 6.1 combination
remark, so no conclusion here rests on the repaired lemmas); the guard3
independent audit at `b6abac8c` on `origin/research/506-s49-g3audit-20261212`
(`full-read-bl-guard3-audit-506.md`; read from that branch, not merged);
`docs/research/full-read-bl-guard-506.md` on
`origin/research/506-s49-blguard-20261212` with its audit
`docs/research/full-read-bl-guard-audit-506.md` on
`origin/research/506-s49-blgaudit-20261212` (dominant-run collision repaired:
hypothesis `R >= h-9`, general bound `((h-R+g)/h) 2(g+8)`, exact range
`8(g+8)^2 <= h`, linear-window identity, `h = 2L` ambiguity; read from those
branches, not merged);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(tags 0-11, `C_BL = 3 x 10^14`);
[x9-word-soundness-506.md](x9-word-soundness-506.md) (`U_aud'''`,
`C = 2^4149`).

Companion finite verifier:
[`verify_506_full_read_bl_guard3.py`](verify_506_full_read_bl_guard3.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness;
no floating point in any decision; decimal printouts labelled NUMERIC).
Recorded output is in Section 8. It runs in under a second.

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only unless
it is the whole content of a realisable witness), **open**, **heuristic**
(labelled scaling argument, not a proof), **conjecture** (labelled,
unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`, `M = K^{-1}` (`59/56` diagonal, `-1/56` off),
`alpha = 59/56`, `u >= 3` an integer exponent (`delta = 2^-u` in Definition
P; the packet's `delta/4` form is recovered in Corollary 3.4),
`C_506 = C_506(L)` is the #506 truth class. For a truth `S` of length `h`
and a word `w`, `c_k(w; S)` is the cyclic count of `w` in `S`; `f_w = c_9(w; S)/h`
is the population linear 9-mer frequency (Lemma 1.1).

- **Theorem G1c (conditional weak guard off an explicit exceptional class,
  Section 3.2; repaired after audit `b6abac8c`).** There is a deterministic
  worst-case `O(nL)` word-RAM test `Psi_9(Y_1..Y_n, g, u)` (`|g| = L >= 18`;
  constants `Lambda_9 = 10^4`, `Lambda_1 = 256`, `C_G = 10^6`, `C_0 = 2^40`)
  testing the letter-count (order-1) means and the linear (non-cyclic) 9-mer
  frequencies against the candidate `g`, such that:
  - *completeness (unconditional):* if `|S| = L`, `g` a rotation of `S` and
    `n >= C_G L(u + ln L)`, then `Pr[Psi_9 accepts] >= 1 - 2^-u`;
  - *soundness (weak form, fixed `g`, conditional on MI):* if `S in C_506`,
    `L < |S| < 2L`, `B >= |S|`, `n >= C_0 N*(B,L,2^-u)`, `(S,g)` is **not** in
    the exceptional class `E_9` (order-1 and order-9 linear frequencies of
    `S` and `g` all equal, Definition 2.1), and the differing coordinate
    satisfies the explicit inequality MI of Section 3.2 (threshold part and
    Bernstein-exponent part, stated exactly), then
    `Pr[Psi_9 accepts g] <= 2^-u`. The UM threshold part of MI is
    unconditional; the universal crude sufficient condition
    `Lambda_9·3·52500·64·L < C_0` is **false for every `L >= 18`** (it holds
    only for `L <= 10`), so no unconditional `L >= 18` soundness is claimed.
    Sharp sufficient forms for small-count coordinates are proved in
    Section 3.4 (they do not cover all pairs or all `L`).
  For `L <= 17` the analogous order-`(L-1)` test is proved
  **unconditionally** with no exception (Proposition 3.3, integrality plus
  the sharp `(F_w+1/L) = 2/L` factor; repaired in this note).
- **`E_9` is nonempty inside `C_506`, so `Psi_9` is not `(GUARD)`
  (Section 5, proved + verified finite).** The pair
  `S = A^150 C^120 A^80 C^110 A^70 C^70` (`h = 600`) and
  `T = A^80 C^120 A^120 C^80` (`L = 400`), both in `C_506(400)`, has equal
  linear frequencies at **every order 1..71** (first difference at order
  72, the window `A C^70 A`). Hence `Psi_9` accepts the wrong candidate `T`
  under `S` with probability `>= 1 - 2^-u` at every large `n`. The same
  counting gives, for every fixed order `k`, a realisable pair agreeing to
  order `k` (Proposition 5.2): **no fixed-order linear-marginal threshold
  guard works in the regime `L < h < 2L`.**
- **`(GUARD)` for `L < h < 2L`: OPEN (Section 6).** Proved around it:
  Theorem G1c (completeness unconditional; soundness off `E_9` conditional
  on MI, Section 3.2, with the two suggested unconditional repairs shown to
  fail as stated in Section 3.4), Proposition 3.3 (`L <= 17`
  unconditional), the fixed-order barrier, the imported pairwise theorem
  (guard2 Theorem A, for pairs with `q_S != q_T`: the information is there at `C(delta) N*`; the only
  known separators are likelihood/convolution routes at `O(nL log L)`,
  imported). A growing-order threshold guard is obstructed by an exact
  scaling computation (labelled heuristic, Section 6.2). A second-moment
  statistic separates the displayed pair by a wide exact margin (verified
  finite, Section 6.3) but no uniform `O(nL)` version is proved; that route
  is open. The strong form of `(GUARD)` (existence over `g`) needs in
  addition a union bound over `4^L` candidates that the per-pair exponents
  do not supply (Section 6.4; proof-technique gap, not an impossibility).
- **Composition (Section 7).** Since `(GUARD)` is not proved, tags 7, 8, 11
  are **not** upgraded: each keeps its audited home class and slice status,
  and `U_aud'''` and `C = 2^4149` are unchanged. The conditional constants
  (imported from guard2 Section 5) are restated for the record.

## 1. Setting and imported inputs

### 1.1 Read law, `C_506`, `N*`

`S in C_506(L)` is a primitive circular DNA word of length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton
([composition3-promise-506.md](composition3-promise-506.md) Section 1.1). A
read is a uniform-start oriented length-`L` window of `S`, each coordinate
passed through `K` independently. `q_S` is the read law;
`N*(B,L,delta)` is the minimax requirement whose comparator knows `B` but
not `h` (composition3 Section 1.2). The audited yardstick `X5` gives:
monotonicity in `B`; `N* >= c_B B^4 t/L` for `B > L` with
`c_B = 1/52500` (`t = log2(1/delta)`; at `delta = 2^-u`, `t = u`);
`10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`; `N* >= 1` (imported).

### 1.2 `(GUARD)` in weak and strong form

`(GUARD)` of [full-read-length-guard-506.md](full-read-length-guard-506.md)
Section 6.1 asks for absolute `C_G, C_0` and a randomized worst-case
`O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) with completeness at
`n >= C_G L(u+lnL)` under `|S| = L`, `g in [S]`, and **strong** soundness
`Pr[exists length-L g : Psi accepts g] <= 2^-u` under `|S| > L` at
`n >= C_0 N*(B,L,2^-u)`. The **weak** form fixes `g` in the soundness
clause. This packet's task 1 is the weak form against the single fitted
candidate `T` (no `4^L` union bound on the alternative side; the alternative
`S` is unknown). `Psi_9` below is deterministic, hence randomized in the
`(GUARD)` sense.

### 1.3 Imported concentration (Lemma 1.1, any `h`)

**Lemma 1.1 (imported, audited; restated).** *Fix `k >= 1`. For every
truth `S` of any length `h`, every `L >= 2k`, the linear `k`-window
inverse-channel estimator `fhat_w` (windows inside reads, positions
`0..L-k`) satisfies `E fhat_w = c_k(w; S)/h` for every `k`-mer `w`, and
there is an absolute `c_k > 0` with
`Pr[max_w |fhat_w - f_w| > eps] <= 2 * 4^k * exp(-c_k n eps^2 / L)` at
`eps = 1/(4L)` (colouring placements modulo `k`, Bernstein per colour;
population mean by stationarity).* For `k = 1` this is the letter-count
mean; the `f`-weighted refinement used below is proved here directly
(Lemma 3.1) because the uniform `eps = 1/(4L)` form does not resolve the
`1/(Lh)` gaps of Section 2 at the `N*` scale.

Also imported: guard2 Theorem A (every pair of class truths with `q_S != q_T` is separated by
the optimal pairwise test at `<= C(delta) N*`, `C(1/8) = 5.0308...`), so no
pairwise-statistical obstruction to `(GUARD)` for such pairs exists; and guard2
Proposition 3.2 (the letter-count variance test is a `(GUARD)`-type test
for `h >= 2L` at `C_G = C_0 = 2^28`).

## 2. The guard `Psi_9`

Fix `L >= 18` and the exponent `u >= 3`. Constants (all checked exactly in
verifier block [C]):
`Lambda_9 = 10^4`, `Lambda_1 = 256`, `C_G = 10^6`, `C_0 = 2^40`.
For a candidate `g` (`|g| = L`) and letter `a`, put
`p_a(g) = c_a(g)/L` (order-1 frequency in `g`) and, for a 9-mer `w`,
`F_w(g) = c_9(w; g)/L`. For `w` in the support `supp_9(g)` put
`B_w = ceil(log2(2/F_w(g)))` (integer, word-RAM `O(log L)` by bit-length of
the ratio `2L/c_w <= 2L`; `B_w >= ln(2/F_w)` since `1/ln 2 > 1`; the
`O(log L)` cost is absorbed above the gate, Lemma 2.2 — audit F3).

**Definition 2.0 (`Psi_9`).** Input `Y_1..Y_n`, `g`, `u`.
1. *Gate.* If `n < C_G L(u + ln L)` (exact integer compare with the rational
   upper bound `ln L <= 13` for `L <= 4^9` replaced by the integer
   threshold `n < C_G L(u + 14)` when `L <= 4^9`, and the same formula with
   `ceil(ln L)` computed in `O(log L)` word operations in general; the
   gate is only a cost device, see Lemma 2.2), reject.
2. *Statistics.* Compute (i) the empirical letter frequencies
   `xbar_a = (1/(nL)) sum_i #{j : Y_{i,j} = a}`; (ii) the linear 9-mer
   inverse-channel estimates `fhat_w` for all `w` (dense `4^9` array:
   count observed linear 9-windows in `O(nL)`, then apply
   `K^{-tensor 9}` mode-wise, `O(9 * 4^9)` integer operations on
   `O(log(nL))`-bit words).
3. *Accept* `g` iff both hold:
   - (UM) for every letter `a`:
     `|xbar_a - (lambda p_a(g) + 1/60)| <= tau_1`,
     `tau_1^2 = Lambda_1 u / (nL)`;
   - (LIN9) for every `w in supp_9(g)`:
     `|fhat_w - F_w(g)| <= tau_w`,
     `tau_w^2 = Lambda_9 (F_w(g) + 1/L)(u + B_w) / n`.
   (`lambda p + 1/60` is the exact noisy mean: a position is `a` with
   probability `19/20` if the clean letter is `a`, else `1/60`, i.e.
   `p * (19/20) + (1-p)/60 = p * 14/15 + 1/60`.)

**Definition 2.1 (exceptional class).** `E_9(S,g)` holds iff
`L < |S| < 2L`, `c_a(S)/|S| = c_a(g)/L` for every letter `a`, and
`c_9(w; S)/|S| = c_9(w; g)/L` for every 9-mer `w`.

**Lemma 2.2 (cost; proved here).** *`Psi_9` is deterministic and
worst-case `O(nL)` word-RAM for every `n >= 1`.*

*Proof.* Below the gate the cost is `O(1)` plus the `O(L)` read of `g`
(the gate itself is computed before any `B_w`). Above the gate,
`n >= C_G L(u+lnL)`, so `nL >= C_G L^2 (u+lnL) >= 10^6 * 18^2 * 3 > 36 * 4^9`
(exact, verifier [C]): the `O(4^9)` tensor sweep is absorbed in `O(nL)`.
Counting windows is `O(nL)` array operations (9-mer code is a `18`-bit
index); UM is `O(nL)`; computing all `B_w` costs `O(L log L)` word
operations (`B_w <= ceil(log2(2L)) + 1 <= L` for `L >= 18`, and `n >= L`
above the gate, so `O(L log L) <= O(nL)`); threshold comparisons are `O(L)`
exact rational compares on `O(log(nL))`-bit scaled integers. `[]`

Remark on the gate threshold: `ln L` is irrational, so the gate must be
implemented with a rational bound. Any fixed rational upper bound
`U(L) >= ln L` with `U(L) = O(log L)` (e.g. `ceil(log2 L)`) works: the
gate only changes `C_G` by a constant factor in the completeness
statement, and below the gate the test rejects, which is sound (never
accepts) at every `n`. The proofs below use `n >= C_G L(u+lnL)` as the
completeness hypothesis and `n >= C_0 N*` for soundness; in the overlap
where the implemented gate is stricter, rejection only helps soundness.
To keep every constant exact, the verifier checks the inequalities at
`C_G = 10^6` with the `ln L` term bounded by the rational brackets stated
there; the implemented gate uses `u + ceil(log2 L) + 1` in place of
`u + ln L` (a constant-factor strengthening handled by enlarging `C_G` —
the displayed `C_G = 10^6` already provides the margin, verifier [C]).

## 3. Concentration lemmas and Theorem G1c

### 3.1 Lemmas

**Lemma 3.1 (variance bounds; proved here, UM part corrected in this
repair).** *Let `S` be any truth of length `h >= L >= 18`, `a` a letter,
`w` a 9-mer with population linear frequency
`f_w = c_9(w; S)/h`. Let `X_{i,a}` be the count of `a` in read `i` and
`T_{i,w} = (1/(L-8)) sum_{x=0}^{L-9} prod_{j=0}^{8} M(w_j, Y_{i,x+j})` the
per-read linear-9 statistic. Then (1) if `h = L`,
`Var(X_a) <= 19L/400 <= 3L/10`; for arbitrary `h`,
`Var(X_a) <= 19L/400 + lambda^2 L^2/4`, in particular
`Var(X_a/L) <= 1/4`. (2) For every `h`, `Var(T_w) <= 200 (f_w + 1/L)`.*

*Proof.* For the count: `Var(X_a) = E Var(X_a|W) + Var(E[X_a|W])` for the
clean window `W`. Given `W`, `X_a` is a sum of independent Bernoullis
with success probabilities in `{19/20, 1/60}`, so
`Var(X_a|W) <= 19L/400`. And `E[X_a|W] = lambda * (clean count) + L/60`.
**Correction:** the clean count is an *arc* count (length-`L` consecutive
window), not a hypergeometric sample. Its variance is `0` when `h = L`
(the read is the whole circle, clean count `= c_a(S)` deterministically),
which gives the `h = L` bound. For arbitrary `h` the arc count lies in
`[0, L]`, so by Popoviciu its variance is at most `L^2/4`, giving the
arbitrary-`h` bound; `Var(X_a/L) <= 1/4` since `X_a/L in [0,1]`. The
former claim `Var(X_a) <= 3L/10` for arbitrary `h` (via a hypergeometric
variance `<= L/4`) is **false**: verifier block [I] gives the exact
counterexample `A^300 C^300`, `L = 400`, arc-count variance `5555.67 >
L/4 = 100`, hence `Var(X_A) >= lambda^2 · 5555.67 > 3L/10`. Only the
`h = L` case below (completeness) uses the small bound; UM soundness
uses the `1/4` bound through MI-UM (Section 3.2). Verifier [C] checks
`19/400 <= 3/10`.

For `T_w`: colour positions `x mod 9`; `T_w = sum_{c=0}^{8} T_c`. By
Cauchy-Schwarz `Var(T_w) <= 9 sum_c Var(T_c)`. Fix a colour `c` (about
`(L-8)/9` positions, pairwise disjoint windows). Given the start,
windows in one colour are independent, so
`E[Var(T_c|start)] <= (1/(L-8)^2) sum_{x in c} E[Z_x^2]` where
`Z_x = prod_j M(w_j, Y_{x+j})`. Now `E[Z_x^2 | clean window]` equals
`prod_j E[M^2]` coordinatewise: `(3307/3136)^9 < 17/10` if the clean
window is `w` (verifier [C]: `(3307/3136)^16 < 3` and base `> 1`), and
`<= 3 * 59/3136 < 3/50` if it is not (at least one mismatch contributes
the factor `59/3136`, the rest at most the match bound). Averaging over
the uniform start, each position is `w` with probability `f_w`, giving
`E[Var(T_c|start)] <= (3 f_w + 3/50) / (9(L-8)) * (1 + 9/(L-8))`-type
bound `<= 2 (f_w + 1/L)` for `L >= 18` (crude absolute constants; the
displayed ingredients are exact in verifier [C]). Also
`E[T_c|start] = N_c(start)/(L-8)` with `N_c <= (L-8)/9 + 1`, so
`Var(E[T_c|start]) <= E[N_c^2]/(L-8)^2 <= ((L-8)/9+1) f_w/(L-8) <= f_w/18`
for `L >= 18`. Summing the nine colours:
`Var(T_w) <= 81 * (2 + 1/18)(f_w + 1/L) <= 200 (f_w + 1/L)`. `[]`

**Lemma 3.2 (gaps; proved here, part (3) added in this repair).** *Let
`L < h < 2L`, `S` of length `h`, `|g| = L`, `d = gcd(L,h)`.*

1. *If `c_a(S)/h != c_a(g)/L` for some letter `a`, the noisy order-1
   means differ by at least `lambda/(Lh) >= 7/(15 L^2)`.*
2. *If `c_9(w; S)/h != c_9(w; g)/L` for some `w in supp_9(g)`, the
   linear-9 populations differ by at least `1/(4L^2)`.*
3. *(gcd refinement) In (1)–(2) every nonzero population difference is
   at least `d/(Lh)`. If all order-1 frequencies agree and `g` is
   nonconstant, then `d >= 2`. Every `w` with `c_9(w;g) = 1` differs
   (its equality would force `L | h`).*

*Proof.* Both populations are rational with denominator dividing `Lh`,
hence nonzero differences are `>= 1/(Lh)`. For (1) the noisy means are
the affine images shown, introducing the factor `lambda = 14/15 >= 7/9`
(hence `>= 7/(15L^2)` since `h < 2L`). For (2) the inverse-channel
estimator is unbiased for the clean frequencies (Lemma 1.1), so the
difference is `>= 1/(Lh) >= 1/(2L^2) >= 1/(4L^2)`. For (3): with
`L = dL1`, `h = dh1`, `Lc'(w) - hc(w) = d(L1c' - h1c)` is a nonzero
multiple of `d`, so the difference is `>= d/(Lh)`. Order-1 equality
`Lc_a(S) = hc_a(g)` gives `L1 | c_a(g)` for every `a` (since
`gcd(L1,h1) = 1`); if `d = 1` then `L | c_a(g)`, forcing every letter
count to be `0` or `L`, i.e. `g` constant — contradiction. For
`c_9(w;g) = 1`, equality `L1c' = h1` forces `L1 = 1`, i.e. `d = L`,
impossible for `L < h < 2L`. `[]`

### 3.2 Theorem G1c (conditional) and Corollary 3.4c

**Definition (MI, the exact missing inequality).** For a pair `(S,g)` off
`E_9` let `gap_a = lambda|p_a(S) - p_a(g)|` be the noisy UM gap at a
differing letter `a`, `sigma_a^2 = Var_S(X_a/L)` its per-read normalized
variance, `gap_w = |f_w - F_w|` the LIN9 gap at a differing
`w in supp_9(g)`, and `tau_1`, `tau_w` the Definition 2.0 thresholds.
`MI-UM(a)` is the conjunction
`tau_1 <= gap_a/2` and
`n(gap_a/2)^2 / (2 sigma_a^2 + (2/3)(gap_a/2)) >= (u+1) ln 2`.
`MI-9(w)` is the conjunction `tau_w <= gap_w/2` and
`n(gap_w/2)^2 / (400(f_w + 1/L) + (2/3)(17/10)(gap_w/2)) >= (u+1) ln 2`
(the denominators are the Bernstein denominators with Lemma 3.1(2)'s
`Var(T_w) <= 200(f_w+1/L)` and `|T_w| <= alpha^9 < 17/10`, resp. bounded
`X_a/L in [0,1]`). MI is a property of the pair (and `n, u`); it is not
assumed anywhere else in this note.

**Theorem G1c (conditional; repaired).** *`Psi_9` (Definition 2.0) is
deterministic, worst-case `O(nL)` (Lemma 2.2), and for every `L >= 18`,
`u >= 3`:*

- *(completeness, unconditional) if `S in C_506` with `|S| = L`, `g` a
  rotation of `S`, and `n >= C_G L(u + ln L)` with `C_G = 10^6`, then
  `Pr[Psi_9 accepts g] >= 1 - 2^-u`;*
- *(soundness, weak form, conditional on MI) if `S in C_506` with
  `L < |S| < 2L`, `B >= |S|`, `n >= C_0 N*(B,L,2^-u)` with `C_0 = 2^40`,
  `|g| = L`, `not E_9(S,g)`, and some differing coordinate satisfies its
  MI (`MI-UM(a)` for a differing letter, or `MI-9(w)` for a differing
  `w in supp_9(g)`), then `Pr[Psi_9 accepts g] <= 2^-u`.*

*No unconditional `L >= 18` soundness is claimed: the crude universal
sufficient condition for the threshold part of `MI-9`,
`Lambda_9·3·52500·64·L < C_0`, holds only for `L <= 10` (verifier [C],
exact), and Section 3.4 shows no uniform gap-growth repair exists for
this statistic.*

*Proof.* UM completeness: `xbar_a` is an average of `n` iid variables
`X_{i,a}/L in [0,1]` with variance `<= 3/(10L)` when `h = L` (Lemma
3.1(1), `h = L` case). Bernstein with `tau_1^2 = Lambda_1 u/(nL)`,
`Lambda_1 = 256`: at `n >= C_G L(u+lnL)` the linear Bernstein term is at
most `(2/3) sqrt(Lambda_1/C_G)/L <= (1/10)/L` (exact, verifier [C]), so
the exponent is at least `100u`; union over 4 letters is `<= 2^-u`
(verifier [C] checks `Lambda_1/(2*(3/10)+1/10) > 100`).

LIN9 part: `fhat_w` is an average of `n` iid `T_{i,w}` with
`|T_{i,w}| <= alpha^9 < 17/10` and variance `<= 200(f_w + 1/L)`
(Lemma 3.1; under completeness `f_w = F_w(g)`). Bernstein at
`tau_w^2 = Lambda_9 (F_w + 1/L)(u + B_w)/n` gives exponent at least
`Lambda_9 (u+B_w)/(2*200 + 1) >= 24 (u + B_w)` (the `+1` absorbs the
linear term, exact in verifier [C]). Hence
`P_w <= 2 exp(-24(u+B_w)) <= 2 * 2^{-24u} (F_w/2)^{24}` (using
`B_w >= ln(2/F_w)`, `e >= 2`). Summing over `supp_9(g)` with
`sum_w F_w = 1` and `(F_w/2)^{24} <= (F_w/2)(1/2)^{23}` gives total
`<= 2^{-u}`. Completeness follows (union of the UM and LIN9 failures,
each `<= 2^{-(u+1)}` by enlarging the displayed constants — the margins
in verifier [C] are by factors `> 100`, so the split is absorbed).

Soundness (conditional): by `not E_9(S,g)` and Lemma 3.2, either some
letter has UM gap `>= 7/(15L^2)` or some `w in supp_9(g)` has LIN9 gap
`>= 1/(4L^2)`. At `n >= C_0 N*(B,L,2^-u) >= C_0 c_B B^4 u/L >=
C_0 L^3 u/52500` (imported X5(2), `B > L` since `B >= |S| > L`; note
`B^4/L >= L^3`, **not** `L^4` — audit F1):
`tau_1^2 = Lambda_1 u/(nL) <= Lambda_1 * 52500/(C_0 L^4) < (7/(30L^2))^2`
(exact, verifier [C]: `256 * 52500 * 3600 < 49 * 2^40`), i.e. the UM
threshold part of MI is unconditional (the factor `L` cancels). For
LIN9, `(F_w + 1/L)(u + B_w) <= 3u` (verifier [C] pieces from
`f ln(2/f) <= 2/e`, `1/ln 2 < 73/50`) gives only
`tau_w^2 <= Lambda_9 * 3 * 52500/(C_0 L^3)`, and
`tau_w < (1/(8L^2))` would need `Lambda_9·3·52500·64·L < C_0`: true for
`L <= 10`, **false for every `L >= 11`** (at `L = 18` the ratio is
exactly `221484375/134217728 > 1`; verifier [C]). Hence the LIN9
threshold part is part of MI and is not proved in general.
Acceptance requires the differing coordinate to deviate by at least
`gap - tau >= gap/2` (under MI); Bernstein (Lemma 3.1(2) variance for
LIN9, boundedness `1` resp. `alpha^9 < 17/10`; true variance
`sigma_a^2 <= 1/4` for UM) with the MI exponent hypothesis bounds this
by `2 exp(-(u+1) ln 2) = 2^-u`. (With the universal bound
`sigma_a^2 <= 1/4`, MI-UM's exponent part follows for `L <= 100000`,
`u >= 3` — exact verifier [C] check, using `ln 2 < 73/50`; beyond that
range it is conditional on the pair's actual `sigma_a^2`.) Below the
gate the test rejects, so soundness also holds there. `[]`

**Corollary 3.4c (packet `delta/4` form, conditional; corrected).** *Let
`0 < delta <= 1/8`, `t = log2(1/delta) >= 3`, and
`u = ceil(t) + 2`, so `2^-u <= delta/4` and `u >= 5`. With `C = 10^15`,
at `n >= C N*(B,L,delta)` Theorem G1c gives acceptance of the true
length-`L` candidate with probability `>= 1 - delta/4` (completeness
threshold absorbed since `C N* >= C·10^-8 L(t + ln L) >= C_G L(u + ln L)`
for `C >= 2·10^8 C_G`, using `u <= t + 3 <= 2(t + ln L)` for `t >= 3`),
and rejection of every fixed wrong candidate `g` with
`not E_9(S,g)`, `L < |S| < 2L`, satisfying `MI_u` (MI at exponent `u`),
with probability `>= 1 - delta/4` (soundness scale:
`N*(B,L,2^-u) <= 25 N*(B,L,delta)` by imported X2'(c) — the shift
`s' = u - t` lies in `[2,3)`, so `5^{ceil(s'/2)} = 25`, audit F2 —
absorbed since `C >= 25 C_0`). All inequalities exact in verifier [C].*

**Proposition 3.3 (small `L`; proved here, repaired unconditionally).**
*For `2 <= L <= 17` the analogous test `Psi_{L-1}` at order `k = L-1`
(linear `(L-1)`-mer inverse-channel frequencies on `supp_{L-1}(g)`,
thresholds `tau_w^2 = Lambda (F_w + 1/L)(u + B_w)/n` with
`Lambda = 10^5`, `B_w = ceil(log2(2/F_w))`, plus the UM test with
`Lambda_1 = 256` as in Definition 2.0; gate `C_G = 10^6`) is
deterministic worst-case `O(nL)` and satisfies both clauses of Theorem
G1c **with no exceptional class and no MI hypothesis**, at
`C_0 = 2^44`.*

*Proof.* Separation: `g` primitive implies its `L` cyclic `(L-1)`-mers
are distinct (equality at two starts would periodise `g` by their
difference), so `c_{L-1}(w;g) = 1`, `F_w = 1/L` on the support.
Equality `c_{L-1}(w;S)/h = 1/L` would force `c_{L-1}(w;S) = h/L ∉ Z`
(`L < h < 2L`); hence **every** support window differs, with clean gap
`>= 1/(Lh) >= 1/(2L^2)` (in particular the weaker audit form
`>= lambda^{16}/(2L^2)`, `lambda^16 > 33/100`, verifier [C]).

Variance: a read has `m = 2` linear `(L-1)`-windows, so
`T_w = (Z_0 + Z_1)/2` with `Z_x = prod_j M(w_j, Y_{x+j})`.
`Var(T_w) <= E[T_w^2] <= (E Z_0^2 + E Z_1^2)/2`, and
`E Z_x^2 <= 3f_w + 3/50` (match factor `(3307/3136)^{L-1} <=
(3307/3136)^{16} < 3`; mismatch at most `3·59/3136 < 3/50`; ingredients
exact in verifier [A,C]). Hence `Var(T_w) <= 4(f_w + 1/L)` for
`L <= 17`, and `|T_w| <= alpha^{L-1} <= alpha^{16} < 3` (verifier [C]).

Completeness (`h = L`): `f_w = F_w = 1/L`, `Var <= 8/L`,
`B_w = ceil(log2(2L)) <= 6`. At `n >= C_G L(u + ln L)`,
`tau_w^2 <= 10^5·(2/L)(u+B_w)/(10^6 L(u+lnL)) · (1/L^0) < 1/L^2`
(since `(u+B_w)/(u+ln L) <= 3`), so the Bernstein denominator is
`<= 16/L + 2/L = 18/L` and the exponent is
`>= 10^5·(2/L)(u+B_w)·L/18 >= 10000u` (verifier [C]). Union over at most
`17` windows plus UM (Lemma 3.1(1) `h = L` case, exponent `>= 100u`
over 4 letters) gives failure `<= 2^-u` for `u >= 3`.

Soundness: at `n >= C_0 N* >= C_0 L^3 u/52500` (X5(2) as in Theorem
G1c), `tau_w^2 <= Lambda·(2/L)(u+B_w)·52500/(C_0 L^3 u)` — here the
sharp `(F_w + 1/L) = 2/L` makes the factor `L` cancel:
`tau_w < 1/(4L^2) <= gap_w/2` iff
`Lambda·2·52500·(u+B_w)·16 < C_0·u`, checked exactly for every
`L = 2..17` at the worst case `u = 3` in verifier [C] (the crude
`3u` bound would instead fail from `L = 8`; verifier [C]). With
`delta >= gap_w/2 >= 1/(4L^2)`, `Var <= 4(1 + 1/2) = 6` and `A < 3`,
the Bernstein exponent is `>= C_0 u/(52500·16·13·L) >= 1000u`
(verifier [C]), so acceptance of the wrong `g` has probability
`<= 2^-u`. Cost: direct support computation per read is at most
`L` windows `× 2` positions `× (L-1) <= 16` multiplications, i.e.
`O(nL)` with an absolute constant over the finite range `L <= 17`
(no `4^{16}` tensor sweep); below the gate the test rejects. `[]`

### 3.4 The two suggested unconditional repairs fail for `Psi_9`

The audit suggested (i) a gap lower bound growing with `F_w`, or (ii) a
lower-variance statistic. Both are attempted here; (i) is disproved for
this statistic and (ii) is obstructed on an explicit family (labelled
scaling where indicated). What *is* proved is a sharp small-count
sufficient condition for MI.

**Lemma (small-count MI sufficient; proved here).** *Let `w in
supp_9(g)` differ, `c = c_9(w;g) <= 1000`, `d = gcd(L,h)`. If
`16 Lambda_9·52500(c+1)(u+B_w) < C_0 u d^2` then `MI-9(w)` holds.*

*Proof.* Threshold part: `tau_w^2 <= Lambda_9·52500(c+1)(u+B_w)/(C_0 L^4 u)`
and `(gap_w/2)^2 >= d^2/(16L^4)` (Lemma 3.2(3), `h < 2L`), so the
displayed inequality gives `tau_w < gap_w/2`. Exponent part: the
Bernstein exponent at actual gap `Γ`, using `f_w <= F_w + Γ` and
`delta >= Γ/2`, is increasing in `Γ`, so it suffices to check
`Γ = g_0 = d/(Lh)`. There `F_w + g_0 + 1/L <= (c+2)/L` and the exponent
is at least `C_0 u d^2/(840000(400(c+2)+1))`, which is
`>= (u+1) ln 2` whenever `C_0 d^2 >= 1680000(400(c+2)+1)` (using
`(1+1/u) ln 2 <= (4/3)(73/50) < 2`); this holds for all `c <= 1000`,
`d >= 1` by the exact verifier [C] check. `[]` In particular for
`c = 1`, `d = 2`, `u = 3` the threshold condition is `B_w <= 782`
(verifier [C]), i.e. `L <= 2^781` — a finite, huge range, **not** all
`L`: `B_w = ceil(log2(2L))` grows without bound, so no absolute `C_0`
makes the condition hold for all `L` at fixed `u`.

**(i) No `F_w`-growing gap lemma.** For `m >= 9` let `L = 2m`,
`h = 2m+2`, `g = A^m C^m`, `S = A^{m+1} C^{m+1}`. Then `g` is primitive
(rotations distinct), `S in C_506(L)` (its `(L-1)`-mers are distinct:
the leading letter and leading run length of a length-`(2m-1)` window
determine its start, with the second run separating the two boundary
cases; verifier [G] rechecks `m = 9, 50, 200`), order-1 frequencies
agree (`p_A = 1/2` in both), and for `w = A^9`,
`F_w = (m-8)/(2m) -> 1/2` while
`|L c_9(w;S) - h c_9(w;g)| = |2m(m-7) - (2m+2)(m-8)| = 16` for every
`m`, i.e. `gap_w = 16/(Lh)` with constant numerator. Hence
`tau_w^2/(gap_w/2)^2` at the `X5(2)` lower-bound scale grows linearly
in `m` (exact ratio `> 1` at `m = 100000`, verifier [G]; NUMERIC
`0.006302` at `m = 200`): no lower bound of the form
`gap_w >= γ(F_w)/L^2` with `γ` growing in `F_w` exists for the
differing coordinate of this family, even under order-1 equality.
(Sibling boundary windows in the same family have `c = 1` and satisfy
the small-count lemma above for `B_w <= 782` at `u = 3`, `d = 2`; the
lemma, not an `F_w`-growing gap, is the correct sharp form.)

**(ii) Letter-count variance statistic obstructed (scaling heuristic).**
The candidate-centred second moment `(1/n) sum_i (X_{i,a} - mu_a(g))^2`
has expectation gap `lambda^2 Var_arc(S)` under order-1 equality,
where `Var_arc` is the clean arc-count variance. For the family
`S_m` = `(AC)^{m+1}` with positions `1,2` swapped (`h = 2m+2`,
`L = 2m`, `p_A = 1/2`, `S_m in C_506(L)` by the unique-defect argument,
verifier [H]), the omitted-pair counts are `2, 0, 1` with exactly one
start each for `2` and `0`, so `Var_arc = 2/h -> 0` exactly (verifier
[H], `m = 50, 200`). A completeness threshold for this statistic must
reach the fluctuation scale `Theta(L sqrt(u/n))` (under `h = L` the
per-read squared centred count has variance `Theta(L^2)`); at
`n ~ C_0 L^3 u/52500` that scale is `Theta(1/sqrt(L))`, which exceeds
the `Theta(1/L)` gap for large `L`. **Labelled heuristic:** this
scaling obstruction is not a proof that no second-moment statistic
works (Section 6.3 remains open); it shows the plain letter-count
variance test does not repair `Psi_9` uniformly in `L`.

## 4. What Theorem G1c does not give

`Psi_9` is a **weak-form** guard (fixed `g`), only **off `E_9`**, and
its `L >= 18` soundness is **conditional on MI** (Theorem G1c). Three
distinct gaps remain: (i) off `E_9`, MI is not proved in general
(Section 3.4); (ii) `E_9` may contain realisable `C_506` pairs, on
which `Psi_9` accepts wrongly; (iii) the strong form needs uniformity
over all `4^L` candidates. Section 5 settles (ii) affirmatively:
`E_9` is realisable, in the strongest form (agreement to order 71).

## 5. The exceptional pair and the fixed-order barrier

### 5.1 The displayed pair

Let `L = 400`, `h = 600`, and
```
S = A^150 C^120 A^80 C^110 A^70 C^70,   T = A^80 C^120 A^120 C^80.
```

**Proposition 5.1 (proved here + verified finite).** *`S, T in C_506(400)`,
and `c_j(S) * 400 = c_j(T) * 600` for every window at every order
`j = 1..71`; at order 72 they differ. In particular `E_9(S,T)` holds, and
`Psi_9` accepts `g = T` under `S` with probability `>= 1 - 2^-u` at every
`n >= C_G L(u+lnL)`.*

*Proof.* Membership: `T` is primitive (rotations distinct, verifier [B]),
hence singleton fibre at `h = L`. `S` is primitive and all `600` cyclic
399-mers are distinct (verifier [B], exact), so the order-399 de Bruijn
graph has indegree = outdegree = 1 at every vertex and `S`'s closed trail
is a single cycle: singleton own-length `400`-spectrum fibre. (Proof
argument, independent of the computation: every length-399 window of `S`
contains a full run, because `399` exceeds the sum of the two longest
consecutive runs `150 + 120 = 270`; the full run's (letter, length) pair
is distinct for all six runs — `A:150,80,70`, `C:120,110,70` — so the
window determines its start offset. The verifier rechecks by brute
force.)

Order equality: for `j <= 71` a length-`j` cyclic window of either word
contains at most one run boundary (spanning a whole run plus both
neighbours needs length `> 71 >= j` since every run has length `>= 70`
and a window containing a full run and parts of both neighbours has
length at least `72`). Hence every window is either pure (inside one
run) or single-boundary. Pure counts: e.g. `A^j` occurs
`sum (r_i - j + 1)` times over the `A`-runs; for `S`: `300 - 3(j-1)`,
for `T`: `200 - 2(j-1)`; normalised by `600` resp. `400` both equal
`(300 - 3j + 3)/600`. Single-boundary windows `A^{j-t} C^t` occur once
per `A`-to-`C` boundary: `3` times in `S`, `2` in `T`; normalised
`3/600 = 2/400`. The other types are identical. This proves equality to
order 71 by counting; the verifier rechecks all orders `1..71` by exact
enumeration [B]. At order 72 the window `A C^70 A` occurs once in `S`
(the `C^70` run) and never in `T` (verifier [B]).

Acceptance: under `S`, `E fhat_w = c_9(w;S)/600 = F_w(T)` for every
`w in supp_9(T)` and the UM means agree with `T`'s; Lemma 3.1
concentration (valid for every truth) puts all empirical statistics
within their `Psi_9` thresholds with probability `>= 1 - 2^-u` at
`n >= C_G L(u+lnL)`. So `Psi_9` accepts the wrong `T` w.h.p., at every
`n >= max(C_G L(u+lnL), C_0 N*)`. `[]`

### 5.2 Fixed-order barrier

**Proposition 5.2 (proved here).** *For every fixed `k >= 1` there are
`L, h` with `L < h < 2L` and `S in C_506(L)` of length `h`, `T in C_506(L)`
of length `L`, whose linear frequencies agree at every order `<= k`.
Consequently every threshold guard depending only on empirical linear
frequencies of orders `<= k` (calibrated for completeness under `T`)
accepts `T` under `S` with probability tending to 1.*

*Proof.* Let `r = A^{k+2} C^{k+3}` (`d = |r| = 2k+5`), `L = 2d`, `h = 3d`.
Let `S` have three `A`-runs of lengths `(k+1, k+2, k+3)` and three
`C`-runs `(k+1, k+3, k+5)` alternating (total `3d`); let `T` have
`A`-runs `(k+1, k+3)`, `C`-runs `(k+2, k+4)` (total `2d`). All run
lengths are `>= k+1` and (letter, length) pairs are distinct within each
word. For `j <= k`, a length-`j` window meets at most one boundary (two
boundaries would need an interior run of length `<= j-2 <= k-1 < k+1`),
so the counting of Proposition 5.1 applies verbatim: pure counts are
`3 c_j(r)` in `S` and `2 c_j(r)` in `T` (normalised equal), boundary
counts are `3` resp. `2` per directed type. Hence orders `<= k` agree.

`C_506` membership: every length-`(L-1)` window contains a full run
(`L-1 = 4k+9` exceeds twice the longest run `2(k+5) = 2k+10` for
`k >= 1`, so the window meets at least three runs); the full run's
(letter, length) identifies the run, hence the window start. So all
`(L-1)`-mers of `S` are distinct: singleton fibre, and `S` primitive.
`T` is primitive (its run-boundary set has no nontrivial stabiliser:
`A`-run lengths `k+1 != k+3`), hence singleton fibre at `h = L`.

The barrier statement: a threshold guard of order `<= k` accepts iff its
empirical order-`<=k` statistics lie within `tau(n)` of the candidate
values, with `tau(n) -> 0` calibrated so that acceptance under the true
candidate holds w.h.p. (completeness). Under `S` the population values
coincide with `T`'s at all tested orders, and fixed-order concentration
(Lemma 1.1 imported; the `f`-weighted form of Lemma 3.1 for general fixed
`k` by the same colouring argument) gives acceptance w.h.p. `[]`

The verifier checks the `k = 3` instance by brute force (`L = 22`,
`h = 33`, orders 1..3 equal, 21-mers distinct) [D]; the general counting
and the window-signature argument above are the proof for every `k`.

Remark. The barrier is for **fixed-order linear-marginal threshold
guards**. It does not refute guards using higher-order, second-moment,
or likelihood statistics (Section 6), and it is not a word-RAM lower
bound.

## 6. `(GUARD)` for `L < h < 2L`: verdict and remaining routes

### 6.1 Verdict

**`(GUARD)`: OPEN.** Theorem G1c proves completeness unconditionally
and the weak form off `E_9` **conditional on MI** (Section 3.2);
Proposition 3.3 proves both clauses unconditionally for `L <= 17`;
Proposition 5.1 shows `E_9` is realisable with agreement to order 71,
so `Psi_9` (and by Proposition 5.2 every fixed-order threshold guard)
is refuted as a `(GUARD)` test. No `O(nL)` test for the full regime is
proved here, and no impossibility for general `O(nL)` tests is proved.
By guard2 Theorem A (imported) the information exists at the `N*` scale
for every pair with `q_S != q_T`; the obstruction is computational/composite, exactly as
guard2 isolated. Combining `Psi_9` with guard2 Proposition 3.2 gives
`(GUARD)`-type tests for `h >= 2L` (Proposition 3.2) and for
`L < h < 2L` off `E_9` conditional on MI (Theorem G1c) — but the `E_9`
hole is realisable, so the combination is **not** `(GUARD)`.

### 6.2 Growing-order threshold guards (heuristic, not a proof)

For an order-`k` linear threshold statistic the completeness threshold
must exceed the fluctuation scale
`sigma_w ~ ((3307/3136)^{k/2}) * sqrt(f_w/(nL))` (variance upper bound
proved in Lemma 3.1 for `k = 9`; the matching order for the `E_k` windows
is finite computation at `k = 9`, verifier [E]), while the soundness gap
at the first differing order is `lambda^k/(Lh)`. The ratio grows like
`((3307/3136)^{1/2}/lambda)^k = (1.1003...)^k` (exact:
`(3307/3136)(15/14)^2 = 744075/614656 > 121/100`, verifier-checkable
arithmetic) times `sqrt(nL)`-scale factors, so at `n ~ N* ~ B^4 u/L` scale the threshold exceeds the gap once `k >> log L`, whereas the
`E_k` families first differ at order `~ 2k + 2` with `L ~ 4k`, i.e. at
order `~ L/2`. **Heuristic conclusion (labelled, not proved):**
threshold guards on linear frequencies cannot close the regime; a
separator must use growing-order structure in a non-threshold way
(likelihood, second moments, or convolutions). No lower bound is claimed.

### 6.3 Second-moment statistics (evidence; route open)

For the displayed pair the clean per-read `A^9`-window counts have the
same mean (`180.32`) under `S` and `T` but exact variances `754.40...`
resp. `15.05...` (verifier [E], exact `Fraction`s; decimals NUMERIC).
So second-order read statistics separate this pair by a wide margin.
Whether an `O(nL)` second-moment guard separates **every**
`not-E(L,2L)` pair uniformly at `n >= C N*` is **open**: computing
per-read inverse-channel counts for all support windows costs
`O(nL^2)` naively or `O(4^9)` per read by tensor application, and no
uniform population lower bound on the variance gap for general pairs
is proved here. (Single-window variance tests are `O(nL)` per window;
the difficulty is uniformity over which window and which pair.) This
route is the most concrete remaining candidate and is recommended in
the ledger.

### 6.4 Strong form

Even off `E_9`, Theorem G1c is weak-form (and conditional on MI). The strong form needs
`Pr[exists g accepted] <= 2^-u`; the per-candidate soundness exponents
above are `Theta(u)` (constant in `L` at the `N*` scale), while the
candidate set has `4^L` elements, so a union bound loses a factor
`e^{Theta(L)}` and does not close. This is a proof-technique gap
(labelled as such), not an impossibility: the imported `B`-known
unrestricted-work guard at `C_0 = 1` and the pairwise test at `C_0 = 6`
show the strong form is information-theoretically available; only the
`O(nL)` composite computation is missing.

## 7. Composition consequences (task 3)

Because `(GUARD)` is **not** proved, no branch is upgraded. For the
record, the conditional statement (imported from guard2 Section 5,
unchanged) is: *if* `(GUARD)` held at constants `(C_G, C_0^g)`, then
tags 7, 8, 11 would become fully `(P-sound)` at
`C_0 = 5 max(C_0^{slice}, C_0^g)` (anchor `5 max(3 x 10^13, C_0^g)`),
keeping their `(P-complete)` home classes (`H_ACAG^bal`, `R1`,
`A_dag`). Without `(GUARD)`:

| Tag | Branch | `(P-complete)` home class | Full `(P-sound)` |
|---|---|---|---|
| 7 | ACAG blocks | `H_ACAG^bal`, `c_7 = 2.4 x 10^12` | **refuted** (imported) |
| 8 | Euler (`R1`) | `R1`, `c_8 ~ 2.4 x 10^12` | **refuted** (imported) |
| 11 | Anchor | `A_dag`, `c_10 = 3 x 10^13` | **refuted** (imported) |

`Psi_9` does not change this table: composing a branch with `Psi_9`
would require the weak form for the branch's output candidate on every
longer truth, and Proposition 5.1 refutes exactly that (the exceptional
candidate `T` is accepted under `S`); in addition the `L >= 18` weak
form off `E_9` is now only conditional on MI (Theorem G1c). (Branch-specific abstention —
proving a branch never outputs an `E_9` candidate on an `E_9` truth —
is open and branch-specific; not addressed here.)

**Composition constants unchanged:**
`U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u W_band u H7^2` and
`C = 2^4149` (imported, [x9-word-soundness-506.md](x9-word-soundness-506.md)
Theorem 6.1; verifier [F] rechecks `125 * 2^40 < 2^4148 < 2^4149`).
`X10'` remains open: even with `(GUARD)`, the guarded branches cover
only `A_dag u R1 u H_ACAG^bal`, not all of `H_10`.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard3.py` (standard
library only; exact `Fraction`/integer arithmetic; no randomness).
Recorded output 2026-12-12:

```
[ok] K rows sum to 1
[ok] sum_y K(a,y)*Mtilde(c,y) = 56*[a=c]  (M = K^{-1}, Mtilde = 56M)
[ok] E[M^2|match] = 3307/3136, E[M^2|mismatch] = 59/3136 (exact)
[ok] alpha^9 < 17/10, alpha^18 < 3, alpha^32 < 6 (exact integers)
[ok] lambda^9 > 1/2, lambda^16 > 33/100, lambda^32 > 1/10 (exact)
[ok] 2.7 < e < 2.8 (exact partial sum + geometric tail)
[ok] ln2 in (0.693147, 0.693148); 1/ln2 < 73/50 (exact atanh series)
[ok] (27/10)^L >= 2L for L=2..500 (exact; ratio 2.7L/(L+1)>1 extends it)
[ok] E9 pair lengths: |S| = 600 = 3L/2, |T| = L = 400
[ok] T primitive (400 distinct rotations)
[ok] S: all 600 cyclic 399-mers distinct => singleton L-fibre, S in C506
[ok] S primitive (600 distinct rotations)
[ok] orders 1..71: c_j(S)*L == c_j(T)*h for every window (exact)
[ok] order 72: c(A C^70 A) is 1 in S, 0 in T (first difference)
    NUMERIC f_A(S) = f_A(T) = 0.5000
[ok] Psi9 completeness: Bernstein linear term <= (f+1/L) (exact)
[ok] Psi9 completeness exponent >= 24*(u+B_w); union over supp(g) <= 2^-u
[ok] Psi9 crude soundness margin FAILS for L>=11 (factor L; ratio at L=18 exact)
[ok] sharp MI: (T) threshold B_w<=782 at c=1,d=2,u=3; (E) holds for c<=1000 (exact)
[ok] Psi soundness (UM tau): tau_1 < gap/2 at C0 = 2^40 (exact)
[ok] UM exponent (corrected Var<=1/4): sufficient for L<=100000, u>=3 (exact)
[ok] Psi UM completeness exponent >= 100u (exact)
[ok] phi bound: (f+1/L)(u+B_w) <= 3u for u>=3 (exact pieces)
[ok] gate: 4^9 sweep absorbed at n >= C_G L(u+lnL), L>=18 (exact)
[ok] small-L crude margin FAILS from L=8 (factor L, exact)
[ok] small-L sharp Psi_{L-1}: tau < gap/2 for all L=2..17 at C0s=2^44 (exact loop)
[ok] small-L exponents: completeness coeff>=10000, soundness >=1000u (exact)
[ok] (3307/3136)^9 < 17/10, ^16 < 3; 3*59/3136 < 3/50 (exact)
[ok] UM completeness noise var: 19/400 <= 3/10 (exact; h=L only)
[ok] packet constant C = 10^15 dominates 25*C0 and 2*10^8*C_G (exact)
[ok] (3307/3136)*(15/14)^2 > 121/100 (exact; Sec. 6.2 ratio)
[ok] k=3 instance: orders 1..3 equal (L=22, h=33) (exact)
[ok] k=3 instance: S primitive, all 21-mers distinct; T primitive
    NUMERIC clean A9-count var under S = 754.400933 (mean 180.320000)
    NUMERIC clean A9-count var under T = 15.057600 (mean 180.320000)
[ok] clean A9-count variances differ exactly (second-moment evidence only)
[ok] gap-growth family m=9,50,200: order-1 equal, F_A9->1/2, numerator 16 (exact)
    NUMERIC gap-growth family ratio at m=200 = 0.006302
[ok] gap-growth ratio exceeds 1 at m=100000 (exact); no F_w-growing gap lemma
    NUMERIC alt-defect arc var at h=102 = 0.019608 (2/h)
    NUMERIC alt-defect arc var at h=402 = 0.004975 (2/h)
[ok] alt-defect family: S in C506(L), order-1 p=1/2, Var_arc = 2/h (exact)
    NUMERIC arc-count var (A^300C^300, L=400) = 5555.666667
[ok] Lemma3.1 UM bound false for arbitrary h (exact counterexample); h=L case unaffected
[ok] 125*2^40 < 2^4148 < 2^4149 (composition constants untouched)
OK: all guard3 checks passed
```

Every number used in Sections 3-5 is among the checked inequalities (38 [ok] lines; the two former soundness lines are replaced by the factor-L failure checks and the sharp small-L loop).

The computations are evidence for the finite instances only, except
where a witness is the whole content of a refutation (Proposition 5.1's
pair: the exact enumeration is part of the proof for that instance);
the all-parameter statements are the proofs in Sections 2-5.

## 9. Limitations

- Theorem G1c is weak-form, off `E_9` only, and its `L >= 18`
  soundness is conditional on MI (Section 3.2); the crude universal
  sufficient condition fails for every `L >= 11`, and the sharp
  small-count condition still fails for sufficiently large `L` at fixed
  `u` (the `B_w ~ log L` factor). `E_9` is nonempty (Proposition 5.1),
  so `Psi_9` is not `(GUARD)`. The audit found no counterexample pair
  off `E_9` at a certified `n >= C N*` (no upper bound on `N*` for
  `B > L` is proved, `X5(5)` open), and this repair finds none either:
  MI failure at the `X5(2)` lower-bound scale does not refute the
  conditional statement.
- Lemma 3.1's UM variance bound for arbitrary `h` was false as stated
  (arc vs hypergeometric; verifier [I]); completeness (`h = L`) is
  unaffected. UM soundness beyond `L <= 100000` is conditional on the
  pair's actual variance through MI-UM.
- The strong form of `(GUARD)` additionally needs uniformity over
  `4^L` candidates (Section 6.4, open).
- The fixed-order barrier (Proposition 5.2) covers threshold guards on
  linear frequencies of fixed order; second-moment and likelihood
  statistics are not refuted (Sections 6.2-6.3, open routes; the plain
  letter-count variance route is obstructed in Section 3.4(ii),
  labelled heuristic).
- The growing-order obstruction of Section 6.2 is a labelled scaling
  heuristic, not a lower bound. No word-RAM lower bound is claimed.
- `L <= 17` is handled unconditionally by Proposition 3.3 (full proof
  in this repair); the conditional main theorem is stated for
  `L >= 18`. The restricted crude range `L <= 10` for the main
  constants does not meet the scope lock and is not claimed as a
  theorem for `Psi_9` (`L >= 18` by construction).
- No Lean, no milestone claim, no change to `main`.

## Ledger

- **Question.** Packet `guard3`: design an `O(nL)` word-RAM guard for
  `L < h < 2L` accepting the true length-`L` truth and rejecting every
  `S in C_506` with `L < |S| < 2L` that could make a `B = L` branch
  output `T`, at `n >= C N*(B,L,delta)` uniform in `B >= L`,
  `0 < delta <= 1/8`, `eps = 1/20`; or give a rigorous obstruction;
  and if proved, combine with guard2 Proposition 3.2 into `(GUARD)`
  and state the tag 7/8/11 consequences.
- **Result.** **Repair complete as a conditional restatement;
  `(GUARD)` for `L < h < 2L` remains OPEN.** After audit `b6abac8c`
  (item 1 FAIL, exact factor-`L` gap): Theorem G1c — `Psi_9`
  (`O(nL)`, `C_G = 10^6`, `C_0 = 2^40`) completeness unconditional,
  weak-form soundness off `E_9` conditional on the exact inequality MI
  (Section 3.2); the crude universal condition
  `Lambda_9·3·52500·64·L < C_0` fails for every `L >= 11`. Proposition
  3.3 (`L <= 17`) is repaired **unconditionally** (sharp `(F_w+1/L) =
  2/L` cancellation, full proof). Corollary 3.4c conditional likewise
  (shift `25`). Lemma 3.1 corrected (UM bound false for arbitrary
  `h`; `h = L` unaffected). Section 3.4: an `F_w`-growing gap lemma is
  false (explicit order-1-equal family, numerator `16`, `F -> 1/2`),
  and the letter-count variance route is obstructed by an explicit
  family with `Var_arc = 2/h` (labelled scaling). Proposition 5.1:
  `E_9` contains a realisable `C_506` pair agreeing to order 71
  (`L = 400`, `h = 600`), refuting `Psi_9`; Proposition 5.2 extends
  this to every fixed order (both PASS the audit, unchanged).
  Growing-order thresholds are obstructed by an exact scaling
  computation (heuristic, labelled). A second-moment statistic
  separates the displayed pair exactly (variances `754.40` vs `15.06`)
  but no uniform `O(nL)` version is proved. Tags 7, 8, 11 unchanged
  (refuted imports); `U_aud'''` and `C = 2^4149` unchanged; conditional
  `(GUARD)` table restated.
- **Epistemic class.** Audit repair: one conditional theorem with
  explicit MI (completeness unconditional), one unconditional small-`L`
  theorem reproved with explicit constants, exact finite
  counterexamples to two false/failed auxiliary claims, and the
  previously proved fixed-order barrier with its exact finite witness;
  scaling obstructions labelled heuristic; `(GUARD)` explicitly open.
  Not a new unconditional guard, no Lean, no milestone claim.
- **Assumptions.** The #506 scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*`
  comparator knows `B` not `h`; Definition P with Definition V;
  audited `X5` items 1-4 and Lemma 1.1; guard2 Theorems A /
  Proposition 3.2 at their audited scopes; the repaired dominant-run
  hypothesis is not used (the `E_9` pair is a boundary-counting
  construction, verified directly).
- **Evidence.** Proofs in Sections 2-6; `verify_506_full_read_bl_guard3.py`
  recorded in Section 8 (38 exact `Fraction`/integer checks: channel
  constants, pair orders 1..71 and first difference at 72, `C_506`
  distinctness, corrected factor-`L` margin checks with exact ratios,
  sharp small-`L` loop `L = 2..17`, gap-growth and alt-defect families,
  Lemma 3.1 counterexample with exact arc variance `5555.67`, `k = 3`
  instance, second-moment exact variances, composition bookkeeping);
  independent audit at `b6abac8c` (23 exact checks there, items 2–4
  PASS) re-derived in this repair.
- **Failed approaches.** Unconditional `Psi_9` soundness via the crude
  `3u` bound: exact factor-`L` failure for `L >= 11` (audit F1).
  `F_w`-growing gap lemma: false (Section 3.4(i) family, numerator
  `16`, `F_{A9} -> 1/2`). Letter-count variance guard for
  `L < h < 2L`: obstructed by `Var_arc = 2/h` family (Section 3.4(ii),
  labelled scaling). UM-only guard: refuted by the `E_9` pair
  (order-1 equality). Linear-9 (+UM) guard as `(GUARD)`: refuted by
  the pair (orders `<= 71` equal). Any fixed-order threshold guard:
  refuted by Proposition 5.2's family. Cyclic-spectrum guards: blind
  by guard2 Lemma 2.3 (imported). Growing-order thresholds: scaling
  heuristic of Section 6.2 (labelled, not a proof). Union bound for
  the strong form: per-candidate exponents `Theta(u)` do not pay
  `2L` (Section 6.4, technique gap only).
- **Recommended next packet.** (i) Decide MI for `C_506` pairs off
  `E_9`: prove a differing small-count coordinate always exists with
  the Section 3.4 bounds (needs a `B_w`-free threshold or a
  `log`-free completeness argument), or exhibit a certified
  counterexample pair (needs an `N*` upper bound, `X5(5)`). (ii)
  Second-moment guard: prove (or refute) a uniform population gap for
  an `O(nL)`-computable second-order statistic separating every `E_9`
  pair at `n >= C N*`. (iii) Independent re-audit of this repair
  (Theorem G1c/MI, Proposition 3.3 sharp constants, Lemma 3.1
  correction). (iv) Strong-form uniformity: replace the `4^L` union
  bound by chaining/covering, or prove a composite lower bound.
- **Branch and commit.** `research/506-s49-g3fix-20261212`, based on
  `origin/research/506-s49-guard3-20261212` at `09539502` (new signed
  commits, history not rewritten); this note and
  `verify_506_full_read_bl_guard3.py` are committed on it (signed) and
  pushed to origin. Not merged.
