# The `B = L` length guard at the `N*` scale: no pairwise obstruction, the exact dominant-run information, and a partial guard (#506 milestone 2)

Status: **research note, repaired after its independent audit at `11209b18`, re-audited at `b68bf2b`, repaired again, re-audited a second time at `50c1a65b`, and the soundness proof paragraph repaired again after that second re-audit** (audit note `full-read-bl-guard2-audit-506.md` on `origin/research/506-s49-g2audit-20261212`, findings F1-F9; re-audit note `full-read-bl-guard2-reaudit-506.md` on `origin/research/506-s49-g2reaudit-20261212`, F9 further and N1-N3; second re-audit note `full-read-bl-guard2-reaudit2-506.md` on `origin/research/506-s49-g2reaudit2-20261212` at `50c1a65b`, Section 2.3): new information theorem, exact finite read-law computations, one partial guard, and the open composite test. This second repair changed: Theorem A now hypothesises `q_S != q_T` (F9); the variance threshold is `tau_{n,u} = 6 L sqrt(0.05 L u/n)` and completeness is re-proved with an exponent scaling as `u` (N1); the soundness deviation is `(3077/45000)(L/h)` with the centring and `h`-monotonicity steps (N2/N3), and the displayed `tau'' >= L/28` is removed and refuted; the shipped verifier's block [F] checks the corrected constants. This third repair changed only the soundness proof paragraph (the correct `tau''/2` split, exponents `>= 4u/3` and `>= 8320u`, total failure `<= 2^-u`), the consequence prose repeating `q_S != q_T`, and the shipped verifier's corresponding checks/labels; no statement changed; the strong `(GUARD)` for all `h > L` was **OPEN** at that point: the proof in [full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (audited, with repairs) rests on Lemma CV, which is refuted for this read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` (see [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) restores, for the modified test `Psi_U'`, only the `L < |S| < 2L` part of the strong guard (Theorem SG-2L), so `h = 2L`, `h > 2L` and everything needing all `|S| > L` were open at that point. **Update 2026-12-13:** [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited: PASS with repairs R-1..R-3 and verifier items V-1..V-2) supplies the `h >= 2L` part for the modified test `Psi_long`, modulo its Section 2 imports at their audited scopes; with Theorem SG-2L for `L < h < 2L` this yields the strong `(GUARD)` for all `h > L`, at exactly `eps = 1/20`, for the contiguous circular uniform-start read model, with `B >= |S|` in soundness; downstream items that need more than the guard (`X10'`'s decoder/slice half) remain open; `X10'` still needs its decoder half. **Update 2026-12-13:** Lemma 3.1(1) below (the exact hypergeometric `Var(C_a)`) is **REFUTED** for the contiguous-window read model by `S = A^13 C^14`, `L = 18` (`Var(C_A) = 34/3`, not `14/9`); Lemma 3.1(4) (`Var(X_a) <= 0.27 L` for `h >= 2L`) is **REFUTED** by `S = A^18 C^18`, `h = 36 = 2L`, `L = 18` (`Var(X_A) = 130897/5400 > 243/50 = 0.27 L`). The variance inputs of Proposition 3.2's proof are affected, and its statement is not re-assessed here. Session 50, 2026-12-12, branch `research/506-s49-g2fix3-20261212`, based on `origin/research/506-s49-g2fix2-20261212` at `87f1363` (itself based on `origin/research/506-s49-g2fix-20261212` at `f040a20`, itself based on `origin/research/506-s49-guard2-20261212` at `2b72b616`, itself based on `origin/optimal-noisy` at `f5e762c6`). Exactly `epsilon = 1/20` symmetric substitution; no other noise rate is considered. No Lean, no manuscript or slide change, no merge, no GitHub post. It does **not** solve milestone 2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of common length `L`; the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V, `VERIFY_u`, `C_506`, `N*`, `X10'`; `X5` items 1-4);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the `(GUARD)` statement, the refuted guard forms, the `h = 2L` doubled-family
ambiguity, `N*(L+1,L,1/8) <= 36 L^5`, `N*(2L,L,1/8) <= 160 L^5`, the spike
lemma, the Euler-branch refutation);
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
with
[full-read-bl-anchor-soundness-audit-506.md](full-read-bl-anchor-soundness-audit-506.md)
(the `h = L+1` anchor witness `S = A^9 C^392`, `T = A^9 C^391`, the mixture
expectation, and its refutation of full `(P-sound)` for tags 11 and 8);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) (tag 7
full `(P-sound)` already refuted; imported);
`full-read-bl-guard-506.md` at `f832fb04` of
`origin/research/506-s49-blguard-20261212` **with its independent audit**
`full-read-bl-guard-audit-506.md` at
`4426b851` of `origin/research/506-s49-blgaudit-20261212` (the dominant-run
collision **repaired**: `R >= h-9`, or the general bound
`((h-R+g)/h) 2(g+8)`; exact range `8(g+8)^2 <= h`; the `g = 1..8` anchor
extension is finite computation; the tag-7 witness is valid but not new; the
linear-window identity and the `h = 2L` ambiguity; `(GUARD)` OPEN);
`x9-certified-length-frontier2-506.md`
at `88518585` (the `h = 2.2L` and `h = 2L` X9' refutations, for how length
stages are defeated);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md)
(the shared `VERIFY_u`, the tag table, the branch table).

Companion finite verifier:
[`verify_506_full_read_bl_guard2.py`](verify_506_full_read_bl_guard2.py)
(standard library only; exact `Fraction`/integer arithmetic; no randomness;
no floating point in any decision; lines whose value is a decimal are labelled
NUMERIC).

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**, **conjecture** (labelled, unproved).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`, `t = log2(1/delta) >= 3`, `u >= 3` an integer exponent and
`C_506 = C_506(L)` is the #506 truth class of [composition3-promise-506.md](composition3-promise-506.md).
For words `S`, `T` of length at least `L`, `q_S`, `q_T` are their length-`L`
read laws, `D_B(q_S,q_T) = -ln sum_y sqrt(q_S(y) q_T(y))` is the Bhattacharyya
divergence and `N*(B,L,delta)` is the minimax sample requirement whose
comparator knows `B` but not `h`.

- **Theorem A (pairwise information is always within a constant of `N*`;
  proved here, Section 2).** For every `L >= 2`, every `B >= L`, every
  `0 < delta < 1/2` and every `S, T in C_506` with `q_S != q_T`
  (equivalently `rho < 1`, so `D_B > 0`) and `|S|, |T| <= B`:

  ```
  pairwise requirement at delta   <=  ln(1/(2 delta)) / D_B(q_S,q_T)
                                  <=  ln(1/delta) / D_B(q_S,q_T),
  minimax requirement  N*(B,L,delta) >=  ln(1/(1-(1-2 delta)^2)) / (2 D_B(q_S,q_T)),
  ```

  so the pairwise requirement is at most `C_s(delta) N*` with
  `C_s(delta) = 2 ln(1/(2 delta)) / ln(1/(1-(1-2 delta)^2))`, and at most
  `C_ML(delta) N*` with `C_ML(delta) = 2 ln(1/delta) / ln(1/(1-(1-2 delta)^2))`;
  at `delta = 1/8` (i.e. `u = 3`), `C_s = 4 ln 2 / ln(16/7) = 3.3539...` and
  `C_ML = 6 ln 2 / ln(16/7) = 5.0308...` (the value displayed before the
  repair: the ML argument proves `C_ML`, while `C_s` needs the extra
  `TV >= 1 - rho^n` step of Section 2). **Consequently no pair
  of class truths with `q_S != q_T` can force a `(P-sound)` branch to abstain at `n >= C_0 N*`,
  and the `B = L` slice `(P-complete)` is not threatened by pair closeness
  between such pairs.**
  Any obstruction to `(GUARD)` is composite (all `4^L` length-`L` candidates
  at once) or computational (word-RAM), never a "pair with too small chi^2".
- **Proposition B (dominant-run information; proved + verified finite,
  Section 2).** For a two-run truth `S = A^a C^{h-a}` (`h = L+g`) and
  `T = A^a C^{L-a}` with `g = 1`, the `h` linear windows of `S` are exactly
  the `C`-starting rotations of `T` (all `L-a+1` of them) together with all
  `a` rotations of `U = A^{a-1} C^{L-a+1}`; the `A`-starting rotations of
  `T` are absent, so `q_S != q_T`, while the cyclic front end is blind to
  the rotation offset (Lemma 2.3). The length
  information is carried by the **linear** letter-count / run-length
  histogram and by the wrap position of the run inside the read, which the
  cyclic `k`-spectrum is invariant to by definition (Lemma 2.3). Exact full
  read-law KL at `L = 4..8`: `1.008913, 0.838722, 0.716454, 0.624429,
  0.552694` (NUMERIC values of exact rational sums); at `L = 400` the exact
  letter-count marginal KL is `4.159531e-05` for the anchor pair
  (`L^2 KL = 6.655`).
- **Proposition C (partial guard for `h >= 2L`; proved, Section 3.1).** With
  `lambda' = 6`, `C_G = C_0 = 2^28`, the letter-count variance test (accept
  `g` iff `Var_hat_a <= V_a(g) + tau(n,u)` for every letter `a`, with
  `tau(n,u) = 6 L sqrt(0.05 L u/n)` and `V_a(g)` the exact noisy variance
  under `g`) satisfies the `(GUARD)` completeness clause and the `(GUARD)`
  soundness clause for every truth with `|S| >= 2L`, in `O(nL)` work.
  **Update 2026-12-13:** the soundness clause is not established under the
  contiguous-window model: [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
  Section 8 re-audits Proposition 3.2 and refutes Lemma 3.1(1)/(2)/(4);
  the `h >= 2L` half is instead supplied for `Psi_long` by that note
  (new, independently audited).
- **`(GUARD)` for `L < |S| < 2L`: restored for the modified test `Psi_U'`** by
  [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L (after its audit
  repairs R-1..R-8). For the original `Psi_U` the exact missing step is stated in Section 3.2; `h = 2L` and
  `h > 2L` were open. **Update 2026-12-13:** the `h >= 2L` half is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited PASS with repairs R-1..R-3 and verifier items V-1..V-2), so with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness and the Section 2 imports at their audited scopes); `X10'`'s decoder/slice half remains open. The known obstructions (fixed-order cyclic spectrum, linear
  `k`-window law at `h = 2L`, exact-match, order-`L` law, fixed-span) are
  imported; by Theorem A no pairwise-statistical obstruction can exist
  for pairs with `q_S != q_T`.
- **Composition (Section 5).** `U_aud'''` and `C = 2^4149` are unchanged.
  Conditional on `(GUARD)` at constants `(C_G, C_0^g)`, the `(L,2L)` part of tags 7, 8 and 11
  becomes `(P-sound)` at the imported conditional constants
  `C_0 = 5 max(C_0^{slice}, C_0^g)`, where `C_0^{slice}` is `2.4 x 10^12`
  (tag 7), `max(c_8, 1.4 x 10^12)` (tag 8, `c_8 ~ 2.4 x 10^12`) or
  `3 x 10^13` (tag 11), each
  keeping its `(P-complete)` home class; with the repaired Theorem SG-2L this is for `Psi_U'` on
  `L < |S| < 2L` only, and `h = 2L`/`h > 2L` were open. **Update 2026-12-13:** the `h >= 2L` half is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited PASS with repairs R-1..R-3 and verifier items V-1..V-2), so with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness and the Section 2 imports at their audited scopes); `X10'`'s decoder/slice half remains open. `X10'` still needs the union of the
  home classes to cover `R0`, so it is not discharged by the guard alone.

## 1. Setting

### 1.1 Read law and `C_506`

`S in C_506(L)` is a primitive circular DNA word of length `h = |S| >= L`
whose own-length `L`-spectrum fibre is a singleton ([composition3-promise-506.md](composition3-promise-506.md)
Section 1.1). A read is a uniform-start oriented length-`L` window of `S`,
each coordinate passed through `K` independently:
`q_S(y) = (1/h) sum_{r in Z_h} prod_{j=0}^{L-1} K(y_j, S_{r+j})`; `p_S` is the
clean window law (uniform over the `h` starts with multiplicity) and
`q_S = K^{tensor L} p_S`. `K` is invertible with inverse `M` (`59/56`
diagonal, `-1/56` off diagonal).

### 1.2 Definition P, Definition V and `(GUARD)`

Definition P and Definition V are as in [composition3-promise-506.md](composition3-promise-506.md)
Section 3.2 (audited): a branch `q = (H_q, N_q, out_q)` in worst-case `O(nL)`
word-RAM work, returning `ABSTAIN` or a `VERIFY_u`-verified `(g,C)`, is
*promise-certified* with `C_0 >= 1`, `c_q` if `(P-complete)` holds on `H_q`
at `n >= N_q(B,L,u)`, `N_q <= c_q N*(B,L,2^-u)`, and `(P-sound)` holds for
every `S in C_506` with `|S| <= B` at `n >= C_0 N*(B,L,2^-u)`. No soundness
of `VERIFY_u` is assumed.

`(GUARD)` is the shared length test of [full-read-length-guard-506.md](full-read-length-guard-506.md)
Section 6.1: there are absolute constants `C_G, C_0` and a randomized
worst-case `O(nL)` word-RAM test `Psi(Y_1..Y_n, g, u)` (`|g| = L`) such that
for all `L >= 2`, `B >= L`, `u >= 3`, `S in C_506` with `|S| <= B`:

- (completeness) if `|S| = L`, `g` a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;
- (soundness, strong form) if `|S| > L` and `n >= C_0 N*(B,L,2^-u)`, then
  `Pr[exists length-L g : Psi accepts g] <= 2^-u`.

The weak form fixes `g` in the soundness clause. Both forms are addressed
below.

### 1.3 Yardstick

`N*(B,L,delta)` is the minimax requirement over `{S in C_506 : |S| <= B}`
with a comparator that knows `B` but not `h`. The audited `X5` items give:
monotonicity in `B`; `N* >= c_B B^4 t/L` for `B > L` with `c_B = 1/52500`;
`10^-8 L(t + ln L) <= N*(L,L,delta) <= 15000 L(t + ln L)`; and `N* >= 1`
(imported from [composition3-promise-506.md](composition3-promise-506.md) Section 1.2
and [full-read-length-guard-506.md](full-read-length-guard-506.md) Section 1.1).
Also `N*(L+1,L,1/8) <= 36 L^5` and `N*(2L,L,1/8) <= 160 L^5` (proved in the
length-guard note, audited).

## 2. Information first: no pair with `q_S != q_T` can force abstention (item 1)

The packet asks for the KL (or chi^2) of the full read laws of the
dominant-run pairs and a comparison with `N*` at the true `B`, and for the
consequence if separation needed `n >> C N*`. The comparison is settled for
*every* pair with `q_S != q_T` at once by the two-point lower bound that defines a minimax
requirement, so no such pair can need more than a constant times `N*`.

**Lemma 2.1 (two-point bounds; proved here).** Let `P = q_S`, `Q = q_T` with
`q_S != q_T`, i.e. `rho < 1`, `rho = sum_y sqrt(P(y) Q(y))` and `D_B = -ln rho`. For
`n` reads and any test with errors at most `delta` under both `P^{tensor n}`
and `Q^{tensor n}`:

```
(1 - 2 delta) <= TV(P^n, Q^n) <= sqrt(1 - rho^{2n}).
```

Hence `n >= ln(1/(1-(1-2 delta)^2)) / (2 D_B)`. Conversely:

- the maximum-likelihood test has error at most `rho^n` under each
  hypothesis, so `n >= ln(1/delta)/D_B` suffices;
- since `TV >= 1 - rho` (as `1 - rho = (1/2) sum_y (sqrt p - sqrt q)^2
  <= (1/2) sum_y |p-q| = TV`), `rho^n <= 2 delta` gives `TV >= 1 - 2 delta`,
  and the optimal test has maximum error `(1 - TV)/2 <= delta`; so
  `n >= ln(1/(2 delta))/D_B` suffices too.

*Proof.* The first inequality is the standard two-point bound
`max(err_P, err_Q) >= (1 - TV)/2`. For the second, `TV = (1/2) sum |p-q| =
(1/2) sum |sqrt p - sqrt q|(sqrt p + sqrt q) <= (1/2) sqrt( (sum (sqrt p -
sqrt q)^2)(sum (sqrt p + sqrt q)^2) )` by Cauchy-Schwarz, and
`sum (sqrt p - sqrt q)^2 = 2(1-rho)`, `sum (sqrt p + sqrt q)^2 = 2(1+rho)`,
so `TV <= sqrt(1-rho^2)`. For product measures `rho(P^n,Q^n) = rho^n`. The
ML error under `P` is `P(q >= p) <= sum_{q >= p} p <= sum sqrt(pq) = rho`, and
symmetrically under `Q`. For the sharper upper bound, `1 - rho = (1/2) sum
(sqrt p - sqrt q)^2 <= (1/2) sum |p - q| = TV`; if `rho^n <= 2 delta` then
`TV >= 1 - rho^n >= 1 - 2 delta`, and the optimal test has both errors
`(1 - TV)/2 <= delta`. `[]`

**Theorem A (proved here).** *For every `L >= 2`, `B >= L`, `0 < delta < 1/2`
and `S, T in C_506` with `q_S != q_T` and `|S|, |T| <= B`:*

```
ln(1/(2 delta)) / D_B(q_S,q_T)  <=  C_s(delta) N*(B,L,delta),
C_s(delta) = 2 ln(1/(2 delta)) / ln(1/(1-(1-2 delta)^2)),
ln(1/delta) / D_B(q_S,q_T)      <=  C_ML(delta) N*(B,L,delta),
C_ML(delta) = 2 ln(1/delta) / ln(1/(1-(1-2 delta)^2)).
```

*At `delta = 1/8`: `C_s = 4 ln 2 / ln(16/7) = 3.3539...` and
`C_ML = 6 ln 2 / ln(16/7) = 5.0308...`. In particular at `n >= C_0 N*` with
`C_0 >= C_ML(delta)` the optimal pairwise test for `(S,T)` has error at most
`delta`, for every pair with `q_S != q_T` simultaneously; `C_0 >= C_s(delta)` suffices.*

*Proof.* Both `S` and `T` lie in the finite class over which `N*` is the
minimax requirement, so `N*` is at least the two-point requirement of
Lemma 2.1. Divide the upper bound by the lower bound. The hypothesis
`q_S != q_T` is exactly `rho < 1`; distinct words alone do not imply it in
general (F9), though it holds for the pairs of Section 2.1 by Proposition 2.2
and invertibility of `K^{tensor L}`. `S = T` would give `D_B = 0`. `[]`

**Consequences (proved here).**

1. *No pair with `q_S != q_T` forces abstention.* A `(P-sound)` branch that abstains on such a pair
   loses `(P-complete)` on that pair; Theorem A says such a pair never makes this
   necessary at the `N*` scale, because the optimal pairwise test separates
   it there. In particular the packet's premise "if separation needs
   `n >> C N*` for some pair with `B = |S|`" is realized by **no** pair of
   class truths with `q_S != q_T`.
2. *The `B = L` slice is safe.* The `(P-complete)` obligation on the slice
   `h = L` (e.g. `X10'` with `B = L`) cannot be lost to a closeness argument
   between two class truths with `q_S != q_T`. The slice difficulty is the `O(nL)` algorithm,
   not the information.
3. *Shape of any `(GUARD)` obstruction.* It must be composite in the
   `4^L` candidates (the union bound costs `2L` in the exponent,
   [composition3-audit-506.md](composition3-audit-506.md) Section 4.2) or
   computational (a word-RAM lower bound); a two-point chi^2 obstruction for
   pairs with `q_S != q_T` is impossible.

### 2.1 Exact read-law KL of the dominant-run pairs

The dominant-run collision is now the **repaired** statement of
`full-read-bl-guard-audit-506.md`: a truth
`S` of length `h = L+g` with a run of length `R >= h-9` (or the general bound
`((h-R+g)/h) 2(g+8)`) presents the length-`L` cyclic-spectrum branches with
`D(T)` for `T = S` minus `g` letters of the run whenever `8(g+8)^2 <= h` and
`n >= n0(L) = max(10^14, 2^27 L^2 alpha^18)` (the concentration hypothesis of
Theorem 2.3 of `full-read-bl-guard-506.md`; the collision is only a
high-probability statement at `n0`).
For such a pair the *full* read laws are nevertheless different, and their
exact KL is computed here at small `L`.

**Proposition 2.2 (rotation-offset decomposition; proved here).** *Let
`h = L+1`, `1 <= a <= L-1`, `S = A^a C^{h-a}`, `T = A^a C^{L-a}` and
`U = A^{a-1} C^{L-a+1}`. The multiset of the `h` linear length-`L` windows
of `S` is exactly*

```
{ C^m A^a C^{L-a-m} : 0 <= m <= L-a }  u  { A^{a-1-x} C^{L-a+1} A^x : 0 <= x <= a-1 },
```

*while the `L` windows of `T` are `{ C^m A^a C^{L-a-m} : 0 <= m <= L-a } u
{ A^j C^{L-a} A^{a-j} : 1 <= j <= a-1 }`. Hence `p_S != p_T` and
`q_S != q_T`.*

*Proof.* A window of `S` misses one position. Missing a `C` at position `y`
gives `C^{h-1-y} A^a C^{y-a}`, i.e. `C^m A^a C^{L-a-m}` with `m = h-1-y`
ranging over `0..L-a`. Missing an `A` at `x` gives
`A^{a-1-x} C^{h-a} A^x = A^{a-1-x} C^{L-a+1} A^x`. The windows of `T` are its
rotations, displayed. Equality of the normalized multisets would need every
`T`-rotation to appear with integer multiplicity `h/L = (L+1)/L`, impossible;
so `p_S != p_T`, and `q_S != q_T` since `K^{tensor L}` is invertible. `[]`
(verifier block [E] checks both multisets and `p_S != p_T` exactly for
`L = 5, 6, 7` and all `a`.)

The same window census for general `g` gives the `h`-term mixture over the
two-run words `A^{a-j} C^{L-a+j}`, `j = 0..min(a,g)`, with integer
multiplicities; the verifier computes the KL directly for `g = 1` (the table)
and does not use a two-term formula.

**Consequence for the KL.** By Proposition 2.2 and the support inclusion
the two read laws differ, so `KL(q_S||q_T) > 0`; no closed form is claimed.
The exact values (verifier block [C], exact rational read weights; the
decimal is NUMERIC):

| `L` | `a` | `h` | `KL(q_S||q_T)` | `KL(q_T||q_S)` | `KL(count_A)` | `L^2 KL(q_S||q_T)` |
|---|---|---|---|---|---|---|
| 4 | 2 | 5 | 1.008913 | 0.882285 | 0.407213 | 16.143 |
| 5 | 2 | 6 | 0.838722 | 0.708337 | 0.292504 | 20.968 |
| 6 | 2 | 7 | 0.716454 | 0.591366 | 0.220294 | 25.792 |
| 7 | 2 | 8 | 0.624429 | 0.507340 | 0.171717 | 30.597 |
| 8 | 2 | 9 | 0.552694 | 0.444053 | 0.137410 | 35.372 |

At `L = 400`, `S = A^9 C^392`, `T = A^9 C^391` (the anchor witness), the exact
letter-count marginal KL is `4.159531e-05` for the letter `A` and
`1.294650e-05` for `C` (NUMERIC values of exact rational sums;
`L^2 KL = 6.655` and `2.071`). By data processing it is a lower bound on the
full `KL(q_S||q_T)`, which is therefore at least `4.159531e-05` at that
instance. The count-based pairwise test at that instance needs at most
`(u + ln 2)/4.159531e-05 <= 2.96 x 10^4 u` reads for `u >= 3` (the asymptotic
coefficient is `1/4.159531e-05 = 2.404 x 10^4`; at `u = 3` the value is
`2.9596 x 10^4 u`, and the earlier display `2.4 x 10^4 u` is false for every
finite `u`), which is at most
`25 N*` at `B = 401` by `N* >= c_B B^4 u/L >= 3690` at `u = 3`. The table's
`L^2 KL(q_S||q_T)` column is finite evidence for an `L^{-2}` scaling, not a
general bound.

### 2.2 Which statistic carries the information

**Lemma 2.3 (the cyclic spectrum is blind to the wrap; proved here).** *For
every word `y` of length `L` and every rotation `y'` of `y`, the cyclic
`k`-spectrum of `y` equals that of `y'`, for every `k <= L`. Hence any statistic
that factors through the per-read cyclic `k`-spectra is invariant under
rotating each read.*

*Proof.* The cyclic windows of `y` are the same multiset as those of `y'`.
`[]`

Under a dominant-run truth the missed block slides, so the wrap position of
the run inside the linear read changes while the cyclic spectrum does not.
The information sits in the **linear** read's:

- letter-count / run-length histogram (the exact A-count is `a` or `a-1`
  according to whether the missed position is an `A`; general `g` gives
  `a - #A`(missed block));
- boundary (wrap) position of each run, i.e. the offset of the run start
  inside the read;
- order of the letters along the read (the read is a linear word, and its
  prefix/suffix are the two sides of the deleted block).

None of these is a function of the cyclic spectrum, and all of them are
`O(nL)` computable. This answers the packet's "which statistic carries the
information": the read-boundary statistics, not the cyclic spectrum.

## 3. The guard (item 2): partial positive, then open

`(GUARD)` asks for one test working for every `h > L`. The information is
there (Theorem A), but the `O(nL)` composite test over all `4^L` candidates is
the open difficulty. This section proves the `h >= 2L` half and isolates the
open regime `L < h < 2L`.

### 3.1 The variance test

For a length-`L` candidate `g` and letter `a` put
`c_a(g)` = number of `a` in `g`, and

```
V_a(g) = c_a(g) (19/20)(1/20) + (L - c_a(g)) (1/60)(59/60)
       = 19 c_a(g)/400 + 59(L - c_a(g))/3600,
tau(n,u) = 6 L sqrt(0.05 L u / n),
Psi: accept g  iff  Var_hat_a <= V_a(g) + tau(n,u) for every letter a,
```

where `Var_hat_a = (1/n) sum_i (X_{i,a} - bar X_a)^2` is the empirical variance
of the count `X_{i,a}` of `a` in read `i`. The test receives `u` as an
argument (the `(GUARD)` statement is `Psi(Y_1..Y_n, g, u)`), so the threshold
may depend on it; with a `u`-free threshold `n tau^2` is constant in `n` and
the completeness exponent does not scale with `u` (N1).

**Lemma 3.1 (facts; proved here; parts (2) and (4) restated after the audit).**
*Let `h >= L` and `p_a = c_a(S)/h`.*

> **REFUTED for the repository's read model (2026-12-13; kept as history).**
> `C_a` is the count in a uniform-start *contiguous* circular window, not in a
> uniform `L`-subset. Part 1: `S = A^13 C^14`, `h = 27`, `L = 18`, `a = A` gives
> `Var(C_A) = 34/3` (hypergeometric `14/9`). Part 4 at `h >= 2L`: `S = A^18 C^18`,
> `h = 36`, `L = 18` gives `Var(C_A) = 163/6` and `Var(X_A) = 130897/5400 >
> 243/50 = (27/100)18`. Part 2's lower bound is also false as stated:
> `S = (ACGT)^2`, `h = 8 = 2L`, `L = 4` gives
> `Var(X_A) - 19L/400 = -28/300 < (7/90)L/h`. Kernel-checked for the variance lower bound in
> `AssemblyP1.Noisy5BLGuardRandom` (part 1 instance); see
> [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md).

1. *`Var(C_a) = L p_a (1-p_a) (h-L)/(h-1)` exactly (hypergeometric), and for
   `h >= 2L` this is at least `L p_a (1-p_a)/2`.*
2. *(restated) Some letter has `p_a >= 1/4`; for every such letter
   `1-p_a >= 1/h` (primitivity), and for `h >= 2L`*
   `Var(X_a) - 19L/400 >= (7/90) L/h.`
   *(The former claim `max_a p_a(1-p_a) >= 3/16` is false, e.g. for
   `S = A^{h-1} C`, and is not used.)*
3. *Under a length-`L` truth `g`, `Var(X_a) = V_a(g) <= 19L/400`.*
4. *(restated) For `h >= 2L`, the fourth central moment of `X_a` is at most
   `2.2 L^3`, and `Var(X_a) <= 0.27 L`. (The former claims
   `Var(X) >= Var(clean)` and `mu_4 <= 2L^3` are false: at `L = 2` the
   displayed bound gives `16.9766 > 16`.)*

*Proof.* (1) is sampling `L` of `h` positions without replacement;
`(h-L)/(h-1) >= 1/2` is `h >= 2L-1`. (2) `sum p_a = 1` gives some
`p_a >= 1/4`; a primitive circular `S` has `c_a(S) <= h-1`, so
`1-p_a >= 1/h`. Condition on the clean count `C_a`:

```
E[X_a | C_a] = L/60 + (14/15) C_a,
Var(X_a | C_a) = 59L/3600 + 112 C_a/3600,
Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var(C_a),
```

so with `Var(C_a) = L p_a(1-p_a)(h-L)/(h-1)`,

```
Var(X_a) - 19L/400
  = L(1-p_a)[ -112/3600 + (196/225) p_a (h-L)/(h-1) ]
  >= L(1-p_a)(7/90) >= (7/90) L/h,
```

because `p_a >= 1/4` and `(h-L)/(h-1) >= 1/2` give
`-112/3600 + (196/225)(1/4)(1/2) = 7/90`. (3) is the Poisson-binomial
variance at `h = L`, maximized at `c_a = L`. (4) Given the window `W`,
`X_a` is a sum of `L` independent Bernoullis with `V(W) <= 19L/400` and
fourth central moment `<= 3V(W)^2 + V(W)`. With
`X - mu = (X - E[X|W]) + (E[X|W] - mu)` and `(u+v)^4 <= 8(u^4+v^4)`,

```
mu_4 <= 8( 3(19L/400)^2 + 19L/400 + E[(E[X|W]-mu)^4] ).
```

`E[(E[X|W]-mu)^4] = (14/15)^4 E[(C_a - E C_a)^4] <= L^2 Var(C_a) <= L^3/4`
since `|C_a - E C_a| <= L`; hence
`mu_4 <= 8(3(19L/400)^2 + 19L/400 + L^3/4) <= 2.2 L^3` for `L >= 2`.
Finally `Var(X_a) = E Var(X_a|W) + (196/225) Var(C_a) <= 19L/400 + 49L/225
= 191L/720 <= 0.27 L`. `[]`

**Proposition 3.2 (partial `(GUARD)`: the `h >= 2L` half; proved here).**
*`Psi` is deterministic, `O(nL)` word-RAM, and with `C_G = C_0 = 2^28` it
satisfies:*

- *(completeness) if `|S| = L`, `g` a rotation of `S` and
  `n >= C_G L(u + ln L)`: `Pr[Psi accepts] >= 1 - 2^-u`;*
- *(soundness, strong form, for `|S| >= 2L`) if `S in C_506`, `|S| >= 2L`,
  `B >= |S|` and `n >= C_0 N*(B,L,2^-u)`:
  `Pr[exists length-L g : Psi accepts g] <= 2^-u`.*

*Proof.* Work is `O(nL)` (count letter occurrences; `V_a(g)` in `O(L)`).
Completeness: fix `a`. With `W_i = (X_{i,a} - mu_a)^2 - V_a`,
`Var_hat_a - V_a = (1/n) sum_i W_i - (bar X_a - mu_a)^2`, `E W_i = 0`,
`Var(W_i) <= 3V_a^2 + V_a` and `|W_i| <= L^2 + V_a`; Bernstein gives

```
Pr[Var_hat_a - V_a >= tau]
  <= 2 exp(-n tau^2 / (8(3V_a^2 + V_a + (L^2+V_a) tau/6))),
```

(the range term `L^2 tau/6` is part of the display). Here
`n tau^2 = 1.8 L^3 u` (this is where the `u` in the threshold enters) and
`V_a <= 0.0475 L`. At `n >= C_G L(u + ln L)`,
`tau^2 <= 1.8 L^2 u/(C_G(u + ln L)) <= 1.8 L^2/C_G`, so `tau/L <= 8.2e-5`;
the exponent is then at least `1.8 L^2 u/(8(C L^2 + D L + E))` with
`C = 8.2e-5/6`, `D = 3(19/400)^2 + (19/400)8.2e-5/6`, `E = 19/400`, which
is increasing in `L` and equals `14.73u` at `L = 2`, hence at least `14u`
for every `L >= 2` (N1; verifier block [F]). The mean-centering term
`Pr[|bar X_a - mu_a| >= sqrt(tau/2)]` has Bernstein exponent at least
`10^4 u` (verifier block [F]). The union over at most four letters and the
two terms gives failure at most `16 e^{-14u} <= 2^-u` for `u >= 3`.

Soundness: let `a` maximize `p_a`, so `p_a >= 1/4`. By Lemma 3.1(2),
`sigma^2 = Var(X_a) >= 19L/400 + (7/90)L/h`, while every threshold is at
most `19L/400 + tau` because `V_a(g) <= 19L/400`. At `n >= C_0 N*` with
`B >= h > L`, `N* >= c_B h^4 u/L`, so
`tau^2 = 1.8 L^3 u/n <= 1.8 L^4/(C_0 c_B h^4)` (the `u` cancels) and
`tau <= 0.0188 L^2/h^2`; with `h >= 2L` this gives `tau <= 0.0094 L/h` and
the deviation `tau'' = (7/90)L/h - tau >= (3077/45000) L/h` (N2). The
displayed `tau'' >= L/28` of the previous repair is **false**: at `L = 10`,
`h = 20` the truth `S = A^19 C in C_506` (its spectrum has exactly `L`
windows containing a `C` with total `C`-incidence `L`, so `c_C = 1`, and
`A^10` occurs `h - L` times, forcing `h = 20`) has exact margin
`Var(X_A) - 19L/400 = 91/450 < 10/28 = L/28` (verifier block [F]).
(With the `u`-free threshold the same chain gives
`tau'' >= (13019/180000)L/h` and the re-audit's exponents `>= 6u` centred /
`>= 3u/2` split, but that threshold is not used: its completeness clause is
false for large `u`, as re-proved above; N1.)
Put `S_2 = (1/n) sum_i (X_{i,a} - mu_a)^2` and
`D = (bar X_a - mu_a)^2`, so `Var_hat_a = S_2 - D`. Every candidate
threshold satisfies `V_a(g) + tau <= 19L/400 + tau <= sigma^2 - tau''`, so
acceptance is contained in the bad event
`{Var_hat_a <= sigma^2 - tau''}`. This event is contained in
`{S_2 <= sigma^2 - tau''/2} union {(bar X_a - mu_a)^2 > tau''/2}`: if
`S_2 > sigma^2 - tau''/2` and `(bar X_a - mu_a)^2 <= tau''/2` then
`Var_hat_a = S_2 - (bar X_a - mu_a)^2 > sigma^2 - tau''`. (The former
`3tau''/2` split is false: `sigma^2 = 10`, `tau'' = 2`, `S_2 = 15/2`,
`(bar X_a - mu_a)^2 = 1/2` satisfies both of its good conditions yet
`Var_hat_a = 7 <= 8 = sigma^2 - tau''`; it would only prove
`Var_hat_a > sigma^2 - 2tau''`. Verifier block [F].) Bernstein with
`mu_4 <= 2.2L^3` and `Var(X_a) <= 0.27L` gives, for deviation `tau''`, a
centred coefficient `coef_c >= 4/3`; for deviation `tau''/2` the Bernstein
denominator is no larger, so the `S_2` exponent is at least
`(coef_c/4) u (h/L)^2 >= (1/3) u (h/L)^2 >= 4u/3` (the `(h/L)^2` is kept,
so no "minimum at `h = 2L`" is asserted without proof; N3). The mean term
`Pr[(bar X_a - mu_a)^2 > tau''/2]` has exponent at least
`260u h^3/L >= 8320u` (the mean-term coefficient is `>= 260`, and
`h^3/L >= 8L^2 >= 32`; verifier block [F]). With prefactor `2` on each
Bernstein term,
`Pr[bad] <= 2 exp(-4u/3) + 2 exp(-8320u) <= 4 exp(-4u/3) <= 2^-u`
for `u >= 3`, where the last step is by cubing: it is equivalent to
`64 <= (e^4/8)^u`, and `e >= 27/10` gives
`(e^4/8) >= (27/10)^4/8 > 6` with cube `>= 64` (verifier block [F]).
So `Var_hat_a > 19L/400 + tau` with probability at least `1 - 2^-u`, and
no `g` is accepted. `[]`

**What this does and does not give.** It is a proved `(GUARD)`-type test on the sub-regime
`h >= 2L` with explicit absolute constants (so the composite union over `g`
is handled). It is **not** `(GUARD)`: the regime `L < h < 2L` is untouched.

### 3.2 The open regime `L < h < 2L`

For `h = L+g` with `1 <= g < L`, the hypergeometric factor is
`(h-L)/(h-1) = g/(h-1)`, so the clean count variance is at most
`L p(1-p) g/h <= g p(1-p)`, of order `g`, of order `p(1-p)` at `g = 1` (and
some `p_a >= 1/4`). The variance gap of the test of Proposition 3.2 is
therefore at most of order `g`, against a noise variance `0.0475 L`: for
`g = O(1)` the gap is a constant while the noise is `Theta(L)`, so that test
has no margin there. The dominant-run collision lives exactly in this
regime, and it is not handled here.

## 4. Exact missing step and verdict on `(GUARD)`

**`(GUARD)`: OPEN.** The exact missing statement, unchanged in substance but
now sharpened by Theorem A:

> an `O(nL)` statistic `Z(Y_1..Y_n, g)` and a threshold `theta(n)` such that
> (i) under `|S| = L` and `g in [S]`, `Pr[Z >= theta] >= 1 - 2^-u` at
> `n >= C_G L(u + ln L)`, and (ii) under every `S in C_506` with `|S| > L` and
> `n >= C_0 N*(B,L,2^-u)`, `Pr[exists length-L g : Z(g) >= theta] <= 2^-u`.

Proved around it: Theorem A (no pair obstruction for pairs with `q_S != q_T`, so the difficulty is
exactly the composite over `g` or the word-RAM cost); Proposition 3.2 (the
`h >= 2L` half); the imported obstructions for the named guard forms
(exact-match, order-`L` law, fixed-span marginals, cyclic fixed-order
spectrum, linear `k`-window law at `h = 2L`, and the row-mean fixed-alignment
barrier of [full-read-global-guard-506.md](full-read-global-guard-506.md)
Theorem P). Neither the positive statement nor its impossibility is proved
here. A failed construction is not an impossibility proof.

## 5. Consequences for tags 7, 8, 11 and the composition (item 3)

The packet asks for the branch consequences *if the guard exists*. No guard
for all `h > L` exists in this note, so the following is **conditional** and
is labelled so; the constants are the imported conditional ones of the
length-guard and anchor-soundness notes.

**Conditional statement (not claimed).** Assume `(GUARD)` at `(C_G, C_0^g)`.

| Tag | Branch | `(P-complete)` home class kept | `(P-sound)` after composing with `(GUARD)` |
|---|---|---|---|
| 7 | ACAG blocks | `H_ACAG^bal`, `L >= 1600`, `N_7 = 24000 L(u+ln L)`, `c_7 = 2.4 x 10^12` | on `L < |S| < 2L`, at `C_0 = 5 max(2.4 x 10^12, C_0^g)` |
| 8 | Euler (`R1`) | `R1`, `N_8 ~ 14000 L(u+2+ln L)`, `c_8 ~ 2.4 x 10^12`, `C_0^{slice} >= 1.4 x 10^12` | on `L < |S| < 2L`, at `C_0 = 5 max(max(c_8, C_0^{slice}), C_0^g)` |
| 11 | Anchor | `A_dag`, `N_10 = 14000 L(u+14)`, `c_10 = 3 x 10^13` | on `L < |S| < 2L`, at `C_0 = 5 max(3 x 10^13, C_0^g)` |

The factor `5` is the `u -> u+1` exponent shift via `X2'(c)`; the anchor row is
[full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md)
Section 5.4, the blocks/Euler rows are [full-read-length-guard-506.md](full-read-length-guard-506.md)
Section 5. The Euler slice constant `C_0^{slice} >= 1.4 x 10^12` is the
dispatch table entry (`14000/10^{-8}`) of
[shared-verify-composition-506.md](shared-verify-composition-506.md), and
`c_8 ~ 2.4 x 10^12` is the Euler branch's scale constant: the earlier display
`5 max(c_8, C_0^g)` used the scale constant alone and is conservative but not
the exact source. Since the merged strong guard was OPEN for `h = 2L` and
`h > 2L` at that point (Lemma CV refuted, [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)),
these rows were upgraded only on `L < |S| < 2L`, with `Psi_U'` in place of `Psi_U`
([full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L); the
`|S| > L` guard remainder is now supplied for `Psi_long` by
[full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (`h >= 2L`) plus Theorem SG-2L
(`L < |S| < 2L`), both audited, while `X10'`'s decoder half stays open. Without `(GUARD)`, tags 7, 8 and 11 have their full `(P-sound)`
**refuted** (imported: tags 11 and 8 in the anchor soundness note and its
audit, tag 7 in [full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md)
Theorem A, reconfirmed by the guard note's `L = 1600` witness).

**Composition.** Unchanged: `U_aud''' = {L < 400} u R4 u W_R1 u H_gamma3 u
W_band u H7^2` and `C = 2^4149` ([x9-word-soundness-506.md](x9-word-soundness-506.md)
Theorem 6.1; `ceil(2^4148 N*) <= 2^4149 N*` since `N* >= 1`). Even with
`(GUARD)`, `X10'` is not discharged: it asks for `H_10 = {S in C_506 :
|S| = L}` at every `B >= |S|`, and the guarded branches cover only the union
of their home classes `A_dag u R1 u H_ACAG^bal`, which is not all of `H_10`
(the guard-note audit also records `H_V u H_ACAG^bal` as the slice
covered by the audited selector). The guard would upgrade three branches,
not close `X10'`. No constant of the composition changes.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_bl_guard2.py` (standard library
only; exact `Fraction`/integer arithmetic; no randomness; decisions exact,
decimal values labelled NUMERIC). It checks, among others: [A] the channel
and inverse-channel constants; [B] the two-point arithmetic `1-(1-2 delta)^2
= 7/16` at `delta = 1/8` and both constants `C_s(1/8) < 3.354` and
`C_ML(1/8) < 5.032` with a rigorous `ln 2` bracket
from the `atanh` series; [C] the exact full read-law KL of the two-run pairs
at `L = 4..8` (exact rational weights `57^m/60^L` summed over all `4^L` reads)
and the exact letter-count marginal, with `KL(count) <= KL(full)`; [D] the
exact letter-count marginal KL at `L = 400` for the anchor pair, with the
exact support inclusion (so positivity is exact) and the repaired count-based
requirement `<= 2.96 x 10^4 u` (the old `2.4 x 10^4 u` display is checked to
be false); [E] the rotation-offset
decomposition of Proposition 2.2 exactly, and the rotation invariance of the
cyclic spectrum; [F] the re-repaired Proposition 3.2 constants: the margin
`(7/90)L/h`, `(h-L)/(h-1) >= 1/2` at `h >= 2L`, `tau <= 0.0188 L^2/h^2` at
`C_0 = 2^28` (the `u` cancels), `tau <= 0.0094 L/h`, `tau'' >= (3077/45000)L/h`
(and `3077/90000 < 1/28`: the old `L/28` is false), the exact `A^19 C` margin
`91/450 < L/28` at `L = 10, h = 20`, `mu_4 <= 2.2L^3`, `Var <= 0.27L`, the
centred/split/mean exponent coefficients (`>= 4/3`, `coef_c/4 >= 1/3`,
`>= 260`) with
the `h`-monotonicity `(h/L)^2 >= 4`, the exact `3tau''/2` counterexample
(`sigma^2 = 10`, `tau'' = 2`, `S_2 = 15/2`, `(bar X_a - mu_a)^2 = 1/2`), the
containment grid for the correct `tau''/2` split, and the final union bound
`<= 2^-u` for `u >= 3`, the completeness exponent `>= 14u` with
the range term `L^2 tau/6` and its monotonicity in `L`, the centering
exponent `>= 10^4`, and the `u`-free threshold's non-scaling (`n tau^2 =
1.8L^3`, asymptote `14.745 < 24` at `L = 2`, `sigma_W^2 = 0.056903`,
`sqrt(14.4/sigma_W^2) = 15.91`); [G] the composition bookkeeping
`2^4148 < 2^4149`, `125 * 1.4e12 < 2^4148`.

Recorded output 2026-12-12:

```
== [A] channel constants ==
[ok] K row sums to 1
[ok] K M = I on the 4-letter simplex
[ok] Mtilde = 56 M has entries 59 diagonal, -1 off
[ok] lambda = 1 - eps*4/3 = 14/15
== [B] two-point information constants ==
[ok] 1-(1-2 delta)^2 = 7/16 at delta = 1/8
[ok] rigorous ln 2 bracket inside (0.693147, 0.693148)
[ok] C_ML(1/8) = 6 ln2 / ln(16/7) < 5.032
    NUMERIC C_ML(1/8) in [5.030834, 5.030834]
[ok] C_s(1/8) = 4 ln2 / ln(16/7) < 3.354
    NUMERIC C_s(1/8) in [3.353890, 3.353890]
[ok] Pinsker two-point constant 2(1-2delta)^2 = 9/8 at delta=1/8
== [C] exact full read-law KL, two-run pairs, L = 4..8 ==
[ok] L=4: |S| = L+1, |T| = L
[ok] L=4: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=4: T primitive with singleton L-fibre
[ok] L=4: support of q_S inside support of q_T
[ok] L=4: support of q_T inside support of q_S
[ok] L=4: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=4 KL(S||T) = 1.008913  KL(T||S) = 0.882285  L^2 KL = 16.143
[ok] L=5: |S| = L+1, |T| = L
[ok] L=5: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=5: T primitive with singleton L-fibre
[ok] L=5: support of q_S inside support of q_T
[ok] L=5: support of q_T inside support of q_S
[ok] L=5: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=5 KL(S||T) = 0.838722  KL(T||S) = 0.708337  L^2 KL = 20.968
[ok] L=6: |S| = L+1, |T| = L
[ok] L=6: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=6: T primitive with singleton L-fibre
[ok] L=6: support of q_S inside support of q_T
[ok] L=6: support of q_T inside support of q_S
[ok] L=6: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=6 KL(S||T) = 0.716454  KL(T||S) = 0.591366  L^2 KL = 25.792
[ok] L=7: |S| = L+1, |T| = L
[ok] L=7: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=7: T primitive with singleton L-fibre
[ok] L=7: support of q_S inside support of q_T
[ok] L=7: support of q_T inside support of q_S
[ok] L=7: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=7 KL(S||T) = 0.624429  KL(T||S) = 0.507340  L^2 KL = 30.597
[ok] L=8: |S| = L+1, |T| = L
[ok] L=8: S primitive with singleton L-fibre (all (L-1)-mers distinct)
[ok] L=8: T primitive with singleton L-fibre
[ok] L=8: support of q_S inside support of q_T
[ok] L=8: support of q_T inside support of q_S
[ok] L=8: KL(q_S||q_T) > 0 and KL(q_T||q_S) > 0
    NUMERIC L=8 KL(S||T) = 0.552694  KL(T||S) = 0.444053  L^2 KL = 35.372
[ok] L=4: count support inclusion
[ok] L=4: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=4 count KL = 0.407213  full KL = 1.008913
[ok] L=5: count support inclusion
[ok] L=5: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=5 count KL = 0.292504  full KL = 0.838722
[ok] L=6: count support inclusion
[ok] L=6: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=6 count KL = 0.220294  full KL = 0.716454
[ok] L=7: count support inclusion
[ok] L=7: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=7 count KL = 0.171717  full KL = 0.624429
[ok] L=8: count support inclusion
[ok] L=8: KL(count) <= KL(full) (data processing, margin > 1e-50)
    NUMERIC L=8 count KL = 0.137410  full KL = 0.552694
== [D] L = 400 anchor pair: exact letter-count marginal KL ==
[ok] count support of q_S inside that of q_T
[ok] count laws differ exactly (=> KL > 0)
[ok] KL_A > 0
    NUMERIC L=400 KL_A = 4.15953136e-05   L^2 KL_A = 6.6553
[ok] C: count support inclusion
    NUMERIC L=400 KL_C = 1.29464952e-05   L^2 KL_C = 2.0714
    NUMERIC count-based pairwise requirement <= (u+ln2)/KL_A = 2.9596e+04 u
[ok] pairwise requirement per u <= 2.96e4 at u = 3 (repaired)
[ok] the old 2.4e4 display is false at u = 3
[ok] pairwise requirement at L=400 is <= 25 N* (N* >= 3690)
== [E] rotation-offset decomposition and cyclic-spectrum blindness ==
[ok] L=5 a=2: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=5 a=2: p_S != p_T exactly (=> q_S != q_T)
[ok] L=5 a=3: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=5 a=3: p_S != p_T exactly (=> q_S != q_T)
[ok] L=6 a=2: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=6 a=2: p_S != p_T exactly (=> q_S != q_T)
[ok] L=6 a=3: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=6 a=3: p_S != p_T exactly (=> q_S != q_T)
[ok] L=6 a=4: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=6 a=4: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=2: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=2: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=3: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=3: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=4: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=4: p_S != p_T exactly (=> q_S != q_T)
[ok] L=7 a=5: window multiset of S = C-start rotations of T + all U-rotations
[ok] L=7 a=5: p_S != p_T exactly (=> q_S != q_T)
[ok] cyclic k-spectrum invariant under rotation (all words L<=5)
== [F] partial guard constants (h >= 2L), re-repaired after b68bf2b ==
[ok] margin coefficient -112/3600 + (196/225)(1/4)(1/2) = 7/90
[ok] (h-L)/(h-1) >= 1/2 for 2L <= h, L <= 199 (algebra: 2(h-L) >= h-1 iff h >= 2L-1)
[ok] tau <= 0.0188 L^2/h^2 at C_0 = 2^28, c_B = 1/52500 (u cancels)
[ok] tau <= 0.0094 L/h for h >= 2L (L/h <= 1/2)
[ok] 7/90 - 0.0094 = 3077/45000
[ok] k'/2 = 3077/90000 < 1/28: the old tau'' >= L/28 is false at h = 2L
[ok] L=10,h=20,S=A^19C: exact margin Var(X_A) - 19L/400 = 91/450
[ok] 91/450 < L/28 = 10/28: the old deviation display is refuted
[ok] A^19 C: exactly L = 10 windows contain a C
[ok] A^19 C: C-incidence 10 = L c_C forces c_C = 1
[ok] A^19 C: A^10 has multiplicity 10 = h - L, forcing h' = h
[ok] mu4 <= 2.2 L^3 for L = 2..199
[ok] f(2) > 0
[ok] f'(2) > 0 and f''(L) = 1.2L - 0.1083 > 0 for L >= 2
[ok] Var(X_a) <= 191L/720 <= 0.27 L
[ok] centred coefficient C_0 c_B k'^2/(8(2.2 + 1.135 k'/12)) >= 4/3
[ok] centred exponent >= (4/3)u(h/L)^2 >= 16u/3 (h-monotonicity: h >= 2L)
[ok] split coefficient (deviation tau''/2) >= 1/3
[ok] split exponent >= (1/3)u(h/L)^2 >= 4u/3
[ok] arithmetic only (not a valid split): (9/4)(4/3) = 3 for deviation 3tau''/2 scaling
[ok] sqrt(tau''/2) <= sqrt(7/180) <= 0.198
[ok] mean-term coefficient >= 260
[ok] mean exponent >= 260u h^3/L >= 260*8uL^2 >= 8320u
[ok] e >= 2.7 > 2
[ok] 16u/3 >= u+1 at u >= 3: exp(-16u/3) <= 2^(-u-1)
[ok] 8320u >= u+2 at u >= 3: 2exp(-8320u) <= 2^(-u-1)
[ok] 8.2e-5 >= sqrt(1.8/C_G): tau/L <= 8.2e-5
[ok] completeness exponent >= 1.8L^2u/(8(C L^2 + D L + E)) >= 14.732u >= 14u
[ok] completeness exponent ratio increasing in L (D L^2 + 2 E L > 0)
[ok] 14u >= u+4 at u >= 3: 16 exp(-14u) <= 2^-u
[ok] 3663 <= sqrt(0.05 C_G)
[ok] 3 sqrt(0.05)/sqrt(C_G) <= sqrt(4.1e-5)
[ok] 0.00641 >= sqrt(4.1e-5)
[ok] centering exponent >= 10989 L u/(0.095 + 0.0042734 L) >= 2.12e+05u >= 1e4
[ok] u-free tau: Bernstein asymptote at L=2 is 14.745 < 24 (no u-scaling)
[ok] u-free tau: 7/90 - 0.00545 = 13019/180000
[ok] u-free tau: centred coefficient >= 3/2 (exponent >= 6u)
[ok] u-free tau: split coefficient >= 3/8 (exponent >= 3u/2)
[ok] L=2, S=AC: sigma_W^2 = 0.056903...
[ok] 14.4/sigma_W^2 = 253.06 in [253, 254]
    NUMERIC sigma_W^2 = 0.056903  sqrt(14.4/sigma_W^2) = 15.91
[ok] counterexample to 3tau''/2 split: S2=15/2 > 7 and D=1/2 <= 1, yet Var_hat=7 <= sigma^2-tau''=8
[ok] 3tau''/2 split would only prove Var_hat > sigma^2-2tau''=6 (does not beat threshold)
[ok] correct tau''/2 split containment on exact grid (29106 cases, 16915 bad): {Var_hat <= sigma^2-tau''} subset {S_2 <= sigma^2-tau''/2} union {D > tau''/2}
[ok] re-audit2 check: centred coefficient coef_c >= 4/3
[ok] re-audit2 check: split coefficient coef_c/4 >= 1/3 (deviation tau''/2, exponent >= 4u/3)
[ok] re-audit2 check: mean-term coefficient >= 260 (exponent >= 8320u)
[ok] re-audit2 check: mean exponent 8320u dominates split exponent 4u/3
[ok] final union bound <= 2^-u for u >= 3: (e^4/8) >= (27/10)^4/8 > 6 and its cube >= 64
== [G] composition bookkeeping ==
[ok] 2^4148 < 2^4149
[ok] 125 * 1.4e12 < 2^4148
[ok] 125 * 2.4e12 < 2^4148
[ok] 125 * 3e13 < 2^4148

OK: all full-read B=L guard2 checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the proofs in Sections 2-4.

## 7. Limitations

- Theorem A compares each pair with `q_S != q_T` with `N*`; it does not construct the
  `O(nL)` composite test and does not prove `(GUARD)`.
- The exact KL values are at small `L` (`4..8`) and one `L = 400` marginal;
  they are evidence for the `L^{-2}` scaling, not a general bound on it.
- Proposition 3.2 covers `h >= 2L` only. The regime `L < h < 2L`, where the
  dominant-run collision lives, is open.
- The `(P-sound)` consequences for tags 7, 8, 11 are conditional on
  `(GUARD)` and do not discharge `X10'`.
- No Lean, no milestone claim, no general lower bound.

## Ledger

- **Question.** Packet `guard2`: (1) for dominant-run pairs `(S, |S| = L+g;
  T, |T| = L)` compute the KL/chi^2 of the full read laws at `eps = 1/20`
  and compare with `N*(B,L,delta)` at the true `B`; if some pair needs
  `n >> C N*`, say what that does to `(P-sound)` and to `(P-complete)` on the
  `B = L` slice; else name the statistic carrying the information. (2) Give
  an `O(nL)` guard accepting the true `T` and rejecting every `S in C_506`
  with `|S| != L` that could make a `B = L` branch output `T`, at
  `n >= C N*`, or the realisable obstruction, or a word-RAM argument.
  (3) If the guard exists, state how tags 7, 8, 11 become `(P-sound)` and
  what `(P-complete)` home class each keeps, with constants, and what
  changes in the composition (`U_aud'''`, `C = 2^4149`).
- **Result.** (1) **Resolved.** Theorem A: for every pair of class truths
  with `q_S != q_T` the pairwise requirement is at most `C_s(delta) N*` with
  `C_s(1/8) = 3.3539...`, and at most `C_ML(delta) N*` with
  `C_ML(1/8) = 5.0308...` (the ML-proved constant; both are valid);
  no such pair forces abstention, the `B = L` slice is safe, and any obstruction
  must be composite or computational. Exact full read-law KL at `L = 4..8`
  and the exact `L = 400` letter-count marginal (`4.159531e-05`) are
  recorded; the informative statistic is the linear run-length/letter-count
  and wrap-position histogram, which the cyclic spectrum is invariant to
  (Lemma 2.3). (2) **Partially solved; `(GUARD)` OPEN.** Proposition 3.2
  proves the variance test with `C_G = C_0 = 2^28` and
  `tau_{n,u} = 6L sqrt(0.05 L u/n)` for `h >= 2L` (both `(GUARD)` clauses,
  strong form), with the margin `Var(X_a) - 19L/400 >= (7/90)L/h`, the
  deviation `tau'' >= (3077/45000)L/h` and split exponents `>= 4u/3`
  (`S_2` term) and `>= 8320u` (mean term), total failure `<= 2^-u`; the old
  `tau'' >= L/28` and the exponent `>= 70`
  derived from it are removed. For `L < h < 2L` the exact missing step is
  Section 3.2; the imported obstructions cover the named forms; by Theorem A no
  pair obstruction for pairs with `q_S != q_T` can exist. (3) **Conditional.** With `(GUARD)` at
  `(C_G, C_0^g)`, tags 7, 8, 11 become fully `(P-sound)` at
  `C_0 = 5 max(C_0^{slice}, C_0^g)`, where `C_0^{slice}` is `2.4 x 10^12`
  (tag 7), `max(c_8, 1.4 x 10^12)` (tag 8, `c_8 ~ 2.4 x 10^12`) or
  `3 x 10^13` (tag 11), keeping `H_ACAG^bal`, `R1`, `A_dag`;
  `U_aud'''` and `C = 2^4149` are unchanged, and `X10'` remains open because
  the home classes do not cover `H_10`.
- **Epistemic class.** New analytical theorem (Theorem A, Lemma 2.1) and a
  partial guard (Proposition 3.2), with exact finite computations; the guard
  for `L < h < 2L` is explicitly open. Repaired after the independent audit
  at `11209b18` (displayed constants, Lemma 3.1(2)/(4), range term, tag-8
  source constant), re-audited at `b68bf2b` (findings N1-N3 and the F9
  further repair) and repaired again (the `u`-scaling threshold, the
  `3077/45000` deviation, the `h`-monotonicity, the corrected verifier
  grid), re-audited a second time at `50c1a65b` (Section 2.3: the
  `3tau''/2` split is false) and repaired again (the correct `tau''/2`
  split; no statement changed); not an audit itself, no Lean, no milestone claim.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`;
  single-strand oriented uniform-start common-length reads; `N*` comparator
  knows `B` not `h`; Definition P with Definition V; the repaired
  dominant-run hypothesis `R >= h-9` from the guard-note audit; audited `X5`
  items 1-4; the branch definitions at their stated scopes.
- **Evidence.** Proofs in Sections 2-4 and 5; `verify_506_full_read_bl_guard2.py`
  recorded in Section 6 (`127 [ok]`, no `[FAIL]`); the exact KL tables; the
  independent audit `full-read-bl-guard2-audit-506.md` at `11209b18`
  (findings F1-F9), the independent re-audit
  `full-read-bl-guard2-reaudit-506.md` at `b68bf2b` (N1-N3, F9 further), and
  the independent second re-audit `full-read-bl-guard2-reaudit2-506.md`
  at `50c1a65b` (Section 2.3 split counterexample).
- **Failed approaches.** Seeking a "pair with too small chi^2" as the guard
  obstruction: Theorem A rules it out for pairs with `q_S != q_T`, since both
  members of any such pair are in the minimax class and `N*` is at least the
  two-point requirement. Hoping the
  variance statistic handles `h = L+g` with small `g`: the clean variance is
  only of order `g`, so at `g = O(1)` it is below the noise variance and the
  required `n` is `Omega(L^3/g^2)`, at the `N*` boundary; hence the split at
  `h = 2L`. Treating the dominant-run collision as general for any run: the
  audited counterexample `S = A^100 C^600` shows the hypothesis must be
  `R >= h-9`. Also failed (audit): reading the ML bound as proving the
  `ln(1/(2 delta))` display without the `TV >= 1 - rho^n` step; using
  `max p(1-p) >= 3/16` (false for `A^{h-1}C`); using `Var(X) >= Var(clean)`
  (the noise channel shrinks the variance by `(14/15)^2`); using the fixed
  `mu_4 <= 2L^3` (false at `L = 2`: `16.9766`); omitting the range term
  `L^2 tau/6`; and treating `tau` as independent of `h` (the `N*` lower bound
  grows as `h^4`, so `tau` shrinks as `L^2/h^2`). Also failed (re-audit): the
  deviation `tau'' >= L/28` (false: the exact `A^19 C` margin is `91/450 <
  10/28` at `L = 10, h = 20`); a `u`-free threshold (then `n tau^2 = 1.8L^3`
  is constant in `n`, so the completeness exponent cannot scale with `u`; at
  `L = 2, S = AC` the CLT gives a positive rejection limit); and the
  `3tau''/2` split claimed as valid (exact counterexample
  `sigma^2 = 10`, `tau'' = 2`, `S_2 = 15/2`, `(bar X_a - mu_a)^2 = 1/2` gives
  `Var_hat = 7 <= 8 = sigma^2 - tau''` although both former good conditions
  hold; the valid split uses `tau''/2` on `S_2`).
- **Recommended next packet.** (i) The regime `L < h < 2L` of `(GUARD)`:
  either an `O(nL)` composite test with uniform separation over the `4^L`
  candidates (e.g. an exact `O(nL)` per-candidate likelihood for the
  wrap-position statistic), or a word-RAM lower bound, or a branch-specific
  abstention proof. (ii) Independent audit of Proposition 3.2 after
  this third repair (the correct `tau''/2` split, `tau'' >= (3077/45000)L/h`,
  the `h`-monotonicity step and the corrected verifier grid). (iii) Decide
  tag 9 (its exact missing step is unchanged).
- **Branch and commit.** `research/506-s49-g2fix3-20261212`, based on
  `origin/research/506-s49-g2fix2-20261212` at `87f1363` (which is based on
  `origin/research/506-s49-g2fix-20261212` at `f040a20`, itself based on
  `origin/research/506-s49-guard2-20261212` at `2b72b616`); this note and
  `verify_506_full_read_bl_guard2.py` are committed on it (signed) and pushed
  to origin. Not merged.
