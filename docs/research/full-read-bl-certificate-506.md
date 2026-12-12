# Certificate-first at `B = L`: the per-truth threshold defeats the TV coupling, the dense certificate is sound but not complete at the `B = L` scale, and what remains of `X10'` (#506)

Status: **research note, attempted discharge of `X10'`, session 49,
2026-12-12, branch `research/506-s49-blcert-20261212`, base
`origin/optimal-noisy` at `4bd54f36` (newest tip, pulled first).** It is
**independently audited in `full-read-bl-certificate-audit-506.md`
(`1e9d129`): PASS with repairs, no central claim false.** The
`(P-sound)` half via `G*` (absolute `C0 = 2^42`), the per-truth TV
separation and the `G*`-only completeness obstruction PASS; the
`(GUARD_BL)` equivalence needs repairs (`C_G` comes from the `X5(3)` upper
side; direction (b) has a fixed-candidate gap for the data-dependent
candidate); the verifier's block-D `ln` bracket reverses below 1 (claims
still hold); Theorem 7.1's short-read `C0 = 2^4096` is proved only for
`L < 400`. It proves the **soundness half** of `X10'`
for the dense certificate branch `G*` with absolute `C0 = 2^42`
(Theorem 3.3), proves that the per-truth `N*` threshold defeats the
total-variation coupling that refutes the older Definition-3.1 interface
(Proposition 2.1), and proves that `G*` **cannot** supply the completeness
half at the `B = L` scale (Proposition 3.4). The `(P-complete)` half of
`X10'` is **not** discharged: no `O(nL)` decoder for every primitive
length-`L` truth is known, and the dense/full-spectrum route provably
cannot run there. `(GUARD_BL)` is shown equivalent to the soundness half
(Proposition 6.1) and is proved only for `L < 400` (Theorem 6.2). No Lean
formalization, no manuscript or slide change, no merge into `main`, no
GitHub post. **`X10'` remains open; milestone 2 is not complete.** Exactly
`epsilon = 1/20`; no other noise rate. No general lower bound is claimed.
A failed construction is not an impossibility proof.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Sources read and used, at their audited statements unless flagged:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X10'`, `X5` items 1-4, Theorem 3.3');
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) with
[dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)
(the certificate-first `(P-sound)` argument for `X6'`: `(CF)` prefix
certificate, `C0 = 2^42`, the TV-coupling remark);
[full-read-global-guard-506.md](full-read-global-guard-506.md) with
[full-read-global-guard-audit-506.md](full-read-global-guard-audit-506.md)
(Theorem P, Theorem S, Lemma N; repairs applied on this branch);
[full-read-bl-gap-506.md](full-read-bl-gap-506.md) with
[full-read-bl-gap-audit-506.md](full-read-bl-gap-audit-506.md) (Theorem A
reduction `(BL-GAP) => (GUARD_BL)`, Theorem B, the diagonal remark);
[full-read-pairwise-guard-506.md](full-read-pairwise-guard-506.md) with
[full-read-pairwise-guard-audit-506.md](full-read-pairwise-guard-audit-506.md)
(Theorem 1 pairwise transfer `(2.A)`/`(2.B)`, `(GUARD_BL)`, `(BL-GAP)`);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the `h = L` guard refutations, Theorem 2 polynomial `N*` bounds);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) (the `B = L`
block-family decoder, slice `(P-sound)`, full `(P-sound)` open) and
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)
(the `S_a` family: ACAG is not `(P-sound)` at any `C0`);
[short-read-branch-506.md](short-read-branch-506.md) with
[short-read-branch-audit-506.md](short-read-branch-audit-506.md) (the
fixed-`L` finite-home branch, `(P-sound)` at `C0 = 2^4096`, `c_q <= 2^4140`
for `L < 400`).

Companion finite verifier:
[`verify_506_full_read_bl_certificate.py`](verify_506_full_read_bl_certificate.py)
(standard library only; exact `Fraction`/integer arithmetic; every
logarithm is a rigorous rational `atanh` bracket; no Monte Carlo). Its
recorded output is in §8 (37 exact checks).

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**.

## 0. Results

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`. `g` is a length-`L` candidate, `S` a truth of length
`h = |S| >= L`. `D(P,Q) = -ln sum_y sqrt(P(y)Q(y))` is the Bhattacharyya
divergence.

- **Proposition 2.1 (per-truth threshold defeats the TV coupling; proved
  here).** For every `L >= 2`, `u >= 3`, `g in C_506` with `|g| = L`,
  `S in C_506` with `h > L`, and `n >= C0 N*(h,L,2^-u)`,
  `TV(q_S^{tensor n}, q_g^{tensor n}) >= 1 - 2^{-C0(u-2)/2}`. In
  particular `C0 >= 2` gives `TV >= 1/2` at `u = 3` and `C0 >= 10` gives
  `TV >= 15/16`. The coupling used by the Definition-3.1 refutation
  (Theorem 3.3') has `TV -> 0` because it runs at one `n` for both truths;
  under Definition P the soundness threshold grows quartically in the
  truth length, so it does not transfer (Corollary 2.2).
- **Definition 3.1 / Lemma 3.2 (certificate-first interface; proved
  here).** If a branch emits only certificates that include a family `F(Y)`
  of candidate laws containing the truth law `q_S`, and certifies that
  every member of `F(Y)` is within `eta` of being the maximum-likelihood
  member, then `(P-sound)` holds with error `2 eta`. This is the exact
  interface used by the dense certificate, stated once and proved.
- **Theorem 3.3 ((P-sound) of `X10'` proved for `G*`; from an audited
  import).** The dense branch `G*` of
  [dense-long-read-sound-506.md](dense-long-read-sound-506.md), run at
  every `n` and abstaining whenever a guard fails (in particular when
  `4^L > n/4`), satisfies `(P-sound)` with absolute `C0 = 2^42` for every
  `L >= 2`, every `B >= L` and every `S in C_506` with `|S| <= B`. Hence
  the soundness half of `X10'` is discharged for this branch. The
  argument is the audited Theorem 5.1, whose statement is already
  `B`-free and home-class-free; the addition here is the observation
  that abstention below the dense threshold keeps the clause true.
- **Proposition 3.4 (`G*` is not complete at the `B = L` scale; proved
  here).** For every absolute `c_q`, `G*` is not `(P-complete)` on
  `H_10 = {S in C_506 : |S| = L}` with constant `c_q`. Indeed
  `(P-complete)` at `u = 3` forces success at some
  `n <= c_q N*(L,L,1/8) + 1 <= c_q 15000 L(3+ln L) + 1` (`X5(3)` upper
  bound), whereas `G*` abstains whenever `n < 4^{L+1} = 4D`, and
  `15000 L(3+ln L) < 4^{L+1}` for all `L >= 30` (monotone; exact at
  `L = 30`, verifier block B).
- **Section 4 (the `(P-complete)` half: exact landscape, imported).** The
  length-`L` branch is covered only on subclasses: the dispatch covers
  `{R1} union {L >= 100, (H)}`, the blocks branch the balanced four-block
  family, and the proved remainder `U(L)` contains `Theta(L^3)` balanced
  four-block and `Theta(L^2)` excursion rotation classes. No `O(nL)`
  decoder for every primitive length-`L` truth is known; this is the
  actual `X10'` gap.
- **Section 5 (concrete certificate-first constructions tested;
  imported/verified finite).** The ACAG block certificate is not
  `(P-sound)` at any `C0` (`S_a` family, audited); the score self-check
  accepts a wrong candidate under a longer truth at `L = 3`
  (`KL < 10^-6`, mean gap `< 1/8`, exactly re-verified here); every verifier
  depending only on span-`<= b` marginals is blind to the doubled family
  (Theorem P). None of these is a proof that no certificate exists.
- **Proposition 6.1 (`X10'` soundness is the general guard; proved
  here).** `X10'` (with its `(P-complete)` clause) implies `(GUARD_BL)`
  with the same `C0`; conversely `(GUARD_BL)` plus an `h = L` branch that
  is `(P-complete)` and slice-`(P-sound)` gives the composed branch
  `(P-sound)` at `C0 = 5 max(C0_guard, C0_slice)`. So the certificate-first
  route is not a shortcut around `(GUARD_BL)`; it is `(GUARD_BL)`.
- **Theorem 6.2 (`(GUARD_BL)` for `L < 400`; proved here from audited
  imports).** With `C0 = 2^4096`, `C_G = 2^4096 * 400^2`, the short-read
  branch gives `(GUARD_BL)` for every `L < 400` (modulo the audit's repair
  of its written `(P-complete)` proof). For `L >= 400` it is open.
- **Theorem 7.1 (fastest general method proved here).** At every fixed
  `L` the benchmark is covered by two promise-certified branches in
  `O(nL)`: the short-read branch on `R0 union R1 union R2 union R3`
  (`C0 = 2^4096`, `c_q' = 2^4096 max(52500, 10^8 L^2)`, hidden work
  constant `2^{O(K4(L))}`; both constants absolute for `L < 400`), and
  `G*` on `R4` (`C0 = c_q = 2^42`, absolute hidden constant). The
  uniform-in-`L` `O(nL)` target is not met because the short-read
  constants depend on `L`. The insertion-LR guard is `O(MnL^2 polylog)`
  with `C0 = 10 + log2 M` but is **not general** (finite rival list); the
  exact GLR over all rivals is general but costs `O(4^{Bcap} n L)` with
  `(O3)` (or `O(4^{Bcap} n Bcap L)` without it) and has no absolute `C0`.

## 1. Setting and exact statements

### 1.1 Benchmark and read law

`C_506(L)` is the class of primitive circular words over `{A,C,G,T}` of
length `h >= L` with singleton own-length `L`-spectrum fibre. A read is a
uniform-start length-`L` window of `S`, each coordinate independently
substituted through `K`. The read law is
`q_S(y) = (1/h) sum_{r in Z_h} prod_i K(S_{r+i}, y_i)`. `N*(B,L,delta)` is
the minimax requirement whose comparator may depend on `B` but not on
`h` (composition3 §1.2).

### 1.2 Definition P and Definition V (audited interface)

**Definition V.** For every integer `u >= 3`, `VERIFY_u` is a fixed
deterministic predicate on `(C, Y_1..Y_n, L)` with worst-case `O(nL)`
word-RAM work. A branch run at exponent `u` returns `ABSTAIN` or a pair
`(g,C)` with `VERIFY_u` accepting. **No soundness is assumed of
`VERIFY_u`.**

**Definition P.** A branch `q = (H_q, N_q, out_q)` with `out_q` in
worst-case `O(nL)` work is promise-certified with constants `C_0 >= 1`,
`c_q` if

- **(P-complete)** for every `S in H_q`, every `B >= |S|`, every integer
  `u >= 3` and every `n >= N_q(B,L,u)` with
  `N_q(B,L,u) <= c_q N*(B,L,2^-u)`, `out_q` returns a verified
  certificate for a rotation of `S` with probability at least `1-2^-u`;
- **(P-sound)** for every `L >= 2`, every `B >= L`, every `S in C_506`
  with `|S| <= B`, every integer `u >= 3` and every
  `n >= C_0 N*(B,L,2^-u)`,
  `Pr[out_q returns a verified (g,C) with g not a rotation of S] <= 2^-u`.

`H_q` is the home class. **`X10'`** is Definition P with
`H_10 = {S in C_506 : |S| = L}` (composition3 §4). `(P-complete)` is
required for every `B >= |S|`, so the branch must succeed on `h = L`
truths at every sufficiently large `n`, including `n` far beyond the
`B = L` scale.

### 1.3 `(GUARD_BL)` (audited statements of the pairwise/bl-gap notes)

There exist absolute `C_G, C0` and a worst-case `O(nL)` randomized test
`Psi(Y,g,u)`, `|g| = L`, with

- **(G-complete)** if `|S| = L`, `g` is a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;
- **(G-sound, fixed candidate)** if `|S| = h > L`, `B >= h`, and
  `n >= C0 N*(B,L,2^-u)`, then `Pr_S[Psi accepts g] <= 2^-u`.

`(BL-GAP)` is the scalar mean-gap sufficient form; by the audited
Theorem A of the bl-gap note, `(BL-GAP)` implies `(GUARD_BL)` with
`C0 = 128/c_*`.

### 1.4 Imported yardstick (`X5`, audited)

For `t = log2(1/delta)`: `N*` is nondecreasing in `B`;
`N*(B,L,delta) >= c_B B^4 t/L` for `B > L` with `c_B = 1/52500`;
`10^-8 L(t+lnL) <= N*(L,L,delta) <= 15000 L(t+lnL)`;
`N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)`. Also imported: the pairwise
transfer of Theorem 1 of the pairwise note,
`n0 D(q_g,q_S) >= ((u-2) ln 2)/2` and
`n0 min(KL(q_g||q_S), KL(q_S||q_g)) >= (u-2) ln 2` at
`n0 = N*(h,L,2^-u)`.

## 2. The per-truth threshold defeats the TV coupling

**Proposition 2.1 (proved here).** *Let `L >= 2`, `u >= 3`, `g in C_506`
with `|g| = L`, `S in C_506` with `h = |S| > L`, and
`n >= C0 N*(h,L,2^-u)`. Then*

```
TV(q_S^{tensor n}, q_g^{tensor n}) >= 1 - 2^{-C0(u-2)/2}.
```

*In particular `C0 >= 2` gives `TV >= 1/2` at `u = 3`, and `C0 >= 10`
gives `TV >= 15/16`.*

*Proof.* Let `D = D(q_g,q_S) > 0` (the laws differ: `q_g = q_S` would force
`p_g = p_S` by invertibility of `K`, impossible cross-length by nstar8
Proposition 4.1, audited). By the imported pairwise bound
`N*(h,L,2^-u) D >= ((u-2) ln 2)/2` and monotonicity of `N*`,
`nD >= C0 (u-2) ln 2/2`. For `n` iid reads the affinity is
`rho_n = sum_y sqrt(q_S^{tensor n} q_g^{tensor n}) = rho^n = e^{-nD}`, and
Bretagnolle-Huber (`TV >= 1 - rho`) gives
`TV >= 1 - e^{-nD} >= 1 - 2^{-C0(u-2)/2}`. `[]`

**Corollary 2.2 (the coupling of Theorem 3.3' does not transfer).** The
Definition-3.1 refutation compares two truths at the *same* `n` and uses
`TV <= n * O(L/h_k) -> 0` for a family `S_k` with `h_k -> infinity`. Under
Definition P the soundness clause for `S_k` is only required at
`n >= C0 N*(h_k,L,2^-u) = Omega(h_k^4 u/L)`, where Proposition 2.1 gives
`TV >= 1/2` (for `C0 >= 2`). Hence the failure of Definition 3.1 carries no
obstruction to `(P-sound)` under Definition P: the remaining obstruction
is computational (`O(nL)`), not statistical. This proves the reason
recorded as a remark in the dense audit §7.

## 3. Certificate-first: interface and the soundness half of `X10'`

### 3.1 The interface

**Definition 3.1 (certificate-first at `(C0, eta)`; proved interface).**
A branch `q` with verifier `V` is *certificate-first* if for every
`L >= 2`, every integer `u >= 3`, every `B >= L` and every
`S in C_506` with `|S| <= B` and `n >= C0 N*(B,L,2^-u)` there is an event
`E_S` with `Pr_{q_S}[E_S] >= 1 - eta` such that on `E_S`, whenever `q`
emits `(g,C)`, there is a finite family `F(Y)` of read laws with

1. `q_S in F(Y)` (as a member, not merely as a limit point), and
2. for every member `q_i in F(Y)`, the probability under `q_i^{tensor n}`
   that the holdout score of `q_i` is strictly below the maximum score over
   `F(Y)` is at most `eta` (fixed tie order).

The family and the score are those of the emitted certificate; the
verifier `V` checks the certificate's consistency with `g`, while the
property above is the branch's emission guarantee (exactly the dense
prefix certificate, dense note §4).

**Lemma 3.2 (certificate-first gives `(P-sound)`; proved here).** *If `q`
is certificate-first at `(C0, eta)`, then `q` satisfies `(P-sound)` at
`C0` with error at most `2 eta`.*

*Proof.* Fix `S`, `n`, and let `E` be "a verified `(g,C)` with `g` not a
rotation of `S` is emitted". On `E_S`, if such a `g` is emitted, then its
law `q_g` is a member of `F(Y)` and `q_g != q_S` (injectivity, §1.1). Since
`g` is the maximum-score member, `q_S` is not, so
`E cap E_S subseteq {q_S is not the max in F(Y)}`, whose probability under
`q_S` is at most `eta`. Hence
`Pr[E] <= Pr[E_S^c] + eta <= 2 eta`. `[]`

The lemma is deliberately an interface: it isolates the one thing the
proof of `(P-sound)` needs, a certified family that contains the truth law
and over which the emitted word is ML. Building such a family in `O(nL)`
for every truth is the whole difficulty (Sections 3.2-3.3).

### 3.2 The dense certificate is sound at every `n`

**Theorem 3.3 ((P-sound) of `X10'` for `G*`; proved here from an audited
import).** *Let `G*` be the branch of
[dense-long-read-sound-506.md](dense-long-read-sound-506.md) §2, run at
every `n` and returning `ABSTAIN` whenever one of its guards fails
(in particular when `4^L > n/4` or `U < 64K`). Then for every `L >= 2`,
every `B >= L`, every `S in C_506` with `|S| <= B`, every integer
`u >= 3` and every `n >= 2^42 N*(B,L,2^-u)`,*

```
Pr[ G* returns a verified (g,C) with g not a rotation of S ] <= 2^-u.
```

*Hence the `(P-sound)` clause of `X10'` holds for `G*` with absolute
`C_0 = 2^42`.*

*Proof.* If any guard fails, `G*` abstains and the probability is `0`.
Assume all guards pass. The guards give `n >= 4`, `u <= n`, `D <= n/4`
and `U >= 64K`; under `n >= C0 N*(B,L,2^-u)`, `X5(2)` gives `U >= B` for
`B > L` (and the guard `U >= L` gives `U >= h = L` for `B = L`), so
`U >= h`. These are exactly the hypotheses of Theorem 5.1 of the dense
note, whose proof (training event `2^{-u-7}`, projection `2^{-u-4}`,
holdout ML `2^{-u}/4`, sum `41/128 < 1`) is `B`-free, home-class-free and
`h`-free. The theorem is imported at its audited statement (dense audit,
item 3, `PASS with repairs`; the repairs are on the mesh exponent, the
`N* >= 1` line, the `B = L` singleton case and the verifier
representation, none of which changes this use). `[]`

Theorem 3.3 is the positive half of the certificate-first route: soundness
against *every longer truth* reduces to that truth's own `C0 N*`
threshold, with one absolute `C0`, exactly as the packet asks. It does
**not** make `G*` an `X10'` branch, because of the next proposition.

### 3.3 The dense certificate is not complete at the `B = L` scale

**Proposition 3.4 (proved here).** *For every absolute `c_q > 0`, `G*` is
not `(P-complete)` on `H_10` with constant `c_q`.*

*Proof.* Suppose it were. At `u = 3`, `B = L`, `(P-complete)` requires
success for every `n >= N_q(L,L,3)` and gives
`N_q(L,L,3) <= c_q N*(L,L,1/8) <= c_q 15000 L(3+ln L)` (imported `X5(3)`
upper bound). Take `n = ceil(N_q(L,L,3))`; then
`n <= c_q 15000 L(3+ln L) + 1`. For all sufficiently large `L`,
`c_q 15000 L(3+ln L) + 1 < 4^{L+1} = 4D` (exponential beats polynomial;
`15000 L(3+ln L) < 4^{L+1}` is proved for all `L >= 30` in verifier block
B, and any fixed `c_q` is absorbed by increasing `L`). At this `n`,
`D = 4^L > n/4`, so `G*` abstains, contradicting
`Pr[success] >= 1 - 2^-3 = 7/8`. `[]`

So `G*` cannot be the `h = L` branch: it is sound everywhere but complete
nowhere near the sharp `B = L` scale. The obstruction is the `D = 4^L`
tensor allocation of the dense training step; no sparse implementation of
that step is proved in any audited note.

### 3.4 Joint-read, vector-valued and truly global statistics

- **Joint-read.** The read histogram `(N_y)_y` is a sufficient statistic
  for every truth (`K` invertible). A joint-read certificate is therefore
  an arbitrary function of it; the likelihood score is the natural one,
  and evaluating it for a candidate is the open `(O3)` at `O(L)` per
  read. No `O(nL)` joint-read certificate is proved.
- **Vector-valued.** The full empirical `L`-window law is computable in
  `O(nL)` (rolling hashes over the `nL` windows), but its inverse
  `K^{-tensor L}` estimate is exponentially noisy at the `B = L` scale
  (variance `V^L/n`, `V = 3307/3136`), and resolving the candidate length
  from it is exactly the dense eligibility problem, which needs
  `D <= n/4`. All-lag pair counts are a different vector statistic, at
  `O(nL log L)` by FFT (not `O(nL)`), and they carry a genuine phase
  ambiguity at `h = L` (pair-spectrum note, audited collision at `L = 6`),
  so a pair-only vector certificate is not general.
- **Truly global `phi_g`.** Theorem P does not apply to span `>= (L-2)/2`;
  the insertion-LR statistic is one such global candidate, at
  `O(nL^2 polylog)` with a finite rival list. No global `phi_g` with a
  proved uniform normalized gap is exhibited in any audited note.

## 4. The `(P-complete)` half of `X10'`: exact landscape

`H_10` is the class of primitive circular words of length exactly `L`. The
following is imported at its audited statement (dispatch, blocks, and
composition3 §6.4).

- The dispatch covers exactly `{R1} union {L >= 100, (H)}` modulo work
  guards, where `R1` is the one-non-loop-exit class and `(H)` is
  `max_{d != 0} W_d <= L/10`.
- The blocks branch decodes the balanced four-block class
  `H_{ACAG}^{bal}` at `24000 L(u+ln L)` reads in `O(nL)`.
- The proved remainder is
  `U(L) = {not R1} cap ({L < 100} union {not (H)})`; it is nonempty for
  all large `L`, containing `Theta(L^3)` balanced four-block and
  `Theta(L^2)` balanced excursion rotation classes.
- `N*(L,L,delta)` is `Theta(L(t+lnL))` (sandwich `X5(3)`), so the
  completeness target is sharp and no slack in the sample scale is
  available.
- No `O(nL)` decoder is known for every primitive length-`L` truth. The
  exhibited full-window-spectrum training step needs `D <= n/4`
  (Proposition 3.4 for `G*`; a sparse version is not proved), and the
  exact GLR over rivals is exponential (Section 7).

Hence `(P-complete)` for `X10'` is open, and the certificate-first route
does not touch it: a certificate for a *correct* decode must first exist.
This is the precise reason `X10'` is not discharged here.

## 5. Concrete certificate-first constructions tested

### 5.1 The ACAG block certificate is not sound

Imported (blocks-abstain note, Theorem A, audited `PASS` with repairs):
for the `S_a` family at `L = 1600`, `h = 1601`,
`S_a = A^a C^975 A^{423-a} G^203`, `g_a = A^a C^974 A^{423-a} G^203`
(`200 <= a <= 223`), the blocks branch returns the verified wrong `g_a`
with probability `>= 1-2^-u` at `n >= C0 N*(1601,1600,2^-u)` for every
`C0` and `u`. Hence that branch has no `(P-sound)` clause at any `C0`, and
cannot be the `h = L` branch of `X10'`. The finite spectrum-rounding
ingredient is re-verified exactly for `a = 221` in verifier block E
(`9`-mer counts `(407,967,195)`, `lambda = 1600/1601`, rounded counts
equal to those of `g_221`); the pair-vector and concentration steps remain
the imported audited ones.

### 5.2 The score self-check accepts a wrong candidate

At `L = 3`, `S = A^198 C` (`h = 199`) and `g = A^199 C` (`h_g = 200`),
both primitive with singleton `3`-spectrum fibre (audited in
composition3 Remark 3.3'' and its audit). The verifier
`|T - E_{q_g} s_g| <= 1/8` with `T = (1/n) sum_i log q_g(Y_i)` accepts `g`
on truth `S` with probability tending to `1`, since
`KL(q_S||q_g) < 10^-6` and the mean score gap
`E_{q_g} s_g - E_{q_S} s_g < 1/8`. I re-verified both exactly with rational
log brackets (verifier block D): `KL in (0,10^-6)` and gap in
`(0,1/8)`. This is a verifier failure (no present branch is claimed to
emit `g`), exactly as labelled there.

### 5.3 Local-marginal verifiers are blind to the doubled family

By the audited Theorem P (global-guard note, with its repairs), for
`b >= 8`, `L > 2b+2`, `T = A^{L-1}C` and `S_{L,b} = A^{2L-2-b} C A^b C`,
every span-`<= b` read marginal agrees between `T` and `S_{L,b}`. Hence
any verifier whose acceptance depends only on those marginals has the
same acceptance probability under both truths; it cannot certify which
one is the truth. The doubled family is in `C_506(L)` and `T` is not
`WinSep`. This limits a large verifier class, but is not a refutation of
all certificates.

## 6. `(GUARD_BL)` and what the certificate route gives

**Proposition 6.1 (proved here).**

*(a) `X10'` implies `(GUARD_BL)` (with `C_G = c_10 10^8`, `C0 = C_{0,10}`).
Define `Psi(Y,g,u)`: run the `X10'` branch at exponent `u`; accept iff it
returns a verified `(g',C)` with `g'` a rotation of `g`. If `|S| = L` and
`g` is a rotation of `S`, `(P-complete)` gives such a `g'` with
probability `>= 1-2^-u` at `n >= N_q(B,L,u)`, and
`N_q(B,L,u) <= c_10 N*(B,L,2^-u) <= c_10 10^8 L(u+lnL)` by `X5(3)`
lower; take `C_G = c_10 10^8`. If `|S| = h > L` and `g` is not a rotation
of `S`, acceptance implies a verified wrong output, so `(P-sound)` bounds
it by `2^-u`.*

*(b) `(GUARD_BL)` plus a slice-sound branch implies `(P-sound)` of the
composed branch. Let `q0` be a branch that is `(P-complete)` on `H_10` and
`(P-sound)` on the slice `{|S| = L}` at `C0_s`. Run both `q0` and the guard
at exponent `u' = u+1`, and emit `q0`'s `(g,C)` only if `|g| = L` and the
guard accepts `g`. Then the composed branch satisfies `(P-sound)` with
`C0 = 5 max(C0_guard, C0_s)`: at `n >= C0 N*(B,L,2^-u)` we have
`n >= max(C0_guard, C0_s) N*(B,L,2^{-(u+1)})` by `X2'(c)`, and the two
cases `h > L` (guard soundness) and `h = L` (slice soundness) each give
error `<= 2^{-(u+1)}`.*

Proposition 6.1 is the exact sense in which the certificate-first route is
the general guard: `(P-sound)` of `X10'` and `(GUARD_BL)` are the same
statement up to the slice and a factor `5`.

**Theorem 6.2 (`(GUARD_BL)` for `L < 400`; proved here from audited
imports).** *With `C0 = 2^4096` and `C_G = 2^4096 * 400^2`,
`(GUARD_BL)` holds for every `L < 400` (modulo the short-read audit's
repair of the written `(P-complete)` proof).*

*Proof.* Use the short-read branch as the guard of Proposition 6.1(a).
For `L < 400` it is promise-certified with `C0 = 2^4096` and
`c_q' = 2^4140` (short-read note Theorem 7.1, audit: `(P-sound)` holds,
`c_q <= 2^4140`, `(P-complete)` true with a repaired proof). At `B = L`,
`N_q(L,L,u) = 2^4096 L^3 u <= 2^4096 * 400^2 * L(u+lnL)` since
`u/(u+lnL) <= 1` and `L^2 <= 400^2`; hence
`n >= C_G L(u+lnL)` gives `(G-complete)` with `C_G = 2^4096 * 400^2`.
`(G-sound)` is the branch's `(P-sound)`. The hidden work constant is
`2^{O(K4(L))}`, bounded on `L < 400`. `[]`

For `L >= 400` `(GUARD_BL)` remains open: the short-read `c_q` and work
constant are `L`-dependent, and the dense certificate is not complete at
the `B = L` scale (Proposition 3.4).

## 7. Fastest general promise-certified method

**Theorem 7.1 (proved here from audited imports).** *At every fixed
`L >= 2` the benchmark `C_506` is covered by two promise-certified
branches:*

1. *the short-read branch on `R0 union R1 union R2 union R3`
   (`short-read-branch-506.md` Theorem 7.1): `C0 = 2^4096`,
   `c_q' = 2^4096 max(52500, 10^8 L^2)`, worst-case
   `O(nL) + 2^{O(K4(L))} = O(nL)` word-RAM (hidden constant
   `2^{O(K4(L))}`); for `L < 400` both constants are absolute
   (`c_q' <= 2^4140`, hidden constant bounded by `2^{O(2^{209})}`);*
2. *the dense branch `G*` on `R4` (`dense-long-read-sound-506.md`
   Theorems 6.1 and 5.1): `C0 = c_q = 2^42`, worst-case `O(nL)` with an
   absolute hidden constant.*

*Both are `O(nL)`; the first is not uniform in `L`, and the two do not
yet share one `VERIFY_u`, so this is not the target `T`.*

The uniform-in-`L` `O(nL)` target is exactly the statement that the
short-read constants can be made absolute for all `L` and one verifier
shared (or replaced by an `L`-uniform `O(nL)` decoder of the same class).
The other proved methods, for comparison:

- **Insertion-LR guard** (global-guard note Theorem S, audited): with `M`
  rivals, `O(MnL^2 polylog(nL))` word operations and absolute
  `C0 = 10 + log2 M` **only for that finite rival list**. For the full
  single-insertion neighbourhood `M = O(L)`, `C0 = O(log L)` and the cost
  `O(nL^2 polylog)` with the sharing lemma. It is not general: the list
  must contain the truth.
- **Exact GLR over all rivals of length `<= Bcap`**: `O(4^{Bcap} n L)`
  word operations conditional on `(O3)`, `O(4^{Bcap} n Bcap L)` without;
  here `Bcap = O((nL/u)^{1/4})`, so at the `B = L` scale this is
  `4^{O(L^{1/2})} n L` and at `n ~ L^3` it is `O(4^L n L)`. The proved
  sufficient `C0` from the union bound grows with `Bcap`; no absolute `C0`
  is proved. This is the fastest known exact general upper bound, not the
  fastest possible.
- **All-lag pair front end**: `O(nL log L)` by FFT (proved as an upper
  bound; `O(nL)` is the labelled word-RAM convolution conjecture). It is a
  front end, not a certified guard, and pair data has the phase ambiguity
  of §3.4.

No superlinear lower bound for the `B = L` problem is proved in any
audited note; the convolution obstruction is a labelled conjecture, not a
theorem.

## 8. Finite verifier

`python3 docs/research/verify_506_full_read_bl_certificate.py` (standard
library only; exact `Fraction`/integer arithmetic; all logarithms are
rigorous `atanh` brackets; no Monte Carlo). It checks:

- **[A]** the per-truth separation arithmetic
  `C0(u-2)/2 >= 1/2` on a grid and the worst spot `(C0,u) = (2,3)`;
- **[B]** `15000 L(3+lnL) < 4^{L+1}` at `L = 30` with a rigorous `ln 30`
  bracket, monotonicity of `g(L) = 4^{L+1}/(L(3+lnL))` via
  `(3L-1)(3+lnL) >= 15 > 1+1/L` for all `L >= 2`, and the same at the
  large absolute `c_q = 2^4148`, `L = 2500`;
- **[C]** the `(P-sound)` assembly constants `41/128 < 1` and the
  `C0 = 2^42` guard inequalities;
- **[D]** the score witness at `L = 3`: exact read laws of `A^198 C` and
  `A^199 C`, `KL in (0,10^-6)` and mean gap in `(0,1/8)` with rational log
  brackets;
- **[E]** the `S_a` spectrum rounding at `a = 221`:
  `(c_{A^9},c_{C^9},c_{G^9})(S) = (407,967,195)`, the `lambda`-scaled
  values round to `(407,966,195) = c(g_221)`, and the `32` boundary
  windows occur once.

Recorded output 2026-12-12 (tail):

```
[ok] B: 15000*30*(3+ln30) < 4^31 (exact bracket)
[ok] B: (3L-1)(3+lnL) >= 15 > 1+1/L for all L >= 2, hence g(L) = 4^{L+1}/(L(3+lnL)) is increasing (exact)
[ok] B: 2^4148 * 15000*2500*(3+ln2500) < 4^2501 (exact bracket)
[ok] C: 1/128 + 1/16 + 1/4 = 41/128 < 1 (exact)
[ok] C: C0 c_B >= C_U (exact)
[ok] C: C0 >= 2^22 (exact)
[ok] C: C0 * 10^-8 * 2 >= 1 (exact)
[ok] C: C0 c_B K u >= 4 at K=3, u=3 (exact)
[ok] D: read laws normalise exactly (h = 199, 200)
[ok] D: KL(q_S||q_g) bracket lies in (0, 10^-6) (exact)
[ok] D: mean score gap bracket lies in (0, 1/8) (exact)
[info] D: KL in [3.971596e-08, 3.971596e-08]; score gap in [2.666922e-04, 2.666922e-04] (exact brackets)
[ok] E: |S_221| = 1601, |g_221| = 1600 (exact)
[ok] E: c_{A^9}(S) = 407, c_{C^9}(S) = 967, c_{G^9}(S) = 195 (exact)
[ok] E: c_{A^9}(g) = 407, c_{C^9}(g) = 966, c_{G^9}(g) = 195 (exact)
[ok] E: lambda*c_A(S) rounds to c(g) (exact)
[ok] E: lambda*c_C(S) rounds to c(g) (exact)
[ok] E: lambda*c_G(S) rounds to c(g) (exact)
[ok] E: the 32 boundary windows occur once in both words (exact)
OK: 37 full-read-bl-certificate checks passed
```

The computations are evidence for the finite instances; the
all-parameter statements are the proofs and imports cited.

## 9. Limitations

- `X10'` is **not** discharged. `(P-sound)` is proved for `G*`
  (Theorem 3.3), but `(P-complete)` on `H_10` is open, and `G*` provably
  cannot supply it at the `B = L` scale (Proposition 3.4). A failed
  construction is not an impossibility proof: an `O(nL)` decoder for
  every primitive length-`L` truth is not ruled out, only not exhibited.
- `(GUARD_BL)` is proved only for `L < 400` (Theorem 6.2), and that uses
  the short-read branch whose written `(P-complete)` proof the audit
  repairs. The hidden constant there is astronomical though absolute on
  that range.
- The certificate-first interface (Definition 3.1/Lemma 3.2) is a
  sufficient condition, not a necessary one; `(P-sound)` could be proved
  without a certified family.
- The refutations in Section 5 are for specific verifiers/statistics, not
  for all certificates; the doubled-family blindness is for local
  marginals only.
- The `O(nL log L)` pair front end is an upper bound, and `O(nL)` is the
  labelled convolution conjecture, not a theorem of this note.
- No Lean, no manuscript change, no milestone completion, no general
  lower bound. Exactly `epsilon = 1/20`.

## Ledger

- **Question.** Can `X10'` (Definition P, home class `h = L`, absolute
  `C0`, `B`-free) be discharged in `O(nL)` word-RAM by the
  certificate-first route, where the `h = L` branch emits a certificate
  checked by a shared `O(nL)` verifier, so that soundness against every
  longer truth reduces to that truth's own `C0 N*` threshold rather than
  to a separating statistic? Also: a joint-read or vector-valued `O(nL)`
  statistic, or a truly global `phi_g`; and if `O(nL)` fails, the fastest
  general promise-certified method.
- **Result.** `(P-sound)` of `X10'` is **proved** for the dense branch
  `G*` with absolute `C0 = 2^42` (Theorem 3.3); the per-truth threshold
  defeats the TV coupling (Proposition 2.1). `(P-complete)` is **not**
  discharged: `G*` provably cannot be complete at the `B = L` scale
  (Proposition 3.4), and no `O(nL)` decoder for all primitive
  length-`L` truths is known (Section 4). The certificate-first route is
  equivalent to `(GUARD_BL)` (Proposition 6.1), which is proved for
  `L < 400` only (Theorem 6.2). The fastest general method proved is the
  pair of `O(nL)` promise-certified branches of Theorem 7.1 (short-read on
  `R0-R3`, dense on `R4`), with `L`-dependent constants for the first. The
  insertion-LR guard is `O(nL^2 polylog)` at `C0 = O(log L)` for the full
  insertion list but is not general.
- **Epistemic class.** Analytical proof from audited imports
  (Theorems 3.3, 6.2, 7.1; Proposition 2.1, Lemma 3.2, Proposition 6.1)
  plus one negative result proved here (Proposition 3.4) and exact finite
  computation (37 checks, no Monte Carlo). Not an independent audit, no
  Lean, no milestone claim.
- **Assumptions.** `#506` scope lock; exactly `eps = 1/20`;
  Definition P/V with the `N*` comparator knowing `B` not `h`; audited
  `X5` items 1-4 and the audited polynomial `B = L` bounds; the audited
  statements of the dense, short-read, blocks, blocks-abstain, dispatch
  and pairwise/bl-gap notes, with their audit repairs; standard
  Bretagnolle-Huber/Markov/Chernoff inequalities as stated.
- **Evidence.** Proofs in Sections 2-7; the finite verifier
  `verify_506_full_read_bl_certificate.py` (37 exact checks: TV exponents,
  the dense-threshold arithmetic, `(P-sound)` constants, the exact score
  witness, the `S_a` spectrum rounding).
- **Failed approaches.** Full-spectrum/dense training as the `B = L`
  branch (`D = 4^L` cannot be allocated at the sharp scale; Proposition
  3.4). ACAG spectrum/pair certificate against longer truths (audited
  `S_a` refutation). Score self-check (`KL < 10^-6`; wrong candidate
  accepted). Span-`<= b` local verifiers (doubled family, Theorem P).
  Treating the Definition-3.1 TV coupling as an obstruction under
  Definition P (Proposition 2.1).
- **Recommended next packet.** (i) An `O(nL)` (or `O(nL log L)`) decoder
  for every primitive length-`L` truth, e.g. via pair data plus
  triple-moment disambiguation with a proved pair-class bound, or via a
  new global statistic with a uniform normalized gap; (ii) one shared
  `VERIFY_u` across the five branches and the rebuilt selector; (iii) an
  independent audit of this note, especially Theorem 3.3's use of the
  dense Theorem 5.1 and Proposition 6.1's exponent bookkeeping.
- **Branch and commit.**
  `research/506-s49-blcert-20261212`, based on `origin/optimal-noisy` at
  `4bd54f36`; this note and its verifier are committed on it (signed
  commits). Not merged.
