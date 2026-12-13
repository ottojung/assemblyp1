# Independent audit of the Lean refutation of Lemma CV of the strong guard: the counterexample lies in `C_506(18)`, so Lemma CV is REFUTED and Theorem SG is OPEN (#506 milestone 2/3, exactly `eps = 1/20`)

Status: **independent audit, not the author's note**. Audited material:
`AssemblyP1/Noisy5BLGuardRandom.lean`,
`docs/research/lean-506-guard-random.md` and
`docs/research/verify_506_guard_random.py` on
`origin/research/506-s50-leanguard2-20261213` at `e8b209de` (unaudited),
against Lemma CV of the audited merged note
`docs/research/full-read-bl-guard-strong-506.md` and its audit
`docs/research/full-read-bl-guard-strong-audit-506.md`. The refutation is
**confirmed**: the Lean endpoint is kernel-checked, and the counterexample is
inside the merged note's scope (primitive `S = A^13 C^14`, `h = 27`, `L = 18`,
`L < h < 2L`, `S in C_506(18)`), so the merged note's Lemma CV is refuted, not
merely a stronger unrestricted variant of it. The `(UM)` and `(Q)` bounds of
Proposition CONC, the `Psi_U` error bound and Theorem SG are consequently
**OPEN**. No new milestone completion, no general lower bound, no other noise
rate. Exactly `epsilon = 1/20`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Companion finite verifier:
[`verify_506_guard_random_audit.py`](verify_506_guard_random_audit.py)
(standard library and `fractions.Fraction` only; exact arithmetic; no
randomness; no floating point in any decision; shares no code with the
audited branch's verifier).

Labels: **kernel-checked** (Lean, with the axiom list), **verified finite**
(exact bounded computation; evidence for the listed instances only),
**proved** (argument in this note), **imported** (from a named note),
**open** (not established), **new/unaudited** (proved here but not audited).

## 0. Verdict

| # | Packet item | Verdict |
|---|---|---|
| 1 | The Lean statement is the negation of Lemma CV as the merged note states it: same read model, quantifiers, constant and scope | **PASS**. `lemma_CV_false` negates `Var(X_a) <= (27/100)L` for `L <= h`, under exactly the repository's contiguous-window `noisy5Law`; it quantifies over a larger class than the note (no `C_506`), but the witness `A^13 C^14` is verified finite to lie in `C_506(18)`, so the note's `C_506` version is refuted too. |
| 2 | Hygiene: no `sorry`/`admit`/`axiom`/`native_decide`; `#print axioms`; `lake build --wfail` of the module and of the `AssemblyP1` root | **PASS**. No forbidden token; the only axioms are `[propext, Classical.choice, Quot.sound]`; both builds succeed with `--wfail`. |
| 3 | Does the failure break the merged guard's conclusions `(UM)`/`(Q)`/`Psi_U` error and downstream? | **FAIL** (the conclusions are no longer proved). Lemma CV is used in Proposition CONC's `(UM)` bound and in the correction term of `(Q)`; both bounds, the `Psi_U` error bound, Theorem SG, and every statement importing them are now **OPEN** for `|S| >= 2L` and as all-`|S| > L` statements; on `L < |S| < 2L` the `(L,2L)` part is restored for `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L (after its audit repairs R-1..R-8), with `h = 2L` and `h > 2L` still open. The `(BND)` component and Lemma SPLIT are unaffected. |

Overall: **PASS for the refutation, FAIL for the guard's proof chain.** No
repair of the guard is claimed here.

## 1. Read model and the exact statement compared

The repository's read law is `noisy5Law S L = noisyLaw (1/20) S L`, a uniform
start over the `S.len` contiguous circular windows
(`SourceFaithfulIs.Genome.window S L t` is `fun d => S.cycl (t + d)`) followed
by the product 5% substitution channel. The audited module proves
`noisy5Law_eq_window`:

```
noisy5Law S L y = (1/h) sum_{t : Fin h} readChannel (1/20) (S.window L t) y .
```

The merged note's Lemma CV (Section 4) says, in the standing context
`L >= 18`, `S in C_506`, `L < h < 2L` (and it states it for all `h >= L`):

> `Var_S(X_a) <= (27/100) L` for every letter `a` and every truth length `h >= L`,

where `X_a` is the count of `a` in one noisy read. The Lean endpoint is

```
theorem lemma_CV_false :
  ¬ (∀ (S : DNAGenome) (L : ℕ) (a : DNA), L ≤ S.len →
      varNoisy (L := L) S (fun y : DNARead L => (readCount y a : ℝ)) ≤
        (27 / 100) * (L : ℝ))
```

`varNoisy` is the variance under `noisy5Law` (`expect f^2 - (expect f)^2`),
`readCount y a` is `X_a`, and the constant is the same `27/100`. The quantifiers
`L ≤ S.len` are the note's `h >= L`; the Lean statement is stronger because it
has no `C_506` hypothesis and no `L >= 18`. The next section supplies the
missing scope check.

## 2. Scope: `S = A^13 C^14` is in `C_506(18)`

`C_506(L)` (composition3 Section 1.1) is: primitive circular DNA words of
length `h >= L` whose own-length `L`-spectrum fibre is a singleton rotation
class. Its Lean counterpart is `AssemblyP1.CleanBoundaryL.InClass B L S :=
S.IsPrimitive ∧ L <= S.len ∧ S.len <= B ∧ spectrumFibreCard S L = 1`.

For `S = A^13 C^14` and `L = 18`:

- `h = 27`, so `L = 18 <= 27 <= B = 27` and `L < h < 2L` (`27 < 36`), the
  regime of Proposition CONC;
- `S` is primitive (`gcd(13,14) = 1`; checked by the verifier);
- the 27 length-18 windows are all distinct, and each window has exactly one
  possible successor (its 17-suffix has exactly one extension inside the
  spectrum). The resulting successor permutation is a single 27-cycle, so the
  only word of length 27 with this integer spectrum is `S` up to rotation:
  `spectrumFibreCard S 18 = 1` (verified finite, exact, in
  `verify_506_guard_random_audit.py` `[B]`).

Hence `InClass 27 18 block27` holds in the finite sense, and the instance is
inside the scope of the merged note's Lemma CV. (The audited branch's own note
does not claim `C_506` membership; this audit checks it independently as an
exact finite computation. It is not kernel-checked.)

## 3. The counterexample, recomputed

With `S = A^13 C^14`, `h = 27`, `L = 18`, `a = A`, the window counts are
`13,12,11,10,9,8,7,6,5,4,4,4,4,4,5,6,7,8,9,10,11,12,13,13,13,13,13`, with

```
sum_t C_A(t) = L * 13 = 234,   sum_t C_A(t)^2 = 2334,
Var_t(C_A) = 2334/27 - (234/27)^2 = 34/3.
```

The exact variance identity of Section 5 gives
`Var(X_A) = 18787/1800` (approximately `10.4372`), and
`(196/225) Var_t(C_A) = 6664/675 > 243/50 = (27/100) 18`. Both the identity and
the values are checked in `[A]` of the audit verifier, independently of the
audited branch's script. In particular the merged note's step
`Var(C_a) <= L/4` fails (`34/3 > 9/2`).

## 4. Hygiene, axioms and builds

- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or
  `opaque` in `AssemblyP1/Noisy5BLGuardRandom.lean` (`grep`).
- `#print axioms` is included for every exported theorem. In this worktree,
  `LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1.Noisy5BLGuardRandom`
  succeeds (`9152 jobs`), and the `#print axioms` lines for
  `lemma_CV_false`, `lemma_CV_counterexample`,
  `varNoisy_ge_lam_sq_varWindow`, `noisy5Law_eq_window`,
  `sum_readChannel_count`, `channel_sq_sum_ge`, `expect_count`,
  `expect_count_sq_ge`, `var_shift_fin` and `varWindow_block27` all report
  exactly `[propext, Classical.choice, Quot.sound]`.
- `LEAN_NUM_THREADS=2 lake build --wfail AssemblyP1` succeeds (`10034 jobs`).

These are PASS. They say the refutation is real, not that the rest of the
guard is.

## 5. Weakest correct replacement (new, unaudited)

The exact statement for contiguous windows is the following.

**Proposition CV' (new, unaudited).** *Let `S` be a circular word, `h = |S| >=
L >= 2`, `p_a = (#a)/h`, and `X_a` the count of `a` in one read of
`noisy5Law S L`. Then*

```
Var(X_a) = 59L/3600 + (112/3600) L p_a + (196/225) Var_t(C_a),
Var_t(C_a) = (1/h) sum_t C_a(t)^2 - (L p_a)^2 .
```

*Consequently*

```
Var(X_a) <= 171L/3600 + (49/225) L^2 ,
```

*and the `L^2` coefficient cannot be replaced by `o(L^2)` uniformly: for
`S_m = A^m C^m` and fixed `L`, `Var_t(C_A) -> L^2/4` as `m -> infinity`.*

*Proof.* `noisy5Law` is the window average (`noisy5Law_eq_window`,
kernel-checked). Conditional on the window `W`, `X_a` is a sum of independent
indicators with success probability `base(W_i,a)`, so
`E[X_a|W] = L/60 + lambda C_a(W)` and
`Var(X_a|W) = 59L/3600 + (112/3600) C_a(W)` (`lambda = 14/15`; the conditional
part of guard2 Lemma 3.1(1), which is exact and does not use the
hypergeometric formula). Since `sum_t C_a(t) = L h p_a`, `E[C_a] = L p_a`. The
law of total variance gives the identity. Popoviciu's inequality (`0 <= C_a <=
L`) gives `Var_t(C_a) <= L^2/4`, and `p_a <= 1` gives the displayed bound.
For `S_m = A^m C^m`: windows with starts deep in the `A`-run have
`C_A = L`, those deep in the `C`-run have `C_A = 0`, each about `m - O(L)`
of the `2m` starts, and the remaining `O(L)` transition windows have
`C_A in [0,L]`; hence
`sum_t (C_A - L/2)^2 = 2(m - O(L)) (L/2)^2 + O(L^3)`, so
`Var_t(C_A) -> L^2/4`. `[]`

(Numerically, `A^m C^m` at `L = 18` gives `163/6 = 27.17` for `m = 18`,
`3081/50 = 61.62` for `m = 50`, and `161031/2000 = 80.5155` for `m = 2000`,
against `L^2/4 = 81`; audit verifier `[D]`.)

This is the sharp universal replacement: the hypergeometric `L p(1-p)` factor
is really `Theta(L^2)`, so any `O(L)` variance input must use additional
structure of the truth class, not just `h >= L`. Whether `C_506` supplies such
control is **open** (the counterexample itself is in `C_506` and already has
`Var_t(C_A) = 34/3 > L/4`). A `p_a`-dependent bound of the form
`Var_t(C_a) <= L^2 p_a(1-p_a)` is plausible from the examples but is **not
proved here** and is left as a conjecture.

## 6. What this does and does not refute

**Refuted (kernel-checked endpoint or exact finite instance):**

- `full-read-bl-guard-strong-506.md` Section 4 Lemma CV.
- `full-read-bl-guard2-506.md` Lemma 3.1(1) (the exact hypergeometric
  `Var(C_a)`): the same instance gives `Var(C_A) = 34/3`, not `14/9`. Lemma
  3.1(4) (`Var(X_a) <= 0.27 L` for `h >= 2L`) is also false, but needs an
  `h >= 2L` witness: `S = A^18 C^18`, `h = 36 = 2L`, `L = 18`, gives
  `Var(C_A) = 163/6` and `Var(X_A) = 130897/5400 > 243/50 = 0.27 L` (audit
  verifier `[A]`; block27 alone is `h = 27 < 2L` and does not refute part 4).
  Part 2's lower bound is also false as stated: `S = (ACGT)^2`, `h = 8 = 2L`,
  `L = 4`, gives `Var(X_A) - 19L/400 = -28/300 < (7/90)L/h` (audit verifier
  `[A]`). (Lemma 3.1 as stated has no primitivity hypothesis.) This is the
  upstream `(I-VAR)` input. The proof of guard2
  Proposition 3.2 also uses Lemma 3.1(2)'s lower bound, which is false at
  least for non-primitive balanced periodic words; its statement is **not**
  re-assessed here.

**Open (were proved or conditional on the above):**

- `full-read-bl-guard-strong-506.md`: Proposition CONC's `(UM)` and `(Q)`
  probability bounds; the `Psi_U` error bound; Theorem SG; the tag 7/8/11
  composite `(P-sound)` consequence (Section 8 item 1); the `X10'` guard half.
- `full-read-bl-guard-strong-audit-506.md`: the audit PASS on the `(UM)`/`(Q)`
  concentration steps and on Theorem SG (the audit did not re-derive Lemma CV).
- The 20 merged notes whose status line repeated "the strong `(GUARD)` for all
  `h > L` is proved by [full-read-bl-guard-strong-506.md]": each now says it is
  OPEN (`e9word`, `estar`, `guard`, `guard-close`, `guard2`, `guard3`,
  `guard4`, `guard5`, `hierarchy`, `mi`, `mi-truescale`, `rw`, `rw-tiny`,
  `rw-tiny2`, `rw-tiny3`, `rw-tiny4`, `stable`, `wholeread`, `wplus`,
  `length-guard`).
- `composition3-promise-506.md`: the `X10'` guard half, the `H_R1` `F12`
  composite, and the `X10'` row of the yardstick table.
- `x10-decoder-506.md`: Theorem F12's `Psi_U` half, import `(I-SG)`.
- `x10-np1-506.md`: import `(I-SG)` and the slice-plus-guard statement.

**Not affected by this counterexample:**

- Lemma SPLIT (kernel-checked in `AssemblyP1/Noisy5BLGuardCore.lean`; it is
  deterministic and does not use Lemma CV).
- The `(BND)` component of Proposition CONC (it uses `(I-BND)`).
- The weak `(GUARD)` for `Psi_W` assembled in `full-read-bl-guard-close-506.md`
  (it does not use the strong note).
- The `h >= 2L` and `L <= 17` routes of Theorem SG are not refuted by this
  instance, but they are not re-audited here; the `h >= 2L` route imports
  guard2's variance test, whose proof uses the affected Lemma 3.1.

## 7. Verifier

`python3 docs/research/verify_506_guard_random_audit.py` (about 0.2 s):

```
[ok] [A] sum_t C_A(t) = L*13 = 234 and sum_t C_A(t)^2 = 2334
[ok] [A] Var_t(C_A) = 34/3 = 34/3
[ok] [A] Var(X_A) = 18787/1800 = 18787/1800
[ok] [A] (196/225) Var(C_A) = 6664/675
[ok] [A] 6664/675 > 243/50 = (27/100) 18, so Var(X_A) > (27/100) L
[ok] [A] S=A^18 C^18, h=36=2L: Var(C_A)=163/6, Var(X_A)=130897/5400 > 243/50
[ok] [A] S=(ACGT)^2, h=8=2L, L=4: Var(X_A)-19L/400 = -28/300 < (7/90)L/h
[ok] [B] S = A^13 C^14 is primitive
[ok] [B] h = 27 satisfies L = 18 <= h and L < h < 2L
[ok] [B] own-length 18-spectrum fibre of S is one rotation class, so S in C_506(18)
[ok] [C] hypergeometric L p (1-p)(h-L)/(h-1) = 14/9 != Var_t(C_A) = 34/3
[ok] [D] exact identity and Var(C_a) <= L^2/4 on 24 (S,L,a) instances
[ok] [D] A^m C^m: Var_t(C_A) increases toward L^2/4 (m = 18, 200, 2000)
[ok] [D] m = 2000 value 161031/2000 is within 1 of L^2/4 = 81
OK: all guard-random audit checks passed
```

Also run in this packet: the two merged verifiers
`verify_506_full_read_bl_guard_strong.py` and
`verify_506_full_read_bl_guard_strong_audit.py` after their Lemma CV lines
were turned into exact checks of the refutation; both print `OK`. Their
recorded output blocks in the two merged notes match the runs byte for byte.

## Ledger

- **Question.** Is the kernel-checked refutation of Lemma CV of the strong
  guard correct, in the merged note's scope, and what follows downstream?
- **Result.** Lemma CV is **REFUTED** for the contiguous-window read model at
  `S = A^13 C^14`, `h = 27`, `L = 18`, `a = A`: `Var_t(C_A) = 34/3` and
  `Var(X_A) = 18787/1800 >= 6664/675 > 243/50 = (27/100)18`. The instance is
  primitive, `L < h < 2L`, and in `C_506(18)` (singleton own-length spectrum
  fibre), so it is in the merged note's scope. The `(UM)`/`(Q)` bounds of
  Proposition CONC, the `Psi_U` error bound, Theorem SG and their downstream
  uses are **OPEN**. The weakest correct replacement is the exact identity
  with `Var_t(C_a) <= L^2/4`, which is asymptotically sharp and shows no
  uniform `O(L)` variance bound exists.
- **Epistemic class.** Kernel-checked Lean (negative result) with an exact
  finite scope check and exact finite arithmetic; the replacement CV' is a new
  unaudited proof.
- **Assumptions.** The existing repository read model and 5% channel only;
  no new assumption, no new axiom.
- **Evidence.** `AssemblyP1/Noisy5BLGuardRandom.lean`; `--wfail` builds of the
  module and of `AssemblyP1`; `#print axioms` lines; the `C_506` scope check,
  and the merged verifiers, in
  `docs/research/verify_506_guard_random_audit.py`.
- **Failed approaches.** Proving Lemma CV as stated: its `Var(C_a) <= L/4`
  step is the hypergeometric variance of a uniform `L`-subset. No repair by a
  constant is possible: the true worst case is `Theta(L^2)`.
- **Recommended next packet.** Decide whether `C_506` controls the window-count
  variance (or replace the `(UM)`/`(Q)` concentration route). Also re-audit
  guard2 Proposition 3.2's variance inputs under the contiguous model.
- **Branch and commit.** Branch `research/506-s50-cvcheck-20261213`, based on
  `origin/research/506-s50-leanguard2-20261213` at `e8b209de` with
  `origin/optimal-noisy` merged in; signed commits on the branch.
