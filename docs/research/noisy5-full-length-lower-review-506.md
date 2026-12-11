# #506 milestone 3: independent review of the full-length 5% `t`-term packet (1ddd35a)

Reviewer packet: independent review of
`origin/research/506-s49-leanbl-20261211` at `1ddd35a`. Files under review
(the complete diff `c3a3188..1ddd35a`):

- `AssemblyP1/Noisy5FullLengthLower.lean`
- `docs/research/noisy5-full-length-lower-506.md`
- `docs/research/verify_506_full_length_lower.py`
- `AssemblyP1.lean` (import registration only)

The reviewer did not write these files. This review claims nothing new about
the 5% algorithm; milestone 2 remains open, and the packet itself does not
claim milestone completion.

Scope lock (unchanged, [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)):
exactly `eps = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths, `h >= L >= 2`, branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither `h`
nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L`,
`0 < delta <= 1/8`, worst-case word-RAM `O(nL)`.

## Verdict summary

| Item | Verdict |
|---|---|
| 1. Builds (targeted only) | **Pass.** `lake build AssemblyP1.Noisy5FullLengthLower` replays 9206 jobs and completes successfully. A direct `lake env lean AssemblyP1/Noisy5FullLengthLower.lean` (not relying on the cached olean of the module itself) also succeeds. |
| 2. No `sorry`/`admit`/new axiom | **Pass.** No `sorry`, `admit` or `axiom` occurs in the module. All eight endpoint `#print axioms` reports list only `propext`, `Classical.choice`, `Quot.sound`. |
| 3. The theorem says what the note claims | **Pass.** `feasible5_full_length_two_point` is exactly the note's `(ln 2 / (3 * K1_5)) * L * log_2(1/delta) <= n` at `B = L`, with `K1_5 = 57 * w5 = 29792/5`; `feasible5U_full_length_two_point` and `feasible5_full_length_two_point_L` are the same statement for `Feasible5U` and in the packet's `L` notation. §2. |
| 4. Matches the `B = L` lower bound in the source note and its audit | **Pass for the `t` term only.** It is exactly (A) of `full-read-nstar-sharp-506.md` §3.2 and claim 3 of `full-read-nstar-sharp-audit-506.md` with the same `K_1`. The source's combined `10^-8 L (t + ln L)` bound is **not** claimed: the `ln L` term is planned, not formalized. §3. |
| 5. Finite verifier | **Pass as a finite supplement.** `python3 docs/research/verify_506_full_length_lower.py` prints `OK: 5463 checks passed`, as the note records. It does not replace the general Lean proof. |

No blocking repair is required. The only substantive caveat is the one the
note already states: this is the `t` term, not the full `B = L` lower bound.

## 1. Build and axioms

Setup: this worktree is a git worktree of the project repository checked out
at `1ddd35a` on `research/506-s49-leanfano-20261211`, based on `1ddd35a`.
`.lake/build` is the shared `/home/lubko/leanbuild-s49/build` and
`.lake/packages` the shared package checkout, exactly as in the other
session-49 Lean worktrees.

Disk check before building: `df -h /home/lubko` reports 11 GB available,
above the 3 GB stop threshold.

Targeted build (no full project build):

```
lake build AssemblyP1.Noisy5FullLengthLower
...
Build completed successfully (9206 jobs).
```

The eight endpoint reports are:

```
noisy5Law_runGenomeSym_succ       [propext, Classical.choice, Quot.sound]
ZD5_second_moment                [propext, Classical.choice, Quot.sound]
noisy5_full_length_chiSq_le       [propext, Classical.choice, Quot.sound]
noisy5_full_length_kl            [propext, Classical.choice, Quot.sound]
noisy5_full_length_testing_lower  [propext, Classical.choice, Quot.sound]
feasible5_full_length_two_point   [propext, Classical.choice, Quot.sound]
feasible5U_full_length_two_point  [propext, Classical.choice, Quot.sound]
feasible5_full_length_two_point_L [propext, Classical.choice, Quot.sound]
```

`grep -nE '\b(sorry|admit|axiom)\b|native_decide|implemented_by|@[extern|unsafe|opaque'`
finds no occurrence in the Lean module. To avoid trusting the shared build
cache for the module under review, the reviewer also elaborated the source
directly with `lake env lean AssemblyP1/Noisy5FullLengthLower.lean`; it
succeeds (about one minute) and prints the same eight axiom reports.

## 2. What the packaged endpoints say

- `feasible5_full_length_two_point (m : Nat) (hm : 1 <= m)
  (delta : Real) (hdelta0 : 0 < delta) (hdelta : delta <= 1/8) (n : Nat)
  (h : Feasible5 (m+1) (m+1) n delta) :
  (Real.log 2 / (3 * K1_5)) * ((m+1 : Nat) : Real) *
    (Real.log (1/delta) / Real.log 2) <= (n : Real)` (line 451).
  This is `B = L = m+1` inside `InClass L L` (the `Feasible5` definition
  quantifies over `InClass B L`), for a finite-output randomized comparator
  with no computation restriction, and `log_2(1/delta)` is written as
  `log(1/delta)/log 2`.
- `feasible5U_full_length_two_point` (line 517) is the same conclusion from
  `Feasible5U (m+1) (m+1) n delta`, using the already-reviewed
  `feasible5U_iff`.
- `feasible5_full_length_two_point_L (L n : Nat) (hL : 2 <= L) ...`
  (line 526) restates the `Feasible5` version with `L = m+1`.

`K1_5` is defined as `57 * w5` with `w5 = 1568/15`, so
`K1_5 = 29792/5`, and `feasible5_full_length_two_point` is literally
`(ln 2 / (3 K_1)) L t <= n`, `t = log_2(1/delta)`.

The supporting chain is the expected one: the one-`b` density
`q_b = P_0 (1 + Z_b/L)` (`noisy5Law_runGenomeSym_succ`), the second moment
`E_{P_0}[(Z_C-Z_G)^2] = L w5` (`ZD5_second_moment`), the bound
`q_G/P_0 >= 1/57` (`one_add_ZG5_div_ge`), hence
`KL(q_C||q_G) <= chi^2 <= 57 w5/L` (`noisy5_full_length_chiSq_le`,
`noisy5_full_length_kl`), and the randomized binary testing lemma
(`noisy5_full_length_testing_lower`). The final arithmetic converts
`log(1/(4 delta)) = (t-2) ln 2 >= (t/3) ln 2` for `t >= 3` (from
`delta <= 1/8`).

## 3. Comparison with the source note and its audit

The source note `docs/research/full-read-nstar-sharp-506.md` on
`origin/optimal-noisy` (§3.2, equation (A)) proves

```
n >= L ln(1/(4 delta)) / K_1 >= a L t,   a = ln2 / (3 K_1),   K_1 = 57 w = 29792/5.
```

The Lean theorem is exactly the last inequality, for every `Feasible5` and
`Feasible5U` comparator at `B = L`. The independent audit
`full-read-nstar-sharp-audit-506.md` records claim 3 (`t` term, one-defect
pair, `K_1 = 29792/5`) as **PASS** and independently recomputes
`w = 1568/15`, `K_1 = 29792/5`. The Lean constants agree.

The source note's headline is the combined lower bound
`10^-8 L (t + ln L) <= N*(L,L,delta)`, which adds the two-defect Fano term
(§3.3, `K_2 = 4135405568/225`). The reviewed packet proves only the `t`
term; its note says so in the status line, §2 and §5. The finite verifier's
`K_2` arithmetic is a check of the planned step, not a proof of it. So the
packet is consistent with, but does not formalize, the full `B = L` lower
bound.

One wording nit, not a mathematical defect: the note says
`grep -ri fano AssemblyP1/*.lean` is empty. At `1ddd35a` it matches one
comment line in the new `Noisy5FullLengthLower.lean` itself ("Fano over
two-defect spacings"); among the pre-existing milestone-1 modules there is
indeed no Fano or multiple-hypothesis lemma.

## 4. Finite verifier

`python3 docs/research/verify_506_full_length_lower.py` prints
`OK: 5463 checks passed`, matching §3 of the note. It exactly checks, over
the rationals and by enumeration for `L = 2..5`: the channel constants
`v5 = 45472/855`, `w5 = 1568/15`, `K1 = 29792/5`; the density forms, the
`1/57` floor, `E[(Z_C-Z_G)^2] = L w5`, and `chi^2 <= 57 w5/L`; and the
arithmetic of the planned Fano step (`K2`, `K2 < 21875000`, `8^8 < 14^7`).
It is a finite supplement: the all-`L` statements are the Lean theorems.

## 5. Caveats

- Only the `t` term is proved. The `ln L` term and the combined `10^-8`
  constant remain open; the note's §4 lists the missing lemmas.
- The packet settles nothing about the 5% upper bound, an algorithm, or
  `O(nL)` runtime (milestone 2).
- No claim is made for `B > L` or for the length-blind estimator.

## Ledger

- **Question.** Does `AssemblyP1/Noisy5FullLengthLower.lean` at `1ddd35a`
  build without placeholders or new axioms, and does it prove the `t`-term
  `B = L` 5% lower bound claimed by its note and by
  `full-read-nstar-sharp-506.md` §3.2?
- **Result.** Yes. Targeted build and direct elaboration succeed; only
  `propext`, `Classical.choice`, `Quot.sound` appear; the packaged theorem
  is `(ln2/(3*57*w5)) L log_2(1/delta) <= n` for every `Feasible5` and
  `Feasible5U` comparator at `B = L`, `2 <= L`, `0 < delta <= 1/8`; the
  verifier prints 5463 passing checks.
- **Epistemic class.** Independent code and statement review of a
  kernel-checked Lean development (the reviewer wrote none of it), plus a
  finite exact verifier as supplement.
- **Assumptions.** Scope lock above; `B = L`; `delta <= 1/8`; the comparator
  may know `B = L` and is computationally unrestricted, as `N*` allows.
- **Evidence.** `lake build AssemblyP1.Noisy5FullLengthLower` (9206 jobs);
  direct `lake env lean`; eight axiom reports; the exact source note and
  audit at `origin/optimal-noisy`; `verify_506_full_length_lower.py`.
- **Failed approaches.** None found in the packet. The note correctly
  records that the adjacent one-`C` pair cannot work at `B = L` (all
  one-`C` words are rotations) and that the naive ML union bound is vacuous
  at cyclic distance one.
- **Recommended next packet.** Formalize the `ln L` term (see the companion
  part of this packet): generic Fano/mutual-information lemmas, the
  two-defect KL bound, and the packaging arithmetic.
- **Branch / commit.** `research/506-s49-leanfano-20261211`; see the commit
  containing this note.
