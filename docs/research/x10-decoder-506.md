# `X10'` decoder half at `B = L`: a guard-free `R1` Euler branch (tag 12) with `(P-complete)` and slice `(P-sound)` at `c = 3x10^12`, closing `R1 \ COVER` on the slice; full `(P-sound)` conditional on the independently audited strong guard (#506 milestone 2)

Status: **research note, new result proved here modulo the labelled audited
imports of Section 1; independently audited (PASS with repairs R-1 to R-4, no
FAIL) at `2f7a4fd8` on `origin/research/506-s50-x10audit-20261212`.** **Update 2026-12-13:** the imported strong guard `Theorem SG` used in Theorem F12 is now **OPEN**, because its Lemma CV is refuted for the contiguous-window read model by the kernel-checked `AssemblyP1.Noisy5BLGuardRandom.lemma_CV_false` ([lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); Theorem F12's `Psi_U` half is therefore conditional on an open statement. On `L < |S| < 2L` the `(L,2L)` part is restored for the modified test `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L (after its audit repairs R-1..R-8); `h = 2L` and `h > 2L` were open. **Further update 2026-12-13:** they are now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new note, independently audited PASS with repairs R-1..R-3 and verifier items V-1..V-2), so with Theorem SG-2L the strong `(GUARD)` holds for all `h > L` at exactly `eps = 1/20` (contiguous circular uniform-start read model, `B >= |S|` in soundness); `X10'` still needs its decoder half. Session 50,
2026-12-12, branch `research/506-s50-x10dec-20261212`, based on
`origin/optimal-noisy` at `54056275`. This is **Goal B** of the packet:
one open part of the `X10'` decoder half is closed exactly, with
constants, and the remainder is stated precisely. Goal A (all of
`H_10`) is **not** proved, and no milestone completion or general lower
bound is claimed. Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered. No Lean, no manuscript change.

Companion finite verifier:
[`verify_506_x10_decoder.py`](verify_506_x10_decoder.py)
(standard library only; exact integer and `Fraction` arithmetic; no
randomness; no floating point in any decision). Recorded output is in
Section 9.

Labels: **proved here** (argument in this note from imported statements),
**imported audited** (proved in a named note with an independent audit
PASS, at that scope), **conditional** (hypothesis in the same sentence),
**verified finite** (exact bounded computation; evidence only),
**open**, **conjecture** (labelled, one-way where stated).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`L >= 2`, `u >= 3` an integer, `C_506 = C_506(L)` as in
[composition3-promise-506.md](composition3-promise-506.md) Section 1, and
`H_10 = {S in C_506 : |S| = L}`.

Let `G9(S)` be the de Bruijn multigraph of the cyclic `9`-mer spectrum
of a length-`L` word (vertices: `8`-mers in the support; edges: `9`-mers
with multiplicity, for `L >= 10`). `R1mult` is the multiplicity form of
`R1`: every vertex has total non-loop out-edge multiplicity at most `1`.
Put `H_R1(L) = {S in H_10 : L >= 10 and S satisfies R1mult on G9(S)}`. 
**Multiplicity reading (named):** `R1mult` is the audited multiplicity reading of `R1` (dispatch audit Section 2): `R1` means every vertex has total non-loop out-edge *multiplicity* at most 1, not merely at most one distinct non-loop out-edge. Under this reading `H_R1 = R1 cap H_10`; under the literal distinct-edge reading `R1` would strictly contain `H_R1` (the reflection mates of full-read-bl-decoder Theorem R), which is not the reading used in this note.

- **Theorem R12-C (proved here modulo imports; `P-complete` on `H_R1`).**
  The branch `out12` of Section 4 (deterministic spectrum front end,
  `R1mult` check, forced Euler reconstruction, tag-12 certificate) is
  length-blind, worst-case `O(nL)` word-RAM for `n >= 1`, and for every
  `S in H_R1(L)`, every `B >= L`, every integer `u >= 3`, and every
  `n >= N_R1(B,L,u) := 14000 L (u+2) + 9800 L b` with
  `b = ceil(log2 L)`, it returns a `VERIFY_u`-accepted certificate for a
  rotation of `S` with probability at least `1 - 2^-u`. Moreover
  `N_R1(B,L,u) <= c_R1 N*(B,L,2^-u)` with **`c_R1 = 3x10^12`**, uniformly
  in `B >= L`.
- **Theorem R12-S (proved here modulo imports; slice `(P-sound)`).**
  On the slice `B = L`, `out12` is slice-sound with
  **`C0 = 3x10^12`**: for every integer `u >= 3`, every `S in C_506` with
  `|S| = L`, and every `n >= 3x10^12 N*(L,L,2^-u)`,
  `Pr[out12 returns a verified (g,C) with g not a rotation of S] <= 2^-u`.
  The verifier `check_12` is fixed, deterministic, and worst-case
  `O(nL)` word-RAM on every input (Theorem V12, Section 4).
- **Ungated full `(P-sound)` is refuted** for spectrum/`R1` branches of
  this form (Section 5, imported audited witness): the `h = L+1`
  front-end mixture rounds to the spectrum of a wrong length-`L` `R1`
  word, which the tag-12 checks accept. Slice-soundness above is the
  correct ungated scope.
- **Conditional full `(P-sound)` (Theorem F12).** *If* the strong guard
  `Theorem SG` for `Psi_U` (Section 1.2; audited PASS with repairs R-1..R-6 at
  `668e40c5` on `origin/research/506-s50-gsaudit-20261212`, but **now OPEN**:
  Lemma CV is refuted in [lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md); for
  `L < |S| < 2L` the guard half holds for `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
  Theorem SG-2L, while `h = 2L` and `h > 2L` were open. **Update 2026-12-13:** the guard half for `h >= 2L` is now supplied for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, independently audited), so with Theorem SG-2L it holds for all `|S| > L`)
  holds as stated there, the
  composite branch `out12 /\ Psi_U` (both at exponent `u+1`) is
  promise-certified on `H_R1` in the full sense of Definition P, with
  `C0 <= 2^208` and `c <= 2^56`, in `O(nL)` work.  The slice half of this
  implication is proved here; only `Psi_U` is imported conditionally.

Consequences for the `X10'` coverage map (Section 6): with
`COVER_anchor`, `RES`, `SUPERLIN`, `A_dag` as defined in
[full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Section 5.2
(re-audited corrected identity), the new slice-verified cover is
`VC(L) = (H_V u H_ACAG^bal) u A_dag(L) u H_R1(L)` for `L >= 400`, plus
all of `H_10` for `L < 400` by the imported `SHORT` branch. Exactly,

```
H_10 \ VC  =  (RES \ H_R1)
            u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
            u (NP1-home \ VC)          (disjoint union, L >= 400).
```

The first piece is nonempty: Section 6.3 gives an explicit family in
`RES cap H_R1` (two-run words `A^x C^m` with `min(x,m) >= 700000`;
instance `x=700000, m=800000, L=1500000`, verifier [E]), so closing
`H_R1` on the slice genuinely shrinks `RES`, and it is the first
`O(nL)` verified slice decoder proved on any `RES` word beyond the
anchor cap `4^9`. `X10'` on the full `H_10` remains **open**: the three
displayed pieces above have no `O(nL)` slice-verified decoder at the
sharp scale (Section 7).

Relation to tag 8 (stated plainly, Section 1.3): the shared verifier
already records an `EULER` tag 8 with slice status, whose check is
bounded-enumeration uniqueness of the estimated spectrum with a work
guard. Tag 12 here is a guard-free implementation of the same home
class: the uniqueness check is replaced by the `R1mult` test plus the
forced Euler traversal, both `O(L)` on the spectrum, with explicit
constants and a slice-composition scheduling that Corollary 4.5 of the
shared-verifier note did not make. No new home class beyond `R1` is
claimed.

## 1. Scope, sources and imports

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506; milestone 2; exactly `eps = 1/20`
symmetric substitution; primitive circular singleton own-length
`L`-spectrum fibre truths of unknown length `h >= L >= 2`; branching
allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output). The yardstick `N*(B,L,delta)` is the comparator-knows-`B`
definition of [composition3-promise-506.md](composition3-promise-506.md)
Section 1.2; Definition P and Definition V are quoted there (Section
3.2, audited).

### 1.1 Imports used in proofs (each at its audited scope)

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-YARD) | `N*` monotone in `B`; `N*(L,L,2^-u) >= 10^-8 L(u+lnL)`; exponent shift `N*(B,L,2^{-(u+1)}) <= 5 N*(B,L,2^-u)` | composition3 `X5`(1)(3), `X2'(c)` | imported audited |
| (I-FE) | spectrum front end: deterministic estimator returning every exact cyclic `k_s`-mer count (`k_s=min(9,L)`) w.p. `>=1-2^-v` at `n>=14000L(v+lnL)`, in `O(nL)` work | [linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md) Thm A1 + [audit](linear-time-full-read-decoder-audit-506.md) A1-A3 PASS; restated in [full-read-dispatch-506.md](full-read-dispatch-506.md) Thm 2.1 | imported audited |
| (I-R1) | `R1` implies `k`-mer rigidity; `R1` decidable from the spectrum in `O(L)` | dispatch Thm A + [audit](full-read-dispatch-audit-506.md) Section 2 PASS with repairs | imported audited; multiplicity form re-derived in Section 3 |
| (I-ANCH) | anchor branch `(P-complete)` on `A_dag` and slice `(P-sound)` (Corollary V.1), `C0=3x10^13`, tag 11 | [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md) Thms A, V + [reaudit](full-read-bl-anchor-reaudit-506.md) PASS | imported audited (re-audited) |
| (I-SHORT) | `SHORT` tag 10 branch `(P-complete)` on `R0 u R1 u R2 u R3` at `L<400`, `c_q=2^4140`, `C0=2^4096` | [short-read-shared-verify-506.md](short-read-shared-verify-506.md) Thms 2.4-2.6 + audit PASS with repairs | imported audited |
| (I-VACAG) | `V` (tag 9) and `ACAG` (tag 7) slice `(P-complete)`/`(P-sound)` on `H_V`, `H_ACAG^bal`; slice composition Cor. 4.5, `C_BL=3x10^14` | [shared-verify-composition-506.md](shared-verify-composition-506.md) Secs. 3.1, 4.5 + audit | imported audited |
| (I-REF) | `h=L+1` witness refuting ungated tag-11 (and tag-8 Euler) full `(P-sound)`; spectrum-only gates cannot repair that gate class | [full-read-bl-anchor-soundness-506.md](full-read-bl-anchor-soundness-506.md) Secs. 3-5 + [audit](full-read-bl-anchor-soundness-audit-506.md) Sec. 5 | imported audited |
| (I-DECOMP) | `OPEN_{O(nL)} = RES u (A_dag\COVER) u (SUPERLIN\COVER)` (corrected identity; the cover is an inclusion only) | anchor Sec. 5.2 as corrected + reaudit Sec. 3 | imported audited (corrected) |

Read but not used in any proof below:
[long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
(the `x789cert` fits; its Section 5.3 lists `X10'` at `L>=400`
unchanged, consistent with Section 7 here);
[count-one-witness-profiles-506.md](count-one-witness-profiles-506.md)
(audited; its Theorem 1 is a `B>L` length certificate and Theorem 2 a
de Bruijn obstruction to the count-one witness route — neither is
needed at `B=L`, where the front end (I-FE) is used directly);
[full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) with
[full-read-bl-decoder-fix-506.md](full-read-bl-decoder-fix-506.md)
(coverage map, Theorem U/R, `(H-List)` status, used in Section 7 for
what remains; the repaired `U2` formula is imported only as context);
[full-read-bl-guard-close-506.md](full-read-bl-guard-close-506.md)
(weak-form guard assembly; context only — the weak form fixes the
candidate `g` and does not give the composite soundness of Theorem
F12, which needs the strong form).

### 1.2 Conditional import (unaudited)

| Import | Statement used | Source | Status |
|---|---|---|---|
| (I-SG) `Theorem SG` | deterministic `Psi_U(reads,g,u)`, `|g|=L`, `O(nL)` work; completeness at `|S|=L` for `n>=2^29 L(u+lnL)` w.p. `>=1-2^-u`; strong soundness for `|S|>L`: `Pr[exists g accepted]<=2^-u` at `n>=2^200 N*(B,L,2^-u)` | `full-read-bl-guard-strong-506.md` at `cdcef49d` on `origin/research/506-s50-gstrong-20261212`, independently audited at `668e40c5` on `origin/research/506-s50-gsaudit-20261212` | **OPEN** (2026-12-13): audited PASS with repairs R-1..R-6 at the time, but Lemma CV is refuted ([lean-506-guard-random-audit-506.md](lean-506-guard-random-audit-506.md)); its `(L,2L)` part is restored for `Psi_U'` by [full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md) Theorem SG-2L; `h = 2L` and `h > 2L` were open; **update 2026-12-13:** the guard half is now supplied for all `|S| > L` for `Psi_long` by [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md) (new, independently audited) together with Theorem SG-2L; used only in Theorem F12, explicitly conditional |

Nothing unaudited other than (I-SG) is used in a proof. In particular
the mechanism "slice-sound branch conjoined with a strong guard"
(guard2 Section 5, as recorded in the guard-close and strong notes) is
**re-derived** in the proof of Theorem F12 (Section 5) for tag 12,
not imported.

### 1.3 Status reconciliations (where sources disagree)

Three tensions in the sources are resolved as follows; the later
audited statement controls.

1. **Branch E full `(P-sound)`.** [full-read-dispatch-506.md](full-read-dispatch-506.md)
   Section 1.3 and its audit Section 5 call the Euler branch
   promise-certified, with `(P-sound)` "because a wrong output needs a
   wrong spectrum estimate". That argument is valid only on the slice
   `|S|=L`, where the front-end statistic is unbiased for `D(S)`. At
   `h>L` the cyclic front end has a different expectation (deletion
   mixture), and (I-REF) refutes the ungated Euler branch (tag 8) in
   full at `L=400, h=401`. The shared-verifier table already records
   Euler as "slice; full refuted". This note adopts: **slice scope
   only** for ungated `R1` branches.
2. **Tag 8 vs "no certificate".** Decoder-fix Section 5.2 lists the
   `R1` Euler row as "`h`-correct, no verified certificate", while the
   shared verifier fits it under tag 8 ("estimated spectrum has the
   unique realization `g`") with a work-guarded enumeration
   (shared-verifier audit, tag table), and Corollary 4.5 nevertheless
   schedules only `{V, ACAG}` on the slice. Resolution adopted here:
   tag 8's check as specified depends on completing a uniqueness
   enumeration inside a work guard (dispatch Proposition D costs
   `O(KL^3)` for cap `K`, which exceeds `O(nL)` when `n << L^2`), so
   its every-input acceptance on `R1` truths is guard-dependent.
   Tag 12 replaces enumeration by the `R1mult` test (decidable in
   `O(L)`, (I-R1)) plus the forced traversal of Section 3, removing
   the guard. The home class is the same `R1`; the contribution is
   the explicit guard-free interface, constants, and slice scheduling.
3. **`COVER_anchor` excludes `R1`.** Anchor Section 5.2 defines
   `COVER_{O(nL)}` from the Corollary 4.5 rows plus `NP1-home`, not
   from tag 8. The set identities of Section 6 therefore use the
   anchor definitions verbatim as sets, whatever branch was scheduled
   historically.

## 2. Definitions for this note

`H_10`, `C_506`, `N*`, Definition P and Definition V are as in
[composition3-promise-506.md](composition3-promise-506.md) Sections 1,
3.2. Fix `L >= 10` unless stated otherwise, so `k_s = 9` in (I-FE).

- **Graph `G9(D)`.** For a `9`-mer count vector `D` (nonnegative
  integers, sum `L`), vertices are `8`-mers, an edge `c` from its
  length-8 prefix to its length-8 suffix has multiplicity `D_c`. A loop
  is an edge whose prefix equals its suffix.
- **`R1mult(D)`.** For every vertex `v`, the sum of multiplicities of
  non-loop out-edges at `v` is at most `1`.
- **`H_R1(L)`.** `{S in H_10 : R1mult(G9(D(S))) holds}` (`L>=10`).
- **`A_dag(L)`, `COVER_anchor(L)`, `SUPERLIN(L)`, `RES(L)`, `NP1-home`.**
  Exactly as in [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md)
  Sections 2, 5.2: `A_dag` (some unique cyclic `9`-mer with false-match
  weight `W(a) <= 1/20`, `400 <= L <= 4^9`);
  `COVER_anchor = (H_V u H_ACAG^bal) u NP1-home`;
  `SUPERLIN = SING u C2odd u C3neq u REFL` (unique letter; count-2
  odd-cofactor; count-3 non-equilateral; reflection-mate family);
  `RES(L) = H_10 \ [COVER_anchor u SUPERLIN u A_dag]`;
  `NP1-home` is the near-periodic total-1 home class at `L>=2000`
  (a divisor period `p|L`, `p <= sqrt(L/lnL)`, with total defect
  count 1 in the selected representation; [near-periodic-final-506.md](near-periodic-final-506.md)
  Theorem C home class, imported audited at that scope).
  `H_V = ((H) cap R1 cap {L>=100}) u {L<=9}`,
  `H_ACAG^bal` is the balanced four-block class
  `A^s C^{m2} A^t G^{m4}` with all blocks `>= ceil(L/8)`, `L>=1600`
  ([full-read-blocks-506.md](full-read-blocks-506.md) Section 4.1).
- **`VC(L)`** (new, `L>=400`): `(H_V u H_ACAG^bal) u A_dag(L) u H_R1(L)`,
  the slice-verified cover of Section 6.
- **`b = ceil(log2 L)`**, **`T_R1(u,L) = 14000 L (u+2) + 9800 L b`**
  (integer; `14000*(7/10)=9800`).

Real-number facts used below (`ln 2 < 7/10`, `ln 2 > 69/100`,
`e^2 < 10`, hence `ln L > 2` for `L >= 10`) are proved by exact series
bounds in verifier block [A]; the analytic consequences
(`ln L <= (7/10) b`, `b <= 2 ln L`) are derived in Section 4.

## 3. `R1mult` rigidity and the forced Euler traversal (re-derived)

**Lemma 3.1 (loops).** *A `9`-mer `c` is a loop edge of `G9(D)` iff
`c = a^9` is constant. Hence all loop edges at a vertex `v` have the
same label, and loops exist only at constant vertices `v = a^8`.*

*Proof.* Loop means `c_0...c_7 = c_1...c_8`, so `c_i = c_{i+1}` for
`i=0..7`. The converse is immediate. (This is dispatch Lemma 3.1 at
`k=9`; re-derived here because the multiplicity form is used.) `[]`

**Theorem A12.** *Let `D` be the `9`-mer spectrum of a primitive
circular word `S` of length `L>=10` satisfying `R1mult`. Then `S` is
`9`-mer rigid: every word with spectrum `D` is a rotation of `S`.
Moreover `R1mult` is decidable from `D` in `O(L)` word operations, and
the unique realization is produced by the forced traversal of
Section 4.*

*Proof.* The support graph of `G9(D)` is strongly connected (the cyclic
word `S` is a closed walk using every edge). Each vertex has
`indeg = outdeg` (closed walk). If there is one vertex, `D` consists
only of loops at `a^8`, so `S = a^L`, contradicting primitivity;
hence at least two vertices. A vertex with no non-loop out-edge would
have only loop out-edges, trapping the walk at that vertex,
contradicting strong connectivity on `>=2` vertices. By `R1mult`
every vertex therefore has **exactly one** non-loop out-edge counting
multiplicity. Balance gives
`indeg_nl(v) = outdeg(v) - loops(v) = outdeg_nl(v) = 1` for every
vertex `v`: the non-loop edges are a permutation consisting of
vertex-disjoint directed cycles, and strong connectivity forces one
cycle through all vertices (loops never leave their vertex, so they
cannot connect distinct non-loop cycles).

Let `E` be any Euler circuit of `G9(D)`. It traverses the non-loop
cycle exactly once, visiting each vertex exactly once via a non-loop
edge. At the visit of `v` it must traverse **all** loop edges at `v`
before the unique non-loop exit (after the exit the cycle never
returns to `v`, there being exactly one non-loop in-edge). By Lemma
3.1 all those loop labels are equal (`a^9` at `v=a^8`). Hence the
cyclic edge-label sequence of `E` is forced: at each vertex in cycle
order, emit its loops (with their multiplicities from `D`) then its
non-loop edge. Every realization has the same cyclic label sequence,
hence the same rotation class. Decidability: the support has at most
`L` entries (sum `L`, each `>=1`); scanning it computes
non-loop out-multiplicities per vertex in `O(L)`. `[]`

*Remark.* The multiplicity in `R1mult` is essential: with only
"at most one distinct non-loop out-edge", parallel non-loop edges
(e.g. `A^8C` three times in the reflection mates, where the spectrum
has two realizations) would pass. Theorem A12 is the `k=9` case of
dispatch Theorem A with the multiplicity reading recorded in the
anchor-soundness audit (I-REF); the proof above is self-contained.

## 4. The tag-12 branch and verifier

### 4.1 Branch `out12`

Input: `n, L`, reads `Y_1..Y_n`, integer exponent `u >= 3`. The branch
knows neither `h` nor `B`.

1. If `L < 10` or `n < T_R1(u,L)`: abstain (emit nothing).
2. Run (I-FE) deterministically at exponent `u+1`, obtaining a rounded
   count vector `Dhat` over all `4^9` `9`-mers. If any entry is
   negative or `sum Dhat != L`: abstain.
3. Build `G9(Dhat)`; check `indeg=outdeg` at every support vertex and
   `R1mult`; else abstain.
4. Forced traversal: start at any support vertex `v0`; repeatedly, at
   the current vertex, emit all remaining loops there first, then the
   unique non-loop out-edge, until `L` edges are emitted and the walk
   returns to `v0` with no edges left; if stuck or edges remain,
   abstain. Read off `g` (first letters of the emitted edges).
5. Check `g` is primitive (prefix-function period test, `O(L)`) and
   that the cyclic `9`-mer spectrum of `g` equals `Dhat`; else abstain.
6. Emit `(g, C12)` with `C12 = (tag 12, g, c, payload)`,
   `c` the sparse length-`L` window multiset of `g` (shared core),
   `payload` the sparse support list of `Dhat`.

Work: step 1 is `O(1)` plus `O(L)` default output; steps 2-5 are
`O(nL)` by (I-FE) plus `O(L + 4^9)` for the graph, traversal and
validation (`4^9` absolute; `4^9 <= 4^9 * max(1,nL)`, absorbed in the
`O(nL)` constant for `n>=1`, and `O(L)` at `n=0` by abstention). All
arithmetic is on integers of `O(log(nL))` bits (counts `<= nL`).

### 4.2 Verifier `check_12` (one new shared-verifier tag)

`check_12(g, c, payload, Y_1..Y_n, L)` runs after shared envelope and
core checks ([shared-verify-composition-506.md](shared-verify-composition-506.md)
Section 2.2, imported audited: saturated headers first, reject unless
`n>=L`, `L<=|g|<=n+L+1`, support and field caps):

1. Caps first (before reading payload entries): reject unless
   `L>=10`, `|g|=L`, payload is a sparse list of distinct `9`-mers
   with support `<= L`, entries `>=1`, `sum = L`, every field
   `<= n+L+1`.
2. Recompute `Dhat` from the reads by the same deterministic (I-FE)
   estimator; expand the payload to a vector over `4^9` entries and
   compare exactly; reject on mismatch.
3. Check `R1mult(payload)` and `indeg=outdeg`; run the forced
   traversal; reject unless it succeeds and produces a word `g'` that
   is a rotation of `g` (Booth/KMP rotation test, `O(L)`); check `g`
   primitive and `9`-mer spectrum of `g` equals payload.

**Theorem V12.** *`check_12` is fixed, deterministic, and worst-case
`O(nL)` word-RAM on every input.*

*Proof.* Header/cap checks are `O(L)` field reads after saturated
envelope rejection (`n<L` rejects in `O(1)`). The shared core costs
`O(|g|L)=O(L^2) <= O(nL)` under `n>=L`. Step 2 is one (I-FE) run,
`O(nL)` by (I-FE), plus `O(4^9)` vector expansion. Step 3 is `O(L)`
by Theorem A12 (support `<=L`). No enumeration, no work guard: on
every input either a check fails early or the forced traversal
either completes in `O(L)` steps or stops at a failed check. `[]`

Acceptance is not soundness (Definition V): `check_12` certifies only
items 1-3. Soundness statements below are about the branch `out12`.

### 4.3 Threshold arithmetic

**Lemma T.** *For `L>=10`, `u>=3`, `b=ceil(log2 L)`:*
*(i) `ln L <= (7/10) b`; (ii) `b <= 2 ln L`; (iii)
`T_R1(u,L) >= 14000 L (u+1+ln L)`; (iv)
`T_R1(u,L) <= 28000 L (u+ln L)`.*

*Proof.* (i) `ln L = (ln 2)(log2 L) <= (7/10) b` since `log2 L <= b`
and `ln 2 < 7/10` [A]. (ii) `b <= log2 L + 1 = (ln L)/(ln 2) + 1
<= (100/69) ln L + ln L/2 <= 2 ln L`, using `ln2 > 69/100` [A] and
`1 <= (ln L)/2` from `ln L > 2` (`L >= 10 > e^2`, [A]).
(iii) `T_R1/(14000L) = u+2+(7/10)b >= u+1+lnL` by (i).
(iv) `(u+2+(7/10)b) <= u+2+(7/5)lnL <= 2(u+lnL)` since
`2 <= u + (3/5)lnL` for `u>=3` (verifier [C], linear check). `[]`

### 4.4 Theorems R12-C and R12-S

**Theorem R12-C.** *`out12` satisfies `(P-complete)` on `H_R1` with
`N_R1(B,L,u) = T_R1(u,L) <= 3x10^12 N*(B,L,2^-u)` for all `B>=L`.*

*Proof.* Let `S in H_R1(L)`, `B>=L`, `u>=3`, `n >= T_R1(u,L)`. By Lemma
T(iii), `n` meets (I-FE) at exponent `u+1`; the front-end good event
`G` (`Dhat = D(S)`) has probability `>= 1-2^{-(u+1)}`. On `G`,
`R1mult` holds (since `S in H_R1`), balance holds, the forced
traversal produces the unique realization `[S]` by Theorem A12, and
the primitivity/spectrum validations pass (`S` primitive). The branch
emits `(g,C12)` with `g` a rotation of `S`. The verifier recomputes
the same deterministic front end, hence the same `Dhat`, and all
checks pass: acceptance. Probability `>= 1-2^{-(u+1)} >= 1-2^-u`.
Scale: `N*(B,L,2^-u) >= N*(L,L,2^-u) >= 10^-8 L(u+lnL)` by (I-YARD)
monotonicity and lower bound, and Lemma T(iv) gives
`T_R1 <= 28000 L(u+lnL) <= 28000x10^8 N*(B,L,2^-u) = 2.8x10^12 N*`;
take `c_R1 = 3x10^12` (verifier [B]). Work is Section 4.1. `[]`

**Theorem R12-S (slice `(P-sound)`).** *`out12` is slice-sound with
`C0 = 3x10^12` on `B=L`.*

*Proof.* Let `B=L`, so `|S|=L` for every `S in C_506` in scope
(`L<=|S|<=B`). Fix `u>=3`, `n >= 3x10^12 N*(L,L,2^-u)`. Then
`n >= 3x10^12 x 10^-8 L(u+lnL) = 30000 L(u+lnL) >= T_R1(u,L)` by
Lemma T(iv) (verifier [B]), so the branch does not abstain for size.
If `L<10` it abstains. Otherwise consider the front-end good event
`G` at exponent `u+1` (`Pr[G^c] <= 2^{-(u+1)}`, (I-FE)). On `G`,
`Dhat = D(S)`. If `D(S)` fails `R1mult`, step 3 abstains. If it
satisfies `R1mult`, Theorem A12 says the forced traversal output is
the unique realization, a rotation of `S`, and steps 4-5 emit only
that rotation class. Hence a verified wrong output is contained in
`G^c`, of probability `<= 2^{-(u+1)} <= 2^-u`. (The default output in
step 1 carries no certificate, so it is not a verified output.) `[]`

## 5. Why the ungated branch is not fully sound, and the conditional composite

**Proposition (ungated full `(P-sound)` refuted; imported mechanism
applied).** *`out12` alone does not satisfy full `(P-sound)`.*
Indeed (I-REF) proves, for the audited witness at `L=400`
(`S` of length `401`, `S' = A^9 C^391` of length `400`): the cyclic
front-end expectation under `S` rounds to `D(S')` with high
probability at large `n`, `S'` is primitive and satisfies `R1mult`,
and `D(S')` has the unique realization `[S']`. Those are exactly the
checks in steps 2-5 of `out12` and in `check_12` (verifier block [H]
rechecks the finite spectrum/`R1mult`/`W` facts for `S'`), so `out12`
emits the wrong verified word `S'` under the length-401 truth with
probability bounded below as in (I-REF). The ungated branch is
therefore slice-sound only. Spectrum-only gates on `Dhat` cannot
repair this gate class (I-REF, Section 5.2 there); a length guard
acting on the reads is required.

**Theorem F12 (conditional full promise-certification on `H_R1`).**
*Assume (I-SG). Define `out12^SG` at exponent `u`: run `out12` at
exponent `u+1`; if it emits `(g,C12)` and `Psi_U(Y,g,u+1)` accepts,
emit `(g,C12)`, else abstain. Then `out12^SG` is promise-certified on
`H_R1` (both clauses of Definition P) with `C0 <= 2^208` and
`c <= 2^56`, in worst-case `O(nL)` work.*

*Proof (mechanism re-derived here).* Work is `O(nL)+O(nL)` by Sections
4.1 and (I-SG).

(`P-complete`) Let `S in H_R1`, `B>=L`, `n >= N` with
`N = max(T_R1(u+1,L), 2^29 L (u+1+lnL))`. The branch part succeeds
with failure `<=2^{-(u+1)}` (Theorem R12-C at `u+1`); `Psi_U`
completeness at exponent `u+1` accepts the true rotation with failure
`<=2^{-(u+1)}` by (I-SG), since `|S|=L`. Total failure
`<= 2^{-(u+1)}+2^{-(u+1)} = 2^-u`. Scale:
`(u+1+lnL) <= (4/3)(u+lnL)` for `u>=3` (verifier [B]), (I-YARD)
gives `N*(B,L,2^-u) >= 10^-8 L(u+lnL)`, and Lemma T(iv) at `u+1`
bounds the first term by `28000 L(u+1+lnL)`; the second term
dominates, so
`N <= 2^29 x (4/3) x 10^8 N*(B,L,2^-u) <= 2^56 N*` (verifier [B]).

(`P-sound`) Let `S in C_506`, `|S|<=B`, `n >= 2^208 N*(B,L,2^-u)`.
A wrong verified composite output requires `out12(u+1)` to emit a
wrong `g` accepted by `Psi_U(u+1)`.

- If `|S|=L`: this is contained in the `out12` slice-wrong event at
  exponent `u+1`. It has probability `<=2^{-(u+1)}` by the proof of
  Theorem R12-S (whose `C0` hypothesis is used there only to ensure
  `n >= T_R1(u+1,L)`) once `n >= T_R1(u+1,L)`: indeed
  `n >= 2^208 x 10^-8 L(u+lnL) >= 37334 L(u+lnL) >= T_R1(u+1,L)`
  (verifier [B]; the last step is Lemma T(iv) at `u+1` with the
  `(4/3)` shift). Note `|S|=L` is all the slice argument uses of
  `B=L`; monotonicity in `B` only enlarges `N*`.
- If `|S|>L`: this is contained in the `Psi_U` strong-soundness
  failure event at exponent `u+1`, of probability `<=2^{-(u+1)}` by
  (I-SG) once `n >= 2^200 N*(B,L,2^{-(u+1)})`. By (I-YARD) shift
  `N*(B,L,2^{-(u+1)}) <= 5 N*(B,L,2^-u)` and
  `2^208 >= 5 x 2^200` (verifier [B]), so the hypothesis on `n`
  implies it.

Union bound: `<=2^-u`. `[]`

The same proof template, with the slice constants of (I-ANCH), gives
the conditional full certification of the anchor branch recorded in
the strong note's Section 8; it is not re-claimed here beyond this
sentence. Weak-form guard notes (fixed candidate `g`) do not suffice
for the `|S|>L` bullet, which quantifies over the data-dependent `g`
emitted by the branch.

## 6. Coverage consequences at `B = L`

### 6.1 Slice composition on the enlarged verified cover

**Corollary (slice composition, `L>=400`).** *At `B=L`, the selector
running `{V (tag 9), ACAG (tag 7), ANCHOR (tag 11), out12 (tag 12)}`
under the extended shared `VERIFY_u`, at `n >= 4x10^15 N*(L,L,delta)`,
returns a rotation of `S` for every `S in VC(L)` with probability
`>= 1-delta`, in `O(nL)` work.*

*Proof.* This is Corollary 4.5 of the shared-verifier note with two
further slice branches added. Each branch is slice-`(P-complete)` on
its home class and slice-`(P-sound)` for every length-`L` truth:
`V`/`ACAG` by (I-VACAG) (`c_q, C0,q <= 2.4x10^12`);
`ANCHOR` by (I-ANCH) (integer-exponent threshold
`14000L(u+14) <= 3x10^12 N*(L,L,2^-u)` for `L>=400` since
`lnL>5`, and `C0=3x10^13`); `out12` by Theorems R12-C/R12-S
(`3x10^12`). With `k=4`, `s=3`, `u=ti+3`: the exponent shift costs
`5^{ceil((u-t)/2)} <= 25`, so designated-branch thresholds are
`<= 3x10^12 x 25 <= n` and soundness thresholds
`<= 3x10^13 x 25 = 7.5x10^14 <= 4x10^15 N* <= n` at
`n >= 4x10^15 N*(L,L,delta)` (verifier [B]; `N* >= 1` since zero reads
  cannot separate `A^{L-1}C` from `A^{L-1}G`, both in `C_506`, so the
  minimax error at `n = 0` exceeds `1/8`; also
`n >= 4x10^7 L(t+lnL) >= max(L,t)`, so the shared-selector guards are
inactive, as in shared Lemma 4.2). Error
`<= (k+1)2^-u = 5x2^{-(ti+3)} <= 2^-ti <= delta`
by the promise selector (composition3 Proposition X3', audited).
Work `O(knL)=O(nL)`. `[]`

### 6.2 Exact remainder

For `L>=400`, (I-DECOMP) gives
`OPEN_{O(nL)} = RES u (A_dag\COVER_anchor) u (SUPERLIN\COVER_anchor)`.
Removing the rows now slice-verified in `VC` yields, by element chase
(verifier [G] checks the identity on all `16^5` assignments on a
4-point universe):

```
H_10 \ VC = (RES \ H_R1)
          u ((SUPERLIN \ COVER_anchor) \ (A_dag u H_R1))
          u (NP1-home \ VC),
```

disjoint. Reading the pieces:

- **`A_dag \ COVER_anchor` is closed on the slice** (tag 11,
  (I-ANCH)); full `(P-sound)` for it is conditional on (I-SG) by the
  Section 5 template.
- **`H_R1` is closed on the slice** (tag 12, Theorems R12-C/R12-S),
  including `H_R1 cap RES`, `H_R1 cap SUPERLIN` (e.g. `A^{L-1}C`,
  which is in `SING cap R1`), and `H_R1 cap NP1-home`.
- **`SUPERLIN \ COVER_anchor` is only partially closed:** the parts
  meeting `A_dag u H_R1 u (H_V u H_ACAG^bal)` are removed; the rest
  (`SING`/`C2odd`/`C3neq`/`REFL` outside those classes) still has only
  the superlinear pair decoders of Section 7.
- **`NP1-home \ VC` remains slice-verified-open:** the folding branch
  is `h`-correct in `O(nL)` on its home class (imported audited), but
  no slice-verified `(P-complete)` certificate at that scope is on
  record (anchor table: "partial"; final-note audit: `(P-complete)`
  only for `s <= 16L-3`, `(P-sound)` outside open).

### 6.3 `RES cap H_R1` is nonempty (two-run family)

**Proposition.** *The word `S = A^700000 C^800000` (cyclic,
`L=1500000`) lies in `RES cap H_R1`. The same argument applies to any
parameters satisfying the instance inequalities displayed in the proof
(`min(x,m) >= 700000`, `x - ceil(ln(x+m)) > (x+m)/10`, `x != m`,
`sqrt((x+m)/ln(x+m)) <= min(x,m)`), each checked exactly for the
instance in verifier [E].*

*Proof.* Window types (direct counting; brute-force validated at
small parameters in verifier [D], formula checked at the instance in
[E]): cyclic `9`-mers are `A^9` (count `x-8`), `C^9` (count `m-8`),
and the 16 junction types `A^jC^{9-j}`, `C^jA^{9-j}` (`1<=j<=8`, count
1 each); `8`-mers are `A^8` (`x-7`), `C^8` (`m-7`) and 14 junction
types (count 1). Hence every vertex has exactly one non-loop
out-edge counting multiplicity (`A^8 -> A^7C`, `C^8 -> C^7A`, junction
vertices unique successors): `R1mult` holds. Primitivity: the maximal
`A`-block is a single cyclic interval of length `x` (`0<x<L`), so a
rotation preserving `S` fixes that interval, hence is trivial.

Not in `COVER_anchor`: (a) not `(H)`, since for shift `d=1`,
`W_1 >= x - k_a` (starts inside the `A`-run whose length-`k_a` window
and shift stay in the run contribute `beta^0=1` each; `[E]` uses
`k_a = ceil(lnL) <= 15`), and `x-15 > L/10` by hypothesis, so
`S notin H_V`; (b) not `H_ACAG^bal`, whose words have a `G`-block of
length `>= ceil(L/8)` while `S` has `G`-count 0; (c) not `NP1-home`:
a total-1 representation with period `q` (`q|L`, `q<=sqrt(L/lnL)`)
differs from a `q`-periodic background at one position, forcing
`D_q(S) := #{i : S_i != S_{i+q}} <= 2`, but for `2<=q<=min(x,m)`,
`D_q(S)=2q>=4` (each of the two run boundaries contributes `q`
mismatches), and for `q=1` it would force letter counts
`(L-1,1,0,0)` up to permutation, whereas `S` has counts
`(x,m,0,0)` with `x,m>1`. Not in `SUPERLIN`: no letter has multiplicity
in `{1,2,3}` (counts are `x,m,0,0`, all `>3` or `0`), excluding
`SING`/`C2odd`/`C3neq`, and the reflection-mate family has a
three-marker letter (Theorem R of the decoder note), excluded as
well. Not in `A_dag`: `L > 4^9` (since `L >= 1400000 > 262144`), so by
the anchor pigeonhole (Proposition E there) no `9`-mer is unique in
the required sense — in fact the 16 junction `9`-mers are unique but
for the least candidate, `W(a) >= (min(x,m)-8)(60^-4+60^-5) > 1/20`
(the two constant-window types contribute at distances `j` and
`9-j`; the minimum over `j` is at `j=4,5`), verified exactly in [E].

Hence `S in RES` and `S in H_R1`. For the displayed instance all
inequalities are the exact integer/`Fraction` checks of verifier [E]
(including majority-fold defect `>1` for all 41 divisors `q<=1000` of
`L`, a superset of `q<=sqrt(L/lnL)`). `[]`

## 7. What remains of `X10'`, exactly

After Sections 4-6, `X10'` (both clauses on the full `H_10`) is open
with the following exact remaining content at `L>=400`. For `L<400`
it is closed on the slice by (I-SHORT) (full promise-certification of
the `SHORT` branch there is imported audited).

1. **Slice `(P-complete)` + slice certificate on `RES \ H_R1`.**
   No `O(nL)` decoder is proved on this piece. Fastest unconditional
   general method (imported audited): exponential yardstick search
   `O(nL Q_L + 4^L Q_L L)` at sharp samples
   ([full-read-bl-decoder-506.md](full-read-bl-decoder-506.md) Section
   8(a)); conditional on the labelled conjecture `(H-List)`
   (polynomial pair-class lister): the pair+moment decoder of
   decoder-fix Section 4 at `O(nL log L + T_A + T_sep + M nL)`. The
   piece contains the equilateral count-3 and large-`g` count-2 cases
   and every pair class needing `(H-List)` (anchor Section 5.2;
   pairlist note, audited with repairs). Closing it needs an `O(nL)`
   candidate generation + separation method on non-`R1` spectra, or a
   proof that `(H-List)` holds with `M=O(1)` — neither is proved here.
2. **Slice `(P-complete)` + slice certificate on
   `(SUPERLIN \ COVER_anchor) \ (A_dag u H_R1)`.** The pair decoders
   for `SING` (unique letter, repaired Theorem U), `C2odd`/`C3neq`
   and `REFL` are `h`-correct in `O(nL log L)` (resp.
   `O(nL log L + L^9)` for `REFL`), with no verified certificate
   (anchor Section 5.1 rows; decoder-fix Section 5.2). Closing it at
   `O(nL)` needs all-lag pair estimation in `O(nL)` (the FFT front
   end is `O(nL log L)`; the converse convolution reduction is a
   labelled one-way conjecture, pairlist Theorem 6.1 as repaired —
   **not** a lower bound), or a non-lag `O(nL)` statistic for these
   classes. Spectrum+pair alone is refuted as a complete statistic
   (reflection mates at `L=15`, decoder Theorem R, imported audited).
3. **Slice certificate on `NP1-home \ VC`.** Folding is `h`-correct
   in `O(nL)` on the total-1 home class (imported audited), but the
   verified `(P-complete)` form is open there (`(P-complete)` holds
   only under the audited restriction `s <= 16L-3` in the final note;
   `(P-sound)` outside the home class open). Closing it needs a
   tag whose recomputation certifies the folding output on the slice.
4. **Full `(P-sound)` (`B>L`) for every new slice branch.** Once a
   slice branch exists, Theorem F12's proof template conjoins it
   with `Psi_U` and gives full `(P-sound)` **conditionally on (I-SG)
   passing audit**, with `C0`/`c` obtained from the slice constants
   by the `u+1` shift (factor `5` via (I-YARD)) and the guard
   constants `(2^29, 2^200)`. Until (I-SG) is audited, every
   composite statement in this note is conditional, and ungated
   spectrum branches are refuted in full by (I-REF) — no ungated
   `B=L` branch may be scheduled at `B>L`.

In particular `X10'` reduces, beyond the pieces closed here, to:
an `O(nL)` slice decoder with certificate on the three displayed
pieces of Section 6.2, plus audit of (I-SG) (or an independent strong
guard). No general lower bound is known or claimed; the blockers in
items 1-2 are labelled conjectures / query-model obstructions /
open listing problems (decoder note Section 7), not impossibility
proofs.

## 8. Limitations and failed approaches

- **Ungated spectrum branches at `B>L`.** Anchor (tag 11), Euler
  (tag 8) and the present tag 12 all share the cyclic-front-end
  mechanism refuted by (I-REF). Spectrum-only gates on `Dhat` cannot
  repair that gate class (imported audited impossibility for that
  class only). This note claims slice-soundness only for `out12`.
- **Fixed-width spectrum alone.** No fixed-width `k`-mer spectrum
  determines every primitive truth (bldecode3 Theorem B, imported
  audited); `R1mult` is a sufficient rigidity certificate, not a
  characterization (rigid non-`R1` words exist, dispatch Section 3.3).
  The present branch abstains outside `R1mult`.
- **Longer anchors.** Fixed `k>9` anchors would extend the `A_dag`
  length cap only to `4^k` (anchor Proposition E: empty past `4^9`
  at `k=9`); `k` growing with `L` breaks the absolute-constant
  front-end threshold. Not pursued here; `H_R1` instead covers
  arbitrarily large `L` on a different structural class.
- **All-lag `O(nL)` estimation.** No construction is claimed; the
  convolution statement remains a labelled one-way conjecture.
- **Unaudited conditional.** Theorem F12 is exactly as strong as
  (I-SG). This note is itself unaudited; an audit should prioritize:
  the multiplicity reading of `R1mult` against dispatch Theorem A,
  the threshold Lemma T(iv) algebra, the tag-12 work bound on
  payload-oversized inputs, and the Section 6.3 instance checks.
- Exactly `eps=1/20`. No Lean, no manuscript change, no milestone
  completion, no general lower bound.

## 9. Finite verifier

`python3 docs/research/verify_506_x10_decoder.py` (standard library
only; exact integer/`Fraction` arithmetic; no randomness; no floating
point in any decision; runs in a few seconds). It checks: [A] the
`ln2` bracket `(69/100, 7/10)` by the `atanh(1/3)` series with
geometric tail, `e<68/25`, `e>27/10`, `e^2<10`, `e^15>1500000`;
[B] branch/composite/slice-selector constants
(`28000x10^8<=3x10^12`, `2^208>=5x3x10^12`, `(4/3)2^29x10^8<=2^56`,
`125x3x10^13<=4x10^15`, exponent-shift lines); [C] the linear
threshold inequalities of Lemma T and the `b=ceil(log2 L)` grid;
[D] the two-run window-type formulas against brute force at small
parameters; [E] the `RES cap H_R1` instance `A^700000 C^800000`
(type counts, `R1mult`, all 16 unique-anchor weights `W>1/20` exact,
`not (H)`, `not H_ACAG^bal`, fold defects for all 41 divisors
`q<=1000`); [F] forced-Euler reconstruction and unique-realization
census for all binary primitive words at `L=10,11,12`; [G] the two
set identities of Section 6.2 on all `16^5` assignments on a 4-point
universe; [H] the witness `S'=A^9C^391` spectrum/`R1mult`/`W` facts;
[I] envelope arithmetic grid. Recorded output 2026-12-12:

```
[ok] [A] ln2 > 69/100 by atanh(1/3) partial sum (exact)
[ok] [A] ln2 < 7/10 by partial sum + geometric tail (exact)
[ok] [A] ln2 > 2/3 (used for b <= 2 ln L)
[ok] [A] ln2 bracket width < 1e-12 (exact)
[ok] [A] e > 27/10 by partial sum (exact)
[ok] [A] e < 68/25 = 2.72 by partial sum + tail (exact)
[ok] [A] e^2 < (68/25)^2 < 10, so ln 10 > 2 (exact)
[ok] [A] e^15 > (27/10)^15 > 1500000, so ln(1500000) < 15 (exact)
[ok] [B] c_R1: 28000*10^8 = 2.8e12 <= 3e12 (exact)
[ok] [B] C0_slice: 3e12 * 1e-8 = 30000 >= 28000 (exact integers)
[ok] [B] composite: 2^208 >= 5 * C0_slice (exact), so exponent shift 5 is paid
[ok] [B] 25*2^200 <= 2^205 (exact)
[ok] [B] 5*2^205 <= 2^208 (exact)
[ok] [B] 125*2^200 <= 2^208 (exact)
[ok] [B] guard completeness constant: 2^29*10^8 <= 2^56 (exact)
[ok] [B] guard completeness with (4/3) shift: (4/3)*2^29*10^8 <= 2^56 (exact)
[ok] [B] composite slice threshold: 2^208*10^-8 >= 37334 (exact)
[ok] [B] 2^208 >= 5*2^200 exponent-shift absorption (exact)
[ok] [B] slice selector: 125*3e13 <= 4e15 (exact)
[ok] [B] slice selector gate term 4*1e5*1e8 <= 4e15 (exact)
[ok] [B] 3(u+1+lnL) <= 4(u+lnL) for u>=3, lnL>=0 (linear, exact)
[ok] [C] u+2+(7/10)b <= 2(u+lnL) given b<=2lnL, u>=3, lnL>=2 (linear, exact)
[ok] [C] b=ceil(log2 L) grid sanity L=2..4999 (exact integers)
[ok] [D] 9-mer type formula for A^20C^23 matches brute force (exact)
[ok] [D] 8-mer type formula for A^20C^23 matches brute force (exact)
[ok] [D] 9-mer type formula for A^9C^12 matches brute force (exact)
[ok] [D] 8-mer type formula for A^9C^12 matches brute force (exact)
[ok] [D] 9-mer type formula for A^11C^14 matches brute force (exact)
[ok] [D] 8-mer type formula for A^11C^14 matches brute force (exact)
[ok] [E] instance: 9-mer type counts sum to L=1500000 (exact)
[ok] [E] instance: 8-mer type counts sum to L (exact)
[ok] [E] instance: 9-mer prefixes are exactly the 8-mer support (exact)
[ok] [E] instance: R1mult holds, non-loop out-multiplicity <=1 at all 16 vertices (exact)
[ok] [E] instance: letter counts (700000,800000,0,0), none in {1,2,3} (exact)
[ok] [E] instance: L=1500000 > 4^9=262144, so A_dag empty by pigeonhole (exact)
[ok] [E] instance: exactly the 16 junction 9-mers are unique (exact)
[ok] [E] instance: W(a) > 1/20 for all 16 unique junction anchors (exact Fractions)
[ok] [E] instance: (min-run-8)(60^-4+60^-5) > 1/20 (exact)
[ok] [E] threshold: min run 637386 already gives the W lower bound > 1/20 (exact)
[ok] [E] instance: x-15 > L/10, so W_1 > L/10 and (H) fails (exact ints)
[ok] [E] instance: G-count 0 < ceil(L/8), so not in H_ACAG^bal (exact)
[ok] [E] instance: 1000^2 > L/2 > L/lnL superset bound (exact)
[ok] [E] instance: majority-fold defect > 1 for all 41 divisors q of L with q<=1000 (exact)
[ok] [E] instance: run lengths distinct and interior, so the word is primitive (exact)
[ok] [F] binary L=10: forced Euler reconstructs every R1mult word (exact)
[ok] [F] binary L=10: R1mult spectra have a unique rotation class (exact census)
[ok] [F] binary L=11: forced Euler reconstructs every R1mult word (exact)
[ok] [F] binary L=11: R1mult spectra have a unique rotation class (exact census)
[ok] [F] binary L=12: forced Euler reconstructs every R1mult word (exact)
[ok] [F] binary L=12: R1mult spectra have a unique rotation class (exact census)
[ok] [G] set identities hold on all 16^5 assignments on a 4-point universe (exact)
[ok] [H] witness S': A^9 occurs exactly once (exact)
[ok] [H] witness S': R1mult holds (exact)
[ok] [H] witness S': W(A^9) <= 1/20 (exact)
        W(A^9) for S' = 341616813559703/10077696000000000 (~0.0339)
[ok] [I] envelope grid: L^2 <= nL at L=n=2 (exact)
[ok] [I] envelope grid: L^2 <= nL at L=n=3 (exact)
[ok] [I] envelope grid: L^2 <= nL at L=n=10 (exact)
[ok] [I] envelope grid: L^2 <= nL at L=n=400 (exact)
[ok] [I] envelope grid: L^2 <= nL at L=n=262144 (exact)
[ok] [I] envelope: absolute 4^9 <= 4^9 * nL for nL>=2 (exact)
OK: all x10-decoder checks passed (60 blocks)
```

The computations are evidence for the finite instances and exact
constant identities in the listed ranges; the all-parameter
statements are the propositions in Sections 3-6, built from the
imported audited theorems listed in Section 1.1 and, for Theorem
F12 only, the conditional import (I-SG).

## Ledger

- **Question.** The decoder half of the `X10'` branch (`h=L`, genome
  exactly one read long; #506 milestone 2, exactly
  `eps=1/20`, estimator blind to `h` and `B`, time `O(nL)`,
  `N_A <= C N*` uniformly): given the claimed strong length guard
  (unaudited `Theorem SG` for `Psi_U`, which would reduce `X10'` to
  `(P-complete)` on the full `H_10` plus a slice-sound certificate at
  `B=L`), prove `(P-complete)` for `X10'` on all of `H_10` with an
  `O(nL)` length-blind decoder at `c_10 N*` together with the
  slice-sound certificate (Goal A); or close one or more of
  `RES`, `A_dag \ COVER`, `SUPERLIN \ COVER` exactly, with constants,
  stating precisely what remains (Goal B); or give an exact
  obstruction (Goal C)?
- **Result.** **Goal B, partially.** Goal A is not proved. Proved
  here (modulo audited imports): a guard-free tag-12 `R1mult` Euler
  branch, `(P-complete)` on `H_R1` at `c_R1=3x10^12` and slice
  `(P-sound)` at `C0=3x10^12`, `O(nL)` on every input, closing
  `H_R1` (hence `R1 cap RES`, `R1 cap SUPERLIN`, `R1 cap NP1-home`)
  on the slice; `RES cap H_R1` is nonempty (explicit instance at
  `L=1500000`). `A_dag \ COVER` was already slice-closed by the
  re-audited anchor branch (imported, not reproved). Conditional on
  the independently audited strong guard (I-SG; PASS with repairs
  R-1..R-6, `Theorem SG` unchanged), the composite `out12 /\ Psi_U`
  is fully promise-certified on `H_R1` at `C0<=2^208`, `c<=2^56`
  (Theorem F12, mechanism re-derived). Remaining exactly:
  `(RES \ H_R1)`, `(SUPERLIN\COVER_anchor) \ (A_dag u H_R1)`, and
  `NP1-home \ VC` on the slice (Section 6.2/7), plus audit of (I-SG)
  for any full-`B` use. Ungated tag 12 full `(P-sound)` is refuted by
  the imported `h=L+1` witness. No milestone completion, no general
  lower bound.
- **Epistemic class.** Analytical research note. Theorems A12,
  R12-C, R12-S, V12, F12 (conditional), the slice-composition
  corollary and the Section 6.3 proposition are proofs here from the
  labelled audited imports of Section 1.1; Theorem F12 additionally
  assumes (I-SG) (independently audited with repairs R-1..R-6;
  `Theorem SG` unchanged) in the same sentence. Finite checks are
  exact computations, evidence only. No Lean result.
- **Assumptions.** The #506 scope lock; exactly `eps=1/20`;
  single-strand oriented uniform-start common-length reads;
  `N*` as in composition3; Definition P/V; imported audited
  statements at their corrected scopes (Section 1.3 reconciliations);
  (I-SG) only where labelled conditional.
- **Evidence.** Proofs in Sections 3-6; verifier output in Section 9
  (`ln2`/`e` brackets, constants, two-run instance, binary forced-Euler
  census `L=10..12`, set identities, witness facts); source notes and
  audits in Section 1 at their stated commits.
- **Failed approaches.** Scheduling ungated spectrum branches at
  `B>L` (refuted by the `h=L+1` dominant-run witness, (I-REF));
  spectrum-only gates on `Dhat` (impossibility for that gate class,
  imported); work-guarded uniqueness enumeration as an every-input
  `O(nL)` verifier (guard-dependent acceptance; replaced by the
  `R1mult` forced traversal); treating tag 8's recorded slice row or
  dispatch Section 1.3 as full `(P-sound)` (superseded, Section 1.3);
  fixed-width spectrum decoding for all truths (Theorem B obstruction,
  imported). No counterexample to (I-SG) is claimed or found here.
- **Recommended next packet.** (i) Independent audit of this note
  and of `Theorem SG` (the two conditionals composing to full
  `X10'` on `H_R1`); if both pass, update the `COVER`/`RES` status
  lines in the anchor, shared-verifier and composition notes to the
  Section 6.2 identity. (ii) Slice certificates for
  `NP1-home \ VC` (folding recomputation tag) — smallest remaining
  piece. (iii) `O(nL)` all-lag estimation or a non-lag statistic for
  `SUPERLIN \ COVER`, attacking blocker 1 of the decoder note.
  (iv) Candidate generation on `RES \ H_R1` beyond `R1`: bounded
  enumeration with an `O(nL)` budget, or `(H-List)` progress.
- **Branch and commit.** Branch
  `research/506-s50-x10dec-20261212`, based on
  `origin/optimal-noisy` at `54056275`; this note and
  `verify_506_x10_decoder.py` are the only files added by the packet
  (see the branch history; signed commits, no merge into `main`, no
  GitHub post).
