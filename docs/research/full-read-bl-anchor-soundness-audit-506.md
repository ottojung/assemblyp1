# Independent audit of the anchor-branch soundness refutation (#506 milestone 2, X10' class, L >= 400)

Status: **independent audit, not the author's note.** Session 49, 2026-12-12,
branch `research/506-s49-anchsaudit-20261212`, based on `origin/optimal-noisy`
at `55a9e051` (the newest tip fetched at start; the audited branch is based on
the earlier tip `208f4e8`, an ancestor). Audited packet:
`docs/research/full-read-bl-anchor-soundness-506.md` and
`docs/research/verify_506_full_read_bl_anchor_soundness.py` at `18dcb10f` of
`origin/research/506-s49-anchsound-20261212`, read out of the object store;
the audited branch is not edited. Exactly `epsilon = 1/20` symmetric
substitution; no other noise rate is considered. No Lean, no manuscript or
slide change, no merge, no GitHub post. This audit does not complete
milestone 2, does not discharge `X10'`, and claims no general lower bound.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `eps = 1/20` symmetric substitution; primitive
circular singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Context read on `origin/optimal-noisy` at its accepted statements (the list of
the audited note, plus the newest tip): [full-read-bl-anchor-506.md](full-read-bl-anchor-506.md)
with [full-read-bl-anchor-audit-506.md](full-read-bl-anchor-audit-506.md) and
[full-read-bl-anchor-reaudit-506.md](full-read-bl-anchor-reaudit-506.md);
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md);
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md);
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
with [linear-time-full-read-decoder-audit-506.md](linear-time-full-read-decoder-audit-506.md)
(the cyclic `9`-mer front end, Theorem A1);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(the general `(GUARD)`, and Theorem 5 for the Euler branch);
[x9-word-soundness-506.md](x9-word-soundness-506.md) with
[x9-word-soundness-audit-506.md](x9-word-soundness-audit-506.md) and
[long-read-soundness-506.md](long-read-soundness-506.md) with
[long-read-soundness-audit-506.md](long-read-soundness-audit-506.md) (the
`h > L` word-level defeats of other `B = L` branches);
[full-read-blocks-506.md](full-read-blocks-506.md) with
[full-read-blocks-audit-506.md](full-read-blocks-audit-506.md) and
[alignment-promise-check-506.md](alignment-promise-check-506.md) with
[alignment-promise-check-audit-506.md](alignment-promise-check-audit-506.md)
(the other `B = L` branches sharing the cyclic spectrum front end);
[full-read-dispatch-506.md](full-read-dispatch-506.md) with
[full-read-dispatch-audit-506.md](full-read-dispatch-audit-506.md) (the
`EULER` branch).

Companion finite verifier:
[`verify_506_anchor_soundness_audit.py`](verify_506_anchor_soundness_audit.py)
(standard library only; exact `Fraction`/integer arithmetic; no Monte Carlo;
no floating point in any decision; it does not import the audited verifier).
Recorded output is in Section 7.

Labels: **proved** (argument here or in the source as noted), **imported**
(proved in an audited note named), **verified finite** (exact bounded
computation, evidence only), **finding** (an audit observation, blocking or
non-blocking), **open**, **conjecture** (labelled, unproved).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Witness `S = A^9 C^392` in `C_506`, mixture identity, rounding margin `383/802` | **PASS** (independent re-derivation and exact check) |
| 2 | Anchor admission, tag-11 payload/plurality, wrong-emission probability, concentration and unions, `N*` comparator | **PASS** with findings N1-N3 (all non-blocking) |
| 3 | What it defeats and does not defeat; composition unchanged | **PASS** for the mathematical scope; finding N4 on the scheduling sentence |
| 4 | Failed gates; conditional repair under `(GUARD)` | **PASS** with findings N5-N6 (non-blocking) |
| 5 | Wider risk: other `B = L` branches with a cyclic front end | **PARTIAL, the important item**: the anchor is refuted; the Euler branch is refuted by the *same* witness; alignment is exposed but not proved; blocks, pair-list and near-periodic are not affected by this witness (details in Section 5) |
| 6 | Audited verifier runs and is exact; merge safety | **PASS** (34 `[ok]` in 0.4 s; my independent verifier 55 `[ok]`; clean merge into the newest tip; zero merge commits) |

No blocking error was found in the audited note. Findings N1-N6 are listed in
Section 8.

## 1. The witness and `C_506` membership (item 1)

Fix `L = 400`, `S = A^9 C^{392}` (`h = 401 = L+1`) and
`S' = A^9 C^{391}` (`|S'| = 400 = L`).

**Primitivity and the singleton fibre.** Both words are primitive (one
`A`-run and one `C`-run; the `A`-set is one interval of length `9`). The
note's argument for the singleton own-length `L`-spectrum fibre is correct
and I re-derived it independently: for `S` the `h = 401` vertices of the
order-`(L-1)` de Bruijn graph are the `401` cyclic `399`-mers, all distinct;
each is a tail once and a head once, so the graph is a disjoint union of
directed cycles, and the edges of `S` form one closed walk through all of
them, hence one cycle with a unique Euler circuit up to rotation. The same
holds for `S'` at `h = L = 400`. My verifier rechecks the distinctness and,
independently of the note's verifier, follows the unique successor map from
one vertex for `h` steps and confirms a single cycle visiting all `h`
vertices for both words (**proved** plus **verified finite**). As an
independent small-instance check, exhaustive enumeration of every word of
the same length (`4^10` for `S` at `L = 9`, `4^9` for `S'` at `L = 9`)
finds exactly one rotation class with the same cyclic `L`-spectrum in each
case (**verified finite**, evidence only).

**The mixture.** Enumerating all `401` deletions of one position from `S`
gives exactly two clean read types: `A^8 C^{392}` with multiplicity `9` and
`A^9 C^{391} = S'` with multiplicity `392` (my verifier recomputes the
cyclic `9`-spectra from scratch). Hence

```
E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^{L-8}))/(L+1),
```

checked exactly, and `E[Dhat]` sums to `L`. The nonzero coordinates are
`A^9: 392/401`, `A^j C^{9-j}: 1` and `C^j A^{9-j}: 1` (`j = 1..8`), and
`C^9: L-17+9/(L+1) = 153592/401`; the support is exactly those `18` types.
The nearest-integer rounding is exactly `D(S')`, and the minimum distance of
any coordinate from a half-integer is exactly `383/802` (**proved**,
**verified finite**). Item 1 is confirmed.

## 2. Admission, tag 11, plurality, concentration and `N*` (item 2)

**Anchor admission.** In `D(S')`, `A^9` has cyclic count `1`, and
`W(A^9) = 2 sum_{j=1..8} 60^{-j} + (L-17) 60^{-9} = 0.0338983051 <= 1/20`.
`A^9` is the global lexicographic minimum of `Sigma^9`, so it is the least
admitted unique `9`-mer trivially; the note's check is correct but the
ordering argument is even simpler than stated (**proved**).

**Tag 11.** `400 <= L = 400 <= 4^9`; `D(S')` is the cyclic `9`-mer spectrum
of `g = S'`; the shared `L`-window multiset `c` of `g` is sparse with
support `L`; `A^9` occurs once in `g` (the `C`-run has length `391 >= 9`);
the envelope `|g| = 400 <= n+L+1` holds. On the two good events below the
deterministic recompute from `(A^9, reads)` returns `S'` and all margins
exceed `n gap/2`, so `check_ANCHOR` accepts `(S', D(S'))`
(**proved** on the good events, **imported** verifier definition).

**Plurality.** Given `Dhat = D(S')`, every aligned read is `S'` rotated to
the anchor, so positions `9..399` are noisy `C`'s. With
`f = 392/401`, `pT = (19/20)^9`, `W_0 = W(A^9)`,

```
E[Z] >= f pT (14/15) - 2 W_0 = 0.5072339402,
gap/2 = 0.2409166667,  E[Z] - gap/2 >= 1/4,
```

and `Z in {-1,0,1}` gives Hoeffding `exp(-n (1/4)^2/2)` at `n >= 10^14`,
which is far below `2^-40` after the union over at most `3L <= 2^11` pairs
(`3L e^-100 < 2^11 2^-100 = 2^-89`). The margin bound uses the same
inequality with the weaker displayed exponent `n gap^2/8`; both are valid.
**Proved**, with the findings below.

**Rounding concentration.** `Dhat_c = L (1/n) sum_r T_r` with
`|T_r| <= alpha^9`, `alpha = 59/56`, so `Var(Dhat_c) <= L^2 alpha^18/n`;
Chebyshev at deviation `383/802` and a union over `4^9` types gives
`4^9 L^2 alpha^18/(n (383/802)^2) = 4.705e-3 < 1/32` at `n = 10^14`
(**proved**, **verified finite**). The note's `4.71 x 10^11/n` display and
its `n >= 1.51 x 10^13` threshold are correct.

**Total.** `1 - 1/32 - 2^-40 > 7/8 > 2^-3` (**proved**).

**Comparator `N*`.** The witness has `|S| = 401`, so the minimal admissible
ceiling is `B = 401`, and `(P-sound)` is strongest there because
`N*(B,L,delta)` is nondecreasing in `B` (`X5(1)`, imported). The packet uses
`N*(401,400,1/8)` with `u = 3`, i.e. `2^-u = 1/8`, exactly. `n =
max(ceil(C_0 N*), 10^14)` satisfies both the branch threshold
`14000 L(u+14) = 9.52 x 10^7` and the front-end threshold at exponent
`u+1 = 4` (`1.008 x 10^8`), and `n >= C_0 N*` for every finite `C_0`. The
comparator is right.

Findings (non-blocking):

- **N1 (exactness of the false-match average).** The note writes that the
  average per-read false-match weight is `W_0`. Exactly it is
  `W_0 + 9/(401 * 60^9) = W_0 + 2.23 x 10^-18`, because the `9`
  `A`-deletions have spectrum `A^8 C^{392}` with `W = W_0 + 60^-9`. The
  inequality `E[Z] - gap/2 >= 1/4` is unaffected. (My verifier checks this
  exact excess.)
- **N2 (zero-match convention).** Step 4 of the branch does not say what
  happens to a read with no exact anchor match. The lower half of the vote
  bound does not need it, but the upper half
  (`P[aligned, ell at j] <= f pT/60 + W_0`) does: a no-match read must be
  discarded, not aligned at an arbitrary offset. The natural implementation
  (discard unless there is at least one match and all matches are
  congruent) repairs this; it should be stated.
- **N3.** No other concentration or union-bound error was found; the
  Chebyshev, Hoeffding and final union are all conservative.

## 3. Scope: what is and is not defeated (item 3)

**Defeated.** Exactly the `(P-sound)` clause of Definition P for the tag-11
anchor branch `out_10` (the `|S| > L` part), for every finite `C_0`, at
`u = 3`. This is **proved** by the audited note and confirmed here.

**Not defeated.** `(P-complete)` on `A_dag` at `h = L` (the witness is
`h = 401`); Corollary V.1 (the slice `B = L`; the witness needs `B = 401`);
the `O(nL)` work bound (the branch still runs in `O(nL)` on the witness);
linear time; any lower bound (none is claimed). All correct.

**Composition.** The composition of
[composition3-promise-506.md](composition3-promise-506.md) is conditional on
`X6'`-`X10'` on the full home classes with `(P-sound)`. The anchor's
`(P-sound)` was already **open** (the anchor note says so), so the
composition's status does not change: no constant, home class or theorem
changes. Correct.

Finding **N4**: the sentence "the anchor branch was already assessed as
slice-only and not scheduled for `B > L`" is imprecise. The `FULLREAD` gate
`n >= G_= L (ti+b)` has no `B` in it, so if the anchor is a `FULLREAD`
sub-branch (the family is not enumerated in the source) it is *run* whenever
the gate holds, including at `B > L`; what is true is that it is not the
*designated covering* branch for `B > L`. The refutation is then a concrete
instance of the silent-mis-decode mechanism of Remark 3.3'' of
[composition3-promise-506.md](composition3-promise-506.md), and the right
statement is: the composition is unchanged because `X10'` was already open
for every branch, and the anchor can no longer be the branch that discharges
it. This strengthens the case against `X10'` without changing a theorem.

## 4. The failed gates and the conditional repair (item 4)

**Spectrum-only gates.** Correct: on the witness `Dhat = D(S')` is literally
the spectrum of a primitive length-`L` word, so every spectrum-only predicate
that accepts the true length-`L` candidate accepts the witness. This is an
impossibility for that gate class only, as the note says (**proved**).

**Aligned-read-count gate.** The exact means overlap:

```
pT - W0 = 0.5963511...  <  f pT + W0 = 0.6500024...,
W0 = 0.0338983... > pT(1-f)/2 = 0.0070726...
```

(**proved**, **verified finite**). Finding **N5**: the note prints the upper
numeral as `0.65001`; the exact value is `0.6500024...`. Finding **N6**: the
inference "no threshold can both accept the true candidate with high
probability and reject the witness" needs concentration of `A` around these
means (Hoeffding at `n = 10^14` supplies it), which is not written. The
overlap alone is an obstruction, not a proof; with concentration the
conclusion is true.

**Conditional repair.** Correctly labelled conditional, not claimed:
`(GUARD)` is **open** in [full-read-length-guard-506.md](full-read-length-guard-506.md)
Section 6.1. The constants `C_0 = 5 max(3 x 10^13, C_0^g)` and
`c_10 = max(3 x 10^13, C_G 10^8)` follow the length-guard note's Section 5
bookkeeping: the factor `5` is the `u -> u+1` shift via `X2'(c)`
(`5^{ceil(1/2)} = 5`), `3 x 10^13` is the anchor's slice constant
(Corollary V.1), and `C_G 10^8` converts the guard's `C_G L(u+ln L)` reads
using `N* >= 10^-8 L(u+ln L)` (`X5(3)`). I did not re-derive the constants
beyond this; they are consistent with the audited length-guard statement.
As stated, it is a conditional statement, not a construction.

## 5. Wider risk: the same mechanism on other `B = L` branches (item 5)

The mechanism is not anchor-specific. It needs three ingredients:

1. a **cyclic window front end** run on length-`L` reads of an `h = L+1`
   truth: the expected spectrum is a deletion average, not the truth's
   spectrum;
2. a **dominant run**: for `S = A^9 C^392` the `392` identical `C`-deletions
   make one deletion class weigh `392/401`, so the average spectrum rounds
   to the spectrum of a length-`L` word;
3. a **spectral self-check tag** that accepts `g` from the recovered
   spectrum alone (the tag-11 core `D = spectrum(g)`; the tag-8 check
   "unique realization `g`"; the tag-9 check "spectrum match plus `R1`").

Any `B = L` branch with all three is exposed. The `B = L` branches on record
that use the cyclic `9`-mer spectrum front end are: the anchor (`11`), the
dispatch Euler branch (`8`), the alignment branch (`9`), the blocks ACAG
branch (`7`), and the `k`-mer decoder of
[linear-time-full-read-decoder-506.md](linear-time-full-read-decoder-506.md)
itself (no tag). The `FULLREAD` family is not enumerated in the composition,
so "scheduled" can only be assessed per named branch; tags `7`-`9` and `11`
are the natural sub-branches.

| `B = L` branch | Same mechanism? | Verdict |
|---|---|---|
| Anchor `out_10` (tag 11) | yes | **REFUTED** by `S` (the audited note; confirmed here). |
| Dispatch Euler `E` (tag 8) | yes | **REFUTED by the same witness.** `Dhat = D(S')` w.h.p.; `S'` is `R1` (my verifier checks every `G_9` vertex has at most one non-loop out-edge, with multiplicity) and `S` itself is `R1`; by dispatch Theorem A the unique realization of `D(S')` is `[S']`, so the tag-8 check accepts `g = S'` at `h = 401`. Independently, [full-read-length-guard-506.md](full-read-length-guard-506.md) Theorem 5 already refutes this branch at `h = 2L` with another witness. |
| Alignment `V` (tag 9) | partly | **NOT ESTABLISHED.** The tag check (spectrum match plus `R1`) would accept `(S', D(S'))`, but whether the alignment decoder emits `S'` on `S` is not analysed; `(H)` fails on `S`, and the alignment note proves `(P-sound)` only on the `h = L` slice. No witness is claimed. |
| Blocks ACAG (tag 7) | front end yes, mechanism no | **NOT AFFECTED by this witness.** Its parse needs a `G`-run: `m_4 = D(G^9)+8 = 8 < ceil(L/8) = 50`, and `S_A+m_2+m_4 = 416 != 400`, so it abstains. Full `(P-sound)` stays **open** with no counterexample, as its own note says. A dominant-run witness cannot easily satisfy the balanced four-block parse. |
| `k`-mer decoder (bldecode3, no tag) | yes at word level | **WORD-LEVEL AFFECTED, no `(P-sound)` violation.** The Eulerian realization of `D(S')` is `[S']`, so the decoder outputs the wrong class on `S`; but it emits no `VERIFY_u` certificate, so Definition P's `(P-sound)` clause is vacuous for it. If it were wrapped in a spectrum self-check it would be refuted by `S`. |
| Near-periodic (tag 6), pair-list rows | no (folding / pair-count front ends) | **NOT THE SAME MECHANISM.** Their full `(P-sound)` is already open and is untouched by this witness; the analogous `h = L+1` pair-count mixture is not analysed here. |

This is the most consequential part of the audit: the `h = L+1` mixture
defeat is a property of the cyclic-spectrum front end plus a dominant run,
not of the anchor decoder alone. At least two named `B = L` branches (anchor
and Euler) are refuted by the single truth `S`, and a third (alignment) is
exposed. The `FULLREAD` family should be enumerated and each sub-branch's
`(P-sound)` at `h = L+1` checked before the family is scheduled.

## 6. Verifier runs and exactness (item 6)

The audited branch changes exactly two files relative to its merge base
`208f4e8`: the note and the verifier (`560 + 231` lines). Both were read in
full. The audited verifier `verify_506_full_read_bl_anchor_soundness.py`
runs in `0.4 s` and prints `34 [ok]`, no `[FAIL]`, ending
`OK: all full-read B=L anchor soundness checks passed`. It uses only exact
integers/`Fraction`s in decisions.

My independent verifier [`verify_506_anchor_soundness_audit.py`](verify_506_anchor_soundness_audit.py)
does not import it and reimplements every check (channel inverse, witness and
single-cycle membership, exhaustive small-`L` fibres, the full deletion
mixture, rounding margins, tag-11 static conditions, the exact false-match
average, the vote/margin exponent, Chebyshev, thresholds, the aligned-count
intervals, the final probability, and the printed numerals). It prints
`55 [ok]`, no `[FAIL]`, in about `19 s` (the exhaustive `L = 9` enumeration
of `4^10` words dominates). All key numerals reproduce:
`pT = 0.6302494097`, `W0 = 0.0338983051`, `f = 0.9775561097`,
`E[Z] >= 0.5072339402`, `gap/2 = 0.2409166667`, Chebyshev union
`4.705e-3 < 1/32`.

**Merge safety.** The audited branch is one commit (`18dcb10f`, signed,
`%G? = U`) whose parent `208f4e8` is an ancestor of the newest tip
`55a9e051` at audit time. `git merge-tree --write-tree 55a9e051 18dcb10f`
exits `0` with tree `f6c6666`; the audited note and verifier are
byte-identical in the merged tree, and the merge adds only the newer X9
branch-repair files from the tip. `git rev-list --merges` is `0` both for
`208f4e8..18dcb10f` and for `origin/optimal-noisy..18dcb10f`. A clean merge
into the newest tip is confirmed. (The tip moved from `208f4e8` to
`55a9e051` during the audit; the check was repeated at `55a9e051`.)

## 7. Recorded output of the audit verifier

Recorded output of `python3 docs/research/verify_506_anchor_soundness_audit.py`:

```
[ok] row sums K = 1
[ok] K * Mtilde = 56 I (exact inverse identity)
[ok] pT = (19/20)^9 >= 63/100
[ok] gap = 1097/2000 - 1/15 = 2891/6000
[ok] alpha^18 < 3
[ok] |S| = 401 = L+1 and |S'| = 400 = L
[ok] S and S' primitive
[ok] S: all (L-1)-mers distinct
[ok] S': all (L-1)-mers distinct
[ok] S: order-(L-1) de Bruijn graph is a single directed cycle
[ok] S': order-(L-1) de Bruijn graph is a single directed cycle
[ok] S': L-window multiset is exactly its L distinct rotations
[ok] brute force L=9: S' has a singleton L0-spectrum fibre
[ok] brute force L=9: S has a singleton L0-spectrum fibre
[ok] exactly two clean read types, with multiplicities 9 and 392
[ok] E[Dhat] = ((L-8) D(S') + 9 D(A^8 C^(L-8)))/(L+1) exactly
[ok] E[Dhat] sums to L
[ok] E[Dhat] at A^9 = 392/401 = (L-8)/(L+1)
[ok] E[Dhat] at C^9 = L-17 + 9/(L+1) = 153592/401
[ok] E[Dhat] at A^j C^(9-j) = E[Dhat] at C^j A^(9-j) = 1 for j = 1..8
[ok] support of E[Dhat] is exactly those 18 types
[ok] nearest-integer rounding of E[Dhat] equals D(S')
[ok] minimum rounding margin = 383/802  (min = 383/802)
[ok] A^9 is a 9-mer of S' with cyclic count 1
[ok] W(A^9) over D(S') <= 1/20  (W0 = 0.0338983051)
[ok] A^9 is the global lexicographic minimum of Sigma^9
[ok] tag-11 L-cap: 400 <= L = 400 <= 4^9
[ok] tag-11 core: D(S') is the cyclic 9-spectrum of g = S'
[ok] tag-11 core: c is the sparse L-window multiset of g, support <= |g|
[ok] tag-11 envelope: |g| = 400 <= n + L + 1 at n = 10^14
[ok] g is not a rotation of S (lengths differ)
[ok] S' is R1: every G_9 vertex has at most one non-loop out-edge
[ok] S is R1: every G_9 vertex has at most one non-loop out-edge
[ok] blocks ACAG parse rejects this witness: D(G^9)+8 = 8 < ceil(L/8) = 50
[ok] W(A^8 C^(L-8)) = W(A^9 over D(S')) + 60^-9
[ok] average false weight over reads = W0 + 9/(401 60^9)  (excess = 2.227e-18)
[ok] f = P[read covers the 9 A's] = (L-8)/(L+1) = 392/401
[ok] E[Z] lower bound >= gap/2 + 1/4 with the exact average false weight  (E[Z] >= 0.5072339402, gap/2 = 0.2409166667)
[ok] Hoeffding exponent n0 (1/4)^2 / 2 >= 100 at n0 = 10^14
[ok] union over 3L pairs: 3L <= 2^11 and 2^11 e^-100 < 2^-40
[ok] Chebyshev union over 4^9 types at n0 = 10^14 is < 1/32  (4.705e-03)
[ok] Chebyshev threshold: 4^9 L^2 alpha^18 / dmin^2 <= 1.51 x 10^13
[ok] 4.71 x 10^11 / n bound at n0: 4.71e-3 < 1/32
[ok] n0 = 10^14 >= 14000 L (3+14) (branch runs pas its default)
[ok] n0 = 10^14 >= 14000 L (4+14) (front end at exponent u+1 = 4)
[ok] aligned-count mean intervals overlap: pT-W0 < f pT+W0  (0.596351 < 0.650002)
[ok] overlap threshold W0 > pT(1-f)/2  (W0 = 0.033898 > 0.007073)
[ok] wrong verified probability >= 1 - 1/32 - 2^-40 > 7/8  (0.968750)
[ok] 7/8 > 2^-3
[ok] 153592/401 = L-17 + 9/(L+1)
[ok] W0 prints as 0.0338983051
[ok] mean per-read margin prints as 0.5072339402
[ok] note's aligned upper numeral 0.65001 is a typo for 0.650002...
[ok] witness length h = 401 is the minimal admissible ceiling B = |S|
[ok] 401 >= L and B = 401 is in the (P-sound) quantifier range B >= L

L = 400, h = 401, |g| = 400
pT = 0.6302494097, W0 = 0.0338983051, f = 0.9775561097
E[Z] lower bound = 0.5072339402, gap/2 = 0.2409166667
Chebyshev union at n0 = 4.705e-03 < 1/32
OK: all independent anchor-soundness audit checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the audited note's proofs and the imported
audited facts.

## 8. Findings

| # | Finding | Severity |
|---|---|---|
| N1 | The exact average false-match weight is `W0 + 9/(401 60^9)`, not `W0`; the margin `>= 1/4` is unaffected. | non-blocking |
| N2 | The zero-match convention of step 4 is unstated; the vote upper bound needs "discard". | non-blocking |
| N3 | No concentration/union error found. | - |
| N4 | "Not scheduled for `B > L`" is imprecise: the `FULLREAD` gate has no `B`; the branch is not the designated covering branch there. | non-blocking |
| N5 | `0.65001` should be `0.650002...`. | cosmetic |
| N6 | The aligned-count gate conclusion needs concentration, not only mean overlap. | non-blocking |

## Ledger

- **Question.** Is the anchor-branch soundness refutation
  (`full-read-bl-anchor-soundness-506.md` at `18dcb10f`) correct: is
  `S = A^9 C^392` in `C_506`, is the cyclic front end's expectation exactly
  the stated mixture that rounds to `D(S')`, is the anchor admitted and the
  tag-11 payload the one of `S'`, is the wrong length-`400` emission
  probable at `n = max(ceil(C_0 N*(401,400,1/8)), 10^14)`, what does it
  defeat, are the failed gates and the conditional repair stated correctly,
  does the same `h = L+1` mechanism hit other `B = L` cyclic-front-end
  branches, and is the branch merge-safe?
- **Result.** Yes on all mathematical items, with non-blocking findings
  N1-N6. The witness is in `C_506` (single-cycle de Bruijn graph, brute force
  at `L = 9`), the mixture is exact, rounding is to `D(S')` with margin
  exactly `383/802`, `A^9` is admitted, tag 11 accepts on the good events,
  and the wrong emission has probability `> 7/8` at the stated `n` for every
  finite `C_0`, with `B = 401` the right comparator. It defeats the tag-11
  anchor branch's full `(P-sound)` only. The aligned-count means are
  `0.596351 < 0.650002` (the note's `0.65001` is a typo), and the repair is
  correctly conditional on the open `(GUARD)`. Wider risk: the dispatch
  Euler branch (tag 8) is refuted by the same witness (it was already
  refuted at `h = 2L`), alignment (tag 9) is exposed but not proved, blocks
  (tag 7) abstains on this witness, and the untagged `k`-mer decoder is
  affected at word level only. Audited verifier runs (`34 [ok]`); my
  independent verifier passes (`55 [ok]`); the branch merges cleanly into
  the newest tip with zero merge commits.
- **Epistemic class.** Independent audit of a research note: proofs
  re-derived and checked, exact finite computations (my own verifier),
  branch-status statements reconciled with the audited sources. No new
  theorem about the problem is claimed here.
- **Assumptions.** The `#506` scope lock; exactly `eps = 1/20`; Definition P
  with Definition V; the audited anchor note's branch and verifier
  definitions; `N*` comparator knows `B` not `h`; `X5` items 1-4 imported
  from the audited composition note.
- **Evidence.** Sections 1-6; `verify_506_anchor_soundness_audit.py`
  (exact, independent), recorded in Section 7; the audited verifier run; the
  `git merge-tree` and `git rev-list --merges` checks.
- **Failed approaches.** Trying to defeat the blocks ACAG branch with this
  witness (its parse requires a `G`-run; it abstains). Trying to prove the
  alignment branch is affected (its `h = L+1` output is unanalysed; only the
  tag's acceptance conditions were checked). Chasing the `W0` discrepancy as
  a numerical threat (the exact excess is `2.23 x 10^-18`).
- **Recommended next packet.** (i) Enumerate the `FULLREAD` family and audit
  each sub-branch's `(P-sound)` at `h = L+1`; the Euler branch is already
  refuted, alignment is the open one. (ii) Prove or refute `(GUARD)` for
  length-`L` candidates at the `N*` scale. (iii) Repair the anchor branch
  with an explicit abstention rule and verify both `(P-sound)` and
  `(P-complete)` at the shifted exponent.
- **Branch and commit.** `research/506-s49-anchsaudit-20261212`, based on
  `origin/optimal-noisy` at `55a9e051`; this note and its verifier are
  committed on it (signed) and pushed to origin. Not merged.
