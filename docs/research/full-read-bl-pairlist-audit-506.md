# Independent audit of the `B = L` pair-list note: kernel reduction sound, multiplicity-2 proof repairable, decoder runtimes overclaimed (#506, milestone 2)

Status: **independent audit**, not the author's note. Session 49, 2026-12-12,
branch `research/506-s49-hlaudit-20261212`, based on `origin/optimal-noisy` at
`7612df62` (the tip when this audit started; §6 records the merge check
against it). Audited: the three files added
by `9ded771` on `origin/research/506-s49-hlist-20261212` --
`full-read-bl-pairlist-506.md`, `verify_506_full_read_bl_pairlist.py` and
`verify_506_full_read_bl_pairlist_census.c`. I did not edit the audited
branch. No Lean, no manuscript or slide change, no merge, no GitHub post.
Exactly `epsilon = 1/20`; no other noise rate is considered, and no milestone
completion or general lower bound is claimed.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2: exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length `L`;
the estimator gets neither `h` nor `B`; target `N_A <= C N*(B,L,delta)`
uniformly in `B >= L` and `0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for
`n >= 1` including preprocessing and output).

Context read at its stated statements: `full-read-bl-decoder-506.md` at
`9bcdedd` and `full-read-bl-decoder-audit-506.md` at `94b42a5` (fetched from
their branches; neither is on `origin/optimal-noisy`),
[full-read-bl-certificate-506.md](full-read-bl-certificate-506.md) with
[full-read-bl-certificate-audit-506.md](full-read-bl-certificate-audit-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[pair-class-decoder-506.md](pair-class-decoder-506.md),
[pair-spectrum-phase-ambiguity-506.md](pair-spectrum-phase-ambiguity-506.md),
[session49-decoder-pinning-audit-506.md](session49-decoder-pinning-audit-506.md),
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with
[full-read-nstar-sharp-audit-506.md](full-read-nstar-sharp-audit-506.md).

Companion bounded verifier:
[verify_506_full_read_bl_pairlist_audit.py](verify_506_full_read_bl_pairlist_audit.py)
(standard library only, exact integer/`Fraction` arithmetic, no Monte Carlo,
about 18 s). Recorded output in §8.

Labels: **proved** (argument written here), **imported** (proved in an audited
note named), **verified finite** (exact bounded computation, evidence only),
**MC** (Monte Carlo corroboration), **open**, **conjecture** (labelled,
unproved).

## 0. Verdict summary

| Packet item | Verdict |
|---|---|
| 1. Pair-list kernel reduction: statement, proof, direction | **PASS** (both directions of the `iff` rechecked; the reduction is correctly one-way as a route to `(H-List)`; one displayed phase is mis-stated) |
| 2. Multiplicity `<= 3` theorems and their interaction with the decoder audit | **PASS with repairs** for the bounds; **FAIL** for the `O(nL log L)` runtime claims of Theorem 5.2 / Corollary 5.4; the per-orbit proof is garbled but repairable; `C0 = 10^13` survives the union-bound repair |
| 3. `O(nL)` decoder reduced to convolution | **PASS** as a one-way reduction; the "remaining values by symmetry" step is invalid as written (repairable by a second run on reversed vectors), and the shipped verifier checks only half the values |
| 4. `(H-List)` honesty; fastest unconditional method | **PASS** on both |
| 5. Verifier and C census | C census **PASS** (compiles, runs, table reproduced); Python verifier **runs and reproduces its output**, but its count-2 block **FAILS** as a check of "lister exact" (it disagrees with brute force on most words); MC labelled |
| 6. Merge safety | **PASS** (clean `merge-tree` into `7612df62`; no merge commits in `origin/optimal-noisy..9ded771`) |

Overall: the note's main new combinatorial claims are sound (independently
re-verified here on the ranges of §8), but it is **not ready to integrate
unchanged**: one verifier block does not test what it says, one proof is
garbled, and several runtime claims contradict the note's own time bound.

## 1. The pair-list kernel reduction

**Statement.** Fix a letter `X`, its indicator `A` and `R_b = Q(X,b)`. Theorem
3.1 says that if `S'` is in the pair class and `A'` is its `X`-indicator, then
`A'` has the same difference multiset as the `X`-set of `S` (a "candidate")
and `A'_b = P_b + f_b` with `f_b * A' = 0` for any particular solution
`P_b * (A')^- = R_b`; conversely a `0/1` tuple with `sum_b A'_b = 1`,
`A'_X = A'`, `A'_b = P_b + f_b`, `f_b * A' = 0`, and `(A'_b(k))_b` parallel to
`F(k)` at every zero of `A'`, is in the pair class.

**Verdict: PASS.** I re-derived both directions.

- Necessity is Lemma 1.1 applied to `S'`: `(A')^- * A'_b = Q'(X,b) = Q(X,b)`,
  so `A'_b - P_b` is in the kernel; `A'^- * A' = Q(X,X)` gives the candidate
  property.
- Sufficiency: at `k` with `\hat A'(k) != 0` the equation forces
  `\hat A'_b(k) = eps_k \hat F_b(k)` with `eps_k = \hat A'(k)/\hat F_X(k)`,
  `|eps_k| = 1` (because `|\hat A'| = |\hat F_X|`); at zeros of `\hat A'`
  the parallelism condition gives the same relation, and at frequencies
  where `\hat F_X` also vanishes both sides of the pair equation are `0`.
  Hence `conj(\hat A'_a) \hat A'_b = conj(\hat F_a) \hat F_b` for all `a,b`,
  which is exactly equality of all pair counts. The note's displayed
  equality `\hat A'_b(k) = \hat F_b(k)` in the necessity proof is missing
  the unit phase `eps_k`; the conclusion ("pair data holds there
  automatically") is still correct. Minor slip, not an error in the result.

**Counting (Theorem 3.2).** `r = dim_R(K_{A'} cap R^L) <= z` because the
real points of a complex subspace of dimension `z` complexify into it; the
tuple space with `sum_b f_b = 0` has dimension `4r - r = 3r <= 3z`; a
`d`-dimensional affine subspace of `R^L` meets `{0,1}^L` in at most `2^d`
points (project injectively onto `d` coordinates). The bound `2^(3z)` is
correct. It is also very weak: `z = 0` gives one word per candidate, but in
the equilateral count-3 case `z = 2L/3` gives `2^(2L)`.

**Direction.** The note claims no converse. What is proved is an exact
`iff` decomposition of the pair class into (homometric candidate) × (kernel
points with parallelism), and hence: a bound on both factors gives
`(H-List)`, but neither factor is bounded here. In the binary case
Proposition 2.3 makes the pair class *exactly* the homometric class
(verified exhaustively for `L = 6..12` in my verifier), so there the
reduction is an equivalence. The note's §0 sentence that a binary pair class
"equals the number of sets with a given difference multiset" should say
*translation orbits* of sets; the note's Proposition 2.3 states it
correctly. Minor wording.

## 2. Multiplicity `<= 3`: hypotheses, proofs, constants, and the decoder-audit repairs

### 2.1 The bounds

- **`m_X = 2` (Theorem 4.2).** (i) `Q(X,X)` has support `{0, ±Delta}` (with
  `2` at `Delta = L/2`), so `Delta` is determined up to sign. (ii) If
  `n = L/gcd(Delta,L)` is odd, `1 + w^(k Delta)` never vanishes, `z = 0`,
  and Theorem 3.1 gives one word per candidate, with one candidate by
  Lemma 4.1: singleton. (iii) if `n` is even, the kernel is spanned by the
  alternating orbit functions `u_r`, `r in Z_g`, and the tuple space is
  `3g`-dimensional before the `0/1` constraints.
  The per-orbit `<= 2` claim **is true but the written proof is not valid**.
  The text writes "at the next position `j+1` both differences are negated,
  so the ordered difference for `c'-c''` starts with `a''` at `j` but with
  `a` at `j+1`, forcing `a = a''`, a contradiction". The signs are mixed
  up and `a = a''` is not what follows. A correct argument: with `P_X = A`
  (so `c_X = 0`) and two consecutive non-`X` positions `j, j+1`, let
  `v_j = P_j + (-1)^j c = e_a`, `v'_j = e_{a'}`, `v''_j = e_{a''}` and
  `v_{j+1} = e_b`, `v'_{j+1} = e_{b'}`, `v''_{j+1} = e_{b''}`. Subtracting
  the two positions gives `e_a - e_{a'} = e_{b'} - e_b`, hence `a = b'`,
  `a' = b`; likewise `a = b''`, `a'' = b`. So `a' = a'' = b`, and then
  `c' - c'' = (-1)^j(e_{a'} - e_{a''}) = 0`: at most two admissible values.
  An orbit containing an `X` position pins `c` outright, so the bound holds
  in all cases. This is **verified finite**: exhaustively for all count-2
  words at `L = 4..7` (my verifier) and `L = 8` (a separate run), and on
  random count-2 words up to `L = 48` (max per-orbit `= 2`).
  `|pair class| <= 2^g` follows; it is loose (the witnesses `3, 4, 6` at
  `L = 12, 16, 18` have `2^g = 64, 256, 512`).
  The lister cost `O(L + 2^g g^2)` is plausible if the parallelism test is
  done before rebuilding each word; the note does not spell this out.
- **`m_X = 3` (Theorem 4.3).** Lemma 4.1 gives at most two candidate
  `X`-sets (cyclic orderings of the gap multiset). `\hat A(k) = 0` forces
  the three unit terms to be the cube roots of unity, i.e. all three gaps
  `L/3`; off that case `z = 0` and Theorem 3.1 gives at most one word per
  candidate: `<= 2`. Correct. **Verified finite** `L = 6..8` (my verifier:
  off-equilateral max `2`; the `L = 6` equilateral words have pair class
  `1`, but the note claims nothing there).

### 2.2 Constants and interaction with the decoder audit

- **`C0` arithmetic.** The note's exact checks (`C(9) = 1662.0446... < 1663`,
  `160*17 + 1663*16 = 29328 <= 3*10^4`, `3*10^4 <= 10^13 * 10^-8`) are
  correct for the *displayed* Theorem C threshold.
- **Union-bound repair.** The audit of `full-read-bl-decoder-506.md` found
  that Theorem C's adaptive separator tests are not a fixed family of `M`
  tests: `N` must be the number of all possible tests, at most
  `C(M,2) Q_L` (`Q_L <= 9*4^9 L^8`). The pair-list note restates the
  unrepaired threshold in its Theorem 5.1 and then uses it. I redid the
  arithmetic with the repair and `M <= L^5`: `log2(2N) <= 19 + 17/7 +
  18 log2 L`, and `C(9)(t + 67.43 + 26.09 ln L) <= C(9)*27 (t + ln L)`;
  with the pair term `160*17` this is `< 47622 <= 10^5 = C0 * 10^-8`. So
  **`C0 = 10^13` survives**, but the note's `29328 <= 3*10^4` line is not
  the right check after the repair and should be replaced.
- **Theorem U step 2.** The decoder audit repaired "exactly one singleton
  letter" to "at least one". The pair-list note's own case (a) says
  "`m_X = 1` for some letter ... read-off; Theorem U", which is the
  repair-compatible statement and is correct as a lister statement (the
  lister can choose `X` from `Q_0`, the letter counts in the pair data).
  It should cite the repaired Theorem U, not the written one. `AC` at
  `L = 2` is the finite witness that the written step 2 abstains (my
  verifier).
- **Runtime overclaim (Theorem 5.2, Corollary 5.4).** The note says the
  decoder runs "in `O(nL log L)` time" for cases (a), (b), (d), and
  `O(nL log L + L^5 nL)` for (c). But its own Theorem 5.1 has the
  `T_sep = O(M 4^9 L^9)` term. At the stated sample scale
  `n = C0 N* = O(L(t+lnL))`, `nL log L = O(L^2 log L)`, which is far below
  `L^9`. Cases (a), (b) have `M = 1` and no test, so they are fine; cases
  (c), (d) and the reflection corollary are **not** `O(nL log L)` as
  claimed unless the separator is found more cheaply than by enumerating
  the `Q_L` queries. The statistical statement (`C0 = 10^13` samples,
  error `delta/C0`) is unaffected. This is a real claim to withdraw or
  repair, not a wording issue.

## 3. The reduction of an `O(nL)` decoder to convolution

**Exactly what is reduced.** Theorem 6.1: *if* an algorithm computes all
`16L` labelled pair counts of a length-`L` word in `O(L)` time, *then* binary
convolution of two length-`N` vectors takes `O(N)` time. It reduces exact
all-lag pair counting (a single-word, noiseless problem) to binary
convolution, i.e. it shows pair counting is at least as hard as convolution.
It does **not** reduce convolution to pair counting, does not give a lower
bound, and says nothing about the noisy estimation front end. The note is
explicit about this ("one-way reduction, not a lower bound"; "no such
algorithm is known and none is proved impossible"). That is the right
direction and the right honesty.

**The embedding.** For `d in [N, 2N-1]`, with `S = s(u) . s(reverse(v))` of
length `2N`, `Q_d(A,G) = (u*v)(2N-1-d)`. I re-verified this exactly for
random `u,v` (my verifier). One run gives `z in [0, N-1]` only.

**Proof defect.** "The remaining values follow by symmetry `u*v = v*u`" is
not valid: `(u*v)(z)` need not equal `(u*v)(2N-2-z)` (`u = v = [1,0]`,
`z = 0`). The repair is a second run on the reversed vectors, which gives
`(u*v)(2N-2-z)` for `z in [0, N-1]`, hence all values with two runs. The
shipped verifier only checks `z in [0, N-1]`; it does not notice the gap.
Minor, repairable.

## 4. `(H-List)` honesty and the fastest unconditional method

- **`(H-List)`: PASS.** §0, §9 and the ledger all say "open; neither proved
  nor refuted", "no polynomial bound and no superpolynomial family", and the
  census is explicitly finite evidence only. The note never promotes the
  census to an asymptotic statement. It also does not claim the kernel bound
  settles `(H-List)`: `2^(3z)` is exponential in general.
- **Fastest unconditional general method: PASS.** §7(a) restates the
  yardstick search `O(nL Q_L + 4^L Q_L L)`, `Q_L <= 9*4^9 L^8`, exactly as in
  `full-read-bl-decoder-506.md` §8(a), whose body was passed by its audit.
  The note says "the fastest unconditional general method proved to this
  note", which is a statement about proved methods, not a lower bound. No
  overclaim.

## 5. Verifier and C census

**C census: PASS.** `cc -O2 verify_506_full_read_bl_pairlist_census.c -o
census` compiles without warnings and `./census L` for `L = 6..24` finishes
in bounded time and prints exactly the §5.2 table
(`2,2,2,2,4,2,4,4,4,4,8,4,8,4,12,8,12,6,24`). The hash table resolves
collisions by exact `memcmp` of the ordered difference multiset, and
`max = size/L` is exact because a primitive word has trivial rotation
stabilizer. The program enumerates primitive words only; this is harmless:
if a periodic `A'` (period `p`) were homometric to a primitive `A`,
`D_A` would be `p`-periodic, so `|\hat A|^2` would be supported on multiples
of `L/p`, making `A` itself `p`-periodic (a short proof, finite-checked here
for `L <= 12`). A re-run including imprimitive words up to `L = 24`
produced no larger primitive-containing class.

**Python verifier: runs, exact, but one block is wrong.**

- It runs in 47 s and prints exactly the recorded §8 output.
- Arithmetic is exact `Fraction`/integer except the single labelled MC block,
  as claimed.
- **Block B is buggy.** The kernel recursion uses
  `R[x][b] = [w_x=b] + [w_{x+Delta}=b]`, which equals `Q_{x-p}(X,b)`, so the
  recursion `P(z)+P(z+Delta)=R[z]` is right, but (i) the `X` positions are
  `p, p+Delta`, not `0, Delta`, and (ii) it fixes `c_X = 0` while its
  particular solution does not satisfy `P_X = A`. Consequence: for
  `w = (0,1,1,2)`, `X = 1`, `Delta = 1` it returns *zero* classes while the
  brute-force pair class has one; `816/3000` primitive count-2 words
  disagree at `L = 6` and `28368/48672` at `L = 8`. The recorded maxima still
  happen to match brute force (`L <= 8`), but the block does **not** verify
  "lister exact". The note's mathematical claim is nevertheless true: my corrected
  enumeration agrees with brute force for every count-2 word at `L = 4..7`
  (checked in) and `L = 8` (separate run), and on random words to `L = 48`.
- The other blocks (pair/Fourier identity, binary census `L <= 16`,
  reflection mates, `C(9)` and `C0` arithmetic, convolution half-check, MC)
  re-run correctly; the convolution block checks only half the values (§3).

## 6. Merge safety

**PASS.** `origin/optimal-noisy` is `7612df62`. `9ded771` is based on
`e18cebbe`, which is an ancestor of `7612df62`. `git log --merges
origin/optimal-noisy..9ded771` is empty (the range contains only
`9ded771`), and `git merge-tree --write-tree origin/optimal-noisy 9ded771`
exits `0` with a clean merged tree. The commit adds only the note, the Python
verifier and the C census. Merge safety is not correctness: see §0.

## 7. Findings, ranked

1. **F1 (major, verifier).** The count-2 kernel block of the shipped Python
   verifier is not exact (zero classes for `L=4 (0,1,1,2)`, `816/3000`
   primitive mismatches at `L=6`, `28368/48672` at `L=8`). The theorem it was meant to
   check is true (independently verified here), but the shipped evidence
   does not establish it.
2. **F2 (moderate, runtime).** Theorem 5.2 and Corollary 5.4 claim
   `O(nL log L)` at sharp samples while Theorem 5.1's `T_sep = O(M 4^9 L^9)`
   dominates `nL log L = O(L^2 log L)`. Withdraw or repair for cases with
   `M >= 2`.
3. **F3 (moderate, proof).** Theorem 4.2(iii)'s per-orbit argument is
   garbled; the claim is true with the corrected argument of §2.1.
4. **F4 (moderate, inherited).** Theorem 5.1 restates Theorem C's threshold,
   which needs the audit's union-bound repair. `C0 = 10^13` still suffices
   (verified exactly), but the displayed check must be updated.
5. **F5 (minor).** The convolution proof's "remaining values by symmetry"
   step is invalid; use a second run on reversed vectors. The verifier
   checks only half the values.
6. **F6 (minor).** Case (a) cites Theorem U as written; cite the repaired
   "at least one singleton" version (the note's own phrasing is already
   compatible).
7. **F7 (minor).** §0 says a binary pair class "equals the number of sets
   with a given difference multiset"; it is the number of translation
   orbits (Proposition 2.3 has it right).
8. **F8 (minor).** Theorem 3.1's necessity proof displays
   `\hat A'_b(k) = \hat F_b(k)`; it should be `eps_k \hat F_b(k)`.
9. **F9 (limitation).** Theorem 3.2's lister is not independently implemented
   here or in the shipped verifier; only its counting argument and its
   count-2/count-3 specialisations are checked.

## 8. Verifier output

`python3 docs/research/verify_506_full_read_bl_pairlist_audit.py` (recorded
2026-12-12, exit 0):

```
[ok] pair data == A_a(x^-1)A_b(x), all DNA words L=2..4 (exact)
[ok] binary pair class == homometric class, L=6..12; no homometric class mixes primitive and periodic words (so the census is exact)
[ok] audited verifier's count-2 lister is not exact: L=4 w=(0, 1, 1, 2) returns 0 classes vs 1, and 816/3000 primitive count-2 words mismatch at L=6
[ok] corrected count-2 kernel lister == brute force for all count-2 words L=4..7, per-orbit <= 2, |class| <= 2^g, singleton for odd L/g (L=4:180 words,max=1; L=5:720 words,max=1; L=6:3060 words,max=1; L=7:12852 words,max=1)
[ok] random count-2 words L<=48: 200 checked, max per-orbit=2, odd-cofactor singletons=116, full enumerations g<=6=80 all <= 2^g
[ok] count-2 witnesses at L=12,16,18 have pair classes 3,4,6 (exact)
[ok] count-3 words: pair class <= 2 off the equilateral triple, L=6..8 (L=6: off-equilateral max=2, equilateral max=1 (204 words); L=7: off-equilateral max=2, equilateral max=0 (0 words); L=8: off-equilateral max=2, equilateral max=0 (0 words))
[ok] binary pair-class maxima L=6..16 match the audited table (6:2, 7:2, 8:2, 9:2, 10:4, 11:2, 12:4, 13:4, 14:4, 15:4, 16:8); the C census supplies L=17..24
[ok] convolution embedding: forward run covers z in [0,N-1], the reversed run covers z in [N-1,2N-2] (so all values are obtained with two runs); the written 'by symmetry u*v=v*u' step is invalid (u=v=[1,0]: conv[0]=1 != conv[2]=0)
[ok] C(9)=1662.0446<1663; displayed C0 check 29328<=30000<=1e13*1e-8; with the audit's union-bound repair (N = all possible tests) the constant is 160*17+C(9)*27 < 47622 <= 1e5, so C0=1e13 still suffices
[ok] AC at L=2 has two singleton letters: the written Theorem U step 2 ('exactly one') abstains, the repaired 'at least one' reads it off
[ok] reflection mates L in [30, 32, 40, 50, 60]: pair data and 9-mer spectrum equal, distinct, triple (0,9,19)/CCC = 1 vs 0
OK: all full-read B=L pair-list audit checks passed
```

## Ledger

- **Question.** At `B = L`, `eps = 1/20`, is the pair-list note sound: the
  kernel reduction, the multiplicity-`<=3` theorems, the convolution
  reduction, the `(H-List)` honesty, the verifier/census, and the merge?
- **Result.** Kernel reduction: correct (`iff` rechecked; `2^(3z)` valid).
  Multiplicity `<= 3`: bounds correct, per-orbit proof repairable, verified
  finite; `C0 = 10^13` survives the decoder audit's union-bound repair; the
  `O(nL log L)` runtime claims of Theorem 5.2 / Corollary 5.4 fail at sharp
  samples because of `T_sep = O(M 4^9 L^9)`. Convolution reduction: correct
  one-way; one proof step needs a second run on reversed vectors. `(H-List)`:
  honestly open. Census: exact and reproduced; Python verifier: runs and is
  exact, but its count-2 block is buggy. Merge: clean.
- **Epistemic class.** Independent audit of an analytical research note.
  Proofs here: the corrected per-orbit argument, the phase slip in Theorem
  3.1, the convolution symmetry counterexample, the primitive/periodic
  homometric argument. Verified finite: count-2 enumeration `L <= 8`,
  random count-2 to `L = 48`, count-3 `L <= 8`, binary census `L <= 24`.
  No Lean, no kernel-checked result, no milestone completion.
- **Assumptions.** Exactly `eps = 1/20`; `B = L` slice; primitive circular
  singleton-fibre truths; `n` iid uniform-start oriented reads; imported
  audited facts at their audited statements; the audited branch read from
  the object store without editing it.
- **Evidence.** The per-item arguments of §§1-6, the shipped verifier's run
  (47 s, output reproduced), the C census `L = 6..24`, and the audit
  verifier of §8.
- **Failed approaches.** Trusting the shipped count-2 block (it silently
  under-reports classes when `X` is not at position 0); trying to justify
  the `O(nL log L)` decoder time from `M = O(1)` alone (the `L^9` separator
  search remains); trying to derive the second half of the convolution from
  `u*v = v*u` (false); a pure off-diagonal difference multiset as the
  homometric key (the empty and singleton sets collide; the diagonal is
  needed, though it is harmless on primitive words).
- **Recommended next packet.** (i) Fix the count-2 verifier block (use
  `P_X = A` and the actual `X` positions) and re-run it; (ii) restate
  Theorem 5.2 / Corollary 5.4 with the `T_sep` term, or find an
  `O(L log L)` separator search; (iii) replace the per-orbit proof by the
  corrected argument; (iv) update the `C0` arithmetic to the repaired
  union bound; (v) then attack the two explicit `(H-List)` gaps (equilateral
  count-3, count-2 even with large `g`).
- **Branch and commit.** `research/506-s49-hlaudit-20261212`, based on
  `origin/optimal-noisy` at `7612df62`; this note and
  `verify_506_full_read_bl_pairlist_audit.py` are committed here (signed),
  pushed to origin, not merged, and the audited branch was not modified.
