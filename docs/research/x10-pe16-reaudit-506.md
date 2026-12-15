# Independent re-audit of the repaired `x10-pe16-506.md`: the break-rate slice `(P-sound)` certificate for `P \ E_16` (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent research audit note; exact finite checks plus a
proof review. PASS with repairs R-B1--R-B2** (applied to
[x10-pe16-506.md](x10-pe16-506.md) and its verifier on this branch). No
general lower bound is claimed, no milestone completion is claimed, and
nothing here is Lean-checked. Session 50, 2026-12-14, branch
`research/506-s50-x10pe16reaudit-20261214`, based on
`origin/research/506-s50-x10pe16audit-20261214` at `71c5aed3` with
`origin/optimal-noisy` (`3ab01f19`) merged in.

This note re-audits the repaired note
[x10-pe16-506.md](x10-pe16-506.md) from scratch. I wrote none of it (neither
the original note nor its repairs) and do not rely on its claims or on the
first audit's verdicts. Exactly `eps = 1/20` symmetric substitution; no other
noise rate is considered. Scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

Companion exact verifier:
[`verify_506_x10_pe16_reaudit.py`](verify_506_x10_pe16_reaudit.py) (standard
library and `fractions.Fraction` only; no floating point in any decision or
printed exact value; my own code, sharing nothing with the branch verifier or
with the first audit's verifier; a seeded Monte Carlo section is labelled
evidence only). Recorded output is in Section 13.

Labels: **proved** (written argument), **imported audited** (proved in a
named note with an independent audit PASS at that scope), **verified finite**
(exact bounded computation; evidence only), **open**, **refuted**.

## 0. History and verdicts

The first audit ([x10-pe16-audit-506.md](x10-pe16-audit-506.md), commit
`a083d2f2`) found Lemma 4.2 and Theorem B false as stated (the letter-count
test centred the noisy count at the clean count `m_b` instead of
`E[C_b/n] = (14/15) m_b + L/60`), Theorem A's counts inference invalid, the
norm argument missing the `V != C` equal-count ("anagram") case, the `[B]`
budget missing a `2^3` union factor, and the extra tests needing to live in
`out_q` rather than in the shared `VERIFY_u`. Its repairs R-A1--R-A6 were
applied in `d5d8e716`, and the gap map was updated in `71c5aed3`. This note
keeps that history and re-checks the repaired text independently.

| # | Item (packet) | Verdict | Exact repair |
|---|---|---|---|
| 1 | Break-rate mean `29/300 + 392/(225L)` and gap `196/225` re-derived from the literal read law | **PASS** | none |
| 2 | Corrected letter-count centre `mhat_b = (14/15)m_b + L/60` | **PASS** | none |
| 3 | Letter-count deviation bound (Lemma 4.2) | **FAIL as stated; PASS with repair** | **R-B1**: the Bernstein exponent is `3n/(32L)`, not `3n/(8L)` |
| 4 | Concentration failure budgets, union factors, and their sum vs. the acceptance arithmetic | **PASS with repair** | **R-B1** (the `2^3` factor is now present; the corrected exponent still clears it with large margin) |
| 5 | Anagram case fully covered | **PASS** | none |
| 6 | `out_q` tests do not change merged `VERIFY_u` users | **PASS** | wording **R-B2** |
| 7 | `C_0 = c_q' = 1.575 x 10^12` | **PASS** | none |
| 8 | `L >= 2000` threshold | **PASS** | none |
| 9 | `O(nL)` worst case including the tests' own cost | **PASS** (one inherited caveat, Section 8) | none |
| 10 | Estimator uses neither `h` nor `B` | **PASS** | none |
| 11 | Gap-map update honest | **PASS** | none |
| 12 | Lemma 0.1 (`k* >= 16` on `NP1-home`) | **PASS** | none |
| 13 | Instance `S_0 in P \ E_16` | **PASS** (spot checks; full `A`-membership from the first audit) | none |
| 14 | Theorems A and B after the repairs | **PASS** | none beyond R-B1 |

Overall: the result survives a second independent audit. The only
mathematical defect found is the factor-4 arithmetic slip in the
letter-count Bernstein exponent (it was accepted by the first audit as well,
which printed `3n/(8L)`); the failure budget still holds with a large margin
and no theorem's conclusion changes. The repaired note is sound at the
standard of these research notes.

## 1. Scope and sources read

I read the repaired note and its companion verifier, the first audit and its
verifier, and the merged notes at their audited statements:
[composition3-promise-506.md](composition3-promise-506.md) (`C_506`,
Definition P, Definition V, `X2'(c)`, `X5(3)`),
[near-periodic-open-pieces-506.md](near-periodic-open-pieces-506.md)
(Theorem 2.1 and the structural verifier),
[near-periodic-final-506.md](near-periodic-final-506.md) (`H_max`,
`H_q`), [x10-remainder-506.md](x10-remainder-506.md) (`P`, `U`,
`NP1-home`), [x10-decoder-half-506.md](x10-decoder-half-506.md) (`k*`,
`H^(k)`, `T_16`), [shared-verify-composition-506.md](shared-verify-composition-506.md)
(the one shared `VERIFY_u`, tags 0-9),
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md) (I-VAR)
and [m2-gap-map-506.md](m2-gap-map-506.md) (O4/O5).

## 2. Break-rate mean and gap, from the literal read law (PASS)

For a read position pair with clean letters `s = S_i`, `t = S_{i+p}`:
`Pr[y_i = y_{i+p} | s = t] = (19/20)^2 + 3(1/60)^2 = 271/300`,
`Pr[y_i != y_{i+p} | s = t] = 29/300`,
`Pr[y_i = y_{i+p} | s != t] = 2(19/20)(1/60) + 2(1/60)^2 = 29/900`,
`Pr[y_i != y_{i+p} | s != t] = 871/900`. The gap is
`871/900 - 29/300 = 196/225`. [A]

Because a read is a full noisy rotation `Y = S_{x+R}` with `R` uniform, each
ordered pair `(j, j+p)` of the truth is seen exactly once per read on
average, so
`E[br_p] = 29/300 + (196/225) D_p(S)/L` with
`D_p(S) = #{i : S_i != S_{i+p}}`. A one-defect `p`-periodic truth has
`D_p = 2` (the broken indices are `d-p` and `d`; they are distinct even when
`2p = L`), hence `mu_1 = 29/300 + 392/(225L)`.

I re-derived both means from the literal read law
`q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)` by exact `Fraction`
enumeration: all truths at `L = 2, 3` and eight truths at `L = 4` (96
break-rate cases), checking `E[br_p]` against the formula and `E[C_b]`
against `(14/15)m_b + L/60` for every letter. All equal. [B]

Acceptance arithmetic: acceptance `|br_p - mu_1| <= 1/(2L)` plus the
`1/(4L)` deviation gives `|D_p - 2| <= (3/4)/(196/225) = 675/784 < 1`, so
`D_p = 2`. If `D_p != 2`, `|E[br_p] - mu_1| >= 196/(225L)` and
`196/225 - 1/4 = 559/900 > 1/2`, so step 2 rejects. [C]

## 3. Letter-count centre and deviation bound (PASS; FAIL as stated, R-B1)

The centre is `mhat_b(S) = (14/15)m_b(S) + L/60`:
`E[X_b] = sum_a m_a(S) K(a,b) = (14/15)m_b(S) + L/60`. This agrees with the
merged (I-VAR) statement `E[X_a|C_a] = L/60 + (14/15)C_a` of
[full-read-bl-guard-strong-506.md](full-read-bl-guard-strong-506.md). [B]

**R-B1 (the defect).** The note's Lemma 4.2 states
`Pr[|C_b/n - mhat_b(S)| > 1/4] <= 2 exp(-3n/(8L))`. With `X_b` per read in
`[0,L]`, `Var(X_b) <= L/4` and `Var(sum) <= nL/4`, Bernstein at `t = n/4`
gives

```
(n/4)^2 / (2 (nL/4 + (n/4)L/3)) = 3n/(32L),
```

not `3n/(8L)`: the note (and the first audit, which accepted the value) is
off by a factor 4. The correct bound is
`Pr[...] <= 2 exp(-3n/(32L))`, and the four-letter union is
`8 exp(-3n/(32L))`. [D]

The variance bound can be sharpened: each coordinate has `p_i` equal to
`19/20` or `1/60`, so `p(1-p) <= 19/400` and `Var(X_b) <= 19nL/400` over the
`n` reads, giving `75n/(314L)`. The note's crude `L/4` bound is valid and is
the one the repair keeps; either way the exponent is at least `3n/(32L)`.

**The budget still holds.** At `n = 3150 L(u+2)`:
`n/(32L) = 98.4375(u+2) >= (u+3) ln 2` (factor 2 of the break-rate bound) and
`3n/(32L) = 295.3125(u+2) >= (u+5) ln 2` (factor `8 = 2^3` of the four-letter
union), using `ln 2 <= 7/10`. Both hold for every `u >= 3` with a wide
margin. [D]

## 4. Concentration budgets and union factors (PASS with R-B1)

The note has three failure events:

1. break-rate concentration: `2 exp(-n/(32L)) <= 2^{-(u+2)}`, needs
   `n/(32L) >= (u+3) ln 2`;
2. letter-count concentration, union over four letters:
   `8 exp(-3n/(32L)) <= 2^{-(u+2)}`, needs `3n/(32L) >= (u+5) ln 2`;
3. imported decoder completeness at exponent `u+2`: `2^{-(u+2)}`.

Sum: `3 * 2^{-(u+2)} = (3/4) 2^-u <= 2^-u`, exactly the error in Theorems A
and B. There is no union over `p` (the concentration bounds are uniform in
`p`), and the four-letter union is the only multiplicity beyond the factor 2
in each tail. The acceptance arithmetic uses deviations `1/(4L)` (break) and
`1/4` (letters), both exactly the deviations concentrated. [D],[H]

## 5. The anagram case (PASS)

Given `D_p(S) = 2`, `S = C^{M-s} D^s` with `M = L/p`, `1 <= s <= M-1`,
`D = C` with the letter `b` at one offset changed to `a`, and
`counts(S) = counts(g)` for a one-defect `g = V^M` with defect letter `a'` at
`c_0`:

```
s (e_a - e_b) = M (counts(V) - counts(C)) + (e_{a'} - e_{V_{c0}}).
```

* If `counts(V) = counts(C)` (this includes `V = C`, and every anagram pair
  such as `V = AC`, `C = CA`), the right side is `e_{a'} - e_{V_{c0}}`, norm
  2, so `2s = 2` and `s = 1`: `S = C^{M-1}D` is one defect from `C^M`.
* Otherwise `||M(counts(V) - counts(C))||_1 >= 2M` and the last term has norm
  at most 2, so `2s >= 2M-2`, i.e. `s >= M-1`, and `s <= M-1`: `S = C D^{M-1}`
  is one defect from `D^M`.

The case split is exhaustive, so every way `V` and `C` can share letter counts
(equal words, anagrams, any permuted multiset) is covered. [E] checks the
vector identity `s(e_a - e_b) = e_{a'} - e_{b'}` (forces `s = 1`) and
enumerates 1028 word-level anagram configurations over binary/ternary
alphabets (`V != C`, equal counts, all `M`, `s`, defect and change choices),
confirming `s in {1, M-1}` and `S` one-defect whenever the counts match.

I also exhaustively searched all `S` with `D_p(S) = 2` whose counts equal
those of a one-defect `g` with `V` of minimal period `p` (`2p <= L`): binary
`L = 6..16` (5008 cases) and ternary `L = 6..9` (1590 cases), no
counterexample. [F] (These counts agree with the first audit's independent
searches, as they should.)

## 6. `out_q` versus the shared `VERIFY_u` (PASS, wording R-B2)

Definition V of [composition3-promise-506.md](composition3-promise-506.md)
fixes **one** deterministic `VERIFY_u` shared by every branch, with no
soundness assumed. [shared-verify-composition-506.md](shared-verify-composition-506.md)
§2.1 lists its tags; tag 6 (`NP`) carries the near-periodic one-defect
structural check `(h*, V, c_0, a)` plus the shared core `c` = length-`L`
window multiset of `g`. The note's steps 2-3 (break rate, letter counts) are
not part of that predicate: they run inside `out_q` and may only cause
ABSTAIN before the tag-6 certificate is emitted. That is exactly what the
repaired text now says after **R-B2** (the earlier phrasing "at this branch
`VERIFY_u` is the structural verifier" suggested a branch-local verifier,
which Definition V forbids).

Consequently nothing already merged that uses `VERIFY_u` changes: no tag
check, no branch's `out_q`, and no `(P-sound)`/`(P-complete)` clause is
modified. Grepping the merged notes, the break-rate statistic occurs only in
this note and in the gap map; no other branch uses it. Adding this branch to
a selector (not done here) would be handled by the ordinary composition
argument, which needs every branch's own (P-sound)/(P-complete).

## 7. Thresholds `C_0` and `L >= 2000` (PASS)

`C_0 = 5 * c_q = 5 * 3.15 x 10^11 = 1.575 x 10^12`. The decoder runs at
`u' = u+2` with `N_q(u') = 3150 L(u+2+ln L) <= c_q N*(L,L,2^{-(u+2)})` and,
by `X2'(c)` with `s' = 2`, `N*(L,L,2^{-(u+2)}) <= 5 N*(L,L,2^-u)`; hence
`N_q(u') <= 1.575 x 10^12 N*(L,L,2^-u)`. Conversely
`N*(L,L,2^-u) >= 10^-8 L(u+ln L)` gives
`C_0 N* >= 15750 L(u+ln L) >= 3150 L(u+2+ln L) = N_q(u')` because
`5(u+ln L) >= u+2+ln L` iff `4u + 4 ln L >= 2`. Both directions are checked
exactly for `u = 3..59`. [H]

`L >= 2000` is exactly the imported scope of Theorem 2.1 and of the
`NP1-home` definition; the note claims nothing below it. For `L >= 2000`,
`p <= H_max` implies `2p <= L`: `e^7 < 2000` (checked by exact rational
upper bound) gives `ln L > 7`, hence `L ln L >= 14000 > 4`, i.e.
`H_max = sqrt(L/ln L) <= L/2`. [H]

## 8. Work and blindness (PASS, with one inherited caveat)

`out_q` does: one structural pass `O(L)` (checking `g = V` off `c_0`,
`V` minimal period `p` by `O(p^2) <= O(L)`), one break-rate pass `O(nL)`,
one letter-count pass `O(nL)`, the imported decoder `O(nL)`, and an `O(L)`
output (`g` plus `V`). Total `O(nL)` for `n >= 1`, with exact rational
comparisons on `O(log(nL))`-bit integers. The estimator receives `L`, `n`,
`u`, the reads and the certificate; `H_max = sqrt(L/ln L)` uses `L` only. It
never sees `h` or `B`. [H]

*Inherited caveat (not introduced here).* The structural test `p <= H_max` is
a comparison with a transcendental quantity (`p^2 ln L <= L`). Exact decision
needs rigorous interval arithmetic for `ln L` refined until separation; the
same issue is inherent in the imported `NP1-home`/`VERIFY_u` interface. It
does not affect this note's mathematics and costs at most a polylogarithmic
factor in a practical implementation.

## 9. Lemma 0.1 and the instance `S_0` (PASS)

Lemma 0.1: for a one-defect `p`-periodic word and `k <= 15`, the starts whose
`k`-window meets the defect number at most `k`, so some start `i` has both
windows avoiding it (`|I u (I-p)| <= 2k <= 30 < L`); the windows at `i` and
`i+p` are then equal, so `S notin H^(k)` and `k* > 15`. Correct; I check the
actual repeated window for `k = 9..15` on 462 (word,k) instances at
`L = 31..80`. [G]

`S_0 = (A^19 C)^200` with an extra `C` at position `0`, `L = 4000`: by my own
code it is primitive, `D_20(S_0) = 2`, counts `A = 3799`, `C = 201`, has the
repeated 15-windows (`k* >= 16`), satisfies `D_16(S_0) = D_16(S_18)` with
distinct rotation classes, fails `R1mult` (`A^8C` occurs 200 times) and has no
`G`. Its noisy mean `mhat_b` deviates from the old clean centre `m_b` by more
than `1/4` for `A` and `C`, while the corrected centre is exact. The full
`A`-membership (`A_dag` weight, `H_V`, `ACAG`) was checked in the first audit
and is not repeated here. [G]

## 10. Gap-map update (PASS)

[m2-gap-map-506.md](m2-gap-map-506.md) O4/O5 record the piece certificate as
"audited progress, not a closure": O4 and O5 stay **OPEN**, `T_16 \ E_16`,
`U \ E_16`, the full `(P-sound)` for `B > L`, and the composition into the
selector remain open. That is honest, and the note says explicitly that the
repaired note was not re-audited. (This note now is that re-audit; the gap
map's "not re-audited" clause is superseded, and its OPEN labels are
unchanged.) Its sentence "the `P \ E_16` piece of the `(P-sound)` half is
closed at `B = L`" means closed within the branch certificate, not O5.

## 11. What remains open

`T_16 \ E_16`, `U \ E_16` and `B > L` are untouched; `L < 2000` is outside the
imported folding scope; the branch is not composed into the `X10'` selector;
and the `H_max` comparison caveat of Section 8 is inherited. No milestone
completion and no general lower bound are claimed.

## 12. Repairs applied

* **R-B1** (note Lemma 4.2, Section 4, Section 8 text and the companion
  verifier `[B]`): the letter-count Bernstein exponent is `3n/(32L)`, not
  `3n/(8L)`; the budget line now uses `295.3125(u+2)` instead of
  `1181(u+2)`. Recorded output updated.
* **R-B2** (note Section 0): the phrasing of the `VERIFY_u` interface - the
  NP tag check of the one shared verifier is step 1 plus the shared core;
  steps 2-3 are `out_q`'s filter.
* Wording only: Corollary 3.2 at `2p = L`; the block form `D^s` in Theorem A's
  deterministic step; the header now points to this re-audit.

## 13. Exact verifier and recorded output

`python3 docs/research/verify_506_x10_pe16_reaudit.py` (about 6 seconds):

```
[A] from K: Pr[break|same]=29/300, Pr[break|diff]=871/900, gap=196/225
[B] E[br_p] and E[C_b] re-derived from the literal read law (96 break-rate cases)
[B] one-defect D_p=2 => mu_1 = 29/300 + 392/(225L) exactly
[C] acceptance + 1/(4L) deviation => |D_p-2| <= 675/784 < 1 => D_p=2
[C] D_p != 2: |E-mu_1| >= 196/(225L), and 559/900 > 1/2 => step 2 rejects
[D] Bernstein exponent = (n/4)^2/2/(nL/4+(n/4)L/3) = 3n/(32L), NOT 3n/(8L)
[D] sharper Var bound 19L/400 gives 75n/(314L); the crude L/4 bound gives 3n/(32L)
[D] n/(32L) >= (u+3)ln2 and 3n/(32L) >= (u+5)ln2 for u=3..59 (ln2<=7/10)
[E] vector level: s(e_a-e_b)=e_a'-e_b' with a!=b, a'!=b' forces s=1
[E] word level: every equal-count anagram match has s in {1,M-1} and S one-defect (1028 cases)
[F] exhaustive binary: D_p=2 + counts of a one-defect g => S one-defect (5008 cases)
[F] exhaustive ternary: D_p=2 + counts of a one-defect g => S one-defect (1590 cases)
[G] Lemma 0.1: repeated k-window found for k=9..15 on 462 (word,k) instances
[G] S_0=(A^19 C)^200 + C at 0: primitive, D_20=2, counts 3799/201, k*>=16
[G] D_16(S_0)=D_16(S_18), distinct classes, R1mult fails (A^8C x200), no G
[G] mhat_b(S_0)=(14/15)m_b+L/60; the old centre m_b rejects S_0 (|mhat-m|>1/4 for A,C)
[H] C_0 = 5*3.15e11 = 1.575e12; 3150(u+2) <= C_0*1e-8*u for u=3..59
[H] 3*2^-(u+2) = (3/4)2^-u <= 2^-u
[H] e^7 < 2000 => ln L > 7 (L>=2000) => L ln L >= 14000 > 4 => H_max <= L/2
[I] Monte Carlo (seed 506, n=4000) L=4 S=ACGT: corrected centre and break mean within 5 sigma; old centre rejected for 0 letters (evidence only)
[I] Monte Carlo (seed 506, n=4000) L=4 S=AAAA: corrected centre and break mean within 5 sigma; old centre rejected for 1 letters (evidence only)
[I] Monte Carlo (seed 506, n=4000) L=5 S=AACAC: corrected centre and break mean within 5 sigma; old centre rejected for 2 letters (evidence only)
[I] Monte Carlo (seed 506, n=4000) L=6 S=ACGTAC: corrected centre and break mean within 5 sigma; old centre rejected for 0 letters (evidence only)
all checks passed (23 recorded checks)
```

The `[I]` lines are Monte Carlo evidence (seeded, deterministic, but not a
proof); every other line is exact rational arithmetic. After R-B1 the
branch verifier `verify_506_x10_pe16.py` also passes and its recorded output
matches the note line for line.

## Ledger

- **Question.** Independent re-audit of the repaired `x10-pe16-506.md`
  break-rate slice `(P-sound)` certificate for `P \ E_16` at `B = L`,
  `L >= 2000`, `C_0 = c_q' = 1.575 x 10^12`, `O(nL)`, before merging into
  `optimal-noisy`.
- **Result.** PASS with repairs R-B1--R-B2. The break-rate mean
  `29/300 + 392/(225L)` and the `196/225` gap, the corrected letter-count
  centre `(14/15)m_b + L/60`, the acceptance arithmetic, the anagram case,
  the thresholds, the `O(nL)`/blindness accounting, Lemma 0.1, the `S_0`
  spot checks and the gap-map labels all check. The letter-count Bernstein
  exponent is `3n/(32L)`, not `3n/(8L)` (R-B1); with it the failure budget
  `3 * 2^{-(u+2)} <= 2^-u` still holds. R-B2 is the `VERIFY_u` wording.
- **Epistemic class.** Audit note: proof review plus exact finite checks and
  a labelled Monte Carlo sanity check. The general statements remain
  research proofs, not Lean-checked; the exhaustive searches and the
  simulation are evidence only.
- **Assumptions.** Exactly `eps = 1/20`; `B = L`, `L >= 2000`; imported
  audited notes at their scopes; four-letter alphabet; the shared
  `VERIFY_u` of Definition V.
- **Evidence.** Sections 2-9; my exact verifier (23 checks); exhaustive
  binary `L = 6..16` and ternary `L = 6..9` searches; the merged-note
  cross-checks.
- **Failed approaches.** Not applicable to a re-audit; the earlier failures
  (clean-count centre, `V != C => 2M` norm line, branch-local verifier) are
  recorded in the first audit and are repaired here.
- **Recommended next packet.** Extend the break-rate method to `U \ E_16`
  (isolated markers) by a marker-count test; try it on `T_16 \ E_16`;
  compose the branch into the `X10'` selector; `B > L`.
- **Branch and commit.** `research/506-s50-x10pe16reaudit-20261214`, based on
  `origin/research/506-s50-x10pe16audit-20261214` (`71c5aed3`) with
  `origin/optimal-noisy` (`3ab01f19`) merged; signed commits on the branch.
