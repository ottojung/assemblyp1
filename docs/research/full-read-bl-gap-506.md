# The `B = L` guard gap (BL-GAP): repaired reduction, a uniform fixed-span barrier with one explicit family, and what remains open (#506)

Status: **research note, route (b) of the packet; independently audited in
`full-read-bl-gap-audit-506.md` (`d5536005`): PASS with repairs. Theorem A
and Theorem C PASS; Theorem B PASS with one repair (in form (ii) a wrapping
shift can lift a span-`b` shape to span above `b`, so the per-summand appeal
to Lemma 4.2 needs the audit's four-case argument, which holds for
`L > 2b + 2`); the route-(c) reduction and the honesty of the conclusions
PASS; the verifier PASS with minor repairs**, session 49, 2026-12-11,
branch `research/506-s49-blgap-20261211`, base `origin/optimal-noisy` at
`914a27ed` (newest tip, pulled first; worktree created directly at this
tip).** This note proves (BL-GAP) false uniformly for every admissible
statistic in a precisely stated class (fixed-span local means, §3) with one
explicit family, closes the audit's small items used by the route (the
Lemma 4.1 constant `t = sqrt(2/m')` with `C0 = 128/c_*`, the `u`-quantifier,
the `n < L` guard, §2), proves the exact-match barrier (§4), and records
exactly what these negative results do and do not imply about `O(nL)` at
`B = L` (§5). No construction (a) and no non-mean guard (c) are claimed;
both remain open. No Lean, no merge, no manuscript or slide change. This
note does not solve milestone 2, does not discharge `X10'`, and claims no
general lower bound. Exactly `epsilon = 1/20`; no other noise rate.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2; exactly `eps = 1/20` symmetric substitution; primitive circular
singleton own-length `L`-spectrum fibre truths of unknown length
`h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads of
common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Sources read and used, at their audited statements unless flagged:
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md) (Definition P,
Definition V/`VERIFY_u`, `X10'`, yardstick `X5` items 1-4);
[full-read-pairwise-guard-506.md](full-read-pairwise-guard-506.md) with
[full-read-pairwise-guard-audit-506.md](full-read-pairwise-guard-audit-506.md)
(Theorem 1 pairwise transfer at `B = h`, Theorems 2-3, Lemma 4.1,
`(BL-GAP)`/`(GUARD_BL)` statements with the repairs listed below);
[full-read-coupled-guard-506.md](full-read-coupled-guard-506.md) with
[full-read-coupled-guard-audit-506.md](full-read-coupled-guard-audit-506.md)
(the exact `d_g` gaps, `T` not `WinSep`, the `WinSep`-conditional slice);
[full-read-blocks-abstain-506.md](full-read-blocks-abstain-506.md) with
[full-read-blocks-abstain-audit-506.md](full-read-blocks-abstain-audit-506.md)
(the `S_a` family at `L = 1600`, `h = 1601`; Theorem A PASS with the
cyclic-estimator and `x = 0` repairs; Claim 5 FAIL);
[full-read-length-guard-506.md](full-read-length-guard-506.md) with
[full-read-length-guard-audit-506.md](full-read-length-guard-audit-506.md)
(Lemma 4.2 marginal equality, Lemma 3.1 spike lemma, Theorem 3(a)
exact-match bound, Theorem 2 polynomial bounds
`N*(L+1,L,1/8) <= 36L^5`, `N*(2L,L,1/8) <= 160L^5`);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) with its audit
(Lemma 1.1: every length-`L` word has singleton own-length spectrum fibre;
`X5(3)` `B = L` scale);
[bounded-defect-all-lengths-506.md](bounded-defect-all-lengths-506.md) (§7,
the adjacent-length lower bound behind `X5(2)`, `c_B = 1/52500`);
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) with
[nstar8-audit-506.md](nstar8-audit-506.md) (Proposition 4.1 `p_S != p_T`
cross-length; invertibility of `K`).

Companion finite verifier:
[`verify_506_full_read_bl_gap.py`](verify_506_full_read_bl_gap.py)
(standard library only; exact `Fraction`/integer arithmetic except the block
labelled MONTECARLO, which is seeded corroboration only). Recorded output
is in §6 (60 checks).

Labels: **proved** (argument here), **imported** (proved in an audited note
named), **verified finite** (exact bounded computation, evidence only),
**open**.

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` (`a != b`),
`lambda = 14/15`. `D` is Bhattacharyya divergence. `g` is a length-`L`
candidate, `S` a longer truth (`h = |S| > L`), both in `C_506(L)`.
`gamma(g,S) = E_S[phi_g] - E_g[phi_g]` is the signed per-read mean gap.

- **Theorem A (repaired reduction; proved here, §2).** With the per-`u`
  (weak) form of `(BL-GAP)` of §1 — one absolute `c_* > 0` such that for
  every `L >= 2`, `u >= 3`, `g` of length `L`, `S` with `h > L`,
  `gamma(g,S) >= sqrt(c_* u / N*(h,L,2^-u))` for admissible `phi_{g,u}`
  (which may depend on `u`) — there is a worst-case `O(nL)` test
  satisfying (G-complete) and (G-sound, fixed candidate) with absolute
  `C_G, C0 = 128/c_*`, threshold `t = sqrt(2/m')`, and abstention guards
  `n < L` and `m' < 1`. This closes the three small items of the
  pairwise-guard audit §3: the absolute threshold constant, the `n < L`
  guard (plus the `m' < 1` guard), and the `u`-quantifier (the weak form
  is what the guard needs; the strong form implies it).
- **Theorem B (uniform fixed-span barrier; proved here, §3).** Fix
  `b >= 8`. For every `L > 2b+2`, with `T = A^{L-1}C` and the doubled
  truth `S_{L,b} = A^{2L-2-b} C A^b C`, **every** `[0,1]`-valued statistic
  of span `<= b` — single fixed shape or translation-averaged local mean,
  with arbitrary dependence on `(L,g,u)` and no computability assumed —
  has `gamma = 0` exactly. Hence `(BL-GAP)` is false uniformly over the
  whole class `F_b` (both quantifier versions, every `c_* > 0`) with the
  single explicit family `{(T, S_{L,b})}_{L > 2b+2}`. The barrier is sharp
  in span: at span `b+1` the shape laws already differ (the `(C,C)` lag-
  `(b+1)` pair, §3.5). A diagonal remark extends this to every span bound
  `s(L) < (L-2)/2`: only truly global statistics escape the doubled
  families.
- **Theorem C (exact-match barrier; proved here, §4).** For
  `phi_hit(y) = 1{y in W_g}`, `|gamma| <= L(19/20)^L` under every truth,
  so at `u = 3`, `gamma^2 N*(L+1,L,1/8)/3 <= 12L^7(19/20)^{2L} -> 0`
  (exact tail bound); `(BL-GAP)` fails on this singleton class along
  `L -> infinity` at fixed `u`.
- **Consequences (§5).** A failed class is not an impossibility proof for
  all algorithms (scope-lock rule): no `O(nL)` lower bound is proved, no
  general `(GUARD_BL)` refutation is claimed, and the unrefuted routes
  are listed exactly (global statistics, all-lag pairs inside the word
  budget, likelihood routes modulo `(O3)`, vector-valued and non-per-read
  guards, branch-specific abstention). The packet's route-(c) example (a
  count of reads a longer rival explains strictly better) is given its
  exact separation analogue `(COUNT-GAP)`: binary per-read events need the
  same normalized gap, so local events inherit Theorem B while global
  likelihood events need `(O3)` and stay open.

## 1. Setting and exact statements

Benchmark and scope lock as in
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
`C_506(L)` is the class of primitive circular words of length `h >= L`
with singleton own-length `L`-spectrum fibre. A read is a uniform-start
length-`L` window of `S` with each coordinate independently substituted
through `K`. `q_S(y) = (1/h) sum_r prod_i K(S_{r+i}, y_i)` is the read law.
Definition P and Definition V are as in composition3 §3.2 (audited):
(P-complete) on the home class at `N_q <= c_q N*`, (P-sound) against every
`S` with `|S| <= B` at `n >= C0 N*(B,L,2^-u)`. Every `B = L` branch proves
at best (P-complete) on a subclass and (P-sound) on the slice
`{|S| = L}`; the `|S| > L` part is open everywhere.

Imported yardstick (composition3 `X5`, audited): monotonicity in `B`;
`N*(B,L,2^-u) >= c_B B^4 u/L` for `B > L` (`c_B = 1/52500`);
`10^-8 L(u+ln L) <= N*(L,L,2^-u) <= 15000 L(u+ln L)`;
`N*(B,L,2^-(u+1)) <= 5 N*(B,L,2^-u)`. Imported polynomial upper bounds
(length-guard Theorem 2, audited): `N*(L+1,L,1/8) <= 36L^5`,
`N*(2L,L,1/8) <= 160L^5`. The general uniform upper bound `X5(5)` remains
open and is not used.

### 1.1 Admissible statistics and the `u`-quantifier

**Definition (admissible; repaired quantifiers).** For each `L >= 2` and
each `g` with `|g| = L`, an admissible statistic is a deterministic
`phi_{g,u} : Sigma^L -> [0,1]`, computable in worst-case `O(L)` word
operations per read after `O(L^2)` preprocessing in `g`, uniformly in
`(g,u)`. Two versions:

- **(weak, per-`u`)**: `phi` may depend on `u` (the branch is run at a
  given `u`, and the guard of Lemma 4.1 only needs the gap at that `u`);
- **(strong)**: one `phi_g` works for every `u` simultaneously (the form
  stated in the pairwise note).

The strong form implies the weak form. The pairwise-guard audit (§3.1)
flags this order: the note as written demands the strong form, which is
sufficient but strictly stronger than what the branch needs. All
reductions below use only the weak form; all refutations below defeat
both (Theorems B-C give `gamma = 0` or `gamma -> 0` with constants
independent of `u`, and Theorem B holds for `u`-dependent `F` too).

### 1.2 `(BL-GAP)` and `(GUARD_BL)`

**`(BL-GAP)` — weak form (the exact open statement used here).**
*There exist an absolute `c_* > 0` and admissible `phi_{g,u}` such that
for every `L >= 2`, `u >= 3`, `g in C_506` with `|g| = L`, and
`S in C_506` with `h = |S| > L`:*
```
gamma(g,S) := E_S[phi_{g,u}] - E_g[phi_{g,u}] >= sqrt(c_* u / N*(h,L,2^-u)).
```
*The strong form replaces `phi_{g,u}` by one `phi_g` for all `u`.*
By Theorem 1 of the pairwise note (imported, audited PASS), the oracle
pairwise test separates every such pair at `6 N*(h)`; `(BL-GAP)` is the
candidate-only `O(nL)` analogue. It is sufficient, not claimed necessary,
for `(GUARD_BL)` (Theorem A).

**`(GUARD_BL)` — general-test form (imported from the pairwise note
§§1/7).** *There exist absolute `C_G, C0` and a worst-case `O(nL)`
randomized test `Psi(Y,g,u)`, `|g| = L`, with:*
- *(G-complete) if `|S| = L`, `g` a rotation of `S`, and
  `n >= C_G L(u + ln L)`, then `Pr[Psi accepts] >= 1 - 2^-u`;*
- *(G-sound, fixed candidate) if `|S| = h > L`, `B >= h`, and
  `n >= C0 N*(B,L,2^-u)`, then `Pr_S[Psi accepts g] <= 2^-u`.*

`h` enters only through the promise `n >= C0 N*(h) <= C0 N*(B)` by
monotonicity; thresholds below depend only on `(n,L,u,g)`.

### 1.3 The `S_a` family (context, correctly stated)

The blocks-branch family is `S_a = A^a C^{975} A^{423-a} G^{203}`,
`200 <= a <= 223`, at `L = 1600`, `h = 1601` (four blocks, not
`A^a C^{L-a}`), with wrong candidate
`g_a = A^a C^{974} A^{423-a} G^{203}`. Imported status (blocks-abstain
note with its audit): Theorem A (ACAG not (P-sound) at any `C0`) PASS
with repairs — the spectrum population must be the branch's
cyclic-estimator mean `(651184,1547192,311992)/1601` (not the
`lambda`-model), the grid must include the `x = 0` lag, concentration
repaired at fixed `L`; Claim 5 (parse identity satisfiable for every
four-block truth with `|S| < 64L/61`) FAILS, with counterexample
`A^{211}C^{589}A^{212}G^{589}` at `h = 1601`. Used here only as context
for §5 (the blocks rounded statistics have zero population-rounding gap
on `S_a`); nothing in §§2-4 depends on it.

## 2. Repaired reduction: `(BL-GAP)` implies `(GUARD_BL)`

**Theorem A (Lemma 4.1 with the audit's repairs; proved here).**
*Assume the weak `(BL-GAP)` with constant `c_* > 0`. Then `(GUARD_BL)`
holds with `C0 = 128/c_*` (and any `C_G >= 1`), via the test below with
threshold `t = sqrt(2/m')` and abstention guards `n < L`, `m' < 1`.*

*Test.* Given `(Y_1..Y_n, g, u)`: if `n < L`, abstain (reject). Else do
`O(L^2)` preprocessing in `g` (admissible, and `O(L^2) <= O(nL)` since
`n >= L`). Split the reads into `nb = u+1` blocks; in each block take
`m' = floor(n/(u+1))` fresh test reads and `m'` simulated reads from
`q_g` (uniform window of `g`, then the channel; exact uniform words),
compute the means `Dbar`, `Ehat` of `phi_{g,u}`, and accept the block
iff `Dbar <= Ehat + 2t` with `t = sqrt(2/m')`. If `m' < 1`, abstain.
Take the strict-majority vote over blocks. Work per block is `O(m'L)`
statistic plus `O(m'L)` simulation; total `O((u+1)m'L) <= O(nL)` plus
`O(u) <= O(n)` blocking overhead (guards give `n >= u+1` whenever the
test runs). The test uses only `(n,L,u,g)`; `h` is never estimated.

*Proof.* If both means are within `t` of their expectations and
`gamma >= 4t`, then `Dbar - Ehat >= gamma - 2t >= 2t`, so a wrong block
acceptance forces a deviation `>= t` in one of the two means. One-sided
Hoeffding for `[0,1]` variables gives deviation probability
`<= e^{-2m't^2} = e^{-4}` per mean, hence per-block wrong acceptance
`<= 2e^{-4} < 1/20` (exact: `e > 163/60 > 27/10` by the first six terms
of `e = sum 1/k!`, and `2(10/27)^4 = 20000/531441 < 1/20` since
`400000 < 531441 = 27^4`; verifier block A1).

Soundness: under `S` with `h > L`, `gamma >= 4t` holds at
`n >= C0 N*(B) >= C0 N*(h)` because
`gamma^2 m' >= (c_* u/N*(h)) (n/(2(u+1))) >= c_* C0 u/(2(u+1))
>= (3/8) c_* C0 = 48 >= 32 = 16C` with `C = 2`, i.e.
`gamma^2 >= 32/m' = 16 t^2` (using `floor(x) >= x/2` for `x >= 1`,
i.e. `m' >= 1`, and `u/(u+1) >= 3/4` for `u >= 3`; verifier A4-A6).
Strict majority over `nb = u+1` blocks with per-block error
`p <= 2e^{-4} < 1/20` fails with probability at most
`(4p(1-p))^{nb/2} <= (19/100)^{nb/2} <= 2^{-nb} <= 2^{-u}`
(exact: `4(1/20)(19/20) = 76/100 <= 1/4`, i.e. `76 <= 100`; the
`D(1/2||1/20) >= ln 2` form is `(1/2)ln(100/19) >= ln 2`, i.e.
`100 >= 76`; verifier A2-A3). Monotonicity gives
`N*(B) >= N*(h)`, so the `B`-blind promise suffices.

Completeness: under a rotation of `g` both means share one expectation;
rejection needs `Dbar - Ehat > 2t`, hence one deviation `> t`, same
`2e^{-4}` bound and majority lift. The scale
`n >= C_G L(u + ln L) >= L` (since `u >= 3 > 1`, `ln L >= 0`) keeps the
`n < L` guard inactive, and
`L(u + ln L) >= u+1` (verifier A7, via `ln L >= ln 2 > 2/3`, the latter
from the first term of the all-positive series
`ln 2 = 2·atanh(1/3)`) keeps
`m' >= 1`. `[]`

Remarks. (i) The displayed `t = sqrt(8(u+3)/m')` of the pairwise note
would need `C0 >= 256(u+3)(u+1)/(c_* u)`, unbounded in `u` (audit §3.2,
verified there); the absolute `t = sqrt(2/m')` above with
`C0 = 128/c_*` closes uniformly — this is the audit's repair, re-derived
here with an explicit block construction. (ii) Only the weak per-`u`
form is used: at exponent `u` the test uses `phi_{g,u}` at that `u`.
(iii) The `n < L` guard costs nothing at either scale (soundness:
rejection is safe; completeness: the scale exceeds `L`).

## 3. Uniform fixed-span barrier: one family defeats every local statistic

### 3.1 The class `F_b`

Fix an integer `b >= 0`. A family `phi = {phi_{g,u}}` (all `L >= 2`,
`g` of length `L`, `u >= 3`) is in **`F_b`** if for each `(L,g,u)`
(with `L > b`) there are a fixed shape `O` (offsets, `span(O) :=
max O - min O <= b`) and an arbitrary `F : Sigma^O -> [0,1]` (which may
depend on `(L,g,u)`; no computability assumed) with either

- (i) **single-shape:** `phi_{g,u}(y) = F(y|_O)` (O at a fixed position);
  or
- (ii) **translation-averaged local mean:**
  `phi_{g,u}(y) = (1/L) sum_{j=0}^{L-1} F((y_{j+o})_{o in O})`
  (indices mod `L`).

Both are `[0,1]`-valued. Form (ii) contains letter means, `k`-mer
frequency means (`k <= b+1`), fixed-lag pair means (lag `<= b`),
span-`<=b` pattern means; form (i) contains fixed-position evaluations.
Every admissible member (finite-table `F`, `O(L)` per read) is included,
but the refutation below needs no computability hypothesis.

### 3.2 The doubled family

For `b >= 8` and `L > 2b+2` put `a = 2L-2-b`,
`S_{L,b} = A^a C A^b C` (length `2L`) and `T = A^{L-1}C` (length `L`).
Imported (length-guard §4.1, audited PASS): both words are in
`C_506(L)`. Imported (coupled-guard §3, audit PASS): `T` is not
`WinSep` (minimum window distance `2`; verifier B11 spots `L = 30`).
Length-`L` windows of `S_{L,b}` have `C`-counts
`n_0 = n_2 = L-b-1` (zero resp. two `C`'s), `n_1 = 2b+2` (one `C`)
(verifier B4 at `(30,8)`; all-`L` proof imported).

### 3.3 Shape-marginal equality (imported) and the channel step

**Imported (length-guard Lemma 4.2, audited PASS).** *For every pattern
`P` on offsets `O` with `span(O) <= b`, the normalized clean pattern
frequencies in `S_{L,b}` and `T` are equal. Hence their noisy read
marginals on every coordinate set of span `<= b` are equal. In
particular `k`-mer laws agree for `k <= b+1`, and pair marginals agree
at every lag `d != b+1` (they differ at `d = b+1`).*

The second sentence is one line: the channel acts coordinate-wise and
identically, so `L_S(Y|_O) = K^{tensor O}(clean_{S,O}) =
K^{tensor O}(clean_{T,O}) = L_T(Y|_O)` whenever the clean shape laws
coincide. Verifier B6-B9 rechecks the `9`-mer laws, all pair lags, and
all `1924` span-`<=8` size-`<=3` anchored pattern laws at `(L,b) =
(30,8)` by exact counting.

### 3.4 Theorem B (proved here)

**Theorem B.** *Fix `b >= 8`. For every `L > 2b+2`, every
`phi in F_b` (both forms, any `F`, any `u`) satisfies
`E_{S_{L,b}}[phi] - E_T[phi] = 0` exactly. Hence `(BL-GAP)` — weak and
strong, for every `c_* > 0` — is false uniformly over `F_b`, witnessed
by the single explicit family `{(T, S_{L,b})}_{L > 2b+2}`.*

*Proof.* Form (i): the laws of `Y|_O` under `S` and `T` are exactly
equal (§3.3), so `E_S[F(Y|_O)] = E_T[F(Y|_O)]` for every `F`. Form (ii):
for each shift `j`, the clean law of the shape at read position `j` is
the uniform-start average over starts `r+j`, i.e. the same shape law
(`r` uniform implies `r+j` uniform), so each summand has equal means
under `S` and `T` by §3.3, and the average does too. Thus `gamma = 0`,
so `gamma^2 N*/u = 0 < c_*`. The argument uses no computability and no
`u`-uniformity of `F`: it defeats the weak form a fortiori. `[]`

Mechanism (imported, coupled-guard §3.3): the `n_0 = n_2` zero-`C` and
two-`C` windows contribute mean advantages `~-14/15` and `~+14/15` that
cancel; only exponentially rare noise events break the tie — invisible
to every span-`<=b` marginal.

### 3.5 The barrier is sharp in span

At span `b+1` the shape laws already differ: the `(C,C)` lag-`(b+1)`
clean frequency is `1/(2L)` in `S_{L,b}` (the short spacing; the long
one `a+1 > L` is out of range) and `0` in `T` (length-guard Lemma 4.2
proof; verifier B7/D1 at `(30,8)`: `1/60` vs `0`). By invertibility of
`K` (nstar8 Proposition 4.1, audited), the noisy span-`(b+1)` marginals
differ too, so some span-`(b+1)` statistic separates in mean. The class
`F_b` is therefore the largest fixed-span class this family defeats —
but `b` is arbitrary subject to `8 <= b < (L-2)/2`.

**Diagonal remark (proved here).** Let `s(L)` satisfy
`8 <= s(L) < (L-2)/2` for all large `L`, and let `phi` be a statistic
whose span at read length `L` is `<= s(L)`. Then the pointwise family
`(T, S_{L,s(L)})` gives `gamma = 0` at every large `L` (same proof).
Hence no statistic of span bounded by any such `s` — however fast
`s(L)` grows — can satisfy `(BL-GAP)`; a satisfying statistic would have
to be truly global (span `>= (L-2)/2`) at arbitrarily large `L`. The
packet's route (a) ("uniformly over non-`WinSep` candidates") therefore
cannot be discharged by any local statistic: `T` is non-`WinSep` and is
the candidate defeated here.

## 4. Exact-match barrier

**Theorem C (proved here).** *For `phi_hit(y) = 1{y in W_g}`,
`|gamma| <= L(19/20)^L` under every truth, so `(BL-GAP)` fails on the
singleton class `{phi_hit}`.*

*Proof.* Under every truth law, each window `w` has
`q(w) <= (19/20)^L` (every channel factor is at most `19/20`), so both
per-read means are `<= L(19/20)^L` (imported length-guard Theorem 3(a)
proof, audited). Hence `|gamma| <= L(19/20)^L`: either `gamma < 0`
(sign fails) or `0 <= gamma <= L(19/20)^L`. At `u = 3` (one fixed `u`
suffices to break the universal quantifier),
`gamma^2 N*(L+1,L,1/8)/3 <= 12 L^7 (19/20)^{2L} =: a_L` via the imported
`N*(L+1,L,1/8) <= 36L^5`. Now `a_{L+1}/a_L = (1+1/L)^7 (19/20)^2
<= (101/100)^7 (19/20)^2 =: qbar < 1` for all `L >= 100` (exact:
verifier C1-C2), and `a_2000 < 10^-50` (exact, C3); so
`sup_{L >= 2000} a_L <= a_2000`, and for every `c_* > 0` the gap
inequality fails at large `L`. `[]`

## 5. What this does and does not imply about `O(nL)` at `B = L`

**Does.**
- (i) Route (a) cannot be discharged by any fixed-span local-mean
  statistic (Theorem B) nor by exact-match counts (Theorem C) — added to
  the pairwise note's list (nearest-window mean, fixed-order/span
  marginals, inverse-law forms, blocks rounded statistics).
- (ii) The packet's route-(c) example inherits an exact separation
  analogue. For a binary per-read event `E_g` (e.g. "a fixed rival
  explains the read strictly better" evaluated at a fixed position or
  averaged), put `beta_S = Pr_S[Y in E_g]`, `beta_g = Pr_g[Y in E_g]`:
  ```
  (COUNT-GAP)  (beta_S - beta_g)^2 N*(h,L,2^-u)/u >= c > 0,
  ```
  proved sufficient for a thresholded-count guard by the same Hoeffding
  + majority argument as Theorem A (with `phi = 1_{E_g}`). Hence every
  *local* count event (span-`<=b`) has `beta_S - beta_g = 0` on the
  doubled family and is already refuted; a *global* likelihood-count
  event `{q_R > q_g}` is not refuted here — but evaluating `q_R` per
  read in `O(L)` is exactly the open interface `(O3)` (middle-band
  certified audit §6.5, imported). So (c) with binary per-read events is
  no more general than (b) in separation terms; genuinely new routes
  must use joint-read, multi-threshold, or variance-based statistics.
- (iii) The quantifier lesson: refuting `(BL-GAP)` needs only one fixed
  `u` (Theorem C at `u = 3`), while satisfying it needs every `u` —
  whereas Theorem B's `gamma = 0` is stronger (all `u`, `u`-dependent
  `F` allowed).

**Does not.**
- (i) No impossibility proof for all algorithms: a failed class is a
  failed construction, not a lower bound (scope-lock rule). Unrefuted:
  truly global span-`>=(L-2)/2` statistics, all-lag pair statistics
  (excluded here only by the `O(nL)` per-read budget — the doubled family
  *is* detected at lag `b+1`), likelihood routes modulo `(O3)`,
  vector-valued goodness-of-fit statistics, branch-coupled tests that
  are not candidate-only means, and branch-specific abstention (e.g.
  the blocks open repair of §5.3 of the blabst note).
- (ii) No general `(GUARD_BL)` refutation and no `O(nL)` lower bound:
  the word-RAM convolution obstruction for exact likelihood evaluation
  remains a labelled conjecture in the sources, repeated here as
  conjecture, not theorem.
- (iii) Milestone 2 / `X10'` status unchanged: still open; the
  composition stays conditional (composition3 Theorem 3.1'').
- (iv) The `S_a` refutation of the blocks branch keeps its audited scope
  (Theorem A with the cyclic-estimator and `x = 0` repairs; Claim 5
  FAIL); it is neither strengthened nor weakened here.

## 6. Finite verifier

`python3 docs/research/verify_506_full_read_bl_gap.py` (standard library
only). Blocks: [A] Lemma 4.1 constants and guards (exact); [B] doubled
family at `(L,b) = (30,8)` (exact counting); [C] exact-match tail
(exact); [D] lag-`9` tightness (exact); [E] MONTECARLO seeded
corroboration (labelled, load-bearing for nothing). Recorded output
2026-12-11 (all lines):

```
[ok] A1: 27^4 = 531441 > 400000 = 40*10^4, so 2e^-4 < 1/20 (exact)
[ok] A2: 100 >= 76, so D(1/2||1/20) = (1/2)ln(100/19) >= ln 2 (exact)
[ok] A3: 4*1*19 = 76 <= 100, so (4p(1-p))^{nb/2} <= 2^{-nb} (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 3 (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 4 (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 5 (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 6 (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 10 (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 100 (exact)
[ok] A4: u/(u+1) >= 3/4 at u = 1000 (exact)
[ok] A5: floor(x) >= x/2 at x = 1 (exact)
[ok] A5: floor(x) >= x/2 at x = 3/2 (exact)
[ok] A5: floor(x) >= x/2 at x = 7/2 (exact)
[ok] A5: floor(x) >= x/2 at x = 100/3 (exact)
[ok] A5: floor(x) >= x/2 at x = 5000/7 (exact)
[ok] A6: C0 chain (3/8)*128 = 48 >= 32 = 16*C at C = 2 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 2, u = 3 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 2, u = 4 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 2, u = 10 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 2, u = 100 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 3, u = 3 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 3, u = 4 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 3, u = 10 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 3, u = 100 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 5, u = 3 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 5, u = 4 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 5, u = 10 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 5, u = 100 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 10, u = 3 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 10, u = 4 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 10, u = 10 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 10, u = 100 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 100, u = 3 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 100, u = 4 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 100, u = 10 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 100, u = 100 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 1600, u = 3 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 1600, u = 4 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 1600, u = 10 (exact)
[ok] A7: L*(u+2/3) >= u+1 at L = 1600, u = 100 (exact)
[ok] B1: S has length 2L = 60 (exact)
[ok] B2: S is primitive, 60 distinct rotations (exact)
[ok] B3: T is primitive, 30 distinct rotations (exact)
[ok] B4: S window C-counts {0:21, 1:18, 2:21} (exact)
[ok] B5: T windows all have exactly one C (exact)
[ok] B6: 9-mer laws agree: every S 9-mer count is twice the T count
[ok] B7: pair (C,C) lag 9 differs: S 1/60 vs T 0 (exact)
[ok] B8: pair (C,C) lags agree (= 0) at all d in 1..29 except d = 9
[ok] B9: all 1924 span-<=8 size-<=3 pattern laws agree (exact)
[info] S run blocks (exact): ['AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA', 'C', 'AAAAAAAA', 'C', 'AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA', 'C']
[ok] B10: S is four-block A^50 C A^8 C up to rotation (exact)
[ok] B11: T min window distance 2 < 11 = 2L/5-1 (exact)
[ok] C1: uniform ratio bound qbar < 1 (exact)
[ok] C2: ratio a_{L+1}/a_L < 1 at L = 100 (exact)
[ok] C2: ratio a_{L+1}/a_L < 1 at L = 200 (exact)
[ok] C2: ratio a_{L+1}/a_L < 1 at L = 500 (exact)
[ok] C2: ratio a_{L+1}/a_L < 1 at L = 1000 (exact)
[ok] C2: ratio a_{L+1}/a_L < 1 at L = 2000 (exact)
[ok] C3: a_2000 < 10^-50 (exact)
[ok] D1: S per-window lag-9 (C,C) mean 21/60, T 0 (exact)
[info] MONTECARLO C-fractions: S 0.04809 T 0.04735 (seeded, corroboration)
[ok] E: MONTECARLO local-mean gap < 0.01 (seeded corroboration)
OK: 60 full-read-bl-gap checks passed
```

The computations are evidence for the finite instances; the
all-parameter statements are the proofs and imports cited.

## 7. Limitations

- Theorem B defeats the class `F_b` (fixed span `b`), not all admissible
  statistics; statistics of span growing past every `s(L) < (L-2)/2`,
  global minima (`d_g`-type, already refuted separately), likelihood
  statistics, and vector-valued guards are outside the class and not
  refuted here.
- Theorem C fixes `u = 3`; it breaks the universal `u`-quantifier but
  says nothing about fixed-`L` large-`u` behaviour (where `N*` upper
  bounds at `2^-u` are unavailable — only the `u = 3` polynomial bounds
  are imported).
- `(COUNT-GAP)` sufficiency is the Theorem A argument with
  `phi = 1_E`; global likelihood-count events additionally need `(O3)`.
- The `S_a` items, the `WinSep` slice, and the yardstick bounds are used
  strictly at their audited scopes; the verifier's finite spots do not
  prove the all-`L` imports.
- Small-`L` edge cases (`L <= 2b+2` for Theorem B) are outside the
  family range; `(BL-GAP)` quantifies over all `L >= 2`, and the family
  covers all large `L`, which suffices for refutation.

## Ledger

- **Question.** The packet's BL-GAP question: (a) construct an admissible
  `O(nL)` statistic meeting (BL-GAP) uniformly over non-`WinSep`
  length-`L` candidates (with the audit's repaired threshold
  `t = sqrt(2/m')`, `C0 = 128/c_*`, `n < L` guard, quantifier order), or
  (b) prove (BL-GAP) false uniformly for an explicit admissible class
  with an explicit family (stating exactly what follows for `O(nL)` at
  `B = L`), or (c) attack (GUARD_BL) directly with a non-mean `O(nL)`
  statistic.
- **Result.** Route (b), with the small items closed. Theorem A
  re-derives Lemma 4.1 with `t = sqrt(2/m')`, `C0 = 128/c_*`, the
  `n < L` (+ `m' < 1`) guards, and the weak per-`u` form (strong implies
  weak). Theorem B: every span-`<=b` local statistic (single-shape or
  translation-averaged, arbitrary `F`, any `u`) has exactly zero gap on
  the single explicit doubled family `(T, S_{L,b})`; sharp at span
  `b+1`; diagonal extension to every span bound `s(L) < (L-2)/2`.
  Theorem C: exact-match counts fail along `L -> infinity` at `u = 3`.
  Route (c)'s binary-event example collapses to the (COUNT-GAP) analogue
  of (BL-GAP) — local events already refuted, global ones need `(O3)`.
  Routes (a) and general (c) stay open; no impossibility claimed.
- **Epistemic class.** Analytical proofs from audited imports (Theorems
  A-C derivations) + exact bounded computation (60 checks; floats only
  in the labelled MONTECARLO block). No Lean, no milestone claim.
- **Assumptions.** #506 scope lock; exactly `eps = 1/20`; Definition P/V
  with `N*` comparator knowing `B` not `h`; audited `X5` items 1-4, the
  audited polynomial bounds at `B <= 2L` (`u = 3`), audited Lemma 4.2 /
  spike / exact-match / membership / `WinSep` facts at their scopes;
  standard Hoeffding/Chernoff inequalities as stated.
- **Evidence.** Proofs in §§2-4; `verify_506_full_read_bl_gap.py`
  (60 checks: Lemma constants, `(30,8)` doubled-family exact counts,
  exact-match tail, lag-9 tightness, seeded corroboration).
- **Failed approaches.** The pairwise note's `t = sqrt(8(u+3)/m')`
  (needs `C0` unbounded in `u` — repaired, not reused). A finite fibre
  spot via distinct `(L-1)`-mers at `(30,8)` (false: `A`-runs exceed
  `L-1`; replaced by the run-structure spot with fibre imported).
  Treating route-(c) counts as more general than means (they need the
  same normalized gap for binary events). Claiming the `S_a` family as
  `A^a C^{L-a}` (it is the four-block family; stated correctly here).
- **Recommended next packet.** Independent audit of this note
  (especially the Theorem A constant chain, the form-(ii) reindexing
  step, and the Theorem C tail bound). Then either (i) construct a
  truly global admissible `phi_g` for route (a) (span `>=(L-2)/2`
  somewhere is necessary against doubled families); or (ii) attack
  (GUARD_BL) with a non-per-read-mean `O(nL)` statistic, stating its
  exact separation analogue; or (iii) resolve `(O3)` for
  branch-produced length-`L` candidates for the likelihood-count route.
- **Branch and commit.** `research/506-s49-blgap-20261211`; this note
  and `verify_506_full_read_bl_gap.py` are committed on it (signed
  commits in the branch history). Not merged.
