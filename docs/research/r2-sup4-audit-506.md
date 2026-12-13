# Independent audit of the sup4 assignment, mass and boundary note (#506 milestone 2, exactly `epsilon = 1/20`)

Status: **independent audit.** Session 50, 2026-12-13, branch
`research/506-s50-sup4audit-20261213`, based on
`origin/research/506-s50-sup4-20261212` (`521701df`). I wrote neither the
audited note nor its verifier. Audited objects:
[r2-sup4-506.md](r2-sup4-506.md) and
[verify_506_r2_sup4.py](verify_506_r2_sup4.py) at `521701df`. Exactly
`epsilon = 1/20` symmetric substitution throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion.
**`(SUP')` on all of `R2_open`, `(PSOUND)`, `X8'` and milestone 2 remain
open.**

Audit verifier:
[verify_506_r2_sup4_audit.py](verify_506_r2_sup4_audit.py) (standard
library and `Fraction` only; 153 exact checks; no floating point in any
assertion; no randomness). Run
`python3 docs/research/verify_506_r2_sup4_audit.py`.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution,
primitive circular singleton own-length `L`-spectrum fibre truths of
unknown `h >= L >= 2`, branching allowed, `n` iid uniform-start oriented
reads of common length `L`, the estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

What I read: the note and verifier above; on `origin/optimal-noisy`
(`1cb7e820`) the repaired [r2-sup3-506.md](r2-sup3-506.md) and its
independent audit/re-audit `r2-sup3-audit-506.md`,
`r2-sup3-reaudit-506.md`; [composition3-promise-506.md](composition3-promise-506.md)
for `X5(2)`; the audited `x8-route-506.md` and `x8-route-audit-506.md` for
the `theta_C` rescaling and the debiasing; [r2-sup2-506.md](r2-sup2-506.md)
with [r2-sup2-audit-506.md](r2-sup2-audit-506.md). Sup5 and sup6 were
consulted only for the supersession question of Sec. 9 (not audited).

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | The assignment algorithm and its correctness on the classes claimed | **FAIL.** The uniqueness half (Lemma 2.1) is correct. The existence half (Lemma 2.2(1)) is **false**: the `D1+1` blocks of length `L-D1` do not partition the `L` positions, and one mismatch at position `D1` lies in every block, so a read with `s = 1 <= D3` can be unassigned (exact counterexample, Sec. 2.2). The misassignment threshold (Lemma 2.2(2)) is also wrong: the proof gives `s >= tau-2-D1`, not `tau/2` (Sec. 2.3), and the shipped verifier checks `tau-D1 >= tau/2`, a different inequality. |
| 2 | Worst-case `O(nL)` running time including preprocessing and output | **FAIL (repairable).** The note's own text says FKS construction is "`O(hL)` expected", and the `2^61`-bit polynomial hash does not give failure `2^-u/10` for the allowed `n` (`nL^2 > 2^61 2^{-u}/10` already at `n = 10^12`, `L = 400`, `u = 3`). Exact (not hash) block comparison costs `O(L)` per lookup, i.e. `O(nL^2)`. The assignment over all `n` reads in each of `nb = u+1` blocks is `O(nuL)`, not `O(nL)`; using the block's `n_b` reads instead changes the mass scale from `n` to `n_b` (Sec. 3). |
| 3 | The mass estimate and its tail bound | **FAIL.** Lemma 3.1's lower bound `E X_i >= theta_C(1-p0)` rests on the false Lemma 2.2(1). The guaranteed lower bound is `theta_C (19/20)^L` (`s = 0` is always assigned), which is `< 10^-8`, not `> 1/2`; the resulting negative bias is at least `theta_C/2`, not `(q+p0)/(1-p0) < 10^-13` (Sec. 4). The upper side `E X_i <= theta_C + q` is correct. |
| 4 | Every finite claim | **PASS with repairs.** The shipped verifier reproduces exactly (128 checks). Its table is exact for its own conventions. But Block B checks `tau-D1` instead of `tau-2-D1`; Block D's "monotonicity" grid does not reach `B*` on several rows; Block D's `ln(768) > 6` uses the upper bound; Block F's spurious entry has `m_w = 0`, outside Lemma 6.5's `Ahat = A_S`. |
| 5 | The exact `(I)` boundary | **FAIL.** The table reproduces, but it is not the boundary of the displayed `(I_ass)` (the verifier uses `ln((2k+2)hL*1000)`, the display `ln(4hL/1000)`), not the boundary of the predicate Theorem 5.1 needs (`eps = 2^-u/4`, mass `ln 2^{u+3}`), and not of the procedure (no `(DET)`, `(MAR)`, guard or `Bcap_eff` check; five rows have `h = L`, outside `R2`). "Holds for `B >= B*`" is false: at `(400,10^4,2)` it holds at `B* = 511011` and fails at `B = 2*10^7 < Kguard(400)` (Sec. 6). Proposition 6.1 is true but its displayed constant is off by a factor 2 and its `p0 < 1/2` is only finitely checked (both repaired below). |
| 6 | Imports used only at audited scope; conditional assumptions labelled with true status | **PASS with repairs.** Labels are honest but stale (sup3 is now audited and repaired), and Theorem 5.1 omits the guard restriction of sup3 Theorem 7.1 and uses `Bcap` where the procedure uses `Bcap_eff = min(Bcap,Kguard)`. The `c_G`/`M_G` distinction of sup3's repair R8 is dropped (Sec. 7). |
| 7 | Whether the conclusions overstate | **FAIL.** Verdict (i) "DONE" for the assignment and the title's "component-mass gap closed" are not supported (Secs. 2-4). The claim that the diagonal failure is "entirely the proportion term" is a scaling artifact: `|thetahat_w - theta_w|` carries a factor `theta_C = |G|/h`, and after the audited `theta_C` rescaling the predicate **holds** at `(400,400,400,2)` (Sec. 5). The large-`h` obstruction is attributed to `q` while the binding term there is the contamination `gamma` (Sec. 5.2). |
| 8 | Superseded by / contradicts sup6 | **Superseded in its obstruction conclusions, not contradicted in its formal statements** (Sec. 9): sup6's per-coordinate variance bound and `theta_C` rescaling replace the hard-assignment bias and the unscaled proportion term; sup6's `(DET)` failing instance at `(400,800,800,2)` is exactly the kind of point the sup4 table evaluates without checking. Sup4's Proposition 6.1 and sup6's `L_cross = 715` concern different ranges (`|G| in {2,3}` vs `M_G = floor(h/2)`) and do not contradict each other. |

Headline: **I found exact counterexamples to two of the three assignment
lemmas and to the mass lower bound.** The uniqueness argument and the
upper side of the mass tail survive; the claimed all-read assignment,
the `n`-scale mass and the exact boundary as stated do not.

## 1. Method

Every numeric assertion below is recomputed in
[verify_506_r2_sup4_audit.py](verify_506_r2_sup4_audit.py) from the
definitions in the note (channel `K`, `tau = 8L/25-1`, `D1`, `D3`, the
exact binomial tails, the exact predicate with rational logarithm and
square-root bounds). I use `sqrt(a)+sqrt(b) <= d` iff `4ab <= (d^2-a-b)^2`
and `d^2 >= a+b`, and `ln 2 in [2/3,7/10]`, `2(y-1)/(y+1) <= ln y <= y-1`.
All Hamming-distance counterexamples are explicit words over a two-letter
alphabet, which is a sub-case of the DNA alphabet. Source facts (audited
imports), conjectures, finite computations and proofs are kept distinct;
the finite computations are evidence unless a general argument is given.

## 2. The assignment

### 2.1 Uniqueness: PASS

Lemma 2.1 is correct: if two distinct representatives each share some
block with `Y`, then `d(Y,w0) <= D1` and `d(Y,w0') <= D1`, so
`d(w0,w0') <= 2D1 < tau` because `D1 = floor((tau-1)/2)`, contradicting the
pairwise separation `>= tau` of distinct components. The key may be
`(j, block)` or just the block: the argument does not use the block index.

### 2.2 Existence: FAIL

The note's Lemma 2.2(1) says: if `s <= D3` then `Y` is assigned to `G`
("split the `L` positions into the `D1+1` blocks: with at most `D1`
mismatches, one block is exact, by pigeonhole"). But the blocks
`[j, j+L-D1)` for `j = 0..D1` are **not a partition**: their total length
is `(D1+1)(L-D1)`, which is `21568` at `L = 400`, against `L = 400`. A
mismatch at position `D1` lies in every block, since
`j <= D1 <= j+L-D1-1` for all `j` (verified exactly for `L in {400,1000}`).

Exact counterexample (`L = 400`, `w0 = A^{400}`,
`Y = A^{63} C A^{336}`, a single substitution at position `63 = D1`):
`s = 1 <= D3 = 61`, yet no block of `Y` equals the corresponding block of
`w0` (verifier Block B3). With one component, `Y` is left **unassigned**,
so the claim "assigned to `G`" is false. The same happens in the shipped
verifier's own finite analogue if one tests `s = 1` instead of `s = 0`
(it only tests `s <= D3s = 0`, so it cannot see this).

The correct guaranteed statement is only `s = 0`: a read with no
substitution matches every block. Reads with `s > 0` match when the
mismatch positions miss some block, which is not covered by `s <= D3`.

### 2.3 The misassignment threshold: FAIL

Lemma 2.2(2) claims a misassignment needs `s >= tau/2`, and its proof says
`d(w0,w0') <= (s+2)+D1` together with `d(w0,w0') >= tau`, hence
`s >= tau-2-D1 >= tau/2`. The last inequality is **false**:
`tau-2-D1 < tau/2` always (because `D1 > tau/2 - 3/2`); at `L = 400` it is
`62 < 63.5`. The shipped verifier checks `tau-D1 >= tau/2` (true), not
`tau-2-D1 >= tau/2`.

Exact counterexample (`L = 400`, verifier Block B5): with `X` of 63
positions and `Z` of 337,

```
w0' = 0^400,
Y   = 1^{63} 0^{337},                  d(Y,w0') = 63 = D1,
w0  = 1^{63} 1^{64} 0^{273},           d(w0,w0') = 127 = tau,
w   = 1^{63} 0^2 1^{62} 0^{273},       d(w,w0) = 2,
```

then `d(Y,w) = 62 < tau/2`, `Y` shares a block with `w0'` and none with
`w0`: `Y` is a read from `w` (62 substitutions) assigned to `G' != G`.
Consequently the correct tail is
`P(Bin(L,1/20) >= ceil(tau-2-D1))`, not
`P(Bin(L,1/20) >= ceil(tau/2))`. At `L = 400` the correct tail equals
`p0` exactly (`ceil(62)`), and it is more than 12 times the note's `q`
(verifier Block C). Every use of `q` (Lemma 3.1's bias, the contamination
`gamma` of Lemma 4.1, the boundary) needs the larger tail.

### 2.4 `c_G` versus `M_G`: repair

Sup3's audit repair R8 required keeping `c_G` (distinct windows) and
`M_G` (total multiplicity) apart. The sup4 note writes `|G|` for both:
Sec. 1.1's "size" of a component is the number of windows (`c_G`), while
`theta_C = |G|/h`, `J_G >= n1|G|/(2h)` and
`gamma = 2qh/((1-p0)|G|)` require `|G| = M_G = sum_{w in G} m_w`. The table's
`|G| in {2,3}` is ambiguous; if it means `c_G`, the mass and contamination
bounds can be too small by a factor `M_G/c_G`. Repair: write `M_G`
explicitly everywhere and keep `c_G` separate.

## 3. Work and space: FAIL (repairable)

Lemma 2.3 claims `O(nL)` worst-case time and `O(nL)` words. Exact issues:

1. **Hashing is not worst case.** The note itself writes "FKS construction
   is `O(hL)` expected (deterministic worst case with the standard
   two-level scheme)". The parenthetical is not established: FKS
   construction is randomised with expected linear time; the note supplies
   no deterministic `O(1)`-lookup dictionary. The packet's rule (no
   expected-time bounds unless the note handles worst case) is not met.
2. **The `2^61`-bit field is too small for the claimed failure.** For a
   random base polynomial hash of degree `<= L` over a field of size
   `2^61`, the union bound over the `n(D1+1)` lookups is about
   `n L^2 / 2^61`. At `n = 10^12`, `L = 400`, `u = 3` this is
   `1.6*10^17 > 2^61 2^{-3}/10` (verifier Block G). The claimed
   `2^-u/10` needs a field larger than `10 n L^2 2^u` (whose bit size grows
   with `u`), not a fixed 61-bit one.
3. **Exact comparison costs `O(L)`.** "The blocks are compared exactly"
   means `O(L)` per lookup (`O(nL^2)`); comparing only hashes is not exact.
   A deterministic exact repair is possible: run a suffix automaton of the
   `(D1+1)#G` stored blocks (total length `O(hL)`) over each read, `O(L)`
   per read, exact matching in `O(hL + nL)` worst-case time. The note should
   use that (or another deterministic dictionary) instead of FKS + a
   61-bit hash.
4. **The `nb = u+1` factor.** Sup3's procedure runs `nb = u+1` independent
   blocks. If the Sec. 2 assignment is run over all `n` reads for every
   block, the time is `O(nuL)` (four times `O(nL)` at `u = 3`, unbounded in
   general). If it is run over the block's `n_b = floor(n/nb)` reads, the
   time is `O(nL)`, but the mass tail becomes
   `2 exp(-2 n_b (1-p0)^2 t^2)` and the mass term grows by a factor
   `sqrt(u+1)` (2 at `u = 3`), changing `(I_ass)`. The note uses `n`, not
   `n_b`, in Lemma 3.1 and in the boundary. It has to choose: `O(nuL)`
   with dependent blocks if all `n` reads are reused, or the `n_b` scale.

The space bound `O(nL)` and `Bcap L <= nL` are fine (`Bcap^2 <= sqrt(nL)`,
`L <= n` gives `Bcap L <= L sqrt(nL) <= nL`).

## 4. The mass estimate: FAIL

### 4.1 The lower bound

Lemma 3.1 uses `E X_i >= theta_C(1-p0)` ("the read is from `G` and has
`s <= D3`"), which is exactly the false Lemma 2.2(1). The guaranteed lower
bound is `theta_C (19/20)^L` (the `s = 0` event, which always assigns
correctly), and `(19/20)^400 < 10^-8`, while the note's `1-p0 > 1/2`
(verifier Block E). Hence

```
E[J_G]/(n(1-p0)) - theta_C  <=  -theta_C (1 - (19/20)^L/(1-p0))
                            <=  -theta_C/2,
```

a relative bias of order one. At `(L,h,G) = (400,480,2)` the claimed bias
bound `(q+p0)/(1-p0)` is below `10^-13`, while the true negative bias is
above `theta_C/2 = 1/480`, more than `10^10` times larger (verifier
Block E). The estimator `J_G/(n(1-p0))` is therefore not a usable mass
estimate, and Theorems 5.1 and 5.2 collapse with it.

The upper side is correct: `E X_i <= theta_C + q` (a read outside `G` is
misassigned only with the tail probability), so the one-sided upper bias
bound is fine once `q` is replaced by the correct tail of Sec. 2.3.

### 4.2 Smaller repairs that are still needed

* `p0 < 1/2` for every `L >= 400`: the note checks only `L = 400, 1000`.
  It is true: `D3+1 >= 4L/25-3`, so with `a = 61/400 <= (D3+1)/L` and
  `D(a||1/20) > 49/1000` (rational bounds), Chernoff gives
  `p0 <= exp(-400 D) < exp(-19) < 1/2` (verifier Block C). The same bound
  covers the corrected `q`, whose threshold is `>= 123L/800 > aL`.
* The failure budget of Theorem 5.1 is fixed at `2^-u/4` for the mass, but
  `t_C = sqrt(ln(2000)/(2n1^2))` gives mass failure `2/2000 = 1/1000`,
  which exceeds `2^-u/4` for `u >= 8` (verifier Block D). It should be
  `ln(2^{u+3})` (or `(u+3) ln 2`), which changes `(I_ass)` with `u`.
* Remark 5.2's arithmetic is wrong: `1/2 + 3/4 + 1/10 = 27/20 > 1`, so the
  displayed sum does not give `2^-u` (verifier Block D). Theorem 5.2's
  "probability `>= 1-2^-u`" is also not implied by Theorem 5.1's
  `1-2^{-u+1}`.

## 5. Proportions and the decomposition

### 5.1 The `theta_C` factor

Lemma 4.1 states `|thetahat_w - theta_w| <= t_C + t_P + gamma`. Since
`theta_w = x_w theta_C` and `thetahat_w = xhat_w thetahat_C`, the true
error is

```
|xhat_w - x_w| thetahat_C + x_w |thetahat_C - theta_C|
  <= (t_P+gamma)(theta_C+t_C) + t_C,
```

which carries `theta_C` on the proportion term; the note's display is
an overestimate up to the omitted cross term `t_C(t_P+gamma)` (it is
valid when `theta_C+t_C <= 1`, which holds for every multi-component row
with `theta_C <= 1/2`; the cross term is absorbable but not derived). The audited
`x8-route` note records exactly this: sup3's `t_A` without `theta_C` is
"valid but loose".

The consequence is not cosmetic. At the diagonal
`(L,h,B,|G|) = (400,400,400,2)`, `theta_C = 1/200`,
`theta_C t_P ~ 1.4*10^-7 < Delta = 1/320000 = 3.1*10^-6`, while
`t_P > 9 Delta` (the note's own numbers). After the audited rescaling the
predicate **holds** at the diagonal, and also at the admissible point
`(L,h,B,|G|) = (400,480,480,2)` (verifier Block E2), so the note's
statement that the diagonal failure is "entirely the proportion term" and
that closing it needs "of order `10^2` more assigned reads" is an artifact
of the loose assembly, not a property of the problem. This is exactly what
the audited `x8-route` note's `(I_soft)` grid found.

### 5.2 The large-`h` corner

At `(L,h,B,|G|) = (400,10^6,10^10,2)` the note says "the bias alone
exceeds `Delta` while the proportion term is below `Delta^2/10`". With the
uncapped `Delta = 1/(2hB) = 5*10^-17` the bias `(q+p0)/(1-p0)` does exceed
`Delta`, but the procedure's threshold is `1/(2h Bcap_eff)` with
`Bcap_eff = min(Bcap,Kguard(400)) = 26214800`, i.e. `Delta_eff ~ 1.9*10^-14`;
there the bias is below `Delta_eff` while the contamination
`gamma = 2qh/((1-p0)|G|) ~ 3.2*10^-10` is far above it (verifier Block E3).
So the corner still fails, but because of `gamma`, not the bias `q`; the
note's attribution and its "proportion below `Delta^2/10`" reading are at
the wrong threshold.

## 6. The exact boundary: FAIL

### 6.1 What does reproduce

The shipped verifier reproduces exactly (128 checks), and so does every
row of its table under the same conventions (`Bcap = B`, `q` at
`ceil(tau/2)`, `ln(2000)`, `ln((2k+2)hL*1000)`): the ten `B=h` verdicts and
the ten `B*` values of the note's table (my Block D1). The table is an
exact computation of that predicate.

### 6.2 What the table is not

* **Not the displayed `(I_ass)`.** The note displays
  `ln(4hL/1000)`; the verifier evaluates `ln((2k+2)hL*1000)`, larger by
  `ln(10^6)` inside the logarithm (verifier Block D2). The table is for a
  stronger predicate than the displayed one.
* **Not the predicate Theorem 5.1 needs.** Theorem 5.1 uses
  `eps = 2^-u/4`, so the proportion log is `ln(4hL 2^u 4)` and the mass log
  is `ln(2^{u+3})`, both different from the shipped ones (Block D3). At
  `u = 3` the shipped logs happen to be conservative, but the note's
  statement is for general `u`.
* **Not the procedure's boundary.** It ignores `(DET)`, `(MAR)`, the guard
  and `Bcap_eff = min(Bcap,Kguard)`; none of these is evaluated anywhere in
  the note or its verifier. At `B = h` the mean cluster count `m M_G/h`
  gives `(DET)` **failing** for `|G| = 2` (`J/h^2 ~ 34 < 42`) but
  **holding** for `|G| = h` (`J/h^2 ~ 6839 > 42`), so the rows are
  heterogeneous and none is certified (verifier Block D7); no
  deterministic bound in the note decides them. Five rows have `h = L`, which is not in `R2`
  (needs `h >= ceil(6L/5)`; verifier Block D8) - sup3's repair R7 already
  required relabelling exactly such rows.
* **Not an interval.** "Holds for `B >= B*`" (verdict ii and the ledger)
  is false. At `(400,10^4,2)` the predicate holds at `B* = 511011` and
  fails at `B = 2*10^7 < Kguard(400)` (verifier Block D5); it also fails at
  `B = 2*10^7` with `Bcap_eff`. The exact boundary is an interval
  `[B*, B_hold]`, as in sup3's repaired Sec. 9.2, not a half-line. The
  shipped "monotonicity" grid for this row only covers `[10^4,4*10^4]`,
  which contains neither endpoint (Block D6).
* **The binary search is not justified.** `threshold` is a binary search on
  a predicate whose monotonicity is only checked on a finite grid
  (evidence). The `None` row is a failure of the doubling search up to
  `10^40`, not a proof that no `B` holds. The `Bcap = B` convention also
  makes the `h = 10^6` row fail for every `B` because
  `gamma = 2qh/((1-p0)|G|) > 1/(2h^2) >= Delta` (Block D9); that conclusion
  is robust, but its stated reason is not.

With the corrected `q`, the note's own `B* = 511011` for `(400,10^4,2)`
already fails under the shipped logs (Block D6b). The predicate the
theorem needs has `B* = 3335` instead of `3659` at `(400,400,2)` (holds at
3335, fails at 3334), `4415` instead of `4837` at `(400,480,2)`, and no
holding `B` at `(400,10^4,2)` (Blocks D1/D6b). These are exact arithmetic
facts about the predicates; the "exact boundary" of the note is not exact
for any of them.

### 6.3 Proposition 6.1: true, with two repairs

The proportion term does dominate at the diagonal. The algebra
`t_prop^2/Delta^2 >= (15/14)^2 8 L h ln(4hL/1000)/270000` simplifies to
`(1/29400) L h ln(...)`, not `(1/58800) L h ln(...)`: the note's constant
is half the exact one (verifier Block D4). The conclusion is unaffected
(at `L=400,h=480` with `ln >= 6` the ratio is `> 19`). The proof also uses
`1-p0 >= 1/2` for all `L >= 400`, which is now proved in Sec. 4.2 (the
verifier only checked `L = 400,1000`). The shipped verifier's endpoint
check `ok(lhi > 6, ...)` uses the *upper* bound of `ln(768)`; a lower bound
is needed, and it is `> 6` too (Block D4).

## 7. Imports and status labels: PASS with repairs

* Sup3 is labelled **UNAUDITED**. That was true when the note was written
  and is not an overclaim, but it is stale: sup3 is now repaired and
  audited on `origin/optimal-noisy`. The repaired sup3 Sec. 13 already
  lists what changes for sup4; this audit re-derives them independently.
* Theorem 5.1 assumes "sup3 Theorem 7.1's hypotheses ... and its `(DET)`,
  `(MAR)`" but not the guard restriction. Sup3 Theorem 7.1 is explicitly
  conditional and guard-restricted (Lemma 4.5 region). Repair: carry the
  same restriction, and say that no fixed `C_0` makes `(DET)`/`(MAR)` hold
  uniformly (sup3 Remark 7.1a).
* `Bcap` should be `Bcap_eff = min(Bcap,Kguard)` in Theorem 5.2, Sec. 5.1
  and Sec. 6.1 (sup3 repair R3). At the tabulated points `B <= Kguard`, so
  the numbers are unchanged, but the "uniform in `B`" reading is not.
* Membership: `R2_pair^m`, `R2_tri^m` are not subsets of `R2_open`; their
  all-singleton part lies in `H_gamma3` (sup3 R9). The note does not say
  this.
* `X5(2)` is used correctly (audited, `B > L` automatic on `R2`), as are
  the log bounds and the spectrum facts.

## 8. Conclusions that overstate

* Title and verdict (i): "component-mass gap closed", assignment "DONE".
  With Secs. 2-4, the assignment is not correct as claimed and the mass
  lower bound is false. This is a FAIL, not a repair of constants.
* Sec. 6.4 and the ledger: "the residual obstruction is the proportion
  term at moderate `h` and the hard-assignment bias at large `h`". The
  proportion part is a `theta_C`-scaling artifact (Sec. 5.1); the bias is
  removable by the audited cross-assignment inversion of the `x8-route`
  note (Sec. 9). The note's own hedge ("whether another estimator attains
  the target is OPEN") is correct and should be the only conclusion.
* "For `h = 10^6`, `L = 400` no `B <= 10^40` makes the predicate hold":
  true (Block D9), but the reason is `gamma`, not the stated bias, and
  `10^40` is an arbitrary search cap.

## 9. Superseded by, or contradicting, sup6

Sup6 (`r2-sup6-506.md` on `origin/research/506-s50-sup6-20261213`,
`5112518b`, unaudited; not audited here) reports: a per-component
Bernstein bound `Var(theta_hat_G) <= (theta_G(1-theta_G)+2^{-L/20})/n`
(Lemma 2.1); the exact crossover `L_cross(C_0) = 715` for the family
`h = ceil(6L/5)`, `B = h`, `M_G = floor(h/2)` (`(I_6)` holds at 714, fails
at 715); `(I_6)` holds for `M_G <= 3` on its grid; and `(DET)`/`(MAR)` not
uniform, with the exact failing instance `(400,800,800,2)` at
`m = 2500B^3/L`. What this means for sup4:

* **Superseded (conclusions, not the formal statements).** Sup4's
  hard-assignment bias obstruction is removed by the cross-assignment
  inversion (`x8-route` Lemma 4.4, audited: `A^{-1}` exists,
  `||A^{-1}||_inf <= 8/3`, `O(nL)` after `O(h^2L+h^3)` preprocessing), and
  sup6's per-coordinate variance bound is the sharpened mass tail. Sup4's
  diagonal "proportion obstruction" is removed by the `theta_C`
  rescaling (`x8-route` Lemma 4.3, audited), and sup6's Table 3.1 records
  `(I_6)` holding at `(400,480,2)`, `(400,800,2)`, `(1000,1200,2)`,
  `(4000,4800,2)`, where sup4's unscaled `(I_ass)` fails at the diagonal
  `B = h`.
  These are different predicates, so this is supersession of the
  interpretation, not a formal contradiction.
* **Not contradicted.** Sup4's Proposition 6.1 (`|G| in {2,3}`, its own
  `(I_ass)`) and sup6's `L_cross = 715` (`M_G = floor(h/2)`) are about
  different component masses and different inequalities; both can hold.
  Sup6's variance bound is compatible with sup4's upper mass bound and
  sharpens it.
* **Directly relevant to sup4's boundary.** Sup6's `(DET)` failing
  instance `(400,800,800,2)` is a point of sup4's table row
  `(L,h,|G|) = (400,800,2)`: sup4 evaluates `(I_ass)` there without
  checking `(DET)`, and the theorem is not certified there. My Block D7
  shows the table does not certify `(DET)` at all: at `B = h` the mean-`J`
  verdict is failure for `|G| = 2` but holding for `|G| = h`.
* **Propagated repair.** Sup5 and sup6 import sup4's `q` at
  `ceil(tau/2)`; the corrected threshold `tau-2-D1` of Sec. 2.3 changes it
  (about 13 times larger at `L = 400`). I did not audit sup5/sup6, but
  their mass arguments inherit this correction.

## 10. Repairs

**R-A1 (assignment existence).** Replace the `D1+1` overlapping blocks of length `L-D1` by an exact deterministic scheme, or weaken the guarantee to `s = 0`. The overlapping blocks cannot work: `(D1+1)(L-D1) > L`, and a mismatch at `D1` hits every block. Any repair must re-derive Lemma 2.2(1) and Lemma 3.1's lower bound.

**R-A2 (misassignment threshold).** Replace `q = P(Bin >= ceil(tau/2))` by `q = P(Bin >= ceil(tau-2-D1))` everywhere (Lemma 2.2(2), Lemma 3.1, Lemma 4.1, `(I_ass)`, the table), and fix the proof line `tau-2-D1 >= tau/2` to `tau-2-D1 >= tau/2 - 2`. Fix the verifier's Block B to check `tau-2-D1`, not `tau-D1`.

**R-A3 (`c_G` vs `M_G`).** Write `M_G` in `theta_C`, `J_G` and `gamma`; keep `c_G` for the class count; specify which the table's `|G|` is (sup3 R8).

**R-A4 (mass).** With R-A1 unrepaired, replace `1-p0` by `(19/20)^L` in Lemma 3.1 and recompute; the estimator is then unusable and the claim "mass closed" must be withdrawn.

**R-A5 (work).** Use a deterministic exact dictionary (e.g. a suffix automaton of the stored blocks) instead of FKS + a 61-bit hash; or state the hash failure with a field size depending on `n` and `u`, and the construction time as expected. Decide the block question: `O(nuL)` with all `n` reads per block, or the `n_b` mass scale with the `sqrt(u+1)` loss.

**R-A6 (predicate).** Use one convention everywhere: `eps = 2^-u/4`, `ln 2^{u+3}` for the mass, `Bcap_eff`, and state the exact predicate the theorem needs. Recompute the table with it.

**R-A7 (boundary claims).** Replace "holds for `B >= B*`" by the interval `[B*,B_hold]` (or certify monotonicity), justify the binary search, remove the `B <= 10^40` cap claim, drop the `h = L` rows or relabel them as outside `R2`, and add `(DET)`, `(MAR)`, guard columns/constraints.

**R-A8 (scaling and attribution).** Multiply the proportion term by `theta_C` in Lemma 4.1/Theorem 5.1 and add the cross term; re-evaluate the diagonal (it holds); attribute the large-`h` corner to `gamma`.

**R-A9 (finite checks).** Check `tau-2-D1`; use the lower log bound `lo > 6`; make the monotonicity grid reach `B*`; use `m_w >= 1` in Block F; add the universal `p0 < 1/2` argument.

**R-A10 (failure budget).** Use `ln(2^{u+3})` for the mass, and fix Remark 5.2's `27/20 > 1`; Theorem 5.2's `1-2^-u` is not implied by Theorem 5.1's `1-2^{-u+1}`.

## 11. What is proved, imported, finite, open

**Proved here (audit).** Lemma 2.2(1) is false and Lemma 2.2(2) has the wrong threshold (exact counterexamples, Secs. 2.2-2.3); Lemma 3.1's lower bound is false (Sec. 4.1); the table is not the boundary of any of the three predicates (Sec. 6); Proposition 6.1's constant is `1/29400` not `1/58800`, and `p0 < 1/2` for all `L >= 400` (Secs. 6.3, 4.2); the `theta_C` rescaling removes the diagonal obstruction (Sec. 5.1, using the audited `x8-route` Lemma 4.3); the 61-bit hash bound fails at `n = 10^12` (Sec. 3); Remark 5.2's sum is `27/20 > 1`.

**Correct in the audited note.** Lemma 2.1 (uniqueness); Lemma 2.2(1) for `s = 0` only; the upper side `E X_i <= theta_C + q`; the algebra of `sqrt(tm2)+sqrt(tp2)`; the exact table of its own predicate; the array of obstructions (hard-assignment bias, proportion term) as facts about its own inequality; every open claim is labelled open.

**Imported (audited scopes).** Definitions and tiers; `Clust`; `X5(2)`; log bounds; wspec/wlist facts; the `x8-route` rescaling and inversion (audited); sup2/sup3 (now audited and repaired).

**Finite computations (evidence only).** The shipped table and thresholds; the grid monotonicity; the shipped
verifier's Block B analogue.

**Open.** `(SUP')` on all of `R2_open`; a correct `O(nL)` all-read assignment with a valid mass; the exact boundary of the true predicate; components of size `>= 4` or diameter `>= 3`; `(PSOUND)`; `X8'`; milestone 2.

## Ledger

* **Question.** Independently audit `r2-sup4-506.md` and its verifier at
  `521701df` (#506 milestone 2, exactly `epsilon = 1/20`): the `O(nL)`
  all-read assignment, its worst-case work, the `n`-scale mass, the exact
  `(I)` boundary, import scopes, and whether sup6 supersedes anything.
* **Result.** The uniqueness lemma is correct. Lemma 2.2(1) is **false**
  (the `D1+1` blocks do not partition `L`; one mismatch at `D1` hits every
  block; a read with `s = 1 <= D3` is unassigned). Lemma 2.2(2) is wrong
  (`tau-2-D1 < tau/2`; explicit `L = 400` misassignment with `s = 62`), so
  `q` is understated by about 13 at `L = 400`. Lemma 3.1's lower bound is
  false; the guaranteed assignment fraction is `(19/20)^L < 10^-8`, giving
  a bias of order `theta_C`, not `10^-13`. The `O(nL)` claim needs a
  deterministic dictionary, a larger hash field and a decision on the
  `u+1` blocks. The table reproduces exactly but is not the boundary of
  the displayed predicate, of the needed predicate, or of the procedure;
  "holds for `B >= B*`" is false (`(400,10^4,2)` holds at 511011, fails
  at `2*10^7`); five rows are outside `R2`; `(DET)`/`(MAR)` are not checked.
  Proposition 6.1 is true with constant `1/29400` (the note's `1/58800` is
  half) and a universal `p0 < 1/2`. The `theta_C` rescaling (audited x8
  Lemma 4.3) makes the diagonal predicate hold, and the cross-assignment
  inversion (x8 Lemma 4.4) removes the hard-assignment bias; sup6's
  variance bound, `L_cross = 715` and `(DET)` instance are consistent with
  this reading and supersede sup4's obstruction conclusions, not its
  formal statements.
* **Epistemic class.** Independent audit: exact counterexamples and exact
  arithmetic (verifier, 159 checks) plus analytic proof sketches for the
  universal repairs (`p0 < 1/2`); no Lean, no lower bound, no milestone
  completion.
* **Assumptions.** The `#506` scope lock; exactly `epsilon = 1/20`;
  the note's definitions; `u >= 3`; word-RAM with deterministic exact
  dictionaries for the work repairs.
* **Evidence.** Secs. 2-9; [verify_506_r2_sup4_audit.py](verify_506_r2_sup4_audit.py)
  (153 exact checks); the shipped verifier (128 checks, reproduced); the
  repaired sup3 note with its audit/re-audit; the audited `x8-route` note;
  sup6 as quoted in Sec. 9 (not audited).
* **Failed approaches.** Trying to salvage the overlapping-block pigeonhole
  (a mismatch at `D1` is in every block); using `tau/2` as the
  misassignment threshold; using `Bcap = B` beyond `Kguard`; treating the
  table's `B*` as a half-line; attributing the large-`h` failure to `q`.
* **Recommended next packet.** (i) A correct deterministic `O(nL)`
  all-read assignment: either disjoint blocks with a short exact match plus
  candidate verification, or a suffix-automaton exact match, with a valid
  mass lower bound. (ii) Re-audit the `q` threshold in sup5/sup6 (they
  import it). (iii) Reconcile the `theta_C`-scaled `(I_6)` grid of sup6 with
  the `(I_ass)` table. (iv) Only then the `|U|`-bounded enumeration for
  components of size `>= 4` or diameter `3`.
* **Branch and commit.** `research/506-s50-sup4audit-20261213`, based on
  `origin/research/506-s50-sup4-20261212` (`521701df`); this note and its
  verifier are committed on the branch (signed), not merged.
