# Independent audit of `x10-o4-nonloc-506.md`: the non-located bounded-lag pair branch `PAIR300` on `H_300` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repair R1, applied to the audited
note on this branch; not Lean-checked; no milestone completion; no general
lower bound.** Session 50, 2026-12-15, branch
`research/506-s50-o4nonlocaudit-20261215`, based on
`origin/research/506-s50-o4nonloc-20261215` (`365ede86`) with
`origin/optimal-noisy` (`7c6f9fc4`) merged first. I did not write the
audited note and I did not reuse its verifier code. Exactly `eps = 1/20`
symmetric substitution; the slice is `B = L`; no other noise rate is
considered.

Audited note: [x10-o4-nonloc-506.md](x10-o4-nonloc-506.md), author verifier
`verify_506_x10_o4_nonloc.py` (240 checks, all passing on this branch).

Companion finite verifier of this audit:
[`verify_506_x10_o4_nonloc_audit.py`](verify_506_x10_o4_nonloc_audit.py)
(written from the definitions, sharing no code with the author's verifier;
standard library only; exact integer/`Fraction` arithmetic; no randomness;
no floating point in any decision; about five seconds; 1228 recorded checks).

Labels as in the audited note: **proved**, **imported audited**, **verified
finite** (exact bounded computation; evidence only), **repair**, **open**.

## 0. Verdicts

| Packet item | Verdict |
|---|---|
| 1. Length blindness; worst-case work `<= 1210 nL` on every input | **PASS with repair R1** (`n = 0` guard) |
| 2. `(P-complete)` on `H_300`: mean law, variance, concentration, decision rule, gate `1000 L (u+2) <= 10^11 N*` | **PASS** |
| 3. Slice `(P-sound)` at `B = L`, `C_0 = 10^11`, for every truth with `|S| <= L` | **PASS** |
| 4. `S_U^(L) in H_300`; honest scope; no conflict with the located-vote obstruction | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

## 1. Method and scope

I read the audited note, the goal scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) §3.2 (with
§1.1-1.3 and `X5`), the O4 entry of
[m2-gap-map-506.md](m2-gap-map-506.md), and the audited located-vote
obstruction [x10-o4-decoder-506.md](x10-o4-decoder-506.md) with its
independent review [x10-o4-decoder-review-506.md](x10-o4-decoder-review-506.md).
I checked the source displays of the imports the note uses: `(I-YARD)` in
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) §0 (audited,
lower bound PASS), `(I-PU)` in
[x10-pu-remainder-506.md](x10-pu-remainder-506.md) Proposition 4.2 (audited
with repairs R-A1--R-A7), and the `ln 2` bracket of `(I-LN2)`, which I
re-derived myself.

Then I recomputed every finite and exact claim from the definitions with
my own code
([`verify_506_x10_o4_nonloc_audit.py`](verify_506_x10_o4_nonloc_audit.py)):
constants and separations, a rigorous rational bracket for `ln 2`, the
mean law from the literal read law (exhaustively over all reads at
`L = 5`, and by start/read-position enumeration at `L = 12, 30`), an exact
variance decomposition checked against the exhaustive reads, the variance
algebra at the boundary `L = 2000, d = 300`, the Bernstein coefficients
and the affine exponent comparisons, the decision and certificate logic on
scaled analogues, the literal `S_U` geometry at `L = 2000, 2001, 2048,
4096`, and the work accounting. I also read the proofs line by line and
tried to break the variance bound and the classification logic on toys
with parameters different from the author's.

Taken as imported at their audited scopes (not re-proved here):
Definition P/V, `(I-SPEC)`, `(I-PU)`, `(I-AO)`, `(I-BERN)`, and `(I-YARD)`
as a lower bound on `N*`. I checked the arithmetic use of `(I-YARD)`, not
its proof; `N*` itself is an infimum and is not exactly computed (Section
3.5).

## 2. Item 1: length blindness and worst-case work (PASS with repair R1)

**Length blindness.** `PAIR300` is Definition 3.2 of the note. Its steps
0-5 are functions of `(n, L, Y_1..Y_n)` and of fixed design constants
(`300`, `604`, the channel constants): `h` and `B` do not occur, and
neither does `delta`. The estimator is deterministic. So it knows neither
`h` nor `B`, as claimed. This is a structural property of the definition,
not a finite check; the finite verifier only checks the scope text.

**Work on every input.** Let `L >= 2000` and `n >= 1`.

* Step 1: `nL` positions, four letter comparisons each: `4nL`.
* Step 2: two ordered pairs and `300` lags. For one lag-pair the scan has
  `L-d` positions per read and two letter comparisons per position, so
  `2 n (L-d)`; summed over `d = 1..300` and the two pairs this is
  `4 n sum_{d=1}^{300} (L-d) = 4n(300L - 45150) = 1200nL - 180600n`.
* Steps 3-4: `604` exact rational comparisons, each on integers of
  `O(log(nL))` bits, i.e. one word-RAM operation. Since `nL >= 2000 > 604`,
  this is at most `nL` operations.
* Step 5: writing at most `L <= nL` letters.

Total at most `(4 + 1200 + 1 + 1) nL = 1206 nL <= 1210 nL`; my verifier
checks the exact expression `n(1204L - 180600) + 604 + L <= 1210 nL` at
several `L` and `n`. For `L < 2000` the branch abstains in `O(1)`. The
bound is uniform over all inputs, not only over `H_300` truths: nothing in
the count depends on the truth.

**Word-RAM conventions.** Counters are at most `nL`; the cross-multiplied
comparisons of steps 3-4 have `O(log(nL))`-bit operands because `L <= nL`
for `n >= 1`. With `Theta(log(nL+2))`-bit words (composition3 §1.3) each is
one word operation. The `O(nL)` memory for the reads is outside the time
target and is not claimed otherwise.

**Repair R1 (applied).** At `n = 0` step 1 divides by `nL`, so the branch
was undefined on the empty input, while the goal's convention asks for
`O(nL + L)` work at `n = 0`. Step 0 now reads "If `L < 2000` or `n = 0`,
abstain", which is `O(1)`. The composition (§2.2 of composition3) already
returns at `n = 0` before calling any branch, but the branch interface
should be total on its own. With R1 the work claim holds on every input:
`O(1)` at `n = 0`, `<= 1210 nL` for `n >= 1`.

The verifier `VERIFY_u` of the branch interface is a separate object: it
recomputes steps 1-4 and checks the candidate, again `O(nL)`; composition3
§2.4 counts the selector's verification calls separately from the branch's
own work, so the constant `1210` is a bound on `out_q` only, as stated.

## 3. Item 2: `(P-complete)` on `H_300` (PASS)

### 3.1 The mean law

Lemma 2.1 of the note is re-derived here from the literal read law. For a
read of length `L` from a length-`L` circular truth, with start `x`
uniform and substitutions independent,

```
E[Z_d^{a,c}] = (1/L) sum_x (1/(L-d)) sum_{i=0}^{L-d-1}
                 K(S_{x+i}, a) K(S_{x+i+d}, c).
```

For each `p` there are exactly `L-d` pairs `(x,i)` with `x+i = p`, so this
equals `(1/L) sum_p K(S_p,a) K(S_{p+d},c)`. Expanding
`K(s,a) = alpha + beta 1[s=a]` gives
`(1/L)[alpha^2 L + alpha beta (m_a + m_c) + beta^2 N_d(a,c;S)]`, which is
the note's display. My verifier does not use this identity: it computes
the double average over starts and read positions directly and compares it
with the display, for all pairs at `L = 12` and for the marker pairs at
`L = 30`, and it also enumerates every read exhaustively at `L = 5` and
compares the exact read-law mean with the display. All equalities hold.

For a target truth (`m_A = L-3`, `m_C = m_G = m_T = 1`) the pair means are
`mu_0^* = alpha^2 + 2 alpha beta/L = 1/3600 + (7/225)/L` when `N_d = 0`,
and `mu_1^* = mu_0^* + beta^2/L` when `N_d = 1`; the separation
`beta^2/L = 196/(225L)` is exactly `2 tau_P`. The letter means are
`mu_a^* = 1/60 + (14/15)m_a^*/L`, spaced by `beta/L = 14/(15L) = 2 tau_L`.
The separations and the two target formulas are checked exactly.

### 3.2 The decision rule

On the good event `E` (all 604 statistics within `tau` of their true
means), a lag with `N_d = 0` has frequency `< mu_0^* + tau_P` and a lag
with `N_d = 1` has frequency `> mu_1^* - tau_P = mu_0^* + tau_P`, so
"present" is exactly `N_d = 1`. The letter test passes because the truth
is in `H_300`. For a truth in `H_300` the unique `T` and `C` give
`N_d(T,C) = 1` exactly at `d = g(T->C)`, and the unique `C` and `G`
likewise, so the present sets are the singletons of the two directed gaps
and step 5 rebuilds `S` rotated so that `T` is at 0. Since both lags are
`<= 300 < L`, the positions `0 < d1 < d1+d2 < L` are well defined. My
verifier reproduces this on scaled analogues: all `5 x 5` gap pairs are
recovered, gaps beyond the lag bound produce empty present sets, and the
only candidate accepted by the certificate logic is the true one.

### 3.3 The variance bound

Lemma 2.3 is re-derived. Conditioned on the start, the indicators
`xi_i = 1[Y_i=a, Y_{i+d}=c]` have nonzero covariance only for `j = i +- d`,
at most two partners per `i`, and every Bernoulli covariance is at most
`1/4` in absolute value, so
`Var(Z|x) <= (1/(L-d)^2)[(L-d)/4 + 2(L-d)/4] = 3/(4(L-d))`; this is at
most `1/L` because `4d <= L`. The conditional mean is the average of
`v_p = K(S_p,a)K(S_{p+d},c)` over a cyclic arc of length `L-d`, which lies
in an interval of length `d/(L-d)`, so by Popoviciu
`Var_x(E[Z|x]) <= (1/4)(d/(L-d))^2 <= 16/L` because
`L d^2 <= 64(L-d)^2`. Total: `17/L`.

My verifier computes the exact conditional decomposition on toys and
compares it with the exhaustive read-law variance at `L = 5`; the two
component bounds hold on every toy. The uniform algebra for all
`L >= 2000`, `d <= 300` is reduced to the boundary `L = 2000, d = 300`:
`4d = 1200 <= 2000`, `64(1700)^2 > 2000*300^2`, and both inequalities
improve as `L` grows (the increments are checked exactly). The letter
variance `1/(4L)` is elementary as in the note.

### 3.4 Concentration and the union budget

Bernstein (I-BERN) with per-read variance `s/L`, `s = 1/4` (letters) or
`s = 17` (pairs), and tolerance `c/L` gives exponent
`(n/L) c^2/(2(s + c/3))`. At `n = 1000 L (u+2)` the coefficients are
`1000*(7/15)^2/(2(1/4+7/45)) = 98000/365` (letters) and
`1000*(98/225)^2/(2(17+(98/225)/3)) = 4802000/867975` (pairs), which I
recompute exactly as `98/365` and `4802/867975`. For every `u = 3..5000`
both exceed `(7/10)(u+11) >= (u+11) ln 2` (the second inequality is
`ln 2 <= 7/10`, checked from my own rational bracket), so each of the 604
two-sided deviations has probability at most `2^{-(u+10)}`. The union is
`604 * 2^{-(u+10)} = (604/1024) 2^-u < 2^-u`, since `604 < 1024`. Exact.

### 3.5 The gate versus `N*`

For `L >= 2000` and `u >= 3`, using the audited lower bound
`(I-YARD)` `N*(L,L,delta) >= 10^{-8} L (t + ln L)` at `t = u` and the
monotonicity `N*(B,L) >= N*(L,L)` for `B >= L` (audited `X5(1)`):

```
N_q = 1000 L (u+2)
    <= 1000 L (u + ln L)                 (ln L > 2)
     = 10^11 * 10^{-8} L (u + ln L)
    <= 10^11 N*(L,L,2^-u)
    <= 10^11 N*(B,L,2^-u).
```

`ln L > 2` for `L >= 2000` follows from `2^10 = 1024 < 2000`,
`ln L > 10 ln 2`, and `ln 2 > 2/3`; I verify the rational bracket
`2/3 < ln 2 < 7/10` from the `atanh(1/3)` series with an exact tail bound,
and the two integer facts. `N*` itself is an infimum over estimators and
is not recomputed exactly: what I check is that the inequality follows
from the audited lower bound, uniformly in `L >= 2000`, with no hidden
`L`-dependent factor. The constant `10^11` is `c_q`; `1000 = 10^11 10^{-8}`
is exact.

## 4. Item 3: slice `(P-sound)` at `B = L` (PASS)

Theorem Snd states: for every `L >= 2000`, every primitive length-`L`
truth `S`, every `u >= 3` and every `n >= 10^11 N*(L,L,2^-u)`, the
probability that `PAIR300` outputs a verified word that is not a rotation
of `S` is at most `2^-u`.

The proof is the same good event `E` with the true means of `S`. On `E`:

* the letter test gives `|mu_a(S) - mu_a^*| < 2 tau_L = beta/L`, and
  `mu_a(S) - mu_a^* = (beta/L)(m_a(S) - m_a^*)` is an integer multiple of
  the spacing, so `m_a(S) = m_a^*` for all `a`;
* then `T, C, G` are singletons and `N_d(T,C), N_d(C,G) in {0,1}`, so the
  present lags are exactly the directed gaps;
* the only accepted candidate is the word built from the singleton
  present lags, hence `S` rotated.

A false verified output is therefore contained in `E^c`, whose probability
is `< 2^-u`. The argument uses only the mean and variance laws for an
arbitrary length-`L` truth and the fixed target midpoint: it covers every
truth with `|S| <= B = L`, not only `H_300`. On a truth outside `H_300`
the branch, on `E`, either fails the letter test or has an empty or
non-singleton present set, and so abstains; if it does output, the output
is a rotation of the truth. Off `E` it can output a wrong verified word,
and that is exactly the `2^-u` event. My verifier checks the strict
spacing argument, the classification on toys, and the "wrong candidate"
logic; `n >= 10^11 N*` implies `n >= N_q` by Lemma 4.1, so Corollary 2.4
applies.

Not proved here, and not claimed by the note: `(P-sound)` for `B > L`
(`h > L`), where the conditional letter mean is no longer constant and the
pair means change. That is the honest slice limitation.

## 5. Item 4: `S_U^(L) in H_300` and scope (PASS)

`S_U^(L)` is `T, C, G` at `0, 100, 300` and `A` elsewhere. My verifier
checks literally, at `L = 2000, 2001, 2048, 4096`: the multiplicities are
`L-3, 1, 1, 1`; the directed gaps are `100, 200, L-300`; both scanned gaps
are in `[1,300]` and the third is at least `1400`; `A^16` occurs `L-48 > 0`
times, so `S_U` is not in `H^(16)`; and `S_U` is primitive (no proper
divisor of `L` is a period). The memberships `S_U in U`, `SING` and
`E_16^c`, and the shift mass `R = 241.503...` at `L = 2000`, are audited
imports `(I-PU)`/`(I-AO)`, re-confirmed as to scope by the located-vote
review; they are not re-proved here. So `S_U^(L) in H_300(L)` and lies in
`U cap (H^(16))^c cap E_16^c` (second-stage region), as the note says.

**Scope.** The note's status, Section 0, Section 7 and its ledger all say
`O4` stays **OPEN**, no leaf is upgraded, no general lower bound and no
milestone completion is claimed. The gap-map paragraph this packet added
keeps the O4 label `OPEN` and the `E22` entry is unchanged. The audited
located-vote obstruction says that no decoder in the family `FV` of
functions of located reads is `(P-complete)` on `S_U^(L)`. `PAIR300` never
locates a read: it computes letter totals and lag-indexed ordered-pair
counts inside each read, with no mapping of reads to the genome. It is
therefore outside `FV`, and the two results are not in conflict; they
concern different estimator families. `H_300` is one named sparse class
and the note does not claim `H_300 subset U \ E_16` or that it covers the
`R > 1/4` part.

## 6. Repair R1 (applied)

Definition 3.2, step 0, now reads "If `L < 2000` or `n = 0`, abstain."
Reason: step 1 divides by `nL`, so the empty input was undefined; the
goal's convention covers `n = 0` with an `O(L)` budget and the branch is
now `O(1)` there. No other statement changes.

## 7. Gap-map update

The O4 prose entry gains the audit paragraph with the `AUDIT-STATUS` quote
of Section 0. `E22` is unchanged and the O4 label stays **OPEN**.

## 8. Honesty

**Proved here (this audit):** no new mathematical theorem; the audit
re-derives the note's lemmas and confirms them, and finds one interface
repair.

**Verified finite (exact, bounded; evidence only):** the exhaustive-read
mean and variance at `L = 5`, the toy variance decompositions, the scaled
classification analogues, and the literal `S_U` geometry at the four
lengths.

**Imported audited:** Definition P/V, `(I-SPEC)`, `(I-PU)`, `(I-AO)`,
`(I-BERN)`, `(I-YARD)`, `(I-LN2)` (re-derived here) at their scopes.

**Open:** `B > L` in full, gaps beyond `300`, more markers, non-`A`
background, `U \ SING`, and the selector composition. Not Lean-checked.

## Ledger

- **Question.** Is the O4 non-located pair packet correct: is `PAIR300`
  length-blind with worst-case `<= 1210 nL` work on every input; is it
  `(P-complete)` on `H_300` at `N_q = 1000 L(u+2) <= 10^11 N*`; is it slice
  `(P-sound)` at `B = L` with `C_0 = 10^11` for every length-`L` truth; is
  `S_U^(L) in H_300`; and is the scope honest?
- **Result.** Yes, after repair R1 (`n = 0` guard): the mean law, the
  `17/L` variance bound, both Bernstein coefficients, the 604-test union
  budget, the gate arithmetic and the slice soundness all check out; the
  work count is `n(1204L-180600)+604+L <= 1206 nL`, within the claimed
  `1210 nL`; `S_U` is literally in `H_300` at the checked lengths. `O4`
  stays OPEN.
- **Epistemic class.** Independent audit of an analytical research note
  with exact finite verification; PASS with repair R1; not Lean-checked.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock; slice
  `B = L`; `L >= 2000` for the named class; `u >= 3`; Definition P/V; the
  audited imports of the note's Section 1 at their scopes.
- **Evidence.** Sections 2-5 above;
  `verify_506_x10_o4_nonloc_audit.py` (exact arithmetic; exhaustive reads
  at `L = 5`; boundary algebra at `L = 2000, d = 300`; `u = 3..5000` for
  the exponent comparisons; the literal `S_U` geometry at four lengths).
- **Failed approaches.** Attempts to break the variance bound or the
  decision logic on clustered, spread and dense-marker toys (none broke);
  reading `n = 0` as allowed (it is not: it is the repair); extending the
  soundness proof to `B > L` (the conditional letter mean is no longer
  constant, so the proof does not extend).
- **Recommended next packet.** An `h > L` guard in front of this branch (or
  a pair-statistic soundness proof for `h > L`), a growing lag bound inside
  `O(nL)` (sketching or batching), or the same bounded-lag estimator with
  more marker letters or a non-`A` background.
- **Branch and commit.** `research/506-s50-o4nonlocaudit-20261215`, based
  on `origin/research/506-s50-o4nonloc-20261215` (`365ede86`) with
  `origin/optimal-noisy` (`7c6f9fc4`) merged first; signed commits per
  `AGENTS.md`, pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
