# Independent audit of the `R2_open'` rivals note (#506 milestone 2, `X8'` at `L >= 400`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2oaudit-20261212`, based on `origin/optimal-noisy` at
`bb8baed` (the newest tip when this audit was written). The auditor wrote
neither the audited note nor its verifier. The audited objects are
`docs/research/r2-open-rivals-506.md` and
`docs/research/verify_506_r2_open_rivals.py`, fetched from
`origin/research/506-s49-r2open-20261212` at
`82c4702231d6f0f7c285d80440e764397f97d0ac` (two signed commits on top of
`704ed1f`, an ancestor of the current tip: `ef008ad` verifier, `82c4702`
note). The audited branch was not edited. Exactly `epsilon = 1/20`
throughout; no other noise rate is considered. No Lean, no manuscript
change, no milestone completion; full `X8'` and milestone 2 remain open.

Context read on `origin/optimal-noisy` at `bb8baed`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), [r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md) with
[r2-low-distance-unequal-audit-506.md](r2-low-distance-unequal-audit-506.md),
[r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) with
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md),
[r2-low-distance-final-506.md](r2-low-distance-final-506.md),
[composition3-promise-506.md](composition3-promise-506.md) with
[composition3-audit-506.md](composition3-audit-506.md),
[shared-verify-composition-506.md](shared-verify-composition-506.md) with
[shared-verify-composition-audit-506.md](shared-verify-composition-audit-506.md),
[r2-tier-b-shared-retune-506.md](r2-tier-b-shared-retune-506.md), and
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) (for
cross-length `p_S != p_T`).

Companion finite verifier:
[`verify_506_r2_open_rivals_audit.py`](verify_506_r2_open_rivals_audit.py)
(standard library only; exact `int`/`Fraction` arithmetic in every check;
no Monte Carlo; it imports neither the audited verifier nor any shipped
verifier and re-derives the channel moments, the family structure, the
de Bruijn fibre data, the variance ledger, the chi-square bookkeeping and
the lower-bound constants from the definitions). It prints
`r2-open-rivals audit checks passed (234 exact checks)` in about four
seconds on this host.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Theorem 3.1: `S_h, T_{h,g} in C_506 cap R2_open'` (primitive, singleton own-length fibre, `R2_open'` membership), `gcd(h,h+g)=g`, and `C <= C_1 L g^2/h^4` with explicit `C_1` | **PASS**: membership, primitivity, fibre argument, gcd and the bound all re-derived; `C_1 = 115^2·4991250 = 66009281250` is correct (and not tight). Two proof-line defects: the displayed `chi2` expression has `Rbar^2` where the exact identity has `Rbar` (the stated constant `115^2` is nevertheless a valid upper bound), and the `R2_open'` threshold numeral `127` is inaccurate for the middle tier (`29L/100-1 = 117.9` at `L=410`); the needed inequality `dmin <= 2 <` threshold is unaffected |
| 2 | Theorem 4.3(i) lcm bound and (ii) mismatch bound `(lambda^2/192) L g^2/H^4`; variance ledger; restriction to the family truth | **PASS**: both bounds re-derived. (i)'s proof as cited needs `p_S != p_T`, which for unequal lengths is [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Proposition 4.1 (not cited in the audited note); the conclusion is true. (ii)'s ledger is correct and the restriction to `S_h` is honest and necessary |
| 3 | Corollary 4.4, `N* >= c t h^4/(L g^2)`, and no forced target change (same order as `X5(2)` at `g = 1`) | **PASS**: the `Theta(L g^2/h^4)` slice statement and the `N*` consequence re-derive. The "same order as `X5(2)`" comparison is exact at `B = Theta(h)`; for `B >> h` `X5(2)` dominates. No target change is forced either way |
| 4 | Reduction 6.1: list route works iff `tau = Theta(W*)`; `W*` pinned only up to a factor `L`; nothing open called proved | **PASS with a wording correction**: the iff and the factor-`L` gap are correct; the two conditions are attributed to the wrong sides in one parenthetical (see Sec. 5). `X8'` and milestone 2 stay open |
| 5 | Verifier runs and is exact; numerals; merge safety; co-author trailer | **PASS**: audited verifier runs `189 exact checks` with `int`/`Fraction` only; `git merge-tree` into `bb8baed` is clean; no merge commits in the range. **Finding (reported, not edited):** both commits carry `Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>` |

Headline: **no false theorem, counterexample or status claim was found in
the audited note.** The family upper bound, the two lower bounds, the slice
`Theta` statement, the `N*` consequence and the reduction survive
independent re-derivation and exact computation. The defects are a
chi-square bookkeeping line whose final constant is still valid, an
inaccurate numeric threshold in the `R2_open'` proof (the conclusion is
unaffected), an uncited hypothesis for the lcm bound, and wording
remarks; none changes a statement. The open items (`X8'`, the list construction, `(P-sound)` and
`(P-complete)` on `R2_open'`, milestone 2) stay open.

## 1. Method

I re-derived every analytic claim of the audited note from the definitions
and the cited audited statements, without using the audited text's
arithmetic as an input. I wrote the independent exact verifier listed above
for the finite computations and endpoint inequalities, including
brute-force enumeration of the full own-length `L`-spectrum fibre at
`(L,h,g) = (3,6,1), (3,6,2), (3,6,3), (4,8,1)`, the de Bruijn degree and
loop data at `L = 400` for five parameter pairs, exact factorised-moment
variances at `(L,h) = (5,10), (7,14), (7,20)`, and the exact chi-square
bookkeeping at `L = 3` over all `4^3` reads. I also ran the audited
verifier separately: it prints `r2-open-rivals checks passed (189 exact
checks)` in about five seconds. No verdict rests on agreement between agents:
each is either a re-derivation recorded here or an exact computation in
the audit verifier.

## 2. Item 1: the family, membership and the upper bound

**The family.** For `L >= 400`, `h >= 2L`, `g >= 1`, `g | h`,
`S_h = A^{h-L-1} C G T A^{L-3} C` (length `h`) and
`T_{h,g} = A^{h+g-L-1} C G T A^{L-3} C` (length `h+g`). I confirm
`S_{2L} = F_L` and `T_{2L,1} = T_L`, the audited pair of the unequal note.

**Membership.** Lengths differ, so the words are not rotations.
Primitivity: each has a unique `G`; a nontrivial period writes the word as
`U^k`, `k >= 2`, forcing the `G`-count to be divisible by `k`, impossible
for `G`-count `1`. `gcd(h,h+g) = gcd(h,g) = g` because `g | h`.
`R2`: `h, h+g >= 2L >= ceil(6L/5)`, and the hypothesis `h+g < K` gives the
upper bound (`K = ceil(L sqrt(V^L)) > L sqrt(V^L)`). `R2_open'`:
`dmin <= 2`; for `S_h` the windows `A^{L-1}C` and `A^{L-2}CG` differ in
exactly two positions, for `T_{h,g}` the windows `A^L` and `A^{L-1}C`
differ in one; every `R2_open'` threshold is far above `2` (the note's
numeral `8L/25-1 >= 127` is not correct for the middle tier:
`29L/100-1 = 117.9` at `L = 410`, still `>> 2`). I checked both witnesses
at `L = 400` exactly (the audited verifier checks only the `S_h` witness;
the `T` witness is one line and my audit verifier checks it).

**Singleton own-length fibre.** The de Bruijn argument re-derives: vertices
are `(L-1)`-mers, edges are `L`-windows with multiplicity. The vertex
`A^{L-1}` has in/out degree `k+1` with `k = h_W - 2L` loops `A^L`, every
other vertex `1/1`. Deleting the loops leaves in=out=1; the word itself is
an Euler circuit, so the reduced graph is one cycle, and the identical
loops can only be inserted at the unique visit to `A^{L-1}`. Hence the
Euler circuit, and the circular word, is unique up to rotation. I
corroborated this by full-fibre brute force over all words at the four
small cases above (the audited verifier does one brute-force case,
`(4,8,2)`, including a length-`10` rival).

**The upper bound.** `Sum_T = Sum_S + g` because the first `A`-run is long
enough (`h >= 2L`) that the only changed windows are `g` extra `A^L`
terms. Writing `Rbar = Sum_S/h`, `E Rbar = 1`, the exact algebra gives
`q_T/q_S - 1 = g(1-Rbar)/(h_T Rbar)`. The variance bound is
`Var(Rbar) <= 4991250 L/h^2`: each nonconstant term is a product of at most
three independent factors with second moment at most `55^3 = 166375`, a
read position lies in at most 4 terms (the word has four non-`A` letters;
the note says 5, which is true but not proved in the text), so a term
overlaps at most 15 terms and there are at most `30L` ordered overlapping
pairs; Cauchy-Schwarz gives `Var(Sum) <= 30L·166375`. The minimum
`Rbar >= (L-2)/(114L) >= 1/115` at `L >= 400` re-derives from
`s_t >= 1/57` and `45600 <= 115·398`.

**The chi-square line.** The exact identity is
`chi2(q_T||q_S) = E_{q_S}[(q_T/q_S-1)^2]
= (g^2/h_T^2) E_{q0}[(1-Rbar)^2/Rbar]`.
The audited note displays `E_{q0}[g^2(1-Rbar)^2/(h_T^2 Rbar^2)]`, i.e. one
extra power of `Rbar`. I verified the exact identity at
`L = 3, h = 6, g = 1` over all reads:
`chi2 = 647364907522687725934748077916152107128/
218160837200201762122039341827474473125 = 2.9673745106...`
(the same pair and value as the prior unequal-note audit's `F_3`/`T_3`
check). Since `Rbar >= 1/115`, both
`E[(1-Rbar)^2/Rbar] <= 115 Var(Rbar)` and
`E[(1-Rbar)^2/Rbar^2] <= 115^2 Var(Rbar)` hold, so the final bound
`C <= chi2 <= 115^2·4991250·L g^2/h_T^2/h^2 <= C_1 L g^2/h^4` is valid with
`C_1 = 115^2·4991250 = 66009281250`. The displayed equality is wrong; the
constant is right (and loses a factor `115` against the correct chain).

## 3. Item 2: the lower bounds and the variance ledger

**Theorem 4.3(i), the lcm bound.** `delta_a = freq_a(S)-freq_a(T)` is an
integer multiple of `1/lcm = g/(h_S h_T)`; the deltas sum to zero and are
not all zero, so `sum |delta_a| >= 2/lcm` and
`d = max |delta_a| >= (1/2)·g/(h_S h_T)` (even the weaker
`max >= sum/4` suffices). The audited support/TV theorem gives
`C >= (98/225)/lcm^2 = (98/225) g^2/(h_S^2 h_T^2) >= (98/225) g^2/h^4`
with `h = max(h_S,h_T)`. The support theorem is stated for `p_S != p_T`;
for unequal lengths this is Proposition 4.1 of
[nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md), which the
audited note does not cite. With that import the conclusion is correct.

**Theorem 4.3(ii), the mismatch bound.** For the family truth `S_h` and
`T` with `|T| != h`, not a rotation, and different letter frequencies,
`d >= g/(2H^2)`, `H = max(h,|T|)`, `Delta = lambda L d`. I re-derived the
ledger:

* under `q_{S_h}`: every window has at most four non-`A` letters, so for
  `a = A`, `Var(N_A) <= E[N_nonA^2] <= 16`, and for `a != A`,
  `N_a` has range at most 2, so `Var <= 1`; hence `Var(mu_S) <= 16` and
  `V_S <= L/4 + 16 <= L` at `L >= 400`;
* under `q_T`: `Var(N_a) <= L·E[N_a] <= L^2(freq_a(S_h)+d)` with the
  `A`-case using `|freq_nonA(S)-freq_nonA(T)| = |freq_A(S)-freq_A(T)| <= d`;
  with `freq_C(S_h) = 2/h`, `freq_G(S_h) = freq_T(S_h) = 1/h`,
  `h >= 2L`, this gives `V_T <= L/4 + lambda^2(2L+L^2 d) <= 3L+L^2 d`
  (I checked `L/4 + 2 lambda^2 L <= 3L` exactly at `L = 400`).

With the audit-repaired Chernoff lemma, case 1 (`2L^2 d <= 3L`) gives
`C >= lambda^2 L d^2/48 >= (lambda^2/192) L g^2/H^4`; case 2 gives
`C >= lambda^2 d/32 >= (lambda^2/64) L g^2/H^4`, using `H^2 >= L g`
(valid since `H >= h >= 2L` and `g <= H`). The stated weaker constant
`lambda^2/192 = 49/10800` is correct.

**The restriction is honest.** The ledger uses that the family truth has
only four non-`A` letters. For an arbitrary `S` the maximising letter can
be abundant in both words and `V_S <= L` fails; the note says so
explicitly and states (ii) only for `S_h`. This is the right scope.

## 4. Item 3: Corollary 4.4 and the `N*` consequence

`H = h+g <= 2h` gives `(lambda^2/192) L g^2/H^4 >=
(lambda^2/3072) L g^2/h^4 = (49/172800) L g^2/h^4`; Theorem 3.1 gives the
matching upper bound for the explicit rival `T_{h,g}`, which is a
letter-mismatch rival. So the mismatch slice is
`Theta(L g^2/h^4)` with explicit constants, and Theorem 4.3(i) gives the
uniform `Omega(g^2/h^4)`. Correct.

The two-point bound (Le Cam plus `TV(P^n,Q^n) <= sqrt(1-e^{-2nC})`) gives
`N* >= c t/C(S,T)` with `t = log2(1/delta)`; one may take `c = ln2/6` for
`delta <= 1/8`. With `C <= C_1 L g^2/h^4`, `N* >= c t h^4/(L g^2)`. At
`g = 1` this is `c t h^4/L`, which is `X5(2)`'s order
`c_B B^4 t/L` (`c_B = 1/52500`) when `B = Theta(h)`, and is weaker when
`B >> h`. In either case it does not force `N*` beyond the known `X5(2)`
order. The note's further statement that an lcm-scale pair would enlarge
`N*` by a factor `L` is correct and is explicitly left open; the target
`N_A <= C N*` is unchanged. No target change is forced.

## 5. Item 4: Reduction 6.1 and what stays open

Suppose an `O(nL)` procedure outputs a list containing the truth and every
`C_506 cap R2_open'` rival with `C(q_S,q_T) <= tau`, of size `2^{c'u}`.
ML on the list has error at most `2^{c'u} e^{-n W*}` because every rival
has separation at least the worst-case `W*`. At `n = O(u/tau)` the error is
`2^{-u}` only if `W*/tau` is bounded below, i.e. `tau <= C W*`; and the
branch is at `N*` scale, `N_q = O(u/tau) = O(N*) = O(u/W*)`, only if
`tau >= c W*`. Hence `tau = Theta(W*)` is exactly the constant-factor
condition, as the note concludes. The parenthetical in the audited note
("(P-sound) needs `tau <= W*`, containment needs `tau >= W*`") attributes
the second condition to containment rather than to the branch's sample
size; the conclusion is unaffected.

`W*` is pinned only up to a factor `L`: the uniform lower bound is
`Omega(g^2/h^4)` and the family gives `O(L g^2/h^4)`. The note says exactly
this and does not claim the constant. It also records a real negative
finding: at `tau = c/h^2` every divisor `g <= c'h/sqrt(L)` gives a near
rival, so "few near rivals" does not follow from separation alone.

Every status line is honest: the decoder and the `(P-sound)`/`(P-complete)`
certificates are **not constructed and not refuted**, `R2_open'` is not
discharged, and full `X8'` and milestone 2 stay **open**. Nothing open is
called proved.

## 6. Item 5: verifier, merge safety, co-author trailer

**Verifier.** `python3 verify_506_r2_open_rivals.py` ends
`r2-open-rivals checks passed (189 exact checks)` in about five seconds. It
uses only `int`, `Fraction`, `Counter`, `product` and `math.factorial`;
there is no float comparison and no Monte Carlo. The count `189` is what
the script reports. The checks are exact; some are weak (e.g.
`check(d > 0)` after defining `d = g/(2h^2)`, `check(Fraction(1,1)==1)`,
and block `E` mostly checks arithmetic identities), and block `D` checks
the variance inequality rather than the value. None is false, and the
substantive checks (full fibre at `(4,8,2)`, de Bruijn degrees and loops at
`L = 400`, the window identity, the incidence count) are real.

**Merge safety.** `origin/optimal-noisy = bb8baed` is the newest tip;
`git merge-base origin/optimal-noisy 82c4702 = 704ed1f` (the branch base,
an ancestor of the tip). `git log --merges origin/optimal-noisy..82c4702`
is empty (the range is exactly the two non-merge commits `ef008ad`,
`82c4702`). `git merge-tree --write-tree origin/optimal-noisy 82c4702`
exits `0` with tree `bfe8c6c6d4cfa5286db0d52f09b6aa8930da4225` and no
conflicts; the branch adds only the two new files, which do not exist on
the tip.

**Co-author trailer (finding only).** Both commits are authored and
committed by `Otto Jung <otto.jung@vauplace.com>`, signed with key
`1BEDDF96D7B1BA2B`, and both carry the trailer
`Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>`.
Under the repository's attribution policy a co-author trailer should
credit the actual contributor by institutional role or actual managed
agent identity; a model name with a local email is neither a durable
managed-agent identity nor a statement of independent authorship. I did
not edit the branch.

## 7. Non-blocking remarks

1. Theorem 3.1 proof: the exact `chi2` has `Rbar` (not `Rbar^2`) in the
   denominator. The bound with `115^2` is still true; the sharper chain
   uses `115`.
2. Theorem 4.3(i): cite the cross-length `p_S != p_T` proposition when the
   support/TV theorem is invoked.
3. Lemma 2.3: prove "a read position lies in at most 5 nonconstant terms"
   (in fact at most 4) or cite the verifier check.
4. Reduction 6.1: swap the two parenthetical conditions to match the
   actual requirements (`tau <= C W*` for the error exponent at
   `n = O(u/tau)`, `tau >= c W*` for `N_q = O(N*)`).
5. Status line: `704ed1f` is no longer the newest tip (`bb8baed` is); the
   merge into the newest tip is clean.
6. Lemma 2.1 proof: `8L/25-1 >= 127` is false for the middle `R2_open'`
   tier (`29L/100-1 = 117.9` at `L = 410`); the exact minimum still far
   exceeds `dmin <= 2`.
7. Numbering is inherited from earlier notes (Theorem 3.1 sits in Sec. 2.3,
   Theorem 4.3 in Sec. 3); it is a readability point only.

## Ledger

* **Question.** Independent adversarial audit of the `R2_open'` rivals note
  at `82c4702`: (1) the family `S_h`/`T_{h,g}` in `C_506 cap R2_open'` with
  singleton fibre, `gcd` and the explicit upper bound; (2) the lcm lower
  bound, the mismatch lower bound with its variance ledger and restriction;
  (3) Corollary 4.4 and the `N*` consequence; (4) Reduction 6.1 and the
  honesty of the open status; (5) verifier exactness, merge safety and the
  co-author trailer.
* **Result.** Items 1-5: **PASS** on the statements. Two proof-line
  defects (`chi2` displayed with `Rbar^2`; the constant `115^2` remains
  valid; the `R2_open'` threshold numeral `127` fails for the middle tier
  at `L = 410` but `dmin <= 2` is far below it), one uncited hypothesis
  (cross-length `p_S != p_T`), and wording remarks (Reduction 6.1
  parenthetical, `X5(2)` comparison, stale tip line). The audited verifier
  runs `189 exact checks`; the independent audit verifier runs
  `234 exact checks`. Merge into `bb8baed` is clean and the range has no
  merge commits. Co-author finding: both commits carry
  `Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>`.
* **Epistemic class.** Independent audit: analytic re-derivations
  conditional on the audited imports at their scopes, exact finite
  computations in the 234-check audit verifier, and a separate run of the
  audited 189-check verifier. No Lean, no general lower bound against
  `O(nL)` algorithms, no milestone completion.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`; `C_506`,
  `R2`, `R2_open'` as quoted; the audited support/TV theorem with
  cross-length `p_S != p_T`; the unequal note's Bernstein lemmas with the
  audit repair; Definition P/V, shared `VERIFY_u`, `X5(2)` with
  `c_B = 1/52500`.
* **Evidence.** The re-derivations in Secs. 2-6;
  [`verify_506_r2_open_rivals_audit.py`](verify_506_r2_open_rivals_audit.py)
  (234 exact checks); the audited verifier run separately (189 checks);
  the git commands of Sec. 6; the notes cited in the header.
* **Failed approaches.** Reading the displayed `chi2` equality as exact
  (it is not; the `Rbar^2` constant is merely a valid upper bound); using
  the lcm theorem without `p_S != p_T`; treating the `X5(2)` comparison as
  order-exact for all `B` (it is exact at `B = Theta(h)` only); trusting
  the "few near rivals" heuristic from separation alone (the note's own
  divisor count refutes it).
* **Recommended next packet.** (i) Decide `W*` within a constant for
  general slices (the lcm-scale pair question) or extend the variance
  ledger past the family truth. (ii) Build the `O(nL)` candidate list of
  Reduction 6.1 for the `F_L` slice, where `W*` is pinned, and test it
  against the shared `VERIFY_u`. (iii) On the source branch, apply the
  `chi2` display repair and cite the cross-length `p_S != p_T`
  proposition.
* **Branch and commit.** `research/506-s49-r2oaudit-20261212`, based on
  `origin/optimal-noisy` at `bb8baed`; the verifier and this note are
  committed on the branch (signed commits). Not merged.
