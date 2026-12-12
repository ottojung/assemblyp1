# Independent audit of the `R2_open'` worst-case separation `W*` note (#506 milestone 2, `X8'`)

Status: **independent audit**, session 49, 2026-12-12, branch
`research/506-s49-r2waudit-20261212`, based on `origin/optimal-noisy` at
`208f4e8` (the newest tip when this audit was written). The auditor wrote
neither the audited note nor its verifier. The audited objects are
`docs/research/r2-open-wstar-506.md` and
`docs/research/verify_506_r2_open_wstar.py`, fetched from
`origin/research/506-s49-r2wstar-20261212` at `b6daa59a` (one signed commit
on `5e477498`, an ancestor of the current tip). The audited branch was not
edited. Exactly `epsilon = 1/20` throughout; no other noise rate is
considered. No Lean, no manuscript change, no milestone completion; full
`X8'` and milestone 2 remain open.

Context read on `origin/optimal-noisy` at `208f4e8`:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (scope
lock), [r2-open-rivals-506.md](r2-open-rivals-506.md) with
[r2-open-rivals-audit-506.md](r2-open-rivals-audit-506.md),
[r2-low-distance-unequal-506.md](r2-low-distance-unequal-506.md) with
[r2-low-distance-unequal-audit-506.md](r2-low-distance-unequal-audit-506.md),
[r2-low-distance-closure-506.md](r2-low-distance-closure-506.md) with
[r2-low-distance-closure-audit-506.md](r2-low-distance-closure-audit-506.md)
(the lcm theorem), [composition3-promise-506.md](composition3-promise-506.md)
(Definition P/V, `X5`), [shared-verify-composition-506.md](shared-verify-composition-506.md)
(`VERIFY_u`), and [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
(cross-length `p_S != p_T`).

Companion finite verifier:
[`verify_506_r2_open_wstar_audit.py`](verify_506_r2_open_wstar_audit.py)
(standard library only; exact `int`/`Fraction` arithmetic in every check except
the clearly labelled block G; it imports neither the audited verifier nor any
shipped verifier and re-derives the channel moments, the window-variance
identity, the ledger arithmetic, the membership data, the `L = 12` survivor,
the BEST count, the corrected read-law evidence and the lcm bookkeeping from
the definitions). It prints
`r2-open-wstar audit checks passed (288 exact checks; block G is float evidence)`
in about fourteen seconds on this host. The audited verifier was run
separately: it prints `OK: 126 exact checks passed (blocks A-I), block J is
float evidence` in about half a second.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Lemma 3.1, the exact window-variance identity | **PASS**: the identity and its derivation are correct under the stated conditions; the accompanying `Theta(L^2)` obstruction claim needs `L` not close to `h` (minor) |
| 2 | Theorem 3.2, the sparse-truth `L`-factor bound and `k = 4` | **PASS on the bound**: every inequality re-derives and `49/32400` is correct; the proof line `V_S <= (k+2)L` needs `k = O(L)`, omitted from the statement (the statement survives via the lcm bound), and one citation is misattributed |
| 3 | The combined `W*` claims and imported scopes | **PARTIAL**: the adjacent same-`gcd` `Theta` is correct; the `F_L` `Theta` is justified only at `h_T = 2L+1`; the general sparse-truth claim has only the lower bound; the general upper bound is only for family truths; the letter-matching lcm-scale statement is correct; `W*` is not precisely quantified |
| 4 | Proposition 6.1, the conditional list certificate | **PARTIAL**: the union-bound/`N_q` arithmetic is correct, but "promise-certified branch (Definition P)" is not proved: `(P-sound)` over all truths and the `VERIFY_u` certificate are missing (the note's own remaining obligations say so); containment and the size bound are correctly left open |
| 5 | `L = 12` rival, `L in {5,6}`/`beta in {2,3}` census, float block | **MIXED**: the `L = 12` rival passes independently; the `beta`-block census is **not reproducible** (family undefined, no verifier block, wording inconsistent); the float block is labelled evidence but is **numerically wrong** (wrong read law), so its ratios cannot be cited |
| 6 | Statuses, verifier exactness, merge safety | **PASS on merge and on "no impossibility"**; **PARTIAL on statuses** (two overclaims, below); the verifier runs and is exact in blocks A-I, but block J is wrong |

Headline: **no false theorem is proved in the audited note, and its open
status is honest, but two prose claims are stronger than what is proved
(`W* = Theta` for general sparse truths and "promise-certified" in
Proposition 6.1), one finite census is unreproducible, and the labelled float
evidence is computed from an incorrect read law.** Nothing here changes the
open status of `X8'` or milestone 2, and no impossibility is claimed.

## 1. Method

I re-derived every analytic claim of the audited note from the definitions
and the cited audited statements, without using the audited text's arithmetic
as an input. I wrote the independent verifier listed above for the finite
instances and arithmetic identities. I also ran the audited verifier
separately. No verdict rests on agreement between agents: each is either a
re-derivation recorded here or an exact computation in my verifier.

## 2. Item 1: Lemma 3.1 (window-variance identity)

**Statement.** For a circular word `W` of length `h`, a letter `a`,
`f = freq_a(W)` and `p_d(a,a) = #{s : W_s = W_{s+d} = a}/h`,

```
Var_X(N_a(X)) = L f (1-f) + 2 sum_{d=1}^{L-1} (L-d) (p_d(a,a) - f^2),
```

`X` uniform on the `h` starts.

**Re-derivation.** `N_a(X) = sum_{i<L} 1[W_{X+i} = a]`. Expanding the
variance gives `sum_i Var(1_i) + 2 sum_{i<j} Cov(1_i,1_j)`. Each indicator is
Bernoulli `f`, so each variance is `f(1-f)` and there are `L` of them. For
`j - i = d`, circular uniformity of `X` makes `(W_{X+i}, W_{X+i+d})`
distributed as `(W_s, W_{s+d})` with `s` uniform, so the covariance is
`p_d(a,a) - f^2`, and there are `L-d` such pairs. This is exactly the
displayed identity. It holds for every `L >= 1` (including `L = h` and
`L > h`, where windows wrap), for every letter, and for non-primitive `W`: no
further condition is used. My verifier checks it exhaustively on
`AACC`, `ACGTACGT`, `AAAAC`, `AACCAA`, `ACGT`, `A^7 C`, for `L = 2..len+3`
and every letter (block B), all with exact `Fraction`s.

**Minor finding (asymptotic reading, not the identity).** The note concludes
that a truth with long runs, e.g. `A^{h/2} C^{h/2}`, has variance
`Theta(L^2)`. That is true while `L` stays a bounded fraction of `h` away
from `h`, but false for `L` close to `h`: at `h = 100`, the exact variance is
`208.5` at `L = 50`, `1/4` at `L = 99`, and `0` at `L = 100` (my verifier
checks the last two exactly and the first as `> 100`). The obstruction
argument needs `L <= h/2` (or `h/L` bounded away from 1), which is not stated.
The exact identity is unaffected.

## 3. Item 2: Theorem 3.2 (sparse-truth ledger)

**Statement.** For `L >= 400`, `k >= 1`, a truth `S in C_506` with at most `k`
non-`A` letters and an unequal-length rival `T in C_506`, not a rotation,
with different letter frequencies:

```
C(q_S,q_T) >= (lambda^2/(96(k+2))) L g^2/H^4,   g = gcd(h_S,h_T), H = max(h_S,h_T).
```

**Re-derivation of the chain.** The maximising letter `a` has
`d = max_a |freq_a(S) - freq_a(T)|`, `Delta = lambda L d`, and the
audit-repaired Lemma 4.3 gives `C >= (1/8) Delta^2/(V + L Delta)` whenever the
letter-count Bernstein bound holds under both laws with proxy `V`. Each
nonzero frequency difference is an integer multiple of `g/(h_S h_T)` and the
differences sum to zero, so at least two are nonzero and
`d >= g/(2 h_S h_T) >= g/(2H^2)`; this is correct.

Under `q_S`, every window has at most `k` non-`A` letters, so
`Var(N_A) = Var(N_nonA) <= E[N_nonA^2] <= k^2` and, for `a != A`,
`Var(N_a) <= k^2`; hence `V_S <= L/4 + lambda^2 k^2 <= L/4 + k^2`.

Under `q_T`, `Var(N_a) <= L E[N_a] = L^2 freq_a(T)` (as `N_a <= L`); for
`a != A`, `freq_a(T) <= freq_a(S) + d <= k/h_S + d` and `L^2 k/h_S <= kL`
because `h_S >= L`; for `a = A`, `freq_nonA(T) <= k/h_S + d` and
`Var(N_A) = Var(N_nonA) <= L^2(k/h_S + d)`. Hence
`V_T <= L/4 + lambda^2(kL + L^2 d) <= (k+2)L + L^2 d`.

Then `V <= (k+2)L + L^2 d`. In case 1 (`L^2 d <= (k+2)L`),
`V + L Delta <= (3+lambda)(k+2)L <= 3(k+2)L` since `lambda <= 1`, so
`C >= lambda^2 L d^2/(24(k+2)) >= lambda^2 L g^2/(96(k+2)H^4)`. In case 2,
`V + L Delta <= 3L^2 d`, so `C >= lambda^2 d/24 >= lambda^2 L g^2/(48 H^4)`
using `d >= g/(2H^2)` and `H^2 >= L g`. The weaker constant is the first, and
`lambda^2/(96·6) = 49/32400` at `k = 4`. All correct.

**Findings.**

1. **The line `V_S <= L/4 + k^2 <= (k+2)L` needs `k = O(L)`**, which the
   theorem statement does not assume. At `L = 400` it holds at `k = 401` and
   fails at `k = 402` (my verifier checks both sides). Since `k` is meant as
   an absolute constant this is harmless in intended use, and the theorem is
   in fact true for all `k`: when `k` is large the imported lcm bound
   `(98/225) g^2/H^4` already dominates the theorem's target
   `(lambda^2/(96(k+2))) L g^2/H^4` (checked at `L = 400`, `k = 1000`). The
   proof should say this instead of silently assuming the line.
2. **Citation slip.** The quantisation `d >= g/(2 h_S h_T)` is attributed to
   "Lemma 4.1 of the unequal note", but in the unequal note Lemma 4.1 is the
   Bernstein mgf lemma; the general quantisation is Lemma 4.1 of
   [r2-open-rivals-506.md](r2-open-rivals-506.md) (the unequal note derives it
   only for `F_L`, with `d >= g/(4Lh)`). The inequality itself is correct.
3. The rival class is as stated: unequal length makes "not a rotation"
   automatic, and frequency mismatch is exactly what makes `d > 0` and the
   quantisation non-trivial. The theorem is a genuine class extension of the
   audited `S_h` ledger.

## 4. Item 3: the combined `W*` claims and their scopes

`W*` is defined in the note as "inf over unequal-length rivals `T` of a
truth/class of `C(q_S,q_T)`". The symbol is used both for a per-truth
closest-rival separation (Reduction 6.1) and for a quantity compared across
slices; the note never fixes the quantifier. That ambiguity is the root of
the scope findings below.

| Claim in the note | What the imported notes actually prove |
|---|---|
| `F_L` slice: `W* = Theta(1/(L h_T^2))` | lower bound `49/(43200 L h_T^2)` for **every** rival `T` (unequal Thm 4.4, audited); upper bound `143498438/(L(2L+1)^2)` only for `T_L`, i.e. at `h_T = 2L+1` (unequal Thm 3.4, audited). So the `Theta` is justified at `h_T = 2L+1`; for a slice restricted to `h_T = Theta(L)` it gives `W* = Theta(1/L^3)` (the upper witness lies in the slice and the lower bound is uniform there); at other `h_T` only the lower bound is imported |
| Adjacent same-`gcd` mismatch slice: `Theta(L g^2/h^4)` | correct: lower `(lambda^2/3072) L g^2/h^4` from Thm 4.3(ii) with `H <= 2h` and upper `C_1 L g^2/h^4` from the family, at the audited scopes ([r2-open-rivals-506.md](r2-open-rivals-506.md) Cor. 4.4) |
| Sparse truth `S`, mismatch `T`: `Theta(L g^2/H^4)` | only the lower bound is new (Thm 3.2); the matching upper bound is known only for `S = S_h` from the run-insert family. The note's own table says "Theta on slices containing `S_h`", but its short answer and ledger say `Theta` for "every pair class whose truth side is sparse" |
| `Omega(g^2/h^4) <= W* <= O(L g^2/h^4)` in general | the lower bound is the lcm theorem per pair (with the `p_S != p_T` hypothesis); the upper bound is proved only for the family truths `S_h`, not for an arbitrary truth |
| Letter-matching rivals of `F_L`: lcm scale `~1/h^2` from below | correct: if letter frequencies agree, `m >= 2`, `freq_G(T) = 1/(2L)` forces `2L | h_T`, `lcm = h_T`, and closure Sec. 4.2 gives `C >= 2lambda^4/h_T^2`, which is `>= 2lambda^4 g^2/H^4`, i.e. at the lcm scale; the `L`-scaled `4L^3/h_T^4` is not proved |

Two further points. First, the lcm theorem is stated for `p_S != p_T`; for
unequal-length class pairs this is [nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md)
Proposition 4.1, which the audited note does not cite (it imports only Theorem
3 of that note). The hypothesis does hold, so the bound is applicable, but the
citation is incomplete. Second, the note's `F_L` comparison "`g^2/H^4 <= 1/h_T^2`"
is correct because `g = 2L <= h_T`.

## 5. Item 4: Proposition 6.1 (conditional list certificate)

**What re-derives.** Suppose the list contains `F_L`, every `T in C_506 cap
R2_open'` with `|T| <= B` and `C(q_{F_L},q_T) <= tau`, and has size
`<= 2^{c'u}`. For `T != F_L` in the list, `C >= W*`, and the union bound plus
the Chernoff bound gives error at most `2^{c'u} e^{-n W*}`. With
`W* >= c_W/(L B^2)` (the `F_L` lower bound with `h_T <= B`), at
`n = (c'+1)(ln 2) u L B^2/c_W` the exponent is exactly `-u ln 2`, so the error
is `2^{-u}`. Against `X5(2)`'s `N* >= c_B B^4 u/L`, the scale
`N_q = C_q u L B^2` satisfies `N_q/N* <= C_q L^2/(c_B B^2) <= C_q/(4c_B)` for
`B >= 2L`, so `c_q = O(C_q)` exists. This arithmetic is correct
(my verifier block F).

**What does not re-derive: "promise-certified branch (Definition P)".**
Definition P requires both clauses. `(P-complete)` is argued only for the
truth `F_L` (condition 1), which is acceptable only if the home class is the
singleton `{F_L}`. `(P-sound)` is quantified over **every** truth
`S in C_506` with `|S| <= B`, and it requires that no verified wrong word be
returned. The proof's union bound compares list rivals with the likelihood of
`F_L`; if the actual truth `S` is not in the list (nothing in the hypotheses
forces it in), the returned word is some list member, and nothing bounds the
probability that it is a rotation of `S` (when the list is dominated by the
`F_L` neighbourhood it can be `F_L`, which is not a rotation of `S`). So
`(P-sound)` is not established. Also, a Definition-P branch must return `(g, C)` with
`VERIFY_u(C,...)` accepted; the proposition proves a statistical statement
about a word, not the certificate. The note's own Sec. 6.2 lists exactly these
two items as remaining obligations (items 2 and 3), which contradicts the
proposition's claim that the branch is already promise-certified. A further
missing hypothesis in the error step is `|T| <= B` for every list member:
`W* >= c_W/(L B^2)` needs it, while condition 2 constrains only rivals of
length `<= B`.

The containment and the `2^{c'u}` size bound are indeed correctly left open,
and the note explicitly says the list is not constructed.

## 6. Item 5: finite claims and the float evidence

**`L = 12` rival: PASS.** For `F = A^{11} C G T A^9 C` and
`W = A^9 C A C G T A^9 C A^{21} C G T` (length 48 = 4L), my verifier confirms
exactly: `W` has twice `F`'s letter counts (`A:40, C:4, G:2, T:2`), twice its
adjacency counts, and equal lag-`11` and lag-`10` pair frequencies (as
fractions of the word length); `W` is primitive; and the BEST count is one
(`t_r * prod (outdeg-1)! = prod m_e! = 58060800`, on a graph with 35 distinct
windows, 33 vertices and maximum edge multiplicity 10). I validated my BEST
implementation against brute-force Euler-circuit enumeration on a small
graph. So `W` is a primitive singleton-fibre word matching the listed
statistics, and the note's conclusion that count matching alone cannot bound
the list is supported by this finite instance.

**`L in {5,6}`, `beta in {2,3}` census: NOT REPRODUCIBLE.** The family is
introduced only as "words whose runs are `A^{b_1} C A^{c_1} CGT ...` with
`b_j + c_j = beta L - 4`" (Finite finding 1). The ellipsis and the indices are
not defined, no exact list of words is given, and the audited verifier has no
block for this census (its blocks A-I are channel, variance identity, ledger
arithmetic, `F_L/T_L` data, window identity/fibre at `L = 27,50`, family
bookkeeping, lcm quantisation, two-block, and the `L = 12` survivor). The
claim therefore cannot be checked from the shipped artifacts, and "exact" is
not supported by a computation I can run. The ledger wording is also
inconsistent: it says the two lags "separate all tested count-matching rivals
at `L <= 16`" and then that a survivor matching both lags exists at `L = 12`;
both can hold only if the tested families differ, which the note does not
say. Under the natural reading I could reconstruct
(`A^{b_1} C A^{c_1} C G T A^{b_2} C A^{c_2} C G T` with
`b_j + c_j = beta L - 4`), the `L = 12` survivor has run sums `10` and `30`,
not `20` and `20`, so it need not belong to the censused family; but this is
my reconstruction, not the note's definition.

**Float evidence block: labelled, used for no theorem, but wrong.** Block J is
explicitly labelled as floating-point evidence, and no theorem of the note
uses it. However, its read sums use `57^{#matches(y,W_x)}`, which is not the
read likelihood: for a position with `W_x[i] = A = y_i` the true residual
factor is `1` (not `57`), and for `W_x[i] != A`, `y_i = A` it is `1/57` (not
`1`). Exact counterexample: `w = AC`, `L = 2`, `y = AA`, true residual sum
`R_AC + R_CA = 2/57`, while the audited formula returns `114` (my verifier
checks both exactly). Recomputing the three families with the correct law
gives ratios `C/(L g^2/H^4)`: `F_L/T_L` `52.94, 68.26, 84.1`;
two-block proportional `18.6, 33.95, 54.05`; equal-frequency `13.84, 13.7,
13.64` for `L = 4,5,6` - not `285, 447, 650`, `5.9, 12.9, 24.0`,
`0.70, 0.87, 1.04`. The qualitative conclusion "no lcm-scale pair found"
happens to survive (all corrected ratios are well above 1), but the quoted
`0.70` minimum is an artifact of the wrong law and must not be cited.

## 7. Item 6: statuses, verifier exactness, merge safety

**Statuses.** The note does not call any open item proved: `W*` is said to be
undecided in general, the lcm-scale pair is "not found, not excluded", the
list is "not constructed", `(P-sound)`/`(P-complete)` and milestone 2 stay
open, and no impossibility is claimed. That is honest. The two exceptions are
the overclaims recorded above: "promise-certified branch (Definition P)" in
Proposition 6.1, and `W* = Theta` for every sparse truth in the short answer
and ledger. The commit message's "pins `W*` on the sparse/mismatch classes"
inherits the second.

**Verifier.** `python3 verify_506_r2_open_wstar.py` runs in about half a
second and ends `OK: 126 exact checks passed (blocks A-I), block J is float
evidence`. I recomputed its key numerals independently: `E_q0 r^2 = 46327/855
<= 55`, `115^2·4991250 = 66009281250`, `lambda^2/192 = 49/10800`,
`lambda^2/3072 = 49/172800`, `lambda^2/768 = 49/43200`, `2lambda^4 = 76832/50625`,
`143498438 = ceil(115·2495625/2)`, and the `L = 12` survivor and BEST count
(above). Blocks A-I use only `int`/`Fraction`; block J is float (and, as shown,
incorrectly computed). One structural weakness: the verifier does not check
either of the two finite findings of Sec. 6.2 of the note, so the note's
"exact" finite claims are only partly covered by its own verifier.

**Merge safety.** `git merge-base origin/optimal-noisy b6daa59a = 5e477498`,
`git log --merges origin/optimal-noisy..b6daa59a` is empty (the range is the
single non-merge commit `b6daa59a`), and
`git merge-tree --write-tree origin/optimal-noisy b6daa59a` exits `0` with
tree `88193daa175cc955cc46df0ee2eef5e506cbcfc6` and no conflicts: the branch
only adds the two new files, which do not exist on the tip. The commit is
authored and committed by `Otto Jung <otto.jung@vauplace.com>`, signed with
key `1BEDDF96D7B1BA2B` (good signature, unknown trust), and carries
`Co-authored-by: SubQ Savant 1.4 Free <subq-savant@opencode.local>` (same
trailer finding as the earlier `R2_open'` audit; reported, not edited).

## 8. Findings

1. **Scope (major prose):** `W* = Theta(...)` is asserted for every sparse
   truth, but the upper bound is proved only for `S_h`; for the `F_L` slice the
   upper bound is only at `h_T = 2L+1`.
2. **Definition-P overclaim (major prose):** Proposition 6.1 does not prove
   `(P-sound)` over all truths or the `VERIFY_u` certificate; the note's own
   Sec. 6.2 lists both as open.
3. **Evidence bug (major finite):** block J's read law is wrong
   (`57^{#matches}`), so its ratios are invalid; corrected ratios are in
   Sec. 6.
4. **Unreproducible census:** the `beta`-block family is undefined and has no
   verifier block; the ledger wording around it is inconsistent.
5. **Proof condition missing:** Theorem 3.2's `V_S` line needs `k = O(L)`
   (statement survives via the lcm bound).
6. **Minor:** quantisation misattributed to the unequal note's Lemma 4.1;
   `p_S != p_T` for unequal lengths (nstar8 Prop. 4.1) not cited; the
   `Theta(L^2)` obstruction needs `L` not close to `h`.

## Ledger

* **Question.** Independent adversarial audit of the `R2_open'` `W*` note at
  `b6daa59a`: Lemma 3.1, Theorem 3.2, the combined `W*` claims and their
  imported scopes, Proposition 6.1, the finite claims and evidence block, and
  the status/verifier/merge facts.
* **Result.** Items 1-6 as in Sec. 0. Lemma 3.1, Theorem 3.2's bound and
  `k = 4` value, the adjacent-slice `Theta`, the lcm-scale letter-matching
  statement, the `L = 12` survivor and merge safety pass. `W*` is not pinned
  in general; the `F_L` `Theta` is scope-limited; Proposition 6.1 is a
  statistical reduction, not a Definition-P branch; the `beta` census is
  unreproducible; block J is numerically wrong. No false theorem, no
  impossibility, no milestone completion.
* **Epistemic class.** Independent audit: analytic re-derivations conditional
  on audited imports at their scopes, exact finite computations in the
  independent 288-check verifier, and a separate run of the audited
  126-check verifier. Block G is float evidence only. No Lean.
* **Assumptions.** `#506` scope lock; exactly `epsilon = 1/20`; `C_506`,
  `R2`, `R2_open'` as quoted; the audited lcm theorem with cross-length
  `p_S != p_T`; the unequal note's Bernstein lemmas with the audit repair;
  Definition P/V, shared `VERIFY_u`, `X5(2)` with `c_B = 1/52500`.
* **Evidence.** The re-derivations in Secs. 2-7;
  [`verify_506_r2_open_wstar_audit.py`](verify_506_r2_open_wstar_audit.py)
  (288 exact checks plus labelled float evidence); the audited verifier run
  separately (126 checks); the git commands of Sec. 7.
* **Failed approaches.** Trying to reconstruct the `beta`-block family from
  the note's ellipsis (ambiguous; no honest verdict possible); reproducing
  block J as stated (the read law is wrong, so the numbers do not reproduce);
  reading `W* = Theta` as a pointwise statement for every `h_T` (the upper
  bound exists only at `h_T = 2L+1`).
* **Recommended next packet.** (i) Recompute or delete block J, and define and
  verify the `beta`-block census exactly. (ii) Restate `W*` with an explicit
  quantifier and mark which slice statements have both bounds. (iii) Prove
  `(P-sound)` for the list branch or restrict Proposition 6.1 to the `{F_L}`
  home class; add `|T| <= B` for list members. (iv) Decide the lcm-scale pair
  question, first for letter-matching `h_T = Theta(L)`.
* **Branch and commit.** `research/506-s49-r2waudit-20261212`, based on
  `origin/optimal-noisy` at `208f4e8`; the verifier and this note are
  committed on the branch (signed). Not merged.
