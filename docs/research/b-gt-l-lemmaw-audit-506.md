# Independent audit of Lemma W's span-`L` piece: the pinning, the pair separation and the restricted obstructions pass, with four text repairs (#506, milestone 2)

Status: **independent audit, PASS with repairs R1-R4; not a new result.**
Session 50, 2026-12-15, branch `research/506-s50-bgtlwaudit-20261215`, based on
`origin/research/506-s50-bgtlw-20261215` at `a5a58a31` (itself based on
`origin/optimal-noisy` at `6e26fab9`). The audited packet is
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md), its finite verifier
[verify_506_b_gt_l_lemmaw.py](verify_506_b_gt_l_lemmaw.py) and the O7 progress
entry of [m2-gap-map-506.md](m2-gap-map-506.md). I wrote none of it and did not
reuse its code: my independent verifier is
[verify_506_b_gt_l_lemmaw_audit.py](verify_506_b_gt_l_lemmaw_audit.py)
(22,384 exact checks, standard library and `fractions.Fraction` only, no
randomness, no floating point in any decision).

Scope lock and benchmark: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
and issue #506, milestone 2 - exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`, branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L`, `0 < delta <= 1/8`; worst-case
word-RAM `O(nL)`. No other noise rate is considered. This audit does not
close Lemma W or O7 and proves no general lower bound; nothing here is Lean.

Labels: **PASS**, **PASS with repair**, **FAIL**; repairs are R1-R4.

## 0. Verdict

| # | Item | Verdict |
|---|---|---|
| 1 | `E[T_w]`, `E[T_w^2]`, `V = 3307/3136`, gaps `1/m`, `Var = Theta(V^L)` asymptotics, literal read law | **PASS** |
| 2 | Width-9 `2`-sigma threshold `695 -> 671` | **PASS with repair R1** (exact-variance threshold is right; the comparison was off by one) |
| 3 | Order-2/order-3 cells, variances, Bernstein constant `2^20`, length-blindness, `O(nL)` | **PASS** (R4 clarifies the one-sided step) |
| 4 | Audited constants `2^43`/`2^15`/`2^60` and their scope | **PASS** |
| 5 | "Separated at `C N*`" against `N* >= c_B B^4 t/L` for `B > L` | **PASS** (also checked at `B = h`) |
| 6 | `KL = Theta(L^{-2})` per read; no proved `O(nL)` LLR | **PASS** |
| 7 | Obstruction pairs: class membership, fibres, equal marginals at the stated orders; restricted-model wording | **PASS** (R2 fixes a displayed factor) |
| 8 | The pair separation is not overclaimed as a general certificate | **PASS** |
| 9 | `h_min(g_L) = L+6` in §0 | **PASS with repair R3** (it is a width-9 statement) |

## 1. What was audited, and how

The branch note attacks Lemma W of
[b-gt-l-width9-506.md](b-gt-l-width9-506.md) §0/§8 on the residual pair

```
S_L = A^(L+5) C,                h = L+6,
g_L = A^(L+12) C A^(L-2) C,     m = 2L+12 = 2h,
```

both primitive and in `C_506(L)` for `L >= 10` (**imported audited**,
psound-wide Proposition 4.1; the audit there recomputed membership for
`L = 10..32` by complete fibre enumeration). It claims four things: P1 (exact
pinning of `E[T_w^2]` at the four separating width-`L` coordinates, with
`Var(T_w) = Theta(V^L)`), P2 (the pair is separated at `C N*` by noisy
span-`L` order-2 and order-3 marginals, simple-vs-simple at `2^20 N*` and as
studentised certificates at the audited `2^43`/`2^15`/`2^60`), P3 (exact
restricted-model obstructions for span `< L`, order `<= 2`, order `<= 3` and
studentised width-`L` coordinatewise checks), and a KL/LLR remark.

I re-derived every finite claim from scratch under the literal read law

```
q_W(y) = (1/|W|) sum_{r in Z_|W|} prod_i K(W_{r+i}, y_i),
K(a,a) = 19/20, K(a,b) = 1/60 (a != b),
```

with my own code, and checked the analytical steps by hand (they are listed
below with their exact inputs). The branch's own verifier was run only to
confirm its reported count: it prints `19,870` exact checks, all passing, as
the note says. Its `C_506` membership for the finite obstruction pairs is
recomputed exhaustively there; I recompute the same memberships with an
independent implementation and get the same fibres.

## 2. Item 1 - exact pinning, gaps and variance asymptotics: PASS

**Channel algebra.** `K` has row sums `1`; `M` with diagonal `59/56` and
off-diagonal `-1/56` satisfies `M K = K M = I` (all 32 entries checked). The
per-coordinate second-moment factor
`sum_a M(t,a)^2 K(s,a)` is `V = 3307/3136` for `s = t` and `U0 = 59/3136`
otherwise (all 16 pairs), computed from the definition and not from the
note's values; `V = 1 + 171/3136` and `(59/56)^2 > V`.

**Literal read law.** At `L = 3,4,5`, summing over all `4^L` reads `y` with
exact `q_W(y)` for both truths and for the four separating words plus a
middle single-`C` word:

```
E[T_w]   = sum_y q_W(y) prod_i M(w_i, y_i)   = D_w(W)/h,
E[T_w^2] = sum_y q_W(y) prod_i M(w_i, y_i)^2 = (1/h) sum_r V^match(r,w) U0^(L-match(r,w)),
```

and the pair `(0,L-1)` cell `CC` and the triple `(0,1,L-1)` cell `(C,A,C)`
match their closed forms by literal summation, under both truths. So the
start-conditioned factorisation (Lemma F) is checked against the literal law,
not only against itself.

**Classification and closed forms.** For `L = 4..30`: `D_k(g_L) = 2 D_k(S_L)`
for every `k <= L-1`; the width-`L` normalised spectra differ at exactly the
four words with raw counts `6/13`, `1/1`, `1/1`, `0/1`, each with normalised
gap exactly `1/m = 1/lcm(h,m)`; the exact gap lemma (imported from
psound-crosslength) holds on the pair; the single-`C` position counts are
`1, 2, ..., 2, 1` for `g_L`; the six match-count tables are exactly the
displayed ones; and the six displayed closed forms for `E[T_w^2]` agree with
direct enumeration.

**Asymptotics.** For each of the six formulas, `E[T_w^2]` is a finite sum of
terms `cnt_d r^d / nW` with `r = U0/V < 1` and mismatch depth `d`, so
`E[T_w^2]/V^L = c_w + C_0/(c(cL+e))` exactly, with `c_w = r^j` (`j = 1` for
`A^L`, `j = 2` for the end words, `j = 3` for the both-`C` word), `c = 1, 2`
and `e = 6, 12`. I verified this exact `O(1/L)` remainder, hence
`Var(T_w) = E[T_w^2] - p_w^2 ~ c_w V^L`: lower from the leading term minus
`p_w^2 <= 1`, upper from `Var <= E[T_w^2] = O(V^L)`. So `Theta(V^L)` under
either truth is correct, and the width9 lower bound did omit the
`L U0 V^{L-1}/h` term, larger than `6 V^L/h` by a factor `Theta(L)`.

## 3. Item 2 - the `2`-sigma threshold: PASS with repair R1

With `C = 2 x 10^15`, `t = 3`, `c_B = 1/52500`, `B = m = 2L+12`,
`h = L+6`, `gap = 1/m`, the necessary condition `Var <= n_0 gap^2/4` was
evaluated with exact rationals:

* exact `Var_S(T_{A^L}) = (6V^L + L U0 V^{L-1})/h - 36/h^2`: holds for every
  `L = 10..670`, fails for `L = 671..800`; for `L >= 800` the failure follows
  from `Var >= (1/2) L U0 V^{L-1}/h` (checked at `800`, monotone) and from the
  fact that the ratio lower bound
  `(U0/(2K_c)) L^2 V^{L-1}/(L+6)^3` is increasing (`V (806/807)^3 > 1`).
  So the exact-variance condition holds **iff `L <= 670`**;
* width9's simplified condition `V^L <= n h/(24 m^2)`: holds iff `L <= 695`;
* the lower-bound condition `6V^L/h - 36/h^2 <= n/(4m^2)`: holds iff
  `L <= 692`.

The substance (the exact variance lowers the threshold by about 24) is
correct, but "improves `695 -> 671`" mixes a last-holding index (`695`) with
a first-failing index (`671`). The correct pair is `695 -> 670` (last
holding) or `696 -> 671` (first failing). Repaired in the note (three places)
and in the O7 entry.

## 4. Item 3 - the order-2/order-3 separation: PASS (R4 clarifies)

**Cells.** For `L = 10..120`, the clean pair/triple tables were enumerated and
pushed through `K`, reproducing

```
pair (0,L-1), CC:  q_S = (L+118)/(3600 h),  q_g = (L+1686)/(3600 h),
                   gap = 98/(225 h),  q_S <= 1/450, q_g <= 53/1800 (equality at L=10, decreasing);
triple (0,1,L-1), CAC: q_S = (57L+6670)/(216000 h), q_g = (57L+96046)/(216000 h),
                   gap = 931/(2250 h), q_S <= 181/86400, q_g <= 12077/432000 (equality at L=10, decreasing).
```

The per-read variables are single indicators (one absolute position set per
read), so their variances are `q(1-q) = Theta(1)`: `-> 3599/12960000` for the
pair cell and `-> (19/72000)(1-19/72000)` for the triple cell. The channel
factor table for the triple cell is exact, except that the note displayed the
`(C,A,C)` factor as `6859/216000`; it is `(19/20)^3 = 6859/8000` (R2; the
resulting `q_g` formula is right).

**Bernstein and `2^20`.** For a Bernoulli per-read variable the one-sided
Bernstein bound at deviation `gap/2` needs
`n >= u ln 2 (2 sigma^2 + gap/3)/(gap/2)^2`, and `ln 2 < 7/10` gives the
note's `(7/10) u (2q(1-q) + gap/3)/(gap/2)^2`. In the midpoint test the error
in each direction is one-sided, so the displayed form is the right one
(R4 records this; the two-sided form would need `(u+1) ln 2`). I checked
exactly that this requirement is at most `2^20 B^4/(52500 L)` for both cells,
both `q` values and `L = 10..2000`, and analytically for all `L >= 10`:
the requirement per unit `u` is at most
`5.6 (0.156 h^2) + (14/15)(225 h/98) <= 1.06 h^2`, while
`2^20 B^4/(52500 L) >= 319 L^3 >= 1.06 h^2`. I also checked the same
requirement at `B = h = L+6` (the minimal truth length): it is
`2^20 h^4/(52500 L) = 19.97 h^4/L`, far above `1.06 h^2`, so the `2^20`
constant is not an artifact of taking `B = m`.

**Certificates.** `Psi_lag` with `K = {L-1}` and `Psi_tri` with
`T = {(0,1,L-1)}` are, per the audited theorems, functions of the reads, of
`m = |g|` and of `U = U(n,L)` only (header `L <= m <= U`), i.e. they use
neither `h` nor `B`; `U` is a function of `n, L` only. They are `O(nL)` for
`O(1)` lags/triples: `L - (L-1) = 1` pair per read and one triple per read,
plus `O(m)` candidate work with `m <= U <= nL`. The quoted constants are
audited at exactly this scope (item 4).

## 5. Item 4 - the audited constants: PASS

From the merged notes themselves:

* [psound-lag-506.md](psound-lag-506.md) Theorem TopLag: `C_1 = 2^43`
  (rejection of `g_L` under `S_L`), `C_0 = 2^60` (completeness for `S_L` and
  rejection), at `L >= 10`, `u >= 3`, `K = {L-1}`, `B = 2L+12`, modulo
  (Fam), (U-disp), (X5-2), with the dispatch `G' = 2^23`;
* [psound-triple-506.md](psound-triple-506.md) Theorem TriLag: `C_1 = 2^15`,
  `C_0 = 2^60`, at `L >= 10`, `u >= 3`, `T = {(0,1,L-1)}`, `B = 2L+12`,
  modulo (Fam), (X5-2), (U-disp), (Z1).

The branch note imports exactly these: `2^43`/`2^15` for rejection and
`2^60` for completeness, with no stronger scope claimed. `2^60` is also the
`(U-disp)` constant, so the completeness statement is internally consistent.
The note does not import the constants at a scope beyond the audited one.

## 6. Item 5 - "separated at `C N*`" and the right `N*` lower bound: PASS

(X5-2) of [composition3-promise-506.md](composition3-promise-506.md) is
`N*(B,L,delta) >= c_B B^4 t/L` for every `B > L`, `c_B = 1/52500` (the exact
string and the scope were checked). The note applies it at `B = 2L+12`,
which is `> L` and is the minimal `B` containing both `S_L` (`h = L+6`) and
`g_L` (`m = 2L+12`), so the application is legitimate and the lower bound is
the one that matches the pair. The derived scale is
`C N* >= C c_B B^4 u/L = Theta(C L^3 u)`.

`N*` is nondecreasing in `B`, so a proof at `B = 2L+12` does not by itself
cover smaller `B` at the same `n`; but the direct exact check at `B = h`
(previous section) does, with the same `2^20`. The note states the claim
explicitly at `B = 2L+12`, and does not claim a uniform-in-`B` separation.
No overclaim.

## 7. Item 6 - the likelihood-ratio remark: PASS

For the pair event `E = {Y_0 = Y_{L-1} = C}`, data processing gives

```
KL(q_{S_L} || q_{g_L}) >= kl(Bernoulli(q_S) || Bernoulli(q_g)) >= 2 gap^2 = Theta(L^{-2})
```

by Pinsker, and the upper side is `kl <= gap^2/(q_g(1-q_g)) = Theta(L^{-2})`
since `q_g(1-q_g) = Theta(1)`. At `n = Theta(C L^3 u)` the total KL is
`Theta(C L u) -> infinity`. The Neyman-Pearson sentence is correct in the
following form: the midpoint test already has both errors `<= 2^{-u}` at
`n >= 2^20 N*`, so the LLR at its level does too (the LLR is most powerful).
The note does not claim an `O(nL)` implementation: the naive exact cost is
`O(nmL)` and the convolution form `O(n(m+L) log(m+L))`, both exceeding
`O(nL)` when `m >> L`. That is stated as a runtime gap, not an impossibility,
and it is the right status.

## 8. Item 7 - the obstruction pairs: PASS

Every finite claim was recomputed with my own exhaustive own-length
`L`-spectrum fibre search (the `L`-spectrum forces the Parikh vector, so
enumerating that Parikh class and filtering by the spectrum is complete;
`D_L` equality is compared as multisets):

* order 2: `S = AACACC`, `g = AACCAC` (length 6), primitive, both in
  `C_506(L)` for `L = 4` and `L = 5` (fibre = rotations in each case), all
  coordinate-pair marginals equal at `L = 4,5` (clean and noisy), and some
  order-3 marginal differs. The cross-length variants
  `AACAACCACACC` (`L = 4`) and `AACACCAACCAC` (`L = 5`) are primitive with
  the same order-2 equality.
* order 3: `S = AAACAACCCACC`, `g = AAACCACCCAAC` (length 12), primitive,
  distinct rotation classes, both in `C_506(L)` for `L = 6` and `L = 7`, all
  triples equal, and at `J = (0,1,2,4)` the `(C,C,A,C)` cell is `1/12` vs
  `1/6`.

**The acceptance-event argument is valid.** It compares one truth with two
candidates, not two truths: if the header passes for both and the predicted
noisy marginals of `S` and `g` coincide at every set of the family, then the
check's acceptance event is literally the same event on every read tuple for
candidate `g` as for candidate `S`. Completeness for the truth `S` gives
probability `>= 1 - 2^-u`, so `(P-sound)` against `g` fails. This covers
arbitrary aggregates of the empirical marginals, because the candidate-side
inputs are identical. It applies at the target scale once the headers pass
(`m = h <= U`, or `12 <= U` for the cross-length variant with `B >= 12`).

**Restricted model, not a lower bound.** The note defines the check
families (functions of the empirical marginals at a fixed family of sets and
of the candidate's header and predicted marginals) and the theorem is only
about them; item 4 is explicitly the audited width-`L` obstruction
(psound-wide Theorem Obstruction); §6 says what is outside. I found no
sentence claiming a benchmark lower bound. The word "general" in "exact
restricted-model obstruction in general" means "for general (not only the
two-run) pairs" within the families; the theorem statement is explicit, and
the conjecture for all fixed orders is labelled unproved.

## 9. Item 8 - the pair separation is not a general certificate: PASS

Theorem P2 is titled and stated for "the pair"; §3.2's remark says explicitly
that it gives no uniform `(P-sound)`, that the midpoint constant is not a
certificate constant, and that §5/§6 exhibit pairs invisible to all pair
(resp. triple) marginals. The ledger separates "the pair is separated" from
"in general, Lemma W is obstructed". The studentised forms are described as
rejecting `g_L` under `S_L`, not as sound in general. No overclaim found.

## 10. Repairs applied

* **R1** (§0, §2.3, ledger, and the O7 entry of the gap map): the threshold
  comparison is stated as `695 -> 670` (last holding) or `696 -> 671` (first
  failing); the exact-variance range is extended to all `L >= 671`.
* **R2** (§3.1): the `(C,A,C)` channel factor is `6859/8000`, not
  `6859/216000`.
* **R3** (§0): `h_min(g_L) = L+6` is qualified as a width-9 statement; at
  width `L` it is `m = 2L+12` (verified at `L = 10..30`: width 9 gives
  `L+6` for both words, width `L` gives `L+6` for `S_L` and `2L+12` for
  `g_L`).
* **R4** (§3.2): the Bernstein step is named as the one-sided bound at the
  midpoint threshold.

No repair touches a claim that changed a verdict, and no mathematical content
of the note is altered.

## 11. What remains for the next step

Lemma W and O7 stay **OPEN**, as the note says. The audited frontier is: the
pair is separated by the order-2 (and order-3) noisy span-`L` cells, while
span `< L`, order `<= 2`, order `<= 3` (all triple aggregates) and the
studentised width-`L` coordinatewise family are each obstructed by explicit
in-class pairs or the audited width-`L` obstruction. A proof of Lemma W still
needs a length-blind worst-case `O(nL)` predicate outside those families;
the note's three named routes remain: an adaptive-order marginal statistic at
order `>= 4` with uniform `C N*` noncentrality, a global `O(nL)` LLR-type
computation, or a span-`L` functional with per-read variance `o(V^L)` at the
separating coordinates. The fixed-order-`r` conjecture (for every `r` a
both-in-class order-`r`-blind pair) is unproved for `r >= 4`, and `Phi_L`'s
`O(mL)` decision is still open. The clipping remark in §6 item 3 is a
heuristic (not labelled as such, but it carries no theorem weight).

## 12. Ledger

**Question.** Independently audit the #506 milestone-2 partial result in
[b-gt-l-lemmaw-506.md](b-gt-l-lemmaw-506.md) - exact pinning of `E[T_w^2]`,
`Var(T_w) = Theta(V^L)` with `V = 3307/3136`, exact gaps `1/m`, the `2`-sigma
threshold improvement, the order-2/order-3 separation at `C N*`, the Bernstein
constant `2^20`, the audited `2^43`/`2^15`/`2^60` certificates, the KL remark,
and the restricted-model obstruction pairs - before merging it into
`optimal-noisy`.

**Result.** PASS with repairs R1-R4. All finite and asymptotic claims were
re-derived exactly with my own verifier (22,384 exact checks, no shared code):
`V = 3307/3136`, `U0 = 59/3136`, the six `E[T_w^2]` closed forms and their
exact `Var/V^L -> (U0/V)^j` limits, the four separating coordinates with gap
`1/m`, the pair and triple noisy cells with `Theta(1)` variances, the `2^20`
Bernstein constant at `B = 2L+12` and at `B = L+6`, and the obstruction pairs
with exhaustive fibres. The exact-variance threshold holds iff `L <= 670`
(extended to all `L`), width9's holds iff `L <= 695`; the note's `695 -> 671`
was off by one (R1). The `(C,A,C)` channel factor was misdisplayed (R2) and
`h_min(g_L) = L+6` is a width-9 statement (R3). The certificate constants are
imported at exactly their audited scope, the `N*` lower bound is applied at
the legitimate `B = 2L+12`, and every obstruction is restricted-model, not a
lower bound. Lemma W and O7 remain OPEN.

**Epistemic class.** Independent audit of a research note: exact finite
computation (my verifier) plus hand-checked analytical steps; no new theorem,
no Lean, no general lower bound, no milestone completion. The audited note's
own claims remain `not independently audited` in the gap map until this audit
is merged and accepted.

**Assumptions.** The #506 benchmark and scope lock; exactly `epsilon = 1/20`;
single-strand oriented uniform-start reads; `C_506`, `N*` and Definition P/V
of composition3; the repaired statements of
[b-gt-l-reaudit-506.md](b-gt-l-reaudit-506.md); the audited imports listed in
the note §1 (psound-wide Proposition 4.1, (X5-2), (Upoly), (Z1/W1),
(U-disp), (Lag/Tri), (ThmR)).

**Evidence.** [verify_506_b_gt_l_lemmaw_audit.py](verify_506_b_gt_l_lemmaw_audit.py)
(22,384 exact checks, blocks A-J, no shared code with the branch verifier);
the branch verifier run to confirm its reported `19,870`; the audited import
notes read at their theorem statements; the scope-lock document.

**Failed approaches.** None of my checks failed on the audited mathematical
claims. Three text-level errors surfaced: the off-by-one threshold
comparison, the misdisplayed `(C,A,C)` factor, and the width-`L`/width-9
conflation of `h_min`. A literal two-sided Bernstein reading would also have
needed `(u+1) ln 2`; the midpoint test is one-sided, which is why the note's
`(7/10) u` form is correct.

**Recommended next packet.** As in the audited note, attack Lemma W outside
the obstructed families: an adaptive-order `O(nL)` statistic at order `>= 4`
with uniform `C N*` noncentrality, an exact `O(nL)` word-RAM algorithm for a
global LLR-type sufficient statistic, or a span-`L` functional with per-read
variance `o(V^L)` at the separating coordinates. Separately, prove or refute
the fixed-order-`r` conjecture for `r = 4` (both-in-class order-4-blind
pair), and record the large-`L` limitation of Theorem C's range.

**Branch and commit.** `research/506-s50-bgtlwaudit-20261215`, based on
`origin/research/506-s50-bgtlw-20261215` at `a5a58a31` (after merging
`origin/optimal-noisy` at `6e26fab9`, already an ancestor). Repairs R1-R4
are on this branch; not merged into `optimal-noisy` or `main` by this packet.
