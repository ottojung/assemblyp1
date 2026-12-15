# Independent audit of `x10-o4-reg-506.md`: selector registration of the guarded pair decoder `PAIRWG_u` (#506 milestone 2, exactly `eps = 1/20`, gap-map leaf O4)

Status: **independent audit; PASS with repair R1, applied to the
author's companion verifier on this branch; not Lean-checked; no
milestone completion; no general lower bound.** Session 50, 2026-12-15,
branch `research/506-s50-o4regaudit-20261215`, based on
`origin/research/506-s50-o4reg-20261215` (`4cd343df`) with
`origin/optimal-noisy` merged first. I did not write the audited note
and I did not reuse its verifier code. Exactly `eps = 1/20` symmetric
substitution; no other noise rate is considered.

Audited note: [x10-o4-reg-506.md](x10-o4-reg-506.md), author verifier
[`verify_506_x10_o4_reg.py`](verify_506_x10_o4_reg.py) (157 recorded
checks, all passing on this branch).

Companion finite verifier of this audit:
[`verify_506_x10_o4_reg_audit.py`](verify_506_x10_o4_reg_audit.py)
(written from the definitions, sharing no code with the author's
verifier; standard library and `fractions.Fraction` only; exact integer
and rational arithmetic; no randomness; no floating point in any
decision).

Labels as in the audited note: **proved**, **imported audited**,
**verified finite** (exact bounded computation; evidence only for the
displayed instances), **repair**, **open**.

## 0. Verdicts

| # | Packet item | Verdict |
|---|---|---|
| 1 | Tag `15` is free and a new tag is needed (neither tag `0` nor tag `10` recomputes `PAIRW` + `Psi_long`); the `FULLREAD` family is the right slot (`WIDE subset R0`, the completeness clause for every `B >= L`) | **PASS** (the necessity argument is sharpened in Section 2: tag `0` would transfer `(P-complete)` but not `(P-sound)`) |
| 2 | Lemma 2.2's envelope fit at tag `15`; the `k = 5 -> 6` budget step; the `(k+1) 2^-u` union bound at `s = 4`; the `125`-factor affordability against `2^4148` | **PASS** (all integers recomputed exactly; the tight case `s' = 5`, factor `125`, is attained) |
| 3 | No-override: outside the union of bad events every accepted certificate is correct, for every registered branch, so order does not matter; the imported soundness clauses hold for every truth (not only on `WIDE`) at this scale | **PASS** (`PAIRWG`'s imported `(P-sound)` is Theorem GSW, which quantifies over every truth `S in C_506` with `|S| <= B`) |
| 4 | Worst-case `O(nL)` for the whole algorithm including the new branch on every input, and length-blindness (the estimator uses neither `h` nor `B`) | **PASS** |
| 5 | Scope: O4 OPEN, coverage bookkeeping stated exactly, nothing upgraded | **PASS** |

AUDIT-STATUS: <<Overall for merge into `optimal-noisy`: **PASS with repairs** R1 (applied on this review branch); every packet item passes after the repair.>>

## 1. Method and scope

I read the audited note in full, the goal scope lock
([joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)),
Definition P and Definition V in
[composition3-promise-506.md](composition3-promise-506.md) Sections
3.2 (with 1.1-1.3), the selector schedule and the `X4`/`X10'`
obligations there (Sections 2.2-2.4, 4, `X1'`, `X2'`, `X3'`), the shared
verifier [shared-verify-composition-506.md](shared-verify-composition-506.md)
Section 2, the restated composition of
[x9-word-soundness-506.md](x9-word-soundness-506.md) Section 6, the
composition of the long-read branches
([long-read-branches-shared-verify-506.md](long-read-branches-shared-verify-506.md)
Section 5), the O4 statement of
[m2-plan-506.md](m2-plan-506.md) Section 3.2 and the O4 entry of
[m2-gap-map-506.md](m2-gap-map-506.md), and the notes this packet
builds on:

* [x10-o4-wide-506.md](x10-o4-wide-506.md) with its audit
  [x10-o4-wide-review-506.md](x10-o4-wide-review-506.md) (PASS with
  repair R1: the implicit position range `a1 + a2 < L` in
  Definition 3.1), which supply `WIDE`, Theorems GCW/GSW/GSW-delta and
  Proposition 7.1;
* [x10-o4-hguard-506.md](x10-o4-hguard-506.md) with
  [x10-o4-hguard-review-506.md](x10-o4-hguard-review-506.md)
  (the `Psi_long` composition at exponent `u+3`);
* the tag registry of [x10-decoder-half-506.md](x10-decoder-half-506.md)
  Section 4.2, and the tag-`20` registration of
  [x10-t16-506.md](x10-t16-506.md) with
  [x10-t16-audit-506.md](x10-t16-audit-506.md) (R6);
* [short-read-shared-verify-506.md](short-read-shared-verify-506.md)
  Section 2 (`check_SHORT`) and Section 5 (the restated composition),
  and [full-read-bl-guard-long-506.md](full-read-bl-guard-long-506.md)
  for the guarded branch's imported clauses.

Then I re-derived every new statement of the registration from the
definitions and recomputed the exact claims with my own code
([`verify_506_x10_o4_reg_audit.py`](verify_506_x10_o4_reg_audit.py)):
the power comparisons, the union budget for a grid of real `t`, the
`125` factor at every `s' = 0..5`, the envelope arithmetic, the tag
registry scan over all merged notes, the class bookkeeping and the
disjointness of the old unconditional set from `WIDE`.

Taken as imported at their audited scopes (not re-proved here):
Definition P/V, `X5(1)`/`X5(3)`/`X5(4)`, `X2'(c)`, `(I-PW-C)`,
`(I-PW-S)`, `(I-PW-RT)`, `(I-GUARD-C/S/RT)` and `(I-CUR)`.

## 2. Item 1: the tag, its necessity, and the slot (PASS)

### 2.1 The registry state

The decoder-half registry table
([x10-decoder-half-506.md](x10-decoder-half-506.md) Section 4.2) lists
the shared tags `0`-`9` and the extension tags `10`-`14`, `16`-`19`,
with the row `| 15 | (free) | not registered by any merged note |`.
The order-16 Eulerian branch registers tag `20` in prose
([x10-t16-506.md](x10-t16-506.md) Section 3.2; audit repair R6). Hence
`15` is the unique free tag in `0`-`20`, exactly as the note says. My
verifier scans every merged `docs/research/*-506.md` for a tag-`15`
mention: the only files that mention it are the decoder-half registry
(the `(free)` row), the gap map, the audited registration note and this
review; no note registers it to a branch.

### 2.2 Why no existing tag works

* **Tag `0` (`STRUCT`).** Its check is *none*: the shared core is the
  whole check ([shared-verify-composition-506.md](shared-verify-composition-506.md)
  Section 2.1, Lemma 2.1: accept iff `c` is the `L`-window multiset of
  `g`). A `VERIFY^{PW}_u`-verified `PAIRWG` output would indeed be
  core-accepted, so `(P-complete)` would transfer. But the converse
  fails: any wrong `(g, spectrum(g))` is also accepted, so the shared
  bad event *"returns a shared-verified wrong word"* is strictly larger
  than the branch's bad event *"returns a `VERIFY^{PW}_u`-verified
  wrong word"*, and `PAIRWG`'s `(P-sound)` clause does not bound it. The
  note's phrase "the audited clauses would not transfer" is correct for
  the pair; the precise obstruction is on the soundness half.
* **Tag `10` (`SHORT`).** `check_SHORT` rejects with `if L >= 400:
  reject` ([short-read-shared-verify-506.md](short-read-shared-verify-506.md)
  Section 2.1), while `PAIRWG`'s home class has `L >= 2000`; it also
  runs the coordinate test against `q_g` and recomputes neither
  `PAIRW` nor `Psi_long`.
* **Every other tag.** `PAIRW` is defined only in the O4 notes, so no
  merged tag check can imply `VERIFY^{PW}_u` (my verifier checks that
  the string `PAIRW` occurs only in the O4 notes and the gap map). A
  new envelope-extension tag is therefore required, and `15` is the
  free one.

### 2.3 The slot

`WIDE = H1000^TCG u H1000^TGC u H4_151,300` consists of length-`L`
words: the multiplicity vectors `(L-3,1,1,1)` and `(L-4,2,1,1)` sum to
`L`, so every truth in `WIDE` has `h = L`, i.e. `WIDE subset R0 =
{h : h = L}` (composition3 Section 4, `X4`). The `FULLREAD` family is
by definition the `X10'` family whose home class is `H_10 = {S in
C_506 : |S| = L} = R0 cap C_506`, and Definition P's `(P-complete)`
quantifier for it is exactly "every `B >= |S| = L`", which `(I-PW-C)`
supplies for every `B >= L`. The `U >= L` family is the wrong slot: under
the promise `U < L` implies `B = L` (`X1'` item 3), so that family is the
`B > L` regime, and a `h = L` branch does not belong there. The
`FULLREAD` gate itself is affordable at the target scale:
`G_= L(ti+b) <= (4 G_= / c_=) N*` with `4 G_= / c_= = 4 x 10^13 <=
2^4148` (composition3 Section 5.2 and `X5(4)`; unchanged bookkeeping).

## 3. Item 2: the bookkeeping (PASS)

### 3.1 The envelope fit at tag `15`

On every `PAIRWG_u` output under the selector guard `n >= L`, the
envelope of `(I-ENV)` passes:

* `L <= |g| = L <= n+L+1` (`n >= L >= 2`);
* `c = spectrum(g)` is sparse with support at most `L = |g|`, every
  count is at most `L` (the counts sum to `|g| = L`), and
  `L <= n+L+1`;
* the payload fields are the type (one of `A, R, B`) and the lags, each
  in `[1,1000]` (the three type-`B` lags in `[151,300]`), and
  `1000 <= n+L+1` because `L >= 2000`.

The core accepts because `c` is the `L`-window multiset of `g`
(Lemma 2.1), and `check_PW`'s steps 2-3 are literally the acceptance
conditions of `VERIFY^{PW}_u` (wide note Definition 6.1). Hence the
predicates agree on branch outputs in both directions, which is
Lemma 2.2(1); the transfer of `(P-complete)` and `(P-sound)` is then
the identity of the two run events. I re-checked the arithmetic
`L^2 <= (n+L+1)L <= 3nL` for `L <= n` on a grid including `L = 2000`,
`n = L`, and `L = 10^5`.

### 3.2 The `k = 5 -> 6` step

`(I-CUR)` records `k = 5` at `L >= 400` (the family `G*`, `B_R1*`,
`B*`, `B_gamma3`, `out_7^{(2)}`) and `k = 2` at `L < 400`. One more
scheduled call at `L >= 2000` gives `k = 6` there, `k = 5` on
`400 <= L < 2000` and `k = 2` below `400`; in every band
`k+1 <= 7 <= 16 = 2^4`. The composition uses the fixed design value
`s = 4` (`u = ti+4`, [short-read-shared-verify-506.md](short-read-shared-verify-506.md)
Section 5.1), so `2^s = 16 >= k+1` holds. (The pseudocode of
composition3 Section 2.2 writes `s := ceil(log2(|F|+1))`, which would
give `s = 3` for `k = 6`; `s = 4` is the design value the proofs use and
is valid, and either value satisfies the bound. No change is needed.)

### 3.3 The union bound and the `125` factor

Exact recomputation (my verifier, block [A]):

* `(k+1) 2^-u = 7 * 2^-(ti+4) <= 16 * 2^-(ti+4) = 2^-ti <= 2^-t =
  delta` for every real `t >= 3` (`delta <= 1/8`), on a rational grid;
  the all-`t` step is `7 <= 16`;
* `u - t <= 5` since `t <= ti <= t+1` and `u = ti+4`; the shift factor is
  `5^{ceil(s'/2)}` with `s' = u-t`, which is at most `5^3 = 125`, and
  equals `125` exactly at `s' = 5` (the tight case);
* `125 * 2^205 < 2^212 <= 2^4148` (margin `> 2^3936`);
* `125 * 10^18 < 2^67 <= 2^4148` (margin `> 2^4081`);
* `125 * 2^210 < 2^217 <= 2^4148`;
* the old binding term is untouched: `125 * 2^4140 < 2^4147 < 2^4148`
  (`SHORT`), so `C_0^comp = 2^4148` still dominates `125 C_{0,q}` and
  `125 c_q` for every scheduled branch, including the new one;
* the `+1` ceiling step: `2^4148 + 1 <= 2^4149` (with the imported
  `N* >= 1`).

The chain for `(P-complete)` is
`N_q^G = 2^29 L(u+3+ceil(log2 L)) <= 10^18 N*(B,L,2^-u) <=
125 * 10^18 N*(B,L,delta) <= 2^4148 N*(B,L,delta) <= n`; I also
re-derived the exact constants in its first step
(`ceil(log2 L) <= (3/2) ln L + 1` from `ln 2 >= 2/3`,
`u+3+ceil(log2 L) <= 3(u+ln L)` for `u >= 3`, `N*(B,L,2^-u) >=
10^-8 L(u+ln L)`, and `3 * 2^29 * 10^8 = 161061273600000000 <=
10^18`) as an independent arithmetic check, though `(I-PW-C)` itself is
imported audited. The `(P-sound)` chain is
`n >= 2^4148 N*(B,L,delta) >= 125 * 2^205 N*(B,L,delta) >=
2^205 N*(B,L,2^-u)`.

No constant moves: the new terms are hundreds of bits below `2^4148`.

## 4. Item 3: no override and every-truth soundness (PASS)

### 4.1 The new branch's clause is full, not `WIDE`-restricted

`PAIRWG`'s imported `(P-sound)` is Theorem GSW of
[x10-o4-wide-506.md](x10-o4-wide-506.md): for **every** `L >= 2`,
`B >= L`, `u >= 3` and **every** `S in C_506` with `|S| <= B`, at
`n >= 2^205 N*(B,L,2^-u)`, the probability of a `VERIFY^{PW}_u`-accepted
wrong word is at most `2^-u`. Its two cases are `h = L` (slice soundness
via `(M1)`, `25 * 2*10^12 <= 2^205`) and `h > L` (the existential strong
guard via `(M2)`, `25 * 2^200 <= 2^205`); neither is restricted to the
home class. At the selector scale, `n >= 2^4148 N*(B,L,delta) >=
2^205 N*(B,L,2^-u)` by the `125`-factor check above, so the clause
applies to every truth, including truths outside `WIDE`. The
general-`delta` form (`2^210`) is not needed here because the selector's
exponent `u = ti+4` is an integer; the note records both and my
verifier checks `125 * 2^210 <= 2^4148` as well.

### 4.2 The union and order independence

Let `F` be the scheduled family (`k = 6` at `L >= 2000`) and let
`Bad` be the union of the `k` events *"q returns a shared-verified wrong
word"* and the one event *"q* returns no shared-verified rotation"*,
where `q*` is a branch with `S in H_{q*}`. Outside `Bad`, every accepted
certificate is a rotation of `S`: an accepted certificate is produced by
some scheduled branch, and for that branch the first event fails. Hence
the first-verified rule returns a rotation whatever the fixed order is,
in particular `PAIRWG` last cannot be overridden by a wrong accepted
word from another branch. `Pr[Bad] <= k 2^-u + 2^-u = 7 * 2^-u <=
delta`. For `S in WIDE`, `q* = PAIRWG` is legitimate: `WIDE subset R0`
is disjoint from `R4 u W_R1 u H_gamma3 u W_band u H7^2` (all have
`h > L`) and from `{L < 400}`; its completeness gate `N_q^G` is
affordable (Section 3).

One precise point: `VERIFY_u` is not sound by itself (Definition V
assumes no soundness; the shared-verifier note says so explicitly), so
"every accepted certificate is correct" is a statement about the
branches' `(P-sound)` clauses, branch by branch, not about the verifier.
The registration adds exactly one branch with a full clause and does
not weaken or strengthen any other.

## 5. Item 4: work and length blindness (PASS)

For `L >= 2000`, `n >= 1`, one `PAIRWG` call costs at most
`11100 nL` for the `PAIRW` stage (wide note Proposition 7.1) plus one
`Psi_long` call of `O(nL)` with an absolute constant by
`(I-GUARD-RT)`. Its tag-`15` verification costs the core
`O(|g| L) <= 3nL` (`|g| <= n+L+1`, `L <= n`), the `PAIRW` recompute
`<= 11100 nL` and one guard call `O(nL)`; the header caps are `O(1)`.
The selector performs a fixed number (`k = 6`) of calls and
verifications, so the whole algorithm is `O(nL)` with an absolute
constant; at `n = 0` it returns `A^L` in `O(L)`. Preprocessing is
unchanged: `K` is `O(L^2)` word operations (`O(nL)` under `n >= L`) and
`U` is `O(log(n+L))` saturated arithmetic; the output is a branch word
already written inside the branch's bound.

Length blindness: the `PAIRW` stage uses only `(n, L)` and the reads;
`Psi_long` uses the reads, the candidate `g` and its exponent `v = u+3`;
`check_PW` uses `(g, c, payload, reads, L, u)`; the selector uses
`(n, L, delta)`. Neither `h` nor `B` occurs anywhere, and the new branch
introduces no new input.

## 6. Item 5: scope (PASS)

* **O4 stays OPEN** in the note (Section 5, Section 8), in the gap map
  entry and in this review. `WIDE` is a proper part of the hard class:
  it contains `S_U^(L)` for every `L >= 2000` (`T, C, G` at `0, 100,
  300`, gaps `100, 200 <= 1000`), but nothing outside the three named
  subclasses is covered.
* **Coverage exactly.** `U_aud^reg = U_aud''' u WIDE` is a disjoint
  union: `WIDE` has `L >= 2000` and `h = L`, `{L < 400}` has `L < 400`,
  and `R4, W_R1, H_gamma3, W_band, H7^2` all have `h > L`. So the
  unconditional set grows by exactly `WIDE` and by nothing else.
* **Nothing upgraded.** The final constant `C = 2^4149` and the design
  exponent `s = 4` are unchanged; no leaf label changes; `L < 2000`
  decoding, the rest of `U \ E_16`, other marker patterns and the other
  `X10'` pieces remain open exactly as the wide note lists them. The
  registration is a composition step, not a decoder for a new class.
* The note's own status line ("partial and unaudited", "not
  Lean-checked") is honest; this review audits it but does not change
  the O4 label.

## 7. Repairs applied

**R1 (author's companion verifier, block [C]).** The tag-`15` scan
skips only `x10-decoder-half-506.md`, `x10-o4-reg-506.md` and
`m2-gap-map-506.md`, and flags every other note that mentions the tag.
This review note necessarily discusses tag `15`, so on this branch the
scan would report a false positive. Repaired by also skipping review
notes (`*-review-506.md`): a review discusses tags, it does not register
them. No mathematical check changes; the author's verifier passes again
(`157` checks, `0` failures).

No repair was needed to any mathematical statement of the audited note.

## 8. Honesty

**Proved here (the audit's own arguments):** the registry state and the
necessity of a new tag (Section 2), the envelope and transfer
re-derivation (Section 3.1), the exact arithmetic (Section 3), the
full-truth scope of the imported soundness clause and the order
independence (Section 4), the work and blindness accounting
(Section 5), the scope checks (Section 6). These compose the audited
imports; they are not a new decoder and not a new lower bound.

**Verified finite (exact, bounded; evidence only for the displayed
instances):** the checks of
[`verify_506_x10_o4_reg_audit.py`](verify_506_x10_o4_reg_audit.py):
power comparisons, the rational grid of `t`, the `125` factors, the
envelope arithmetic, the registry scan of the merged notes, the class
bookkeeping and the gap-map text checks. The universal steps are the
algebraic reductions proved in the audited note (and re-stated above),
of which these are exact instances.

**Imported audited:** `(I-PW-C)`, `(I-PW-S)`, `(I-PW-RT)`, `(I-GUARD-*)`
and `(I-CUR)` at their scopes, as in the audited note's Section 1.

**Open:** everything the audited note lists in its Section 5. Not
Lean-checked. No leaf is upgraded, and no general lower bound or
milestone completion is claimed.

## Ledger

- **Question.** For packet #506 milestone 2 (exactly `eps = 1/20`),
  gap-map leaf O4: is the registration of `PAIRWG_u` in the selector
  correct - free tag `15` and the need for a new tag, the `FULLREAD`
  slot, the envelope fit, the `k = 5 -> 6` budget step, the `(k+1) 2^-u`
  union bound at `s = 4`, the `125`-factor affordability against
  `2^4148`, no-override for every registered branch with
  every-truth soundness, worst-case `O(nL)` and length blindness, and
  an honest scope (`O4` OPEN)?
- **Result.** Yes, with one verifier repair R1. Tag `15` is the unique
  free tag in `0`-`20` and no merged note registers it; no existing tag
  implies `VERIFY^{PW}` (tag `0` would transfer only `(P-complete)`,
  tag `10` caps `L < 400`); `WIDE subset R0` makes `FULLREAD` the right
  family. The envelope fits, `k = 6` gives `k+1 = 7 <= 16 = 2^4`, and
  `125 * 2^205`, `125 * 10^18`, `125 * 2^210` are all far below
  `2^4148` (the old `SHORT` term `125 * 2^4140 < 2^4147` still binds).
  `PAIRWG`'s imported `(P-sound)` holds for every truth at this scale,
  not only on `WIDE`, so outside the union of the `7` bad events every
  accepted certificate is correct and the order is irrelevant. Work is
  `O(nL)` including the new branch, and the estimator uses neither `h`
  nor `B`. `O4` stays OPEN.
- **Epistemic class.** Independent audit of an analytical registration
  note composing audited imports, with exact finite verification;
  PASS with repair R1; not Lean-checked; no milestone completion; no
  general lower bound.
- **Assumptions.** Exactly `eps = 1/20`; the #506 scope lock;
  `L >= 2000` for the home class; `u >= 3`; Definition P/V; the audited
  imports of the note's Section 1 at their scopes.
- **Evidence.** Sections 2-6 above;
  [`verify_506_x10_o4_reg_audit.py`](verify_506_x10_o4_reg_audit.py)
  (exact integers and `Fraction`s: the power comparisons, the union
  budget on a rational grid, the `125` factor at `s' = 0..5`, the
  envelope arithmetic, the full registry scan, the disjointness
  bookkeeping, the gap-map text); the audited sources listed in
  Section 1; the author's verifier rerun (`157` checks pass).
- **Failed approaches.** Trying to make tag `0` carry the branch (its
  core is sound only as a structural check; the `(P-sound)` half does
  not transfer, and a wrong `(g, spectrum(g))` is accepted). Trying to
  place `PAIRWG` in the `U >= L` family (that gate is the `B > L`
  regime under the promise; at `B = L` it is not guaranteed while the
  `FULLREAD` gate is). Trying to find a counterexample to the union
  bound at `s' = 5` (the factor is exactly `125`, still `2^3937` below
  `2^4148`). Trying to break length blindness with the guard (its
  exponent is `u+3`, a design parameter, and it reads neither `h` nor
  `B`).
- **Recommended next packet.** A second registered `X10'` sub-branch
  covering a further named subclass of `U \ E_16`, or the remaining
  `U \ E_16` decoder work; in parallel, the `L < 2000` slice remains as
  recorded.
- **Branch and commit.** `research/506-s50-o4regaudit-20261215`, based
  on `origin/research/506-s50-o4reg-20261215` (`4cd343df`) with
  `origin/optimal-noisy` merged first; signed commits per `AGENTS.md`,
  pushed to `origin` by the ssh URL.

Overall for merge into `optimal-noisy`: **PASS with repairs**
