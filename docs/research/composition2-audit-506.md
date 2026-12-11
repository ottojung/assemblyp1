# Independent audit of the promise composition note (`composition2-promise-506.md`) (#506)

Status: **independent audit**, session 49, 2026-12-11, branch
`research/506-s49-c2audit-20261211`. The auditor wrote neither the audited
note nor any of the sources it cites. The audited object is
`docs/research/composition2-promise-506.md` together with
`docs/research/verify_506_composition2.py` at commit `de7dcec` of
`origin/research/506-s49-compose2-20261211`. The audited branch was not
edited. Context was read on `origin/optimal-noisy` at `855ae8f`:
`composition-506.md` with `composition-audit-506.md`,
`middle-band-certified-audit-506.md` (Definition P, selector `X3'`, the
Theorem 3.3`'` obstruction), and the separation line
`nstar4-uniform-separation-506.md` with `nstar4-audit-506.md`,
`nstar5-cross-length-separation-506.md` with `nstar5-audit-506.md`,
`nstar6-same-length-support-506.md` with `nstar6-audit-506.md`, and
`nstar7-cross-length-kstar3-506.md` with `nstar7-audit-506.md`. This audit
settles no milestone, supplies no estimator, proves no lower bound, and
makes no Lean claim.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (owner
directive 2026-12-08; issue #506, milestone 2; exactly
`epsilon = 1/20` symmetric substitution; primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`;
branching allowed; `n` iid uniform-start oriented reads of common length
`L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and
output).

Companion finite verifier:
[`verify_506_composition2_audit.py`](verify_506_composition2_audit.py)
(standard library only; exact integer and `Fraction` arithmetic, with a
corrected rigorous bracket for `ln 2`). It is an independent
re-implementation: it imports neither the audited verifier nor any branch
verifier.

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Selector `X3'` from Definition P | **PASS** |
| 2 | Theorem 3.1`'` (constant `C`, independent gates, `k <= 16`, comparator knows `B` not `h`) | **PASS with stated repairs** (two scheduled branches have no obligation; `VERIFY` semantics/exponent undefined; guard-inactivity lemma missing) |
| 3 | Promise-soundness suffices; truth outside every promise not silently mis-decoded | **PASS with stated repairs** (true conditionally on full `Xi'`; false for today's subclass branches, and the note should say so explicitly) |
| 4 | `X1'`, `X2'`, `X4` (dispatch, conversion, partition) | **PASS** |
| 5 | `X5` items 1-4 (yardstick) | **PASS with stated repairs** (the `(F1)`/`(F2)` narrative is superseded by nstar6/nstar7) |
| 6 | `X6'` status (dense `R4`) | **PASS with stated repairs** (P17, not P16, is the note covering all of `H_6`; scale derivation to be spelled out) |
| 7 | `X7'`, `X8'`, `X9'`, `X10'` statuses | **PASS with stated repairs** (`h`-correct subclass results labelled as (P-complete); the verified-certificate half is open even on those subclasses, except where a certificate exists) |
| 8 | `(F1)` nstar4 status ("OPEN for `k* >= 3`") | **FAIL** (superseded: nstar6 proves same-length separation for all `k*`) |
| 9 | `(F2)` cross-length status (general bound `2(28/31)^{2L}`) | **FAIL as stated** (superseded by nstar7 Theorem 1; the conclusion that `(US)` is open still passes) |
| 10 | `(F3)` bldecode4 dispatch failure; `(F4)` Proposition 5.4 failure | **PASS** |
| 11 | Source list §0.2 (read at `af312f8`) | **FAIL** (stale: omits nstar6/nstar7, their audits, and the kernel-checked Fano notes now on `855ae8f`) |
| 12 | Smallest open set and its order (§7) | **PASS with stated qualifications** (sufficient and architecture-minimal after the repairs of item 2; the recommended order needs the interface repairs moved first) |
| 13 | Audited finite verifier | **PASS with stated repairs** (its `ln 2` bracket is invalid in general; its block-[8] conclusion survives for a stated reason; block [3] contains a tautology) |

The audited note's own verifier passes unchanged:
`python3 docs/research/verify_506_composition2.py` prints
`OK: 13211 composition2 checks passed` (run as a consistency check only).

Headline: **the promise composition is valid after the stated repairs.**
The selector and the composition theorem re-derive correctly from
Definition P. What fails is currency: §6.2`(F1)`/`(F2)` and §0.2 predate
the nstar6/nstar7 results on `origin/optimal-noisy` (`855ae8f`), which
close the same-length separation column and strengthen the cross-length
bound. Neither update changes Theorem 3.1`'`, because the theorem never
uses the uniform `B > L` upper bound; both change what the note says
about the yardstick route, and the note must be corrected there.

## 1. Selector `X3'` and Theorem 3.1`'`, re-derived

### 1.1 The selector

Proposition `X3'` (§3.3 of the audited note) is the audited
`middle-band-certified-audit-506.md` §4.2 statement verbatim. Re-derivation:
the selector errs only if (i) some scheduled branch returns a verified
wrong word, or (ii) the designated `q*` fails to return a verified
rotation. (P-sound) at the true `(S,B,n,u)` bounds each (i) event by
`2^-u` — this is legitimate precisely because Definition P quantifies
(P-sound) over **all** truths `|S| <= B`, including truths outside
`H_q`; (P-complete) bounds (ii) by `2^-u`. Union: `(k+1)2^-u <= 2^-t`
when `2^s >= k+1` and `u >= t+s`. Work `O(knL)`. **PASS.** The `k+1`
repair relative to the older `X3` (which used `k`) is correct and is
already in `X2'(b)`.

### 1.2 Parameters and the constant `C`

The theorem chooses

```
C >= max{ 1, 125 C_{0,q}, 125 c_q for every q in F,
          (4/3) G / c_B,  4 G_= / c_= }.
```

Each term is forced by a distinct step, and I checked each:

* `125 c_{q*}`: `N_{q*}(B,L,u) <= c_{q*} N*(B,L,2^-u)` and stability
  `X2'(c)` with `s' = u - t <= 6` gives the factor
  `5^{ceil((u-t)/2)} <= 5^3 = 125`. Here `u = ti + s <= t + 1 + 5`
  because `ti <= t+1` and `s <= 5` for `k <= 16` (`k+1 <= 17 <= 32`).
  Finite block [B] of my verifier checks `2^s >= k+1`, the union bound,
  `(ti+6)/ti <= 3`, and `5^3 = 125` exactly.
* `125 C_{0,q}`: soundness needs `n >= C_0 N*(B,L,2^-u)`, and the same
  stability factor converts `N*(B,L,2^-u)` to `125 N*(B,L,t)`. Correct.
* `(4/3) G / c_B`: the dispatch `U` is defined with the integer exponent
  `ti = ceil(t)`, while `X5(2)` pays with real `t`. Since
  `ti <= (4/3)t` (`X2'(a)`, `t >= 3`), `n >= C c_B B^4 t/L` implies
  `n >= G B^4 ti/L` iff `C c_B >= (4/3) G`. The counterexample showing
  the factor is real (`L=2, B=3, G=1, t=31/10, ti=4, n=126`:
  `nL = 252 >= G B^4 t = 251.1` but `G B^4 ti = 324 > 252`, so
  `U_ti = 2 < B`) is correct; my verifier block [B] recomputes it.
* `4 G_= / c_=`: the `FULLREAD` gate `n >= G_= L(ti+b)`. With
  `ti <= (4/3)t` (hence `ti + b <= (4/3)(t+b)` when `b <= t/3`… more
  precisely the audited composition-audit §3.2 item 1 bound
  `L(ti+b) <= (4/3) L(t+b) <= `(4/c_=) N*` via `X5(4)`) the condition
  `C c_= >= 4 G_=` is sufficient. With the audited sample constants
  `c_B = 1/52500`, `c_= = 10^-8`, `G = G_= = 1` this forces
  `C >= 70000` and `C >= 4*10^8` respectively (my verifier block [F]);
  `C` is absolute, as claimed.

One warning sign in the audited proof, not an error: the stability step
`X2'(c)` is applied with the *real* shift `s' = u - t`. The five-run
majority proof gives the integer step `N*(t+2) <= 5 N*(t)`; iterating
`ceil(s'/2)` times and using monotonicity of `N*` in the exponent
(decreasing `delta`) gives `X2'(c)` as stated. The majority bound
itself, `binom(5,3) 2^{-3t} = 10 * 2^{-3t} <= 2^{-(t+2)}` for `t >= 3`
(`10 <= 2^{2t-2}`), checks exactly (block [B]). The usual infimum
remark applies (take an estimator at `N* + eta`); it changes no
constant. **PASS.**

### 1.3 Independent gates (the `elif` repair)

The audited schedule runs `DENSEPREFIX` and `MONOTONELAP` independently
(both gates tested), where the composition note's pseudocode had
`MONOTONELAP` in an `elif`. The stated reason is correct: `U` is only a
ceiling (`U >= B` under the promise), so a truth with `K <= h < K4` can
have `U >= K4`, and an `elif` would then skip the only branch covering
`R3`. Running both costs at most one extra `O(nL)` call. **PASS.**

### 1.4 The cap `k <= 16`

§2.3 correctly labels `k <= 16` an asserted design invariant, not a
consequence of §2.2 (the seven named entries include two families,
`FULLREAD` and `NEARFULL`, whose sub-branches are unenumerated). Nothing
in the proof depends on the value 16 — only the displayed numbers
`s <= 5` and `5^3 = 125` do. **PASS as stated**, with the repair in
§1.6 below: the count must include *every* scheduled call, including
`BOUNDEDDEFECT` and `SPARSELAG`.

### 1.5 The comparator knows `B`, not `h`

§1.2 defines `N*` with the comparator depending on `B, L, delta` only,
correcting the parenthetical of `composition-506.md` §1.2 as
`composition-audit-506.md` §1.2 requires. This is load-bearing and
correct: the `X5(2)` adjacent-length lower bound compares `A^{B-2}C`
with `A^{B-1}C` (two lengths), which an `h`-knowing comparator separates
with zero reads. I verified on `main` that
`bounded-defect-all-lengths-506.md` §7 derives
`N*(B,L,delta) >= (ln 2)/(684 v_5) B^4 t/L` for "an unrestricted
estimator knowing `B`" — not `h`. **PASS.**

### 1.6 Repairs required for Theorem 3.1`'`

The implication is valid, but the theorem as displayed has four gaps
that must be repaired in the statement or proof. None is fatal; all
four are bookkeeping of exactly the kind the previous composition audit
required.

1. **Two scheduled branches have no obligation.** The pseudocode (§2.2,
   lines 242-243) schedules `BOUNDEDDEFECT(...)` and `SPARSELAG(...)`
   whenever `U >= L`, and §2.3 counts them among the seven top-level
   entries. But `X6'`–`X10'` supply promise constants only for the five
   regime branches. Theorem 3.1`'` quantifies over "the branches `q` of
   a family `F`" with hypotheses `X6'`–`X10'`; if `F` includes the two
   sparse calls, their (P-sound) and (P-complete) clauses — and their
   constants `c_q, C_{0,q}` entering `C` — are unaccounted for. Worse,
   their (P-complete) home classes are never defined ("sparse classes,
   any `h`" is not a subset of `C_506` by length). **Repair (choose
   one):** (a) remove the two calls from the schedule (the sparse
   subclasses they cover are already listed inside `X9'`/`X10'`
   status, so nothing is lost); or (b) add two obligations
   `X9a'`, `X9b'` with explicit `H_q ⊆ C_506`, scales, and
   (P-sound)/(P-complete) clauses, and count them in `k`. Option (a) is
   smaller and I recommend it: with only the five regime families
   scheduled, `F` has at most five top-level calls plus the enumerated
   sub-branches of `FULLREAD`/`NEARFULL`, and the `k <= 16` cap becomes
   a checkable enumeration obligation rather than an assumption
   covering unnamed calls.

2. **`VERIFY` is undefined, and its exponent is wrong.** The pseudocode
   calls `VERIFY(C, reads, L, ti)`, but branches run at exponent
   `u = ti + s`. Definition P says a branch "returns a verified
   certificate" without saying verified *by what*. **Repair:** define
   `VERIFY` as part of the branch interface — branch `q` at exponent
   `u` returns `(g, C)` with `C` checkable by a fixed `O(nL)` verifier
   `VERIFY_u` — and call it with `u`, not `ti`. Without this,
   (P-complete)'s "verified correct" has no operational meaning and the
   selector proof's phrase "verified wrong word" is undefined.

3. **Guard inactivity under the promise is unstated.** The pseudocode
   returns `A^L` early if `t > n` (sentinel) or `n < L`. The theorem
   proof never checks these guards are inactive when
   `n >= C N*(B,L,delta)`. They are inactive — from `X5(3)`/`X5(2)`,
   `N* >= 10^-8 L(t + ln L)` resp. `>= c_B L^3 t`, and
   `C >= 4*10^8`-scale dominates, so `n >> max(L, t)` — but the proof
   must say so in one line, since the target `T` includes the
   undersampled regime and the `n = 0` case (`N* > 0` by the same lower
   bounds). **Repair:** add the one-line guard lemma.

4. **Output length.** §2.4 claims the output word has "length at most
   `U <= n+L+1`". No branch obligation bounds `|g|` by `U`; what bounds
   the work is Definition P's `O(nL)` work including output.
   **Repair:** replace the claim by "`|g|` is at most the branch's
   `O(nL)` work bound, hence writing the output costs `O(nL)`".

With repairs 1-4, Theorem 3.1`'` is **PASS** as a conditional
implication. I also note the undefined notation "(N1)-branch constant"
in §0.3 (`G`); it should name the source (the selector-composition
dispatch constant) or be deleted.

**Verdict for item 2: PASS with stated repairs 1-4.**

## 2. Is promise-soundness enough? Silent mis-decode

The question: if the truth lies outside every branch's promise, can the
selector silently mis-decode, and does the note account for it?

*Under the full obligations `X6'`–`X10'`, no truth is outside every
promise.* The home classes `H_6, …, H_10` are defined purely by length
intervals partitioning `{h >= L}` (`X4`), so every `S ∈ C_506` lies in
exactly one `H_q`. Definition P's (P-sound) quantifies over all
`|S| <= B` at the *given* `B` (strongest at `B = |S|` since `N*` is
nondecreasing in `B`, as §3.2 notes), so at any `n >= C N*(B,L,delta)`
every scheduled branch is promise-sound at the true parameters whether
or not the truth is in its home class. A wrong verified certificate is
therefore charged `2^-u` per branch and absorbed by the union bound.
This is exactly the regime the target `T` asks about. **Conditionally,
promise-soundness is enough. PASS.**

*With today's proved subclass branches, silent mis-decode is possible
and is not charged anywhere.* The branches proved on subclasses
(`W_band`, `(D)+(A)-(E)`, rigid truths, …) have (P-sound) OPEN for every
one of them (the audited note's own table says so). Assembled today,
a non-`WinSep` middle-band truth could produce a verified wrong word
that the selector accepts first, with probability far above `delta` —
indeed up to `~1` if some branch confidently certifies a wrong
candidate outside its subclass. The audited note says the P-sound
clauses are open (table §6.1, Remark 3.3`, ledger "every (P-sound)
clause is open"), and `middle-band-certified-audit-506.md` §4.2 states
the consequence ("Outside the promise the selector may fail; the
target `T` never asks for correctness there"). But the audited
composition note never states the contrapositive explicitly: *nothing
proved today composes, even on the union of the proved subclasses,
because the soundness half of every branch is missing.* **Repair:**
add that sentence to Remark 3.3`'. With it, item 3 is **PASS with
stated repairs**; the accounting for the final target statement is
otherwise correct, because `T` only requires correctness at
`n >= C N*`, where (P-sound) — once proved — applies.

One more subtlety the note gets right and should keep: (P-sound) must
be proved "for all truths `≤ B` including truths outside `H_q`, at
every `n` above threshold" (audit §4.2). A self-check that only works
when the truth is near the branch's regime does not discharge it. The
note's §9 recommendation (spectrum-count goodness-of-fit at the
candidate length) is the right shape.

## 3. `X1'`–`X5'`

**`X1'` (dispatch). PASS.** Items (1)-(4) re-derive correctly:
(1) `B` is in the defining set when `nL >= G B^4 ti`, and
`B <= n + L + 1` because `n >= G B^4 ti/L >= B^4/L >= B` for
`B >= L >= 2`; (3) is (1) plus `ti <= (4/3)t` and the constant
condition `C c_B >= (4/3)G`, giving "`U < L` ⇒ `B = L` ⇒ `h = L`" under
the competitive promise only. The note correctly flags that this
certificate is sound only under the promise `n >= C N*` — outside it,
`U < L` certifies nothing, which feeds directly into §2 above.

**`X2'` (conversion/union/stability). PASS.** (a) elementary;
(b) the `k+1` union bound is the correct repair of the composition
note's `k`; (c) the five-run majority argument is correct as audited
previously (with the infimum `eta` footnote of §1.2 above, which the
note should carry).

**`X3'`. PASS** (§1.1).

**`X4` (partition). PASS.** `L < 6L/5 <= K < K4`: `K >= 6L/5` is the
audited selector-composition Lemma 3.1; the `L = 5` coincidence
(`K = 6 = 6L/5`, `R2` empty, `h = 6 ∈ R3`) is handled correctly and
checked in my verifier block [A] for `L = 2..300` including every
boundary probe.

**`X5` (yardstick). PASS with stated repairs.** Items 1-4 as stated are
supported: (1) monotonicity is immediate; (2) the `B > L` lower bound
`c_B B^4 t/L` is `bounded-defect-all-lengths-506.md` §7 (checked on
`main`: adjacent pair `A^{B-2}C`/`A^{B-1}C`, `KL <= 57 L v_5/(g^2 h'^2)`,
binary testing), with the real-`t` adaptation
`(t-2) ln 2 >= (t/3) ln 2` for `t >= 3` as recorded in
`composition-audit-506.md` §2.5, and the Lean companion correctly
labelled conditional on the
existence argument `h` for the packaged `Nstar5_lower`;
(3) the `B = L` sandwich `10^-8 L(t+ln L) <= N* <= 15000 L(t+ln L)` is
the audited sharp note for the single-strand oriented law; (4) follows
via `2^b < 2L <= L^2`, so `b < 2 log2 L < 3 ln L`, and
`L(t+b) <= 3L(t+ln L)`. The uniform-in-`L` upper bound for `B > L`
(item 5) is correctly marked OPEN and correctly marked unneeded: every
branch scale is compared against the *lower* bound.

The repairs are currency repairs, detailed in §5: the `(F1)`/`(F2)`
sentences attached to item 5 are superseded by nstar6/nstar7, and the
evidence label for item 3 can now cite the kernel-checked two-defect
lower bound (see §5.3).

## 4. `X6'`–`X10'` statuses

A systematic labelling repair applies to `X7'`–`X10'` and is stated
once here. Definition P's (P-complete) requires returning a *verified*
certificate for a rotation of `S`. Most cited subclass results prove
`h`-correctness (the estimator outputs a rotation of `S` w.h.p.) with
no `O(nL)` certificate that a fixed `VERIFY` accepts. Those results
therefore prove "`h`-correct on the subclass", not "(P-complete) on the
subclass", until a certificate (or a verifier-acceptance proof) is
supplied. The audited note's table header "(P-complete)" overstates
them. **Repair:** relabel the subclass entries "`h`-correct on SPEC;
verified form OPEN", except `X6'` (dense prefix certificates exist,
see below) and any branch whose source note supplies an explicit
certificate. This does not affect Theorem 3.1`'`, which is conditional
on `Xi'` as stated; it affects §6.1's table and §6.3's prose.

**`X6'` (dense, `R4`). PASS with stated repairs.** (P-complete) on
`H_6 = {h >= K4}` rests on the dense certified prefix (P16) and
projected dense prefix (P17), both independently audited (P17 PASS
conditional on the audited #550/#551). Two repairs: (i) P16's proved
condition is `h^4 >= D K^2`, strictly stronger than `h >= K4`
(which gives `h^4 >= DKL`); the note covering *all* of `H_6` is P17
(`h^4 >= DKL` matches `K4`'s definition). The audited note cites both
and should say P17 is the covering one. (ii) "The read scale is `C N*`
by construction" should be expanded to the explicit comparison used
for `X7'` (`c_6` from the dense-regime `N*` comparison in P16/P17,
`B > L` automatic on `H_6`). (P-sound) OPEN is accurate — the prefix
certificate controls hypotheses in the reconstructible prefix, and no
argument bounds spurious verification on non-dense truths. The old
Definition-3.1 verdict "REFUTED for all large `L`" via the binary de
Bruijn cycle of order `L-1` (length `2^{L-1}`, simple spectrum) is
correct; my verifier block [A] checks `2^{L-1} >= K4(L)` for
`11 <= L < 80` (finite evidence for the analytic growth comparison in
the audit).

**`X7'` (dense-intermediate, `R3`). PASS with stated repairs.**
`(D)+(A)-(E)` at `C_Q h^4 t/L`, deterministic, `O_Q(nL+L)`, two audits
PASS — accurate. The scale conversion `c_7 = C_Q/c_B` via `X5(2)` is
correct (`h <= B`). General `H_7` OPEN and (P-sound) OPEN accurate.
Labelling repair above applies: the monotone-lap result is
`h`-correct with internal length certification, not a (P-complete)
verified branch. "REFUTED mod. R2" for Definition 3.1 is accurate
(simple-truth existence in `R3` is the sketched union bound, repair
R2 of the certified audit).

**`X8'` (middle band, `R2`). PASS with stated repairs.** `W_band`
(`L >= 400`, `WinSep(2/5 - 1/L)`) at `192 B^4 t/L`, `c_8 = 192/c_B`,
audited PASS with repairs — accurate, and I re-checked Theorem 6.1's
statement: it is an `h`-correct assembled estimator with no
certificate, so the labelling repair applies. The residual
`R = {¬WinSep, ¬(C), ¬(A)}` OPEN is accurate. (P-sound) OPEN with the
score route refuted by `(F4)` — accurate (§6, item 10). The table's
"REFUTED" under Definition 3.1 needs the audit's qualifier:
unconditional *at `L >= 400`* (where `W_band` is nonempty); as a
refutation of the universal `Xi` statement (`L >= 2` quantified) one
such `L` suffices, which is how the audit argues it. The note should
carry the qualifier.

**`X9'` (near-full, `R1`). PASS with stated repairs.** The subclass
list matches its audits (`(A)`/`Q <= 6`, separated, marker `r <= 3` in
`3h < 4L`, partial-rotation lists; `(C)` correctly marked unaudited).
The scale claim is correct: on `R1`, `B >= h > L`, so `B > L` and
`O(L^3 t) <= O(B^4 t/L)`, giving `c_9` on the union; the `B = L` scale
is vacuous on `R1`. Labelling repair applies. "No branch covers all of
`R1`" is accurate. (P-sound) OPEN accurate. "REFUTED mod. R2"
accurate.

**`X10'` (`h = L`). PASS with stated repairs.** The list is accurate
against its audits, including the two items the previous composition
audit found missing or mishandled: the linear-time `k`-mer decoder
(Theorem A: `n = ceil(14000 L(t+ln L))`, `k = min(9,L)`, every
primitive truth for `L <= 9` and every `k`-mer-rigid truth for any `L`,
`c_10 = 1.4×10^12` via `14000 × 10^8`, checked exactly in block [F])
with Theorem B correctly labelled an obstruction to the fixed-width
method only; and the `O(nL log L)` decoders (two-defect, pair-class)
correctly *excluded* from the branch, since Definition P requires
`O(nL)`. Labelling repair applies to all of them: none supplies a
verified certificate, so "(P-sound) OPEN" should read "(P-sound) OPEN;
verified-certificate completeness OPEN even on the listed subclasses"
— with the single exception that Theorem A's decoder plus a
spectrum-count verifier is the most promising place to close it.
"No `O(nL)` decoder is known for all primitive length-`L` words" is
accurate. Systematic caveat the note should add: several `X10'`
subclass scales are `O(L(t+b))` at `B = L`, which is `<= c N*` only via
`X5(4)` (`t+b <= 3(t+ln L)`); the note asserts `c_10` exists on the
union without spelling this out. One line repairs it.

## 5. Missed updates: (F1), (F2), sources

### 5.1 (F1) — **FAIL**: nstar6 closes same-length separation for all `k*`

The audited note §6.2`(F1)` states: nstar4 Theorem A invalid for
`k* >= 3`; "`KL >= lambda^2/h^2` is **PROVED for `k* <= 2`** … and
**OPEN for `k* >= 3`**", with a finite census as "consistency evidence
only". That was true at `af312f8`. It is false at the `855ae8f` tip.

`nstar6-same-length-support-506.md` (independently audited, no FAIL)
proves, with no convexity step, the support lemma (a non-zero signed
measure on `Sigma^m` with all marginals of order `< m` vanishing has
support `>= 2^m`), the exact collapse `K^{⊗m} D_J = lambda^m D_J`, and
`||D_J||_1 >= 2^m/h`, hence for same-length pairs

```
KL(q_S || q_T) >= (1/2)(4 lambda^2)^m / h^2,
```

with `m` the first non-zero marginal order. Since `4 lambda^2 > 1`,
`m >= 2` (equal compositions, i.e. `k* >= 2`) gives
`KL >= 8 lambda^4/h^2 = (307328/50625)/h^2`, and `m = 1` gives
`KL >= 2 lambda^2/h^2`. As `1/h^2 >= L/B^4` for `L <= h <= B`, the
same-length `(US)` bound `KL >= cL/B^4` now holds for **every** `k*`
with `c = 8 lambda^4` (my verifier block [D] checks the constants and
the `1/h^2 >= L/B^4` step exactly). The nstar6 audit's one correction
(the `k* = L` family comparison is reversed: the proved upper bound is
*larger*, so the family is far from tight) does not touch the theorem.

**Corrected (F1):** nstar4 Theorem A's proof is invalid for
`k* >= 3` (affinity bridge the wrong way); the *statement* is now
proved for all `k*` by nstar6 with the stronger constant
`8 lambda^4/h^2` (`m >= 2`), superseding both the `k* <= 2` repair and
the census. The same-length `k* = Theta(L)` case is closed, not open.

### 5.2 (F2) — **FAIL as stated**: nstar7 strengthens the cross-length bound

The audited note §6.2`(F2)` states the general proportional bound as
"only `KL >= 2(28/31)^{2L} g^2/(h^2h'^2)` **PROVED**; the four-entry
step giving the constant 8 is false for tensors". The four-entry
critique of the *level-`L` tensor* argument is correct (the nstar5
audit's two-entry counterexample `e_{0…0} - e_{10…0}` stands). But the
conclusion is superseded.

`nstar7-cross-length-kstar3-506.md` with `nstar7-audit-506.md`
(Lemma 3.1 and Theorem 1 **PASS**; Theorem 2 **PASS with stated
repairs**) proves at level `k*`, using *both* end marginals (valid at
level `k*`, unlike at level `L`):

```
KL(q_S || q_T) >= 8 lambda^4 (28/31)^{2k*-4} g^2/(h^2 h'^2)
               >= 32 lambda^4 (28/31)^{2k*-4} / B^4   (primitive, g>=2),
```

for proportional pairs with `k* >= 2`. At `k* = 2` this is the audited
nstar5 bound; for `k* >= 3` it strictly dominates the bound the
audited note cites, by the factor
`4 lambda^4 (28/31)^{2k*-4-2L} >= 4 lambda^4 (28/31)^{-4} ≈ 4.56 > 4`
(my verifier block [D] checks the exact dominance on a grid). The
nstar7 audit's repairs to Theorem 2 (the `g = 3`, `d = (2,1)` structure
forcing `k* = 3`) must be carried with it: the statement needs the
equal-2-window-law hypothesis, `L >= 3`, and divisibility reading
`a | c1(S)`, `b | c1(T)` (not `b | c1(S)`). The exact missed class is
now: Theorem 1 implies `(US)` with constant `c` iff
`L <= (8 lambda^4/c)(28/31)^{2k*-4} g^2 B^4/(h^2h'^2)`; in normalized
form it misses every pair with `L > (32 lambda^4/c)(28/31)^{2k*-4}`
(`L > 19.8/c` at `k* = 3`).

**Corrected (F2):** non-proportional `k* = 1` and proportional
`k* = 2` bounds as in the audited note (PASS); general proportional
bound upgraded to nstar7 Theorem 1 above; `(US)` (`KL >= cL/B^4`
uniformly) remains **OPEN** exactly in the cross-length rows — now
including the `g = 3`, `d = (2,1)`, `k* = 3` family (large `L`) and
`k* = Theta(L)` pairs — and is **closed** in the same-length rows by
nstar6. The nstar7 variance obstruction (sum-of-triples statistic,
`Var = Omega(L^2)` on the clustered family; random-sign/Azuma remarks
heuristic per the audit) belongs in "failed approaches" for the `(US)`
route, not in the composition obligations.

Neither correction changes `X5` items 1-4 or Theorem 3.1`'`, since the
composition never uses `(US)`. They change §6.2, §6.3 (`X5` paragraph),
the ledger's "Failed approaches", and the §9 recommendation's
yardstick context. The audited note's `(F2)` first two bullets and the
`k* = 2` witness arithmetic are unaffected (my block [C] recomputes
the witness `000111`/`00001111`, `||D||_1 = 1/6`, certified
`KL ≈ 0.013655491 < 2 lambda^4/h'^2`, with a corrected `ln` bracket —
see §7).

### 5.3 Sources and the Fano kernel notes

§0.2 reads the context "on this branch (`origin/optimal-noisy` at
`af312f8` unless marked)". `af312f8` is an ancestor of the tip
`855ae8f`; between them landed nstar6, nstar7, their audits, and the
milestone-3 Fano kernel notes (`noisy5-statistical-fano-506.md`,
`noisy5-two-defect-lower-review-506.md`: the two-defect `KL`
computation and the combined `B = L` lower bound are now
kernel-checked, review verdict PASS with documentation repairs only).
The audited note therefore (i) misses §5.1-§5.2, and (ii) understates
`X5(3)`'s evidence class: the `ln L` term of the `B = L` lower bound
is now kernel-checked in addition to analytically audited. The
statement of `X5(3)` is unchanged. **Repair:** re-pin §0.2 to
`855ae8f`, add the four nstar6/nstar7 files and the two Fano notes,
and update `(F1)`/`(F2)`/`X5` as above. **Verdict for items 8, 9, 11:
FAIL** (statements false as written at the tip; repairs above).

### 5.4 (F3) and (F4) — PASS

`(F3)` bldecode4: the D1 FAIL / D2 PASS-with-repairs / D3 FAIL summary
matches `alignability-split-audit-506.md` (witness `A^{L-1}C`,
9-mer-rigid with out-degree `L-8 >= 2` at `A^8` — my block [E]
recomputes the out-degree at the specific vertex `A^8`, not an
arbitrary start vertex). `(F4)` Proposition 5.4: the four failures
(range bound, dropped `c_B`, `B = L` case, expectation computability,
plus the false constant-separation hypothesis) match
`middle-band-certified-audit-506.md` §6; the exact counterexample
`q_{A^{99}C}(AAA) = 166421/200000 > 1/100` recomputes exactly
(block [F]).

## 6. Smallest open set and order

**Smallest set. PASS with stated qualifications.** After repairs
§1.6(1), `{X6', X7', X8', X9', X10'}` is sufficient by Theorem 3.1`'`
and minimal *for this architecture*: the five home classes are
disjoint length intervals covering `{h >= L}` (`X4`), so each regime
needs a covering branch, and no proved branch covers two regimes. The
note's own caveat is correct and should be kept: a single
promise-certified branch spanning adjacent regimes would shrink the
set; none is known. The "irreducible core" decomposition
`{P-sound self-check} ∪ {P-complete on R0..R4}` (six statements) is a
useful heuristic but not a proven decomposition: a generic self-check
still needs a per-regime acceptance (completeness-of-verifier) proof,
so the honest count is five branch obligations, each with two halves.
The nstar6/nstar7 updates do **not** shrink the set: `(US)` is a
yardstick upper-bound route the composition never uses (§3). **PASS
with qualifications.**

**Order. PASS with stated qualifications.** The width table is exact
(block [A]: `L=30`: `R1=5, R2=31, R3=219340`; `L=100` likewise), but
the proxy is applied inconsistently to `R4` exactly as the previous
audit flagged for `composition-506.md`: by raw width `R4` is infinite
and first; by *missing* width it is last because `X6'` is already
complete on `H_6`. The note presents both orders and labels the proxy
("counts lengths, not truths or hardness"), so this is a qualification
of a heuristic. My recommended order differs in one respect:

1. **Interface repairs first** (§1.6 items 1-4, §2's explicit
   silent-mis-decode sentence, §4's labelling repair). These are cheap,
   purely editorial/proof bookkeeping, and every later packet needs
   them settled (in particular, whether `BOUNDEDDEFECT`/`SPARSELAG`
   exist as scheduled obligations changes what "a branch" means).
2. Then the audited note's order is sensible: a shared promise-sound
   self-check (the single highest-leverage statement, since
   (P-sound) is open for all five branches), `X10'`/`X8'` next
   (audited `O(nL)` positives exist; the missing halves are the
   general decoder resp. the residual class, plus certificates),
   `X7'` (no correct general branch yet), `X9'` residuals, and `X6'`
   (P-sound only) last — noting that if step 2's self-check is proved
   generically, `X6'` falls out immediately and its "last" placement
   is moot. The linear-time-obstruction assessment (§7.3) is a
   judgement, correctly labelled as such: plausible only for `X10'`
   via known routes (FFT front end `O(nL log L)` under the standard
   convolution conjecture; fixed-width spectrum obstruction), with no
   general lower bound claimed anywhere. **PASS with qualifications.**

## 7. The audited finite verifier

`verify_506_composition2.py` passes (13211 checks). Three defects,
none of which overturns a load-bearing conclusion:

1. **The `ln 2` bracket is invalid.** `_ln2_bracket` takes the partial
   sum of the alternating harmonic series through `2m` terms as an
   *upper* bound. Even partial sums increase to `ln 2` from below, so
   the claimed bracket `[0.680733…, 0.688998…]` excludes
   `ln 2 = 0.693147…`. Consequently `log_bounds` is not rigorous when
   its range reduction uses `e ≠ 0`. Block [8]'s witness conclusion
   survives because every ratio `p/q` in that computation lies in
   `[1/2, 2]` (after the `x<1` inversion, `e = 0`, so `ln 2` never
   enters) — I verified the ratio range and recomputed the bracket
   with a corrected `ln 2 = 2·atanh(1/3)` bracket (block [C]:
   `KL ∈ [0.013655491, 0.013655491]`, width `< 10^-6`, both
   inequalities to the refuted and corrected bounds hold). **Repair:**
   replace `_ln2_bracket` by the `atanh` bracket, or restrict the
   docstring's rigour claim to ratios in `[1/2,2]`.
2. **Block [3] tautology.** `ok(2**(-ti) <= 2**(-t) or 2**(-ti) <= 2**(-t))`
   checks the same (floating-point, for non-integer `t`) comparison
   twice. The fact `2^-ti <= 2^-t` follows from `ti >= t` and is
   checked directly in my block [B]; the audited line should be
   deleted or replaced by the exact integer comparison.
3. **Block [5] checks `h = 4^{L-1}`, not the binary
   `h = 2^{L-1}`** used for the `X6'` Definition-3.1 refutation. The
   analytic growth argument in the certified audit covers it; my
   block [A] adds the finite `2^{L-1} >= K4` check for `11 <= L < 80`.
   Also, block [7]'s abstract bridge counterexample asserts
   `rho(delta_0, delta_1) = 0` in a comment without computing it; as
   labelled illustration it is fine, but it is not a check.

**Verdict for item 13: PASS with stated repairs.** Blocks [1], [2],
[4], [9], [10], [11], [12], [13] recompute correctly (my verifier
independently covers [1]/[2] counterparts in blocks [A]/[B], [9] in
[E] with the specific-vertex fix, [10] in [F]).

## 8. Corrected statements (summary)

1. **Theorem 3.1`' (repaired).** As audited §5, with: the schedule
   containing only the five regime families (or two additional sparse
   obligations `X9a'`/`X9b'` with explicit home classes); `VERIFY_u`
   at exponent `u` defined in the branch interface; a guard-inactivity
   line (`n >= C N*` implies `n >= L` and `n >= t` via `X5(2)`/`X5(3)`
   for the chosen `C`); output length bounded by branch work, not by
   `U`; every scheduled sub-branch call enumerated in `k`.
2. **(F1) corrected.** Same-length separation is proved for all `k*`
   (nstar6): `KL >= (1/2)(4lambda^2)^m/h^2`, hence
   `>= 8lambda^4/h^2` for `k* >= 2` and `>= 2lambda^2/h^2` for
   `k* = 1`; same-length `(US)` closed with `c = 8lambda^4`.
3. **(F2) corrected.** Cross-length proportional bound upgraded
   (nstar7 Theorem 1, with Theorem 2's repairs): 
   `KL >= 8lambda^4 (28/31)^{2k*-4} g^2/(h^2h'^2)`; `(US)` OPEN
   exactly for cross-length pairs with
   `L > (8lambda^4/c)(28/31)^{2k*-4} g^2 B^4/(h^2h'^2)` (normalized:
   `L > 19.8/c` at `k* = 3`).
4. **(P-complete) labels.** Subclass positives for `X7'`–`X10'` read
   "`h`-correct on SPEC; verified form OPEN" until certificates are
   supplied; `X6'` reads "(P-complete) on `H_6` via P17".
5. **Sources.** Re-pin to `855ae8f`; add nstar6/nstar7 + audits and
   the kernel-checked Fano notes; `X5(3)` evidence strengthened
   accordingly.
6. **Silent mis-decode.** Add to Remark 3.3`': with today's subclass
   branches the selector can silently accept a wrong verified word on
   uncovered truths; Theorem 3.1`'` accounts for this only
   hypothetically, through `Xi'`.

## 9. Finite verifier of this audit

`python3 docs/research/verify_506_composition2_audit.py` checks, with
exact integer/rational arithmetic (independent code):

* [A] `K` minimality/feasibility, ordering, partition and boundaries
  for `L = 2..300`; `2^{L-1} >= K4` for `11 <= L < 80`; §7.2 widths;
* [B] the dispatch counterexample and `4/3` repair; `ti <= 4t/3`;
  the exact `(k+1)2^-u <= 2^-ti` union bound for `k <= 32`;
  `(ti+6)/ti <= 3`; the majority ingredient `10·2^-3t <= 2^-(t+2)`;
* [C] the invalid audited `ln 2` bracket (exhibited against a
  corrected `atanh` bracket); the nstar5 witness `||D||_1 = 1/6` and
  the certified `KL` bracket below `2lambda^4/h'^2` and above
  `8lambda^4 g^2/(h^2h'^2)`, with all ratios in `[1/2,2]`;
* [D] nstar6 constants (`8lambda^4 = 307328/50625`,
  `(1/2)(4lambda^2)^m >= 8lambda^4` for `2 <= m <= 60`,
  `1/h^2 >= L/B^4` grid) and nstar7 dominance over the audited bound
  (exact grid, factor `> 4`);
* [E] the bldecode4 witness with out-degree computed at `A^8`
  specifically, and 9-mer rigidity by Eulerian enumeration
  `L = 10..13`;
* [F] the Proposition 5.4 counterexample
  `q_{A^{99}C}(AAA) = 166421/200000 > 1/100`; `c_10` arithmetic;
  the `C`-constant demands `70000` and `4×10^8`.

Recorded output 2026-12-11:

```
[A] thresholds, partition, de Bruijn length vs K4
[B] dispatch 4/3 repair; confidence/union arithmetic
[C] nstar5 witness KL with corrected ln bracket; audited ln2 flaw
    KL bracket [0.013655491, 0.013655491]
[D] nstar6/nstar7 constants the audited note misses
[E] bldecode4 witness: rigidity vs out-degree at A^8
[F] Prop 5.4 counterexample; X10' and constant arithmetic
OK: 9756 composition2-audit checks passed
```

The computations are evidence for the finite instances only; the
unbounded statements are the arguments above.

## 10. Ledger

**Question.** Independent audit of the promise composition note:
selector `X3'` and Theorem 3.1`'` (constant `C`, gate independence,
`k <= 16`, comparator knowledge); sufficiency of Definition P
promise-soundness; each `Xi'` status against the audited notes
including nstar6/nstar7; minimality and order of the open statements.

**Result.** The composition implication survives the interface change:
`X3'` and Theorem 3.1`'` re-derive correctly from Definition P, with
repairs (the two sparse scheduled calls need obligations or removal;
`VERIFY` must be defined at exponent `u`; guard inactivity and output
length need one line each). Promise-soundness is sufficient
conditionally on full `Xi'`, because the home classes partition by
length and `T` only asks for correctness at `n >= C N*`; with today's
subclass branches a truth outside every proved subclass can be
silently mis-decoded, which the note should state explicitly. `X1'`,
`X2'`, `X4`, `X5` items 1-4 pass; `X6'`–`X10'` statuses are accurate
except that `h`-correct subclass results are labelled as
(P-complete) (verified form open) for `X7'`–`X10'`. Two status claims
**fail** as written at tip `855ae8f`: `(F1)` same-length `k* >= 3` is
proved by nstar6 for all `k*` (not open), and `(F2)`'s general
cross-length bound is superseded by nstar7 Theorem 1 (with its audit
repairs), while `(US)` remains open exactly cross-length. `(F3)` and
`(F4)` pass. The smallest open set is the five branch obligations for
this architecture; the order is a sound heuristic once the interface
repairs are moved first. The audited verifier's `ln 2` bracket is
invalid in general (its block-[8] conclusion survives because the
witness ratios lie in `[1/2,2]`).

**Epistemic class.** Independent audit of an analytical composition
note: proof re-derivation, source/status reconciliation against
audited corrections, and exact finite arithmetic. No Lean, no new
estimator, no lower bound, no milestone.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; single-strand oriented reads; `t >= 3`; the audited
sources at their corrected statements; `N*` as in the goal note
(comparator knows `B`, not `h`).

**Evidence.** `composition2-promise-506.md` and
`verify_506_composition2.py` at `de7dcec`; on `origin/optimal-noisy`
at `855ae8f`: `composition-506.md`, `composition-audit-506.md`,
`middle-band-certified-audit-506.md`, `nstar4-audit-506.md`,
`nstar5-audit-506.md`, `nstar6-same-length-support-506.md`,
`nstar6-audit-506.md`, `nstar7-cross-length-kstar3-506.md`,
`nstar7-audit-506.md`, `alignability-split-audit-506.md`; on `main`:
`bounded-defect-all-lengths-506.md` §7; and
`verify_506_composition2_audit.py`.

**Failed approaches.** Taking `(F1)`/`(F2)` at face value at the tip:
both are superseded (nstar6 closes same-length; nstar7 upgrades
cross-length). Trusting the audited verifier's `ln 2` bracket outside
`[1/2,2]`: it is reversed. Reading `h`-correct subclass results as
(P-complete): Definition P requires verified outputs. Scheduling
`BOUNDEDDEFECT`/`SPARSELAG` with no obligation: the selector's union
bound charges every scheduled call. Keeping `VERIFY` at exponent
`ti`: branches run at `u`.

**Recommended next packet.** Repair the composition2 note per §8
(interface repairs first, then `(F1)`/`(F2)`/sources updates and the
(P-complete) relabelling). Then the shared promise-sound self-check
(spectrum-count goodness-of-fit at the candidate length, with
`(O3)`/`|g| <= B` disposed of), which discharges the (P-sound) half of
all five branches at once if proved generically.

**Branch and commit.** `research/506-s49-c2audit-20261211`; this note
and its verifier are committed on that branch. The audited branch
`research/506-s49-compose2-20261211` at `de7dcec` was not edited.
