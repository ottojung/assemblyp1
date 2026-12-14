# Independent audit of `x10-anchor-506.md`: `ANCHOR` on `SING ∩ H^(16)`, exact A-rich obstructions, marker-gap ratios (#506 milestone 2, exactly `eps = 1/20`, gap-map leaves O4/O5)

Status: **independent audit research note, PASS / PASS with repair / FAIL per
item; repairs R-A1--R-A7 applied to the audited note, the constant repairs are
not applied; no new decoder is claimed here, no lower bound, no milestone
completion; not Lean-checked.** Session 50, 2026-12-13, branch
`research/506-s50-x10anchoraudit-20261213`, based on
`origin/research/506-s50-x10anchor-20261213` at `bc4144f6`, with
`origin/optimal-noisy` merged in (at `e20fe384`). The audited note is
[x10-anchor-506.md](x10-anchor-506.md) (branch
`research/506-s50-x10anchor-20261213`); I wrote none of it.

Controlling plan and scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506,
milestone 2, exactly `eps = 1/20`, the slice `h = L`, `B = L`). This audit
uses only the `h = L` slice of the scope lock and the gap-map slice
`L >= 400` of [m2-gap-map-506.md](m2-gap-map-506.md) O4/O5 where that is the
relevant scope.

Companion finite verifier:
[`verify_506_x10_anchor_audit.py`](verify_506_x10_anchor_audit.py) (standard
library and `fractions.Fraction` only; exact integer/`Fraction` arithmetic;
no randomness; no floating point in any decision; 140 recorded checks). It
does not import or copy the author's verifier.

Labels: **proved** (argument from imported statements), **imported audited**
(from a named note with an independent audit), **verified finite** (exact
bounded computation; evidence only), **open**, **conjecture**.

## 0. Verdicts

| Item (packet order) | Verdict | Exact repair |
|---|---|---|
| `SING ∩ H^(16)` nonempty | **PASS** | none; it is nonempty exactly for `2 <= L <= 3^16+16` (Section 1) |
| Theorem A, `(P-complete)` | **FAIL as stated** (`2 <= L <= 15`), **PASS with repair** on the gap-map slice `L >= 400` | R-A1 `L >= 16`; `N_q = 4L(u+2)`; add the located-tail Chernoff; `m >= 2` gives `>16`, not `32` (Section 2) |
| Theorem A', slice `(P-sound)` on `H^(16)` | **PASS with repair** | R-A5: the last inference must use the consensus, not the 16 windows around `c_g`; record `C_0` as absolute (Section 3) |
| `N_q <= 6 x 10^8 N*` | **PASS** | none; `3(u+2) <= 6(u+ln L)` for `u >= 3`, `L >= 2` (Section 2.3) |
| worst-case `O(nL)` | **PASS with repair** | R-A8: replace the hash lookup by a sorted merge, or a worst-case word-RAM dictionary (Section 2.4) |
| error `<= 2^-u` with exact constants | **FAIL at `N_q = 3L(u+2)`** (`u = 3,4` multiplicity; `L = 16` anchor union and located tail), **PASS with repair** for `L >= 400` | `N_q = 4L(u+2)` and the located-tail Chernoff; the anchor union still needs a sharper estimate for `16 <= L < 400` (Section 2.2) |
| Theorem B means | **PASS with repair** | exact `15.534073668...n` and `0.280512929...n`, not `15534073/10^6` and `4383/15625` (Section 4.1) |
| locator error `> 0.35` | **PASS with repair** | true value `0.354368068...`; the recorded DP and `87869/250000` are wrong, the conclusion survives (Section 4.2) |
| obstructions stated no broader than proved | **PASS with repair** | R-A9: "not `(P-complete)` on any class containing the pair" is method-level only (Section 4.4) |
| contradiction with merged statements | **PASS**, none found | checked `x10-pu-remainder`, its audit, `x10-circuit-likelihood`, `x10-remainder`, `x10-decoder-half` (Section 5) |

## 1. The home class `SING ∩ H^(16)` is not empty

This was the packet's first question. It is not empty, and its exact length
range is:

**Claim 1.1 (proved in this audit + verified finite).** `SING ∩ H^(16)`
contains a primitive word for every `L` with `2 <= L <= 3^16+16`, and for no
larger `L`.

*Proof.* Let `S in SING ∩ H^(16)` and let `c` be a letter of multiplicity
one, at position `p`, with `L >= 16`. The `L-16` cyclic 16-windows that avoid
`p` are pairwise distinct (definition of `H^(16)`) and avoid `c`, so they are
16-mers over the other three letters: `L-16 <= 3^16`. For `L < 16`, take
`S = A^{L-1}C`: it is primitive, `C` is unique, and its `16`-windows are the
`L` rotations of the periodic word, which are distinct (`H^(16)` is automatic
here). For `16 <= L <= 3^16+16`, take a de Bruijn cycle of order `16` over
three letters not containing `C`, cut it open (a path of `3^16` edges) and
append one `C`: the `L-16` windows avoiding `C` are distinct edges of the
path, the `16` windows containing `C` differ by the offset of `C`, and `C`
appearing once makes the word primitive. `[]`

The verifier ([A]) checks the witness `de Bruijn(2,16)` prefix plus `C` for
`L in {16..39, 64, 100, 200, 400, 401, 1000}` and `A^{L-1}C` for
`L = 2..15`; it also recomputes the binary census (`L = 16,17,18`:
`H^(16) = 4080, 7710, 14526` of `4080, 7710, 14532` primitive classes and
`SING ∩ H^(16) = 2, 2, 0`), which agrees with the note's Section 6.

Two consequences matter:

* Theorem A is not vacuous, but its home class is empty for all
  `L > 3^16+16 = 43046737`. Since the gap-map slice is unbounded in `L`,
  Theorem A can only ever be a bounded-length slice result.
* `H^(k)` is *increasing* in `k` (a repeat of a `k`-window repeats its
  prefix of length `k-1`), so `H^(15) ⊆ H^(16)`. The audited note's
  `H_SING16` therefore contains the already decoded `SING ∩ H^(15)` and adds
  the `k* = 16` part. The note's `U ∩ H^(16) = U ∩ {k* = 16}` is correct.
* Relevance to `U` is still **open**: no `U ∩ H_SING16` witness is known
  (Section 5.2), and the note says so.

## 2. Theorem A: `ANCHOR` is `(P-complete)` on `H_SING16`

### 2.1 The statement is false for `2 <= L <= 15`

At `L < 16` the anchor set of Definition 2.1 has at most `L < 16` distinct
values, and each anchor value contains `c` at several offsets, so the "offset
`j(w)`" of step 3 is not even a function and `j` cannot be a bijection onto
`0..15`. `ANCHOR` therefore always abstains, while `(P-complete)` at
`u >= 3` demands success `>= 1-2^-u >= 7/8`. Exact counterexample:
`L = 2`, `S = AC`, `N_q = 30`. The verifier ([A]) checks, for every
`L = 2..15`, that `A^{L-1}C` is primitive, `SING` and in `H^(16)`, that the
`16` anchor values are only `L` distinct strings, and that some anchor value
carries `c` at more than one offset. The note's Section 6 parenthetical
"`L<16`: `H^16` vacuous" is correct in the sense that `H^(16) = H_10` for
`L <= 17`, but it does not make the decoder well defined there.

**Verdict: FAIL as stated. Repair R-A1 (applied): add `L >= 16` to Theorem
A.**

### 2.2 The error `2^-u` does not follow at `N_q = 3L(u+2)`

Three independent constant gaps, all exact:

1. **Multiplicity union (Lemma 3.4).** The Bernstein coefficient is exactly
   `ex = 98/365` (the note's `268493/10^6` is a truncation). At
   `n = 3L(u+2)` the exponent is `3(u+2) ex`. The union over four letters
   and the factor `2` need exponent `>= (u+3) ln 2`, not `(u+2) ln 2`. The
   verifier ([C]) proves with exact rational `exp` bounds that at `u = 3`
   `8 exp(-15 ex) > 2^-3` (in fact `0.14256 > 0.125`) and at `u = 4`
   `8 exp(-18 ex) > 2^-4` (`0.06371 > 0.0625`), while at `u = 5`
   `8 exp(-21 ex) < 2^-5`. With `N_q = 4L(u+2)` the exponent is
   `4(u+2) ex >= (u+3) ln 2` for every `u >= 3`, and
   `4(u+2) <= 6(u+ln L)` still holds.
2. **Anchor-set union (Lemma 3.3).** At `L = 16`, `u = 3`, `n = 240`, the
   recorded union bound is `nL exp(-n/100) = 3840 exp(-2.4)`. The verifier
   ([C]) proves `exp(2.4) < 12` exactly, hence the bound is `> 320 > 1/8`: it
   misses the target by a factor `> 2500`. At `L = 400`, `u = 3`
   (`n = 6000`) it is `2.4 x 10^6 exp(-60) < 1/8`. The note checks only
   `L = 400`.
3. **Located-read tail.** The located probability is at least
   `65733/125000` (itself a truncation: the exact value is
   `0.525864971...`). At `L = 16`, `u = 3`, `n = 240`, the verifier ([C])
   computes the exact binomial tail
   `P[Bin(240, 65733/125000) < 120] > 1/8` in integer arithmetic (it is
   `0.192894...`), so the claimed `2^-u` bound on `n' < n/2` is false at `N_q`. Using the exact
   located probability `0.770221...` (the mask DP of Section 4.2, times
   `19/20`) the Hoeffding bound at `n = 240` is `exp(-35.04)`, well below
   `2^-3`; so the repair is to prove the sharper located probability (or
   raise `N_q`).

The consensus exponent itself is fine: with `n' = n/2`, `(81/200)(n/2)` at
`L = 400`, `u = 3` is `1215`, against `u ln 2 + ln L < 9`. But the author's
verifier checks `(81/200)(3/2)(400) = 243`, not `1215`: it omits the factor
`u+2` (verifier defect V3 below).

**Verdict: FAIL at `N_q = 3L(u+2)` for `u = 3,4` and at `L = 16`; PASS with
repair for `L >= 400` with `N_q = 4L(u+2)` and the located-tail Chernoff.**
The range `16 <= L < 400` is not established by the recorded bounds; I do not
claim the decoder is false there.

### 2.3 The comparison `N_q <= 6 x 10^8 N*`

`(I-YARD)` (composition3 `X5(3)`, imported audited) gives
`N*(L,L,delta) >= 10^-8 L(t+ln L)` with `t = log2(1/delta)`, so at
`delta = 2^-u`, `N* >= 10^-8 L(u+ln L) >= 10^-8 L u`. Hence
`N_q = 3L(u+2) <= 6L u <= 6 x 10^8 N*` for `u >= 3` (indeed
`3(u+2) <= 6u` iff `u >= 2`; `ln L >= 0`). With the repaired
`N_q = 4L(u+2)` the same comparison holds: `4(u+2) <= 6(u+ln L)` for
`u >= 3`, `L >= 2` (at `u = 3`: `20 <= 18 + 6 ln L` iff `L >= e^{1/3}`).
For `B > L`, `X5(1)` monotonicity gives `N*(B,L,delta) >= N*(L,L,delta)`.
This is the right scope (`B = L` slice, `delta = 2^-u`) and the right lower
bound. The author's verifier checks `3(u+2) <= 6(u+2)`, which is weaker but
valid.

**Verdict: PASS.**

### 2.4 Worst-case `O(nL)`

Counting, radix sorting `nL` 32-bit 16-mers (4 passes), localisation `O(L)`
per read and consensus `O(nL)` are all `O(nL)` word-RAM. The exception is
step 4: "look each up in `Ahat`" uses a hash set, which is `O(1)` expected,
not worst case. **Repair R-A8:** since both the `nL` read windows and `Ahat`
(16 values) are sorted, locate by a merge/join over the sorted list, which is
deterministic `O(nL)`; or use a worst-case word-RAM dictionary. With that,
**PASS with repair**.

## 3. Theorem A': slice `(P-sound)` on `H^(16)`

The three multiplicity cases are sound in outline:

* `m >= 2`: the `16m` windows containing `c_g` are true windows with mean
  `>= (19/20)^16 n > (43/100)n`, so they are in `Ahat` whp; as a *set* they
  occupy the interval of starts `[p_min-15, p_max]`, of size
  `16 + (p_max-p_min) >= 17 > 16` for `m >= 2` (the note's "`32`" is only
  the multiset count). The chain bijection needs exactly `16`, so it fails.
  The verifier ([C]) checks the `>= 17` for three position pairs.
* `m = 0`: every `w` containing `c_g` is non-anchor; the mean is at most the
  `d >= 1` part of the Hamming sum, `< 1/4`, so `Ahat` is empty whp and the
  chain check fails.
* `m = 1`: non-anchor `w` have mean `< 1/4` (Lemma 3.2, exact
  `0.175750...`), so `Ahat` is exactly the 16 true windows whp.

But the last inference of the `m = 1` case is not valid as written: "`g`'s
windows at offsets `0..15` from `c_g` equal `S`'s, so `g` is a rotation of
`S`". Sixteen windows around one position cover only `31` positions, not the
whole circle when `L > 31`. What actually forces `g = S` is the consensus
over the located reads, which the note does not state in Theorem A'. The
verifier ([C]) checks the exact located probability `> 3/4` and the
Hoeffding bound at `n = 240`. Two further details are implicit:

* conditioning on being located biases the noise; the located event is
  decreasing in the corruption set, so the conditional per-position error is
  at most `1/20` (FKG), or one uses the crude bound
  `(1/20)/(65733/125000) < 1/10`;
* the absolute constant `C_0` is never displayed, but the failure exponents
  are linear in `n` and `N* >= 10^-8 L(u+ln L)`, so some absolute `C_0`
  exists for `C_506` at `B = L`.

**Verdict: PASS with repair (R-A5, applied).** The scope restriction to
`H^(16)` (not all of `H_10`) is correctly stated by the note.

## 4. Theorem B: the audited pair `S_U` / `S_U'`

### 4.1 The means

The verifier ([D]) recomputes exactly, over all `2000` windows of `S_U`:

* `E[count(W_0)]/n = 1908826972335310165069/122880000000000000000 =
  15.534073668...`;
* `E[count(T A^14 C)]/n = 103408286333690108081/368640000000000000000 =
  0.280512929...`.

The note's `15534073/10^6` and `4383/15625` are the six-digit truncations of
the author's `show`; the abstract's `0.280513` is even a rounding error. All
16 true anchor windows have the same mean (checked: the window multiset is
shift invariant). The second value is `> 1/4`, so the threshold test cannot
isolate the true anchors. **PASS with repair (R-A2, applied).**

### 4.2 The locator error `> 0.35`

The recorded match-count formula `max(0, neg-pos-1)` uses the *farthest*
right-hand corruption; the definition kills offsets `j <= 15-d` for a
corruption at `+d`, so the *nearest* right-hand corruption is what matters.
Exact counterexample: one corruption at `+5` leaves `j = 11..15`, i.e. `5`
matches, not `10`. The verifier ([D]) recomputes the distribution with a
`2^16`-mask DP over the `30` neighbours (the definition), and gets a locator
failure probability of `0.354368068... > 7/20` (the note's recorded
(truncated) `87869/250000 = 0.351476` came from the wrong DP). The conclusion
`> 0.35 > 3/10` survives. **PASS with repair (R-A6, applied).**

### 4.3 The marker-gap ratio and the separation

* Marker gap: the exact ratio is `3249L/(L+59)^2`, not `3249/L`; it exceeds
  `1` exactly for `L <= 3129` (verified: `3129` gives `1.00027...`, `3130`
  gives `0.99996...`), not `L < 3249`. **PASS with repair (R-A3).**
* Lag-200 separation: the exact means are `328/225` and `44/75`
  (separation `196/225 > 4/5`), not `1.457777` and `0.586666` (truncations).
  Chebyshev at `n = 10^7` is ample: the exact threshold is
  `n >= 295200000/2401 = 122948.77...`. **PASS with repair (R-A4).**

### 4.4 Are the obstructions stated no broader than proved?

Mostly. The exact statements proved are: `A^16` occurs `1952` times (so the
pair is outside `H^(16)`), the threshold set is polluted in mean, the
max-match locator fails `> 7/20` even with exact anchors, and the marker-gap
statistic has ratio `3249L/(L+59)^2`. The note's summary "the anchor-count
method is not `(P-complete)` on any class containing the audited pair" is
broader: it does not prove that the `ANCHOR` branch fails, only that a
max-match locator and the threshold heuristic do. The note does not claim
`N*` is infinite for the pair; the pair is separable by the lag statistic at
finite `n`, so nothing here makes `N*` infinite. **PASS with repair
(R-A9, applied: state it as method-level).**

## 5. Cross-note consistency

### 5.1 Checked notes

* **`x10-pu-remainder-506.md` + its audit.** Theorem B there: `S_U, S_U'` are
  distinct classes in `U \ E_16` with equal `D_16`, for `L >= 2000`. The
  anchor note's `S_U, S_U'` are the same literal words; my verifier
  re-checks `D_16` equality, `SING`, non-`H^(16)` and the `A^16` count. No
  contradiction.
* **`x10-circuit-likelihood-506.md` (x10-circ) Theorem CL.** It rules out the
  named family `CL` (explicit circuit list, whole-read likelihood argmax,
  `M <= W_CL n ceil(log2(nL+2))` circuits) on `T_16`. `ANCHOR` computes no
  circuit list and no likelihood argmax, so it is not in `CL`; no
  contradiction.
* **`x10-remainder-506.md` Theorem A2.** `S_SING` is in `U cap E_16` at
  `L = 400`. Its literal word has `k* = 200` (my verifier [E] recomputes it
  from the literal), so it is not in `H^(16)` and is not a `U ∩ H^(16)`
  witness. No contradiction with "no witness known".
* **`x10-decoder-half-506.md` + audit.** It decodes `H^(15) = {k* <= 15}`.
  Since `H^(15) ⊆ H^(16)`, Theorem A is a different decoder on a superset of
  that slice, not a contradiction. (Its `out_inv16` covers the `k*=15` part.)
* **`x10-t16-506.md` Theorem O16, `x10-pu-remainder` Lemma 2.1.** Method
  obstructions for different families (fixed-order inversion/Eulerian;
  exact-estimate branches). `ANCHOR` is neither. No contradiction.

### 5.2 What is still open

`U ∩ H_SING16` nonemptiness (no witness; nothing here proves it empty), a
decoder for `A`-rich `SING`, `(P-sound)` on all of `C_506`, and `B > L`. The
note lists these; I agree.

## 6. Defects of the author's verifier `verify_506_x10_anchor.py`

These are verifier defects, not necessarily false conclusions:

* **V1 (fixed).** The locator match-count DP maximises the positive corrupted
  offset instead of taking the nearest one. The corrected value is
  `0.354368...` (still `> 7/20`).
* **V2 (fixed).** `(n_gate * L * 2) ** Fraction(1,2)` returns a Python
  `float`; the file's claim "no floating point in any decision" was false.
  Replaced by the integer comparison `400 L mu < n`.
* **V3 (fixed).** The consensus check used `cons * (3/2) * 400 = 243`
  instead of `cons * (n/2) = 1215` at `L = 400`, `u = 3`.
* **V4 (fixed, cosmetic).** `windows(w,k)` returned only `min(k,L)`
  letters for `k > L`; it now returns the true cyclic window. It changes no
  used check but makes the `L<16` census line meaningful.
* **V5.** `show()` floors to six decimals, and the note quotes these values
  as exact fractions (`703/4000`, `268493/10^6`, `15534073/10^6`,
  `4383/15625`, `1.457777`, `0.586666`, `65733/125000`). None is exact.
* **V6.** The [C] check output order depends on Python's string-hash
  randomisation, so the recorded output is not reproducible line by line.
* **V7.** The theorem-level constant gaps of Section 2.2 are not tested at
  all (the multiplicity check only tests `(u+2) ln 2`; the anchor union and
  located tail are tested only at `L = 400`).

## 7. Repairs and recommended next steps

Applied to [x10-anchor-506.md](x10-anchor-506.md) and its verifier: R-A1
(`L >= 16` in Theorem A), R-A2 (exact anchor means), R-A3 (exact marker-gap
ratio and threshold), R-A4 (exact lag means), R-A5 (Theorem A' consensus
step), R-A6 (locator mask DP and `> 7/20`), R-A7 (exact Hamming sum and
Bernstein coefficient), plus the verifier fixes V1--V3.

Not applied (theorem-level, recorded here as exact repairs):

* **R-A10.** Replace `N_q = 3L(u+2)` by `4L(u+2)` (Section 2.2 item 1). The
  `N*` comparison still holds (Section 2.3).
* **R-A11.** Prove a sharper located probability (exact `0.770221...`, or at
  least enough for the binomial tail) instead of the `1/2` bound, or raise
  `N_q` accordingly (Section 2.2 item 3).
* **R-A12.** Sharpen the non-anchor mean union of Lemma 3.3 (per-distance
  counts instead of the `16`-window overcount) so that the anchor union closes
  for `16 <= L < 400`, or restrict Theorem A to `L >= 400`. At `L = 400` all
  recorded constants already close with `N_q = 4L(u+2)`.

Recommended next packet: (a) a re-audit after R-A10--R-A12; (b) settle
`U ∩ H_SING16` (witness or emptiness); (c) the `A`-rich `SING` constellation
statistic, where Lemma 4.4's exact ratio is the quantitative obstacle.

## 8. Ledger

- **Question.** Independently audit `x10-anchor-506.md` (gap-map O4/O5, the
  `SING` part of `U \ E_16`): is `SING ∩ H^(16)` nonempty, is `ANCHOR`
  `(P-complete)` there and `(P-sound)` on `H^(16)` with `N_q <= 6 x 10^8 N*`,
  `O(nL)` and error `2^-u`, and are Theorem B's exact A-rich obstructions and
  marker-gap ratios correct and no broader than proved?
- **Result.** `SING ∩ H^(16)` is nonempty exactly for `2 <= L <= 3^16+16`
  (proved here). Theorem A **fails as stated** for `2 <= L <= 15` (the chain
  check cannot pass) and its `2^-u` constant is not established at
  `N_q = 3L(u+2)` for `u = 3,4` (four-letter union) or at `L = 16` (anchor
  union, located tail); it is repairable on the gap-map slice `L >= 400` with
  `N_q = 4L(u+2)` and a located-tail Chernoff. Theorem A' passes with the
  consensus repair. `N_q <= 6 x 10^8 N*` passes. Worst-case `O(nL)` needs the
  hash-lookup repair. Theorem B's conclusions survive but its exact values
  were truncations and its locator DP was wrong; the corrected failure is
  `0.354368068...`, still `> 0.35`. The marker-gap ratio is
  `3249L/(L+59)^2` (threshold `L <= 3129`), not `3249/L`. No contradiction
  with merged notes.
- **Epistemic class.** Independent audit note: counting argument proved here;
  exact finite re-computations verified finite (140 checks); no Lean.
- **Assumptions.** Exactly `eps = 1/20`; the packet read model and scope
  lock; the `h = L` slice; the audited imports of the note's Section 1.
- **Evidence.** `verify_506_x10_anchor_audit.py` (140 checks) and Sections
  1-5 above.
- **Failed approaches.** Trying to make the recorded constants close at
  `L = 16` by a single `N_q` constant: the anchor union needs `n` of order
  `10^3` at `L = 16`, beyond `6 x 10^8 N*` at the proved `N*` lower bound, so
  a sharper mean estimate is needed, not a bigger constant. Also: the
  recorded closed form for the match count and the truncated "exact"
  fractions do not stand up to exact recomputation.
- **Recommended next packet.** Re-audit after R-A10--R-A12; settle
  `U ∩ H_SING16`; constellation statistics for `A`-rich `SING`.
- **Branch and commit.** `research/506-s50-x10anchoraudit-20261213`, based on
  `origin/research/506-s50-x10anchor-20261213` at `bc4144f6` with
  `origin/optimal-noisy` merged in; signed commits on the branch - see
  `git log`.

## 9. Repair record (2026-12-14): R-A8 and R-A10--R-A12 applied

This section is appended after the audit; the verdicts of Section 0 and the
statements of Sections 2-7 above are **not edited** and remain the record of
the audit as delivered. Branch `research/506-s50-x10anchorfix-20261213`,
based on `origin/research/506-s50-x10anchoraudit-20261213` at `980ed78e`
with `origin/optimal-noisy` merged in. The repaired note is
[x10-anchor-506.md](x10-anchor-506.md); the new exact verifier is
[`verify_506_x10_anchor_fix.py`](verify_506_x10_anchor_fix.py) (82 recorded
checks, exact integers/Fractions only).

* **R-A10 (applied).** `N_q = 4L(u+2)`. The `N*` comparison
  `4(u+2) <= 6(u+ln L)` holds for `u >= 3`, `L >= 2` (at `u = 3` it is
  `ln L >= 1/3`), so `N_q <= 6 x 10^8 N*` by (I-YARD), for `B = L` and, by
  `X5(1)`, for every `B >= L`. Section 2.3's PASS is unchanged.
* **R-A11 (applied, with a correction to the audit's value).** The audit's
  value `0.770221...` for the probability of an uncorrupted anchor window
  (hence a located read) is the value for **`L >= 17`**;
  it was computed from the mask DP over the 31 distinct positions
  `p-15..p+15`, which is the configuration only for `L >= 31`. For
  `17 <= L <= 30` the windows wrap, and the exact inclusion-exclusion gives
  the same value
  `p_loc = 2019089894973348173767/2621440000000000000000 >= 3/4`
  (verified exactly for each `L = 17..31`). For **`L = 16`** the 16 windows
  are the whole read, and the located probability is only
  `(19/20)^16 = 0.440126... < 1/2` as a lower bound; for `S = A^15 C` it is
  exactly `p16 = (19/20)^16 + 15(19/20)^14/3600 = 0.442158... < 1/2`, so
  `ANCHOR` abstains with probability `> 2^-u` at `L = 16` and is **not**
  `(P-complete)` there. The binomial tail is now
  `P[Bin(n,p_loc) < n/2] <= exp(-n D(1/2||p_loc)) <= exp(-n/7)`, which at
  `N_q = 4L(u+2)` is `<= 2^{-(u+3)}` for `L >= 17`, `u >= 3`.
* **R-A12 (applied).** Lemma 3.2 now counts the 16 anchor windows
  per-distance instead of 16 at every distance, and sums the `c`-free
  windows exactly: the non-anchor mean is
  `p0 = A_1 + 1/20 = 4895006685782884121/81920000000000000000 = 0.059753...`
  (`A_2 + 1/400 = 0.019839...` for `m = 2`, smaller for `m >= 3`), not
  `0.175750...`. With `D(1/4||p0) >= 9/50` the anchor union closes for
  `L >= 17` at the original `n/4` threshold (at `L = 16`, `n = 320`, it is
  also below budget). The audit's Section 2.2 item 2 FAIL at `L = 16` is
  therefore repaired for the anchor union itself, but `L = 16` still
  **FAILS** in the located step (R-A11), so `16 <= L < 400` is not left
  open: `17 <= L < 400` is now established and `L = 16` is refuted.
* **R-A8 (applied).** Step 4 binary-searches the 16 sorted anchor values, so
  the work is deterministic worst-case `O(nL)` (no hash table).

**Repaired Theorem A (as now proved).** At the slice `B = L`, `N_q = 4L(u+2)`
(`u >= 3`), `c_q = 6 x 10^8`, `ANCHOR` is `(P-complete)` on `H_SING16` for
every `L >= 17` with error at most
`2^{-(u+1)}` (multiplicity) `+ 2^{-(u+2)}` (anchor set)
`+ 2^{-(u+3)}` (located tail) `+ 2^{-(u+3)}` (consensus) `= 2^-u`, and
worst-case `O(nL)` word-RAM. For `2 <= L <= 15` the chain check cannot pass;
`L = 16` is not `(P-complete)`. The independent re-audit of this repaired
statement is still open: this record is the repair, not its audit.
