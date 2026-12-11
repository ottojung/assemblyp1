# Near-periodic B = L final: read-based period selection, repaired Theorem B, and exact coverage (#506)

Status: **research note, independently audited** in
`near-periodic-final-audit-506.md`: Theorem F passes with repairs (the `s_0`
tolerance sentence is reversed; the proved tolerance `M/4` suffices);
Limitation L1 passes and has an in-range `L = 2000` analogue; Theorem B given
`h*` passes with repairs, but the alignment-fraction bias inequality fails as
written (`7/16` is not below `(7/15)/2`) and is repaired in the audit with
`K_* = ceil(hs)`; Theorem C passes with repairs; (P-complete) fails as a
Definition-P statement (it holds only for `s <= 16L - 3`); (P-sound) outside
the home class is open; end-to-end `O(nL)` passes with repairs on exactly the
restricted home class. Earlier status: **research note, session 49,
2026-12-11**, branch
`research/506-s49-bldecode7-20261211`, base `origin/optimal-noisy` at
`e5df7d2e`. Prepared by SubQ Savant 1.4 Free (managed agent identity,
Subquadratic). No Lean, no merge, no manuscript or slide change. This note
finishes the near-periodic `B = L` packet: a read-based period-selection
front end in worst-case `O(nL)` word-RAM work with explicit constants
(Task 1, split verdict: an `O(nL)` multiple-finder is proved; the pure
`D`-route cannot guarantee the admissibility the folding step needs, with
an explicit counterexample, so full-class admissible selection stays
`O(nL log L)` known / `O(nL)` open); a clean end-to-end Theorem B with
every repair from
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md)
applied (Task 2); and a self-check complete on its home class with the
soundness position stated exactly in the sense of Definition P
(Task 3, soundness outside the home class unproved and not claimed).

Controlling plan: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(owner directive 2026-12-08, exactly `eps = 1/20` symmetric
substitution). Scope lock followed: primitive circular singleton
own-length `L`-spectrum fibre truths of unknown length `h >= L >= 2`,
branching allowed, `n` iid uniform-start oriented reads of common length
`L`, estimator gets neither `h` nor `B`. This note is the `B = L` branch
(`h = L`); no length selector is supplied or claimed.

Accepted notes read and used:
[near-periodic-full-read-506.md](near-periodic-full-read-506.md) and its
audit [near-periodic-full-read-audit-506.md](near-periodic-full-read-audit-506.md);
[near-periodic-repair-506.md](near-periodic-repair-506.md) and its audit
[near-periodic-repair-audit-506.md](near-periodic-repair-audit-506.md);
[full-read-nstar-sharp-506.md](full-read-nstar-sharp-506.md) (sharp scale
`N*(L,L) = Theta(L(t + ln L))`, lower constant `10^-8`);
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
(Definition P); [composition3-promise-506.md](composition3-promise-506.md)
(promise composition, `VERIFY_u`, full-home-class condition).

Companion bounded verifier:
[`verify_506_near_periodic_final.py`](verify_506_near_periodic_final.py)
(standard library only; exact `Fraction`/integer arithmetic except where a
line is labelled numeric). Recorded output is in section 6.

Labels: **proved** (written argument), **verified finite** (exact bounded
computation, evidence only), **numeric** (floating point, evidence only),
**imported** (proved in an accepted note), **open** (no proof),
**conjecture** (labelled, one-way).

## 0. Result

Throughout `eps = 1/20`, `K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`,
`M_ch = K^-1` with `M_ch(a,a) = 59/56`, `M_ch(a,b) = -1/56`,
`t = log_2(1/delta)` (so `0 < delta <= 1/8` gives `t >= 3`),
`s = t + ln L`, and `S` is a primitive circular DNA word of length
`h = L`. Indices are in `Z_L`; `D_g = #{x : S_x != S_{x+g}}`;
`M_h = L / h` for `h | L`.

**Near-periodic class (this note).** There are `p | L` with `2p <= L`, a
word `W in Sigma^p` of minimal period `p`, and a defect set
`E subset Z_L` with `r = |E| <= L / (4p) = M / 4` (`M = L / p`), such that
`S_x = W_{x mod p}` for every `x notin E`; defect positions carry an
arbitrary letter different from `W_{x mod p}`. Primitivity and `p < L`
force `r >= 1`.

Put `H_max = sqrt(L / ln L)` (folding range; `p <= H_max` iff
`M >= sqrt(L ln L)`), and `C = 350`, `C_0 = 7000`, `c_1 = 1`,
`C_fold = 16`, `n = ceil(C L s)`.

- **Theorem F (read-based front end, proved, section 2).**
  Let `L >= 2000`. From the noisy reads alone, with `m = ceil(C_0 s)`
  disjoint reads per divisor, estimate `D_h` for every divisor
  `h | L` with `h < L`, `h <= H_max` by the single-lag inverse-channel
  statistic (one `O(L)` pass per read), and put
  `h* = argmin_h Dhat_h` (ties: smallest `h`). The divisor list
  (trial division to `sqrt(L)`) plus all estimates cost worst-case
  `O(nL)` word-RAM work. If `S` is near-periodic with `p <= H_max`,
  then with probability `>= 1 - delta/3` every estimate is within
  `s_0 = sqrt(L ln L)/4 <= M/4` of the truth and `h*` is a multiple of
  `p` with `D_{h*} <= 2r`. The tolerance `s_0` is a uniform lower bound
  on `M/4`; no knowledge of `p`, `r` or `M` is used.
- **Limitation L1 (proved; finite counterexample, section 2.5).**
  The `D`-only route cannot guarantee the admissibility
  `r_{h*} <= M_{h*}/4` the folding step needs. Explicit instance:
  `L = 200`, `p = 1`, `W = 0`, `24` defects at
  `{0, 5, ..., 115}` (so `r = 24 <= 50 = M/4`): `D_5 = 2` is the unique
  minimum over divisors `<= H_max`, yet the folded defect count is
  `r_5 = 16 > 10 = M_5/4`. Hence minimal-`D` selection can return an
  inadmissible multiple. Any rule that promotes the `O(nL)` front end to
  an admissible multiple needs per-candidate folding validation
  (alignment per candidate), whose known rigorous cost is
  `O(nL log L)` by all-lag convolution (or `O(nL tau(L))` direct);
  `O(nL)` for that validation is **open**. No general lower bound is
  claimed; the convolution obstruction stays a labelled conjecture.
- **Theorem B (folding given `h*`, proved with all audit repairs,
  section 3).** Let `L >= 2000`, `h | L`, `h <= H_max`,
  `r_h <= M_h/4`, and `s <= 16L - 3` (covers every
  `delta >= 2^{-32000}` at `L = 2000`). With
  `N_fold = ceil(16 L s)` disjoint reads, `K = ceil(s)` seed reads
  (`c_1 = 1`), the algorithm of section 3.1 (seed templates, medoid by
  the metric triangle-inequality proof, explicit normalisation to the
  minimal period of the reference, alignment of all reads by cyclic
  convolution, per-bin majority, per-letter thresholded test) runs in
  `O(N_fold L)` word-RAM work and, with probability `>= 1 - 2delta/3`
  (four `delta/6` budgets: reference, alignment fraction, majority,
  per-letter), returns `V` up to rotation and the exact defect
  residue/letter multiplicities `(c, a, r_{c,a})`. The seed block and the
  consensus block are disjoint. The convolution subroutine (exact cyclic
  convolution in `O(h log h)` word operations) is **imported** from the
  accepted notes.
- **Theorem C (`[S]` output and self-check, proved complete on the home
  class, section 4).** With `h*` from Theorem F and folding from
  Theorem B, if the rounded total is `1` at residue `c_0` with letter
  `a`, output the rotation class of Lemma 3.5; otherwise decline
  (output a fixed word, no certificate). Full decline conditions:
  empty divisor set, normalisation failure, reference minimal-period
  mismatch, any bin top frequency `< 3/4`, any class defect cap
  `> M_{h*}/4`, rounded total `!= 1`. On the home class
  `H_q = {near-periodic S with p | L, 2p <= L, p <= H_max, r <= M/4,
  L >= 2000, whose selected representation has total defect count 1}`
  (which contains every `r <= 1` truth), with
  `N_q(B,L,u) = C L (u + ln L)` (`u = t`) and
  `c_q = 3.5 x 10^10` from the imported sharp lower bound
  `N* >= 10^-8 L(u + ln L)`, the branch returns a rotation of `S`
  with probability `>= 1 - 2^{-u}`. End-to-end work from reads is
  worst-case `O(nL)` on `H_q`. **Soundness outside `H_q` in the sense
  of Definition P is not proved** (section 4.3); no `(P-sound)` clause
  with an explicit `C_0` is claimed. The branch may be composed only
  where the composition theorem's full-home-class hypothesis is met;
  with today's branches it is not (see
  [composition3-promise-506.md](composition3-promise-506.md) Remark 3.3'').
- **Section 4.2 defect anchoring** of the repair note is withdrawn as a
  proved stage: the `O(r^2)`-per-read count was `O(r^3)` by its own
  numbers, the defect profile was assumed known, and single-read defect
  markers are not observable at 5% noise. It is restated as heuristic /
  conditional only. For total defect count `>= 2` the quotient step is
  the remainder (`O(nL log L)` by exact convolution, `O(nL)` open).

## 1. Setting, notation, and Definition P

The read law: `Y_x = S_{x+R}` for uniform latent `R in Z_L`, then each
coordinate independently through `K`;
`q_S(y) = (1/L) sum_r prod_i K(S_{i+r}, y_i)`. At `h = L` every read is a
full noisy rotation of the whole circular truth. A word is *primitive*
if it is not a power of a shorter word; outputs are rotation classes.

For two independent noisy copies of clean letters `u, v`,
`Pr[Y = Y'] = mu = 271/300` if `u = v` and `p_ne = 29/900` otherwise, so
`E[1[Y_x != Y'_{x+g}]] = p_0 + (196/225) 1[S_x != S_{x+g}]` with
`p_0 = 29/300`. The inverse-channel constants are
`alpha = 59/56`, `beta = -1/56`.

**Definition P (promise-certified branch, restated from
[middle-band-certified-audit-506.md](middle-band-certified-audit-506.md)
section 4.1).** A branch `q = (H_q, N_q, out_q)` with `out_q` in
worst-case `O(nL)` word-RAM work is promise-certified with constants
`C_0 >= 1`, `c_q` if **(P-complete)** for every `S in H_q`, `B >= |S|`,
integer `u >= 3` and `n >= N_q(B,L,u) <= c_q N*(B,L,2^{-u})`,
`out_q` returns a verified certificate for a rotation of `S` with
probability `>= 1 - 2^{-u}`; and **(P-sound)** for every `L >= 2`,
`B >= L`, `S in C_506` with `|S| <= B`, integer `u >= 3` and
`n >= C_0 N*(B,L,2^{-u})`,
`Pr[out_q` returns a verified `(g,C)` with `g` not a rotation of
`S] <= 2^{-u}`.

## 2. Read-based period selection in O(nL)

Fix `L >= 2000`, `H_max = sqrt(L/ln L)`, and let
`Hdiv = {h : h | L, h < L, h <= H_max}` with `D' = |Hdiv| <= 2 sqrt(L)`
(the divisor bound `tau(L) <= 2 sqrt(L)` is elementary: divisors pair
as `d, L/d`). Enumerating all divisors by trial division to `sqrt(L)`
costs `O(sqrt(L)) <= O(nL)` for `n >= 1`; factoring needs no precomputed
primes. If `Hdiv` is empty or `n < ceil(C L s)`, decline immediately
(`O(1)` work, no certificate).

### 2.1 Exact-word facts used (proved; audit PASS)

**Lemma 2.1 (proved).** In the class, for every `g in Z_L`,
`D_g <= 2r` iff `p | g`; hence `{g : D_g <= 2r} = p Z_L`,
`p = min{g > 0 : D_g <= 2r}`, and `D_g <= 2r` for `p | g` while
`D_g >= 3M/2` for `p not | g`. No `H_max` hypothesis is needed.
*Proof.* As in the repair audit section 2.1: off `E union (E-g)` both
terms equal `W`; the corrected counting gives
`D_g >= M d_W(g mod p) - 2r` with `d_W(s) >= 2` for `s != 0` by the
cycle-parity argument. With `r <= M/4`, `2M - 2r >= 3M/2 > 2r`. ∎

Consequence: every multiple of `p` has `D <= 2r <= M/2`, every
non-multiple has `D >= 3M/2`; the gap is at least `M`.

**Lemma 2.4-shape (proved).** If `h*` minimises the *true* `D_h` over
`Hdiv`, then `p | h*` whenever `p in Hdiv` (i.e. `p <= H_max`), because
`p` attains `<= M/2` while non-multiples are `>= 3M/2`.
*Proof.* Direct from Lemma 2.1. ∎

The verifier checks Lemma 2.1 exhaustively on exact words and the
`L = 2000` representation collision (`r_2 = 249`, `r_8 = 1`) of the
repair note.

### 2.2 Single-lag inverse-channel estimator (proved)

For fixed `h`, put for one read `Y`
`Z_h(Y) = sum_{x} sum_{a != b} M_ch(a,Y_x) M_ch(b,Y_{x+h})`
(indices mod `L`). Conditional on the rotation `R`,
`E[Z_h | R] = sum_{a != b} Q_h(a,b) = D_h` for every `R`, because
`E[M_ch(a,Y_x) | R] = 1[S_{x+R} = a]` and the `x`-sum is rotation
invariant. Hence `E[Z_h] = D_h` unconditionally; rotation contributes no
bias. Each summand lies in `[alpha beta, alpha^2]`; with 12 pairs,
`f_{x} = sum_{a != b}(...) in [-0.226, 13.322]`, range `w <= 13.55`,
second moment `<= 178`.

Fix `R`. The noise variables are independent across coordinates.
`f_x` uses coordinates `{x, x+h}`; the conflict graph on `Z_L`
(`x ~ x +- h`) is a disjoint union of `h` cycles of length `M_h`,
3-colourable (greedy cycle colouring, `O(L)` preprocessing per `h`;
total `O(D' L) <= O(L^{3/2}) <= O(nL)` since `nL >= C L^2 s`).
Within one colour class the pairs `{x,x+h}` are disjoint, so the
`f_x` there are independent bounded variables. Each class holds at most
`mL/2` terms (greedy 3-colouring balances each `h`-cycle and
`h <= H_max <= L/6` for `L >= 2000`). Splitting the deviation
`mM/4` over 3 classes and applying Bernstein per class (variance
`<= 178` per term, range `<= 13.55`) gives, for the average
`Dhat_h` over `m` disjoint reads,
`Pr[|Dhat_h - D_h| >= M/4] <= 6 exp(-m M^2/(288(89L + 0.4M)))`.
Since `M >= M_min = sqrt(L ln L)` in range and
`M^2/(89L + 0.4M)` is increasing in `M`, with `m = ceil(C_0 s)`,
`C_0 = 7000`, the exponent is at least `C_0 s ln L / 25700`
(using `M <= L/2` in the denominator); a union over the
`D' <= 2 sqrt(L)` divisors and 3 colours is at most `delta/3`.
The numeric margin is checked on the `L >= 2000` grid in section 6.
Disjoint read blocks per divisor make the `Dhat_h` independent across
`h`; total selection reads `n_sel = D' m <= 314 L s` for `L >= 2000`
(because `D' m <= 2 sqrt(L) C_0 s <= 314 L s` iff
`sqrt(L) >= 2C_0/314 = 44.6`), and total selection work
`sum_h O(mL) = O(n_sel L) <= O(nL)`.

**Tolerance repair (proved).** The algorithm does not know `M`. It uses
the uniform tolerance `s_0 = sqrt(L ln L)/4 <= M/4` (since
`M >= sqrt(L ln L)` when `p <= H_max`). If every `|Dhat_h - D_h| < s_0`
(which follows from the `M/4` bound), then with true gap `M` between
multiples (`<= M/2`) and non-multiples (`>= 3M/2`), the ordering is
preserved: every multiple's estimate is `< 3M/4 <= ` every
non-multiple's estimate minus `M/2`. Hence `argmin_h Dhat_h` is a
multiple of `p`. Failure probability `<= delta/3`.

**Theorem F (proved).** With `C_0 = 7000` and the `O(nL)` work above,
`h* = argmin_{h in Hdiv} Dhat_h` (ties: smallest `h`) satisfies
`p | h*` and `D_{h*} <= 2r` with probability `>= 1 - delta/3` whenever
`S` is near-periodic with `p <= H_max`. The procedure uses only the
reads, `L`, `delta`; no `p`, `r`, `M`, `h` or `B`.

### 2.3 Work accounting (proved)

Divisor enumeration `O(sqrt(L))`; colourings `O(D'L) <= O(L^{3/2})`;
estimates `O(n_sel L)`; argmin `O(D')`. Since `n >= C L s >= 350 L s`
on the non-decline path and `L >= 2000`, each term is `O(nL)` with an
absolute constant. On the decline path (`Hdiv` empty or `n` short) work
is `O(1)`. Hence worst-case `O(nL)` for every `n >= 1`.

### 2.4 What the front end does not do

Theorem F returns *a* multiple of `p`, not `p`, and not an admissible
one. The repair note's Lemma 2.4 (minimal folded-defect selection) is an
exact-word statement; its read version with folding validation per
candidate is not executed here.

### 2.5 Limitation L1: D-only selection can be inadmissible (proved;
finite counterexample)

**Counterexample (verified finite).** `L = 200`, `p = 1`, `W = 0`,
defects at `{0,5,...,115}` (`r = 24 <= 50 = M/4`). Then `D_5 = 2` is the
unique minimum over divisors `<= H_max = 6.14`, yet the folded defect
count is `r_5 = 16 > 10 = M_5/4` (the residue class `0 mod 5` has 24
defects in 40 positions; its majority flips). The verifier reproduces
`D_5 = 2`, `r_5 = 16` exactly. Hence no `D`-only rule (argmin or
candidate filter: `D_5 = 2 <= M_5/2 = 20` passes) can guarantee
`r_{h*} <= M_{h*}/4`. The `O(nL)` front end above therefore does not by
itself supply the folding hypothesis for general `r`; the known
rigorous completion is all-lag convolution plus per-candidate folding
validation in `O(nL log L)` (or `O(nL tau(L))` direct). `O(nL)` for
admissible-multiple selection is **open**. No general time lower bound
is claimed.

For the home class of Theorem C this limitation is moot: if the
selected total is `1`, then `r_{h*} = 1 <= M_{h*}/4` automatically
because `M_{h*} = L/h* >= L/H_max = sqrt(L ln L) >= 123 > 4` at
`L >= 2000`. Admissibility is then free, and the end-to-end `O(nL)`
decoder below is complete.

## 3. Folding given h* (Theorem B rewritten with all audit repairs)

Fix `h | L` with `h <= H_max` (so `M_h >= sqrt(L ln L) >= 123` and
`h log h <= L`), and suppose `S` is `h`-periodic off `r_h <= M_h/4`
positions. Write `V` for the folded majority word and `r_{c,a}` for
defects of letter `a` in residue `c`. Use a disjoint seed block of
`K = ceil(c_1 s)` reads (`c_1 = 1`) and a consensus block of
`N_fold = ceil(16 L s)` reads.

### 3.1 Algorithm (with explicit normalisation)

1. **Seed templates.** Fold each of the `K` seed reads mod `h`
   (`O(KL)`) and take per-bin majorities `T^{(k)}`.
2. **Reference (medoid over seed templates).** For each pair compute
   the best-shift match by cyclic convolution of the four indicator
   sequences (`O(h log h)` per pair, imported subroutine). Let `T_1`
   be the medoid maximising total best-shift matches.
   **Normalisation (explicit, repairs audit section 3.5):** let `q`
   be the minimal period of `T_1`; if `q < h`, replace `h := q` and
   re-fold (since `q | h` and agreement off `<= r_h` positions gives
   `r_q <= r_h <= M_h/4 <= M_q/4`, every bound below improves except
   the per-letter exponent, which still closes as shown). Henceforth
   the reference has minimal period exactly `h`.
3. **Align and aggregate.** Align each consensus read to `T_1` by
   maximising `score_j(s)` over `s in Z_h` (convolution,
   `O(h log h)` per read) and aggregate aligned counts `C[c][a]`.
4. **Output.** `V_c = argmax_a C[c][a]`; per-letter rounded estimates
   `rhat_{c,a} = round(max(0,X_{c,a})/((14/15) N_fold))` with
   `X_{c,a} = C[c][a] - N_fold M_h K(V_c,a)`. If the checks of
   section 4 pass and the total is `1`, output `[S]` by Lemma 3.5;
   otherwise output only the representation (decline).

Work: `O(KL + K^2 h log h + N_fold h log h) = O(nL)` because
`h log h <= L` and `K^2 <= N_fold` is exactly
`s <= 16L - 3` up to the `ceil` constant absorbed by `O(.)`
(`(s+1)^2 <= 16 L s` for `s + 3 <= 16L`).

### 3.2 Lemmas (all audit repairs applied)

**Lemma 3.1 (single-read bin majority; repairs audit B1: factor 3,
range `M >= 27`).** For one folded read and bin `c`, with
`r_c <= M_h/4`, `E Z >= (7/15) M_h`, `Var Z <= (43/450) M_h < M_h/2`
for fixed competing letter (`Z = #V_c - #a`; per-position mean
`14/15` clean, `-14/15` at `a`-defects, `0` else). Bernstein gives
failure `<= exp(-(49/295) M_h)` per letter; union over 3 letters:
`<= 3 exp(-(49/295) M_h) <= exp(-M_h/8)` for `M_h >= 27`
(`49/295 - 1/8 = 97/2360`, `ln 3/(97/2360) <= 26.7`). Over `h` bins:
`<= 3h exp(-(49/295) M_h) <= 10^-5` in range (numeric grid section 6).
*Monotonicity note:* along `h = sqrt(L/ln L)` the bound decreases for
`L >= 2000` since the exponential dominates; one-line derivative, not
just a grid.

**Lemma 3.2 (alignment to an exact template; imported, audit B2).**
If `T = V` exactly (some rotation) with minimal period `h`, then for
shift `s != 0` with `d_V(s) >= 2`,
`E[score(0) - score(s)] >= (14/15) M_h d_V(s) - 2 r_h`, variance
`<= M_h d_V(s)`; worst case `d = 2` gives Bernstein exponent
`1681/4420 > 0` (exact). Union over `h - 1` shifts:
`rho <= h exp(-(1681/4420) M_h)`. The `d_V(s) >= 2` clause uses the
normalisation of section 3.1 (audit repair).

**Lemma 3.3 (reference is exact; repairs audit B4/B5: metric proof,
`c_1 = 1`, disjoint seeds).** Each seed template is exact with
probability `>= 1 - eta`, `eta <= 10^-5`. Let
`d(X,Y) = h - mm(X,Y)` be the min-shift Hamming distance (a metric on
rotation classes). Exact templates form the zero class; a bad template
`B_j` has `d_j >= 1`. Minimising total `mm` is minimising total `d`:
exact-template total `= sum_{bad i} d_i`, while for `B_j` the total is
`>= qK d_j + sum_i (d_i - d_j) = sum_i d_i + (2q-1) K d_j`
by `d(B_i,B_j) >= d_i - d_j` (triangle inequality through the exact
class). Hence every medoid maximiser is exact whenever the exact
fraction `q > 1/2`. The printed common-`m` comparison is replaced by
this metric argument. Chernoff:
`Pr[q <= 1/2] <= exp(-K D(1/2 || eta))` with
`D(1/2 || eta) >= 5.06` nats at `eta = 10^-5`; with `K = ceil(s)` and
`c_1 = 1`, `5.06 s >= t ln 2 + ln 6` for all `t >= 3`, `L >= 2000`, so
`c_1 = 1` suffices and the reference is exact with probability
`>= 1 - delta/6`. Seeds and consensus reads are disjoint blocks, so no
reuse bias. ∎

**Alignment-fraction event (repairs audit B3/B4: no union over reads).**
Conditional on an exact reference, each consensus read misaligns with
probability at most `rho <= h exp(-(1681/4420) M_h)`. Let
`N = N_fold`. The number of misaligned reads is `Bin(N, rho)`. Each
such read moves any `X_{c,a}` by at most `M_h` and any bin gap by at
most `2 M_h`. Allowing up to `K_* = 7 h s` bad reads (far above the
mean `N rho`, since `M_h rho <= L exp(-0.38 M_h) <= 10^-17`),
`(e N rho / K_*)^{K_*} <= (10^-16)^{7hs} <= delta/6` uniformly for
`u >= 3` (exponent `7hs ln(1/c_0) >= 250hs >= u ln 2 + ln 6`, since
`L exp(-0.38 M_h) <= 10^-17` for `L >= 2000` in range, decreasing in
`L`; checked in section 6). On this good event the bias `K_* M_h` is below half the
one-defect signal `(7/15) N` because `K_* M_h / N = 7hsM_h/(16Ls) <=
7/16 < 7/15 x (1/2)` up to the explicit halves below. This event is
budgeted at `delta/6` and added to the split (audit repair).

**Lemma 3.4 (majority and per-letter test; repairs audit B3: threshold,
per-letter, alignment fraction, re-budget, conditioning).**
Conditional on exact reference and the alignment-fraction event, with
`N = N_fold`: (a) per-bin majority over `N` aligned reads has exponent
`(49/295) N M_h` (same Bernstein as Lemma 3.1 over `N M_h`
observations); union over `h` bins `<= delta/6`. (b) Each `X_{c,a}`
has mean `(14/15) N r_{c,a}` (clean `0`, `a`-defect `14/15`,
other-letter `0`), summands in `[-1, 1]`, variance `<= N M_h`;
Bernstein at `s = (7/15) N` gives exponent
`>=(49/485) N/M_h = (49/485) 16 h s >= 1.616 h s`, exceeding
`t ln 2 + ln(18 h^2)` (correct union constant `18h^2 = 2 x 9h^2`
for `3h` pairs with factor 2; the repair note's `3h^2 + ln 2` understated
by `ln 3`, margin absorbs it). On the complement, deviation is below
half the one-defect signal, so rounding returns every `r_{c,a}`
exactly, including bins with two defect letters of equal multiplicity.
Part (b) is stated on the intersection with the majority event (order
made explicit). Total for Lemma 3.4: `delta/6 + delta/6 = delta/3`
within the folding block; with reference `delta/6` and alignment
`delta/6` the folding block is `<= 2delta/3`. ∎

**Theorem B (proved).** Under `L >= 2000`, `h | L`,
`h <= sqrt(L/ln L)`, `r_h <= M_h/4`, `s <= 16L - 3`, with
`N_fold = ceil(16 L s)` consensus reads plus `K = ceil(s)` disjoint
seed reads, the algorithm of section 3.1 is `O(nL)` and returns `V` up
to rotation with the exact `(c,a,r_{c,a})` with probability
`>= 1 - 2delta/3` (given `h`). With `h = p` the word is `W`; with
`h = h*` (the pipeline's multiple) it is the `h*`-representation
`V` — the repair audit's scope correction: the `W`-up-to-rotation
conclusion holds for `h = p`, the `(V, r_{c,a})` conclusion for any
admissible `h`. ∎

## 4. Self-check, Theorem C, and promise-soundness

### 4.1 The branch out_q (complete specification)

`out_q(reads, L, delta)`: if `L < 2000` or `n < ceil(C L s)` decline.
Else take the first `n_sel = D' ceil(C_0 s)` reads for Theorem F
(`C_0 = 7000`) to get `h*`; take the next `ceil(s)` reads as seeds and
the next `ceil(16 L s)` as consensus for Theorem B at `h*`
(all blocks disjoint; extra reads ignored). Apply normalisation.
Decline (fixed word, no certificate) unless **all** hold: `h*`
defined; `V` has minimal period exactly `h*`; every bin top frequency
`>= 3/4`; every class defect cap `<= M_{h*}/4`; rounded total `== 1`.
If all hold with unique `(c_0, a)`, return the rotation class of
Lemma 3.5 with that certificate; else decline.

### 4.2 Theorem C (proved; covers the counterexample family)

**Lemma 3.5 (proved).** If `S_x = V_{x mod h}` (`h | L`) off one
position `y` with letter `a`, the rotation class `[S]` is determined by
`(V, c_0 = y mod h, a)`: any `y' = c_0 (h)` gives a rotation of `S`
(shift by `y' - y`, a multiple of `h`, fixes the periodic part). ∎

If Lemma 3.4 returns total `1`, the algorithm outputs this class; on
the good event it is a rotation of the true `S`. The `L = 2000`,
`p = 2`, `r = 249` family has `r_8 = 1` and `h* = 8` at the exact-word
level, so Theorem C covers it exactly (given the front-end good event).
More generally `H_q` (selected total `1`) contains every generating
`r <= 1` truth, since then `1 <= r_{h*} <= r <= 1` (lower bound by
primitivity: `r_h = 0` for `h < L` would make `S` imprimitive).

### 4.3 Promise verdicts (exact statement; soundness not claimed)

- **(P-complete) on `H_q`: proved** (within the stated `L, u` range).
  For `S in H_q`, `B >= |S| = L`, `u >= 3` with `s = u + ln L <= 16L`
  (`c_1 = 1` range; every practical `delta`, extreme range excepted),
  `n >= N_q = C L(u + ln L) <= c_q N*(B,L,2^{-u})` with
  `c_q = C/10^-8 = 3.5 x 10^10` (imported sharp lower bound at `B = L`
  plus monotonicity in `B`), `out_q` returns a verified rotation of
  `S` with probability `>= 1 - 2^{-u}` (`delta/3` selection +
  `2delta/3` folding). Decline checks (minimal period, `3/4`
  frequency, defect caps) all pass on the good event: `V` has minimal
  period `h*` by normalisation; top frequencies concentrate above
  `3/4` since `r_c <= 1 << M_h`; caps hold since `1 <= M_h/4`.
- **(P-sound) over all `C_506`: not proved (open).** The argument that a
  rounded total of `1` means a true one-defect profile is valid only
  inside the near-periodic class with exact reference and correct
  alignment. Definition P quantifies over all `S in C_506`
  (`|S| > L` length-`L` windows, non-near-periodic length-`L` truths,
  `p > H_max` or `r > M/4`), where the reference need not be exact,
  alignment need not correspond to true residues, and `out_q`'s checks
  are necessary but not proved sufficient. No explicit `C_0` is given;
  no bound `Pr[wrong verified cert] <= 2^{-u}` outside `H_q` is proved.
  No counterexample `(S, B, n, u)` with a wrong verified certificate is
  exhibited here either (the audit's `h = 1` candidate was tested and
  fails: per-letter excess estimates true folded counts, so totals
  exceed `1` and decline). **Unproved, not refuted.**
- **Other stages as branches: fail.** Folding-only (no `[S]`
  certificate without total `1`), quotient/defect-anchor
  (conditional, partial data), selection-only (exact-word rule, no read
  algorithm with certificate): none is a Definition P branch. Hence
  this note establishes **one conditional promise branch complete on
  `H_q` with soundness open**, not a promise-certified branch.

## 5. Exact class covered and remainder

| Stage | Class | Work | Output |
|---|---|---|---|
| selection (Thm F) | `p | L`, `2p <= L`, `r <= M/4`, `p <= H_max`, `L >= 2000` | `O(nL)` front end, `>= 1-delta/3` | `h* in pZ_L`, `h* <= H_max`, `D_{h*} <= 2r` (admissibility **not** guaranteed) |
| folding (Thm B) | same and `r_{h*} <= M_{h*}/4`, `s <= 16L-3` | `O(nL)` given `h*` | `V` up to rotation, exact `(c,a,r_{c,a})` |
| `[S]` (Thm C) | same and selected total `1` | `O(nL)` end to end | `[S]`; else decline |
| quotient `>= 2` | — | `O(nL log L)` known | remainder |

Divisibilities needed: `p | L`, `h | L`, `2p <= L`; folding adds
`h <= H_max`. The `L = 200` counterexample of section 2.5 shows the
`D`-only front end can leave the folding row; the total-`1` gate keeps
Theorem C inside it.

**Remainder (all open unless labelled).**
1. Quotient for selected total `>= 2`: `O(nL log L)` by exact
   convolution (**imported** upper bound), `O(nL)` **open**.
2. Admissible-multiple selection for general `r`: `O(nL)` **open**
   (section 2.5); per-candidate folding validation is the missing
   analysis, not just the work bound.
3. `p > H_max`: no exact seed reference (union bound vacuous; per-bin
   failure constant-order when `r_c ~= M/4`); defect anchoring is
   heuristic only (section 4.2 of the repair note withdrawn as proved).
4. `p not | L`, `r > M/4`, `L < 2000` (each fixed `L` has the
   astronomical-constant unrestricted decoder; `L <= 9` closed
   elsewhere, **imported**), extreme-confidence range
   `s > 16L - 3`, `tau(L)` vs `log L` divisor bookkeeping (here handled
   by `D' <= 2 sqrt(L)`, not `O(log L)`).
5. Convolution obstruction: labelled **conjecture**, one-way only.
6. `(P-sound)` for the branch: **open** (section 4.3).

## 6. Finite verifier

`python3 docs/research/verify_506_near_periodic_final.py` (standard
library only; exact arithmetic except lines labelled numeric). It
checks: channel constants; subgroup identity on exact words; corrected
folding lemma; `L = 2000` family and its `r = 1` reconstruction;
`r = 1` rotation-class invariance; the section 2.5 `L = 200` D-only
counterexample (`D_5 = 2`, `r_5 = 16 > 10`); divisor bound
`D' <= 2 sqrt(L)`; work bounds `h log h <= L`, `K^2 <= N_fold`, and
`D' C_0 <= (C-16)L`; exact Bernstein exponents
(`49/295 > 1/8`, `1681/4420 > 0`, per-letter `49/485`,
medoid Chernoff `5.06` nats for `c_1 = 1`); numeric union margins on
the `L >= 2000` grid (labelled numeric); min-shift Hamming triangle
inequality on random triples; seed-bound failure above `H_max`.
Recorded output:

```
[ok] channel constants exact: mu=271/300 p0=29/300 p_ne=29/900 lambda^2=196/225 alpha=59/56 beta=-1/56
[ok] subgroup identity {g: D_g<=2r} = pZ_L on exact words (binary L<=12, ternary L<=7; 1182 words)
[ok] corrected folding lemma r_h >= M-r whenever p does not divide h (620 instances)
[ok] L=2000 family: r_2=249, r_4=249, r_8=1, D_2=498, D_8=2; h=8<=sqrt(L/lnL); [S] from (V_8,c0,a)
[ok] r=1 reconstruction: every y in the defect residue gives the same rotation class (640 exact cases)
[ok] L=200 D-only counterexample: p=1 r=24, D_5=2 unique minimum, r_5=16>10=M_5/4 (inadmissible multiple)
[ok] divisor bound Dprime<=2*sqrt(L) and selection work Dprime*C0<=(C-16)*L with C0=7000 C=350 on grid L>=2000
[ok] folding work h*log(h)<=L on h<=sqrt(L/lnL) and K^2<=Nfold with c1=1 on grid (numeric margins)
[ok] Bernstein exponents exact: bin 49/295>1/8 (M>=27 range with factor 3); align 1681/4420>0; per-letter 49/485; medoid 5.06 nats/seed
[ok] union margins hold on L>=2000 grid with C0=7000 (selection), Cfold=16 (folding) (numeric)
[ok] medoid metric: min-shift Hamming triangle inequality on random triples; exact-template class is zero
[ok] above Hmax: L=2000 p=500 M=4 populated, seed bound vacuous; in range max 2.62e-06 (numeric)
OK: all near-periodic final checks passed
```

The computations are evidence for the finite instances only; the
all-parameter statements are the arguments above.

## 7. Limitations

- End-to-end `O(nL)` is proved only on the total-`1` home class
  `H_q` (Theorem C). General-`r` admissible selection and the quotient
  `>= 2` step are the stated remainder; no `O(nL)` decoder for the whole
  near-periodic class is claimed.
- Constants are explicit but crude (`C = 350`, `C_0 = 7000`,
  `c_q = 3.5 x 10^10`); small `L < 2000` and extreme `s > 16L - 3`
  are not covered by the displayed margins.
- The `L = 200` counterexample is a finite instance showing the
  `D`-only route cannot force admissibility; it is not a general time
  lower bound.
- No length selector, no `B > L` statement, no milestone completion,
  no Lean.

## 8. Ledger

- **Question.** For `B = L` at exactly `eps = 1/20` with
  `n = C L(t + ln L)` reads (`C` absolute, explicit): (1) a read-based
  period-selection front end correct with probability `>= 1-delta/3`
  in worst-case `O(nL)` word-RAM work, or a proof this route cannot be
  `O(nL)` with the fastest rigorous version; (2) Theorem B rewritten
  end to end with every repair-audit fix and the exact class covered;
  (3) a self-check complete on its home class with the exact proved
  soundness position under Definition P.
- **Result.** (1) Split: `O(nL)` multiple-finder proved
  (`C_0 = 7000`, tolerance `s_0`, disjoint blocks, 3-colour Bernstein);
  pure-`D` admissible selection disproved as a route (explicit
  `L = 200` inadmissible minimum); fastest rigorous admissible route
  `O(nL log L)` known, `O(nL)` open. (2) Theorem B proved given `h*`
  with metric medoid proof, alignment-fraction event and re-budget,
  disjoint seeds, explicit normalisation, `c_1 = 1`; Theorem C proved
  for selected total `1` including the `L = 2000` family. (3)
  Self-check specified and complete on `H_q` (`c_q = 3.5 x 10^10`);
  `(P-sound)` outside `H_q` explicitly unproved, not claimed.
- **Epistemic class.** Analytical research note with exact finite
  verification. Theorems F, B, C and Lemmas 2.1, 3.1, 3.3, 3.4, 3.5
  proved here with named Bernstein/Chernoff and explicit crude
  constants; Lemma 3.2 and the convolution subroutine imported;
  Theorem 2.2 and the section 2.5 limitation are finite instances;
  finite checks are evidence only.
- **Assumptions.** Exactly `eps = 1/20` symmetric substitution;
  primitive circular truth; `h = B = L`; common read length `L`; `n`
  iid uniform-start oriented reads; word-RAM with `Omega(log n)`-bit
  words; near-periodic with `p | L`, `2p <= L`, `r <= M/4`;
  `L >= 2000`; `p <= sqrt(L/ln L)` for folding; `n` at the stated
  scale with `C = 350`.
- **Evidence.** Proofs in sections 2-4; verifier output in section 6
  (subgroup identity, folding lemma, `L = 2000` family and
  reconstruction, `r = 1` invariance, `L = 200` counterexample,
  divisor/work bounds, exact exponents, numeric union margins, medoid
  metric, seed-bound failure above range).
- **Failed approaches.** In the audited notes: common-`m` medoid
  comparison; unconditional Lemma 3.4 without an alignment event;
  sign-only defect test; group-template counts; `O(r^2)` anchoring
  arithmetic; Theorem B stated without the "given `h`" qualifier. In
  this note: sharing seed/consensus reads (breaks independence,
  replaced by disjoint blocks); a single `O(nL)` admissible-selection
  rule from `D` alone (refuted by section 2.5); union bound over reads
  for alignment at extreme `u` (replaced by the fraction argument).
- **Recommended next packet.** (i) Quotient step for selected total
  `>= 2` in `O(nL)` for `r = 2` under an explicit word-RAM model, or a
  word-RAM lower bound for all-lag correlation; (ii) admissible-multiple
  selection in `O(nL)` with absolute `C` (or proof that per-candidate
  validation forces superlinear work); (iii) `(P-sound)` for a
  completed `out_q` with explicit `C_0`, or a soundness counterexample;
  (iv) `p > H_max` by a non-seed reference method.
- **Branch and commit.** `research/506-s49-bldecode7-20261211`; the commit
  containing this note and the verifier is shown by `git log -1` on the
  branch.
