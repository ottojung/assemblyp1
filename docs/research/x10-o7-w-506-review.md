# X10 O7 W audit: (W), Lemma 2.2.1 and the smoothing lemma stand; Theorem P's containment step and Theorem T's Toeplitz claim fail

Status: **independent audit; FAIL as written, repaired by narrowing
R-O7W-1--R-O7W-7, 2026-12-18.** Session 50, 2026-12-18, branch
`research/506-s50-o7waudit-20261218`, based on
`origin/research/506-s50-o7w-20261218` at `a3e03b26` with
`origin/optimal-noisy` (`be450e71`) merged in. It audits
[x10-o7-w-506.md](x10-o7-w-506.md) (packet verifier
[verify_506_x10_o7_w.py](verify_506_x10_o7_w.py), `156592` exact checks) at
the scale of its own claims. It does not close O7 (O7 stays **OPEN**, E27
keeps its label), proves no general lower bound and claims no milestone
completion. Exactly `epsilon = 1/20`; no Lean.

Controlling scope lock:
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue
#506, milestone 2: exactly `epsilon = 1/20` symmetric substitution;
primitive circular singleton own-length `L`-spectrum fibre truths of unknown
length `h >= L >= 2`; branching allowed; `n` iid uniform-start oriented reads
of common length `L`; the estimator gets neither `h` nor `B`; target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`;
worst-case word-RAM `O(nL)` for `n >= 1` including preprocessing and output).

Open-leaf context: O7 and E27 in [m2-gap-map-506.md](m2-gap-map-506.md); the
box normal form LLT-1, the Hellinger criterion LLT-2, the per-read law LLT-3
and `(H-cov)` LLT-4 in [lemmaw-llt-506.md](lemmaw-llt-506.md)
(R-LLT-1--R-LLT-7, R-J5) and [lemmaw-llt-506-review.md](lemmaw-llt-506-review.md);
the coefficient saddle, `(6.1*)` and Corollary S4 in
[lemmaw-saddle-506.md](lemmaw-saddle-506.md) (R-SAD-1--R-SAD-8) and
[lemmaw-saddle-506-review.md](lemmaw-saddle-506-review.md); `(H-cov)`, M1--M5
in [lemmaw-multi-506.md](lemmaw-multi-506.md) (R-AUD1--R-AUD7) and
[lemmaw-multi-506-review.md](lemmaw-multi-506-review.md); `B_L`, `n_L` in
[lemmaw-near-506.md](lemmaw-near-506.md) Section 1.2 (R-NEAR-1--6) and
[lemmaw-near-506-review.md](lemmaw-near-506-review.md); the band reduction and
the marginal obstruction in [x10-o7-anti-506.md](x10-o7-anti-506.md)
(R-A1--R-A5, R-V1--R-V4) and [x10-o7-anti-506-review.md](x10-o7-anti-506-review.md);
the exact range `[4,464] u [466,600]` and the failure at `465` of
[x10-o7-anti2-506.md](x10-o7-anti2-506.md) (R-O7A2-1--R-O7A2-9) and
[x10-o7-anti3-506.md](x10-o7-anti3-506.md) (R-O7A3-1--R-O7A3-5) with
[x10-o7-anti2-506-review.md](x10-o7-anti2-506-review.md) and
[x10-o7-anti3-506-review.md](x10-o7-anti3-506-review.md); the `L = 465`
refutation of [x10-o7-anti6-506.md](x10-o7-anti6-506.md)
(R-O7A6-1--R-O7A6-6) and [x10-o7-anti6-506-review.md](x10-o7-anti6-506-review.md);
the uniform-in-`L` brackets and Theorem 2 of [x10-o7-anti7-506.md](x10-o7-anti7-506.md)
(R-O7A7-1--R-O7A7-14) and [x10-o7-anti7-506-review.md](x10-o7-anti7-506-review.md);
the sparse structure of [x10-o7-sparse-506.md](x10-o7-sparse-506.md)
(R-O7SP-1--R-O7SP-10) and [x10-o7-sparse-506-review.md](x10-o7-sparse-506-review.md);
the joint support J1--J4 in [x10-o7-joint-506.md](x10-o7-joint-506.md) and
[x10-o7-joint-506-review.md](x10-o7-joint-506-review.md); the fifth-pattern
bounds in [x10-o7-anti5-506.md](x10-o7-anti5-506.md) and
[x10-o7-anti5-506-review.md](x10-o7-anti5-506-review.md); the box reduction in
[x10-o7-anti4-506.md](x10-o7-anti4-506.md). Only the repaired forms are used.

Companion verifier of this audit:
[verify_506_x10_o7_w_audit.py](verify_506_x10_o7_w_audit.py) (standard
library only; integers and `Fraction`s only; no randomness; no floating
point in any decision; no code shared with the packet verifier or any other
506 verifier; `OK (269886 exact checks)` in about 19--25 s, peak RSS about
15 MB; `--long` adds the all-`j` scans and gives `OK (702177 exact checks)`
in about 50 s).

Labels: **proved here**, **imported audited**, **imported standard**,
**verified finite**, **computed exact**, **evidence**, **conjectured**,
**open**.

## 0. Verdicts

AUDIT-STATUS: <<overall **FAIL as written, repaired by narrowing** (R-O7W-1--R-O7W-7; O7 remains OPEN, E27 keeps its label): items 1-3 **PASS with repairs** ((W), Lemma 2.2.1 and Lemma QC stand; R-O7W-1 endpoint certificate, R-O7W-3 evidence attribution, R-O7W-5 integer specialisation); item 4 **FAIL as written** (R-O7W-2: the containment step `s >= |c| - t => [-t,t] subset [c-s,c+s]` is false, exact instance c=10, s=19/2, t=1, so the negative decision at `L >= 73000` is withdrawn and Theorem P is narrowed to `s_w >= b_w + t`); item 5 **FAIL as written** (R-O7W-6: `M_g` is PSD but not circulant-Toeplitz, exact `L = 4` counterexample; the symbol reduction is withdrawn and `(H-cov)` stays the separate open hypothesis); item 6 **PASS with repairs** (O7 OPEN, E27 label, no leaf upgraded, no milestone claim, exactly epsilon = 1/20; the pair window is `L >= 601` after R-O7W-2); item 7 **PASS** (packet verifier reruns OK (156592 exact checks) in 1.8 s at 14 MB, substantive; 12 of 14 mutations killed, `721 -> 720` and `L0 73000 -> 72999` survive; no finite check of Theorem P/T); item 8 **PASS with repairs** (the pointer is labelled unaudited and upgrades no label; its Theorem P and anti-concentration sentences are corrected by the audit paragraph)>>

| # | Item | Verdict |
|---|---|---|
| 1 | Theorem W, the identity (2.1), (2.2), `|H_j|/G_j <= L+721`, `c = 120` | **PASS with repairs** (R-O7W-1, R-O7W-3) |
| 2 | Section 2.2, the uniform bound proof | **PASS with repairs** (R-O7W-1) |
| 3 | Lemma QC (transport, smoothing, integer case, anti-concentration input) | **PASS with repairs** (R-O7W-5) |
| 4 | Theorem P and the decision at `L >= 73000` | **FAIL as written** (R-O7W-2) |
| 5 | Theorem T and `(H-cov)` | **FAIL as written** (R-O7W-6) |
| 6 | Scope | **PASS with repairs** (after R-O7W-2) |
| 7 | The packet verifier | **PASS** (observations in Section 8) |
| 8 | The gap-map update | **PASS with repairs** |

The note has no verdict table of its own (it is a research note); the rows
checked are the claims of Section 0 Result, every lemma and theorem
statement of Sections 2--5, the block list of Section 6 and the ledger of
Section 7.

## 1. Target, inputs and method

I did not write the target. I read the scope lock, the O7 and E27 entries of
the gap map, the target note, its verifier, and the earlier notes it cites
with their repairs in force (R-O7SP-1--10, R-O7A7-1--14, R-O7A6-1--6,
R-O7A5-1--6, R-O7A3-1--5, R-O7A2-1--9, R-J1--J4, R-A1--A5, R-V1--V4 for the
`x10-o7-*` family; R-LLT-1--7, R-CH-1--9, R-SAD-1--8, R-AUD1--7,
R-NEAR-1--6 for the audited imports), and the imports the note uses: (JLLT)
LLT-1--LLT-3, (JC) `|F| <= eta_L`, (JATOM) `L >= 5000`, (JNEAR) `B_L`,
`n_L`.

I re-derived every statement by hand and wrote an independent exact verifier
with a different internal route from the packet: integer polynomial
coefficient sums for the Poisson-binomial law, windows and reads by direct
enumeration over the four-letter substitution kernel, logarithms by my own
range-reduced atanh brackets with an explicit tail, the `n_L T_L` brackets as
pure integer comparisons (no `Fraction` of huge integers), and the `(H-cov)`
instance of `L = 4` by the exact covariance of the read vector. No line of
the packet verifier is imported or copied.

## 2. Item 1: Theorem W and the exact identity (PASS with repairs)

**The identity (2.1).** With `r = (59L+18)/(L+342)`,
`H_j = ((L-20j)^2-L-360j)/(L-j)`, `G_j = 1+19rj/(L-j)`,
`p_g(j)/p_S(j)-1 = (3136/57) H_j/(2(L+342)(L-1)G_j)` is recomputed exactly
from `p_S = (6P_0+LP_1)/(L+6)`, `p_g = (13P_0+(2L-2)P_1+P_2)/(2L+12)`:
- for every `L = 2..80` and every `0 <= j <= L-1` (all 3160 points);
- at `L = 465, 5000, 73000, 100000` for `j = 0, 1, 2, L/20-1, L/20,
  L/20+1, L-3, L-2, L-1`;
- at every `H_j = 0` spot with `L < 600` (where `19L+81` is a square and the
  root is integral), where the verifier also checks `p_g(j) = p_S(j)`.
  `G_j > 0` is checked at every scanned point. At `j = L` both `H_j` and
  `G_j` divide by `L-j`, so the identity is not applied there; the exact
  endpoint `p_g(L)/p_S(L)-1 = 1568/(177L+54)` is checked for `L = 2..150`
  and is `<= 120/L`.

**Lemma 2.2.1 (`|H_j|/G_j <= L+721`).** Verified exactly for every `j` at
`L = 2..400` and `L = 465, 1000, 5000, 73000, 100000`, by the exact
cross-multiplication `|numH|(L+342) <= (L+721)(u(L+342)+(1121L+342)j)`.
The statement is true; its proof has the repair below.

- **R-O7W-1.** In the proof, the endpoint estimate at `y = -19L` is
  `(L+721)R_1 >= 721*1121 L/(L+342) >= 721*1121 L/(2L) > 361L+721` for
  `L >= 1`. The last inequality is false for large `L`: at `L = 73000`,
  `721*1121*73000/73342 = 804,  ...  < 361*73000+721`. The correct exact
  certificate is
  `(L+721)(1121L+342) - (361L+721)(L+342) = 760L^2 + 684400L > 0` for
  every `L >= 1` (checked as an exact polynomial identity and at sample
  `L`). The lemma and its constant are unchanged; the note's proof is
  repaired inline.

**The uniform constant `120`.** `L * (3136/57)(L+721)/(2(L+342)(L-1)) <= 120`
is checked exactly for `L = 2..3000`, and for all `L >= 2` by the exact
quadratic certificate
`13680(L+342)(L-1) - 3136L(L+721) = 10544L^2 + 2403824L - 4678560 > 0`
(positive at `L = 2` and increasing). The constant is not optimised: the
left side is `115.63...` at `L = 2` and tends to `3136/114 = 27.508...`; the
packet verifier kills `120 -> 115` but survives `120 -> 119` (Section 8).

**The evidence.** The five values `8.596, 8.752, 8.814, 8.832, 8.845` are
exactly `L*1568/(177L+54)`, the `j = L` endpoint, and the exact maximum over
`0 <= j <= L` at `L = 200` is at `j = 0` with `627200/61788 = 10.1508...`;
`L|p_g(0)/p_S(0)-1| -> 3136/114`. The note labels all of this **evidence
only**, and it is used in no proof. R-O7W-3 corrects the attribution: the
sparse review R-O7SP-7 lists `j = 9, 23, 57, 95, 191`, which is
inconsistent with these values and with `j = 0` lying in its stated range;
the values themselves are right.

## 3. Item 2: Section 2.2 (PASS with repairs)

Every step is rechecked:

- `u = L-j in [1,L]`, `y = 20u-19L in [-19L,L]`; `H_j =
  (y^2+360u-361L)/u` and `G_j = (u+R_1(L-u))/u` with
  `R_1 = 19r = (1121L+342)/(L+342) in [1121/343,1121]`;
- `|H_j|/G_j <= (y^2+721L)/(u+R_1(L-u))` and
  `u+R_1(L-u) = (L(R_1+19)-(R_1-1)y)/20`;
- the quadratic `Phi` is concave (leading coefficient `-20`), so its
  minimum on the interval is at an endpoint; `Phi(L) = 0` exactly, and
  `Phi(-19L) >= 0` by R-O7W-1.

The treatment of `j = L` is by the separate endpoint (2.2), and of small `L`
by the exact quadratic, so after R-O7W-1 no step assumes `L` large silently.
The `120/L` inequality itself is certified for all `L >= 2` (Section 2).

## 4. Item 3: Lemma QC (PASS with repairs)

- **Lemma 3.1 (transport).** Correct: for the optimal plan moving surplus to
  deficit, `|f(a)-f(b)| <= |f(a)|+|f(b)|` and the plan's marginals give
  `sum_omega |f(omega)| |p(omega)-p'(omega)|`. Checked on an exact toy pair
  (`5/3`-style instance: the exact 1-Wasserstein cost is `2/3`, below the
  bound `4/3`).
- **Lemma 3.2 (smoothing).** Correct: if `t` lies between `Z` and `Z'`, the
  window `[t,t+|Z-Z'|]` (up to orientation) contains `Z`, so its probability
  is at most `Psi_Z(|Z-Z'|)`; take expectations.
- **The hypotheses match Theorem W.** Lemma QC assumes
  `|lambda'_j/lambda_j - 1| <= epsilon` for every `j`; Theorem W gives
  `|p_g(j)/p_S(j)-1| <= 120/L` for every `j`, so the pair applies with
  `epsilon = 120/L` (and `p_S(k) > 0` on the whole support).
- **The pair's anti-concentration input.** Correctly stated as **open**,
  not assumed. The note is right that `(H-cov)` does not supply it.

- **R-O7W-5.** The integer-valued specialization is false as displayed. For
  integer-valued `Z`, `[t,t+delta]` contains at most `floor(delta)+1`
  integers, so `Psi_Z(delta) <= (floor(delta)+1) sup_z Pr[Z=z]`, which gives
  `(E|Z-Z'|+1) sup_z`, not `E|Z-Z'| sup_z`. Exact counterexample:
  `Z` uniform on `{0,1}` and `Z' = Z+1/2` at `t = 1` give LHS `1/2` but
  `E|Z-Z'| sup_z = 1/4`. The note is repaired to the correct form (and to
  `sup_z Pr[Z=z]` when `|Z-Z'| < 1` a.s.). Also, the pair's `Z` is not
  "non-lattice": it is lattice with span `59^{-(L-K-1)}`; the conclusion
  (open) is unchanged.

## 5. Item 4: Theorem P (FAIL as written)

The Markov half is correct: for every `x in {S,g}`, (JATOM) at its audited
scope gives `E_x|Z_w| <= sum_j 59^{-j} E_x N_j <= (103/100) n T_L = A`, and
`Pr_x[|Z_w| >= t] <= A/t` for `t > 0`. The exact arithmetic `(2L+12)^2 A
<= 1/4` at `L = 73000` is checked (`m^2 A = 0.1055579...`, `m sqrt(A) =
0.32489... <= 0.33`); the `n_L T_L` value at `73000` lies in
`[1e-12,1e-11)`, and `n_L T_L <= 1e-11` follows by monotonicity for
`L >= 73000`.

- **R-O7W-2.** The step "hence `s_w >= b_w - t` ... Under `S`, `[-t,t]` is
  then contained in `[c_w-s_w,c_w+s_w]`" is invalid. `s >= |c| - t` only
  gives `c-s <= t` (the interval meets `[-t,t]`), not `c-s <= -t`. Exact
  instance: `c = 10`, `s = 19/2`, `t = 1` has `s >= |c|-t`, the interval
  `[1/2, 39/2]` meets `[-1,1]`, but does not contain it. Consequently the
  chain `Pr_S[I] >= Pr_S[for all w: |Z_w| <= t]` is not justified, and the
  conclusion "`(6.1)` is FALSE at the pair for every `L >= 73000`" is not
  proved. The theorem is narrowed to the added hypothesis
  `s_w >= b_w + t` for every `w` (the box contains the ball), under which
  the chain is correct; the unconditional decision is withdrawn and the
  pair stays OPEN for `L >= 601`. A further minor point: `t < 1/8` in the
  contradiction needs `m >= 4`; it follows from `m t <= 1/2` and
  `m = 2L+12`.

The other lines are checked: `Pr_g[I] >= 7/8` gives each marginal
`Pr_g[Z_w in [c_w-s_w,c_w+s_w]] >= 7/8` (the box is an intersection); the
bound is on `Pr_S[I]` itself in the conditional form, not on a sub-event.
The remark's `m sqrt(A) <= 0.33` at `L_0` recomputes exactly. The threshold
`L = 73000` is valid but not sharp: the displayed inequality already holds
at `L = 72999` (`m^2 A = 0.0844...`), and within `[601,73000]` it first holds
at `L = 72152` (not monotone in `L`). The note only claims `L >= 73000`, so
this is not an error, but `73000` is not "the true threshold". The packet
verifier does not pin it either (`L0 73000 -> 72999` survives, Section 8).

## 6. Item 5: Theorem T (FAIL as written)

- **R-O7W-6.** The claim `M_g(i,i') = Cov_g(F_{w_i},F_{w_{i'}}) = c_{i'-i}`
  is false. Exact instance `L = 4`, `g = A^16 C A^2 C`, `m = 20`, with the
  read law `P(Y) = (1/m) sum_v 57^{L-k(Y,w_v)}/60^L`:
  `Cov(F_{w_1},F_{w_0}) = 20411101865638313412719/2073600000000` while
  `Cov(F_{w_0},F_{w_{19}}) = -89928334299920398824757/10368000000000`,
  although both pairs have separation `-1 mod 20`. Even the joint second
  moment differs. The reason: `p_g(w_i)` (hence `E_g F_{w_i}`) is not
  constant over starts, and the read is a **linear** length-`L` window, so
  shifting the truth start does not reindex the read noise. What is true,
  and checked exactly at `L = 4`: `M_g` is symmetric positive semidefinite
  (exact `LDL^T` pivots `>= 0`), and it is a principal submatrix of the
  PSD matrix `C(i,i') = Cov_g(F_{w_i},F_{w_{i'}})`. There is no circulant
  `C`, no symbol `Lambda_k` and no zero-mode reduction; `(H-cov)` remains
  the separate open hypothesis of [lemmaw-multi-506.md](lemmaw-multi-506.md)
  (R-AUD4). The note does not claim `(H-cov)` settled - it says the symbol
  bound is open - which is correct; but the reduction itself is withdrawn.

## 7. Item 6: Scope (PASS with repairs)

- O7 stays **OPEN**: correct in the note.
- E27 keeps its label (`LABEL: OPEN` in the gap map): unchanged.
- No leaf is upgraded; milestone 2 is not claimed complete; no general lower
  bound is claimed.
- The anti7 conjecture is claimed settled **only at the pair**: after
  R-O7W-2 it is not settled at the pair either; the note is repaired to say
  so.
- The open pair window: after R-O7W-2 it is `L >= 601`, not `[601,72999]`;
  the exact positive range `[4,464] u [466,600]` and the failure at `465`
  are untouched.
- No merged statement is contradicted: [x10-o7-sparse-506.md](x10-o7-sparse-506.md) keeps `(6.1)` for `L > 600` open,
  [lemmaw-saddle-506.md](lemmaw-saddle-506.md) uses `(6.1)` conditionally,
  [lemmaw-multi-506.md](lemmaw-multi-506.md) keeps `(H-cov)` open.
- No claim removed by an earlier audit is reintroduced: the atom formula
  `59^{K+1-k}`, the `L >= 5000` scope and the far-mass truth are used in
  their repaired forms (R-O7W-3 is a misattribution of an evidence value,
  repaired; R-O7W-7 narrows the (JATOM) window scope).
- No new axiom, `sorry` or `admit` (no Lean is touched); exactly
  `epsilon = 1/20`.

## 8. Item 7: The packet verifier (PASS)

`python3 docs/research/verify_506_x10_o7_w.py` reruns `OK (156592 exact
checks)` in 1.8 s at about 14 MB peak RSS (the note says about 3 s; the gap
map says about 5 s - both are loose). Every block uses `check()`, which
raises on failure, so a block failure is fatal. The checks are exact integer
and `Fraction` computations, no substring tests of the note, no randomness,
no floating point in a decision (the only `float` uses are in failure
messages). The blocks test the stated claims: [A] the kernel and the
profiles, [B] the identity and the `L+721` bound and the `120/L`
inequality, [C] (SD), [D] the endpoint, [E] `n_L T_L` and the log bracket,
[F] Markov instances, [G] seven mutations.

I ran 14 textual mutations of the packet verifier:
killed: `3136/57 -> 3136/56`, centre `20 -> 19`, `-360j -> -361j`,
`19r -> 18r`, `120 -> 115`, `56^2 -> 55^2`, `177L+54 -> 177L+55`,
`T_L = P_0(K+1) -> P_0(K)`, Markov `A -> A/2`, `D` threshold
`0.00112 -> 0.00113`, `profile_g(2) -> 2/m`, the G3 direction flip.
survived: `721 -> 720` (the `L+721` bound is loose on the tested range) and
`L0 73000 -> 72999` (the threshold is not pinned).
Not covered by the packet verifier: the Section 2.3 evidence maxima (my
audit verifier covers them), and Theorem P / Theorem T (general proofs, not
finite claims). The verifier is substantive overall and not vacuous.

## 9. Item 8: The gap-map update (PASS with repairs)

The O7 pointer paragraph for the `o7w` packet is labelled **unaudited**,
upgrades no label and does not touch the E27 entry's `LABEL: OPEN`. Its
description of (W), the identity and the `L+721` bound is accurate. Its
sentence that Theorem P decides `(6.1)` **FALSE** at the pair for every
`L >= 73000`, and its "no anti-concentration" sentence, are not accurate
after R-O7W-2; the pointer's "about 5 s" for the verifier is loose (1.8 s).
The audit paragraph appended to the O7 entry records the correction, and the
note's own text is narrowed (Section 5). No label is changed:
`### O7. Shared (P-sound) certificate self-check (E27)` stays OPEN.

## 10. Repairs R-O7W-1--R-O7W-7

All are applied inline in [x10-o7-w-506.md](x10-o7-w-506.md) Section 8 (dated
2026-12-18):

- **R-O7W-1** (Lemma 2.2.1 proof): exact endpoint certificate
  `760L^2+684400L > 0` replaces a false estimate; lemma unchanged.
- **R-O7W-2** (Theorem P): the containment step is false (exact instance);
  the theorem is narrowed to `s_w >= b_w + t`, the negative decision is
  withdrawn, the pair window is `L >= 601`.
- **R-O7W-3** (Section 2.3): the five evidence values are the `j = L`
  endpoint; the sparse review's `j` attribution is inconsistent with them;
  evidence only.
- **R-O7W-4** (Lemma 4.1): the ceiling in `n_{L+1}/n_L` is absorbed by the
  margin; the discrete ratio replaces the log-derivative sentence.
- **R-O7W-5** (Lemma QC): the integer specialization is corrected to
  `(E|Z-Z'|+1) sup_z`; the pair's law is lattice, not non-lattice.
- **R-O7W-6** (Theorem T): the Toeplitz/circulant claim is false at `L = 4`;
  only `M_g` PSD is kept; `(H-cov)` is not reduced.
- **R-O7W-7** ((JATOM) import): the audited scope is `d <= 3` profiles, which
  covers the pair's windows but not "every window".

## 11. Ledger

**Question.** At exactly `epsilon = 1/20` under the #506 scope lock, does
[x10-o7-w-506.md](x10-o7-w-506.md) prove (W) uniformly in `j` with an
explicit constant, prove the quantile-continuity lemma, and decide `(6.1)`
negatively at the two-run pair for every `L >= 73000`? Is Theorem T's
circulant reduction correct, and is the scope honest?

**Result.** (W) with `c = 120` is correct (identity exactly checked, Lemma
2.2.1 true with a repaired endpoint certificate, `120/L` certified for all
`L >= 2`). Lemma QC's transport and smoothing lemmas are correct; the
integer specialization needed R-O7W-5; the pair's anti-concentration input
is correctly open. Theorem P is **not proved**: the containment step fails
(R-O7W-2), so the negative decision at `L >= 73000` is withdrawn and
`(6.1)` stays open for `L >= 601`. Theorem T is **false as stated**
(R-O7W-6): `M_g` is PSD but not circulant-Toeplitz at `L = 4`; no symbol
reduction is available. `(H-cov)` remains open as in
[lemmaw-multi-506.md](lemmaw-multi-506.md).

**Epistemic class.** Verdicts: items 1--3 PASS with repairs, item 4 FAIL as
written, item 5 FAIL as written, item 6 PASS with repairs, item 7 PASS,
item 8 PASS with repairs. Proved in the audit: the identity at all scanned
points, the quadratic certificates, the `n_L T_L` brackets, the
containment counterexample and the `L = 4` Toeplitz counterexample. Imported
audited: (SD), (JATOM), (JNEAR), the profiles. Evidence only: the ratio
maxima and the `~27.5` supremum.

**Assumptions.** The scope lock; exactly `epsilon = 1/20`; the two-run pair;
`B_L`, `n_L` with `C0 = 1`; the audited imports at their scopes.

**Evidence.** Sections 2--9; `verify_506_x10_o7_w_audit.py` blocks
[A],[B],[C],[D],[E],[F],[G],[T],[H],[M]; the packet verifier and its 14
mutations.

**Failed approaches.**
- *Markov-only box argument*: fails on the containment step; the missing
  input is a quantile/anti-concentration bound for `Z`, which is open.
- *Circulant symbol reduction*: fails because the per-window means vary and
  the read is linear; only PSD survives.
- *Integer smoothing specialization*: fails by a factor `2` at
  `delta >= 1`; repaired.

**Recommended next packet.** (i) Prove a quantile-continuation or
anti-concentration lemma for `Z` at the pair and redo Theorem P. (ii) Decide
`(H-cov)` directly (no symbol route). (iii) The `L >= 601` window of `(6.1)`
at the pair remains open.

**Branch and commit.** `research/506-s50-o7waudit-20261218`, based on
`origin/research/506-s50-o7w-20261218` (`a3e03b26`) with `origin/optimal-noisy`
(`be450e71`) merged; this review, the audit verifier and the repaired note
are committed on it (signed). Not merged into `optimal-noisy` or `main`.

Overall for merge into `optimal-noisy`: **not as written - only the audited, narrowed form after R-O7W-1--R-O7W-7**
