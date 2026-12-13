# Independent audit of the psound4 noncentral packet (#506, milestone 2, leaf O7): PASS with repairs R-1..R-4

Status: **independent audit, research note, no Lean, no milestone
completion.** Session 50, 2026-12-13, branch
`research/506-s50-psound4audit-20261213`, based on
`origin/research/506-s50-psound4-20261213` at `b4b1f775` with
`origin/optimal-noisy` merged in (`c7237c0d`). Audited object:
[psound-noncentral-506.md](psound-noncentral-506.md) with
`verify_506_psound_noncentral.py`, at exactly `epsilon = 1/20` under the
scope lock of [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).
The auditor wrote none of the audited note.

Companion verifier (written independently, no shared code):
[`verify_506_psound_noncentral_audit.py`](verify_506_psound_noncentral_audit.py)
(standard library only; integers and `Fraction` only; 108 exact checks).

**Overall verdict: PASS with repairs R-1..R-4.** Item (1) is correct: at
`L = 10` the pair `S = A^15 C`, `g = A^22 C A^8 C` is a genuine
both-in-class, identical-normalised-9-spectrum, different-read-law pair,
and `Psi_Z` accepts `g` under `S` with probability `>= 7/8` at
`n >= C N*(B,10,1/8)` for every fixed `C` (with `B` chosen large), so the
noncentrality condition of Theorem Z(b) fails exactly as claimed. Item
(2), Theorem R and Theorem E, is correct. Item (3)'s fibre-gate
obstruction is correct at exactly its stated scope. No claim merged into
`optimal-noisy` is broken. Repairs R-1..R-4 are applied to the audited
note and its verifier on this branch (`23da8c6f`).

## 0. Verdicts

| # | Item | Verdict |
|---|---|---|
| 1 | Noncentrality of `Psi_Z` fails at `C·N*` for the `L = 10` pair (both in `C_506(10)`, identical 9-spectra, different read laws) | **PASS with repair R-2** (quantifier order made explicit; core argument correct) |
| 2 | Theorem R (longer identical-read-law word never in `C_506(L)`; shorter in class forces `m = b h`, `D(g) = b D(S) = D(S^2)`-type scaling), Theorem E (pairs for every `L >= 2`), `N*` finite, no merged claim broken | **PASS with repairs R-1, R-3** (census count; finiteness argument spelled out) |
| 3 | Exact census, binary `h <= 12`, `L = 2..5` | **PASS after repair R-1** (one count corrected: `147`, not `145`, at `L = 2`) |
| 4 | `Psi_Z ∧ Phi_L` refuted; every factored width-9 check obstructed; O7 stays open | **PASS** (obstruction no broader than proved) |
| 5 | Auditor's own exhaustive search | No counterexample to any audited claim (§4) |

## 1. Item (1): the `L = 10` pair, recomputed first and hardest

Read model (recomputed from the scope lock and
[composition3-promise-506.md](composition3-promise-506.md) §1.1/§1.2 as
cited there): primitive circular words, singleton own-length `L`-spectrum
fibre, `h >= L >= 2` unknown, `n` iid oriented uniform-start length-`L`
reads, `K(a,a) = 19/20`, `K(a,b) = 1/60`, estimator gets neither `h` nor
`B`, `N*(B,L,delta)` with a comparator that knows `B` but not `h`. All
checks below use this model.

### 1.1 The pair (verifier [A])

Independent recomputation at `L = 10`, `k = min(9,10) = 9`:

* `S = A^15 C` (`h = 16`), `g = A^22 C A^8 C` (`m = 32`), both primitive,
  distinct classes ([A1][A2]).
* `D_9(g) = 2 D_9(S)` as multisets, and `D_g(w)/32 = D_S(w)/16` for **all**
  `4^9` patterns `w` ([A3]--[A5]). The normalised 9-spectra are identical.
* At width 10 the law differs already at `A^10`: counts `6` vs `13`, i.e.
  `6/16 != 13/32` ([A6]). With `K K^{-1} = I` exact and row sums `31/28`
  ([A14][A15]), `p_S != p_g` gives `q_S != q_g`: the pair is **not** an
  identical-read-law pair, so it is not covered by goal (1)'s exception.
* `Q_S(A^9) = 288720571697/1024000000000 > 1/10` exactly, and already the
  clean term `(7/16)(19/20)^9 > 1/10` ([A12][A13]): `S` is non-spread at
  `k = 9` (spread would require `max_w Q_S(w) <= 1/L = 1/10`).
* Class membership confirmed by two independent methods: Parikh-fibre
  enumeration (the 10-spectrum letter sums fix the Parikh vector, [A7];
  only the 16 resp. 496 binary words with that vector are tested, and the
  fibre is exactly `[S]` resp. `[g]`, [A8][A9]) and Euler-circuit
  enumeration of the width-10 spectrum graph ([A10][A11]). So
  `S, g in C_506(10)` under the repo's definition, and the fibre gate
  `Phi_10` accepts both ([D1]).

### 1.2 Acceptance probability, `B` and `N*` (repairs R-2)

The proof of Proposition 2.1 was rechecked line by line:

* `Psi_Z` ([psound-nonspread-506.md](psound-nonspread-506.md) §2.1,
  repaired R-Z1/R-Z2, audited PASS) accepts iff `m <= U` and
  `|P_dec(w) - D_w(g)/m| <= tau_w` for all `w`. `P_dec`, `tau_w` are read
  functions; the candidate enters only through `m <= U` and `D_w(g)/m`.
  At `U >= 32` both headers pass (`h = 16`, `m = 32`, [A20]) and every
  comparison constant agrees ([A21]), so the accept events for `S` and
  `g` are the same event. Import (Z-a) at its repaired scope (`h <= U`,
  every `n >= 1`, no spread) then gives probability `>= 7/8` at `u = 3`.
* Forcing `U >= 32` uses only the lower bound (X5-2)
  `N*(B,L,2^-u) >= B^4 u/(52500 L)` for `B > L` (audited scope;
  `c_B = 1/52500` is the merged constant, recomputed in
  [dense-long-read-sound-audit-506.md](dense-long-read-sound-audit-506.md)):
  at `u = 3`, `L = 10` this is `B^4/175000` ([F1]). For every fixed
  `C > 0`, `B` large makes `C B^4/175000` exceed both thresholds
  `32` and `G'·32^4·3/10` (`G' = 2^23`, [A18]); the auditor's verifier
  exhibits least such `B` for `C = 1, 10^-3, 10^-6` ([A19]) and the
  general step is Archimedean. No upper bound on `N*` is assumed: the
  failure is at the true scale `n >= C N*(B,10,1/8)`.
* Noncentrality: the gap is `0` at every `w` while
  `14 sqrt(sigma_w^2 z/n) + 26 b z/n > 0` (`b = (31/28)^9 < 3`, `z > 0`
  since `4·2^18·8 > 1`, [A16][A17]). So Theorem Z(b)'s hypothesis fails
  identically; this contradicts neither Theorem Z(b) (an implication)
  nor Corollary Z2 (spread + spectrum-separated hypotheses).

**Repair R-2 (applied).** The note's "for every fixed `C` (with `B`
depending on `C`)" needed the quantifier logic spelled out, since a
gate at the target scale must work for *every* `B >= L`: the claim
refuted is "there is a constant `C` such that for all `B` the condition
holds at `n >= C N*`", and Proposition 2.1 proves exactly its negation,
"for every `C` there is a `B` and an `n >= C N*` where it fails". It does
not assert failure at one `B` independent of `C`, and none is needed.
The sentence is now in §2.2 of the note.

**Verdict on item (1): PASS with repair R-2.** The refutation is of the
gate as quantified in the scope lock, not of a weaker fixed-`B` version.

## 2. Item (2): Theorem R, Theorem E, `N*`, merged claims

### 2.1 Theorem R (proof rechecked)

Let `h < m`, `q_S = q_g`, hence `p_S = p_g` by (Kinv).

1. Longer never in class: if `g in C_506(L)`, import (LA-L)
   ([nstar8-cross-length-us-506.md](nstar8-cross-length-us-506.md) Lemma A
   item 3, audited) gives an `L`-mer `beta` occurring once in `g`;
   equality gives `D_L(S)(beta) = h/m`, an integer in `[0,1)` —
   impossible. The argument needs nothing about `S`. Correct.
2. Shorter in class: a unique `alpha` in `S` gives `D_L(g)(alpha) = m/h`,
   an integer, so `h | m`, `b = m/h >= 2`, and proportionality gives
   `D_L(g) = b D_L(S) = D_L(S^b)` (`S^b` repeats each window `b` times).
   `S^b` is imprimitive, `g` primitive, so the classes differ and the
   fibre of `g` is not a singleton. Correct.
3. No both-in-class pair follows. This is Proposition 4.1 of nstar8
   recovered from Lemma A by the same unique-mer argument. Correct.

### 2.2 Theorem E (existence for every `L`)

For `t >= L+1`, `S = A^t C^{t+1}`, `g = A^{t+1} C^t A^{t-1} C^{t+2}`:

* `S in C_506(L)` by import (OB) ([full-read-bl-guard-repair-506.md](full-read-bl-guard-repair-506.md)
  Theorem OB, audited PASS with the unrelated R-6 remark repair;
  `t >= L` suffices, `t >= L+1` is stronger).
* All runs of both words have length `>= t-1 >= L`, so a cyclic `L`-window
  spans at most two runs: three runs would contain a whole run of length
  `>= L` plus a letter on each side, total `> L`. Counts: constant `A^L`
  `t-L+1` vs `(t+1-L+1) + (t-1-L+1) = 2(t-L+1)`; constant `C^L`
  `t-L+2` vs `2(t-L+2)`; each one-transition pattern once per boundary,
  `1` vs `2`. Hence `D_L(g) = 2 D_L(S) = D_L(S^2)` and `p_S = p_g`.
* Primitivity of `g`: cyclic run lengths `(t+1, t, t-1, t+2)`. A period
  `r >= 2` with non-monochromatic period word of `2s` runs would give
  `2sr = 4`, forcing `(s,r) = (1,2)` and run lengths `(x,y,x,y)`,
  contradicting `t+1 != t-1`; a monochromatic period is impossible since
  `g` is not monochromatic. Correct.

The auditor's verifier rechecks the family directly for `L = 2..8`
(`t = L+1`): primitivity, doubled spectrum, `D_L(S^2) = D_L(g)`,
`[S^2] != [g]`, unique `A^{L-1}C` in `S`, `S in C_506(L)`,
`g notin C_506(L)` ([B1]--[B7]), and `q_S = q_g` over all `4^L` reads for
`L = 2..5` ([B8]).

### 2.3 `N*` finite; no merged claim broken (repair R-3)

**Repair R-3 (applied).** §3.3's finiteness sentence cited same-length
separation as if it alone gave distinct read laws. The audit expands it:
at equal lengths, equal window laws give equal `L`-spectra, hence (singleton
fibre) the same rotation class; distinct classes have distinct laws by
(Kinv) (nstar6 then quantifies the separation once laws differ). At
distinct lengths Theorem R(3) applies. Every `q_S(y) > 0`, so each pair
has positive Chernoff exponent; over the finitely many rotation classes
with `|S| <= B` the maximum-likelihood estimator has error at most
`sum exp(-n c_{ST}) <= delta` for some finite `n`, so `N*(B,L,delta)` is
finite. No uniform upper bound is claimed (`X5(5)` stays open).

Merged statements checked, none broken:

| Merged statement | Why it stands |
|---|---|
| nstar8 Prop. 4.1, `(US)` | Class pairs only; Theorem R is the same proof, longer word outside the class. |
| nstar6 same-length separation | Same-length pairs; distinctness via fibre (R-3). |
| `X5` items 1--4 | Minimax over `C_506(B)` only; Theorem E's longer word is outside. |
| Theorem D (`Psi_cross`, spread slice) | Sound only against spectrum-separated candidates; the §2 pair is the excluded case. |
| `Psi^sharp` | Candidate header `|g| = L`; pair lengths are `12, 24` resp. `16, 32`. |
| `L = 2` Proposition B3 | Same phenomenon, already merged; Theorem E extends existence to every `L`. |

### 2.4 Census (repair R-1)

The audited verifier's Euler enumeration built the circuit word as
`start + last-chars` without truncating to length `n`. That mislabels two
singleton fibres at `L = 2` (both with shorter word `ACACC`), giving
shorter-in-class count `145`. With the truncation `[:n]` (the circuit
spelling is the first `n` letters) the count is `147`; both the repaired
audited verifier and the auditor's independent verifier ([C4]) give
`433/147/0/0` at `L = 2`, and `60/38/0/0`, `12/12/0/0`, `2/2/0/0` at
`L = 3,4,5`. The note's table and §6 line are corrected. Longer-in and
both-in counts remain `0` throughout, as Theorem R predicts.

**Verdict on item (2): PASS with repairs R-1, R-3.**

## 3. Item (3): factored width-9 checks obstructed, exactly as scoped

The note defines a factored check as `Phi(g) ∧ E(Y, P_g^{(9)})` with `Phi`
candidate-only and complete on `C_506(L)`, and `E` depending on the
candidate only through `m <= U` and the normalised width-9 spectrum. The
audit confirms the scope is exactly this: completeness forces
`Phi(S) = Phi(g) = true` on the §2 pair (both are class truths, at lengths
16 and 32), and at `U >= 32` the `E`-inputs (`m <= U`, `P_S^{(9)} =
P_g^{(9)}`) coincide ([A20][A21][D4]), so such a check accepts `g` under
`S` exactly when it accepts `S`, with probability `>= 7/8`. In particular
`Psi_Z ∧ Phi_L` (width-`L` fibre gate) is complete but unsound at the
`C·N*` scale: `Phi_10` accepts both words ([D1]).

The obstruction is **no broader than proved**: it does not cover checks
using width-`>= 10` read information (for the pair the width-10 laws
already differ, [A6]), candidate dependence beyond `m <= U` and
`P_g^{(9)}`, or non-factored statistics. The note's closing claims are
scoped accordingly: width-9 rigidity `R1` rejects this `g` ([D2]: `[S^2]`
lies in its 9-fibre) but is incomplete on non-`R1` truths (the block word
`A^9 C A^9 G A^9 T` is primitive in `C_506(30)` at `h = L`, [D3]); no
`O(nL)` decision procedure for `Phi_L` is claimed; uniform noncentrality
for a beyond-width-9 check is stated OPEN, not obstructed. O7/E27 stays
**OPEN**.

**Verdict on item (3): PASS.**

## 4. Auditor's exhaustive search (verifier [C])

Independent exact search (FKM necklace generation validated against the
necklace-count formula, [C0]) for primitive necklaces of different lengths
with identical normalised `L`-spectra, testing whether the longer word
has a unique `L`-mer (which by Lemma A would put it in `C_506(L)`,
contradicting Theorem R(1)):

* Binary `{A,C}`, `h <= 20`, `L = 2..5`: `1,556,714` / `18,869` / `1,854` /
  `386` cross-length identical-spectrum pairs; **0** with a unique `L`-mer
  in the longer word ([C1]).
* DNA `{A,C,G,T}`, `h <= 8`, `L = 2,3`: `96` / `12` pairs; **0** with a
  unique `L`-mer in the longer word ([C2]).
* Full Euler census, binary `h <= 14`, `L = 2,3`: `1,105` / `216` pairs,
  longer-in `0`, both-in `0`, and every shorter-in-class pair has `h | m`
  ([C5]); shorter-in-class examples at `L = 2..5` rechecked ([C6]),
  including the corrected `L = 2` count.

No pair contradicts any audited claim. Bounds are stated exactly as run;
an attempted binary scan to `h = 24` was killed by memory in the audit
session and is not claimed (the verifier's complete range is `h <= 20`).

## 5. Repairs applied

* **R-1.** Census `L = 2` shorter-in-class count `145 -> 147` in the note
  (table, §6) and its verifier (`EXPECTED`); audited verifier's Euler
  word construction truncated to `[:n]`.
* **R-2.** §2.2 quantifier-order paragraph: the refuted claim is
  `∃C ∀B ...`; Proposition 2.1 proves `∀C ∃B ...`, its exact negation.
* **R-3.** §3.3 finiteness argument: same-length distinctness via
  singleton fibre + (Kinv) (nstar6 quantifies afterwards); ML estimator
  over the finite class with pairwise Chernoff union bound gives finite
  `N*`.
* **R-4.** §2.1 scaling remark: counting reason added for width-10
  agreement at `a >= 16` (both `A`-runs of `g_a` have length `>= 9`); the
  concrete `a = 15` instance is the only one used downstream (auditor's
  verifier [A22] rechecks the grid `a = 15,16,20,30`).

After these repairs every statement is no broader than proved:
Proposition 2.1 refutes `Psi_Z` noncentrality for a non-spread,
both-in-class pair at the true `C·N*` scale for every fixed `C`;
Theorems R/E characterise and realise identical-read-law pairs with the
longer word outside `C_506(L)`; `Psi_Z ∧ Phi_L` and every factored
width-9 check are obstructed on the §2 pair. O7 stays **OPEN** for
exactly the reasons in the audited note §5.

## 6. Ledger

**Question.** Is the psound4 packet correct — (1) does `Psi_Z`
noncentrality fail for a non-spread truth at every fixed `C` via a
both-in-class identical-9-spectrum pair at `L = 10`; (2) are
identical-read-law pairs of different lengths correctly characterised for
every `L`, with no in-class pair, finite `N*`, and no merged claim broken;
(3) is the fibre-gate / factored-width-9 obstruction correctly scoped?

**Result.** PASS with repairs R-1..R-4 (applied). Item (1): **PASS with
R-2** — spectra, non-spreadness and both class memberships recomputed
exactly (two fibre methods); accept events identical; `>= 7/8` at
`n >= C N*` for every fixed `C` via (X5-2) with `B` large; quantifier
order is the exact negation of the gate claim. Item (2): **PASS with
R-1, R-3** — Theorem R's unique-mer proof and Theorem E's two-run
construction rechecked; census corrected to `147` at `L = 2` (Euler
spelling truncation); `N*` finiteness argument completed. Item (3):
**PASS** — `Psi_Z ∧ Phi_L` refuted on the pair; factored checks
obstructed at exactly the stated scope; beyond-width-9 separation stays
OPEN. Auditor search to binary `h <= 20` found no counterexample.

**Epistemic class.** Independent audit (proof re-check + exact finite
recomputation by two fibre methods + bounded exhaustive search). No new
theorem. Not Lean, no benchmark lower bound, no milestone completion.

**Assumptions.** The #506 benchmark and scope lock; exactly
`epsilon = 1/20`; oriented single-strand uniform-start reads; merged
notes at their audited scopes as cited (Theorem Z(a) repaired,
(X5-2), Theorem OB, Lemma A item 3, (Kinv)).

**Evidence.** `verify_506_psound_noncentral_audit.py` (108 exact checks,
all passing); the audited note's verifier after R-1 (27 checks, still
passing); §4 search bounds as run.

**Failed approaches.** Breaking the pair via fibre enumeration — failed,
both fibres are singletons by Parikh and Euler methods. Breaking the
acceptance identity via the `m <= U` header — failed at `U >= 32`, forced
at the true `C·N*` scale by (X5-2). Breaking Theorem R via a longer word
with a unique `L`-mer — failed over `1.5M` binary cross-length pairs at
`L = 2` (`h <= 20`) and DNA `h <= 8`. The successful breaks were
statement-level: the census truncation count, the quantifier sentence,
and the finiteness citation.

**Recommended next packet.** (i) A beyond-width-9 studentised check with
uniform `C·N*` noncentrality against class candidates identical at
width 9 — or an exact obstruction at width `L`. (ii) `Psi_Z`
noncentrality outside the identical-9 class for non-spread truths.
(iii) An `O(nL)` decision procedure for `Phi_L`, or proof that Lemma A's
structural conditions decide it. (iv) `U < L` completeness.

**Branch and commit.** `research/506-s50-psound4audit-20261213`
(signed; see branch history).
