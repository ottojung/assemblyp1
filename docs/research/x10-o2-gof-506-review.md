# Audit: O2 A-line `(nA,nC)`-histogram GOF + 1-mer-mean no-go (x10-o2-gof-506, E13/O2)

**Audit target.** `origin/research/506-s51-o2gof-20261224` at
`47bc5fce5e3b9439fc9d309a086f7dc6843bfcbf`:
`docs/research/x10-o2-gof-506.md` and `docs/research/verify_506_x10_o2_gof.py`.
This audit was performed from scratch (no shared code with the packet
verifier). The note is read against the scope lock, the repaired/audited
imports, and the controlling gap-map entry E13.

**Scope lock (reproduced).** Milestone 2, exactly `epsilon = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1` (including
preprocessing and output). O2 is the A-line GOF branch for the open middle
band `R2_open`; full `(P-complete) + (P-sound) + certificate + O(nL)` is
required for closure.

## 0. Verdicts

| Item | Verdict | Repair |
|---|---:|---|
| 1. Main claims mathematically correct; any (P-sound)/(P-complete)/certificate/runtime claim actually proved at stated scope | **PASS with repairs** | R-O2GOF-1 |
| 2. m-fold family / audited adversarial instances handled correctly if claimed | **PASS** | — |
| 3. Finite computation/verifier claims correct and pinned/non-vacuous | **PASS** | — |
| 4. Scope/honesty: O2/E13 remains OPEN unless full package genuinely proved (not); no milestone closure; exactly epsilon=1/20 only; no new axiom/sorry/admit | **PASS** | — |
| 5. Verifier: target verifier rerun confirms; independent audit verifier provided | **PASS** | — |

## 1. Main claims (R-O2GOF-1)

**R-O2GOF-1 (applied). Theorem 4.2 used a 4-letter projection that the
`(nA,nC)` histogram cannot observe, and stated an over-optimistic constant.**
The target proof summed `|hat mu_a - mu_h(a)| <= L*||N/n-H_{q_h}||_1` over
`a in {A,C,G,T}` to get `||hat mu-mu_h||_1 <= 4L*||N/n-H_{q_h}||_1`. This is
not justified: `N(a,c)/n` is the `(nA,nC)` marginal, so `hat mu_A, hat mu_C`
are observed but `hat mu_G, hat mu_T` are not separately observed (only
`hat mu_G + hat mu_T = L - hat mu_A - hat mu_C` is). The proof therefore did
not legitimately connect the 4-letter mean gap to the observed histogram.

*Repair (applied in the note).* Use the observable (A,C) projection
`Delta_AC(S,h) := |(K(f_S-f_h))_A| + |(K(f_S-f_h))_C| =
(14/15)(|f_S(A)-f_h(A)| + |f_S(C)-f_h(C)|)`. Since `f_h(G)=f_h(T)=0` and
`f_S(G),f_S(T) >= 0`, one has `f_S != f_h` iff `(f_S(A),f_S(C)) !=
(f_h(A),f_h(C))` iff `Delta_AC(S,h) > 0` (and the 4-letter gap satisfies
`Delta_mu(S,h) <= 2*Delta_AC(S,h)`). The corrected bound is
`L*Delta_AC(S,h) <= 2L*||N/n-H_{q_h}||_1 + 4L*tau` on the S-concentration
event, hence `D = (1/2)||N/n-H_{q_h}||_1 >= Delta_AC(S,cap)/4 - tau`, so the
acceptance threshold is `Delta_AC(S,cap) > 8*tau` (not `4*tau` on
`Delta_mu`). The qualitative conclusion is unchanged and is stronger in the
right place: the test's observable coordinates are exactly the ones used.
The audited-pair gap is reported as `Delta_AC(S_L,cap) >=
(14/15)(f_S(G)+f_S(T)) > 0`.

*Independent confirmation.* `verify_506_x10_o2_gof_audit.py` checks the
(A,C)-projection identity, the `Delta_mu <= 2*Delta_AC` relation, the
equivalence `Delta_AC>0 iff f_S!=f_h`, the histogram-to-mean projection
`|mu_S(a)-mu_h(a)| <= L*||mS-mh||_1` for `a in {A,C}`, and a cancellation
case where `Delta_mu == Delta_AC` (so the target's `Delta_mu/2` factor would
have been too optimistic relative to `Delta_AC/4`).

**Proposition 2.2 (1-mer mean identity / A-line identification).** Correct.
`E_S[n_a]=L (K_mat f_S)_a` is the standard one-read averaging identity; the
audit recomputes it exactly for 6 words, `L=2,3,4`, all letters. `K_mat` is
invertible (`(Kf)_a = 1/60 + (14/15)f_a`, eigenvalues `1,14/15`) and
`f_S=f_h` is equivalent to the A,C-only / `m` C's / length `m h` condition.
Part (3) uses the audited q-injectivity on `C_506` (R-O2QE-1) and the
G/T-exchange symmetry of A,C-only laws; this is correctly scoped (it does
not claim pointwise count-sufficiency for general A,C-only genomes). The
packet's verifier already covers the mean identity, G/T invariance, and the
A-line count-only sanity.

**Definition 3.1 (test G_A).** Correct as a test specification. It uses only
`n,L,u,Y_1,...,Y_n` (no `h`, no `B`). The scan is one pass `O(nL)` with
`O(L^2)` integer counters (support `(L+1)(L+2)/2`). The model marginal is
the closed form `H_P(a,c)(1+(56*c-(56/57)*a)/h_hat)`; the audit and the
target verifier both check it against brute force on small cases. The
profile maximizer inherits the hacoverage caveat (sign evaluations
`O(min(n,L^2)log(nL))`, exact big-integer comparison is not a bounded-word
operation); the note states this caveat explicitly, consistent with
R-O2HC-1..6 / the hacoverage note.

**Theorem 4.1 (A-line null acceptance).** Correct. For `E1` (profile
correctness) it cites hacoverage Theorem 3.1 (R-O2HC-1..5) at
`C_A=2^27=C_G`. For `E2` (histogram concentration) it uses
`E||N/n-H||_1 <= sqrt(k/n)` (Cauchy-Schwarz) and McDiarmid with Lipschitz
constant `2/n`, giving `Pr[||N/n-H||_1 >= sqrt(k/n)+r] <= exp(-n r^2/2)` and
`r=sqrt(2 u ln 2/n)` yields `2^-u`; this is an algebraic identity and needs
no extra n lower bound beyond `n>=1`. The union bound gives `2^{1-u}`. The
argument is a null-acceptance/`h`-correctness statement, not a Definition-P
verified-certificate claim; the note says so.

**Proposition 5.1 (1-mer-mean-only interface no-go).** Correct and properly
scoped. It proves only an interface obstruction: a test depending only on
the empirical 1-mer mean sees `E_S[m_hat]=E_{q_h}[m_hat]` whenever
`f_S=f_h`, and the m-fold family `A^{mh-m}C^m` is in this blind class. It
does not claim a total-variation lower bound for all `O(nL)` algorithms, and
the note explicitly states that stronger statistics (e.g. the full
`(nA,nC)` histogram) may separate the family.

**No hidden (P-sound)/(P-complete)/certificate/runtime overclaim.** The note
states "No full `(P-complete) + (P-sound) + certificate + O(nL)` package is
constructed"; the verdict table marks full soundness as NO/PARTIAL and full
package as NO; Theorem 4.1 is named "partial"; Theorem 4.2 is soundness only
against 1-mer-mismatched truths; Section 6 lists non-claims. This matches
the actual content.

## 2. m-fold family / audited adversarial instances

PASS. The required m-fold family `A^{mh-m}C^m` is handled on both sides:
Proposition 2.2/5.1 proves it is 1-mer-mean-matched to `q_h` (the interface
no-go applies), and Proposition 5.2 / the verifier give exact finite
separation of the full `(nA,nC)` marginal in the checked primitive instances
(`(L,h,m) in {2,3,4}x{L+1,..,7}x{2,3}`, `10` primitive separated cases). The
imprimitive repetition `(A^{h-1}C)^m` is correctly identified as having the
same read law as `q_h` and is not used as a C_506 counterexample. The audited
pair `S_L,T_L` is represented by a small structural analogue with the same
1-mer property (contains G,T; same 1-mer multiset within the pair; different
from every A-line composition), which is sufficient for the 1-mer-mismatch
claim made here. The note does not claim the analogue is the literal
`L=400,h=1200` pair; the structural property used is the 1-mer composition.

## 3. Finite computation / verifier

PASS. The target verifier reruns cleanly:

```text
verify_506_x10_o2_gof.py: OK
checks=1991
elapsed_s=0.404
peak_rss_kb=12136
TOTAL=1991
```

The total is pinned (`expected = 1991`). The checks are exact
integer/`Fraction` arithmetic, no floating point in assertions, no
randomness. They are non-vacuous for the finite claims: K-matrix identity,
1-mer mean identity over concrete words/read lengths, G/T-exchange
invariance and A-line count-only sanity, 1-mer mismatch for a mixed word,
m-fold 1-mer match + `(nA,nC)` marginal separation + periodic-repetition
equality, audited-pair analogue mismatch, model-marginal closed form, and
semantic mutations. The verifier does not claim to prove the asymptotic
Theorem 4.1/4.2 probability bounds (those are mathematical arguments in the
note), which is the right separation.

## 4. Scope / honesty

PASS. The note keeps `epsilon = 1/20` only (`K(a,a)=19/20`, `K(a,b)=1/60`),
does not claim milestone 2, does not change X8'/O2 status, and contains no
Lean/axiom/sorry/admit claim. It explicitly states "No full `(P-complete)` +
`(P-sound)` + certificate + O(nL)` package is constructed; `O2`/`E13`,
`(SUP')`, `X8'` and milestone 2 remain open" and repeats the non-claims in
Sections 0 and 6. Boundary 5.3 is the right open object. No label upgrade.

## 5. Independent audit verifier

`docs/research/verify_506_x10_o2_gof_audit.py` (stdlib only, no shared code,
exact Fraction arithmetic, <1 s, ~12 MB) confirms: K-matrix affine action and
row sums; Lemma 2.1 mean identity on an independent word set; Proposition
2.2 (A,C)-projection equivalence; the corrected Theorem 4.2 projection
algebra (`Delta_mu <= 2*Delta_AC`, equivalence, concentration-to-gap
inequality, cancellation case showing the old factor is too optimistic);
Theorem 4.1 McDiarmid/L1 algebraic constants; m-fold exact separation;
audited-pair analogue gap; model-marginal formula; mutation checks.
Result: `1078` checks, `OK`.

## Remaining risk / not claimed

- Full `(P-sound)` for A-line GOF against all `C_506 \ H_A` is OPEN.
- Uniform power for 1-mer-mean-matched primitive A,C-only m-C words is OPEN
  (Boundary 5.3).
- No Definition-P certificate/verifier packaging is built.
- No O2/E13/X8'/(SUP')/milestone-2 closure.
- Theorem 4.2 gives a sufficient condition (`Delta_AC > 8*tau`), not a
  necessary-and-sufficient decision rule; it is intentionally a partial
  soundness statement.

Overall for merge into `optimal-noisy`: **PASS with repairs R-O2GOF-1 (applied). O2/E13 stays OPEN; no full (P-complete)+(P-sound)+certificate+O(nL) package; no milestone-2 closure; exactly epsilon=1/20.**
