# Independent audit: x10-fastlr-506.md (fast pairwise likelihood at `B = L`, #506, exactly `epsilon = 1/20`)

**Date:** 2026-12-24
**Audit target:** `docs/research/x10-fastlr-506.md` (sha256 `e34cf7df...8f5f`) and `docs/research/verify_506_x10_fastlr.py` (sha256 `7d0a6754...a0da`) at commit `2c44c12b92c0473cc9428905551952970ec33c77` (`research/506-s51-fastlr-20261223`), audited on `research/506-s51-fastlraudit-20261223`.
**Context read:** [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2 / speed question (a) scope), [tournament-composition-506.md](tournament-composition-506.md) (Theorem TC, Lemma 1, §4.4(a)), [m2-plugin-506.md](m2-plugin-506.md) (Lemmas 1-2, Theorem P), [tournament-bl-sep-506.md](tournament-bl-sep-506.md) (d1/tau0, Lemmas V1-V2-C, Theorem SEP-TOUR, R-TS-1..7), [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) (SEP*, beta, tau_*, Lemmas V3/S, R-LS-1..8, audited PASS), [m2-gap-map-506.md](m2-gap-map-506.md).
**Model:** `h = L >= 2`; each read is `rot_phi(S)`, `phi` uniform on `Z_L`; each base substituted independently with probability `1/20` (`1/60` to each other base, match `19/20`); `B=L`; estimator receives `n,L,delta` and reads only.
**Auditor:** independent session (clean read of the note/verifier against the model and cited notes; no code shared with the target verifier).

## Method

Re-derived Lemmas 1-5, Proposition 1 and Corollaries 1-2 from the model. Checked the imported SEP/SEP* thresholds and the §4.4(a) two-sided condition against the cited notes. Wrote an independent checker [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py) (stdlib only, no code reuse, exact integer/Fraction/Decimal arithmetic) covering the finite identities, the printed-formula counterexamples, an exact big-integer cyclic convolution, and an exact `L=9` read-law enumeration for the §4.4(a) counterexample. Ran the target verifier default and `--mutate`, the gap-map verifier, and `scripts/check-research-docs.py`.

## Item-by-item verdicts

### 1. Lemma 1 (profile formula) — **PASS**

The conditioning is correct: given rotation `theta`, `P(Y | theta,g)=prod_{j=0}^{L-1} K(g_{j+theta},Y_j)=(19/20)^{M_theta}(1/60)^{L-M_theta}=(1/60)^L*57^{M_theta}` with `57=(19/20)/(1/60)`. Averaging over uniform `theta` gives `P_g(Y)=(1/L)(1/60)^L S_g(Y)`, `S_g(Y)=sum_theta 57^{M_theta(Y,g)}`. The factor `(1/L)(1/60)^L` is positive and cancels in ratios/products, and `log` is strictly increasing on positive reals, so the strict sign of `Lambda(g,g')` is exactly the sign of `Prod_r S_g(Y_r)-Prod_r S_{g'}(Y_r)`, with ties charged against the first word as stated. The integer remark `S_g(Y) < L*57^L` is immediate.

### 2. Lemma 2 / Proposition 1 (cyclic convolution / profile cost) — **PASS after repairs R-FLR-1, R-FLR-2**

Lemma 2's match-count identity is correct: for fixed `j`, `sum_a chi_Y^a(j) eta_g^a(j+theta)=1[Y_j==g_{j+theta}]`, summing over `j` gives `M_theta(Y,g)`.

**R-FLR-1 (repaired).** The printed convolution orientation was wrong. With the note's convention `(f*h)(t)=sum_j f(j)h((t-j) mod L)` and `tilde eta_g^a(m)=eta_g^a((-m) mod L)`, one gets `(chi_Y^a * tilde eta_g^a)(theta)=sum_j chi_Y^a(j) eta_g^a(j+theta)=M_theta` contribution? No: `sum_j chi_Y^a(j) eta_g^a(j+theta)` is the cross-correlation; substituting $k=j+\theta$ gives $\sum_k chi_Y^a(k-\theta)eta_g^a(k)=(tilde chi_Y^a * eta_g^a)(theta)$. The originally printed form gives `sum_a (chi_Y^a * tilde eta_g^a)(theta)=M_{-theta}(Y,g)`. Counterexample (exact): `L=4, Y=AACC, g=ACCA`, profile `M=(2,0,2,4)`, but the printed `tilde eta` convolution returns `(2,4,2,0)` i.e. `M_{-theta}` (in particular theta=1 gives 4 while `M_1=0`). Repaired by reversing `chi` (`tilde chi(m)=chi(-m)`, `M_theta=sum_a (tilde chi_Y^a * eta_g^a)(theta)`) and stating the `M_{-theta}` identity explicitly. The sign/profile value is unchanged by this orientation error, but the formula was mathematically wrong.

**R-FLR-2 (repaired).** The profile stage is `O(L log L)` word operations for four exact integer length-`L` cyclic convolutions (`M_theta <= L` fits in `Theta(log(L+2))` bits; NTT/CRT/exact FFT is fine). But the original text silently folded two big-integer costs into "exact comparison": (i) `S_g(Y)=sum_theta 57^{M_theta}` uses values `57^M` of `Theta(L)` bits (not `O(log(nL))` words), so a power table / Horner accumulation costs `O(L)` big-integer operations = `O(L^2/w)` word operations, not `O(L log L)`; (ii) comparing two `n`-read products is comparison of `O(nL)`-bit integers, not shown `O(nL)` in the word-RAM model. The note now separates profile / `S` accumulation / product comparison and states "no `O(nL)` word-RAM bound claimed".

### 3. Lemmas 4-5 / Corollaries 1-2 (periodic-defect decomposition) — **PASS after repairs R-FLR-3..R-FLR-7**

**R-FLR-3 (repaired).** Lemma 4 used `p_{r+(theta mod q)}` in the displayed formula while the proof/indexing requires `p_{(r+theta) mod q}` (a period-`q` word indexed mod `q`); when `q=L` the old form can address `r+theta >= q`. Repaired to `p_{(r+theta) mod q}` throughout.

**R-FLR-4 (repaired, substantive).** Lemma 5 as printed is false. It summed the defect difference over `j in D(g,p)` but used `g_{j+theta},p_{j+theta}` at those read positions; the defect set is `D(g,p)={i : g_i != p_i}` in candidate coordinates, so the correct read-position condition is `(j+theta) mod L in D(g,p)` (equivalently `i in D(g,p)`, `j=i-theta`). Counterexample (exact): `L=4, p=AAAA, g=CAAA` (`D={0}`), `Y=AAAA, theta=1` gives `M_1(Y,p)=4`, `M_1(Y,g)=3`, but the printed old sum is `0` (it tests `j=0`); the repaired sum is `-1`. The bound `|Delta_theta|<=d(g,p)` and `O(d)` cost are unchanged. The proof now states the reindexing explicitly.

**R-FLR-5 (repaired).** Corollary 1 claimed "accumulate `57^{...}` in `O(1)` integer additions/multiplications-by-57 steps" and "Total `O(L + q|Sigma| + dL)` word operations ... plus exact big-integer accumulation" but the text was internally inconsistent (the O(1)/word-op claim conflicts with Theta(L)-bit values). Repaired to the same three-component accounting as Proposition 1.

**R-FLR-6 (repaired).** Lemma 4/Corollary 1 claimed `O(L + q|Sigma|)` for the background table. Building `c_{r,a}` is `O(L)`, but evaluating `B_p(Y,t)=sum_{r=0}^{q-1} c_{r,p_{(r+t) mod q}}` for all `t=0..q-1` is `q^2` direct lookups (not `q|Sigma|`); equivalently `O(|Sigma| q log q)` by four length-`q` cyclic convolutions. Repaired in Lemma 4, Corollary 1, Proposition 2, summary and ledger. The exponent-profile `O(nL)` condition becomes `d+d'=O(1)` and `q=O(sqrt(L))` (direct) or `q=O(L/log L)` (convolution).

**R-FLR-7 (repaired).** The plain summary said "O(d) per rotation, O(q*d) per read over the q phases" and the body also implied q-phase evaluation; but `Delta_theta` is not `q`-periodic in `theta` (it depends on which read positions `j` satisfy `(j+theta) in D`), so all `L` rotations are scanned: `O(dL)` per read. Repaired in summary, Corollary 1 and Proposition 2.

### 4. Imported SEP consequence / §4.4(a) — **PASS after repairs R-FLR-8, R-FLR-9**

The imported SEP thresholds/definitions match the cited notes: `d_1(L)=ceil(sqrt(L ln(4L+4)/0.4355))`, `tau_0(L)=d_1(L)+ceil(ln(8L)/1.255)` (tournament-bl-sep-506), and SEP is the distance-or-separated class of distinct rotation classes. Lemma C / Theorem SEP-TOUR are correctly cited as the source of the `exp(-0.0162 m_1) <= delta/(4k)` majority-vote bound and the tournament cost claim.

**R-FLR-8 (repaired).** The original item 1 claimed a "valid two-sided test in the form allowed by §4.4(a)". That is not established and is false for the majority-vote form. §4.4(a) requires `Pr_g[phi=0]+Pr_{g'}[phi=1] <= C' sum_y min(P_g^m,P_{g'}^m)` at `m=n/C''` reads for absolute constants `C',C''`. For the explicit SEP pair `L=9, g=ACACACACA, g'=GGGGGGGGT` (primitive, `d=9=d_1(9)`, so SEP; `tau_0(9)=13`), exact enumeration over all `4^9` reads gives `rho=sum_Y min(P_g,P_{g'}) = 492173569008/(9*60^9)=5.426433989673831e-06`, `p_g=1.011248459766994e-06`, `p_{g'}=6.078502049873304e-06`, and `4 p_g (1-p_g) > rho^2` holds (and likewise for `g'`), while at `m=200` the majority-vote error lower bound `C(200,101)p_g^101(1-p_g)^99` exceeds `10^506.54 * rho^200`. Therefore no absolute `C'` works. The note now states the imported SEPTOUR fact only and gives this counterexample/remark; it does not claim the §4.4(a) constant-factor-Bayes form.

**R-FLR-9 (repaired).** The audited/merged [tournament-bl-logsep-506.md](tournament-bl-logsep-506.md) strengthens SEP to SEP* (computable `beta^ <= 0.405`, `beta=sum_theta f^{e_theta}`, `f=(sqrt(57)+1)/30`, `beta<=0.41` for SEP*) with `tau_*(L)=ceil((ln(2.5L)+ln(8.7L))/1.255)=Theta(ln L)` and proves SEP ⊂ SEP*. The open remainder is therefore non-SEP* pairs: `beta>0.40`, both words `tau_*(L)`-near-periodic and `d(g,g') < ln(L/0.40)/1.255 = O(ln L)` (Lemma S). Updated §6, summary, ledger, and "what remains open"; O(nL) exact sign / two-sided guarantee remains OPEN.

### 5. Scope / honesty — **PASS**

The note keeps the scope lock (`epsilon=1/20`, `B=L=h`, primitive circular singleton own-length L-spectrum fibre truths, reads are noisy rotations, estimator receives `n,L,delta,reads` only). It does not claim milestone 2, does not discharge `(P-sound)`, does not claim a leaf label change, and does not claim worst-case `O(nL)`. The repaired text explicitly separates profile-stage cost from big-integer accumulation/product comparison and keeps the §4.4(a) gap open. No `axiom`/`sorry`/`admit` and no Lean change.

### 6. Verifier — **PASS after repairs R-FLR-10**

Target verifier `verify_506_x10_fastlr.py` default: `OK: 29433 exact checks passed (A=4468 B=9007 C=976 D=9621 E=4472 F=889)` (1.14s). `--mutate`: `OK: 10/10 semantic mutations caught` (1.20s).

**R-FLR-10 (repaired).** The original verifier had these weaknesses: (A) compared `S` to the direct position-product sum but not to the channel definition with `K(a,a)=19/20, K(a,b)=1/60` as Fractions and did not test ratio cancellation/tie convention; (B) implemented the identity as a direct `O(L^2)` double sum and did not test the cyclic-convolution orientation / `M_{-theta}` counterexample; (C) had tautological `S2==S`/`rksum` dead code and a weak tail loop; (D) used a formula equivalent to the corrected defect form but never checked the printed old form was false (and sampled only `theta%q` backgrounds indirectly), plus contained `or True` and a dead loop; (E) "exhaustive tiny" covered only the first 8 words; (F) self-consistency only and did not require a real `tau_0`-separated witness. Mutations did not cover convolution orientation or the printed Lemma 5 bug. Repaired by: exact Fraction channel checks + tie/sign in A; repaired convolution orientation plus old-form `M_{-theta}` counterexample in B; exact dominance/tail checks in C; old-printed-form counterexample plus corrected defect identity/background residue indexing/Corollary 2 in D; exhaustive ordered-pair sign checks for `L=2,3` and Fraction-channel sign in E; explicit `L=36` `tau_0`-separated witness in F; and 10 semantic mutations including base, convolution orientation, off-by-one, background mod-q indexing, old Lemma 5 index, defect sign, linear-sum sign, tail missing-L, sign reversal, and SEP ignoring self-separation.

Independent audit checker [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py) (stdlib only, no code reuse): `OK: 93288 independent audit checks passed` with `[A] 8818 [B] 13198 [C] 13505 [D] 57634 [E] 133`, including the `L=9` SEP pair `rho=5.426434e-06, p_g=1.011248e-06, p_g'=6.078502e-06, log10(ratio(m=200))=506.54` (0.84s).

## Required checks

- `python3 docs/research/verify_506_x10_fastlr.py`: PASS (`29433` checks).
- `python3 docs/research/verify_506_x10_fastlr.py --mutate`: PASS (`10/10`).
- `python3 -I docs/research/verify_506_x10_fastlr_audit.py`: PASS (`93288` checks).
- `python3 docs/research/verify_506_m2_gap_map.py`: `OK: 1773 gap-map checks passed`.
- `python3 scripts/check-research-docs.py`: `research documentation integrity checks passed`.

## Scope statement

This audit does not claim milestone 2, does not discharge `(P-sound)`, does not change any leaf label, and does not claim a worst-case `O(nL)` exact-sign / two-sided test. It repairs the note/verifier to make the proved profile/decomposition claims mathematically correct, makes the big-integer cost accounting explicit, and records the remaining §4.4(a) gap as open (now narrowed to non-SEP* close log-near-periodic pairs by the audited log-separation note).

## Ledger

**Question:** Is the `x10-fastlr-506` `B=L` fast-pairwise-likelihood note mathematically correct and honest about scope/cost?

**Result:** PASS with repairs R-FLR-1..R-FLR-10 applied on this audit branch. Lemma 1 and the Lemma 2/3 identities are correct after orientation/cost repairs; Lemma 5 as originally printed is false (repaired) and the background/defect cost accounting is corrected; the imported SEP majority-vote fact is real but is not a §4.4(a) constant-factor-Bayes test (explicit `L=9` counterexample); the open remainder is narrowed to non-SEP* pairs (`beta>0.40`, `tau_*(L)=Theta(ln L)`-near-periodic). The worst-case `O(nL)` exact-sign / two-sided guarantee remains OPEN.

**Epistemic class:** audited elementary identities/cost accounting + exact finite checks/counterexamples; imported SEP/SEP* theorems cited; open remainder unchanged in status (OPEN).

**Assumptions:** scope lock; exactly `epsilon=1/20`; `B=L=h`; reads are noisy rotations; word-RAM profile stage and separate exact big-integer `S`/product comparison; imported SEP/SEP* theorems as cited.

**Evidence:** repaired [x10-fastlr-506.md](x10-fastlr-506.md); repaired [verify_506_x10_fastlr.py](verify_506_x10_fastlr.py); independent [verify_506_x10_fastlr_audit.py](verify_506_x10_fastlr_audit.py); target/audit/gap-map/doc checks listed above.

**Failed approaches:** the original `tilde eta` convolution orientation gave `M_{-theta}` (not `M_theta`); the original Lemma 5 defect index gave a wrong `Delta_1=0` on an explicit counterexample; the original `O(L+q|Sigma|)` / `O(q*d)` / "O(1) 57-power steps" cost claims were not word-RAM-correct; the majority-vote SEP test does not satisfy §4.4(a).

**Recommended next packet:** attack the non-SEP* close log-near-periodic case (`beta>0.40`, both words `tau_*(L)`-near-periodic, `d=O(ln L)`) by combining the repaired periodic-defect decomposition with the log-near-period structure / coset walk, aiming for an `O(nL)` exponent-profile method plus an exact sign or a Theorem-TC-compatible two-sided test; handle near-squares separately.

Overall for merge into `optimal-noisy`: **PASS with repairs R-FLR-1..R-FLR-10 (applied on this audit branch); O(nL) fast pairwise likelihood stays OPEN**
