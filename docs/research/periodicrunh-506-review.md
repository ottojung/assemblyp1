# Independent audit: periodicrunh-506.md

Audit target: `docs/research/periodicrunh-506.md` on
`origin/research/506-s51-periodicrunh4-20261225` (commit `34123e23`,
`Add periodicrunh-506: CRT/grouped-lag partial step and variance obstruction (#506)`).
Target verifier: `scripts/verify_506_periodicrunh.py` (from the same commit).
Audit branch: `research/506-s51-periodicrunhaudit-20261226` (base `origin/optimal-noisy` at `1fe7df28`).
Scope lock: `docs/research/joint-input-linear-goal-506.md` (issue #506, milestone 2, exactly `epsilon = 1/20`).

This audit does **not** claim milestone 2 completion. Source facts, proofs, finite
computations and judgements are kept distinct.

## Overall verdict

**PASS with repairs (R-PH-1..R-PH-5).** The note's negative obstruction is
**directionally valid as a variance/SNR obstruction**: grouping `Theta(L/q)` lags
inflates null variance to `Theta(L^2 s0^2/q)` (ALV order), so detecting a constant
mean excess in one residue class at the `X5(3)` read budget forces `q` to be
`Omega(L/ln L)`, which destroys the intended `O(nL)` grouped-cost advantage.
However, the note has concrete mathematical errors in the variance/mean proof text
and its "precise" variance bounds are false; the verifier checks only arithmetic
identities implied by the note's formulas and misses these errors. No milestone-2
claim is made by the note and none is made here.

## Per-item verdicts

1. **Lemma GROUP variance formula — FAIL as written (R-PH-1).** The Theta claim
   `Var_null(G_{q,a}) = Theta(L^2 s0^2 / q)` is directionally right, but the note's
   "Precisely, `L^2 s0^2 / q <= Var_null(G_{q,a}) <= 2 L^2 s0^2 / q`" is false in
   general. Counterexample (exact, ALV): `L=10, q=3, a=0`, `D={3,6,9}`, `M=3`,
   no self-paired lag, no opposite pair inside `D` (`6 = -4 mod 10` not in `D`),
   so `Var = L*s0^2*(M+delta+2p) = 30*s0^2 = 0.089199...`, but the note's lower
   bound is `L^2*s0^2/q = 100*s0^2/3 = 0.099110...` (`30 < 100/3`). The correct
   exact formula from ALV is `Var_null(G_{q,a}) = L*s0^2*(M + delta + 2p(D))`,
   where `M=|D|`, `delta=1` iff `L/2 in D` (even `L`) else `0`, and `p(D)` is the
   number of unordered opposite pairs `{d,-d} subset D`, `d!=-d`; hence
   `M*L*s0^2 <= Var <= 2*M*L*s0^2` and, since `M in {floor(L/q), ceil(L/q)}` up
   to the `d!=0` exclusion, `Var = Theta(L^2*s0^2/q)`.

2. **Lemma GROUP mean structure — FAIL as written (R-PH-2).** The note says
   `E[G_{q,a} | R] = [a ≡ d0 (mod q)]` (plus the null mean `0`) and then caveats
   only `±d0`. This is wrong for general UD defect sets: UD means some lag `d0`
   has `c_P(d0)=1`, not that only `±d0` do. Counterexample: `P={0,1,3}`, `L=11`
   (UD, since `c_P(1)=1`) has `c_P(d)=1` for `d in {1,2,3,8,9,10}` and `0`
   otherwise; for modulus `q=3` the class means are
   `sum_{d≡a (3)} c_P(d) = 2` for every class `a=0,1,2`. Therefore grouped means
   can collide across residue classes. This does **not** repair the route (it
   makes isolating `d0 mod q` harder), but the proof text must not claim
   "others have mean 0".

3. **Lemma GROUP cost proof — REPAIR NEEDED (R-PH-3).** The cost paragraph is
   internally confused: it gives an `O(L*L/q)` naive count, then an incomplete
   "concretely..." sentence ending with a question mark, then a `[judgement]`
   disclaimer. Lemma GROUP is labelled `[proved]` overall, which is too strong for
   this part. The intended claim may be true for fixed `(q,a)` by precomputing the
   strided class sum `S_{q,a}(t)=sum_r chi_{t+a+q*r}` for one representative and
   shifting / or by one pass accumulating `chi_j*S_{q,a}(j)` after an `O(L)` class
   precomputation per `(q,a)`, but the note does not give a correct algorithm.
   Suggested repair: relabel cost as `[judgement]` (or prove it with an explicit
   algorithm), and remove the question-mark sentence.

4. **Proposition CRT — PASS (arithmetic/work, conditional).** Given identified
   containing classes, CRT recovery and work accounting
   `O((sum q_i)L)=O(L (log L)^2)` for the first primes up to `Theta(log L)` are
   correct. The proposition is explicitly conditional on class identification,
   which is the right scope.

5. **Proposition VAR / obstruction — PASS WITH REPAIRS (R-PH-4).** The asymptotic
   obstruction is valid: for a class with constant excess mean over a null of
   variance `Theta(L^2*s0^2/q)`, `r` reads give SNR `Theta(r*q/(L^2*s0^2))`; with
   `r=Theta(L(u+ln L))` this is `Theta(q*(u+ln L)/L)`, so detecting a
   `2 ln q`-scale peak needs `q/ln q = Omega(L/(u+ln L))`, hence
   `q = Omega(L ln ln L / (u+ln L))` (and in particular `q >> 1`), while per
   modulus the note's stated cost is `O(qL)`. Therefore only `q=O(1)` is
   affordable under an `O(L)`-per-read/`O(L)`-per-modulus budget, giving
   SNR `O((u+ln L)/L)=o(1)`. This supports the negative obstruction. Repairs
   needed: (a) use the correct ALV variance scale/bounds; (b) do not assume
   non-containing classes have mean 0 unless restricting to a certified UD-unique
   difference profile; (c) mark the `2 ln q` max-Gaussian threshold as standard
   heuristic/lemma-needed, not silently "proved" by arithmetic alone; (d) the
   displayed `q = Theta(L)` should be softened to `q = Omega(L/(u+ln L) * ln q)`
   / `q >= c L ln ln L / (u+ln L)` (same obstruction conclusion).

6. **Scope/claims — PASS.** The note states no impossibility theorem, no
   milestone-2 claim, no change to SNC/map, no `h!=L`, no other noise rates, and
   no closure of the placement-free proposer problem. Labels are present, but
   R-PH-1..R-PH-4 require downgrading/correcting some `[proved]` text.

7. **Verifier — PASS WITH REPAIRS (R-PH-5).** `python3 -I scripts/verify_506_periodicrunh.py`
   prints `OK` (exit 0) and `--mutate` fails (exit 1). The checks are real
   arithmetic checks, but they do not test Lemma GROUP's variance formula, do not
   test mean structure, and do not detect R-PH-1/R-PH-2. They also use
   `n_reads = L*(u+ln L)` (dropping the `X5(3)` constant) which is harmless for the
   obstruction direction but should be stated.

## Evidence

- Target note inspected from `34123e23:docs/research/periodicrunh-506.md`.
- Target verifier inspected and run from `34123e23:scripts/verify_506_periodicrunh.py`:
  - `python3 -I /tmp/opencode/audit/verify_506_periodicrunh.py` -> `OK: all checks passed` (exit 0).
  - `python3 -I /tmp/opencode/audit/verify_506_periodicrunh.py --mutate` -> `FAIL:` (exit 1).
- Independent audit verifier added: `scripts/verify_506_periodicrunh_audit.py`
  - `python3 -I scripts/verify_506_periodicrunh_audit.py` -> `OK: all periodicrunh audit checks passed`.
  - `python3 -I scripts/verify_506_periodicrunh_audit.py --mutate` -> exit 1.
- `python3 scripts/check-research-docs.py` -> `research documentation integrity checks passed`.

## Suggested repairs (precise)

- **R-PH-1 (Lemma GROUP variance):** replace
  `Precisely, L^2 s0^2 / q <= Var_null(G_{q,a}) <= 2 L^2 s0^2 / q.` with
  `Precisely, by Lemma ALV (spread-nearl-506), for D_{q,a}={d!=0 : d≡a (mod q)},
  M=|D_{q,a}|, delta=[L even and L/2 in D_{q,a}], p=|{{d,-d} subset D_{q,a}}|,`
  `Var_null(G_{q,a}) = L*s0^2*(M + delta + 2p), hence M*L*s0^2 <= Var_null(G_{q,a}) <= 2*M*L*s0^2.`
  `Since M = L/q + O(1), this is Theta(L^2*s0^2/q).`
- **R-PH-2 (mean):** replace `E[G_{q,a} | R] = [a ≡ d0 (mod q)] ... others mean 0`
  with `E[G_{q,a} | R] = sum_{d in D_{q,a}} c_P(d)` (null mean 0). Note that UD gives
  `c_P(d0)=c_P(-d0)=1` but does not exclude other lags with `c_P(d)=1`; therefore
  class means may collide and the obstruction should be stated as a variance/SNR
  obstruction for detecting an O(1) excess, not as a clean unique-mean fingerprint.
- **R-PH-3 (cost):** delete the question-mark sentence and either give an explicit
  `O(L)`-per-(q,a) algorithm (precompute class sums `S_{q,a}(j)=sum_{r>=0} chi_{j+a+rq}` by
  one strided pass, then `G_{q,a}=sum_j chi_j*S_{q,a}(j)` in one pass; total `O(L)` per
  class, `O(qL)` per modulus) or mark the cost claim `[judgement]`.
- **R-PH-4 (Proposition VAR):** restate the detection condition as
  `r * Delta_a^2 / Var_null(G_{q,a}) >= c log q` for an excess `Delta_a=E[G_{q,a}|R]-E[G_{q,a}|null]`;
  with `Delta_a=O(1)` and `Var_null=Theta(L^2*s0^2/q)` this gives
  `q >= c' * L * ln q / (u+ln L)`, hence `q = Omega(L ln ln L/(u+ln L))`, not
  `q=Theta(L)` as an exact threshold. Keep the conclusion: `O(L)` affordable work
  gives `q=O(1)` and SNR `O((u+ln L)/L)=o(1)`.
- **R-PH-5 (verifier):** add a finite ALV exact-form check on small `(L,q,a)` cases
  and a counterexample check for the old precise bound / mean-collision example
  (implemented in `scripts/verify_506_periodicrunh_audit.py`).

## Recommended next packet

Audit/fix R-PH-1..R-PH-5 on the target note, then reassess whether the corrected
variance/SNR obstruction closes only this grouped-lag route (as currently) or needs
a sharper statement; separately continue the `O(L)` all-lag primitive /
variance-reduction fronts named by the note.
