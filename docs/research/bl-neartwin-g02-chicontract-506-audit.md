# Audit: `bl-neartwin-g02-chicontract-506` (506, exactly `epsilon = 1/20`)

Status: **independent audit note (PASS with repairs).** Session 51, 2026-12-29, branch `research/506-s51-bl-neartwin-g02-chicontract-audit-20261229`, based on target commit `e0cb244c7852e7338f7da214e1de51295449e2e7` (`research/506-s51-bl-neartwin-g02-chicontract-20261229`). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 1. Target and setup

- Fetched `origin/research/506-s51-bl-neartwin-g02-chicontract-20261229`; verified `FETCH_HEAD = e0cb244c7852e7338f7da214e1de51295449e2e7`.
- Audited files: [bl-neartwin-g02-chicontract-506.md](bl-neartwin-g02-chicontract-506.md), [verify_506_bl_neartwin_g02_chicontract.py](verify_506_bl_neartwin_g02_chicontract.py).
- Context notes read: [bl-neartwin-g02-channel-506.md](bl-neartwin-g02-channel-506.md), [bl-neartwin-g02-largeB-506.md](bl-neartwin-g02-largeB-506.md), [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md).

## 2. Commands run

| Command | Result |
|---|---|
| `python3 -I docs/research/verify_506_bl_neartwin_g02_chicontract.py` | `OK` (table reproduced below) |
| `python3 -I docs/research/verify_506_bl_neartwin_g02_chicontract.py --mutate` | `MUTATION FAIL`, exit 1 (expected; kappa perturbed) |
| `python3 scripts/check-research-docs.py` | `research documentation integrity checks passed` |

Verifier output (key lines):
- Full cases: (3,24) ratio 0.816398, (4,24) 0.857491, (4,32) 0.827929, (5,40) 0.840746.
- A-count-only: (4,24) 0.757000, (4,32) 0.694692, (5,40) 0.685273, (6,48) 0.685070, (8,64) 0.695347.
- Crossing: `kappa = 3.162902129E-9`, `B_cross = 6.1952*L/kappa = 5.876122E+18`, `2^62 < B_cross < 2^63`.
- B=2^63/2^64/2^20000: `ac_lower < threshold` and `clean_upper > threshold` in all three; `clean_upper/threshold = 1.264661E+9`.

## 3. Checklist

- [x] **Scope lock respected.** Exactly `epsilon=1/20` throughout (`lambda=14/15`, `P_same=57/60`, `P_other=1/60`). No other noise rate. B/L regime and unknown-length/singleton-fibre/circular/primitive framing match the scope lock and referenced notes.
- [x] **No closure / no near-twin certificate claim.** The note explicitly states "no large-`L`/large-`B` constant-factor proof", "no proof or refutation of the near-twin inequality...", "no closure of the `B>L` residual, no closure of milestone 2, no general lower bound", and "clean upper bound ... cannot certify near-twin-ness". No confirmed residual member is claimed.
- [x] **Constants/arithmetic checked.** `lambda=1-4*epsilon/3=14/15`; `P_same=lambda+(1-lambda)/4=57/60`; `P_other=1/60`. `C=3e14`, `v5=45472/855`, `c_B=ln2/(684*v5)`, `kappa=18.08/(C*c_B)` gives `3.1629e-9` (matches). `kappa/4 ~ 7.907e-10` and `4/kappa ~ 1.264661e9` match the note's `7.91e-10` / `1.26e9`.
- [x] **Family structure algebra checked.** For `S=A^(B/2+1)C^(B/2-3)`, `g=A^(B/2-1)C^(B/2-5)`, `h=B-2`, `h'=B-6`: `h-h'=4`, `p-p'=2`, `q-q'=2`, `prod=h*h'=2*lcm`. The D-coefficient identities are correct: `((p-L+1)*h'-(p'-L+1)*h)=4L-12`, `((q-L+1)*h'-(q'-L+1)*h)=4L+4`, mixed coefficient `h'-h=-4`, sum zero. TV numerator `8L-8` gives `TV=(8L-8)/prod`.
- [x] **Clean asymptotic claim supported.** The note's `D_B(p_S,p_g) ~ 4L/B^3` and `TV ~ 8L/B^2` are supported by the verifier's exact Decimal checks (`L=1000, B in {10^6,10^7,10^8}`: `D_B*B^3/L` in (3.99,4.01), `TV*B^2/L` in (7.99,8.01)) and by independent spot-check (`B=10^6 -> 4.004..., B=10^8 -> 3.996...`).
- [x] **A/C-subcube BSC identity checked.** For clean input in `{A,C}`, output stays in `{A,C}` with probability `P_same+P_other=58/60=29/30`; conditioned on staying, `P(A|A,stay)=57/58`, so induced channel is `BSC(1/58)`. Hence `q_S(y)=(29/30)^L*(BSC_{1/58}^{⊗L}p_S)(y)` on `{A,C}^L` and the BC/subcube identity follows. The stated "wrong direction" upper bound `D_B(q_S,q_g) <= L*ln(30/29) + D_B^{AC}(...)` is algebraically correct.
- [x] **Finite full-channel computation audited.** `full_noisy_dist_fast` enumerates all `4^L` outputs by base-4 index and sums exact per-position channel probabilities (Decimal) over the family windows with correct weights; it asserts distribution sum = 1. `D_B` is computed as `-ln(sum sqrt(p(y)q(y)))`. Data-processing ordering `D_B(A-count) <= D_B(full noisy) <= D_B(clean)` is asserted on all four full cases.
- [x] **Table values match verifier output.** All ratios and D_B values in the note's table match the verifier output to the reported precision.
- [x] **Crossing/gap arithmetic checked.** `crossing = 6.1952*L/kappa = 5.876122e18` is between `2^62` and `2^63` (not 2^63/2^64 as a naive reading might suggest; the note states 2^62 < crossing < 2^63). For `B=2^63,2^64,2^20000` the A-count lower bound is below threshold and the clean upper bound is a factor `1.264661e9 = 4/kappa` above threshold. Ratio `r64/r63 ~ 2` is checked.
- [x] **Mutation check meaningful.** `--mutate` multiplies `kappa` by 10, which breaks the crossing/factor assertions; verifier exits 1 with `MUTATION FAIL`.
- [x] **References present.** All cited local notes exist on this branch.

## 4. Repairs

- **R-001 (applied, note precision).** The family condition was stated as "`B` even"; for `B % 4 == 2` this gives `g0=gcd(B-2,B-6)=4`, contradicting the stated g0=2 family. All used cases and the intended construction require `B` to be a multiple of 4. The note was tightened to "`B` a positive multiple of 4 (so `g0=gcd(B-2,B-6)=2`)". The verifier already enforced `g0==2` (so it would reject the ambiguous case); the note now matches the actual constraint.

Non-repair observations (no code/note change made):
- The verifier contains dead code (`check_crossing_and_obstruction`, `full_noisy_dist`) that is never called; this does not affect correctness or the reported checks.
- The g02-largeB/g02-channel context notes use the same "B even" wording; they are outside this target commit and were not edited.

## 5. Verdict

**PASS with repairs (R-001).**

The contraction/bound claims and arithmetic checked out: the A/C-subcube BSC factorization is correct but wrong-direction for a lower bound; the finite full-`4^L` computations are exact by construction and match the reported table; data-processing ordering holds on tested cases; the clean-upper-bound obstruction factor `4/kappa ~ 1.264661e9` and the crossing arithmetic are correct. No closure or near-twin certificate is claimed. Scope lock (`epsilon=1/20`, g0=2 two-block near-twin family, unknown length, B>L) is respected. The only repair was a small family-condition precision fix (R-001).

## 6. Ledger

- **Question:** Independently audit `e0cb244c7852e7338f7da214e1de51295449e2e7` (`bl-neartwin-g02-chicontract-506` note + verifier): contraction/bound claims and arithmetic, no closure/near-twin certificate claim, scope lock `epsilon=1/20`.
- **Result:** PASS with repairs (R-001). Claims/arithmetic verified; no closure/near-twin certificate claim; scope lock respected. R-001 tightened "`B` even" to "`B` a positive multiple of 4 (so `g0=2`)"; verifier already enforced the intended condition.
- **Epistemic class:** audit of exact finite computation / algebraic identity / obstruction arithmetic. No new theorem, no near-twin decision, no closure claim.
- **Assumptions:** scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); `epsilon=1/20`; `B>L>=2`; target note's family parameters.
- **Evidence:** `python3 -I docs/research/verify_506_bl_neartwin_g02_chicontract.py` (`OK`); `python3 -I docs/research/verify_506_bl_neartwin_g02_chicontract.py --mutate` (`MUTATION FAIL`, exit 1); `python3 scripts/check-research-docs.py` (`research documentation integrity checks passed`); manual algebraic spot-checks recorded above.
- **Failed approaches:** none (audit packet).
- **Recommended next packet:** address the note's own recommendation only within scope: prove a uniform constant-factor lower bound `D_B(q_S,q_g) >= c_0 * D_B(p_S,p_g)` for this two-block family by analyzing `K^{⊗L}D` in the product Fourier/eigenbasis, or find an explicit large-`L` family member where the ratio drops toward `kappa/4`; keep no-closure/no-certificate discipline.
- **Branch:** `research/506-s51-bl-neartwin-g02-chicontract-audit-20261229`
- **Commit:** (this commit)
