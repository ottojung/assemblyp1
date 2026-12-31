# BAL pair-meter boundary 3: triple-blind C_506 witness and the r>=p purity boundary (#506, M2)

**Status.** Small exact checked boundary note (research note, not audited, not Lean-checked). 2026-12-31, written on `research/506-s51-bal-pairmeter-boundary3-20261231` based on `origin/optimal-noisy`. Builds on bal-pairmeter-boundary2-506 (boundary2: pair-blind, triple-certified on three p=3 witnesses; note exists on a non-origin branch, not on `origin/optimal-noisy`), [bal-meter-506.md](bal-meter-506.md) (Lemma PM), [bal-pair-balance-obstruction-506.md](bal-pair-balance-obstruction-506.md), [balanced-highp-period2-506.md](balanced-highp-period2-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem beyond the small structural lemma stated here, no milestone claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

HANDOVER priority 4 (BAL pair-meter followup): pick one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy`, and give an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

Boundary2 gave three balanced primitive non-pure `C_506`/`H_RR+` witnesses with `p=3,h=12` where all contiguous-pair deltas are zero (r=2 fail-closed) but some contiguous-triple deltas are nonzero (r=3 algebraically certified). The remaining gap made explicit here is: r=3 can also be fail-closed on a balanced `C_506` witness, and the structural reason is the relation between pattern length `r` and period `p`.

## 1. Setup / notation

[imported, scope lock] Exactly `epsilon=1/20` symmetric substitution on `Sigma={A,C,G,T}`; inverse channel `M(w,y)=59/56` if `w==y` else `-1/56`; unbiasedness/second moment as in [bal-meter-506.md](bal-meter-506.md). Primitive circular singleton own-length-`L`-spectrum fibre truth `S` of unknown length `h>=L>=2`, branching allowed; `n` iid uniform-start oriented reads of common length `L`; estimator receives neither `h` nor `B`.

For a J=1 period-`p` run word `P` and contiguous `r`-gram `q in Sigma^r`, write
`f_q := c_S(q)` (cyclic count in `S`), `n_q := c_{P^inf}(q)` (number of phases `phi mod p` with `P^inf[phi,phi+r)=q`), and
`delta_q^(r) := p*f_q - n_q*h`.
The contiguous-r meter is the Lemma-PM specialization `Z_q^(r)(Y) := (1/m_r) sum_{c=0}^{m_r-1} prod_{i=0}^{r-1} M(q_i,Y[c+i])`, `m_r := p*floor((L-r+1)/p)`, with mean `E[Z_q^(r)] = f_q/h` [imported, Lemma PM / boundary2 argument].

## 2. Structural boundary lemma (profile / purity)

**Lemma B3 (all-delta-zero profile = pure periodic profile).** [proved]

Let `P` be primitive of period `p>=1`, `h` a multiple of `p`, and `S` a circular word of length `h`.

1. For every `r>=1`, `delta_q^(r)=0` for all `q in Sigma^r` iff `f_q = (h/p) n_q` for all `q` iff the cyclic `r`-gram multiset of `S` equals the cyclic `r`-gram multiset of `P^(h/p)`.
2. If `r>=p` and `P` is primitive, then the cyclic `r`-gram multiset of `S` equals that of `P^(h/p)` only when `S` is a rotation of `P^(h/p)`.

*Proof.* (1) `delta_q^(r)=p f_q - n_q h = 0` iff `f_q=(h/p)n_q`; and `n_q` is exactly the cyclic `r`-gram count of one period block repeated `h/p` times, i.e. of `P^(h/p)`. (2) Let `W_phi := P^inf[phi,phi+r)` for `phi in Z_p`. Since `P` is primitive and `r>=p`, the windows `W_0,...,W_{p-1}` are all distinct: if `W_phi=W_psi` then in particular the first `p` symbols agree, so rotation by `(psi-phi) mod p` fixes `P`, which by primitivity forces `phi==psi mod p`. Moreover the length-`(r-1)` suffix of `W_phi` equals the length-`(r-1)` prefix of `W_{phi+1}`. Therefore the directed overlap graph on the `r`-grams present in `P^(h/p)` is exactly a simple `p`-cycle `W_0 -> W_1 -> ... -> W_{p-1} -> W_0`, and no other `r`-grams occur. If `S` has the same `r`-gram multiset as `P^(h/p)`, then the cyclic walk determined by consecutive `r`-grams of `S` is an Eulerian walk on this same multigraph using each cycle edge exactly `h/p` times. A connected directed graph whose underlying Eulerian walk uses only a simple directed cycle is that cycle traversed some whole number of times; hence `S` is a rotation of `P^(h/p)`. QED.

**Consequence (fail-closed / certified boundary, exact).** [proved, algebraic only]
- If `S` is non-pure for this `P` (not a rotation of `P^(h/p)`), then for every `r>=p` there exists some `r`-gram `q` with `delta_q^(r) != 0`. Thus the all-delta-zero obstruction is impossible for non-pure J=1 witnesses at `r>=p`.
- If `r < p`, all-delta-zero at `r` is possible for a non-pure `S` (explicit witness below). This is the boundary2 phenomenon generalized: the relevant threshold is `r=p`, not `r=3` universally.

This consequence is only a delta/nonzero boundary. It does **not** give a route-A/route-D margin condition, a variance bound, a sample-budget bound, a `c_B h^4/L` comparison, or any M2 certificate.

## 3. Explicit C_506 witness: pair-blind and triple-blind, 4-gram nonzero

[finite-checked] Witness (small-`L` boundary witness, not an `L>=400` main-regime instance):

| `S` | `P` | `h` | `p` | `L` checked | rr_analysis |
|---|---|---:|---:|---:|---|
| `AAAAACAACAAC` | `AAAC` | 12 | 4 | 8,9 | member True, J=1, gap/dom/r1/r2/r5/r6/r7/c506 True, gcd_nc=1 |

`S` is primitive, not a rotation of `P^3 = AAACAAACAAAC`, and has a contiguous `P`-run of length 6 (max over starts/phases; rr_analysis membership is reported below).

### r=2 (pair meter): fail-closed

[finite-checked] All 16 contiguous DNA pairs have `delta_q^(2)=0`:

| pair `q` | `f_q` | `n_q` | `delta_q^(2)` |
|---|---:|---:|---:|
| `AA` | 6 | 2 | 0 |
| `AC` | 3 | 1 | 0 |
| `CA` | 3 | 1 | 0 |
| all others | 0 | 0 | 0 |

No contiguous-pair route-A and no contiguous-pair route-D certificate exists (`n_q==0,f_q>=1` never occurs, and every `delta_q==0`).

### r=3 (triple meter): fail-closed

[finite-checked] All 64 contiguous DNA triples have `delta_q^(3)=0`. The nonzero-count triples are exactly the four phase windows of `P^inf`:

| triple `q` | `f_q` | `n_q` | `delta_q^(3)` |
|---|---:|---:|---:|
| `AAA` | 3 | 1 | 0 |
| `AAC` | 3 | 1 | 0 |
| `ACA` | 3 | 1 | 0 |
| `CAA` | 3 | 1 | 0 |
| all others | 0 | 0 | 0 |

No contiguous-triple route-A and no contiguous-triple route-D certificate exists. This is the concrete boundary2-style gap at `r=3`: boundary2's p=3 witnesses were rescued at r=3 because `r>=p`; here `p=4`, so r=3 is still below the purity boundary.

### r=4 (=p): not all-zero (algebraic route conditions satisfied)

[finite-checked] At `r=4=p`, Lemma B3(2) forces some nonzero 4-gram delta because `S` is non-pure. Explicitly (`L=8, m_4 = p*floor((L-r+1)/p)=4`):

| 4-gram `q` | `f_q` | `n_q` | `delta_q^(4)` | `V_q` (L=8) | `m_4*V_q` | route status |
|---|---:|---:|---:|---:|---:|---|
| `AAAA` | 2 | 0 | 8 | 0.0451388888888889 | 0.1805555555555556 | route A (`n_q==0,f_q>=1`), `V_q <= f_q^2/(h*m_4)` |
| `AAAC` | 1 | 1 | -8 | 0.013888888888888893 | 0.05555555555555557 | route D (`m_4*V_q <= 64`) |
| `AACA` | 3 | 1 | 0 | 0.020833333333333332 | 0.08333333333333333 | blind (balanced) |
| `ACAA` | 3 | 1 | 0 | 0.020833333333333332 | 0.08333333333333333 | blind (balanced) |
| `CAAA` | 1 | 1 | -8 | 0.013888888888888893 | 0.05555555555555557 | route D |
| `CAAC` | 2 | 0 | 8 | 0.024305555555555563 | 0.09722222222222225 | route A |
| all others | 0 | 0 | 0 | 0 | 0 | no occurrence / no delta |

The route-A/route-D margin conditions are the same algebraic/variance conditions used in Lemma PM / boundary2 (not sample-concentration/budget certificates). The same delta pattern holds at `L=9` (`m_4=4`) with the corresponding variance conditions checked by the verifier.

## 4. Mean-identity check

[finite-checked] For `S=AAAAACAACAAC`, `P=AAAC`, `L=8`, the mean identity `E[Z_q^(r)] = f_q/h` was checked by exhaustive enumeration over all 12 starts and all `4^8` observed reads under the exact `epsilon=1/20` symmetric-substitution channel (inverse `M`) for selected `r=2,3,4` patterns (`AA,AC,AAA,ACA,AAAA,AAAC,AACA`). The same exhaustive check was run for `L=7` for two `r=4` patterns (`AAAA,AACA`). This is a finite exhaustive check, not a proof by itself; the proof is the Lemma-PM argument.

## 5. What this does not show

- No general theorem that every balanced `C_506` witness is certified at `r=p` with a budget-feasible sample count.
- No route-margin/sample-concentration/budget certificate for the `L>=400` main regime.
- No `c_B h^4/L` comparison.
- No claim that `r=p` is the smallest certifying `r` for this witness except by the checked `r=2,3,4` values.
- No closure of BAL, TWO, SHADOW, SAMECTX, XREP-RM, or milestone 2.
- No Lean proof.

## 6. Evidence / verifier

[verify_506_bal_pairmeter_boundary3.py](verify_506_bal_pairmeter_boundary3.py) (standard library plus local `verify_506_periodic_run_counts.py` for rr_analysis, same dependency pattern as boundary2) checks:
- **[A]** profile-identity / `r>=p` purity boundary on small finite families (including exhaustive `p=4,h=8,P=AAAC,r=4` check that only the `p` pure rotations share the pure 4-gram profile) and the negative `r<p` control.
- **[B]** witness is primitive non-pure `C_506/H_RR+` with J=1 and required clauses at `L=8,9`.
- **[C]** all 16 pair and 64 triple deltas are zero on the witness; r=4 has the pinned nonzero route-A/route-D deltas and margin conditions.
- **[D]** exhaustive channel/start/read mean identity for selected `r=2,3,4` cases.
- **[E]** local link targets resolve.

Run: `python3 -I docs/research/verify_506_bal_pairmeter_boundary3.py`.
Mutation: `python3 -I docs/research/verify_506_bal_pairmeter_boundary3.py --mutate`.

## Ledger

**Question.** Give one concrete remaining BAL pair-meter gap/boundary not yet certified on `origin/optimal-noisy` (M2, epsilon=1/20): either an exact certified subclass or a fail-closed obstruction with explicit witness/constants.

**Result.** Structural boundary: for a primitive period-`p` run word, `delta_q^(r)==0` for all `r`-grams iff `S` has the same cyclic `r`-gram profile as `P^(h/p)`; if `r>=p` this forces a non-pure `S` to be impossible, so every non-pure J=1 period-`p` witness has some nonzero `r`-gram delta at `r>=p` (delta-level certification condition only, not budget-feasible). Fail-closed witness: `S=AAAAACAACAAC`, `P=AAAC` (`p=4,h=12`, `L=8,9`, `C_506/H_RR+`, J=1, primitive, non-pure) has all 16 pair deltas zero and all 64 triple deltas zero, so contiguous-pair and contiguous-triple meters are both fail-closed; at `r=4=p` it has explicit route-A (`AAAA`,`CAAC`, delta 8) and route-D (`AAAC`,`CAAA`, delta -8) 4-grams with margin conditions satisfied, while `AACA,ACAA` remain balanced.

**Epistemic class.** [proved]: Lemma B3 profile identity and `r>=p` purity implication; route/delta algebra imported from Lemma PM. [finite-checked]: witness membership, all pair/triple/4-gram delta values, margin inequalities, exhaustive small-family purity implication, and exhaustive channel mean identity.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited Lemma PM / boundary2 / balanced-highp facts as cited; `epsilon=1/20` exact channel.

**Evidence.** [verify_506_bal_pairmeter_boundary3.py](verify_506_bal_pairmeter_boundary3.py) (`--mutate` catches all 5 blocks); [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py).

**Failed approaches.** None (boundary/obstruction note; no closure attempted).

**Recommended next packet.** A budget-feasible `r=p` (or combined) meter for an explicit balanced small-`p` mixed regime with explicit `c_B h^4/L` comparison, or an explicit obstruction showing the `r>=p` delta certificate cannot be made budget-feasible in that regime. Both remain below M2 closure.

**Branch and commit.** `research/506-s51-bal-pairmeter-boundary3-20261231` (this packet), based on `origin/optimal-noisy`.
