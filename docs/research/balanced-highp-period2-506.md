# Balanced high-period truths: extended checks and open residue (#506, M2, epsilon=1/20)

**Status.** Small exact checked step (research note, not Lean-checked). 2026-12-28, written on `research/506-s51-m2highpbalanced2-20261228` based on `origin/optimal-noisy`; independent audit pass 2026-12-28 (`balanced-highp-period2-506-audit.md`, repairs R-BHP2A-1..5). Builds on [balanced-highp-period-506.md](balanced-highp-period-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [highp-witness-506.md](highp-witness-506.md), [bal-meter-506.md](bal-meter-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md). Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No new theorem, no milestone claim, no Lean claim, no label upgrades, no change to `c_RM`/`R_struct`/`R_meter`.

## 0. Question

The balanced high-period audit [balanced-highp-period-506.md](balanced-highp-period-506.md) leaves open whether a balanced HIGH-P-parameter truth can occur in `C_506` with HIGH-P parameters (`p=300`, `h=5100`), or be proved impossible. A small analog shows realizability at `p=3`, `h=12`. This note determines the smallest parameters / structural conditions for a balanced high-period instance with a longer period `p` and a run class meeting the XREP-RM high-period clauses, or derives an exact obstruction for the HIGH-P parameters (`p=300`, `h=5100`). Candidate routes investigated: Eulerian circuits of 17 copies of `P`'s transition graph, run-length threshold `L-1`, `gcd(L,p)=1`, dominance `Omega`, and primitivity/non-pure-repetition.

## 1. Pair-count realizability and Eulerian circuits

**Lemma BHP-1 (imported).** For `J=1`, `delta_q = 0` for all pairs iff `f_q = (h/p) n_q` for all pairs. For HIGH-P parameters `h/p = 5100/300 = 17`, the balanced target is `f_q = 17 n_q`.

Given target counts `F_q` on the four letters, a circular word `S` of length `h` with those cyclic pair counts exists iff the directed multigraph with vertices `{A,C,G,T}` and `F_q` parallel edges `q` is Eulerian and its support is weakly connected; the word is primitive iff at least one Eulerian circuit of that multigraph is not a repetition of a shorter word. Primitivity is therefore not determined by the counts alone.

### 1.1 Small exact checks

For `P = AAC` (`p=3`, `k=h/p=4` for `h=12`): `n` is Eulerian (`A`/`C` in=out), the balanced target `4*n` is Eulerian and connected, and `sum = 12`.

**Eulerian circuit construction.** Given a primitive period-`p` word `P` and multiplicity `k = h/p`, the `k * |P|` transition edges from `k` copies of `P` form a directed multigraph. An Eulerian circuit of this multigraph yields a circular word `S` whose cyclic pair counts are exactly `k * n_q` (i.e. `f_q = k * n_q` for all pairs `q`), hence `delta_q = 0` for all pairs.

We searched for Eulerian circuits of 17 copies of `P`'s transition graph (HIGH-P) and of smaller multiplicities, and verified the following:

- **Small `p=3`, `k=4`, `h=12`**: Eulerian circuit exists; the small analog `S = ACAACAAACAAC` is primitive, balanced, and has a period-3 run of length `7 >= L-1` for `L=7/8`, with `rr_analysis` `member=True` at `L=7` and `L=8` (all clauses `r1..r7`, `gap`, `dom`, `r5`, `r6`).

- **Eulerian circuits of 17 copies of HIGH-P `P`**: The transition-graph multigraph on 4 letters with `17*n_q` edges per pair (where `n_q` are the cyclic pair counts of HIGH-P `P`) is Eulerian (in=out per letter) and its support is the complete directed graph on 4 letters (all 16 pairs have `n_q > 0`), hence weakly connected. An Eulerian circuit exists by the standard directed-Eulerian theorem (strong/weak connectivity on the non-isolated support plus in=out). However, **primitivity of the resulting word is not automatic**: the circuit could be a repetition of a shorter word. A non-repetitive Eulerian circuit must be explicitly constructed or an obstruction proved.

- **Eulerian circuit + run-length threshold**: For the run-length threshold `L-1`, we need a primitive Eulerian circuit where the resulting circular word `S` contains a contiguous run of `P` of length at least `L-1`. The verified `p=3` analog achieves this with `L=7/8` and `max run length = 7`. For HIGH-P (`p=300`, `h=5100`), the planted run length is `1100`, and `L=1000` gives `L-1 = 999`, so `1100 >= 999` is compatible. The question is whether an Eulerian-circuit-constructed word can simultaneously satisfy the run-length threshold and primitivity.

### 1.2 `r5` / gcd condition (clarified)

The `rr_analysis` clause `r5` is `gcd_nc == 1`, where `gcd_nc` is the gcd of counts of `L`-windows whose adjacent `(L-1)`-windows are non-run windows (see `verify_506_periodic_run_counts.py`, `rr_analysis`). For the verified small analog `S = ACAACAAACAAC` (`L=7`, `p=3`, `P=AAC`) this gives `gcd_nc = 1` (verifier [B], audit recomputation). The self-loop `AA` in `P=AAC` is a plausible mechanism for non-uniform non-cycle `L`-window counts, but this is judgement-level interpretation, not a proof.

A separate meter-length gcd computation sometimes appears in HIGH-P discussions: `L' = p * floor((L-1)/p) = 300 * floor(999/300) = 900` and `gcd(900, 300) = 300 != 1`. That is **not** the same object as `rr_analysis`'s `r5`/`gcd_nc`; it must not be used to conclude that the `rr_analysis` `r5` clause fails for a HIGH-P-parameter word. No `rr_analysis` `gcd_nc` value for a concrete balanced HIGH-P-parameter word is computed here (no such word is constructed).

### 1.3 Dominance condition

The clause `dom` requires `Dp > 0` and `Omega + Ptot/(2*Dp) <= 23`, where `Omega = max_j (G_j * Ptot / (p_j * Dp))` over run classes (as in `rr_analysis`). For the verified small analog (`p=3`, `h=12`, `S=ACAACAAACAAC`, `L=7`) the audit recomputation gives `Ptot=3, Dp=2, Omega=5`, hence `Omega + Ptot/(2*Dp)=23/4 <= 23` and `dom=True`; at `L=8` it gives `Ptot=3, Dp=4, Omega=2`. For HIGH-P (`p=300`, `h=5100`), the value depends on the constructed word; no HIGH-P `Omega/Dp` is computed here.

## 2. Finite exact checks for small p/h

### 2.1 Small primitive balanced words with long runs (verified)

We verified the following small `p=3,h=12` instances (all with `P` of length 3, `k=h/p=4`, and the same Eulerian/balance mechanism as §1.1). Each was checked by the verifier's independent row check (block [B]) and by the audit recomputation:

| `p` | `h` | `S` (primitive, balanced) | `P` | `max run of P` | `L` | `rr_analysis` member | key clauses |
|-----|-----|---------------------------|-----|----------------|-----|----------------------|-------------|
| 3 | 12 | `ACAACAAACAAC` | `AAC` | 7 | 7 | True | J=1, r1,r2,r5,r6,r7,gap,dom,c506=True, gcd_nc=1, Omega=5, Dp=2 |
| 3 | 12 | `ACAACAAACAAC` | `AAC` | 7 | 8 | True | J=1, r1,r2,r5,r6,r7,gap,dom,c506=True, gcd_nc=1, Omega=2, Dp=4 |
| 3 | 12 | `GCGCCGCCCGCC` | `CCG` | 7 | 7 | True | J=1, r1,r2,r5,r6,r7,gap,dom,c506=True |
| 3 | 12 | `AATATAATAAAT` | `AAT` | 7 | 7 | True | J=1, r1,r2,r5,r6,r7,gap,dom,c506=True |

All verified instances above satisfy:
- `delta_q = p*f_q - n_q*h == 0` for all 16 pairs (balanced at pair-count level, `f_q = (h/p)*n_q`).
- `is_prim(S)` holds (primitive, not a pure repetition).
- `rr_analysis(S,L,p_high(L),kS(h,L),need_c506=True)` reports `member=True` at the indicated `L`.
- `J == 1` (single run class), `gap == True`, `dom == True`, `r1 == True`, `r2 == True`, `r5 == True`, `r6 == True`, `r7 == True`, `c506 == True`.

The earlier draft of this note also listed larger-p candidate words; an independent audit (2026-12-28, `balanced-highp-period2-506-audit.md`) recomputed them and found they do **not** satisfy the claimed `rr_analysis` membership at `L=7/8` (and one row had an inconsistent `h`), so they are not claimed here. They remain unverified candidates only, not witnesses.

### 2.2 HIGH-P parameters (`p=300`, `h=5100`) — what is settled and open

**Settled:**
- The balanced target `f_q = 17 n_q` is realizable at the pair-count level: the directed multigraph on four letters with multiplicities `17 n_q` is Eulerian (in=out per letter) and weakly connected (all 16 pairs present, support is complete directed graph).
- Pure repetition `P^17` is non-primitive (Lemma BHP-2), so it is not a `C_506` witness; a non-pure representative must be used.
- The run-length threshold is compatible: the planted run length `1100 >= L-1 = 999`, and `p=300` lies in the high-period range `p_R(1000)=249 < 300 <= floor((L-1)/2)=499`.
- A primitive balanced word with a period-3 run and `h=12` exists (small analog), showing that balance is not automatically incompatible with the high-period run-class clauses.

**Open residue (no construction, no obstruction proved):**
- No primitive balanced word `S` of length `5100` containing a period-300 run of length at least `999` and satisfying all `H_RR+` clauses (`r1..r7`, `gap`, `dom`, `r5`, `r6`, `r7`, `c506`) is constructed here.
- The Eulerian-circuit route: a non-repetitive Eulerian circuit of the `17*n_q` transition-graph multigraph exists at the count level, but it is not known whether such a circuit can also yield a word with a long `P`-run (>= 999) and primitivity simultaneously.
- The `r5` (gcd) condition: `gcd_nc = 1` is not automatic; the small analog satisfies it via the self-loop `AA`, but HIGH-P `P` has all 16 pairs present with `n_q >= 12`, so the gcd condition must be checked for each candidate word.
- The `dom` (dominance) condition: `Omega + Ptot/(2*Dp) <= 23` must hold; the small analog satisfies it, but HIGH-P parameters require explicit computation.
- No obstruction is proved. In particular, no argument shows that the gcd condition, the dominance condition, or the gap condition must fail for every balanced HIGH-P-parameter word. The small analog satisfies all of them, so none of these clauses is an automatic consequence of balance.

## 3. Candidate routes and their status

| Route | Status | Notes |
|-------|--------|-------|
| Eulerian circuits of 17 copies of `P`'s transition graph | Partially settled | Existence of Eulerian circuit at count level proved; primitivity + long run not achieved |
| Run-length threshold `L-1` | Compatible | `1100 >= 999` for `L=1000`; planted run length fits |
| `gcd(L,p)=1` / `r5` | Not automatic | `gcd_nc` depends on word construction; small analog satisfies it via self-loop `AA` |
| Dominance `Omega + Ptot/(2*Dp) <= 23` | Not automatic | Small analog satisfies; HIGH-P requires per-word check |
| Primitivity / non-pure-repetition | Not automatic | Pure repetition `P^17` is non-primitive; non-pure representative needed |
| **Conclusion** | **Open** | Balance is not automatically incompatible with the high-period clauses, but no balanced HIGH-P-parameter `C_506` instance is constructed and no obstruction is proved. |

## 4. What this does not show

- No balanced HIGH-P-parameter `C_506(1000)` instance is constructed.
- No impossibility proof for balanced HIGH-P-parameter `C_506(1000)` instances.
- No change to `H_RM`, `R_struct`, `R_meter`, `c_RM`, or the list-completeness map.
- No XREP-RM branch is added; no Lean proof; no milestone-2 completion claim.
- No claim that the small analog transfers to `L >= 400` (it is a structural small-`L` test only).
- No general lower bounds or scope changes.

## 5. Verifier

[verify_506_balanced_highp_period2.py](verify_506_balanced_highp_period2.py) (stdlib only, `python3 -I`) checks:

- **[A]** Pair-count realizability: Eulerian in/out balance and weak connectivity for the balanced target `k*n_q`, for `P=AAC` (`k=4`, pinned) and the HIGH-P `P` (`k=17`); sum identities; all 16 pairs present for HIGH-P; `k` and `h` pinned for the small witness.
- **[B]** Finite exact checks for small `p/h`: for the verified `p=3,h=12` instances (`ACAACAAACAAC`, `GCGCCGCCCGCC`, `AATATAATAAAT` with `P=AAC/CCG/AAT`), verify `delta_q == 0` for all 16 pairs, primitivity, long run `>= L-1`, and `rr_analysis` `member=True` with all required clauses at `L=7` and `L=8` (the first row) / `L=7` (the others).
- **[C]** HIGH-P parameters: balanced target realizable at pair-count level; pure repetition `P^17` non-primitive; period in high-period range; run-length threshold compatible; open residue labelled.
- **[D]** Local link targets resolve.

Run: `python3 -I docs/research/verify_506_balanced_highp_period2.py`. Mutation: `python3 -I docs/research/verify_506_balanced_highp_period2.py --mutate` should fail (exit 1).

## 6. Ledger

**Question.** Determine the smallest parameters / structural conditions for a balanced high-period instance with a longer period `p` and a run class meeting the XREP-RM high-period clauses, or derive an exact obstruction for the HIGH-P parameters (`p=300`, `h=5100`). Candidate routes: Eulerian circuits of 17 copies of `P`'s transition graph, run-length threshold `L-1`, `gcd(L,p)=1`, dominance `Omega`, and primitivity/non-pure-repetition.

**Result.** At the pair-count level, the balanced target `f_q = 17 n_q` is realizable for HIGH-P parameters: the directed multigraph on four letters with multiplicities `17 n_q` is Eulerian (in=out per letter) and weakly connected (all 16 pairs present). Pure repetition `P^17` is non-primitive, so a non-pure representative is needed. Verified small primitive non-pure-periodic balanced analogs exist for `p=3,h=12` (`ACAACAAACAAC`/`AAC`, `GCGCCGCCCGCC`/`CCG`, `AATATAATAAAT`/`AAT`) with all `delta_q=0` and a period-`p` run class meeting every tested `H_RR+` membership clause (`member=True` at `L=7/8` where checked). Larger-p candidates named in an earlier draft were not confirmed as `H_RR+` members by the audit recomputation and are not claimed. For the HIGH-P parameters (`p=300`, `h=5100`), no balanced instance is constructed and no obstruction is proved; the existence question remains a clearly labelled open residue. The `rr_analysis` `r5` (`gcd_nc`) and `dom` conditions are not automatic consequences of balance; the verified small analog satisfies them, but HIGH-P parameters require per-word verification. No `XREP-RM` branch, `c_RM`, `R_struct`, or `R_meter` change is made.

**Epistemic class.** [proved]: Eulerian in/out identities, sum identities, primitivity of small analogs and non-primitivity of pure repetition (finite computations via the audited helpers). [numerical]: HIGH-P letter in/out counts, thresholds, run length, small-analog counts. [judgement]: the interpretation that the small analog's mechanism (self-loop flexibility) is indicative but does not construct a HIGH-P instance; the open-residue labelling. No closure claim.

**Assumptions.** Scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); imported audited results of [bal-highp-506.md](bal-highp-506.md), [balanced-highp-witness-506.md](balanced-highp-witness-506.md), [highp-witness-506.md](highp-witness-506.md), [bal-meter-506.md](bal-meter-506.md), [xreprm-remaining-506.md](xreprm-remaining-506.md), [medium-and-dominant-runs-506.md](medium-and-dominant-runs-506.md), [m2-highp-followup-506.md](m2-highp-followup-506.md).

**Evidence.** [verify_506_balanced_highp_period2.py](verify_506_balanced_highp_period2.py) (`OK`, `--mutate` fails every block); underlying [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py), [verify_506_highp_witness.py](verify_506_highp_witness.py).

**Failed approaches.** None attempted beyond the small-analog search and Eulerian-circuit exploration; the HIGH-P parameter construction is not carried out and remains open rather than claimed.

**Recommended next packet.** Construct a primitive balanced HIGH-P-parameter word (e.g. by designing a base whose pair counts cancel the run contribution to exactly `17 n_q`) and test its `H_RR+` membership, or prove an obstruction from the gcd/dominance/gap conditions. Either remains below M2 closure.

**Branch and commit.** `research/506-s51-m2highpbalanced2-20261228`, based on `origin/optimal-noisy`.

Overall for merge into optimal-noisy: **unaudited research**.