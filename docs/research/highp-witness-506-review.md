# Audit: HIGH-P explicit open witness (period above `p_R(L)`, below `L/2`) (#506)

Date: 2026-12-25
Reviewer branch/worktree: `research/506-s51-highpwitnessaudit-20261225` (this audit)
Target under audit: `origin/research/506-s51-highpwitness-20261225` at `650c8ecd8ab624d8e4a086a8be6f2b5ab769ba8b` ("Record HIGH-P explicit open witness facts")
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (milestone 2, exactly `epsilon = 1/20`, open U(a)/U(b) / list-completeness / contest / completion claims out of scope).

Sources read (as requested): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md), target [highp-witness-506.md](highp-witness-506.md) and [verify_506_highp_witness.py](verify_506_highp_witness.py) (from target commit), [periodic-run-counts-506.md](periodic-run-counts-506.md) §8, [verify_506_periodic_run_counts.py](verify_506_periodic_run_counts.py) block G / `HIGHP` (commit `5b0e830f` content; same file present on target branch), [list-completeness-map-v2-506.md](list-completeness-map-v2-506.md) §3.4 (commit `8222bdab`).

## Item 1 — HIGH-P instance parameters (construction, p, dmin, thresholds, outside-row facts) against source

**Verdict: PASS.**

- **Construction:** matches `verify_506_periodic_run_counts.py` block G `HIGHP` exactly: `rng = random.Random(50642)`, `base = rnd_word(rng, 4000)`, first primitive `P = rnd_word(rng, 300)` from the same RNG, `S = base[:2000] + periodic(P, 0, 1100) + base[2000:]`. The target verifier reproduces the same S/P deterministically (block A). Confirmed by source read and by independent recomputation.
- **Parameters:** `L=1000`, `|P|=300`, `h=|S|=2000+1100+2000=5100`. `P` is primitive (verified).
- **Thresholds:** `p_R(1000)=floor((L-1-floor(L/2))/2)=floor((999-500)/2)=249` = `V.p_low(1000)`. `p_high(1000)=floor((L-1)/2)=499` = `V.p_high(1000)`. `p_R < 300 <= p_high` holds.
- **dmin:** independent recomputation over the cyclic L-windows gives `dmin = 149` at shift `d=300`, start `x=1971`; the reported pair distance was independently confirmed as 149. Sampled other shifts give minima 713–729, consistent with the global minimum being at the planted period.
- **tau_LW/tier/W_band:** `tau_LW(1000,5100)` recomputed as `(tau=223, j=3, D=97, ell=39, m=228)`, matching the note and the LW formula (`j*=min{j:2^j L >= h}=3`, `H=8000`). `tier(1000)=29*L/100-1=289` (H_gamma3, `1000 <= L < 4000` branch). `2L/5-1=399`. Outside-row comparison `149 < 223, 289, 399` is arithmetically correct.
- **Class/threshold facts:** low threshold (`p_R(249)`, `kS=V.kS(5100,1000)=38` using the audited base-5/4 `klog`) gives `C_506(1000)=True`, `J=0`, `r1=False`; high threshold gives member of `H_RR+(1000)`, `r7=True`, `J=1`, class period 300. Matches `verify_506_periodic_run_counts.py` block G `HIGHP` and the §8 source statement.
- **Source consistency:** periodic-run-counts-506.md §8 states the same HIGH-P witness (same seed/lengths/period/threshold conclusion). list-completeness-map-v2-506.md §3.4 row for `HIGH-P` (`h=5100`, fails (R1) at `p_R(1000)=249`, open in `F_min`, listed by `+` instances) is consistent.

No parameter/statement error found.

## Item 2 — Verifier rerun and fact coverage

**Verdict: PASS.**

Commands run (foreground, in the audit worktree containing the target files):

- `python3 -I docs/research/verify_506_highp_witness.py` → `OK: 30 checks passed (4 blocks: A=params/construction, B=dmin, C=outside rows, D=low/high class)`.
- `python3 -I docs/research/verify_506_highp_witness.py --mutate` → `MUTATION: 4/4 blocks caught` (script exits 1 by design when all expected blocks catch).

Fact coverage check:
- A covers construction reproduction, `h/|P|/primitive`, planted stretch equality, `kS`, `p_R`, `p_high`, period range.
- B covers `dmin==149`, witness shift/start, reported-pair distance identity.
- C covers `tau_LW` parameters (`j,D,ell,m,tau`), `tier`, `W_band`, and the three outside-row inequalities.
- D covers `C_506`, low-threshold `J==0`/`r1=False`, high-threshold membership/`r7`/`J==1`/period-300 class.

Minor observation (not a wrong statement, no repair required): block A contains a tautological "construction shape" equality (`S[:2000]+S[3100:] == S[:2000]+(S[:2000]+S[3100:])[2000:]`) which cannot fail; the block is still meaningfully mutated/caught via the `p_R` mutation. The core construction equality check is present and effective.

Source-verifier cross-check: `python3 -I docs/research/verify_506_periodic_run_counts.py --quick` produced no `FAIL [G]` (HIGHP is in block G); it did produce pre-existing `FAIL [B/D/E]` count/threshold mismatches under `--quick` (hardcoded non-quick expectations vs reduced quick sweeps), unrelated to HIGH-P and not introduced by this target.

## Item 3 — Scope/labels honesty; no milestone 2 claim

**Verdict: PASS.**

The note is explicitly a "research note; witness-facts record only; not Lean-checked". It states "no list-completeness claim, no contest claim, and no milestone-2 completion claim", cites the #506 scope lock, and limits the outside-row claim to the stated threshold rows / low-threshold XREP-R class ("does not claim that HIGH-P is outside every merged branch..."). Labels `[proved]`/`[imported]` are used consistently with the stated convention (finite computation / direct consequence of cited audited definition vs cited audited note). No milestone-2 completion claim and no out-of-scope noise/rate claim appears.

## Repairs

None. No wrong statements requiring narrowing were found (no R-HPW-n repairs).

## Overall for merge into `optimal-noisy`: **PASS**

The HIGH-P witness note is narrow, source-consistent, and verifier-backed for the stated facts. Safe to merge into `optimal-noisy` as a witness-facts record (no milestone-2 claim).
