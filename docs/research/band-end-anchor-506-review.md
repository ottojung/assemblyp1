# Audit: band L<h<2L end-anchor/span test note (#506)

Target: `origin/research/506-s51-bandendanchor-20261225` at
`e9907bfa8b78f592d92cd399ac9a67e3c3dbca23` (`research: band end-anchor data-chosen span for candidate heads (#506)`).
Audit base/merge: `research/506-s51-bandendanchoraudit-20261225` based on the target;
`origin/optimal-noisy` merged in (merge-tree clean; no conflicts).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(milestone 2, exactly `epsilon=1/20`).

## (1) Lemma/obstruction statement correct and scoped to band `L<h<2L`

PASS (scoped). The note is explicitly a partial lemma/obstruction in band
`L < h < 2L` (`H_0(h)=2L`, end regime by Lemma B1 of
[band-two-block-506.md](band-two-block-506.md), imported/audited). It states:
- `EA_k(W)` / `SA_k(W)` definitions (end-anchored vs start-anchored fixed
  subfamilies of the tested two-block family, size `<=L-k`) [proved].
- Lemma `EA-cost`: for candidate heads/run exits queried by XREP-2 step (d3),
  `|Q_EA(H)| <= 3V(L-k) <= 6HL`; under the fixed XREP-2 sample `m_2 =
  B(k,e_2,8192 H L^2)` the uniform event `(G_EA)` has failure `<=2^-12`; per-read
  work `3L+3(L-k)` per head, total `<=36HL` per read (below XREP-2 full-regime
  relay term) [proved bound + numerical band instance].
- Lemma `EA-select`: on `(G_EA)` data-chosen minimizer over fixed `EA_k(U)` is
  sound (certificate/refutation by integer counts, C2/RF logic) [proved].
- Proposition `B2-EA` / Corollary: fixed end pattern and start-anchored family
  fail on B2 (`A^{998}C`, `h=1600,L=1000`); end-anchored family contains B2
  certificates but no general completeness claim [proved by exhaustive finite
  check].

Scoping is correct: band only, candidate heads/run exits only, no closure,
no milestone-2 completion, no lower bound, no claim EA_k certifies every band
candidate head or refutes every false pass. It does not change merged labels
and cites imported/audited sources (B1/B2/B3, C2/RF/COST/XREP-2).

## (2) Rerun verifier + `--mutate`

PASS.
- `python3 -I docs/research/verify_506_band_end_anchor.py` => `OK` (A,B,C,L).
- `python3 -I docs/research/verify_506_band_end_anchor.py --mutate` =>
  `MUTATE: FAIL (expected)` (A/B/C/L all fail on flipped claims).

## (3) Arithmetic/witness claims checked

PASS (spot-checked independently, in addition to verifier).
- `klog(1600)=33`, `klog(2000)=34` (matches B2 and band instance).
- B2 witness: `S=A^1098 C A^500 C`, `|S|=1600`, primitive (two C's at distance
  501/1099, gcd 1); `F=S[100:1099]=A^998 C`, `c(F)=1` (only C positions 1098,1599
  satisfy end C; `y=601` fails by `C` at 1098 inside window).
- End pattern (s=0, span 999, `b1=17,b2=16`) has count 2: matches at `y=100`
  and `y=601` only (right block forces `y in {100,601}`).
- End-anchored: for `y=601` left block matches iff it does not straddle `C` at
  1098. `S[601+s : 601+s+17]` contains 1098 exactly for `s in 481..497`, giving
  `A^(497-s) C A^(s-481) != A^17`; for `s<=480` and `s>=498` shadow matches.
  Therefore certificates are exactly `s=481..497` (17 offsets, spans 502..518).
- Start-anchored: left block `A^17` at offset 0 matches at `y=601` for all `d`,
  and exhaustive verifier confirms no `d` gives count 1 (count >=2).
- Cost arithmetic: `V=2H=4000`, `Q_EA <= 6H(L-k)=12,000,000*(966)=?` but bounded
  by `6HL=12,000,000`; per-read work `36HL=72,000,000`; `m_2=3.7077e10` (B_sample,
  `e2=1/10000`, `X=8192*H*L^2=16,384,000,000`); total `m_2*36HL=2.6695e18`;
  budget `c_X2*c_B*h^4*u=1.5e11*(1/52500)*1600^4*3=5.6176457e19`; ratio `0.04752`.
- Union bound: per-member Bernstein failure `<=2/X = 2/(8192 H L^2)` (XREP-2
  B-form), so `|Q_EA|*2/X <= 12HL/(8192 H L^2)=3/(2048 L) <= 3/819200 < 2^-12`
  for `L>=400`.

## (4) No closure/milestone-2 claim

PASS. Note states "No closure claim for band `L<h<2L` and no milestone-2
completion claim", "no general completeness theorem for `EA_k` on band candidate
heads", "no lower bound", and "does not re-audit XREP-2". Headline/summary are
partial ("Partial lemma/obstruction...").

## Repairs applied (this audit)

- **R-BEA-1 (proof-text arithmetic):** corrected Lemma EA-cost union-bound text.
  The target note had a garbled formula
  (`<= |Q_EA(H)| * 2 / (49152 H^2 L) <= 2^-12` using `H>=h` and
  `6HL <= 6H^2L/H <= 6H^2L`) and an irrelevant/wrong threshold
  (`6HL <= hL^2` for `L>=6`). The correct bound is
  `|Q_EA|*2/X <= 12HL/(8192 H L^2)=3/(2048 L) < 2^-12` (`L>=400`), using the
  XREP-2 Bernstein parameter `X=8192 H L^2`. The mathematical claim and
  numerical instance were unchanged/correct; verifier already passed.

## Residual risk / non-claims

- Not Lean-checked (as stated). No claim that EA_k is complete for all band
  candidate heads or that B2 is outside existing proposer rows.
- The note uses the XREP-2 sample/Bernstein form as imported/audited; this audit
  rechecks the local arithmetic/witness only.
- Candidate-head count `3V` is a safe upper bound over discovered vertices.

Overall for merge into `optimal-noisy`: **PASS with repairs (R-BEA-1 applied).**
