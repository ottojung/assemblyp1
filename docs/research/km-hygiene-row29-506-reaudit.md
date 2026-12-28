# Re-audit: km-hygiene-row29-506.md repair (M2 #506, epsilon=1/20 only)

**Verdict: PASS.**

Re-audited target (already pushed, not edited here):
`origin/kmhygiene-repair-r1` @ `82d914cdb4b605dd59940fa83e376c2144702f73`
("Repair K_M/row-29 hygiene note for R-KMHA-1..R-KMHA-2 (#506 M2)").

Prior audit (FAIL, minor repairs required):
`origin/research/506-km-hygiene-row29-audit-20261228` @
`e44ab3a595174a2e206ee6ce4698574ee536b6c5`
(`docs/research/km-hygiene-row29-506-audit.md`), which required R-KMHA-1 and
R-KMHA-2.

Scope lock (re-read): `docs/research/joint-input-linear-goal-506.md` (M2 only,
exactly `epsilon = 1/20`, primitive circular singleton own-length `L`-spectrum
fibre, unknown `h >= L >= 2`, common read length `L`, `n` iid uniform-start
oriented reads, estimator gets neither `h` nor `B`, target
`N_A <= C N*(B,L,delta)` uniformly in `B >= L` and `0 < delta <= 1/8`,
worst-case word-RAM `O(nL)` for `n >= 1`). No other noise rates. No closure
claim.

## Checklist

1. **R-KMHA-1 applied correctly?** **PASS.** The stale "row 29 constant still
   unquantified in source/map" claim is repaired. The note now distinguishes
   source-side quantification from v2 map wording:
   - Row-29 bullet: "The source now gives an explicit sufficient `C = C_Q(Q)`
     via R-MLC-1 (`C_Q(Q)=160000*(8*Q^2*16^Q+2)`, Q-dependent, not claimed
     optimal; [monotone-lap-cq-506.md](monotone-lap-cq-506.md)); the v2 map
     row/§1.3 still carries the \"sufficiently large fixed integer `C = C_Q`\"
     / judgement wording (v2 line 312 and row 29 / §1.3)."
   - Dependency bullet: "row 29 contributes a source-quantified but Q-dependent
     constant (R-MLC-1; v2 still records judgement/absolute wording); `K_M`
     contributes the Lemma-M/Guard-M side."
   - Remaining-obligation checkbox: "Row 29 constant: source explicit via
     R-MLC-1; v2 map wording still judgement." with formula and citation to
     `monotone-lap-cq-506.md`, plus the separate map-hygiene follow-up
     (cite R-MLC-1 in v2) left as a non-done hygiene packet.
   This matches R-KMHA-1's requested direction (acknowledge R-MLC-1 source-side
   quantification; keep v2 judgement/absolute wording caveat separate).

2. **R-KMHA-2 applied correctly?** **PASS.** Where `C_Q` is named, the note now
   points to R-MLC-1 / `monotone-lap-cq-506.md` and states Q-dependence / not
   claimed optimal:
   - Row-29 bullet includes `via R-MLC-1 ... [monotone-lap-cq-506.md]`.
   - B-independence row-29 bullet includes "explicit sufficient
     `C_Q(Q)=160000*(8*Q^2*16^Q+2)` (R-MLC-1, Q-dependent, not claimed optimal;
     [monotone-lap-cq-506.md](monotone-lap-cq-506.md))" and clarifies
     "B-independent (depends on Q only, not on B)".
   A reader is no longer sent back to the pre-R-MLC-1 reading.

3. **Formula/source consistency (spot check).** **PASS.** The cited formula
   `C_Q(Q)=160000*(8*Q^2*16^Q+2)` matches
   `docs/research/monotone-lap-cq-506.md` (R-MLC-1: `K_Q := 8*Q^2*16^Q + 2`,
   `C_Q(Q) := 160000 * K_Q`, "explicit sufficient bound, not a claimed
   optimum"). The note does not claim the bound is optimal and does not change
   the monotone-lap subclass theorem.

4. **K_M/row-29 restatement still accurate; no scope drift/closure claim?**
   **PASS.** The unrepaired K_M parts remain intact: quantified K_M formula/value
   (`K_M^{res}(h) <= 20*h^4`, `K_M_word(h) <= 20*C_word(c0)*h^4`, max
   `T/h^4=11.875` at `h=2`) matches `km-quantified-506.md`; row-29/K_M dependency
   and R-V2-5 equality-caveat coupling remain consistent with v2
   (`C >= 17500 k K_M`, `K_M > 2^4123`, `K_M` not quantified / `C_LO(k)` quoted
   at `K_M = 10^9`). B-independence and word-RAM dependence remain explicit and
   accurate (no ambient-`B` dependence; `C_word(c0)` residue/word normalization;
   `O(nL)` scope preserved). The note keeps "No new mathematical claim" /
   "No new theorem, no milestone-2 closure claim" and the M2 epsilon=1/20 scope
   lock. No other noise rates, no general lower bound, no milestone completion.

5. **`python3 -I docs/research/verify_506_km_hygiene_row29.py` run;
   non-vacuous?** **PASS.** Exit 0 on the repaired branch, output
   `verify_506_km_hygiene_row29: OK`. Non-vacuous: it asserts scope/no-closure
   markers, row-29/K_M dependency strings (including R-V2-5 / `17500 k K_M` /
   `K_M = 10^9`), quantified K_M formulas/values, B-independence and word-RAM
   strings, >=4 completed and >=3 remaining checkboxes, the R-KMHA-1/2 repair
   strings (`R-MLC-1`, `C_Q(Q)=160000*(8*Q^2*16^Q+2)`,
   `monotone-lap-cq-506.md`, "source explicit via R-MLC-1; v2 map wording still
   judgement"), consistency with `km-quantified-506.md` and v2 R-V2-5 strings,
   and sampled K_M^{res} arithmetic (`h=2,3,4,5,10,100,1000,20000`, including
   the `h=2` max case `190/16=11.875`, `X(2)=11`, `P(2)=5`, `need(2)=7`).
   It is not a full proof; the full finite+asymptotic K_M argument is cited to
   `verify_506_km_quantified.py` / `km-quantified-506.md`.

6. **`python3 scripts/check-research-docs.py` passes?** **PASS.**
   `research documentation integrity checks passed`.

## Repairs

No remaining R-* repairs. R-KMHA-1 and R-KMHA-2 are applied correctly.

## Non-blocking notes

- R-KMHA-N1 (carried): the v2 map still carries row-29 judgement/absolute
  wording and "K_M not quantified" text; a separate map-hygiene packet may cite
  R-MLC-1 and `K_M^{res} <= 20*h^4` without changing any theorem/closure claim.
- R-KMHA-N2 (carried): the verifier samples K_M arithmetic and relies on
  `verify_506_km_quantified.py` for the full finite+asymptotic argument, which
  is acceptable given the cited source and no-new-math scope.

## Evidence

Commands run on `origin/kmhygiene-repair-r1` @ `82d914cd` (this audit branch):

```sh
python3 -I docs/research/verify_506_km_hygiene_row29.py
# verify_506_km_hygiene_row29: OK

python3 scripts/check-research-docs.py
# research documentation integrity checks passed

python3 -I docs/research/verify_506_km_quantified.py
# OK: K_M quantified ... max T/h^4=11.875000 at h=2 ...

python3 -I docs/research/verify_506_proof_hygiene_km_lemma_m.py
# OK: K_M Lemma M hygiene verified ...
```

No files on the target branch were modified.
