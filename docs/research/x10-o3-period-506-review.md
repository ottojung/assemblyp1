# Independent audit of x10-o3-period-506.md (#506 milestone 2, exactly `eps = 1/20`)

Status: **independent audit, 2026-12-23, PASS with repairs R-O3PD-1 to
R-O3PD-2.** The audited target is
[x10-o3-period-506.md](x10-o3-period-506.md) and
[verify_506_x10_o3_period.py](verify_506_x10_o3_period.py) on branch
`origin/research/506-s50-o3period-20261223` at
`4fb15dd298df7f2415dea08d2e750bac72193ea8` (note commit; this audit is
carried on `research/506-s50-o3periodaudit-20261223`). I did not write the
target packet. I checked it from scratch.

Documents read before starting, in their repaired/audited forms: the scope
lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md); the
O3/E16 entry of [m2-gap-map-506.md](m2-gap-map-506.md) (including its
AUDIT-STATUS lines); [x10-o3-fend-506.md](x10-o3-fend-506.md) and
[x10-o3-fend-506-review.md](x10-o3-fend-506-review.md) (R-O3FD-1);
[x10-o3-forceshort-506.md](x10-o3-forceshort-506.md) and
[x10-o3-forceshort-506-review.md](x10-o3-forceshort-506-review.md)
(R-O3FS-1..6); [x10-o3-force-506.md](x10-o3-force-506.md) and
[x10-o3-force-506-review.md](x10-o3-force-506-review.md) (R-O3F-1..4);
[x10-o3-claim-506.md](x10-o3-claim-506.md) and
[x10-o3-claim-506-review.md](x10-o3-claim-506-review.md) (R-O3CL-1..2). I
also read the existing 2026-12-21 review/audit verifier already present on
the target branch as context, but the algebraic checks, verdicts and audit
verifier below are my own.

Scope lock (recalled): #506 milestone 2, exactly `eps = 1/20` symmetric
substitution; primitive circular singleton own-length `L`-spectrum fibre
truths of unknown length `h >= L >= 2`; branching allowed; `n` iid
uniform-start oriented reads of common length `L`; estimator gets neither
`h` nor `B`; target `N_A <= C N*(B,L,delta)` uniformly in `B >= L` and
`0 < delta <= 1/8`; worst-case word-RAM `O(nL)` for `n >= 1`.

## Commands run

- `python3 docs/research/verify_506_x10_o3_period.py` -> `OK` with the note's
  pinned counts (`A_cases=6896 A_checks=216952 B_forms=4590 B_coords=160614
  B_sharp=168 C_forms=4590 C_coords=160614 C_nonperiod=168 D_cases=330
  D_coords=12804 D_general=2609 D_rho0=1974 E_count=168
  E_digest=1036796964742550547 E_maxima=(1,2,3,5,5,9,9) F_direct=120
  F_period=120 G_checks=79600 H_refl=2304 H_zeros=(2,2) I_scale=3136
  I_short=28880 I_tail=33560`).
- `python3 docs/research/verify_506_x10_o3_period.py --mutate` -> `OK`
  (`M_caught=10 M_total=10`).
- `python3 docs/research/verify_506_x10_o3_period_audit.py` -> `OK` (my
  independent audit verifier, written from scratch, no code shared with the
  packet verifier; definitional `n_11` engine; default run; see pins in the
  script).
- `python3 docs/research/verify_506_m2_gap_map.py` -> `OK m2-gap-map (116 checks)`.
- `python3 scripts/check-research-docs.py` -> `OK (research docs)`.

## Verdicts

| # | Item | Verdict | Notes |
|---|---|---:|---|
| 1 | PERIOD/ID-CUT/S0 bound status correct: proved symbolically vs computed exact vs still open; slip bookkeeping in Lemma E-ID-BAND and algebra of Theorem ID-CUT checked line by line | **PASS with repair R-O3PD-2** | I re-derived Lemma E-ID-BAND line by line: the decomposition `b = Delta ++ e`, the circular slips `p_{j-s+m}=p_{j-s}+Delta_{j-s}` and `p_{j+s-m}=p_{j+s}-Delta_{j+s-rho}`, `V_{s+q}=V_s`, `T_{s+q}-T_s = sum_{j=s}^{s+q-1} b_j Delta_{j-s}` cancelling the `b_{j+s}` part of `Q_{s+q}-Q_s`, `U_s = -sum_{u<s} e_{G-s+u} Delta_u` and `U_{s+q}-U_s = -sum_{a<q} e_{G-s-q+a} Delta_a`, and the boundary `b_{j+s+q}=e_{j+s}` for `j+s < G` all check. I re-derived Theorem LIMIT-FORM: the phi support/values `phi_x=0` for `x<G-k`, `phi_x=-Delta(x+k-rho)` for `G-k<=x<G` are correct; the cross terms `phi_x F(...)` and `phi_x phi_{x+s}` vanish under `s>=k` (the latter because `x>=G-k, s>=k => x+s>=G` contradicts `x<G-s`); `P1-P2=-R(s)` and `Phi1=Phi2` are correct; the boundary uses `G>=s+q+k` for `s+j < G-k` and uses `s>=k` for `G-s-q+j < G-k` (the note's parenthesis attributed this to `s>=k` only; repaired as R-O3PD-2). Lemma PERIOD follows (q-periodicity of R,F). Theorem ID-CUT algebra checks: `sum_c Delta(c)F(c+rho)=sum_c Delta(c-rho)F(c)`, `sum_c W(c)F(c+rho)=sum_c W(c-rho)F(c)`, `R(rho)=sum_c F(c-rho)F(c)`, giving `L_s = sum_c [W(c-rho)-Delta(c)]F(c) = 2S(k)-2P = -cut_k`; the final S-expansion also checks. Statuses are correct: E-ID-BAND/LIMIT-FORM/PERIOD/ID-CUT/S0-BOUND-STRONG/TAIL-LOCUS/SHORT-CLOSE-ALL are proved (SHORT-CLOSE-ALL on audited imports); sharpness/S0 table/containment/range arithmetic/instances are COMPUTED exact; LIMIT-Z in full is CONJECTURE (reduced to prefix reverse inclusion); middle k range, general E-FORCE/ROT-CLS-(1) there, and c=3 remain OPEN/NOT STARTED. |
| 2 | No claim that c=2 short-end is closed unless actually proved; no c=3 started; O3/E16 stays OPEN | **PASS** | The note claims SHORT-CLOSE-ALL "PROVED on the audited SHORT-CLOSE imports" and states the short end is settled for every d on those imports; this is supported by the proved S0/ID-CUT/PERIOD plus audited SHORT-CLOSE/SHORT-FORCE/REFL/EFORCE-ROTCLS/LIMIT-REDUCTION. It does not claim the whole c=2 middle range or O3 closed. `c=3` is explicitly NOT STARTED. O3/E16 remain OPEN throughout (note, verdict table, ledger, gap-map). |
| 3 | Imports used at audited/repaired scope only; no refuted claim retried | **PASS** | Imports named with repair/audit scope: TWO-ARC-CLASS, C2-FORM/C2-DEFECT/E-SYSTEM (R-O3RC2-1), E-FIX, E-RHO0, E-FORCE-0, EFORCE-ROTCLS (R-O3R-3), CUT-A-KERNEL, M-IND, L-IND (R-O3L), LIMIT-REDUCTION (R-O3F,R-O3L), TAIL-CUT/LIMIT-CONTAIN (R-O3LZ), REFL (R-O3SH-2 bijection only), SHORT-FORCE, BASIS-2, SHORT-CLOSE (R-O3FS-4). No removed/refuted claim is retried: LIMIT-FORCE(1) is recorded false (not used), unrestricted periodicity is refuted and not retried (PERIOD is restricted to `s>=k`), rotation is not used/refuted-at-q=6 not retried, LIMIT-Z is kept as CONJECTURE (not used as theorem), no set-equality/fixed-instance-span/plain-reversal claim. ID-CUT was formerly a conjecture (R-O3SB-6/R-O3IC-1..3) and is proved here -- that is a proof, not a retried refuted claim. |
| 4 | Internal consistency: branch/commit metadata, scope lock, and ledger match actual content | **PASS with repair R-O3PD-1** | Scope lock matches #506 milestone 2 exactly (`eps=1/20`, unknown h, common L, neither h nor B known, N_A <= C N*(B,L,delta), B>=L, 0<delta<=1/8, O(nL)). The note/verifier counts match the rerun. Metadata in the note header/ledger still named old branch `research/506-s50-o3period-20261221` and base `a8d51802`; repaired to the actual target branch/commit context (R-O3PD-1). The O3 gap-map paragraph already carried an AUDIT-STATUS but the paragraph text still said "has not been independently audited" -- left as historical paragraph text with the AUDIT-STATUS present (no label upgrade); this audit adds its own AUDIT-STATUS. |
| 5 | Verifier rerun confirms pinned/non-vacuous checks; independent audit verifier provided | **PASS** | Packet verifier rerun: default `OK` with all pinned counts; `--mutate` `10/10`. Checks are pinned and fatal (`check` raises, `main` returns nonzero on failure), exact integer/bitmask arithmetic, no randomness/floating point in decisions. My independent audit verifier `verify_506_x10_o3_period_audit.py` (stdlib only, no code shared with packet verifier, definitional `n_11` model) independently confirms E-ID-BAND (`6896/216952`), LIMIT-FORM/PERIOD (`2898/82782` at q<=8, sharp 112), ID-CUT (`330/12804`, general 2609, rho=0 1974), S0 table (`168`, maxima/digest matching), containment (`120/120`), range arithmetic (`79600`), and TAIL-LOCUS forward+reverse (`28880/33560`, `48624` zero-set checks), plus `5/5` mutations caught. |

## Repairs made

- **R-O3PD-1 (2026-12-23, metadata consistency):** updated stale branch/commit
  metadata in `x10-o3-period-506.md` header/ledger to record the actual target
  branch `origin/research/506-s50-o3period-20261223` at `4fb15dd2...` and this
  audit branch/commit context; no mathematical claim changed.
- **R-O3PD-2 (2026-12-23, expository):** in `x10-o3-period-506.md` Theorem
  LIMIT-FORM proof, clarified the side-condition parenthesis: `s+j < G-k`
  uses `G >= s+q+k` (the stated limit side condition), while `G-s-q+j < G-k`
  uses `s >= k`; the previous parenthesis attributed both to `s>=k` only.
  No formula or conclusion changed.

## Residual risk / not claimed

- The note proves the short-end remainder closure on audited imports
  (PERIOD/ID-CUT/S0 bound + SHORT-CLOSE/SHORT-FORCE/REFL/EFORCE-ROTCLS), not
  the whole c=2 middle k range at `d=q`.
- `LIMIT-Z` in full remains a CONJECTURE (tail locus proved; prefix reverse
  inclusion open).
- Middle `k` range at `d=q` (`min(k,G-k) >= q`), `E-FORCE`/`ROT-CLS-(1)` there
  in general, and `c=3` remain OPEN/NOT STARTED.
- O3/E16 remain OPEN. No leaf upgraded. Milestone 2 is not complete.
- No Lean, no axiom/sorry/admit, no general lower bound, no other noise rates.

## Non-blocking (audit)

- The independent audit verifier checks B/C at `q<=8` (packet checks `q<=9`)
  to keep runtime/memory small; A/D/E/F/G/H cover the packet's stated ranges.
  The packet verifier itself was rerun at its full default ranges.
- Block I in the packet/audit checks the forward inclusion on the prefix
  (`locus ⊆ zeros(prefix)`) empirically; the note correctly leaves this as
  the missing LIMIT-Z direction (not proved for s<k).

Overall for merge into `optimal-noisy`: **PASS with repairs R-O3PD-1, R-O3PD-2 (metadata + LIMIT-FORM side-condition wording only; no theorem/count changed); O3/E16 remain OPEN.**
