# Audit: explicit constants for session-44/45/46 rows and Lemma M / K_M (row 29) (#506)

Status: **independent audit note** (read-only review; not a proof; not Lean-checked).
Date: 2026-12-26.
Auditor packet: `research/506-s51-row29constaudit-20261226` (based on `origin/optimal-noisy` at `7e79ee4f`).
Target under audit: `origin/research/506-s51-row29const-20261226` at `87d92331` ("docs: explicit constants for session-44/45/46 rows and K_M (#506)"), files `docs/research/row-constants-506.md` and `docs/research/verify_506_row_constants.py`.

Scope lock (read and respected): [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md) (issue #506 milestone 2, exactly `epsilon=1/20`, primitive circular singleton own-length `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid uniform-start oriented reads of common length `L`, estimator gets neither `h` nor `B`, target `N_A <= C N*(B,L,delta)` uniformly in `B>=L` and `0<delta<=1/8`, worst-case word-RAM `O(nL)` for `n>=1`). No other noise rates, no general lower-bound claim, no milestone completion claim.

## Inputs read

- `HANDOVER.md` (absent on this worktree/base; no handover file present).
- `docs/research/joint-input-linear-goal-506.md` (scope lock).
- Target note: `docs/research/row-constants-506.md` (from target branch).
- Target verifier: `docs/research/verify_506_row_constants.py` (from target branch).
- Referenced source notes (on base/target as present): `docs/research/separated-length-certificate-506.md`, `docs/research/bounded-ambiguity-length-certificate-506.md`, `docs/research/gap-elimination-markers-506.md`, `docs/research/tournament-bgl-506.md`, `docs/research/list-completeness-map-506.md`, `docs/research/composition3-promise-506.md`.
- Referenced review/audit context: `docs/research/tournament-bgl-506-review.md`, `docs/research/list-completeness-map-506-review.md`.

## Checks performed

1. **Diff / merge-clean:** target branch is one commit above `origin/optimal-noisy` (`7e79ee4f`); diff adds only the two target files. Merge-clean vs `origin/optimal-noisy`. No merge performed.
2. **Verifier (target branch):** `python3 -I /tmp/opencode/verify_506_row_constants.py` -> `OK: 220152 checks passed (A separated  B bounded-ambiguity  C markers  D K_M/Lemma-M  E sanity)`.
3. **Mutation:** `python3 -I /tmp/opencode/verify_506_row_constants.py --mutate` -> `MUTATION OK: 5/5 mutations detected` (exit 1 as designed).
4. **Research-doc integrity:** `python3 scripts/check-research-docs.py` passed on a detached worktree at the target commit (`87d92331`): `research documentation integrity checks passed`.
5. **Mathematical spot checks against cited sources** (manual):
   - Separated-length certificate: `m=2^18 L^3`, `g=u+2=t+2`, guard `(m+1)g <= n1=floor(n/2)` => `n >= 2*(m+1)g`; bound `2*(2^18+1/8)*(5/3)=873813.75 <= 873814` for `u>=3, L>=2`. Second-block guard domination matches source (`n2 >= 97*h_hat*(u+2+b_{h_hat})`, `h_hat < 2L`, `b_{h_hat}=ceil(log2 h_hat)`) and is far below the `(2^18 L^3+1)(u+2)` budget. `X5(2)` conversion `N* >= c_B h^4 u/L`, `c_B=ln 2/(684*v5)`, `v5=45472/855` matches composition3-promise/tournament-bgl; `c_q <= 873814/c_B < 4.586e10` follows. Consistent with separated-length-certificate-506.md.
   - Bounded-ambiguity: `C_Q=2^28 (Q+1)^2`, `m=C_Q L^3`, same guard algebra gives `n >= 2*(C_Q+1/8)*(5/3) L^3 u`. Spot-checked Q=1: `(10/3)*(1073741824+1/8)=3579139413.75`, ceiling `3579139414` (matches). Source's generator-guard domination (`n2 >= 2(C_gen+1)L(t+2+2b)`) is correctly left as [judgement, cited] with `C_gen` not re-derived.
   - Gap-elimination: `R=8 => V=90*R^2+100=5860`, `S_cert=(u+4)*2^14*V*L^3=96010240*(u+4)*L^3 <= 224023894*L^3*u` (`(u+4)/u<=7/3`). `R4=16 => S_rec=512*R4^2*L^2*(t+ceil(log2(8L))+8)=131072*L^2*(...) <= 349526*L^3*u` (`ceil(log2(8L))<=3+ceil(log2 L)`, `(14+ceil(log2 L))/(3L) <= 8/3`). `S_sel=32768*L^2*sum_{j=0}^{J-1}(t+j+8)`, `J=ceil(log2 K)`, `K=4+16*s_max+64*binom(s_max,2)=32*s_max^2-16*s_max+4 <= 26*L^2` (note uses safe `33*L^2`). Total `224023894+349526+1496406=225869826`. Matches gap-elimination-markers-506.md formulas.
   - Lemma M / `K_M`: source gives `O(h^4)` membership test (primitivity/sort/sieve/CRT determinant) with `X/pi(X)` bounds (`X <= 8(h log2 h + 2h)+64`, `pi(X) <= 3h+20`, checked to 20000 in tournament-bgl verifier [C]). Target's modular-op decomposition `N_mod(h) <= pi(X)*(2*h^3+2*h) + 10*X*log2(X+2) + h^3` is a conservative explicit count consistent with the source's `O(V^3+h)` per-prime and sieve terms; the verifier confirms `<=33*h^4` for `h=2..20000` (and tighter for `h>=5,100`). The note correctly does not fix `C_word(c0)` and keeps `K_M` model-dependent only through fixed word arithmetic. The map's `K_M=10^9` placeholder is described as loose/safe, which matches tournament-bgl/list-completeness-map usage.

## Findings

### No mathematical/correctness defect found

- The extracted constants are algebraically correct and match the cited source notes' formulas/guards.
- The `X5(2)` conversion is cited and applied consistently.
- The note does not change merged theorem labels, does not claim milestone 2, does not introduce other noise rates, and does not claim a general lower bound.
- Scope lock is explicitly restated and respected.

### Minor repair recommendations (non-blocking)

1. **Verifier [C] universal-wording mismatch (small).** The note states `J <= 3L` and `J*(J+15)/2 <= 128*L` as "both checked in verifier [C]"; verifier [C] checks these only for `L=2..500`. The inequalities are true for all `L>=2` (since `J <= ceil(log2(33*L^2)) = O(log L)`), but the note should say "checked for `L=2..500`; asymptotically clear for all `L>=2`" (or add an explicit small-`L`/asymptotic proof).
2. **Section 5 wording nit.** "the actual modular-operation coefficient is `<= 8`" should read `<= 8*h^4` (for `h>=5`, as checked) to avoid ambiguity.
3. **Lemma-M universality phrasing (small).** The note says `<= 33*h^4` uniformly and cites the verifier to `h=20000` plus the source's Rosser-Schoenfeld asymptotic argument. This is acceptable, but the ledger/result line could more explicitly label the `h>20000` extension as "finite check to 20000 + cited asymptotic shape from tournament-bgl", not a standalone new asymptotic proof.

These do not affect the stated constants or the map's hygiene use.

## Verdict

**PASS with repairs** (minor wording/coverage clarifications recommended; no mathematical defect found).

## Ledger

- Question: Do the row-constants/K_M claims in `row-constants-506.md` / `verify_506_row_constants.py` (branch `origin/research/506-s51-row29const-20261226`, `87d92331`) match the cited session-44/45/46 and tournament-bgl sources, with scope lock intact and no closure claim?
- Result: Constants and algebra match cited notes; verifier passes (220152 checks) and mutation passes (5/5); research-doc check passes on the target commit; target is merge-clean over `origin/optimal-noisy`. Minor non-mathematical wording/coverage repairs recommended (verifier [C] range vs universal phrasing; one `<=8`/`<=8*h^4` wording nit; Lemma-M universality phrasing).
- Epistemic class: audit/review judgment grounded in cited source notes, direct algebraic spot checks, and executed finite verifiers (not Lean-checked; not a new proof of the source notes).
- Assumptions: cited source notes are read as the intended references; X5(2)/c_B values as used consistently across composition3-promise and tournament-bgl; word-RAM model as in tournament-bgl.
- Evidence: `git diff origin/optimal-noisy..origin/research/506-s51-row29const-20261226`; `python3 -I /tmp/opencode/verify_506_row_constants.py` (pass); `--mutate` (5/5 detected); `python3 scripts/check-research-docs.py` on target commit (pass); manual formula checks recorded above.
- Failed approaches: none needed; no code/math repair applied (audit-only packet).
- Recommended next packet: apply the three minor wording/coverage clarifications to `row-constants-506.md` (and optionally extend verifier [C] to justify/cover the universal J bounds) on a follow-up proof-hygiene branch, then re-audit.
- Branch / commit: `research/506-s51-row29constaudit-20261226` / (this commit).
