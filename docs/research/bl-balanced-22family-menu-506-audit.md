# Audit: `B = L` balanced `(2,2)` family residual/menu guard checks

Status: **independent audit note (PASS with repairs).** 2026-12-29, branch
`research/506-s51-bl-balanced-22family-menu-audit-20261229`, based on target
commit `cfde5e615366bd579a5b17678faf5a6f7bf8ffa6`
(`research/506-s51-bl-balanced-22family-menu-20261229`).

Target note: [bl-balanced-22family-menu-506.md](bl-balanced-22family-menu-506.md)
and [verify_506_bl_balanced_22family_menu.py](verify_506_bl_balanced_22family_menu.py).
Scope lock: [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md)
(issue #506, milestone 2, exactly `epsilon=1/20`).

## Checklist

- **Scope lock (`epsilon=1/20`, `B=L`, primitive circular singleton own-length
  `L`-spectrum fibre, unknown length `h>=L>=2`, branching allowed, `n` iid
  uniform-start oriented reads of common length `L`, estimator gets neither
  `h` nor `B`, target `N_A <= C N*(B,L,delta)`, worst-case word-RAM `O(nL)`).**
  PASS. Header and body state exactly `epsilon=1/20`, `B=L`, balanced
  equal-composition primitive length-`L` circular words, scope-lock citation.
  No other noise rate, no general lower bound, no runtime-claim upgrade.
- **No closure claim.** PASS. Header/body/§5 explicitly say "not a
  residual-membership or milestone-2 closure claim" / "No closure of
  O1/O2/O3..." / "no milestone-2 closure".
- **Non-`SEP*` not treated as residual membership.** PASS. Stated in header,
  §2 ("The non-`SEP*` status for `m>=39` is not treated here as residual
  membership"), §3 conclusion, §5.
- **U_BL / O1 guard claims.** PASS with source cross-check. §3 cites
  contest-residual Prop. (c) and reproduces the four guard conditions
  (i)-(iv). `L_cp(C_LO,39)=8.58e12`, `L_cp(C_LO,46)=9.95e12` match
  [bl-contest-residual-506.md](bl-contest-residual-506.md) §2.1. Family
  constant `C >= 18*2^4140+1` gives `L_cp ~ C/R(39) ~ 2^4137.86` (consistent
  with contest-residual's `2^4137.857` for `k=39`); "on the order of 2^4137"
  is accurate. Checked range `L<=240` (`m<=60`) is far below both
  `L_cp(C_LO,*)` and the family-constant `L_cp`; the O1 obstruction is
  structural for this moderate-length family. The note does not claim O1 is
  closed.
- **Tau_*-separation / residual menu (ii).** PASS. §1 proves
  `D_{S_m}(4)=D_{g_m}(4)=4` for all `m>=2` by deviation-set symmetric
  difference with explicit no-intersection argument for `L>=8`. `tau_*(L)` is
  `ceil((2 ln L + ln(21.75))/1.255)`, increasing in `L`, with
  `tau_*(8)=6`, `tau_*(156)=11`, `tau_*(10^6)=25` (recomputed; matches note
  and contest-residual). Therefore `D(4)=4 < tau_*(L)` for all `L>=8`. The
  tau_*-separated SEP* cheap-vote branch is correctly excluded.
- **SEP* / beta / menu (iii).** PASS. Imported/proved lower bound
  `beta(g_m,S_m) >= 2*f^2 + (m-2)*f^4` from
  [bl-balanced-d2next-family-506.md](bl-balanced-d2next-family-506.md);
  `lb38=0.399935334778... < 0.40`, `lb39=0.406532324394... > 0.405` (recomputed).
  Pinned `beta_39=0.40653232439424564...` matches d2next-family. For
  `m<=38` exact beta is `<0.40` (all `m=2..38` recomputed; max at `m=38`).
  Non-SEP* is not promoted to residual membership.
- **Promise/table guards (iv).** PASS as scoped. Correctly reported as
  parameter-dependent on `n,delta,C,B'`; no decision made. Structural sanity
  `4^L(L+1) > 10^30` for `L=80,120,156` is harmless.
- **Near-period / menu-condition interpretation.** PASS. §4 maps the named
  residual obligations to the cited contest-residual/map notes:
  tau_*-separated SEP* menu inapplicable (§1), SEP* certificate menu fails for
  `m>=39`, LO-F promise/table parameter-dependent, Lemma-S log-close
  obstruction satisfied but not a resolution menu, part-(a) proposer listing
  explicitly out of scope. No un-cited menu condition is claimed resolved.
- **Numeric checks.** PASS. Recomputed: `f=(sqrt(57)+1)/30=0.2849944811756917`,
  `ln(1/f)>=1.255`, `tau_*(8)=6, tau_*(12)=7, tau_*(156)=11, tau_*(10^6)=25`,
  `d_log(156)=4.7539`, `d2_log(156)=5.7420`, `lb38/lb39` as above, `D(4)=4`
  for `m=2..60` by verifier, `d(g_m,S_m)=2` for `m=2..60`.
- **Verifier.** PASS. `python3 -I docs/research/verify_506_bl_balanced_22family_menu.py`
  => `OK (checks=10662, m_max=60)`. `--mutate` =>
  `MUTATION FAIL (8 mutations caught)` (exit 1). `python3 scripts/check-research-docs.py`
  => `research documentation integrity checks passed`.

## Repairs

- **R-001 (minor, verifier/note support).** The note claimed "exact checked
  beta is `<0.40` in the range `m=2..38` (finite check in the verifier)" but
  the verifier only pinned `m=38` and did not assert `beta < 0.40` for
  `m=2..37`. The claim is mathematically true (all `m=2..38` recomputed,
  values `0.16926...` to `0.39994...`). Repaired by asserting
  `b < Decimal('0.40')` for every `m<=38` in the checked range.
- **R-002 (minor, verifier/note support).** The header/§2/§3 state
  `beta>0.405` for `m>=39` (SEP* certificate ruled out). The verifier asserted
  `b > 0.40` for `m>=39` but not `b > 0.405` (except pinned `m=39`). Since
  `lb39=2*f^2+37*f^4=0.4065323...>0.405` and the lower bound is increasing,
  this is true for all `m>=39`. Repaired by asserting
  `lb > Decimal('0.405')` and `b > Decimal('0.405')` for every `m>=39` in the
  checked range.

Repairs are local to the verifier and the note's check-count line; no
mathematical claim changed.

## Non-blocking observations

- The terminology around non-SEP* uses `beta>0.40` / `beta>0.405` / `beta^`
  in slightly compressed ways across the cited notes (contest-residual records
  the formal SEP* certificate threshold as `beta^ <= 0.405`, with
  `beta>0.40` as the sufficient obstruction). The audited note's meaning is
  clear in context and does not claim residual membership; no repair needed.
- The verifier defines `d2_log` but does not use it; harmless.

## Verdict

**PASS with repairs (R-001, R-002).** The note's scoped claims are supported:
tau_*-separation fails for the whole explicit family by the proved `D(4)=4`
argument, the SEP* certificate menu fails for `m>=39` by the proved lower
bound, O1 size guard fails for every moderate checked length, and no
residual-membership / O1/O2/O3 / milestone-2 closure is claimed. The two
repairs make the verifier fully support the stated `m<=38` beta range and the
`m>=39` `beta>0.405` claim.

## Ledger

- Question: Independent audit of
  `research/506-s51-bl-balanced-22family-menu-20261229` at
  `cfde5e615366bd579a5b17678faf5a6f7bf8ffa6` (balanced `(2,2)` family
  residual/menu guard checks for #506 milestone 2).
- Result: PASS with repairs R-001, R-002 (verifier assertions strengthened to
  match stated `m<=38` beta range and `m>=39` `beta>0.405`; note check-count
  updated). All scoped claims verified against source notes and recomputation.
- Epistemic class: audit of proved structural/mechanical checks plus finite
  computations; no Lean proof; no residual-membership or milestone-2 closure.
- Assumptions: exactly `epsilon=1/20`; `B=L`; primitive circular singleton
  own-length `L`-spectrum fibre truths of unknown length `h>=L>=2`; branching
  allowed; `n` iid uniform-start oriented reads of common length `L`;
  estimator gets neither `h` nor `B`; O1 requires `L > L_cp(C,k)` as in
  contest-residual; SEP*/menu definitions as in contest-residual/map-v2.
- Evidence: target commit inspected; `python3 -I docs/research/verify_506_bl_balanced_22family_menu.py`
  (`OK (checks=10662, m_max=60)`); `--mutate` (`MUTATION FAIL (8 mutations caught)`);
  `python3 scripts/check-research-docs.py` pass; manual recomputation of
  `tau_*`, `d_log`, `d2_log`, `lb38/lb39`, beta range `m=2..39`, and
  `L_cp` order; source cross-check against contest-residual/d2next-family.
- Failed approaches: none (audit only; repairs were direct assertion
  strengthening).
- Recommended next packet: if this family is pursued further, test the
  remaining parameter-dependent LO-F promise/table guard against concrete
  `(n,delta,C,B')` regimes of interest, or exhibit a larger-length
  balanced candidate satisfying O1 size guard; keep non-SEP* distinct from
  residual membership.
- Branch: `research/506-s51-bl-balanced-22family-menu-audit-20261229`
- Commit: (this audit commit)
