# hL38: fail-closed boundary for naive mod-p residue-majority alignment in the h=L p|L near-periodic regime (#506, exactly epsilon = 1/20)

Status: research note; not independently audited; not Lean-checked. 2027-01-02, written against `origin/optimal-noisy` at `8b0b12719` (worktree, depth as checked out), with no `spread-nearperiodic-hL*` notes present on this worktree. This packet does **not** claim novelty relative to unmerged hL1-hL37 packets that may exist outside this worktree; it records one explicit fail-closed obstruction / certified boundary that is not certified on `origin/optimal-noisy`.

It uses [spread-near-constant-proposer-506.md](spread-near-constant-proposer-506.md) (unmerged, unaudited handover note, read from commit `dcd9b4b0` for context only; no claim here depends on its proofs) §8.3, which sketches a mod-p alignment route for near-periodic words with period dividing `L` and states: "What is not proved is the conditional bias. The phase estimate is a function of the same read, so `chi` is unbiased only on the event that the phase is right. The bias is at most `L` times the misalignment probability, and it must stay below `1/(4L)`. That asks for `L/p >= C ln L` copies and at most `L/(Cp)` defects per residue class." It also uses the scope lock [joint-input-linear-goal-506.md](joint-input-linear-goal-506.md). No leaf label is changed, no merged note is edited, and milestone 2 is not claimed. Scope lock: exactly epsilon = 1/20, primitive circular singleton own-length L-spectrum fibre truths of unknown length h>=L>=2, h=L in this packet, branching allowed, n iid uniform-start oriented reads of common length L, estimator gets neither h nor B.

Every claim carries one of the labels [proved], [numerical], [judgement]. [proved] means proved here by elementary probability/combinatorics or by exact finite computation in the verifier. Links are relative to `docs/research/`.

## 1. Regime (h=L, p|L near-periodic, spread)

Fix `L >= 2`, `p` a proper divisor of `L`, `m = L/p >= 2`. Let `V` be a primitive word of length `p` over `{A,C,G,T}` and let `S` be a primitive word of length `L` with

```
D_p(S, V) := #{ i in Z_L : S_i != V_{i mod p} } = t,   1 <= t <= L/8.
```

This is the p|L near-periodic h=L regime (near `V^{L/p}`). The "spread" subcase relevant to the §8.3 sketch is when no residue class `R_j = {j + r p : r in Z_m}` carries too many defects: `t_j := #{r : S_{j + r p} != V_j} <= m/8`.

A read is `Y_i = K(S_{R + i})`, `i in Z_L`, with `R` uniform on `Z_L`, `K(a|a)=19/20`, `K(b|a)=1/60` for `b!=a`, independent across positions [imported: §0 conventions of the spread-near-constant note].

## 2. Naive mod-p residue-majority alignment (the §8.3 ingredient)

For a read `Y` and a candidate phase `phi in Z_p`, define the per-residue majority letter

```
Maj_{phi,j}(Y) := argmax_{b in {A,C,G,T}} #{ r in Z_m : Y_{phi + j + r p} = b },   j in Z_p,
```

with ties broken by a fixed deterministic rule. The naive alignment of §8.3 takes `phi` to be the phase whose residue profile best matches a reference `V^` (or, in the sketched form, matches `V` up to rotation). The sketch's conditional-bias requirement is: the misalignment probability must be at most `1/(4L^2)` per read so that the bias on the same-read chi statistic is at most `L * (1/(4L^2)) <= 1/(4L)`.

## 3. Lemma A (per-residue majority, exact boundary)

Let a residue class contain `m` positions, of which at least `7m/8` have true letter `a = V_j` and at most `m/8` are defects (true letter != `a`). Let `X` be the number of those `m-t_j` non-defect positions observed as `a` in one read. Then `X ~ Bin(m-t_j, 19/20)` and

```
P(Maj_j != a) <= P(X <= m/2) <= exp(-2 * ((m-t_j)*19/20 - m/2)^2 / (m-t_j)).
```

[proved: Hoeffding's inequality on the lower tail; the defect positions are ignored conservatively. Verifier [A] checks exact binomial tails and the Hoeffding bound.]

Consequences (exact in verifier [A]):
- m=2, t_j=0: P(not clean majority) = 39/400 = 0.0975, with P(clean correct)=361/400, P(tie)=19/200, P(wrong)=1/400.
- m=8, t_j<=1: P(Maj_j != a) <= 3.757043e-03 (exact).
- m=40, t_j<=5: P(Maj_j != a) <= 3.801569e-11 (exact), Hoeffding <= 4.396385e-05.
- m=80, t_j<=10: P(Maj_j != a) <= 7.104948e-21 (exact), Hoeffding <= 1.932820e-09.

## 4. Corollary B (certified alignment-profile ingredient, large m)

Assume `h=L`, `p|L`, `m=L/p >= 80`, and `t_j <= m/8` for every residue class `j`. Then for one read, by union bound over `p <= L/80` residue classes,

```
P(exists j : Maj_{R mod p, j}(Y) is wrong for the true phase R mod p)
    <= p * 7.104948e-21 <= L * 8.881185e-23.
```

In particular this is <= 2^{-u-2} for every `L <= 2^60` and `u <= 10^6`. [proved by Lemma A and union bound; verifier [B].]

This certifies only the **per-residue profile correctness at the true phase** (an ingredient). It does NOT certify the full §8.3 decoder: selecting the phase uses the same read (conditional-bias issue remains), and the full alignment/mismatch test is not written. No closure claim.

## 5. Proposition C (fail-closed obstruction, small m = L/p)

There is an explicit primitive near-periodic h=L witness family in which the naive per-residue majority alignment of §8.3 fails for a constant fraction of residues per read, hence cannot satisfy the §8.3 bias condition `P(misalignment) <= 1/(4L^2)`.

**Witness family F2 (m=2).** For every even `L >= 400`, let `p=L/2`, `V = A^{p-1}C` (primitive length p), and `S = V V'` where `V'_0 = C` and `V'_i = V_i` for `i!=0`. Then [proved, verifier [C]]:

1. `|S| = L = h`, `m = L/p = 2`.
2. `D_p(S,V)=1` (one defect), so `S` is in the p|L near-periodic regime with one spread defect.
3. `D(S, rot_p S) = 2` (the two positions where the copies differ), so `D(S) <= 2 < tau_0(L)` for `L >= 400` (near-periodic / near-alternation of the two copies).
4. `S` is primitive (exact period check in verifier [C] for the concrete instances; for the family, a period `d | L` would force `V=V'$ unless `d=L`, and the single defect at position 0 breaks all proper periods).
5. For one read at the true phase, each background residue has exactly 2 copies and per-residue non-clean probability 39/400 = 0.0975 (Lemma A, m=2). The probability that all `p` residues are simultaneously clean is `(361/400)^p = (361/400)^{L/2}`. For `L=400` this is < 1.23e-9; for every `L >= 20` it is < 0.36 and it decays exponentially in `L`.
6. Therefore naive per-residue majority alignment fails the §8.3 condition `P(misalignment) <= 1/(4L^2)` by an exponentially large margin for all `L >= 400` in this family. [proved by (5).]

**Interpretation (judgement).** The obstruction is not that the p|L regime is impossible; it is that the sketch's "per-residue majority letter" alignment is fail-closed when `m=L/p` is below the `C ln L` copy threshold named in §8.3. It leaves open: (i) large-m certified alignment with an explicit same-read bias bound, (ii) a different alignment statistic that works at small m, and (iii) the full p|L decoder.

## 6. Evidence / verifier

Verifier: `docs/research/verify_506_spread_nearperiodic_hL38.py` (stdlib only).

Checks:
- [A] exact per-residue majority probabilities/tails for m=2,8,40,80 and the Hoeffding bound.
- [B] union bound for the certified ingredient (Corollary B).
- [C] witness family F2 concrete instances (L=400,402,...,410 representative; and the L=400 full calculation): primitivity, D_p, D(S,rot_p S), and alignment failure probability.
- `--mutate` flips one constant and causes a check to fail.

## Ledger

Question. In the h=L spread near-periodic p|L regime (exactly epsilon=1/20, M2 scope), is the §8.3 mod-p residue-majority alignment ingredient certified or obstructed?

Result. Certified ingredient for large copy-count (`m=L/p >= 80`, per-residue defect load <= m/8): per-residue true-phase profile is correct with explicit probability (Corollary B). Fail-closed obstruction for small copy-count (`m=2`, family F2): naive per-residue majority alignment is wrong on 9.75% of residues per read and all-residues-clean probability is (361/400)^{L/2} (<1.23e-9 at L=400), violating the §8.3 bias condition (Proposition C).

Epistemic class. Proved (elementary probability + exact finite checks).

Assumptions. M2 scope lock only; h=L; p|L; primitive singleton own-length L-spectrum fibre truth; iid uniform-start oriented reads; channel K as fixed. No claim about other noise rates, no closure claim.

Evidence. `docs/research/verify_506_spread_nearperiodic_hL38.py` (stdlib), checks [A]-[C].

Failed approaches. Not a failed approach: this packet does not attempt the full §8.3 decoder and does not claim the conditional-bias problem is solved for large m.

Recommended next packet. Prove or fail-close an explicit same-read conditional-bias bound for the large-m case (m >= C ln L, defects <= L/(Cp) per residue) by conditioning on the alignment success event and bounding E[chi | aligned] - E[chi]; or give an alternative alignment statistic whose bias is exactly zero/unconditional.
