#!/usr/bin/env python3
"""Independent finite checks for the bd5 audit of the near-periodic note.

Standard library only.  Exact integer/Fraction arithmetic except where a
line is explicitly labelled numeric (float).  These are finite checks of
algebra and inequalities at bounded parameters; the all-parameter
statements are the proofs in the audit note.

This script was written from the definitions, independently of
verify_506_s49_bldecode5.py, and does not import it.
"""
import itertools
import math
import random
from fractions import Fraction

SIGMA = "ACGT"


# ---------------------------------------------------------------- words
def min_period_word(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w == w[:d] * (n // d):
            return d
    return n


def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w):
    return min(rotations(w))


def primitive_cyclic(w):
    return min_period_word(w) == len(w)


def hamming_shift(w, g):
    L = len(w)
    return sum(1 for x in range(L) if w[x] != w[(x + g) % L])


def pair_counts(w):
    L = len(w)
    d = {}
    for g in range(L):
        for x in range(L):
            key = (g, w[x], w[(x + g) % L])
            d[key] = d.get(key, 0) + 1
    return d


def order_counts(w, r):
    """All cyclic r-tuple counts keyed by (offsets, pattern) with offsets[0]=0."""
    L = len(w)
    d = {}
    for offs in itertools.product(range(L), repeat=r - 1):
        offs = (0,) + offs
        for x in range(L):
            pat = tuple(w[(x + o) % L] for o in offs)
            key = (offs, pat)
            d[key] = d.get(key, 0) + 1
    return d


def pattern_count(w, offs, pat):
    L = len(w)
    return sum(1 for x in range(L)
               if all(w[(x + o) % L] == pat[i] for i, o in enumerate(offs)))


def make_near_periodic(L, p, W, defects):
    s = [W[x % p] for x in range(L)]
    for e, a in defects.items():
        s[e] = a
    return "".join(s)


def fold_stats(w, h):
    """(r_hat total, per-class mismatch, majority word, per-class top count)."""
    L = len(w)
    maj = []
    top = []
    per = [0] * h
    for c in range(h):
        letters = [w[x] for x in range(L) if x % h == c]
        cnt = {}
        for a in letters:
            cnt[a] = cnt.get(a, 0) + 1
        best = max(sorted(cnt), key=lambda a: cnt[a])
        maj.append(best)
        top.append(cnt[best])
        for x in range(L):
            if x % h == c and w[x] != best:
                per[c] += 1
    return sum(per), per, "".join(maj), top


# ---------------------------------------------------------------- channel
def check_channel():
    K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
         for a in SIGMA for b in SIGMA}
    mu = sum(K[(a, y)] ** 2 for y in SIGMA for a in [SIGMA[0]])
    p0 = 1 - mu
    pne = sum(K[(SIGMA[0], y)] * K[(SIGMA[1], y)] for y in SIGMA)
    assert mu == Fraction(271, 300)
    assert p0 == Fraction(29, 300)
    assert pne == Fraction(29, 900)
    beta = pne / mu
    assert beta == Fraction(29, 813)
    lam2 = (1 - pne) - p0
    assert lam2 == Fraction(196, 225)
    # inverse channel 56*M has 59 on the diagonal and -1 off it
    inv = {}
    for a in SIGMA:
        for b in SIGMA:
            inv[(a, b)] = Fraction(59, 56) if a == b else Fraction(-1, 56)
    for a in SIGMA:
        for b in SIGMA:
            assert sum(K[(u, b)] * inv[(a, u)] for u in SIGMA) == (1 if a == b else 0)
    print("[ok] channel constants exact: mu=271/300, p0=29/300, p_ne=29/900, "
          "beta=29/813, lambda^2=196/225")


# ---------------------------------------------------------------- period
def check_period_inequalities():
    """Exhaustive binary small L, plus ternary small L, all p|L, r<=M/4."""
    checked = 0
    fold_checked = 0
    ranges = []
    for alphabet, maxL in (("AC", 12), ("ACG", 7)):
        ranges.append(f"{'binary' if alphabet == 'AC' else 'ternary'} L<={maxL}")
        for L in range(2, maxL + 1):
            for p in [d for d in range(1, L // 2 + 1) if L % d == 0]:
                M = L // p
                rmax = M // 4
                for Wt in itertools.product(alphabet, repeat=p):
                    W = "".join(Wt)
                    if min_period_word(W) != p:
                        continue
                    for r in range(rmax + 1):
                        for E in itertools.combinations(range(L), r):
                            # one defect-letter choice per set is enough for
                            # the exact-word inequalities (they allow any
                            # letter different from the background)
                            defects = {}
                            for e in E:
                                bg = W[e % p]
                                alt = [a for a in alphabet if a != bg][0]
                                defects[e] = alt
                            S = make_near_periodic(L, p, W, defects)
                            if not primitive_cyclic(S):
                                continue
                            # (i)
                            dp = hamming_shift(S, p)
                            assert dp <= 2 * r, (L, p, W, E, dp, r)
                            # (ii) all shifts g not divisible by p
                            for g in range(1, L):
                                if g % p == 0:
                                    continue
                                s = g % p
                                dw = sum(1 for c in range(p) if W[c] != W[(c + s) % p])
                                assert dw >= 2
                                assert hamming_shift(S, g) >= M * dw - 2 * r, \
                                    (L, p, W, E, g, dw)
                            # (iii) divisors h<p
                            for h in [d for d in range(1, p) if L % d == 0]:
                                assert 3 * dp <= hamming_shift(S, h), (L, p, W, E, h)
                            # (iv) folding defect count for h not a multiple of p
                            for h in [d for d in range(1, L) if L % d == 0]:
                                if h % p == 0:
                                    continue
                                rh, per, maj, top = fold_stats(S, h)
                                assert rh >= M - r, (L, p, W, E, h, rh, M, r)
                                fold_checked += 1
                            checked += 1
    print(f"[ok] period inequalities (i)-(iii) and folding (iv): {checked} "
          f"exact words checked ({', '.join(ranges)}), "
          f"{fold_checked} folding instances")


def check_period_counterexamples():
    # The note states (iv) for 'h does not divide p'.  That is the wrong
    # hypothesis: h=2p is a multiple of p and not a divisor of p.
    L, p, W = 8, 2, "AC"
    S = W * (L // p)
    rh, per, maj, top = fold_stats(S, 4)
    assert rh == 0 and maj == "ACAC"
    assert min_period_word(maj) == 2 != 4
    # Correct hypothesis: h not a multiple of p.
    assert 4 % p == 0
    print("[ok] counterexample to the note's (iv) hypothesis 'h does not "
          "divide p': p=2,W=AC,L=8,h=4 gives folding defects 0 < M=4, but "
          "h is a multiple of p, so V1 rejects the folded word ACAC")

    # p=1 non-uniqueness of the representation and of the selection rule.
    L, W = 12, "A"
    E = (0, 3, 6)
    S = make_near_periodic(L, 1, W, {e: "C" for e in E})
    rp, perp, mp, topp = fold_stats(S, 1)
    assert rp == 3
    rh, per, maj, top = fold_stats(S, 3)
    assert (rh, maj, per) == (1, "CAA", [1, 0, 0])
    assert min_period_word(maj) == 3
    assert all(5 * top[c] >= 3 * (L // 3) for c in range(3))
    assert all(4 * per[c] <= L // 3 for c in range(3))
    # h=3 validates with a strictly smaller defect count than p=1
    assert rh < rp
    # ... yet (CAA, defect residue 0, letter A) reconstructs S up to rotation
    recon = [maj[x % 3] for x in range(L)]
    recon[9] = "A"  # the single defect: class 0 is CCC A, minority letter A
    assert "".join(recon) in rotations(S), ("".join(recon), S)
    print("[ok] p=1 representation non-uniqueness: L=12, C at 0,3,6 has "
          "p=1,r=3 and p=3,r=1; the h=3 representation still reconstructs [S] "
          "(h=3 is outside the range at L=12; the L=36 case below is in range)")


def check_folding_formula():
    """min_V dist(W^M, V^M_h) = M (p - sum_v max_a #\{u = v mod g: W_u=a\})."""
    checked = 0
    for p in range(2, 9):
        for Wt in itertools.product("AC", repeat=p):
            W = "".join(Wt)
            if min_period_word(W) != p:
                continue
            for L in range(2 * p, 3 * p + 1):
                if L % p:
                    continue
                M = L // p
                for h in [d for d in range(1, L) if L % d == 0]:
                    g = math.gcd(p, h)
                    m = []
                    for v in range(g):
                        cnt = {}
                        for u in range(p):
                            if u % g == v:
                                cnt[W[u]] = cnt.get(W[u], 0) + 1
                        m.append(max(cnt.values()))
                    formula = M * (p - sum(m))
                    # direct minimum over V of the lifted distance
                    best = None
                    for Vt in itertools.product("AC", repeat=h):
                        V = "".join(Vt)
                        d = sum(1 for x in range(L)
                                if W[x % p] != V[x % h])
                        if best is None or d < best:
                            best = d
                    assert best == formula, (p, W, L, h, best, formula)
                    if h % p:
                        assert formula >= M
                    checked += 1
    print(f"[ok] exact folding-distance formula: {checked} cases; it is "
          f">= M exactly when h is not a multiple of p")


# ---------------------------------------------------------------- selection
def candidates_of(S):
    L = len(S)
    D = {h: hamming_shift(S, h) for h in range(1, L + 1) if L % h == 0}
    out = []
    runmin = None
    for h in sorted(D):
        if D[h] <= Fraction(L, 2 * h) and (runmin is None or 3 * D[h] <= runmin):
            out.append(h)
            runmin = D[h] if runmin is None else min(runmin, D[h])
    return out, D


def validates(S, h):
    L = len(S)
    rh, per, maj, top = fold_stats(S, h)
    v1 = min_period_word(maj) == h
    v2 = all(5 * top[c] >= 3 * (L // h) for c in range(h))
    v3 = all(4 * per[c] <= L // h for c in range(h))
    return v1 and v2 and v3, rh, maj, per


def check_selection():
    """Search for a validated candidate h != p with r_hat <= r."""
    bad = []
    for L in range(4, 15):
        for p in [d for d in range(1, L // 2 + 1) if L % d == 0]:
            M = L // p
            rmax = M // 4
            lim = math.isqrt(int(L / math.log(L) * 10**12)) / 10**6
            for Wt in itertools.product("AC", repeat=p):
                W = "".join(Wt)
                if min_period_word(W) != p:
                    continue
                for r in range(rmax + 1):
                    for E in itertools.combinations(range(L), r):
                        defects = {e: ("C" if W[e % p] == "A" else "A") for e in E}
                        S = make_near_periodic(L, p, W, defects)
                        if not primitive_cyclic(S):
                            continue
                        rp, perp, mp, topp = fold_stats(S, p)
                        assert rp == r, (L, p, W, E, rp, r)
                        cand, _ = candidates_of(S)
                        for h in cand:
                            if h == p or h > lim or h >= L:
                                continue
                            ok, rh, maj, per = validates(S, h)
                            if ok and rh <= r:
                                bad.append((L, p, W, E, h, rh, r, maj))
    p_ge_2 = [b for b in bad if b[1] >= 2]
    p_eq_1 = [b for b in bad if b[1] == 1]
    print(f"[ok] selection search L<=14 with the candidate filter: "
          f"p>=2 counterexamples {len(p_ge_2)}, p=1 counterexamples {len(p_eq_1)}")
    assert not p_ge_2

    # Explicit in-range counterexample to 'the chosen candidate is p':
    # L=2000, p=2, W=AC, h=8, 249 defects in residue 1 mod 8 of letter A.
    L, p, h = 2000, 2, 8
    W = "AC"
    E = [1 + 8 * j for j in range(L // h - 1)]
    S = "".join("A" if x in E else W[x % p] for x in range(L))
    assert primitive_cyclic(S)
    assert len(E) <= L // (4 * p)
    cand, D = candidates_of(S)
    assert h in cand and D[h] == 2 and D[p] == 498
    ok, rh, maj, per = validates(S, h)
    assert ok and rh == 1 and maj == "AAACACAC"
    assert h <= math.sqrt(L / math.log(L))
    print(f"[ok] selection counterexample in range: L=2000, p=2, r=249; "
          f"h=8 is a candidate (D_8=2) and validates with r_hat=1 < 249, "
          f"so the rule selects h=8, not p=2 (the h=8 representation still "
          f"determines [S] because r_hat=1)")
    # Same construction with two leftover positions: r_hat=2, no [S].
    E2 = [1 + 8 * j for j in range(L // h - 2)]
    S2 = "".join("A" if x in E2 else W[x % p] for x in range(L))
    assert primitive_cyclic(S2)
    cand2, D2 = candidates_of(S2)
    assert h in cand2 and D2[h] == 2
    ok2, rh2, maj2, per2 = validates(S2, h)
    assert ok2 and rh2 == 2
    print(f"[ok] variant with r_hat=2: L=2000, p=2, r=248; h=8 validates "
          f"with r_hat=2, so the selected residues do not determine [S]")

    # p=1 variant: L=36, W=A, h=3, nine C defects.
    L, p, h = 36, 1, 3
    S = "".join("C" if x in range(0, 27, 3) else "A" for x in range(L))
    assert primitive_cyclic(S)
    cand, D = candidates_of(S)
    assert h in cand
    ok, rh, maj, per = validates(S, h)
    assert ok and rh == 3 and maj == "CAA"
    print(f"[ok] p=1 variant (below L=2000): L=36, h=3 is a candidate and "
          f"validates with r_hat=3 < r=9; the chosen word CAA is not a "
          f"rotation of W=A")


# ---------------------------------------------------------------- candidates
def check_candidate_count():
    # h=L is always a candidate: D_L=0<=L/(2L) and 0<=min/3.
    rng = random.Random(20261211)
    worst = 0
    for _ in range(50):
        L = rng.choice([12, 18, 24, 30, 36, 48])
        S = "".join(rng.choice(SIGMA) for _ in range(L))
        if not primitive_cyclic(S):
            continue
        D = {h: hamming_shift(S, h) for h in range(1, L + 1) if L % h == 0}
        assert D[L] == 0
        cand = []
        runmin = None
        for h in sorted(D):
            if D[h] <= Fraction(L, 2 * h) and (runmin is None or 3 * D[h] <= runmin):
                cand.append(h)
                runmin = D[h] if runmin is None else min(runmin, D[h])
        assert L in cand
        bound = math.floor(math.log(L / 2, 3)) + 2  # +2 if h=L is kept
        assert len(cand) <= bound, (L, cand, bound)
        worst = max(worst, len(cand))
    print(f"[ok] candidate count: h=L is always a candidate; with it the "
          f"correct bound is log_3(L/2)+2 (observed max {worst}), not +1")


# ---------------------------------------------------------------- residual
def alpha_vec(Wc, letter):
    v = {a: 0 for a in SIGMA}
    v[letter] += 1
    v[Wc] -= 1
    return v


def residual_check_case(L, p, W, defects):
    S = make_near_periodic(L, p, W, defects)
    Q = pair_counts(S)
    types = {e: (W[e % p], a) for e, a in defects.items()}
    checked = 0
    for g in range(L):
        delta = g % p
        for a in SIGMA:
            for b in SIGMA:
                base = 0
                for x in range(L):
                    wa = 1 if W[x % p] == a else 0
                    wb = 1 if W[(x + g) % p] == b else 0
                    da = 0
                    if x in types:
                        Wc, lett = types[x]
                        da = (1 if lett == a else 0) - (1 if Wc == a else 0)
                    y = (x + g) % L
                    db = 0
                    if y in types:
                        Wc2, lett2 = types[y]
                        db = (1 if lett2 == b else 0) - (1 if Wc2 == b else 0)
                    base += wa * wb + wa * db + da * wb
                quad = 0
                for yp in defects:
                    y = (yp + g) % L
                    if y in defects:
                        av = alpha_vec(W[yp % p], defects[yp])
                        bv = alpha_vec(W[y % p], defects[y])
                        quad += av[a] * bv[b]
                assert Q.get((g, a, b), 0) == base + quad, \
                    (L, p, W, defects, g, a, b, Q.get((g, a, b), 0), base, quad)
                checked += 1
    return checked


def check_residual_identity():
    checked = 0
    cases = []
    for L in (4, 6, 8):
        for p in [d for d in range(1, L + 1) if L % d == 0]:
            for Wt in itertools.product("AC", repeat=p):
                W = "".join(Wt)
                for r in range(0, 3):
                    for E in itertools.combinations(range(L), r):
                        defects = {e: ("C" if W[e % p] == "A" else "A") for e in E}
                        cases.append((L, p, W, defects))
    rng = random.Random(777)
    for _ in range(40):
        L = rng.choice([12, 18, 24])
        p = rng.choice([d for d in range(1, L // 2 + 1) if L % d == 0])
        W = "".join(rng.choice(SIGMA) for _ in range(p))
        r = rng.randint(0, 4)
        E = rng.sample(range(L), r) if r else []
        defects = {e: rng.choice([a for a in SIGMA if a != W[e % p]]) for e in E}
        cases.append((L, p, W, defects))
    for (L, p, W, defects) in cases:
        checked += residual_check_case(L, p, W, defects)
    print(f"[ok] residual identity Q_g = B_(g mod p) + sum_(y-y'=g) alpha_y' alpha_y: "
          f"{checked} exact (g,a,b) equations over {len(cases)} words")


def check_r2_spike():
    cases = 0
    twice_note = 0
    twice_other = None
    for L in range(4, 13):
        for p in [d for d in range(1, L // 2 + 1) if L % d == 0]:
            for Wt in itertools.product("AC", repeat=p):
                W = "".join(Wt)
                for e1, e2 in itertools.combinations(range(L), 2):
                    for a1 in [a for a in "AC" if a != W[e1 % p]]:
                        for a2 in [a for a in "AC" if a != W[e2 % p]]:
                            defects = {e1: a1, e2: a2}
                            S = make_near_periodic(L, p, W, defects)
                            Q = pair_counts(S)
                            types = {e: (W[e % p], a) for e, a in defects.items()}
                            g12 = (e2 - e1) % L

                            # direct quadratic part at (g,a,b)
                            def quad(g, a, b):
                                out = 0
                                for yp in defects:
                                    y = (yp + g) % L
                                    if y in defects:
                                        av = alpha_vec(W[yp % p], defects[yp])
                                        bv = alpha_vec(W[y % p], defects[y])
                                        out += av[a] * bv[b]
                                return out
                            v = quad(g12, a1, a2)
                            v2 = quad((-g12) % L, a2, a1)
                            assert v in (1, 2) and v2 in (1, 2), (L, p, W, defects, v, v2)
                            for g in range(L):
                                if g in (0, g12, (-g12) % L):
                                    continue
                                for a in SIGMA:
                                    for b in SIGMA:
                                        assert quad(g, a, b) == 0, (L, p, W, defects, g, a, b)
                            if v == 2:
                                if g12 == (-g12) % L and a1 == a2:
                                    twice_note += 1
                                else:
                                    twice_other = (L, p, W, defects, g12, a1, a2, v)
                            cases += 1
    print(f"[ok] r=2 spike: {cases} words; entry in {{1,2}} at +-lag and zero "
          f"off {{0,+-lag}}")
    # The note's '?' clause: the value 2 is *not* only for g12=-g12 and a1=a2.
    assert twice_note > 0
    assert twice_other is not None, "expected a case with value 2 outside the note's clause"
    print(f"[ok] repair: value 2 also occurs outside the note's clause, e.g. "
          f"L={twice_other[0]}, p={twice_other[1]}, W={twice_other[2]}, "
          f"defects={twice_other[3]}, g12={twice_other[4]}, "
          f"(a1,a2)=({twice_other[5]},{twice_other[6]})")


# ---------------------------------------------------------------- homometric
def check_homometric():
    def word_from_defects(L, E):
        s = ["A"] * L
        for e in E:
            s[e] = "C"
        return "".join(s)

    w1 = word_from_defects(7, (3, 5, 6))
    w2 = word_from_defects(7, (3, 4, 6))
    assert pair_counts(w1) == pair_counts(w2)
    assert canon(w1) != canon(w2)
    assert order_counts(w1, 3) != order_counts(w2, 3)
    sep = None
    for g in range(7):
        for h in range(7):
            if len({0, g % 7, h % 7}) < 3:
                continue
            for pat in itertools.product("AC", repeat=3):
                pat = "".join(pat)
                if pattern_count(w1, (0, g, h), pat) != pattern_count(w2, (0, g, h), pat):
                    sep = ((0, g, h), pat)
                    break
            if sep:
                break
        if sep:
            break
    print(f"[ok] L=7 homometric mirror pair: pair counts equal, rotation "
          f"classes differ, triple separates at {sep}")

    E1 = (0, 2, 4, 8, 10, 18)
    E2 = (0, 2, 4, 10, 18, 20)
    u1 = word_from_defects(24, E1)
    u2 = word_from_defects(24, E2)
    assert pair_counts(u1) == pair_counts(u2)
    assert canon(u1) != canon(u2)
    assert order_counts(u1, 3) == order_counts(u2, 3)
    offs = (0, 2, 4, 8)
    pat = "".join(u1[o % 24] for o in offs)
    c1 = pattern_count(u1, offs, pat)
    c2 = pattern_count(u2, offs, pat)
    assert c1 != c2
    print(f"[ok] L=24 mirror pair (r=6): pair and triple counts equal, "
          f"classes differ, quadruple at {offs} separates ({c1} vs {c2})")


# ---------------------------------------------------------------- constants
def check_folding_constants():
    # Lemma 3.1: Bernstein exponent at the worst case r_c=M/4 is 49/295 M.
    bin_exp = Fraction(49, 295)
    assert bin_exp > Fraction(1, 8)
    # Lemma 3.2: at d=2, r=M/4 the exponent is 1681/4420 M.
    m = Fraction(14, 15) * 2 - Fraction(1, 2)  # times M
    v = Fraction(2)
    align_exp = m * m / (2 * (v + m / 3))
    assert align_exp == Fraction(1681, 4420)
    # Lemma 3.3: with log 57 > 4 and log 57 <= 81/20, the exponent is at
    # least (rational) n/M.
    lg = Fraction(81, 20)
    s = Fraction(56, 15)  # (14/15)*4, a lower bound on the mean
    v3 = lg * lg        # per observation variance bound / (n M)
    b3 = 2 * lg
    l3 = s * s / (2 * (v3 + b3 * s / 3))
    print(f"[ok] Bernstein exponents exact: bin {bin_exp} > 1/8; alignment "
          f"{align_exp} > 0; defect LLR >= {float(l3):.4f} n/M "
          f"(using log57>4 and log57<=81/20)")

    # Numeric (float): the single-bin majority bound p e^{-M/8} over the range.
    worst = (0.0, None)
    for L in range(2000, 200001, 37):
        lim = math.isqrt(int(L / math.log(L) * 10**12)) / 10**6
        ps = [d for d in range(1, L + 1) if L % d == 0 and d <= lim]
        if not ps:
            continue
        p = max(ps)
        M = L / p
        val = p * math.exp(-M / 8)
        if val > worst[0]:
            worst = (val, (L, p, M))
    assert worst[0] <= 3e-6, worst
    print(f"[ok] numeric: max over grid L>=2000 of p e^(-M/8) = "
          f"{worst[0]:.2e} at {worst[1]} <= 3e-6")

    # The note's 'at most delta' is false for very small delta.
    L, p = 2000, 16
    M = L / p
    val = p * math.exp(-M / 8)
    delta = 1e-100
    assert 0 < delta <= 1 / 8 and val > delta
    print(f"[ok] repair: Lemma 3.1's '<= delta' is only true for delta >= "
          f"{val:.1e}; e.g. delta=1e-100 is allowed but the bound exceeds it "
          f"(a fixed 0.01 suffices for the proof)")

    # The audited verifier's own margin for the number 3e-6.
    assert 16 * math.exp(-125 / 8) <= 3e-6


# ---------------------------------------------------------------- quotient
def check_quotient_correlation():
    # Exact: for a circular read, all-lag pair counts are cyclic
    # correlations, i.e. coefficients of u_a * reverse(u_b).
    rng = random.Random(5)
    for L in (6, 8, 10):
        Y = "".join(rng.choice(SIGMA) for _ in range(L))
        for a in SIGMA:
            for b in SIGMA:
                ua = [1 if Y[x] == a else 0 for x in range(L)]
                ub = [1 if Y[x] == b else 0 for x in range(L)]
                # convolution ua * reverse(ub)
                conv = [0] * (2 * L - 1)
                rev = ub[::-1]
                for i, xv in enumerate(ua):
                    for j, yv in enumerate(rev):
                        conv[i + j] += xv * yv
                # cyclic convolution folds the linear one modulo L
                cyc = [conv[m] + (conv[m + L] if m + L < len(conv) else 0)
                       for m in range(L)]
                for g in range(L):
                    direct = sum(ua[x] * ub[(x + g) % L] for x in range(L))
                    # coefficient at (L-1-g) of the cyclic ua * reverse(ub)
                    assert cyc[L - 1 - g] == direct, (L, Y, a, b, g)
    # Exact expectation of the x-summed inverse-channel pair statistic.
    L = 4
    S = "ACGT"
    K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
         for a in SIGMA for b in SIGMA}
    Minv = {(a, b): (Fraction(59, 56) if a == b else Fraction(-1, 56))
            for a in SIGMA for b in SIGMA}
    for g in range(1, L):
        for a in SIGMA:
            for b in SIGMA:
                tot = Fraction(0)
                for R in range(L):
                    for Y in itertools.product(SIGMA, repeat=L):
                        wt = Fraction(1, L)
                        for i in range(L):
                            wt *= K[(S[(i + R) % L], Y[i])]
                        if wt == 0:
                            continue
                        val = sum(Minv[(a, Y[x])] * Minv[(b, Y[(x + g) % L])]
                                  for x in range(L))
                        tot += wt * val
                Q = sum(1 for x in range(L)
                        if S[x] == a and S[(x + g) % L] == b)
                assert tot == Q, (g, a, b, tot, Q)
    print("[ok] quotient step: all-lag pair counts are exact cyclic "
          "correlations (convolution identity) and the x-summed inverse-channel "
          "statistic is unbiased for Q_g (L=4 exact)")


# ---------------------------------------------------------------- run
def main():
    check_channel()
    check_period_inequalities()
    check_period_counterexamples()
    check_folding_formula()
    check_selection()
    check_candidate_count()
    check_residual_identity()
    check_r2_spike()
    check_homometric()
    check_folding_constants()
    check_quotient_correlation()
    print("OK: all bd5 audit checks passed")



if __name__ == "__main__":
    main()
