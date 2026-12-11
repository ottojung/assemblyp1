#!/usr/bin/env python3
"""Finite verifier for verify_506_s49_bldecode5 (bldecode5 near-periodic note).

Standard library only.  Exact Fraction/integer arithmetic except where a
line is explicitly labelled numeric (float).  These are finite checks
supporting the algebra and inequalities at the stated parameters; the
all-parameter statements are the proofs in the accompanying note.
"""
import itertools
import math
import random
from fractions import Fraction

SIGMA = "ACGT"


def rotations(w):
    L = len(w)
    return [w[i:] + w[:i] for i in range(L)]


def canon(w):
    return min(rotations(w))


def pair_counts(w):
    """Q[g][a][b] as dict (g,a,b)->count for cyclic word w (string)."""
    L = len(w)
    d = {}
    for g in range(L):
        for x in range(L):
            k = (g, w[x], w[(x + g) % L])
            d[k] = d.get(k, 0) + 1
    return d


def triple_counts(w):
    L = len(w)
    d = {}
    for g in range(L):
        for h in range(L):
            for x in range(L):
                k = (g, h, w[x], w[(x + g) % L], w[(x + h) % L])
                d[k] = d.get(k, 0) + 1
    return d


def count_pattern(w, offs, pat):
    L = len(w)
    c = 0
    for x in range(L):
        if all(w[(x + t) % L] == pat[i] for i, t in enumerate(offs)):
            c += 1
    return c


def hamming_shift(w, g):
    L = len(w)
    return sum(1 for x in range(L) if w[x] != w[(x + g) % L])


def min_period_shift(w):
    """smallest g>0 attaining min D_g (D_g = Hamming at shift g)."""
    L = len(w)
    best = None
    bestg = None
    for g in range(1, L):
        d = hamming_shift(w, g)
        if best is None or d < best:
            best, bestg = d, g
    return bestg, best


def word_from_np(L, p, W, defects):
    """defects: dict pos->letter.  Background W repeated (p|L)."""
    s = [W[x % p] for x in range(L)]
    for e, a in defects.items():
        s[e] = a
    return "".join(s)


def primitive_cyclic(w):
    L = len(w)
    for d in range(1, L):
        if L % d == 0 and w == (w[:d] * (L // d)):
            return False
    return True


def minimal_position_period(L, p, W):
    """minimal q|p with W[q:] consistent: W repeated with q gives same word."""
    # W is length-p word; its infinite repetition period dividing p:
    for q in range(1, p + 1):
        if p % q == 0 and all(W[i] == W[i % q] for i in range(p)):
            return q
    return p


def check_channel():
    # K(a,a)=19/20, K(a,b)=1/60; M=K^{-1}: diag 59/56, off -1/56
    alpha = Fraction(59, 56)
    B1 = alpha ** 9
    V9 = 81 * alpha ** 18
    assert B1 <= Fraction(161, 100), B1
    assert V9 <= 208, V9
    # Bernstein threshold-test exponent denominator: 8*(V9 + (2*B1)/6) <= 1700
    denom = 8 * (V9 + Fraction(2, 1) * B1 / 6)
    assert denom <= 1700, denom
    # mu = sum_y K(u,y)^2 = (19/20)^2 + 3*(1/60)^2 = 271/300 ; beta = (29/900)/mu
    mu = Fraction(19, 20) ** 2 + 3 * Fraction(1, 60) ** 2
    assert mu == Fraction(271, 300)
    beta = Fraction(29, 900) / mu
    assert beta == Fraction(29, 813)
    print(f"[ok] channel constants: alpha^9={float(B1):.4f}<=1.61, "
          f"V9=81*alpha^18={float(V9):.2f}<=208, "
          f"Bernstein denom 8*(V9+2*B1/6)={float(denom):.1f}<=1700 (exact Fraction)")
    print("[ok] mu=271/300, beta=29/813 (exact)")
    # numeric: alpha^9 float
    assert abs(float(B1) - (59 / 56) ** 9) < 1e-12


def check_period_discovery_exhaustive():
    # Exhaustive binary W, all defect sets with r<=M/4, L<=18, p|L, primitive S.
    total = 0
    for L in range(2, 13):
        divs = [p for p in range(1, L // 2 + 1) if L % p == 0 and L >= 2 * p]
        for p in divs:
            M = L // p
            rmax = M // 4
            # W over {A,C} (binary subalphabet; theorem is alphabet-general,
            # finite evidence only)
            for wtuple in itertools.product("AC", repeat=p):
                W = "".join(wtuple)
                q = minimal_position_period(L, p, W)
                # defect positions/letters: letter must differ from background.
                # Enumerate defect sets (subsets) and, for binary case, the
                # only possible defect letter is the other letter.
                positions = list(range(L))
                for r in range(rmax + 1):
                    for E in itertools.combinations(positions, r):
                        defects = {}
                        ok = True
                        for e in E:
                            bg = W[e % p]
                            alt = "C" if bg == "A" else "A"
                            defects[e] = alt
                        w = word_from_np(L, p, W, defects)
                        if not primitive_cyclic(w):
                            continue
                        if q > L // 2:
                            continue
                        # Direct check of the proved statement with q:
                        # if W has minimal period q and r <= (L//q)//4 and
                        # M_q = L//q > 2r, smallest D_g minimizer must be q,
                        # provided w is q-periodic off exactly E (true by
                        # construction when q is a period of W).
                        Mq = L // q
                        if r > Mq // 4:
                            continue
                        # w must be representable with period q: background
                        # letters w[x%q] may differ from generated W[x%p] only
                        # where W itself is q-periodic (true by q def).
                        # Proved period-selection ingredients (see note Sec.3):
                        # (i) D_q <= 2r; (ii) for every g with g%q!=0,
                        # D_g >= Mq*d_W(g%q)-2r >= 2Mq-2r;
                        # (iii) 3*D_q <= min_{divisors h<q} D_h when r<=Mq/4;
                        # (iv) folding defect count for a divisor not a
                        # multiple of q is >= Mq.
                        Mq = L // q
                        r = len(E)
                        dq = hamming_shift(w, q)
                        assert dq <= 2 * r, (w, q, dq, r)
                        for g in range(1, L):
                            if g % q != 0:
                                # d_W(s) for s=g%q in the q-periodic background
                                Wq = W[:q] if q <= len(W) else W
                                # background word of length q (W may be longer
                                # with period q by construction of q)
                                bg = "".join(w[x % q] if x not in defects else W[x % p]
                                             for x in range(L))
                                # d_W(s) computed from the q-background word Wq
                                # rebuilt from w on non-defect positions:
                                wq = [None] * q
                                for x in range(L):
                                    if x not in defects:
                                        wq[x % q] = w[x]
                                assert all(v is not None for v in wq)
                                dw = sum(1 for c in range(q) if wq[c] != wq[(c + g) % q])
                                assert hamming_shift(w, g) >= Mq * dw - 2 * r, \
                                    (w, g, q, dw)
                        divsL = [d for d in range(1, L // 2 + 1) if L % d == 0]
                        prev = [hamming_shift(w, h) for h in divsL if h < q]
                        if prev:
                            assert 3 * dq <= min(prev), (w, q, dq, min(prev))
                        total += 1
                        # (iv) folding defect count for non-multiple divisors
                        for pc in divsL:
                            if pc % q == 0:
                                continue
                            # majority word mod pc from exact w
                            what = []
                            for c in range(pc):
                                letters = [w[x] for x in range(L) if x % pc == c]
                                what.append(max("ACGT", key=lambda a: letters.count(a)))
                            dcnt = sum(1 for x in range(L) if w[x] != what[x % pc])
                            assert dcnt >= Mq - r, (w, q, pc, dcnt, Mq, r, what)
                            assert r == 0 or dcnt > r, (w, q, pc, dcnt, r)
    print(f"[ok] period-selection ingredients (i)-(iv): exhaustive "
          f"binary L<=12, r<=(L/q)/4 cases checked: {total}")


def check_period_discovery_random():
    rng = random.Random(20261211)
    trials = 0
    for _ in range(120):
        L = rng.choice([24, 30, 36, 40, 48, 60, 72, 96, 120])
        divs = [p for p in range(1, L // 2 + 1) if L % p == 0]
        p = rng.choice(divs)
        M = L // p
        if M < 8:
            continue
        W = "".join(rng.choice(SIGMA) for _ in range(p))
        q = minimal_position_period(L, p, W)
        Mq = L // q
        rmax = Mq // 4
        if rmax < 1:
            continue
        r = rng.randint(0, rmax)
        E = rng.sample(range(L), r) if r else []
        defects = {}
        for e in E:
            bg = W[e % p]
            defects[e] = rng.choice([a for a in SIGMA if a != bg])
        w = word_from_np(L, p, W, defects)
        if not primitive_cyclic(w):
            continue
        if r > Mq // 4:
            continue
        dq = hamming_shift(w, q)
        assert dq <= 2 * r
        divsL = [d for d in range(1, L // 2 + 1) if L % d == 0]
        prev = [hamming_shift(w, h) for h in divsL if h < q]
        if prev:
            assert 3 * dq <= min(prev), (L, p, W, E, w, dq, prev)
        for pc in divsL:
            if pc % q == 0:
                continue
            what = []
            for c in range(pc):
                letters = [w[x] for x in range(L) if x % pc == c]
                what.append(max("ACGT", key=lambda a: letters.count(a)))
            dcnt = sum(1 for x in range(L) if w[x] != what[x % pc])
            assert dcnt >= Mq - r, (L, p, W, E, w, pc, dcnt, Mq, r)
            assert r == 0 or dcnt > r, (L, p, W, E, w, pc, dcnt, r)
        trials += 1
    print(f"[ok] period-selection ingredients random DNA trials L<=120: {trials}")


def alpha_vec(Wc, letter):
    """alpha_tau in {A,C,G,T} coords: e_letter - e_{Wc}."""
    v = {a: 0 for a in SIGMA}
    v[letter] += 1
    v[Wc] -= 1
    return v


def check_residual_and_r2():
    # Verify expansion Q_g(a,b) = Baseline_delta(a,b) + sum_{pairs at g} alpha alpha^T
    # Baseline computed directly from expansion terms without quadratic part:
    #   sum_x [ w_a(x)w_b(x+g) + w_a(x)*(D-term at x+g) + (D-term at x)*w_b(x+g) ]
    # where D-term for letter a at position y is sum_tau alpha_tau(a) D_tau(y)
    # (nonzero only if y is a defect of type tau).
    checked = 0
    rng = random.Random(777)
    cases = []
    # exhaustive small: p|L, L<=12, binary W, all defect sets r<=3
    for L in [4, 6, 8]:
        for p in [d for d in range(1, L + 1) if L % d == 0]:
            for wtuple in itertools.product("AC", repeat=p):
                W = "".join(wtuple)
                for r in range(0, 3):
                    for E in itertools.combinations(range(L), r):
                        defects = {}
                        for e in E:
                            bg = W[e % p]
                            defects[e] = "C" if bg == "A" else "A"
                        cases.append((L, p, W, defects))
    for _ in range(60):
        L = rng.choice([12, 18, 24])
        p = rng.choice([d for d in range(1, L // 2 + 1) if L % d == 0])
        W = "".join(rng.choice(SIGMA) for _ in range(p))
        r = rng.randint(0, 4)
        E = rng.sample(range(L), r) if r else []
        defects = {e: rng.choice([a for a in SIGMA if a != W[e % p]]) for e in E}
        cases.append((L, p, W, defects))

    for (L, p, W, defects) in cases:
        w = word_from_np(L, p, W, defects)
        Q = pair_counts(w)
        # types per defect position
        types = {}
        for e, a in defects.items():
            types[e] = (W[e % p], a)
        for g in range(1, L):
            delta = g % p
            for a in SIGMA:
                for b in SIGMA:
                    base = 0
                    quad = 0
                    for x in range(L):
                        wa = 1 if W[x % p] == a else 0
                        wb = 1 if W[(x + g) % p] == b else 0
                        base += wa * wb
                        # D-term at x for letter a
                        da = 0
                        if x in types:
                            Wc, lett = types[x]
                            da = (1 if lett == a else 0) - (1 if Wc == a else 0)
                        # D-term at x+g for letter b
                        y = (x + g) % L
                        db = 0
                        if y in types:
                            Wc2, lett2 = types[y]
                            db = (1 if lett2 == b else 0) - (1 if Wc2 == b else 0)
                        base += wa * db + da * wb
                        quad += da * db
                    assert Q.get((g, a, b), 0) == base + quad, \
                        (L, p, W, defects, g, a, b, Q.get((g, a, b), 0), base, quad)
                    checked += 1
    print(f"[ok] pair residual expansion Q=baseline+quadratic: {checked} "
          f"(g,a,b) equations, exhaustive small + random cases")

    # r=2 spike: entry (letter1,letter2) at g12 in {1,2}, zero off {+-g12}
    checked2 = 0
    for (L, p, W, defects) in cases:
        if len(defects) != 2:
            continue
        (e1, a1), (e2, a2) = sorted(defects.items())
        w = word_from_np(L, p, W, defects)
        Q = pair_counts(w)
        # baseline via expansion without quad (recompute quickly using formula
        # from the loop above by evaluating residual from Q - quad directly:
        # residual(g,a,b) := sum over ordered defect pairs at lag g alpha*alpha
        def resid(g, a, b):
            # compute baseline as in expansion (without quad)
            types = {e: (W[e % p], lett) for e, lett in defects.items()}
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
            return Q.get((g, a, b), 0) - base
        g12 = (e2 - e1) % L
        v = resid(g12, a1, a2)
        assert v in (1, 2), (L, p, W, defects, g12, v)
        for g in range(1, L):
            if g == g12 or g == (-g12) % L:
                continue
            assert resid(g, a1, a2) == 0, (L, p, W, defects, g)
        checked2 += 1
    print(f"[ok] r=2 residual spike: entry (letter1,letter2) in {{1,2}} at "
          f"true lag, zero off +-lag: {checked2} cases")


def check_homometric():
    # L=7 mirror pair (pair-class note): defects {3,5,6} vs {3,4,6}, background A/C
    def word_from_defects(L, E):
        s = ["A"] * L
        for e in E:
            s[e] = "C"
        return "".join(s)
    w1 = word_from_defects(7, (3, 5, 6))
    w2 = word_from_defects(7, (3, 4, 6))
    assert pair_counts(w1) == pair_counts(w2)
    assert canon(w1) != canon(w2)
    t1, t2 = triple_counts(w1), triple_counts(w2)
    assert t1 != t2
    # find a separating triple tuple
    sep = None
    for g in range(7):
        for h in range(7):
            if len({0, g % 7, h % 7}) < 3:
                continue
            for pat in itertools.product("AC", repeat=3):
                pat = "".join(pat)
                if count_pattern(w1, (0, g, h), pat) != count_pattern(w2, (0, g, h), pat):
                    sep = ((0, g, h), pat)
                    break
            if sep:
                break
        if sep:
            break
    print(f"[ok] L=7 homometric mirror pair: pair counts equal, classes differ, "
          f"triple separates at {sep}")

    # L=24 mirror pair with triple collision, quadruple separates
    E1 = (0, 2, 4, 8, 10, 18)
    E2 = (0, 2, 4, 10, 18, 20)
    u1 = word_from_defects(24, E1)
    u2 = word_from_defects(24, E2)
    assert pair_counts(u1) == pair_counts(u2)
    assert canon(u1) != canon(u2)
    assert triple_counts(u1) == triple_counts(u2), "L=24 triple should collide"
    # search quadruple separating tuple: offsets (0,g,h,k), pattern from u1
    sep4 = None
    L = 24
    for g in range(L):
        for h in range(L):
            for k in range(L):
                offs = (0, g, h, k)
                if len({o % L for o in offs}) < 4:
                    continue
                pat = "".join(u1[o % L] for o in offs)
                if count_pattern(u1, offs, pat) != count_pattern(u2, offs, pat):
                    sep4 = (offs, pat, count_pattern(u1, offs, pat),
                            count_pattern(u2, offs, pat))
                    break
            if sep4:
                break
        if sep4:
            break
    assert sep4 is not None
    print(f"[ok] L=24 mirror pair (r=6<=L/4): pair+triple counts equal, "
          f"classes differ, quadruple separates at {sep4}")


def check_folding_inequalities():
    # Numeric (float) checks, labelled.  The folding proposition's range is
    # q | L with q <= sqrt(L/ln L) (M = L/q >= sqrt(L ln L)), r <= M/4.
    # These are floating-point margin checks, not the all-L proof.
    def margins(L):
        # worst case in range is the largest divisor q of L below the bound
        qmax = int(math.floor(math.sqrt(L / math.log(L))))
        q = max([h for h in range(1, qmax + 1) if L % h == 0] or [1])
        M = L / q
        G = math.log(L)  # reads per alignment group
        # bin majority Bernstein exponent >= 0.25*M per bin
        eta = math.exp(-0.25 * M)
        # group-averaged alignment: gap 0.7*M, noise sqrt(L/G), exponent
        # gap^2/(2*(L/G)) = 0.245*(L/q^2)*G >= 0.245*ln(L)^2 ; union q shifts
        q_align = q * math.exp(-0.245 * (L / (q * q)) * G)
        # period-selection margin: lambda^2*M / sqrt(L/(C ln L)), C=1
        lam2 = 196 / 225
        margin = lam2 * M / math.sqrt(L / G)
        return q, M, eta, q_align, margin
    for L in [2000, 5000, 20000, 100000, 1000000]:
        q, M, eta, qa, margin = margins(L)
        assert eta <= 1e-6, (L, eta)
        assert qa <= 1e-4, (L, qa)
        assert margin >= 3, (L, margin)
        print(f"[ok] numeric folding margins L={L}: q~{q:.0f} M~{M:.0f} "
              f"bin-err~{eta:.2e} align-union~{qa:.2e} period-margin~{margin:.1f}")
    # monotonicity on the range bound sqrt(L/ln L): increasing for L>=9
    prev = None
    for L in range(2000, 200000, 997):
        v = L / math.log(L)
        if prev is not None:
            assert v >= prev
        prev = v
    print("[ok] numeric monotonicity: L/ln L increasing on grid L>=2000 "
          "(analytic: derivative (ln L - 1)/ln^2 L > 0)")


def simulate_end_to_end():
    # Small seeded simulation (evidence only, n below the proved constant).
    # L=18, p=2, W=AC, defects: e=3 letter G (bg C), e=10 letter T (bg A). r=2<=M/4=2 (M=9, r<=2)
    L, p, W = 18, 2, "AC"
    defects = {3: "G", 10: "T"}
    S = word_from_np(L, p, W, defects)
    rng = random.Random(424242)
    n = 500
    # Pair estimator for needed (a,b): diagonals via D_g and (G,T),(T,G) entries.
    # u_a(x) = 56*M(a,Yx) in {59,-1}.  Qhat_g(a,b) = (1/(n*56^2)) * sum_reads sum_x u_a(x)u_b(x+g), rounded.
    pairs_needed = [(a, a) for a in SIGMA] + [("G", "T"), ("T", "G")]
    acc = {ab: [0] * L for ab in pairs_needed}
    Kt = {a: o for a, o in zip(SIGMA, SIGMA)}  # placeholder
    trans = []
    for a in SIGMA:
        row = []
        for y in SIGMA:
            row.append(Fraction(19, 20) if y == a else Fraction(1, 60))
        trans.append(row)
    idx = {a: i for i, a in enumerate(SIGMA)}
    # generate reads and accumulate scaled integer sums (u in {59,-1})
    for _ in range(n):
        R = rng.randrange(L)
        Y = []
        for i in range(L):
            clean = S[(i + R) % L]
            y = rng.choices(SIGMA, weights=[0.95 if c == clean else 1 / 60 for c in SIGMA])[0]
            Y.append(y)
        u = {a: [59 if Y[x] == a else -1 for x in range(L)] for a in SIGMA}
        for (a, b) in pairs_needed:
            ua, ub = u[a], u[b]
            s = acc[(a, b)]
            for g in range(L):
                tot = 0
                # manual loop
                for x in range(L):
                    tot += ua[x] * ub[(x + g) % L]
                s[g] += tot
    Qhat = {}
    for ab in pairs_needed:
        a, b = ab
        Qhat[ab] = [int(round(acc[ab][g] / (n * 56 * 56))) for g in range(L)]
    # D_g estimate
    Dhat = [L - sum(Qhat[(a, a)][g] for a in SIGMA) for g in range(L)]
    gstar = min(range(1, L), key=lambda g: (Dhat[g], g))
    assert gstar == 2, (gstar, Dhat)
    # residual for (G,T): baseline from W/types (types: (C,G) at residue1, (A,T) at residue0)
    # Use exact baseline formula via expansion without quad, with W and defect types.
    types = {3: ("C", "G"), 10: ("A", "T")}  # e -> (W_e, letter)
    def baseline(g, a, b):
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
        return base
    resid = [Qhat[("G", "T")][g] - baseline(g, "G", "T") for g in range(L)]
    # true lag e_T - e_G = 7
    spikes = [g for g in range(1, L) if resid[g] != 0]
    assert 7 in spikes, (spikes, resid)
    assert set(spikes) <= {7, (-7) % L} or all(resid[g] == 0 for g in range(1, L) if g not in (7, (-7) % L)), spikes
    print(f"[ok] seeded simulation L=18 p=2 r=2 n={n}: D_g argmin={gstar}, "
          f"(G,T) residual spikes at {spikes} (true lag 7), S={S}")
    # Folding check: aligned folded majority recovers W up to rotation.
    # (Direct: fold S itself mod p gives W; noisy version checked via D_g+p above.
    #  Here verify noiseless folding invariant: per-residue majority of S is W.)
    for c in range(p):
        letters = [S[x] for x in range(L) if x % p == c]
        maj = max(SIGMA, key=lambda a: letters.count(a))
        assert maj == W[c]
    print("[ok] seeded simulation: noiseless folded majority per residue = W")


def main():
    check_channel()
    check_period_discovery_exhaustive()
    check_period_discovery_random()
    check_residual_and_r2()
    check_homometric()
    check_folding_inequalities()
    simulate_end_to_end()
    print("OK: all bldecode5 checks passed")


if __name__ == "__main__":
    main()
