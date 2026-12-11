#!/usr/bin/env python3
"""Independent finite verifier for the audit of nstar8 (#506).

Standard library only.  This file is written by the auditor and imports
neither the shipped nstar8 verifier nor any other branch verifier.  Exact
integer / Fraction arithmetic is used for every structural or algebraic
claim; floating-point logarithms are used only for the census KL values,
which the note labels as finite evidence.

Run:  python3 docs/research/verify_506_nstar8_audit.py
"""
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")
    print(f"ok {CHECKS:3d}  {msg}")


# ----------------------------------------------------------------- words
def rotations(w):
    w = tuple(w)
    return [w[i:] + w[:i] for i in range(len(w))]


def canonical(w):
    return min(rotations(w))


def primitive(w):
    h = len(w)
    return all(not (h % d == 0 and all(w[i] == w[i % d] for i in range(h)))
               for d in range(1, h))


def wcounts(w, L):
    h = len(w)
    return Counter(tuple(w[(x + i) % h] for i in range(L)) for x in range(h))


def fibre(w, L, cap=100000):
    """Rotation classes of words with the same length-L spectrum (capped)."""
    counts = wcounts(w, L)
    start = tuple(w[:L - 1])
    edges = list(counts)
    totals = tuple(counts[e] for e in edges)
    out = defaultdict(list)
    for idx, e in enumerate(edges):
        out[e[:-1]].append(idx)
    result = set()
    h = len(w)

    def dfs(cur, rem, built):
        if len(result) >= cap:
            return
        if all(r == 0 for r in rem):
            if cur == start:
                result.add(canonical(tuple(built[:h])))
            return
        for idx in out[cur]:
            if rem[idx] > 0:
                e = edges[idx]
                rem2 = list(rem)
                rem2[idx] -= 1
                dfs(e[1:], tuple(rem2), built + [e[-1]])
                if len(result) >= cap:
                    return

    dfs(start, totals, list(start))
    return result


def vertex_maps(counts):
    outs = defaultdict(list)
    ins = defaultdict(list)
    for e in counts:
        outs[e[:-1]].append(e)
        ins[e[1:]].append(e)
    return outs, ins


def branching_form_ok(w, L):
    counts = wcounts(w, L)
    outs, ins = vertex_maps(counts)
    for v in set(outs) | set(ins):
        o = [counts[e] for e in outs[v]]
        i = [counts[e] for e in ins[v]]
        if len(o) >= 2 and not (len(o) == 2 and min(o) == 1):
            return False
        if len(i) >= 2 and not (len(i) == 2 and min(i) == 1):
            return False
    return True


def segment_decomposition(w, L):
    """Return (segments, ok) for the branching case.

    A segment is a maximal forward path whose interior vertices are (1,1).
    Checks constant multiplicity, the mult-1 total, and one mult-1 segment
    out of every out-branching vertex.
    """
    counts = wcounts(w, L)
    outs, ins = vertex_maps(counts)
    branching = {v for v in set(outs) | set(ins)
                 if len(outs[v]) >= 2 or len(ins[v]) >= 2}
    if not branching:
        return None
    assigned = set()
    segments = []
    for v in sorted(branching):
        for e0 in outs[v]:
            if e0 in assigned:
                continue
            seg = []
            e = e0
            while True:
                seg.append(e)
                assigned.add(e)
                nxt = e[1:]
                if nxt in branching:
                    break
                nxt_out = outs[nxt]
                if len(nxt_out) != 1:
                    return segments, False
                e = nxt_out[0]
            segments.append(seg)
    if assigned != set(counts):
        return segments, False
    for seg in segments:
        mults = {counts[e] for e in seg}
        if len(mults) != 1:
            return segments, False
    unique_edges = {e for e, c in counts.items() if c == 1}
    covered = set()
    mult1_starts = Counter()
    for seg in segments:
        if counts[seg[0]] == 1:
            mult1_starts[seg[0][:-1]] += 1
            covered.update(seg)
    if covered != unique_edges:
        return segments, False
    # The audited note says "exactly one"; this is false when the total
    # outdegree is 2 (two types, both of multiplicity 1).  Correct rule:
    for v in branching:
        if len(outs[v]) >= 2:
            d = sum(counts[e] for e in outs[v])
            want = 1 if d >= 3 else 2
            if mult1_starts[v] != want:
                return segments, False
        else:
            if mult1_starts[v] not in (0, 1):
                return segments, False
    return segments, True


# ------------------------------------------------------- exact linear algebra
def det_fraction(mat):
    n = len(mat)
    if n == 0:
        return Fraction(1)
    a = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if a[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        det *= a[col][col]
        inv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                f = a[r][col] / inv
                for c in range(col, n):
                    a[r][c] -= f * a[col][c]
    return det


def arborescences_toward(counts, root):
    """Directed Matrix-Tree theorem for arborescences directed into root."""
    verts = sorted({e[:-1] for e in counts} | {e[1:] for e in counts})
    others = [v for v in verts if v != root]
    idx = {v: i for i, v in enumerate(others)}
    n = len(others)
    if n == 0:
        return Fraction(1)
    mat = [[Fraction(0)] * n for _ in range(n)]
    for e, c in counts.items():
        u, v = e[:-1], e[1:]
        if u == v:
            continue
        if u in idx:
            mat[idx[u]][idx[u]] += c
            if v in idx:
                mat[idx[u]][idx[v]] -= c
    return det_fraction(mat)


def best_sides(w, L, root):
    counts = wcounts(w, L)
    verts = {e[:-1] for e in counts} | {e[1:] for e in counts}
    prod_fact = 1
    for v in verts:
        d = sum(c for e, c in counts.items() if e[:-1] == v)
        prod_fact *= math.factorial(d - 1)
    rhs = 1
    for c in counts.values():
        rhs *= math.factorial(c)
    return arborescences_toward(counts, root) * prod_fact, rhs


# ---------------------------------------------------------------- read laws
Kmat = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in range(4)]
        for a in range(4)]


def window_law(w, L):
    h = len(w)
    p = defaultdict(Fraction)
    for pat, c in wcounts(w, L).items():
        p[pat] += Fraction(c, h)
    return p


def apply_channel(p, L):
    """K^{tensor L} applied to a law on 4^L, exact Fractions."""
    cur = dict(p)
    for axis in range(L):
        nxt = defaultdict(Fraction)
        stride = 4 ** (L - 1 - axis)
        for pat, val in cur.items():
            digit = pat[axis]
            for b in range(4):
                new = list(pat)
                new[axis] = b
                nxt[tuple(new)] += val * Kmat[digit][b]
        cur = dict(nxt)
    return cur


def kl_float(p, q):
    s = 0.0
    for x, v in p.items():
        if v > 0:
            s += float(v) * math.log(float(v) / float(q[x]))
    return s


def marginal_diff(wS, wT, L, J):
    h, hp = len(wS), len(wT)
    d = defaultdict(Fraction)
    for pat, c in wcounts(wS, L).items():
        d[tuple(pat[j] for j in J)] += Fraction(c, h)
    for pat, c in wcounts(wT, L).items():
        d[tuple(pat[j] for j in J)] -= Fraction(c, hp)
    return {k: v for k, v in d.items() if v != 0}


def first_m(wS, wT, L):
    for m in range(1, L + 1):
        for J in itertools.combinations(range(L), m):
            if marginal_diff(wS, wT, L, J):
                return m, J
    return None, None


def tensor_channel_m(d, m):
    """K^{tensor m} applied to a signed measure on 4^m, exact."""
    cur = dict(d)
    for axis in range(m):
        nxt = defaultdict(Fraction)
        for pat, val in cur.items():
            for b in range(4):
                new = list(pat)
                new[axis] = b
                nxt[tuple(new)] += val * Kmat[pat[axis]][b]
        cur = dict(nxt)
    return cur


def unique_count(w, K):
    return sum(1 for c in wcounts(w, K).values() if c == 1)


# --------------------------------------------------------------------- main
def main():
    lam = Fraction(14, 15)
    check(lam == Fraction(14, 15) and 4 * lam * lam == Fraction(784, 225)
          and 4 * lam * lam > 1, "lambda = 14/15, 4 lambda^2 = 784/225 > 1")
    check(8 * lam ** 4 == Fraction(307328, 50625), "8 lambda^4 = 307328/50625")
    kinv = [[Fraction(15, 14) * (1 if a == b else 0)
             - Fraction(1, 14) * Fraction(1, 4) for b in range(4)] for a in range(4)]
    check(all(sum(abs(kinv[r][c]) for r in range(4)) == Fraction(31, 28)
              for c in range(4)), "||K^{-1}||_{1->1} = max column sum = 31/28")

    # ------------------------------------------------ Lemma A structural census
    census = []
    for L in (2, 3, 4):
        tested = 0
        for h in range(L, 11):
            reps = {canonical(w) for w in itertools.product([0, 1], repeat=h)}
            for w in sorted(reps):
                if not primitive(w) or len(fibre(w, L, 2)) != 1:
                    continue
                tested += 1
                counted = wcounts(w, L)
                assert branching_form_ok(w, L), (w, L)
                uniq = unique_count(w, L)
                assert uniq >= 1, (w, L)
                decomp = segment_decomposition(w, L)
                if decomp is None:
                    assert all(c == 1 for c in counted.values()) and uniq == h, (w, L)
                else:
                    segs, ok = decomp
                    assert ok, (w, L)
                    assert sum(len(s) for s in segs if counted[s[0]] == 1) == uniq, (w, L)
        census.append((f"binary L={L}, h<=10", tested))
    for L in (2, 3):
        tested = 0
        for h in range(L, 7):
            reps = {canonical(w) for w in itertools.product(range(4), repeat=h)}
            for w in sorted(reps):
                if not primitive(w) or len(fibre(w, L, 2)) != 1:
                    continue
                tested += 1
                assert branching_form_ok(w, L), (w, L)
                assert unique_count(w, L) >= 1, (w, L)
                decomp = segment_decomposition(w, L)
                if decomp is None:
                    assert all(c == 1 for c in wcounts(w, L).values())
                else:
                    _, ok = decomp
                    assert ok, (w, L)
        census.append((f"DNA L={L}, h<=6", tested))
    check(all(t > 0 for _, t in census),
          "Lemma A census (branching form, u_S >= 1, segment decomposition): "
          + "; ".join(f"{n} {t} words" for n, t in census))
    # explicit counterexample to the note's "exactly one mult-1 segment" clause
    segs, ok = segment_decomposition((0, 0, 1), 2)
    starts = Counter(s[0][:-1] for s in segs if wcounts((0, 0, 1), 2)[s[0]] == 1)
    check(ok and starts[(0,)] == 2,
          "001 at L=2: out-branching vertex 0 has outdegree 2 and is the tail of "
          "TWO multiplicity-1 segments (the note says exactly one)")

    # ---------------------------------------------------------- BEST identity
    # For a word with f rotation classes in its fibre:
    #   T_r * prod_v (outdeg(v)-1)! = f * prod_e m_e!
    best_cases = 0
    for L in (2, 3):
        for h in range(L, 9):
            reps = {canonical(w) for w in itertools.product([0, 1], repeat=h)}
            for w in sorted(reps):
                if not primitive(w):
                    continue
                classes = fibre(w, L, 5000)
                assert len(classes) < 5000, (w, L, "fibre cap hit")
                if len(classes) != 1:
                    continue
                f = 1
                counts = wcounts(w, L)
                root = tuple(w[:L - 1])
                lhs, rhs = best_sides(w, L, root)
                assert lhs == f * rhs, (w, L, lhs, f, rhs)
                best_cases += 1
    check(best_cases > 0,
          f"BEST count with fibre size f: T_r*prod(outdeg-1)! = f*prod m_e! "
          f"on {best_cases} binary words (exact determinant)")

    # ------------------------------------- Theorem 2/3 on cross-length census
    lam_f = 14 / 15
    for L in (2, 3, 4):
        reps_by_h = {}
        for h in range(L, 10):
            reps = {canonical(w) for w in itertools.product([0, 1], repeat=h)}
            reps_by_h[h] = [w for w in sorted(reps)
                            if primitive(w) and len(fibre(w, L, 2)) == 1]
        laws = {w: apply_channel(window_law(w, L), L)
                for ws in reps_by_h.values() for w in ws}
        npairs = 0
        collapse = 0
        worst = None
        for h in range(L, 9):
            for hp in range(h + 1, 10):
                g = math.gcd(h, hp)
                unit = Fraction(g, h * hp)
                for S in reps_by_h[h]:
                    for T in reps_by_h[hp]:
                        npairs += 1
                        m, J = first_m(S, T, L)
                        assert m is not None, (S, T)
                        if m <= 4:
                            DJ = marginal_diff(S, T, L, J)
                            assert len(DJ) >= 2 ** m, (S, T, m, J, len(DJ))
                            assert all((h * hp // g) % v.denominator == 0
                                       for v in DJ.values()), (S, T, m, J)
                            got = {k: v for k, v in tensor_channel_m(DJ, m).items()
                                   if v != 0}
                            assert got == {k: lam ** m * v for k, v in DJ.items()}, (
                                S, T, m, J)
                            collapse += 1
                        kl = kl_float(laws[S], laws[T])
                        # (M)
                        boundM = 0.5 * (4 * lam_f ** 2) ** m * g * g / (h * h * hp * hp)
                        assert kl + 1e-12 >= boundM, (S, T, kl, boundM)
                        # (U) at every level
                        for K in range(1, L + 1):
                            uT = unique_count(T, K)
                            uS = unique_count(S, K)
                            a = h // g
                            up = uT if a == 1 else len(
                                {x for x in wcounts(S, K) if wcounts(S, K)[x] == 1}
                                | {x for x in wcounts(T, K) if wcounts(T, K)[x] == 1})
                            boundU = 0.5 * (28 / 31) ** (2 * K) * up * up * g * g / (h * h * hp * hp)
                            assert kl + 1e-12 >= boundU, (S, T, K, kl, boundU)
                            DK = marginal_diff(S, T, K, tuple(range(K)))
                            assert sum(abs(v) for v in DK.values()) >= uT * unit, (
                                S, T, K)
                            if a > 1:
                                union = ({x for x, c in wcounts(S, K).items() if c == 1}
                                         | {x for x, c in wcounts(T, K).items() if c == 1})
                                assert sum(abs(v) for v in DK.values()) >= len(union) * unit, (
                                    S, T, K)
                            if uT > 0:
                                assert DK, (S, T, K)
                        ratio = kl / (L / hp ** 4)
                        if worst is None or ratio < worst[0]:
                            worst = (ratio, S, T)
        check(npairs > 0,
              f"L={L} cross-length census {npairs} pairs: (M), (U) all K, "
              f"marginal collapse on {collapse} pairs (float KL); "
              f"min ratio={worst[0]:.3f}")

    # ------------------------------ the audited witness and the refuted bound
    S, T, L = (0, 0, 0, 1, 1, 1), (0, 0, 0, 0, 1, 1, 1, 1), 2
    h, hp = len(S), len(T)
    g = math.gcd(h, hp)
    m, J = first_m(S, T, L)
    kl = kl_float(apply_channel(window_law(S, L), L),
                  apply_channel(window_law(T, L), L))
    check(g == 2 and m == 2 and kl < 2 * lam_f ** 4 / hp ** 2
          and kl >= 0.5 * (4 * lam_f ** 2) ** m * g * g / (h * h * hp * hp),
          f"witness 000111/00001111 L=2: KL={kl:.6f} < 2 lambda^4/h'^2 "
          f"but >= (M)")

    # ----------------------------------------------------------- Theorem 4 (DV)
    def moments(W, L):
        hh = len(W)
        phi = {0: Fraction(1, 60), 1: Fraction(19, 20)}
        means, varis = [], []
        for x in range(hh):
            win = [W[(x + i) % hh] for i in range(L)]
            means.append(sum(phi[a] for a in win))
            varis.append(sum(phi[a] * (1 - phi[a]) for a in win))
        mu = sum(means) / hh
        varE = sum((v - mu) ** 2 for v in means) / hh
        evar = sum(varis) / hh
        return mu, varE, evar

    def onec(n):
        return tuple([0] * (n - 1) + [1])

    for hh, L in [(10, 3), (20, 4), (11, 3), (8, 2)]:
        S, T = onec(hh), onec(hh + 1)
        muS, _, _ = moments(S, L)
        muT, varET, evarT = moments(T, L)
        delta = muS - muT
        sig2 = varET + evarT
        assert varET <= L, (hh, L, varET)
        assert sig2 >= Fraction(59, 3600) * L, (hh, L, sig2)
        dv = min(delta * delta / (4 * sig2), Fraction(59, 3600) * L / (L * L))
        kl = kl_float(apply_channel(window_law(S, L), L),
                      apply_channel(window_law(T, L), L))
        assert kl + 1e-12 >= float(dv), (hh, L, kl, dv)
        check(True, f"one-C h={hh} L={L}: (S) C1=1, Var(E[F|X])={float(varET):.4f}, "
                    f"KL={kl:.3e} >= DV {float(dv):.3e}")
    # the c of Theorem 4 at the one-C parameters (M0,D0,C1) = (1,0,1)
    c = min(lam ** 2, lam ** 2 / (8 * 1 * (1 + Fraction(1, 4))), Fraction(1, 60) / 2)
    check(c == Fraction(1, 120), "Theorem 4 one-C constant c = min{...} = 1/120")
    # phi(1-phi) >= 60^-m / 2 on the admissible mean interval
    ok = True
    for m in range(1, 6):
        lo = Fraction(1, 60 ** m)
        for phi in (lo, Fraction(1, 2), 1 - lo):
            if phi * (1 - phi) < lo / 2:
                ok = False
    check(ok, "conditional Bernoulli variances: phi(1-phi) >= 60^-m/2")

    # ------------------------------------------- composition arithmetic (claims)
    t = Fraction(31, 10)
    B, Lc, n = 3, 2, 126
    U_t = max(u for u in range(0, n + Lc + 2) if u ** 4 * t <= n * Lc) if any(
        u ** 4 * t <= n * Lc for u in range(0, n + Lc + 2)) else 0
    ti = 4
    U_ti = max(u for u in range(0, n + Lc + 2) if u ** 4 * ti <= n * Lc) if any(
        u ** 4 * ti <= n * Lc for u in range(0, n + Lc + 2)) else 0
    check(n >= B ** 4 * t / Lc and U_t >= B and U_ti < B,
          "ceil(t) is real: L=2,B=3,t=31/10,n=126 has U_t >= B but U_ti < B")
    # exponent bookkeeping at n = B^4 t/L
    c = Fraction(3, 8)
    BB, LL = 1000, 7
    tt = Fraction(3)
    nn = Fraction(BB ** 4) * tt / LL
    check(nn * (c * LL / BB ** 4) == c * tt and
          nn * (c / BB ** 4) == c * tt / LL,
          "at n=B^4 t/L: KL>=c L/B^4 gives exponent ct; KL>=c/B^4 gives ct/L")
    check(Fraction(9, 8) / nn == (Fraction(9, 8) * LL / (tt * BB ** 4)),
          "two-point Pinsker: TV>=3/4 at n gives KL >= (9/8)/n")
    # at B = L the scale B^4 t is far above the sharp N*(L,L) = Theta(L(t+ln L))
    ok = True
    for LL in range(40, 1001):
        ub = 15000 * LL * (3 + math.log(LL))
        if not (LL ** 4 * 3 > ub):
            ok = False
    check(ok, "B=L: B^4 t = L^4 t exceeds the audited upper bound on N*(L,L) for L=40..1000")

    print(f"all checks passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
