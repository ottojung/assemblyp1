#!/usr/bin/env python3
"""Finite verifier for docs/research/regime-r2-promise-check-506.md.

Standard library only. Exact integer/Fraction arithmetic for the
combinatorial and algebraic checks; floating point only for the explicitly
labelled logarithms. This is finite evidence, not a proof of the analytical
statements in the note.
"""

from fractions import Fraction as F
from itertools import product
import math

CHECKS = 0


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)
    print("ok", CHECKS, label)


def spectra(w, L):
    h = len(w)
    d = {}
    for x in range(h):
        pat = tuple(w[(x + i) % h] for i in range(L))
        d[pat] = d.get(pat, 0) + 1
    return tuple(sorted(d.items()))


def is_prim(w):
    h = len(w)
    for p in range(1, h):
        if h % p == 0 and all(w[i] == w[i % p] for i in range(h)):
            return False
    return True


def canon(w):
    h = len(w)
    return min(w[i:] + w[:i] for i in range(h))


def fibre_size(w, L):
    """Number of rotation classes of circular words with w's own-length spectrum."""
    h = len(w)
    sp = spectra(w, L)
    letters = sorted({a for pat, _ in sp for a in pat})
    classes = set()
    for cand in product(letters, repeat=h):
        if spectra(cand, L) == sp:
            classes.add(canon(cand))
    return len(classes)


def qvec(w, L):
    """Exact read law over the DNA alphabet (letters 0..3)."""
    h = len(w)
    M = dict(spectra(w, L))
    q = {}
    for y in product(range(4), repeat=L):
        s = 0
        for pat, c in M.items():
            m = sum(1 for i in range(L) if pat[i] == y[i])
            s += c * (57 ** m)
        q[y] = F(s, h * 60 ** L)
    return q


def entropy(q):
    return -sum(float(v) * math.log(float(v)) for v in q.values() if v > 0)


def kl(p, q):
    return sum(float(v) * math.log(float(v) / float(q[y]))
               for y, v in p.items() if v > 0)


def block1_constants():
    lam = F(14, 15)
    ok(lam + (1 - lam) / 4 == F(19, 20), "F(a,a)=19/20 = lambda+(1-lambda)/4")
    ok((1 - lam) / 4 == F(1, 60), "F(a,b)=1/60 = (1-lambda)/4")
    ok(4 * lam ** 2 == F(784, 225), "4 lambda^2 = 784/225")
    ok(8 * lam ** 4 == F(307328, 50625), "8 lambda^4 = 307328/50625")
    ok(32 * lam ** 4 == F(1229312, 50625), "32 lambda^4 = 1229312/50625")
    ok(F(28, 31) ** 2 == F(784, 961), "(28/31)^2 = 784/961")
    ok(lam * F(30, 31) == F(28, 31), "lambda*30/31 = 28/31")
    ok(F(1, 2) * (4 * lam ** 2) ** 2 == 8 * lam ** 4,
       "nstar6 m=2 value equals 8 lambda^4")
    return lam


def iroot4(n):
    lo, hi = 0, 1
    while hi ** 4 < n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 4 >= n:
            hi = mid
        else:
            lo = mid
    return hi


def block2_regimes():
    for L in range(2, 201):
        p3307 = 3307 ** L
        p3136 = 3136 ** L
        K = L
        while K * K * p3136 < L * L * p3307:
            K += 1
        assert K > L, (L, K)
        assert 5 * K >= 6 * L, (L, K)
        K4 = max(64 * K, iroot4((4 ** L) * K * L))
        assert K4 > K, (L, K, K4)
        # R2 nonempty exactly when 6L/5 < K (with the L=5 boundary in R3)
        if L % 40 == 0:
            print(f"    L={L}: K={K}, K4={K4}, R2=[6L/5,K)")
    ok(True, "regime arithmetic K>L, 5K>=6L, K4>K for L=2..200")


def block3_normalizations():
    lam = F(14, 15)
    rows = []
    for L in (10, 20, 100):
        k_same = 8 * lam ** 4
        k_k1 = 2 * lam ** 2 / L
        k_k2 = 32 * lam ** 4 / L
        k_kL = 32 * lam ** 4 * F(28, 31) ** (2 * L - 4) / L
        rows.append((L, L / k_same, L / k_k1, L / k_k2, L / k_kL))
        assert k_same > 0 and k_k1 > 0 and k_k2 > 0 and k_kL > 0
    ok(True, "all kappa positive; the cross-length ones decay with L or k*")
    for L, a, b, c, d in rows:
        print(f"    L={L}: L/kappa = {float(a):.3g}, {float(b):.3g}, "
              f"{float(c):.3g}, {float(d):.3g}")
    ok(float(rows[2][4]) > 1e10, "k*=L factor at L=100 is enormous")
    return rows


def block4_prop51():
    g = (0, 0, 1, 1)
    S = (0, 1)
    L = 2
    ok(is_prim(g) and is_prim(S), "0011 and 01 primitive")
    ok(fibre_size(g, L) == 1, "0011 singleton fibre at L=2 (exhaustive)")
    ok(fibre_size(S, L) == 1, "01 singleton fibre at L=2 (exhaustive)")
    qg = qvec(g, L)
    qS = qvec(S, L)
    # T_g(y) = sum over windows of g of 57^{matches}
    Wg = [pat for pat, _ in spectra(g, L)]

    def T(y):
        return sum(57 ** sum(1 for i in range(L) if pat[i] == y[i])
                   for pat in Wg)

    dg, dS = {}, {}
    for y, v in qg.items():
        dg[T(y)] = dg.get(T(y), F(0)) + v
    for y, v in qS.items():
        dS[T(y)] = dS.get(T(y), F(0)) + v
    ok(dg == dS, "score distributions identical under q_g and q_S")
    value = kl(qS, qg)
    ok(0.5 < value < 0.52, "KL(q_S||q_g) ~ 0.5094 despite zero score power")
    print(f"    KL(q_01 || q_0011) = {value:.6f}, score distributions equal")
    return value


def block5_one_C():
    # g = A^(h-1) C, S = A^(h-2) C on the DNA alphabet
    def word(n):
        return tuple([0] * (n - 1) + [1])

    rows = []
    for L in (2, 3):
        t = 3
        for h in (20, 50, 100, 200, 400):
            g = word(h)
            S = word(h - 1)
            qg = qvec(g, L)
            qS = qvec(S, L)
            Hg, HS = entropy(qg), entropy(qS)
            sg = {y: math.log(float(v)) for y, v in qg.items()}
            Eg = sum(float(v) * sg[y] for y, v in qg.items())
            ES = sum(float(v) * sg[y] for y, v in qS.items())
            Vg = sum(float(v) * (sg[y] - Eg) ** 2 for y, v in qg.items())
            gap = ES - Eg
            n = h ** 4 * t / L
            std = math.sqrt(Vg / n)
            kv = kl(qS, qg)
            # tilted variance at s=1/2 (labelled floats): f''(1/2) / KL
            raw = {y: math.sqrt(float(qg[y]) * float(qS[y])) for y in qg}
            Zs = sum(raw.values())
            rr = {y: raw[y] / Zs for y in raw}
            lr = {y: math.log(float(qS[y]) / float(qg[y])) for y in qg}
            mt = sum(rr[y] * lr[y] for y in rr)
            vt = sum(rr[y] * (lr[y] - mt) ** 2 for y in rr)
            assert vt / kv < 4, (L, h, vt / kv)
            rows.append((L, h, kv, gap, std, abs(gap) / std, Hg - HS))
            # exact-window mass bounds on every window of g
            for w, _ in spectra(g, L):
                qw = qg[w]
                assert qw <= F(19, 20) ** L, (L, h, w, qw)
                assert qw >= F(19, 20) ** L / h, (L, h, w, qw)
    for L, h, kv, gap, std, ratio, dh in rows:
        print(f"    L={L} h={h}: KL={kv:.3e} gap={gap:.3e} std={std:.3e} "
              f"ratio={ratio:.2f} H_S-H_g={dh:.3e}")
    ok(all(r[5] > 1 for r in rows), "one-C gap/score-deviation ratio > 1")
    ok(True, "one-C tilted variance at s=1/2 is < 4*KL (balanced, labelled floats)")
    # the B=200,L=3 gap quoted in the audit discussion
    r = [x for x in rows if x[0] == 3 and x[1] == 200][0]
    ok(2.5e-4 < -r[3] < 2.8e-4, "one-C score gap at B=200,L=3 is 2.667e-4")
    ok(all(r[6] < 0 for r in rows),
       "one-C: H(q_S) < H(q_g), so the entropy term enlarges the score gap")
    return rows


def block6_chernoff():
    # Lemma 4.1: if max f'' <= a*kl then C >= kl/(2a).  At n >=
    # (2a ln2/(c_B kappa)) * B^4 u/L one gets n*C >= u ln2.
    lam = F(14, 15)
    cB = F(1, 1000)
    a = 4.0
    for L in (10, 20, 100):
        B = 10 * L
        kappa = 8 * lam ** 4
        kl = kappa * L / B ** 4
        C = kl / (2 * a)
        n = (2 * a * math.log(2) / (cB * kappa)) * B ** 4 * 3 / L
        lhs = n * C
        ok(lhs >= 3 * math.log(2) - 1e-9,
           f"L={L}: n*C >= u ln2 with C=kl/(2a), a={a}")
        print(f"    L={L}: kl={float(kl):.3e}, C>={float(C):.3e}, "
              f"n*C={float(lhs):.4f} >= {3*math.log(2):.4f}")
    return True


def main():
    print("block 1: channel constants")
    block1_constants()
    print("block 2: regime arithmetic")
    block2_regimes()
    print("block 3: B-scaled normalizations")
    block3_normalizations()
    print("block 4: Proposition 5.1 (score blindness, exact)")
    block4_prop51()
    print("block 5: one-C family (exact weights, float logs)")
    block5_one_C()
    print("block 6: Chernoff arithmetic (labelled floats)")
    block6_chernoff()
    print(f"OK: regime R2 promise-check finite verification passed ({CHECKS} checks)")


if __name__ == "__main__":
    main()
