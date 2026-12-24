#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-forceshortend-506.md (O3/E16).

No shared code with verify_506_x10_o3_force_shortend.py. Stdlib only, exact
integer arithmetic, deterministic, no floating point in decisions.
"""

from __future__ import annotations

import resource
import sys


def mb():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0


def must(cond, msg):
    if not cond:
        raise AssertionError(msg)


def bit(p, i, q):
    j = i % q
    return (p >> j) & 1


def is_primitive(p, q):
    for d in range(1, q + 1):
        if q % d:
            continue
        ok = True
        for i in range(q):
            if bit(p, i, q) != bit(p, i, d):
                ok = False
                break
        if ok:
            return d == q
    return False


def prim_words(q):
    return [p for p in range(1 << q) if is_primitive(p, q)]


def delta_vec(p, q, rho):
    return [bit(p, i + rho, q) - bit(p, i, q) for i in range(q)]


def f_vec(p, q, k):
    return [bit(p, i + k, q) - bit(p, i, q) for i in range(q)]


def h_vec(p, q, k, rho):
    return [bit(p, i + k - rho, q) - bit(p, i, q) for i in range(q)]


def e_word(p, q, rho, G, k):
    A = G - k
    f = f_vec(p, q, k)
    h = h_vec(p, q, k, rho)
    return [f[x % q] if x < A else h[x % q] for x in range(G)]


def build_ST(p, q, rho, d, G, k):
    m = G + d
    w = [bit(p, i, q) for i in range(m)]
    P = [bit(p, i, q) for i in range(G)]
    v = [bit(p, G + i, q) for i in range(d)]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    return S, T, m


def n11(seq, s):
    n = len(seq)
    total = 0
    for i in range(n):
        if seq[i] == 1 and seq[(i + s) % n] == 1:
            total += 1
    return total


def D_def(p, q, rho, d, G, k, L):
    S, T, m = build_ST(p, q, rho, d, G, k)
    n = 2 * m
    cache = {}

    def D_at(s):
        s = s % n
        if s in cache:
            return cache[s]
        v = n11(S, s) - n11(T, s)
        cache[s] = v
        return v

    return D_at, n, m


def E_id_band_rhs(p, q, rho, G, k, s):
    e = e_word(p, q, rho, G, k)
    dv = delta_vec(p, q, rho)
    B = 0
    for x in range(G - s - q):
        B += e[x] * e[x + s + q]
    for x in range(G - s):
        B -= e[x] * e[x + s]
    C2 = 0
    for j in range(q):
        C2 += dv[j] * e[s + j]
    C3 = 0
    for j in range(q):
        C3 -= dv[j] * e[G - s - q + j]
    return B + C2 + C3


def midid_rhs(p, q, rho, G, k, r):
    dv = delta_vec(p, q, rho)
    f = f_vec(p, q, k)
    h = h_vec(p, q, k, rho)

    def Phi(t):
        return sum(f[c] * f[(c + t) % q] for c in range(q))

    def Ccross(t):
        return sum(dv[c] * f[(c + t) % q] for c in range(q))

    val = -Phi(k - r)
    for u in range(r):
        val += dv[u] * h[(rho - r + u) % q]
    val += Ccross(k - r)
    for j in range(q - r):
        val -= dv[j] * f[(rho + r + j - k) % q]
    for j in range(q - r, q):
        val -= dv[j] * h[(rho + r + j - k) % q]
    return val


def remainder_instances(qmax, Gmult_max=5, all_L=False):
    out = []
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(2, Gmult_max + 1):
                G = rho + t * q
                d = q
                m = G + d
                Lmin = max(q + 2, (5 * m) // 6 + 1)
                Lmax = G
                if Lmin > Lmax:
                    continue
                Ls = list(range(Lmin, Lmax + 1)) if all_L else [Lmax]
                for L in Ls:
                    for A in range(1, q):
                        k = G - A
                        if k % q == 0:
                            continue
                        must((rho - A) % q == k % q, "congruence")
                        if (rho - A) % q == 0:
                            continue
                        out.append((q, rho, d, G, L, k, A))
    return out


def block_arith():
    n = 0
    for q in range(2, 9):
        for rho in range(q):
            for t in range(2, 7):
                G = rho + t * q
                for A in range(1, q):
                    k = G - A
                    if k % q == 0:
                        continue
                    if (rho - A) % q == 0:
                        continue
                    must(1 <= A <= q - 1, "A range")
                    must((G - k) == A, "A def")
                    for s in range(1, 20):
                        lhs = G - (s + q + k)
                        rhs = A - q - s
                        must(lhs == rhs, "identity")
                        must(lhs <= -2, "no transfer")
                        must(not (G >= s + q + k), "transfer false")
                    n += 1
    return n


def block_eidband():
    n = 0
    cases = remainder_instances(7, Gmult_max=5, all_L=False)
    for (q, rho, d, G, L, k, A) in cases:
        for p in prim_words(q):
            D_at, nn, m = D_def(p, q, rho, d, G, k, L)
            for s in range(0, G - q + 1):
                Es = D_at((s + q) % nn) - D_at(s % nn)
                rhs = E_id_band_rhs(p, q, rho, G, k, s)
                must(Es == rhs, f"C eid {q,rho,G,k,p,s,Es,rhs}")
                n += 1
    return n


def block_nozero():
    cases = remainder_instances(8, Gmult_max=5, all_L=True)
    ncases = 0
    nwords = 0
    nzeros = 0
    for (q, rho, d, G, L, k, A) in cases:
        ncases += 1
        for p in prim_words(q):
            must(k % q != 0, "k orbit")
            must((G - k) % q != 0, "G-k orbit")
            nwords += 1
            D_at, nn, m = D_def(p, q, rho, d, G, k, L)
            allzero = True
            for s in range(1, L - q):
                Es = D_at((s + q) % nn) - D_at(s % nn)
                if Es != 0:
                    allzero = False
                    break
            if allzero:
                nzeros += 1
                raise AssertionError(f"ZERO {q,rho,G,L,k,p}")
    return ncases, nzeros, nwords


def block_midid_mismatch():
    n = 0
    n_match_transfer = 0
    n_diff_remainder = 0
    n_same_remainder = 0
    cases = remainder_instances(7, Gmult_max=5, all_L=False)
    for (q, rho, d, G, L, k, A) in cases:
        for p in prim_words(q):
            D_at, nn, m = D_def(p, q, rho, d, G, k, L)
            for r in range(1, q + 1):
                s = k - r
                if s < 0 or s > G - q:
                    continue
                Es = D_at((s + q) % nn) - D_at(s % nn)
                rhs_band = E_id_band_rhs(p, q, rho, G, k, s)
                must(rhs_band == Es, f"E band {q,rho,G,k,p,r,s}")
                rhs_mid = midid_rhs(p, q, rho, G, k, r)
                transfer = (G >= s + q + k)
                if transfer:
                    must(rhs_mid == Es, f"E transfer match {q,rho,G,k,p,r,s}")
                    n_match_transfer += 1
                else:
                    if rhs_mid == Es:
                        n_same_remainder += 1
                    else:
                        n_diff_remainder += 1
                n += 1
    for q in range(2, 6):
        for rho in range(q):
            for k in range(q + 1, 3 * q + 1):
                if k % q == 0:
                    continue
                G = rho % q
                while G < 2 * k + 2 * q:
                    G += q
                d = q
                L = G
                for p in prim_words(q):
                    D_at, nn, m = D_def(p, q, rho, d, G, k, L)
                    for r in range(1, q + 1):
                        s = k - r
                        if s < 1 or s > G - q:
                            continue
                        if G < s + q + k:
                            continue
                        Es = D_at((s + q) % nn) - D_at(s % nn)
                        rhs_mid = midid_rhs(p, q, rho, G, k, r)
                        must(rhs_mid == Es, f"E nonrem {q,rho,G,k,p,r,s}")
                        n_match_transfer += 1
                        n += 1
    return n, n_match_transfer, n_diff_remainder, n_same_remainder


def block_front():
    n = 0
    cases = remainder_instances(7, Gmult_max=5, all_L=False)
    for (q, rho, d, G, L, k, A) in cases:
        for p in prim_words(q):
            D_at, nn, m = D_def(p, q, rho, d, G, k, L)
            for s in range(1, max(1, k - q)):
                if s > G - q or s > L - q - 1:
                    continue
                must(not (G >= s + q + k), "front transfer")
                Es = D_at((s + q) % nn) - D_at(s % nn)
                rhs = E_id_band_rhs(p, q, rho, G, k, s)
                must(Es == rhs, f"F eid {q,rho,G,k,p,s}")
                n += 1
    return n


def block_A_crosscheck():
    n = 0
    for q in range(2, 5):
        for rho in range(q):
            for dmult in (1, 2):
                d = dmult * q
                for t in range(2, 5):
                    G = rho + t * q
                    m = G + d
                    ks = [k for k in range(1, G) if k % q != 0 and (G - k) % q != 0]
                    ks = ks[:4] + ks[-2:]
                    for k in ks:
                        for p in prim_words(q):
                            S, T, m2 = build_ST(p, q, rho, d, G, k)
                            must(m2 == m, "m")
                            w = [bit(p, i, q) for i in range(m)]
                            dv = delta_vec(p, q, rho)
                            e = e_word(p, q, rho, G, k)
                            b = [dv[j % q] for j in range(d)] + e
                            must(len(b) == m, "b len")
                            for s in range(1, min(m, 12)):
                                lin = 0
                                for j in range(m):
                                    lin += b[j] * (w[(j - s) % m] + w[(j + s) % m])
                                Qs = 0
                                for j in range(m - s):
                                    Qs += b[j] * b[j + s]
                                Df = lin + Qs
                                Dd = n11(S, s) - n11(T, s)
                                must(Df == Dd, f"A {q,rho,d,G,k,p,s,Df,Dd}")
                                n += 1
    return n


def mutations():
    caught = 0
    total = 0
    total += 1
    try:
        q, rho, G, k, A = 3, 1, 10, 8, 2
        must(G >= 1 + q + k, "bad")
    except AssertionError:
        caught += 1
    total += 1
    try:
        q, rho, d, G, k, p, s = 2, 0, 2, 6, 5, 1, 1
        D_at, nn, _ = D_def(p, q, rho, d, G, k, G)
        Es = D_at((s + q) % nn) - D_at(s % nn)
        rhs = -E_id_band_rhs(p, q, rho, G, k, s)
        must(Es == rhs, "bad")
    except AssertionError:
        caught += 1
    total += 1
    try:
        q, rho, d, G, k, p = 3, 1, 3, 10, 8, 1
        D_at, nn, _ = D_def(p, q, rho, d, G, k, G)
        r = 1
        s = k - r
        Es = D_at((s + q) % nn) - D_at(s % nn)
        rhs = midid_rhs(p, q, rho, G, k, r)
        must(Es == rhs, "bad")
    except AssertionError:
        caught += 1
    total += 1
    try:
        q, rho, d, G, L, k, p = 3, 1, 3, 10, 10, 8, 1
        D_at, nn, _ = D_def(p, q, rho, d, G, k, L)
        allzero = all((D_at((s + q) % nn) - D_at(s % nn)) == 0 for s in range(1, L - q))
        must(allzero, "bad")
    except AssertionError:
        caught += 1
    total += 1
    try:
        q, rho, d, G, k, p, s = 2, 0, 2, 6, 5, 1, 1
        S, T, m = build_ST(p, q, rho, d, G, k)
        w = [bit(p, i, q) for i in range(m)]
        dv = delta_vec(p, q, rho)
        e = e_word(p, q, rho, G, k)
        b = [dv[j % q] for j in range(d)] + e
        lin = 0
        for j in range(m):
            lin += b[j] * (w[(j - s) % m] + w[(j + s) % m])
        Qs = 0
        for j in range(m - s):
            Qs += b[j] * b[j + s]
        Df = lin + Qs + 1
        Dd = n11(S, s) - n11(T, s)
        must(Df == Dd, "bad")
    except AssertionError:
        caught += 1
    return caught, total


def main():
    do_mut = "--mutate" in sys.argv
    nA = block_A_crosscheck()
    nB = block_arith()
    nC = block_eidband()
    nDcases, nDzeros, nDwords = block_nozero()
    nE, nEmatch, nEdiff, nEsame = block_midid_mismatch()
    nF = block_front()
    pins = {
        "A": nA,
        "B": nB,
        "C": nC,
        "D_cases": nDcases,
        "D_zeros": nDzeros,
        "D_words": nDwords,
        "E": nE,
        "E_match_transfer": nEmatch,
        "E_diff_remainder": nEdiff,
        "E_same_remainder": nEsame,
        "F": nF,
    }
    expected = {
        "A": 25918,
        "B": 700,
        "C": 163092,
        "D_cases": 118,
        "D_zeros": 0,
        "D_words": 16824,
        "E": 30220,
        "E_match_transfer": 7384,
        "E_diff_remainder": 17678,
        "E_same_remainder": 5158,
        "F": 134952,
    }
    for k, v in expected.items():
        must(pins[k] == v, f"PIN {k}: {pins[k]} != {v}")
    total = nA + nB + nC + nDcases + nE + nF
    print(f"A={nA} B={nB} C={nC} D={nDcases}/{nDzeros}/{nDwords} E={nE} (match={nEmatch} diff={nEdiff} same={nEsame}) F={nF}")
    print(f"TOTAL={total}")
    print(f"PEAK_MB={mb():.1f}")
    if do_mut:
        c, t = mutations()
        print(f"MUTATE={c}/{t}")
        must(c == t, "mutations")
    print("OK")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print(f"FAIL: {e}")
        sys.exit(1)
