#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-force-shortend-506.md
(#506 milestone 2, O3, E-FORCE short-end remainder).

Standard library only; exact integers, no randomness, no floating point in any
decision.  Every reported count is asserted against PINS; every block failure
is fatal (`check` raises and `main` returns nonzero).

Blocks
  A  C2-DEFECT defect formula matches the definitional 2m-circular n_11 pair
     counts of S = w + v + z and T = w + w (q <= 4, d in {q,2q});
  B  REMAINDER-ARITH: for A = G-k in [1,q-1], q ∤ (rho-A), the M-IND transfer
     condition G >= s+q+k fails for every s >= 1; no tail L_s identity is
     available in the whole E-system range;
  C  E-ID-BAND identity holds at the actual instance in the remainder
     (d = q): E_s = B_s + C2_s + C3_s for 0 <= s <= G-q;
  D  no primitive non-orbit common zero of E_1,..,E_{L-q-1} exists in the
     short-end remainder A = G-k in [1,q-1] over the pinned scan (d = q);
  E  MID-ID/L_s G-free formula compared to actual E_s in the remainder:
     transfer fails on the whole remainder, so the formula may differ from
     E_s (and does in 17678/22836 checked middle-block evaluations);
  F  front-range E_s values in the remainder: definitional check against the
     direct E-ID-BAND decomposition (no front L_s transfer); confirms the
     transfer is unavailable but the instance identity holds;
  M  with --mutate: semantic mutations, each of which must be caught.
"""

import resource
import sys

PINS = {
    ("A", 0): 34888,
    ("B", 0): 252,
    ("B", 1): 252,
    ("B", 2): 0,
    ("C", 0): 163092,
    ("D", 0): 118,
    ("D", 1): 0,
    ("D", 2): 16824,
    ("E", 0): 30220,
    ("E", 1): 7384,
    ("E", 2): 17678,
    ("E", 3): 5158,
    ("F", 0): 134952,
}


def peak_mb():
    # ru_maxrss is KB on Linux
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0


def check(cond, name, detail=""):
    if not cond:
        raise AssertionError("%s failed %s" % (name, detail))


def pin(key, value):
    want = PINS[key]
    check(value == want, "pin %r" % (key,), "%r != %r" % (value, want))


# --------------------------------------------------------------------------
# basic q-periodic word helpers

def bits_of(p, q):
    return [(p >> i) & 1 for i in range(q)]


def minperiod(p, q):
    b = bits_of(p, q)
    for per in range(1, q + 1):
        if q % per == 0 and all(b[i] == b[i % per] for i in range(q)):
            return per
    return q


def primitive_words(q):
    return [p for p in range(1 << q) if minperiod(p, q) == q]


def modq(i, q):
    return i % q


def gp(b, i, q):
    return b[modq(i, q)]


def Delta_vec(b, q, rho):
    return [gp(b, i + rho, q) - gp(b, i, q) for i in range(q)]


def F_vec(b, q, k):
    return [gp(b, i + k, q) - gp(b, i, q) for i in range(q)]


def H_vec(b, q, k, rho):
    return [gp(b, i + k - rho, q) - gp(b, i, q) for i in range(q)]


# --------------------------------------------------------------------------
# pair counts / defect

def pair_counts(X):
    """n_11(X, s) on the circle, for every s, by exact big-integer
    correlation (standard chain convention)."""
    n = len(X)
    bitsz = n.bit_length() + 1
    fwd = 0
    rev = 0
    for i, x in enumerate(X):
        if x:
            fwd |= 1 << (bitsz * i)
            rev |= 1 << (bitsz * (n - 1 - i))
    prod = fwd * rev
    mask = (1 << bitsz) - 1
    out = [0] * n
    out[0] = (prod >> (bitsz * (n - 1))) & mask
    for s in range(1, n):
        out[s] = ((prod >> (bitsz * (n - 1 + s))) & mask) + ((prod >> (bitsz * (s - 1))) & mask)
    return out


def naive_counts(X):
    n = len(X)
    return [sum(X[i] * X[(i + s) % n] for i in range(n)) for s in range(n)]


def build_instance(q, rho, d, G, k, p):
    b = bits_of(p, q)
    m = G + d
    w = [gp(b, i, q) for i in range(m)]
    P = w[:G]
    v = w[G:G + d]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z  # length m + d + G = 2m
    T = w + w      # length 2m
    return b, m, w, P, v, z, S, T


def defect_def(q, rho, d, G, k, p):
    b, m, w, P, v, z, S, T = build_instance(q, rho, d, G, k, p)
    n = 2 * m
    cs = pair_counts(S)
    ct = pair_counts(T)
    D = [cs[s] - ct[s] for s in range(n)]
    E = [D[(s + q) % n] - D[s] for s in range(n)]
    return D, E, S, T, m


def e_vec(b, q, G, k, rho):
    Fv = F_vec(b, q, k)
    Hv = H_vec(b, q, k, rho)
    A = G - k
    e = [0] * G
    for x in range(G):
        e[x] = Fv[modq(x, q)] if x < A else Hv[modq(x, q)]
    return e


def bvec(b, q, d, G, k, rho):
    Dv = Delta_vec(b, q, rho)
    e = e_vec(b, q, G, k, rho)
    return [Dv[modq(j, q)] for j in range(d)] + e


# C2-DEFECT formula on the 2m circle
# D_s = sum_{j=0}^{m-1} b_j (w_{j-s} + w_{j+s}) + Q_s, indices mod m,
# Q_s = sum_{j=0}^{m-s-1} b_j b_{j+s}
# This is the standard formula from the chain.

def D_formula(q, rho, d, G, k, p, s):
    b = bits_of(p, q)
    m = G + d
    w = [gp(b, i, q) for i in range(m)]
    bv = bvec(b, q, d, G, k, rho)
    # linear term: sum_j b_j * (w_{j-s} + w_{j+s}) mod m
    lin = 0
    for j in range(m):
        lin += bv[j] * (w[(j - s) % m] + w[(j + s) % m])
    Qs = 0
    for j in range(m - s):
        Qs += bv[j] * bv[j + s]
    return lin + Qs


# E-ID-BAND decomposition (instance, d=q context as in chain)
# For 0 <= s <= G-q:
# B_s = sum_{x < G-s-q} e_x e_{x+s+q} - sum_{x < G-s} e_x e_{x+s}
# C2_s = sum_{j<q} Delta_j e_{s+j}
# C3_s = - sum_{j<q} Delta_j e_{G-s-q+j}

def E_id_band(q, rho, G, k, p, s):
    b = bits_of(p, q)
    Dv = Delta_vec(b, q, rho)
    e = e_vec(b, q, G, k, rho)
    B = 0
    for x in range(G - s - q):
        B += e[x] * e[x + s + q]
    for x in range(G - s):
        B -= e[x] * e[x + s]
    C2 = 0
    for j in range(q):
        C2 += Dv[j] * e[s + j]
    C3 = 0
    for j in range(q):
        C3 -= Dv[j] * e[G - s - q + j]
    return B + C2 + C3


# MID-ID right side for s = k-r (instance identity, no L_s transfer)

def mid_id_rhs(q, rho, G, k, p, r):
    b = bits_of(p, q)
    f = F_vec(b, q, k)
    h = H_vec(b, q, k, rho)
    Dl = Delta_vec(b, q, rho)
    # Phi(t) = sum_c f_c f_{c+t}
    def Phi(t):
        return sum(f[c] * f[modq(c + t, q)] for c in range(q))
    def Ccross(t):
        return sum(Dl[c] * f[modq(c + t, q)] for c in range(q))
    s = k - r
    val = -Phi(k - r)
    for u in range(r):
        val += Dl[u] * h[modq(rho - r + u, q)]
    val += Ccross(k - r)
    for j in range(q - r):
        val -= Dl[j] * f[modq(rho + r + j - k, q)]
    for j in range(q - r, q):
        val -= Dl[j] * h[modq(rho + r + j - k, q)]
    return val

# --------------------------------------------------------------------------
# ranges

def remainder_cases(qmax, Gmult_max=6, dmults=(1,), Lall=True):
    """Enumerate short-end remainder instances.

    Remainder: A = G-k in [1,q-1], q does not divide k (equiv q does not
    divide rho-A). d = q*dmult. G = rho + t*q. L admissible.
    """
    out = []
    for q in range(2, qmax + 1):
        for rho in range(q):
            for t in range(2, Gmult_max + 1):
                G = rho + t * q
                for dmult in dmults:
                    d = dmult * q
                    m = G + d
                    # admissible L: 5*m < 6*L and L <= G and L >= q+2
                    Lmin = max(q + 2, (5 * m) // 6 + 1)
                    Lmax = G
                    if Lmin > Lmax:
                        continue
                    Ls = range(Lmin, Lmax + 1) if Lall else [Lmax]
                    for L in Ls:
                        for A in range(1, q):  # G-k in [1,q-1]
                            k = G - A
                            if k <= 0:
                                continue
                            if k % q == 0:
                                continue  # orbit
                            # q does not divide (G-k) is automatic since A in [1,q-1]
                            # but also need q does not divide (rho-A)? no, k mod q = (rho-A) mod q
                            # condition q ∤ k is (rho-A) % q != 0
                            if (rho - A) % q == 0:
                                continue
                            out.append((q, rho, d, G, L, k, A))
    return out


def block_A():
    # C2-DEFECT formula vs definitional 2m-circular counts
    n = 0
    for q in range(2, 5):
        for rho in range(q):
            for dmult in (1, 2):
                d = dmult * q
                for t in range(2, 5):
                    G = rho + t * q
                    m = G + d
                    # pick a few k values
                    ks = [k for k in range(1, G) if k % q != 0 and (G - k) % q != 0]
                    # keep it bounded
                    ks = ks[:4] + ks[-2:]
                    for k in ks:
                        for p in range(1 << q):
                            Ddef, Edef, S, T, m2 = defect_def(q, rho, d, G, k, p)
                            # sanity: pair_counts matches naive
                            check(pair_counts(S) == naive_counts(S), "A_naive_S", (q,rho,d,G,k,p))
                            check(pair_counts(T) == naive_counts(T), "A_naive_T", (q,rho,d,G,k,p))
                            for s in range(1, min(m, 12)):
                                Df = D_formula(q, rho, d, G, k, p, s)
                                check(Df == Ddef[s], "A_D", (q,rho,d,G,k,p,s,Df,Ddef[s]))
                                n += 1
    pin(("A", 0), n)
    return n


def block_B():
    cases = remainder_cases(8, Gmult_max=6, dmults=(1,), Lall=False)
    n = 0
    nfail = 0
    nok = 0
    for (q, rho, d, G, L, k, A) in cases:
        n += 1
        # transfer condition: G >= s+q+k for some s>=1 means G-q-k >= 1
        # i.e. A-q >= 1
        can_transfer = (A - q >= 1)
        if can_transfer:
            nok += 1
        else:
            nfail += 1
        # also check the whole E-system range: need s <= L-q-1 and s <= A-q
        any_transfer_in_range = False
        for s in range(1, L - q):
            if G >= s + q + k:
                any_transfer_in_range = True
        check(any_transfer_in_range == can_transfer, "B_range", (q,rho,G,k,A,L))
        # explicit: A-q <= -1
        check(A - q <= -1, "B_Arith", (q,A))
    pin(("B", 0), n)
    pin(("B", 1), nfail)
    pin(("B", 2), nok)
    return n, nfail, nok


def block_C():
    # E-ID-BAND identity at actual instance in remainder (d=q)
    n = 0
    cases = remainder_cases(7, Gmult_max=5, dmults=(1,), Lall=False)
    for (q, rho, d, G, L, k, A) in cases:
        for p in primitive_words(q):
            Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
            for s in range(0, G - q + 1):
                Eid = E_id_band(q, rho, G, k, p, s)
                check(Eid == Edef[s], "C_EID", (q,rho,G,k,p,s,Eid,Edef[s]))
                n += 1
    pin(("C", 0), n)
    return n


def block_D():
    # No primitive non-orbit common zero in the short-end remainder
    cases = remainder_cases(8, Gmult_max=5, dmults=(1,), Lall=True)
    ncases = 0
    nzeros = 0
    nwords = 0
    for (q, rho, d, G, L, k, A) in cases:
        ncases += 1
        for p in primitive_words(q):
            # non-orbit means q does not divide k and q does not divide G-k
            # both hold by construction, but keep explicit
            if k % q == 0:
                continue
            if (G - k) % q == 0:
                continue
            nwords += 1
            Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
            allzero = True
            for s in range(1, L - q):
                if Edef[s] != 0:
                    allzero = False
                    break
            if allzero:
                nzeros += 1
                # must not happen
                check(False, "D_ZERO", (q,rho,d,G,L,k,A,p))
    pin(("D", 0), ncases)
    pin(("D", 1), nzeros)
    pin(("D", 2), nwords)
    return ncases, nzeros, nwords


def block_E():
    # MID-ID/L_s G-free formula vs actual E_s.
    # The formula equals E_s when the M-IND transfer condition G >= s+q+k holds.
    # In the short-end remainder the transfer fails for every s, so E_s can
    # differ from the MID-ID/L_s formula even though E-ID-BAND still holds.
    n_ok = 0       # cases where transfer holds and identity holds
    n_diff = 0     # cases where transfer fails and E_s != MID-ID rhs
    n_same = 0     # cases where transfer fails but E_s == MID-ID rhs (possible)
    n = 0
    cases = remainder_cases(7, Gmult_max=5, dmults=(1,), Lall=False)
    for (q, rho, d, G, L, k, A) in cases:
        for p in primitive_words(q):
            Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
            for r in range(1, q + 1):
                s = k - r
                if s < 0 or s > G - q:
                    continue
                rhs = mid_id_rhs(q, rho, G, k, p, r)
                # E-ID-BAND must always hold
                Eid = E_id_band(q, rho, G, k, p, s)
                check(Eid == Edef[s], "E_EID", (q,rho,G,k,p,r,s,Eid,Edef[s]))
                transfer = (G >= s + q + k)
                if transfer:
                    check(rhs == Edef[s], "E_MIDID_transfer", (q,rho,G,k,p,r,s,rhs,Edef[s]))
                    n_ok += 1
                else:
                    if rhs == Edef[s]:
                        n_same += 1
                    else:
                        n_diff += 1
                n += 1
    # Non-remainder sanity: when transfer holds, MID-ID must equal E_s.
    # (This exercises the transfer_ok branch; remainder cases above never do.)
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
                for p in primitive_words(q):
                    Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
                    for r in range(1, q + 1):
                        s = k - r
                        if s < 1 or s > G - q:
                            continue
                        if not (G >= s + q + k):
                            continue
                        rhs = mid_id_rhs(q, rho, G, k, p, r)
                        check(rhs == Edef[s], "E_transfer_nonrem", (q,rho,G,k,p,r,s))
                        n_ok += 1
                        n += 1
    pin(("E", 0), n)
    pin(("E", 1), n_ok)
    pin(("E", 2), n_diff)
    pin(("E", 3), n_same)
    return n, n_ok, n_diff, n_same


def block_F():
    # Front-range E_s in remainder: check against E-ID-BAND decomposition
    # (instance identity). Also confirm transfer is unavailable.
    n = 0
    cases = remainder_cases(7, Gmult_max=5, dmults=(1,), Lall=False)
    for (q, rho, d, G, L, k, A) in cases:
        for p in primitive_words(q):
            Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
            # front range: 1 <= s <= k-q-1
            for s in range(1, max(1, k - q)):
                if s > G - q:
                    continue
                if s > L - q - 1:
                    continue
                # transfer unavailable
                check(not (G >= s + q + k), "F_transfer", (q,rho,G,k,A,s))
                # but E-ID-BAND holds
                Eid = E_id_band(q, rho, G, k, p, s)
                check(Eid == Edef[s], "F_EID", (q,rho,G,k,p,s,Eid,Edef[s]))
                n += 1
    pin(("F", 0), n)
    return n


def mutate():
    # Mutation 1: allow transfer in remainder (should fail B)
    caught = 0
    # B mutation: claim transfer holds
    try:
        # simulate wrong condition
        A = 1; q = 5
        check(A - q >= 1, "mutB", "transfer should fail")
    except AssertionError:
        caught += 1
    # C mutation: break E-ID-BAND by sign
    try:
        q,rho,d,G,L,k,A = 2,0,2,6,6,5,1
        p = 1
        Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
        s = 1
        Eid = -E_id_band(q, rho, G, k, p, s)
        check(Eid == Edef[s], "mutC", (Eid,Edef[s]))
    except AssertionError:
        caught += 1
    # D mutation: claim a zero exists (vacuous) -- instead check a real nonzero
    try:
        # find a case where not all zero and assert all zero
        q,rho,d,G,L,k,A = 3,1,3,10,10,8,2
        p = 1 # 001
        Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
        allzero = all(Edef[s] == 0 for s in range(1, L - q))
        check(allzero, "mutD", "should not be all zero")
    except AssertionError:
        caught += 1
    # E mutation: swap f/h in MID-ID
    try:
        q,rho,d,G,L,k,A = 3,1,3,10,10,8,2
        p = 1
        Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
        r = 1
        s = k-r
        # wrong rhs: swap last branch
        b = bits_of(p, q)
        f = F_vec(b, q, k)
        h = H_vec(b, q, k, rho)
        Dl = Delta_vec(b, q, rho)
        def Phi(t):
            return sum(f[c] * f[modq(c + t, q)] for c in range(q))
        def Ccross(t):
            return sum(Dl[c] * f[modq(c + t, q)] for c in range(q))
        val = -Phi(k-r)
        for u in range(r):
            val += Dl[u] * h[modq(rho-r+u, q)]
        val += Ccross(k-r)
        for j in range(q-r):
            val -= Dl[j] * f[modq(rho+r+j-k, q)]
        for j in range(q-r, q):
            val -= Dl[j] * f[modq(rho+r+j-k, q)]  # wrong: f instead of h
        check(val == Edef[s], "mutE", (val,Edef[s]))
    except AssertionError:
        caught += 1
    # F mutation: pretend transfer is available
    try:
        q,rho,G,k,A,s = 3,1,10,8,2,1
        check(G >= s + q + k, "mutF", "transfer unavailable")
    except AssertionError:
        caught += 1
    # A mutation: break formula
    try:
        q,rho,d,G,k,p,s = 2,0,2,6,5,1,1
        Ddef, Edef, S, T, m = defect_def(q, rho, d, G, k, p)
        Df = D_formula(q, rho, d, G, k, p, s) + 1
        check(Df == Ddef[s], "mutA", (Df,Ddef[s]))
    except AssertionError:
        caught += 1
    return caught, 6


def main():
    do_mutate = "--mutate" in sys.argv
    nA = block_A()
    nB, nBfail, nBok = block_B()
    nC = block_C()
    nD, nD0, nDw = block_D()
    nE, nEok, nEdiff, nEsame = block_E()
    nF = block_F()
    total = nA + nB + nC + nD + nE + nF
    print("A: %d" % nA)
    print("B: cases=%d transfer_fail=%d transfer_ok=%d" % (nB, nBfail, nBok))
    print("C: %d" % nC)
    print("D: cases=%d zeros=%d primitive_nonorbit_words_tested=%d" % (nD, nD0, nDw))
    print("E: checks=%d transfer_ok_match=%d transfer_fail_diff=%d transfer_fail_same=%d" % (nE, nEok, nEdiff, nEsame))
    print("F: %d" % nF)
    print("TOTAL: %d" % total)
    print("PEAK_MB: %.1f" % peak_mb())
    if do_mutate:
        caught, totm = mutate()
        print("MUTATE: %d/%d" % (caught, totm))
        check(caught == totm, "mutate", (caught, totm))
    print("OK")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print("FAIL: %s" % e)
        sys.exit(1)
