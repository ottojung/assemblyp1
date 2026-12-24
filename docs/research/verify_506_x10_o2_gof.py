#!/usr/bin/env python3
"""
Exact finite checks for x10-o2-gof-506.md (O2 A-line GOF boundary).

Standard library only. Exact Fraction/integer arithmetic; no floating point
in any assertion. No randomness. Pinned check count. Runs under 20 minutes
and under 1.5 GB.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
import resource
import sys
import time

F = Fraction
EPS = F(1, 20)
# K(a,a)=19/20, K(a,b)=1/60
KMAT = {
    a: {b: (F(19, 20) if a == b else F(1, 60)) for b in "ACGT"}
    for a in "ACGT"
}

CHECKS = 0


def ok(name: str, cond: bool) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"FAILED: {name}")


def q_word(g: str, L: int):
    h = len(g)
    dist = {}
    for y in product("ACGT", repeat=L):
        prob = F(0)
        for x in range(h):
            p = F(1)
            for i in range(L):
                p *= KMAT[g[(x + i) % h]][y[i]]
            prob += p
        prob /= h
        dist[y] = prob
    return dist


def nc_marginal(q, L):
    m = {}
    for y, p in q.items():
        key = (y.count("A"), y.count("C"))
        m[key] = m.get(key, F(0)) + p
    return m


def tv_marg(m1, m2):
    keys = set(m1) | set(m2)
    return sum(abs(m1.get(k, F(0)) - m2.get(k, F(0))) for k in keys) / 2


def chi2_marg(p, q):
    # chi2(p || q)
    s = F(0)
    for k in set(p) | set(q):
        pk = p.get(k, F(0))
        qk = q.get(k, F(0))
        if pk == 0:
            continue
        if qk == 0:
            return None
        s += (pk - qk) * (pk - qk) / qk
    return s


def is_primitive(s: str) -> bool:
    n = len(s)
    for p in range(1, n):
        if n % p == 0 and s[:p] * (n // p) == s:
            return False
    return True


def main() -> None:
    t0 = time.time()

    # Block A: K matrix and 1-mer mean identity E_S[n_a] = L (K f_S)_a
    # K = (14/15)I + (1/60)J
    for a in "ACGT":
        for b in "ACGT":
            want = F(1, 60) + (F(14, 15) if a == b else F(0))
            ok(f"K matrix {a}{b}", KMAT[a][b] == want)
    # invertibility witness: K*15/14 on sum-zero direction etc; just check det-like via eigenvalues
    # eigenvalues 1 and 14/15
    ok("K row sum", sum(KMAT["A"][b] for b in "ACGT") == F(1))

    # mean identity
    for g in ["AAC", "AAAC", "AACAAC", "ACGTACGT", "AAAGTCAA"]:
        h = len(g)
        # f_S
        fS = {a: F(g.count(a), h) for a in "ACGT"}
        for L in [2, 3, 4]:
            if L > h:
                continue
            q = q_word(g, L)
            for a in "ACGT":
                # E[n_a]
                Ea = F(0)
                for y, p in q.items():
                    Ea += p * y.count(a)
                Kf_a = sum(KMAT[a][b] * fS[b] for b in "ACGT")
                ok(f"mean identity g={g} L={L} a={a}", Ea == L * Kf_a)

    # Block B: G/T exchange invariance for A,C-only genomes
    # For S over {A,C}, K(S_i,G)=K(S_i,T) so q_S is invariant under swapping G<->T.
    # The A-line q_h is count-only in (nA,nC) (Theorem 3.2 of qeval); a general
    # A,C-only genome is G/T-invariant but not necessarily count-only.
    for g in ["AAC", "AAAC", "AAAACC", "AACAAC", "AAAAAACC"]:
        h = len(g)
        ok(f"AConly {g}", all(c in "AC" for c in g))
        for L in [2, 3, 4]:
            if L > h:
                continue
            q = q_word(g, L)
            for y, p in q.items():
                y2 = tuple('G' if c == 'T' else ('T' if c == 'G' else c) for c in y)
                ok(f"GTswap g={g} L={L} y={''.join(y)}", q[y2] == p)
            # A-line is count-only
            if g == "A" * (h - 1) + "C":
                groups = {}
                for y, p in q.items():
                    key = (y.count("A"), y.count("C"))
                    groups.setdefault(key, set()).add(p)
                for key, vals in groups.items():
                    ok(f"Aline count-only g={g} L={L} key={key}", len(vals) == 1)

    # Block C: 1-mer mean mismatch => cannot match any A-line q_h mean
    # If f_S != f_h for all h (in particular has G or T, or wrong ratio) then Kf_S != Kf_h
    # Check for audited-pair-like compositions
    # audited pair S_L has 3*v + A,A,C,C,G,T so 1-mer counts include G,T from v and GT.
    # Construct small analogue.
    S = "AC" * 3 + "GT" + "CA"  # length 9, mixed
    hS = len(S)
    fS = {a: F(S.count(a), hS) for a in "ACGT"}
    ok("S has G", fS["G"] > 0)
    ok("S has T", fS["T"] > 0)
    # no A-line f_h matches
    for h in range(2, 20):
        fh = {"A": F(h - 1, h), "C": F(1, h), "G": F(0), "T": F(0)}
        ok(f"1mer mismatch S h={h}", fS != fh)
        # means differ
        diff = any(sum(KMAT[a][b] * fS[b] for b in "ACGT") != sum(KMAT[a][b] * fh[b] for b in "ACGT") for a in "ACGT")
        ok(f"mean mismatch S h={h}", diff)

    # Block D: m-fold family A^{mh-m}C^m - primitive, A,C-only, same 1-mer composition as q_h,
    # but (nA,nC) distribution differs (hence q differs). Also periodic repetition gives same q.
    sep_count = 0
    for L in [2, 3, 4]:
        for h in range(L + 1, 8):
            g_h = "A" * (h - 1) + "C"
            qh = q_word(g_h, L)
            mh = nc_marginal(qh, L)
            for m in [2, 3]:
                g_m = "A" * (m * h - m) + "C" * m
                ok(f"mfold length L={L} h={h} m={m}", len(g_m) == m * h)
                ok(f"mfold m C's L={L} h={h} m={m}", g_m.count("C") == m)
                ok(f"mfold AConly L={L} h={h} m={m}", set(g_m) <= set("AC"))
                # 1-mer composition same as g_h
                fg = {a: F(g_m.count(a), len(g_m)) for a in "ACGT"}
                fh = {a: F(g_h.count(a), len(g_h)) for a in "ACGT"}
                ok(f"mfold 1mer same L={L} h={h} m={m}", fg == fh)
                # means same
                for a in "ACGT":
                    ok(f"mfold mean same L={L} h={h} m={m} a={a}",
                       sum(KMAT[a][b] * fg[b] for b in "ACGT") == sum(KMAT[a][b] * fh[b] for b in "ACGT"))
                if is_primitive(g_m):
                    qm = q_word(g_m, L)
                    mm = nc_marginal(qm, L)
                    # (nA,nC) distribution differs
                    tv = tv_marg(mh, mm)
                    ok(f"mfold tv>0 L={L} h={h} m={m}", tv > 0)
                    # full q differs
                    ok(f"mfold q differs L={L} h={h} m={m}", qh != qm)
                    # for A,C-only, q differs iff (nA,nC) marginal differs
                    ok(f"mfold equiv L={L} h={h} m={m}", (qh != qm) == (mh != mm))
                    sep_count += 1
                # periodic repetition is imprimitive and has same q
                g_rep = g_h * m
                ok(f"rep imprimitive L={L} h={h} m={m}", not is_primitive(g_rep))
                qrep = q_word(g_rep, L)
                ok(f"rep same q L={L} h={h} m={m}", qrep == qh)
                ok(f"rep same marg L={L} h={h} m={m}", nc_marginal(qrep, L) == mh)
    ok("sep count >= 10", sep_count >= 10)

    # Block E: audited pair S,T have same 1-mer composition as each other but different from any A-line
    # Use small analogue with the same structure: v AC v GT v CA
    v = "ACGTAC"  # length 6
    S1 = v + "AC" + v + "GT" + v + "CA"
    T1 = v + "GT" + v + "AC" + v + "CA"
    ok("pair same length", len(S1) == len(T1))
    ok("pair same 1mer", sorted(S1) == sorted(T1))
    fS1 = {a: F(S1.count(a), len(S1)) for a in "ACGT"}
    for h in range(2, 40):
        fh = {"A": F(h - 1, h), "C": F(1, h), "G": F(0), "T": F(0)}
        ok(f"pair not Aline h={h}", fS1 != fh)
    # and they are not A,C-only
    ok("pair has G", "G" in S1)
    ok("pair has T", "T" in S1)

    # Block F: 1-mer mean only interface no-go witness
    # Two different A,C-only compositions with same 1-mer means? No: means determine f_S.
    # But means determine only f_S, not S. So distinct A,C-only S with same f_S exist (m-fold).
    # The 1-mer mean interface cannot distinguish them.
    g_h = "AAAC"  # h=4
    g_m = "AAAAAACC"  # m=2, h=4
    f1 = {a: F(g_h.count(a), len(g_h)) for a in "ACGT"}
    f2 = {a: F(g_m.count(a), len(g_m)) for a in "ACGT"}
    ok("same 1mer comp", f1 == f2)
    # means same
    for a in "ACGT":
        ok(f"same means a={a}", sum(KMAT[a][b]*f1[b] for b in "ACGT") == sum(KMAT[a][b]*f2[b] for b in "ACGT"))
    # but different words / different (nA,nC) laws
    q1 = q_word(g_h, 2); q2 = q_word(g_m, 2)
    ok("different nc law", nc_marginal(q1,2) != nc_marginal(q2,2))

    # Block G: O(nL) computability sanity - histogram is O(L^2) support
    L = 20
    support = [(a,c) for a in range(L+1) for c in range(L+1-a)]
    ok("support size", len(support) == (L+1)*(L+2)//2)
    # model marginal formula
    # H_{q_h}(a,c) = H_P(a,c) * (1 + (56*c - (56/57)*a)/h)
    h = 25
    # compute H_P
    from math import comb
    def H_P(a,c,L):
        # multinomial prob under P for (nA,nC,nG+nT)
        nO = L-a-c
        return F(comb(L,a) * comb(L-a,c), 1) * (F(19,20)**a) * (F(1,60)**c) * (F(2,60)**nO)
    # check sums to 1
    total = sum(H_P(a,c,L)*(F(1) + (F(56)*c - F(56,57)*a)/h) for a,c in support)
    ok("model marginal sums to 1", total == F(1))
    # check matches brute force for small
    Ls=4; hs=6
    ghs = "A"*(hs-1)+"C"
    qhs = q_word(ghs,Ls)
    mhs = nc_marginal(qhs,Ls)
    support_s = [(a,c) for a in range(Ls+1) for c in range(Ls+1-a)]
    for a,c in support_s:
        model = H_P(a,c,Ls)*(F(1) + (F(56)*c - F(56,57)*a)/hs)
        ok(f"model marginal L={Ls} h={hs} a={a} c={c}", mhs.get((a,c),F(0)) == model)

    # Block H: semantic mutation checks
    # wrong coefficient breaks model marginal
    bad = H_P(1,1,4)*(F(1) + (F(55)*1 - F(56,57)*1)/6)  # 55 instead of 56
    ok("mutation wrong coeff", bad != mhs.get((1,1),F(0)))
    # wrong h breaks
    bad2 = H_P(1,1,4)*(F(1) + (F(56)*1 - F(56,57)*1)/7)
    ok("mutation wrong h", bad2 != mhs.get((1,1),F(0)))

    elapsed = time.time() - t0
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"verify_506_x10_o2_gof.py: OK")
    print(f"checks={CHECKS}")
    print(f"elapsed_s={elapsed:.3f}")
    print(f"peak_rss_kb={peak}")
    # self-pin (do not increment CHECKS)
    expected = 1991
    assert CHECKS == expected, f"pinned total mismatch: {CHECKS} != {expected}"
    return CHECKS

if __name__ == "__main__":
    total = main()
    print(f"TOTAL={total}")
