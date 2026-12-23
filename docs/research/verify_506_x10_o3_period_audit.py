#!/usr/bin/env python3
"""Independent audit verifier for docs/research/x10-o3-period-506.md.

Written from scratch for the 2026-12-23 audit. No code shared with
verify_506_x10_o3_period.py. Standard library only, exact integers, no
randomness, no floating point.

It independently checks the concrete finite claims:
  A. Lemma E-ID-BAND definitional identity on the full cube.
  B. Theorem LIMIT-FORM closed form for s >= k (and sharpness at s=k-1).
  C. Lemma PERIOD L_{s+q}=L_s for s>=k (and non-periodicity at s=k-1).
  D. Theorem ID-CUT L_s = -cut_k at s=rho (mod q), including rho=0 slice.
  E. Exact S0(q,rho,t) table and S0 <= q+t-1.
  F. Containment of -cut_t in {L_1,...,L_{q+t-1}}.
  G. Range arithmetic for SHORT-CLOSE-ALL.
  H. TAIL-LOCUS: zero set of {L_s : s>=k} is exactly the shift-gcd locus.
  M. A few semantic mutations must be caught.
"""
from __future__ import annotations

import itertools
from math import gcd

class CheckError(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise CheckError(msg)

# --- basic combinatorics ---

def all_words(q):
    return [tuple(int(x) for x in bits) for bits in itertools.product((0, 1), repeat=q)]

def basis_pts(q):
    pts = [tuple([0] * q)]
    for i in range(q):
        v = [0] * q; v[i] = 1; pts.append(tuple(v))
    for i in range(q):
        for j in range(i + 1, q):
            v = [0] * q; v[i] = 1; v[j] = 1; pts.append(tuple(v))
    return pts

def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q

# --- definitional model (independent of packet verifier) ---

def p_of(p, i, q):
    return p[i % q]

def build_ST(q, G, k, p):
    # m = G+q, w = p^infty[:m], v = w[G:m], z = rot_k(w[:G])
    m = G + q
    w = [p_of(p, i, q) for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    S = w + v + z
    T = w + w
    return S, T

def n11(word, s):
    n = len(word)
    # pairs (i, i+s mod n) both 1
    return sum(1 for i in range(n) if word[i] == 1 and word[(i + s) % n] == 1)

def defect(q, G, k, p, s):
    S, T = build_ST(q, G, k, p)
    return n11(S, s) - n11(T, s)

def limit_G(q, rho, smax, k):
    G = rho % q
    if G == 0:
        G = 0
    # need G = rho mod q and G >= smax+q+k
    target = smax + q + k
    while G < target:
        G += q
    # ensure congruence
    if G % q != rho % q:
        # adjust
        G += (rho % q - G % q) % q
        while G < target:
            G += q
    return G

def L_def(q, rho, k, s, p):
    G = limit_G(q, rho, s + q, k)
    return defect(q, G, k, p, s + q) - defect(q, G, k, p, s)

# --- formula pieces ---

def Delta(p, rho, a):
    q = len(p)
    return p[(a + rho) % q] - p[a % q]

def Fsym(p, k, a):
    q = len(p)
    return p[(a + k) % q] - p[a % q]

def Rsum(p, k, s):
    q = len(p)
    return sum(Fsym(p, k, c) * Fsym(p, k, c + s) for c in range(q))

def L_formula(p, rho, k, s):
    q = len(p)
    return -Rsum(p, k, s) + sum(Delta(p, rho, j) * (Fsym(p, k, s + j) - Fsym(p, k, rho - s + j)) for j in range(q))

def cut(p, t):
    q = len(p)
    return sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))

# --- blocks ---

def block_A():
    # E-ID-BAND on full cube
    cases = 0
    checks = 0
    for q in range(2, 7):
        cube = all_words(q)
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = limit_G(q, rho, 4 * q, k)
                smax = G - q
                m = G + q
                for p in cube:
                    # build e
                    w = [p_of(p, i, q) for i in range(m)]
                    P = w[:G]
                    z = [P[(x + k) % G] for x in range(G)]
                    e = [z[x] - P[x] for x in range(G)]
                    # defects
                    D = [defect(q, G, k, p, s) for s in range(0, smax + q + 1)]
                    for s in range(0, smax + 1):
                        band = sum(e[x] * e[x + s + q] for x in range(G - s - q)) - sum(e[x] * e[x + s] for x in range(G - s))
                        boundary = sum(Delta(p, rho, j) * e[s + j] for j in range(q)) - sum(Delta(p, rho, a) * e[G - s - q + a] for a in range(q))
                        lhs = D[s + q] - D[s]
                        check(lhs == band + boundary,
                              f"E-ID-BAND fail q={q} rho={rho} k={k} s={s} p={p} lhs={lhs} rhs={band+boundary}")
                        checks += 1
                    cases += 1
    return {"A_cases": cases, "A_checks": checks}

def block_B():
    forms = 0
    coords = 0
    sharp = 0
    for q in range(2, 9):
        pts = basis_pts(q)
        for rho in range(q):
            for k in range(1, q):
                smax = 3 * q
                # precompute L rows
                # build G big enough for smax+q
                G = limit_G(q, rho, smax + q, k)
                for s in range(k, smax + 1):
                    for p in pts:
                        lhs = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        rhs = L_formula(p, rho, k, s)
                        check(lhs == rhs, f"LIMIT-FORM fail q={q} rho={rho} k={k} s={s} p={p} {lhs}!={rhs}")
                        coords += 1
                    forms += 1
                if k >= 2:
                    s = k - 1
                    ok = False
                    for p in pts:
                        l1 = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        l2 = defect(q, G, k, p, s + 2 * q) - defect(q, G, k, p, s + q)
                        if l1 != l2:
                            ok = True
                            break
                    if ok:
                        sharp += 1
    return {"B_forms": forms, "B_coords": coords, "B_sharp": sharp}

def block_C():
    forms = 0
    coords = 0
    nonperiod = 0
    for q in range(2, 9):
        pts = basis_pts(q)
        for rho in range(q):
            for k in range(1, q):
                smax = 4 * q
                G = limit_G(q, rho, smax + q, k)
                # compute L_s for needed s
                for s in range(k, smax - q + 1):
                    for p in pts:
                        l1 = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        l2 = defect(q, G, k, p, s + 2 * q) - defect(q, G, k, p, s + q)
                        check(l1 == l2, f"PERIOD fail q={q} rho={rho} k={k} s={s}")
                        coords += 1
                    forms += 1
                if k >= 2:
                    s = k - 1
                    ok = False
                    for p in pts:
                        l1 = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        l2 = defect(q, G, k, p, s + 2 * q) - defect(q, G, k, p, s + q)
                        if l1 != l2:
                            ok = True
                            break
                    if ok:
                        nonperiod += 1
    return {"C_forms": forms, "C_coords": coords, "C_nonperiod": nonperiod}

def block_D():
    cases = 0
    coords = 0
    general = 0
    rho0 = 0
    for q in range(2, 11):
        pts = basis_pts(q)
        for rho in range(q):
            for k in range(1, q):
                s = q + rho
                G = limit_G(q, rho, s + q, k)
                for p in pts:
                    lhs = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                    rhs = -cut(p, k)
                    check(lhs == rhs, f"ID-CUT fail q={q} rho={rho} k={k} s={s} p={p}")
                    coords += 1
                cases += 1
            if q <= 6:
                for k in range(1, 2 * q):
                    s = k + ((rho - k) % q)
                    G = limit_G(q, rho, s + q, k)
                    for p in pts:
                        lhs = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        rhs = -cut(p, k)
                        check(lhs == rhs, f"ID-CUT general fail q={q} rho={rho} k={k} s={s}")
                        general += 1
        if q <= 8:
            for k in range(1, q):
                for j in (q, 2 * q, 3 * q):
                    G = limit_G(q, 0, j + q, k)
                    for p in pts:
                        lhs = defect(q, G, k, p, j + q) - defect(q, G, k, p, j)
                        rhs = -cut(p, k)
                        check(lhs == rhs, f"ID-CUT-0 fail q={q} k={k} j={j}")
                        rho0 += 1
    return {"D_cases": cases, "D_coords": coords, "D_general": general, "D_rho0": rho0}

def block_E():
    # exact S0 table
    digest = 0
    maxima = {}
    count = 0
    for q in range(2, 9):
        cube = all_words(q)
        prim = [p for p in cube if minperiod(p) == q]
        mx = 0
        for rho in range(q):
            for t in range(1, q):
                cap = 6 * q
                G = limit_G(q, rho, cap + q, t)
                # compute L_s for all primitive p and s=1..cap
                # store per p
                rows = []
                for p in prim:
                    row = []
                    for s in range(1, cap + 1):
                        row.append(defect(q, G, t, p, s + q) - defect(q, G, t, p, s))
                    rows.append(row)
                S0 = None
                for S in range(1, cap + 1):
                    ok = True
                    for row in rows:
                        if all(row[s - 1] == 0 for s in range(1, S + 1)):
                            ok = False
                            break
                    if ok:
                        S0 = S
                        break
                check(S0 is not None, f"no S0 q={q} rho={rho} t={t}")
                check(S0 <= q + t - 1, f"S0 bound fail q={q} rho={rho} t={t} S0={S0}")
                mx = max(mx, S0)
                digest = (digest * 1000003 + S0) % (2 ** 61 - 1)
                count += 1
        maxima[q] = mx
    return {"E_count": count, "E_maxima": tuple(maxima[q] for q in range(2, 9)), "E_digest": digest}

def block_F():
    direct = 0
    by_period = 0
    for q in range(2, 10):
        pts = basis_pts(q)
        for rho in range(q):
            for t in range(1, q):
                smax = max(q + rho, q + t - 1)
                G = limit_G(q, rho, smax + q, t)
                if rho <= t - 1:
                    s = q + rho
                    check(s <= q + t - 1, "range")
                    for p in pts:
                        lhs = defect(q, G, t, p, s + q) - defect(q, G, t, p, s)
                        check(lhs == -cut(p, t), "containment direct")
                    direct += 1
                else:
                    for p in pts:
                        l_rho = defect(q, G, t, p, rho + q) - defect(q, G, t, p, rho)
                        l_qrho = defect(q, G, t, p, q + rho + q) - defect(q, G, t, p, q + rho)
                        check(l_rho == l_qrho, "period step")
                        check(l_qrho == -cut(p, t), "containment by period")
                    by_period += 1
    return {"F_direct": direct, "F_period": by_period}

def block_G():
    checks = 0
    for q in range(2, 201):
        G = 5 * q + 1
        m = G + q
        Lmin = (5 * m) // 6 + 1
        check(5 * m < 6 * Lmin, "admissible")
        check(Lmin <= G, "L<=G")
        for t in range(1, q):
            for S0 in (q + t - 1, 2 * q - 1):
                check(S0 <= Lmin - q - 1, "S0<=L-q-1")
                check(G >= S0 + q + t, "G>=S0+q+t")
                checks += 2
    return {"G_checks": checks}

def block_H():
    # TAIL-LOCUS: zero set of {L_s : s>=k} is exactly shift-gcd locus
    short = 0
    tail = 0
    zero_checks = 0
    for q in range(2, 9):
        cube = all_words(q)
        for k in range(1, 2 * q):
            g = gcd(q, k)
            locus = [p for p in cube if all(p[i] == p[(i + g) % q] for i in range(q))]
            check(len(locus) == 2 ** g, "locus size")
            smax = k + q - 1
            for rho in range(q):
                G = limit_G(q, rho, smax + q, k)
                # check locus points are zeros for tail and (empirically) prefix
                for p in locus:
                    for s in range(1, k):
                        val = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        check(val == 0, f"locus not zero on prefix q={q} k={k} rho={rho} s={s}")
                        short += 1
                    for s in range(k, smax + 1):
                        val = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        check(val == 0, f"locus not zero on tail q={q} k={k} rho={rho} s={s}")
                        tail += 1
                # check reverse inclusion on tail: any common zero of tail is in locus
                for p in cube:
                    is_tail_zero = True
                    for s in range(k, smax + 1):
                        val = defect(q, G, k, p, s + q) - defect(q, G, k, p, s)
                        if val != 0:
                            is_tail_zero = False
                            break
                    if is_tail_zero:
                        check(p in locus, f"tail zero outside locus q={q} k={k} rho={rho} p={p}")
                    zero_checks += 1
    return {"H_short": short, "H_tail": tail, "H_zero_checks": zero_checks}

def mutations():
    caught = 0
    total = 0
    # M1: period q-1 instead of q
    total += 1
    q,rho,k,s = 5,2,3,7
    G = limit_G(q,rho,s+q+1,k)
    p = (1,0,1,0,0)
    l1 = defect(q,G,k,p,s+q)-defect(q,G,k,p,s)
    l2 = defect(q,G,k,p,s+q-1)-defect(q,G,k,p,s-1)
    try:
        check(l1 == l2, "mut")
    except CheckError:
        caught += 1
    # M2: ID-CUT against -cut_{t+1}
    total += 1
    q,rho,t = 4,0,1
    s = q+rho
    G = limit_G(q,rho,s+q,t)
    p = (1,1,0,0)
    lhs = defect(q,G,t,p,s+q)-defect(q,G,t,p,s)
    try:
        check(lhs == -cut(p, t+1), "mut")
    except CheckError:
        caught += 1
    # M3: use R(s+1) in LIMIT-FORM
    total += 1
    q,rho,k,s = 5,2,2,5
    G = limit_G(q,rho,s+q,k)
    p = (1,0,1,0,0)
    lhs = defect(q,G,k,p,s+q)-defect(q,G,k,p,s)
    bad = -Rsum(p,k,s+1) + sum(Delta(p,rho,j)*(Fsym(p,k,s+j)-Fsym(p,k,rho-s+j)) for j in range(q))
    try:
        check(lhs == bad, "mut")
    except CheckError:
        caught += 1
    # M4: drop primitivity in S0
    total += 1
    # constant word is a common zero
    q,rho,t = 4,1,1
    cap = 6*q
    G = limit_G(q,rho,cap+q,t)
    p0 = (0,0,0,0)
    ok = all((defect(q,G,t,p0,s+q)-defect(q,G,t,p0,s)) == 0 for s in range(1,cap+1))
    try:
        check(not ok, "mut")  # if we didn't drop primitivity this would be bad
    except CheckError:
        caught += 1
    # M5: wrong bound S0 <= t
    total += 1
    # known counterexample in table: q=5 gives max 5 > t in some cases
    # use q=5,rho=?,t=1 -> max over rho is 2
    q,t = 5,1
    bad_bound = True
    for rho in range(q):
        cap = 6*q
        G = limit_G(q,rho,cap+q,t)
        cube = all_words(q)
        prim = [p for p in cube if minperiod(p)==q]
        rows = [[defect(q,G,t,p,s+q)-defect(q,G,t,p,s) for s in range(1,cap+1)] for p in prim]
        S0 = None
        for S in range(1,cap+1):
            if all(any(row[s-1]!=0 for s in range(1,S+1)) for row in rows):
                S0=S; break
        if S0 is not None and S0 > t:
            bad_bound = False
    try:
        check(bad_bound, "mut")
    except CheckError:
        caught += 1
    return {"M_caught": caught, "M_total": total}

# Pins for this audit verifier's chosen ranges (B/C at q<=8, others match packet).
PINS = {
    "A_cases": 6896,
    "A_checks": 216952,
    "B_forms": 2898,
    "B_coords": 82782,
    "B_sharp": 112,
    "C_forms": 2898,
    "C_coords": 82782,
    "C_nonperiod": 112,
    "D_cases": 330,
    "D_coords": 12804,
    "D_general": 2609,
    "D_rho0": 1974,
    "E_count": 168,
    "E_maxima": (1, 2, 3, 5, 5, 9, 9),
    "E_digest": 1036796964742550547,
    "F_direct": 120,
    "F_period": 120,
    "G_checks": 79600,
    "H_short": 28880,
    "H_tail": 33560,
    "H_zero_checks": 48624,
    "M_caught": 5,
    "M_total": 5,
}

def main():
    out = {}
    for name, fn in [("A", block_A), ("B", block_B), ("C", block_C), ("D", block_D),
                     ("E", block_E), ("F", block_F), ("G", block_G), ("H", block_H)]:
        r = fn()
        out.update(r)
        print(f"{name} {r}", flush=True)
    m = mutations()
    out.update(m)
    print(f"M {m}", flush=True)
    # check pins
    for k, v in PINS.items():
        check(out.get(k) == v, f"PIN mismatch {k}: got {out.get(k)} expected {v}")
    print("OK verify_506_x10_o3_period_audit.py")
    return 0

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except CheckError as e:
        print(f"FAIL: {e}")
        raise SystemExit(1)
