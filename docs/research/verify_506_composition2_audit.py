#!/usr/bin/env python3
"""Finite checks for docs/research/composition2-audit-506.md (#506).

Independent re-implementation (stdlib only, exact integer/Fraction
arithmetic). It imports neither the audited verifier
(verify_506_composition2.py) nor any branch verifier. The KL bracket in
block C uses a corrected rigorous ln2 bracket: ln(2) = 2*atanh(1/3) with
a geometric tail bound (the alternating-harmonic bracket in the audited
script is reversed; see the audit note Sec. 7).

Checks finite/exact claims only; no analytical proof is checked here.
"""

from __future__ import annotations

from fractions import Fraction as Fr
from itertools import product
from math import gcd, isqrt

CHECKS = 0


def ok(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise AssertionError(msg)
    CHECKS += 1


# ------------------------------------------------------------------ ln tools

def ln2_bracket(m: int = 40) -> tuple[Fr, Fr]:
    """Rigorous bracket for ln 2 via 2*atanh(1/3), geometric tail."""
    z = Fr(1, 3)
    s = sum(z ** (2 * j + 1) / Fr(2 * j + 1) for j in range(m))
    tail = z ** (2 * m + 1) / (Fr(2 * m + 1) * (1 - z * z))
    return 2 * s, 2 * (s + tail)


LN2_LO, LN2_HI = ln2_bracket()


def ln_bracket(x: Fr) -> tuple[Fr, Fr]:
    if x <= 0:
        raise ValueError("log of nonpositive")
    if x == 1:
        return Fr(0), Fr(0)
    if x < 1:
        lo, hi = ln_bracket(1 / x)
        return -hi, -lo
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / Fr(2) ** e
    while y >= 2:
        y /= 2
        e += 1
    while y < 1:
        y *= 2
        e -= 1
    z = (y - 1) / (y + 1)
    m = 40
    s = sum(z ** (2 * j + 1) / Fr(2 * j + 1) for j in range(m))
    tail = z ** (2 * m + 1) / (Fr(2 * m + 1) * (1 - z * z))
    ly_lo, ly_hi = 2 * s, 2 * (s + tail)
    if e >= 0:
        return ly_lo + e * LN2_LO, ly_hi + e * LN2_HI
    return ly_lo + e * LN2_HI, ly_hi + e * LN2_LO


def kl_bracket(p: list[Fr], q: list[Fr]) -> tuple[Fr, Fr]:
    lo = hi = Fr(0)
    for pi, qi in zip(p, q):
        if pi == 0:
            continue
        a, b = ln_bracket(pi / qi)
        lo += pi * a
        hi += pi * b
    return lo, hi


# -------------------------------------------------------------- thresholds

def dense_K(L: int) -> int:
    need = -((-L * L * 3307 ** L) // 3136 ** L)
    k = isqrt(need)
    return k + 1 if k * k < need else k


def ceil4(x: int) -> int:
    q = isqrt(isqrt(x))
    while q ** 4 < x:
        q += 1
    while q > 0 and (q - 1) ** 4 >= x:
        q -= 1
    return q


def dense_K4(L: int) -> int:
    return max(64 * dense_K(L), ceil4(4 ** L * dense_K(L) * L))


def in_regime(L: int, h: int) -> str:
    K, K4 = dense_K(L), dense_K4(L)
    if h == L:
        return "R0"
    if 5 * h < 6 * L:
        return "R1"
    if h < K:
        return "R2"
    if h < K4:
        return "R3"
    return "R4"


# ------------------------------------------------------------------- blocks

def check_a_thresholds() -> None:
    print("[A] thresholds, partition, de Bruijn length vs K4")
    for L in range(2, 301):
        K, K4 = dense_K(L), dense_K4(L)
        ok(K * K * 3136 ** L >= L * L * 3307 ** L, f"A K feasible L={L}")
        ok((K - 1) ** 2 * 3136 ** L < L * L * 3307 ** L, f"A K minimal L={L}")
        ok(K > L and 5 * K >= 6 * L, f"A ordering L={L}")
        ok(K4 >= 64 * K > K and K4 ** 4 >= 4 ** L * K * L, f"A K4 L={L}")
        probes = [L, L + 1, K - 1, K, K + 1, K4 - 1, K4, K4 + 1,
                  (6 * L) // 5, (6 * L + 4) // 5]
        for h in probes:
            if h < L:
                continue
            hits = [r for r, c in (
                ("R0", h == L),
                ("R1", L < h and 5 * h < 6 * L),
                ("R2", 5 * h >= 6 * L and h < K),
                ("R3", K <= h < K4),
                ("R4", h >= K4),
            ) if c]
            ok(len(hits) == 1 and hits[0] == in_regime(L, h),
               f"A partition L={L} h={h}")
    ok(dense_K(5) == 6, "A L=5 coincidence K=6=6L/5")
    ok(in_regime(5, 6) == "R3", "A L=5 h=6 in R3, R2 empty")
    # binary de Bruijn length 2^(L-1) lies in R4 for L>=11 (checked range)
    for L in range(11, 80):
        ok(2 ** (L - 1) >= dense_K4(L), f"A 2^(L-1)>=K4 L={L}")
        ok(2 ** (L - 1) < 4 ** (L - 1), f"A 2^(L-1)<4^(L-1) L={L}")
    # widths quoted in Sec. 7.2 of the audited note
    def widths(L: int) -> tuple[int, int, int]:
        K, K4 = dense_K(L), dense_K4(L)
        r1 = max(0, (6 * L - 1) // 5 - L)
        r2 = max(0, K - (-((-6 * L) // 5)))
        return r1, r2, K4 - K
    ok(widths(30) == (5, 31, 219340), f"A widths L=30 {widths(30)}")
    ok(widths(100) == (19, 1303, 21867594310228968), f"A widths L=100")


def dispatch_U(L: int, n: int, ti: int, G: int) -> int:
    lo, hi = 0, n + L + 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if G * mid ** 4 * ti <= n * L:
            lo = mid
        else:
            hi = mid - 1
    return lo


def check_b_dispatch_confidence() -> None:
    print("[B] dispatch 4/3 repair; confidence/union arithmetic")
    # audited counterexample, recomputed
    L, B, G, n = 2, 3, 1, 126
    t = Fr(31, 10)
    ok(Fr(n * L) >= G * B ** 4 * t, "B real-t budget met")
    ok(G * B ** 4 * 4 > n * L, "B integer-t budget missed")
    ok(dispatch_U(L, n, 4, G) == 2 < B, "B U_ti < B")
    ok(dispatch_U(L, n, 3, G) == 3, "B U_floor(t)=B")
    for tt in [Fr(3), Fr(31, 10), Fr(7), Fr(10), Fr(64), Fr(100, 3)]:
        ti = -((-tt.numerator) // tt.denominator)
        ti = max(3, ti)
        ok(Fr(ti) <= Fr(4, 3) * tt, f"B ti<=4t/3 t={tt}")
        ok(ti >= tt, f"B ti>=t t={tt}")
    # exact union bound: k+1 <= 2^s with s = ceil(log2(k+1)); u=ti+s
    for k in range(1, 33):
        s = 0
        while 2 ** s < k + 1:
            s += 1
        ok(2 ** s >= k + 1, f"B 2^s>=k+1 k={k}")
        if k <= 16:
            ok(s <= 5, f"B s<=5 k={k}")
        for ti in range(3, 65):
            u = ti + s
            ok(Fr(k + 1) * Fr(1, 2 ** u) <= Fr(1, 2 ** ti),
               f"B union k={k} ti={ti}")
    for ti in range(3, 200):
        ok(Fr(ti + 6, ti) <= 3, f"B (ti+6)/ti<=3 ti={ti}")
    ok(5 ** 3 == 125, "B 5^3=125")
    # five-run majority ingredient: 10*2^{-3t} <= 2^{-(t+2)} for t>=3
    for t in range(3, 65):
        ok(10 * 2 ** (-3 * t) <= 2 ** (-(t + 2)), f"B majority t={t}")


def read_law(word: str, L: int) -> list[Fr]:
    letters = "AC"
    h = len(word)
    out = []
    for y in product(letters, repeat=L):
        tot = Fr(0)
        for x in range(h):
            p = Fr(1)
            for i, ch in enumerate(y):
                a = word[(x + i) % h]
                p *= Fr(19, 20) if a == ch else Fr(1, 60)
            tot += p
        out.append(tot / h)
    return out


def check_c_witness_and_ln2() -> None:
    print("[C] nstar5 witness KL with corrected ln bracket; audited ln2 flaw")
    # the audited script's ln2 upper endpoint 0.688997... is below ln2
    approx_hi = Fr(688997874401657, 10 ** 15)
    ok(approx_hi < LN2_LO, "C audited LN2_HI < true ln2 (bracket invalid)")
    for x in [Fr(2), Fr(4), Fr(1, 2), Fr(3), Fr(10)]:
        lo, hi = ln_bracket(x)
        ok(lo <= hi, f"C bracket ordered x={x}")
    S, T, L = "000111", "00001111", 2
    h, hp = len(S), len(T)
    g = gcd(h, hp)
    ok(g == 2, "C g=2")
    # ||D||_1 at level L=2 over the binary patterns actually occurring
    def wlaw(w: str, k: int) -> dict[str, Fr]:
        c: dict[str, int] = {}
        for x in range(len(w)):
            s = "".join(w[(x + i) % len(w)] for i in range(k))
            c[s] = c.get(s, 0) + 1
        return {s: Fr(m, len(w)) for s, m in c.items()}
    pS, pT = wlaw(S, L), wlaw(T, L)
    keys = sorted(set(pS) | set(pT))
    l1 = sum(abs(pT.get(w, Fr(0)) - pS.get(w, Fr(0))) for w in keys)
    ok(l1 == Fr(4 * g, h * hp) == Fr(1, 6), f"C ||D||_1={l1}")
    tr = str.maketrans("01", "AC")
    qS = read_law(S.translate(tr), L)
    qT = read_law(T.translate(tr), L)
    ratios = [p / q for p, q in zip(qS, qT) if p != 0]
    ok(all(Fr(1, 2) <= r <= 2 for r in ratios), "C ratios in [1/2,2]")
    lo, hi = kl_bracket(qS, qT)
    lam = Fr(14, 15)
    print(f"    KL bracket [{float(lo):.9f}, {float(hi):.9f}]")
    ok(hi < 2 * lam ** 4 / hp ** 2, "C KL < 2 lam^4/h'^2 (refuted bound)")
    ok(lo > 8 * lam ** 4 * g ** 2 / (h ** 2 * hp ** 2), "C KL > corrected bound")
    ok(hi - lo < Fr(1, 10 ** 6), "C bracket width < 1e-6")


def check_d_nstar67() -> None:
    print("[D] nstar6/nstar7 constants the audited note misses")
    lam = Fr(14, 15)
    ok(8 * lam ** 4 == Fr(307328, 50625), "D 8 lam^4 value")
    ok(2 * lam ** 4 == Fr(76832, 50625), "D 2 lam^4 value")
    ok(Fr(4) * lam ** 2 == Fr(784, 225) > 1, "D 4 lam^2 > 1")
    # nstar6: (1/2)(4 lam^2)^m >= 8 lam^4 for m>=2 (exact, m up to 60)
    for m in range(2, 61):
        ok(Fr(1, 2) * (4 * lam ** 2) ** m >= 8 * lam ** 4, f"D nstar6 m={m}")
    ok(Fr(1, 2) * (4 * lam ** 2) == 2 * lam ** 2, "D nstar6 m=1 value")
    # same-length (US) step: 1/h^2 >= L/B^4 for L<=h<=B
    for L in range(2, 60):
        for B in range(L, L + 8):
            for h in range(L, B + 1):
                ok(Fr(1, h * h) >= Fr(L, B ** 4), f"D 1/h^2>=L/B^4 L={L} h={h} B={B}")
    # nstar7 dominates the audited general bound for every k*<=L:
    # ratio = 4 lam^4 (28/31)^{2k*-4-2L} >= 4 lam^4 (28/31)^{-4} > 4
    dom = 4 * lam ** 4 * Fr(31, 28) ** 4
    ok(dom > 4, f"D nstar7 dominance factor {float(dom):.4f} > 4")
    for L in range(2, 40):
        for ks in range(2, L + 1):
            new = 8 * lam ** 4 * Fr(28, 31) ** (2 * ks - 4)
            old = 2 * Fr(28, 31) ** (2 * L)
            ok(new > old, f"D nstar7>old L={L} k*={ks}")
    # normalized constant at k*=3: 32 lam^4 (28/31)^2 ~ 19.81
    v = 32 * lam ** 4 * Fr(28, 31) ** 2
    ok(Fr(19) < v < Fr(20), f"D 32 lam^4 (28/31)^2 in (19,20): {float(v):.3f}")


def check_e_bldecode4() -> None:
    print("[E] bldecode4 witness: rigidity vs out-degree at A^8")
    for L in range(10, 14):
        word = "A" * (L - 1) + "C"
        k = 9
        counts: dict[str, int] = {}
        for x in range(L):
            s = "".join(word[(x + i) % L] for i in range(k))
            counts[s] = counts.get(s, 0) + 1
        edges: dict[tuple[str, str], int] = {}
        for c, m in counts.items():
            edges[(c[:-1], c[1:])] = edges.get((c[:-1], c[1:]), 0) + m
        # out-degree at the specific vertex A^8
        v8 = "A" * 8
        outdeg8 = sum(m for (a, _b), m in edges.items() if a == v8)
        ok(outdeg8 == L - 8 >= 2, f"E outdeg(A^8)={outdeg8} L={L}")
        # Eulerian circuits from A^8 == one rotation class
        start = v8
        results: set[str] = set()
        rem = dict(edges)
        verts = [start]

        def canon(w: str) -> str:
            return min(w[i:] + w[:i] for i in range(len(w)))

        def dfs(v: str) -> None:
            if len(verts) == L + 1:
                if v == start:
                    results.add(canon("".join(x[0] for x in verts[:L])))
                return
            for (a, b) in list(rem):
                if a == v and rem[(a, b)] > 0:
                    rem[(a, b)] -= 1
                    verts.append(b)
                    dfs(b)
                    verts.pop()
                    rem[(a, b)] += 1

        dfs(start)
        ok(len(results) == 1 and results == {canon(word)}, f"E rigid L={L}")


def check_f_prop54_and_scales() -> None:
    print("[F] Prop 5.4 counterexample; X10' and constant arithmetic")
    gword = "A" * 99 + "C"
    L = 3
    tot = Fr(0)
    for x in range(len(gword)):
        p = Fr(1)
        for i, ch in enumerate("AAA"):
            a = gword[(x + i) % len(gword)]
            p *= Fr(19, 20) if a == ch else Fr(1, 60)
        tot += p
    q = tot / len(gword)
    ok(q == Fr(166421, 200000), f"F q value {q}")
    ok(q > Fr(1, 100), "F q > 1/h_g (range bound false)")
    # X10' decoder constant
    ok(Fr(14000) / Fr(1, 10 ** 8) == Fr(14 * 10 ** 11), "F c10 = 1.4e12")
    ok(14000 <= 15000, "F 14000<=15000")
    # Theorem 3.1' constant demands with audited sample constants
    cB, c_eq = Fr(1, 52500), Fr(1, 10 ** 8)
    ok(Fr(4, 3) / cB == 70000, "F (4/3)/cB = 70000")
    ok(Fr(4) / c_eq == 4 * 10 ** 8, "F 4/c_= = 4e8")
    C = max(Fr(1), 125 * Fr(1), Fr(4, 3) / cB, Fr(4) / c_eq)
    ok(C * cB >= Fr(4, 3) and C * c_eq >= 4, "F C dominates dispatch terms")
    ok(C >= 125, "F C >= 125")
    for Lv in range(2, 200):
        b = 0
        while 2 ** b < Lv:
            b += 1
        ok(2 ** b < 2 * Lv and 2 ** b < Lv * Lv, f"F 2^b bounds L={Lv}")


def main() -> int:
    check_a_thresholds()
    check_b_dispatch_confidence()
    check_c_witness_and_ln2()
    check_d_nstar67()
    check_e_bldecode4()
    check_f_prop54_and_scales()
    print(f"OK: {CHECKS} composition2-audit checks passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
