#!/usr/bin/env python3
"""Exact verifier for docs/research/x10-o3-forceshort-506.md (#506 milestone 2).

Standard library only, exact integers, no randomness, no floating point in any
decision.  The engine is a bit-mask pair-count engine on the length-`2m`
circle: n_11(W, s) = popcount(W & rot(W, s)) for the binary mask W.

The blocks:
  A  the degree-2 certificate for the limit forms and `cut_t` (every 3-face
     alternating sum vanishes) at q <= 6, and the agreement of the weight-<=2
     basis check with the full-cube check of ID-CUT at q <= 8;
  B  ID-CUT at the weight-<=2 basis points: L_{q+rho}(q,rho,t) = -cut_t for
     every rho and every t < q, q <= 20 (--deep 22);
  C  periodicity of the limit system: L_{s+q} = L_s for every s >= t, q <= 12
     (--deep 14), and sharpness at s = t-1;
  D  the exact least S0(q,rho,t) for t < q by full-cube search (q <= 10,
     --deep 11), pinned per q, with S0 <= q+t-1 in every case;
  E  the range arithmetic of the conditional closure of the `d = q` short end
     from S0 <= q+t-1 (q <= 200), and the witness where the audited 4q target
     does not fit;
  F  the exact obstructions: LIMIT-FORCE(1) is false, TAIL-CUT and BRIDGE
     side conditions fail at d = q, the remainder set form, the middle-k S0
     witness;
  G  definitional instances in the word model: the E-system zero sets at two
     pinned `d = q` remainder instances, and Theorem REFL;
  M  --mutate: semantic mutations, each a wrong variant that must be caught.

Every reported count is asserted against PINS.  Every block failure is fatal:
`check` raises CheckError and `main` returns nonzero unless every block passes.
"""

import itertools
import sys
from math import gcd

class CheckError(Exception):
    pass

def check(cond, msg):
    if not cond:
        raise CheckError(msg)

# ---------------------------------------------------------------- basic words

def words(q):
    return list(itertools.product((0, 1), repeat=q))

def word_mask(seq):
    m = 0
    for i, b in enumerate(seq):
        if b:
            m |= 1 << i
    return m

def minperiod(p):
    q = len(p)
    for d in range(1, q + 1):
        if q % d == 0 and all(p[i] == p[i % d] for i in range(q)):
            return d
    return q

def basis_points(q):
    """The 1 + q + q(q-1)/2 points of weight <= 2 (Lemma BASIS-2)."""
    pts = [(0,) * q]
    for i in range(q):
        v = [0] * q
        v[i] = 1
        pts.append(tuple(v))
    for i in range(q):
        for j in range(i + 1, q):
            v = [0] * q
            v[i] = v[j] = 1
            pts.append(tuple(v))
    return pts

# ------------------------------------------------------------ normal-form cuts

def instance_masks(q, d, G, k, p):
    """The length-2m circular masks S = w+v+z and T = w+w of the normal form."""
    m = G + d
    w = [p[i % q] for i in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(i + k) % G] for i in range(G)]
    S = w + v + z
    T = w + w
    return word_mask(S), word_mask(T), 2 * m

def defects(q, d, G, k, p, smax):
    """D_s for s = 0..smax at one instance and one word p (exact integers)."""
    S, T, n = instance_masks(q, d, G, k, p)
    mask = (1 << n) - 1
    out = []
    rs, rt = S, T
    for s in range(smax + 1):
        if s:
            rs = ((S >> s) | (S << (n - s))) & mask
            rt = ((T >> s) | (T << (n - s))) & mask
        out.append((S & rs).bit_count() - (T & rt).bit_count())
    return out

def limit_G(q, rho, smax, k):
    """Least G = rho (mod q) with G >= smax+q+k (the limit-form side condition)."""
    G = rho
    while G < smax + q + k:
        G += q
    return G

def limit_columns(q, rho, k, smax, points, G=None):
    """L_s(q,rho,k) at s = 1..smax on the given points (exact integers).

    L_s = D_{s+q} - D_s at d = q and any G = rho (mod q) with G >= smax+q+k;
    L_s is G- and d-independent (Lemma M-IND, Corollary L-IND, audited)."""
    check(q >= 2, "q >= 2")
    check(k >= 1, "k >= 1")
    check(0 <= rho < q, "rho in [0,q)")
    if G is None:
        G = limit_G(q, rho, smax, k)
    check(G % q == rho, "G class")
    check(G >= smax + q + k, "G side condition")
    rows = []
    for p in points:
        D = defects(q, q, G, k, p, smax + q)
        rows.append(tuple(D[s + q] - D[s] for s in range(1, smax + 1)))
    return rows, G

def cut_values(q, t, points):
    return tuple(sum((p[c] - p[(c + t) % q]) ** 2 for c in range(q))
                 for p in points)

# ------------------------------------------------------------------ S0 search

def s0_exact(q, rho, k, smax):
    """Least S in [1,smax] with no primitive common zero of L_1..L_S, or None."""
    points = words(q)
    cols, _ = limit_columns(q, rho, k, smax, points)
    prim = [i for i, p in enumerate(points) if minperiod(p) == q]
    for S in range(1, smax + 1):
        if all(any(cols[i][s - 1] != 0 for s in range(1, S + 1)) for i in prim):
            return S
    return None

# ---------------------------------------------------------------------- Block A

def block_A(qmax_full=8, qmax_deg=6):
    """Degree-2 certificate and basis/full-cube agreement (COMPUTED exact)."""
    checks = 0
    cases = 0
    agree = 0
    for q in range(2, qmax_full + 1):
        full = words(q)
        for rho in range(q):
            for t in range(1, q):
                # the ID-CUT difference form at s = q+rho against -cut_t
                cols, _ = limit_columns(q, rho, t, q + rho, full)
                cut = cut_values(q, t, full)
                diff_full = [cols[i][q + rho - 1] + cut[i] for i in range(len(full))]
                check(any(v != 0 for v in diff_full) == False,
                      "ID-CUT fails on the full cube (q=%d rho=%d t=%d)" % (q, rho, t))
                cols_b, _ = limit_columns(q, rho, t, q + rho, basis_points(q))
                cut_b = cut_values(q, t, basis_points(q))
                diff_b = [cols_b[i][q + rho - 1] + cut_b[i] for i in range(len(cut_b))]
                check(any(v != 0 for v in diff_b) == False, "basis ID-CUT")
                check(any(v != 0 for v in diff_full) == any(v != 0 for v in diff_b),
                      "basis and full cube disagree")
                agree += 1
                cases += 1
                checks += len(full) + len(cut_b)
                if q <= qmax_deg:
                    # degree-2 certificate: every 3-face alternating sum of
                    # L_s and of cut_t vanishes (so BASIS-2 applies exactly)
                    idx = {p: i for i, p in enumerate(full)}
                    cols_s, _ = limit_columns(q, rho, t, 3 * q, full)
                    for s in range(3 * q):
                        for i in range(q):
                            for j in range(i + 1, q):
                                for l in range(j + 1, q):
                                    tot = 0
                                    for bits in itertools.product((0, 1), repeat=3):
                                        v = [0] * q
                                        for b, x in zip(bits, (i, j, l)):
                                            v[x] = b
                                        sign = 1 if sum(bits) % 2 == 0 else -1
                                        tot += sign * cols_s[idx[tuple(v)]][s]
                                    check(tot == 0, "L_s has a degree-3 term")
                                    checks += 1
                    for i in range(q):
                        for j in range(i + 1, q):
                            for l in range(j + 1, q):
                                tot = 0
                                for bits in itertools.product((0, 1), repeat=3):
                                    v = [0] * q
                                    for b, x in zip(bits, (i, j, l)):
                                        v[x] = b
                                    sign = 1 if sum(bits) % 2 == 0 else -1
                                    tot += sign * sum((v[c] - v[(c + t) % q]) ** 2 for c in range(q))
                                check(tot == 0, "cut_t has a degree-3 term")
                                checks += 1
    return dict(cases=cases, agree=agree, checks=checks)

# ---------------------------------------------------------------------- Block B

def block_B(qmax=20):
    """ID-CUT at the weight-<=2 basis points (COMPUTED exact, complete for q)."""
    cases = 0
    coords = 0
    pts_all = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for rho in range(q):
            for t in range(1, q):
                cols, _ = limit_columns(q, rho, t, q + rho, pts)
                cut = cut_values(q, t, pts)
                for i in range(len(pts)):
                    check(cols[i][q + rho - 1] == -cut[i],
                          "ID-CUT fails at q=%d rho=%d t=%d point=%d" % (q, rho, t, i))
                    coords += 1
                cases += 1
                pts_all += len(pts)
    return dict(cases=cases, coords=coords, points=pts_all)

# ---------------------------------------------------------------------- Block C

def block_C(qmax=12, smax_mult=4):
    """L_{s+q} = L_s for s >= t (t in [1,q)), and sharpness at s = t-1."""
    good = 0
    bad = 0
    bad_pairs = 0
    sharp = 0
    for q in range(2, qmax + 1):
        pts = basis_points(q)
        for t in range(1, q):
            witnesses = 0
            for rho in range(q):
                cols, _ = limit_columns(q, rho, t, smax_mult * q + q, pts)
                for s in range(1, smax_mult * q + 1):
                    same = all(cols[i][s - 1] == cols[i][s + q - 1] for i in range(len(pts)))
                    if s >= t:
                        check(same, "periodicity fails at q=%d rho=%d t=%d s=%d" % (q, rho, t, s))
                        good += 1
                    else:
                        if not same:
                            bad += 1
                            bad_pairs += 1
            if t >= 2:
                # sharpness: some rho has L_{t-1+q} != L_{t-1} (rho = 0 is
                # q-periodic from s = 1, so the claim is an existence one)
                for rho in range(q):
                    cols, _ = limit_columns(q, rho, t, t + q, pts)
                    if any(cols[i][t - 2] != cols[i][t - 2 + q] for i in range(len(pts))):
                        witnesses += 1
                check(witnesses >= 1, "no sharpness witness at q=%d t=%d" % (q, t))
                sharp += 1
    return dict(good=good, bad=bad, bad_pairs=bad_pairs, sharp=sharp)

# ---------------------------------------------------------------------- Block D

S0_MAX = {2: 1, 3: 2, 4: 3, 5: 5, 6: 5, 7: 9, 8: 9, 9: 13, 10: 13, 11: 17}
S0_DIGEST = {}   # filled after the first run; pinned below in PINS

def block_D(qmax=10, cap_mult=6):
    """Exact S0(q,rho,t) for t < q, and S0 <= q+t-1."""
    values = {}
    counts = 0
    argmax = {}
    for q in range(2, qmax + 1):
        mx = 0
        dig = 0
        best = None
        for rho in range(q):
            for t in range(1, q):
                v = s0_exact(q, rho, t, cap_mult * q)
                check(v is not None, "S0 above the cap at q=%d rho=%d t=%d" % (q, rho, t))
                check(v <= q + t - 1,
                      "S0 > q+t-1 at q=%d rho=%d t=%d: %d" % (q, rho, t, v))
                values[(q, rho, t)] = v
                if v > mx:
                    mx = v
                    best = (rho, t)
                dig = (dig * 1000003 + v) % (1 << 61)
                counts += 1
        check(mx == S0_MAX[q], "S0 maximum at q=%d is %d, pinned %d" % (q, mx, S0_MAX[q]))
        S0_DIGEST[q] = dig
        argmax[q] = best
    return dict(counts=counts, digest=tuple(S0_DIGEST[q] for q in range(2, qmax + 1)),
                argmax=tuple(argmax[q] for q in range(2, qmax + 1)),
                values=values)

# ---------------------------------------------------------------------- Block E

def block_E(qmax=200):
    """Range arithmetic: S0 <= q+t-1 fits the `d = q` short end."""
    checks = 0
    for q in range(2, qmax + 1):
        for t in range(1, q):
            S0 = q + t - 1
            for G in range(5 * q + 1, 12 * q + 1):
                m = G + q
                Lmin = (5 * m) // 6 + 1
                check(Lmin <= G, "no admissible L")
                check(S0 <= Lmin - q - 1, "S0 does not fit the E-system range")
                check(G >= S0 + q + t, "G does not reach S0+q+t")
                checks += 1
    # the audited 4q target does not fit at G = 5q+1 (q=8,t=7): 41 < 47
    q, t, G = 8, 7, 5 * 8 + 1
    check(not (G >= 4 * q + q + t), "the 4q witness")
    check(G >= (q + t - 1) + q + t, "the q+t-1 bound fits where 4q does not")
    m = G + q
    Lmin = (5 * m) // 6 + 1
    check(q + t - 1 <= Lmin - q - 1, "the q+t-1 bound in the E range")
    return dict(checks=checks)

# ---------------------------------------------------------------------- Block F

def block_F():
    """Exact obstructions and witnesses (COMPUTED exact)."""
    # (i) LIMIT-FORCE(1) is false: audited R-O3RZ-1 witness, recomputed.
    q, rho, k, p = 4, 2, 1, (0, 0, 1, 1)
    G = limit_G(q, rho, 1, k)
    D = defects(q, q, G, k, p, 1 + q)
    check(D[1 + q] - D[1] == 0, "the LIMIT-FORCE(1) witness")
    # (ii) the remainder set form: {k : G-k in [1,q-1], q does not divide k}
    #      equals {k in [G-q+1,G-1] : q does not divide k}, and k = G-q is
    #      an orbit (R-O3S0-1, repaired form).
    sets = 0
    for q in range(2, 31):
        for G in range(5 * q + 1, 8 * q + 1):
            lhs = {k for k in range(1, G) if 1 <= G - k <= q - 1 and k % q != 0}
            rhs = {k for k in range(G - q + 1, G) if k % q != 0}
            check(lhs == rhs, "remainder set form")
            # k = G-q is an orbit: q | (G-k) there, so it is excluded.
            check((G - (G - q)) % q == 0, "k = G-q is an orbit")
            check(G - q not in lhs, "k = G-q is not in the remainder")
            sets += 1
    # (iii) TAIL-CUT needs d >= q+k and BRIDGE needs k <= d-q; both fail at
    #       d = q with k = t >= 1.
    fails = 0
    for q in range(2, 101):
        for t in range(1, q):
            check(not (q >= q + t), "TAIL-CUT condition")
            check(not (t <= q - q), "BRIDGE condition")
            fails += 1
    # (iv) the middle-k witness: S0(8,4,21) = 4 and S0(8,5,21) = 20.
    check(s0_exact(8, 4, 21, 4 * 8) == 4, "S0(8,4,21)")
    check(s0_exact(8, 5, 21, 4 * 8) == 20, "S0(8,5,21)")
    return dict(sets=sets, fails=fails)

# ---------------------------------------------------------------------- Block G

def block_G():
    """Definitional instances in the word model (no shortcuts)."""
    zero_pins = []
    refl = 0
    for (q, G, L, t) in ((4, 21, 21, 3), (6, 32, 32, 5)):
        rho = G % q
        k = G - t
        check(q % 1 == 0 and L <= G and 5 * (G + q) < 6 * L, "admissible")
        check(k % q != 0 and t % q != 0, "non-orbit")
        Z = []
        maxper = 0
        for p in words(q):
            D = defects(q, q, G, k, p, L - 1)
            if all(D[s + q] - D[s] == 0 for s in range(1, L - q)):
                Z.append(p)
                maxper = max(maxper, minperiod(p))
        check(maxper < q, "primitive E-zero at the pinned instance")
        zero_pins.append((q, G, L, t, len(Z), maxper))
        # Theorem REFL (audited) at the same instance, every s on the circle
        def reflect(p):
            return tuple(p[(rho - 1 - j) % q] for j in range(q))
        for p in words(q):
            Dk = defects(q, q, G, k, p, 2 * (G + q))
            Dg = defects(q, q, G, G - k, reflect(p), 2 * (G + q))
            check(Dk == Dg, "REFL")
            refl += 1
    return dict(zeros=tuple(zero_pins), refl=refl)

# ------------------------------------------------------------------- mutations

def mutations(deep=False):
    """Wrong variants; each must raise CheckError."""
    results = []

    def expect_caught(name, fn):
        try:
            fn()
        except CheckError:
            results.append(name)
            return
        raise CheckError("mutation not caught: " + name)

    q, rho, t = 5, 2, 3
    pts = basis_points(q)
    cols, _ = limit_columns(q, rho, t, 3 * q, pts)
    cut = cut_values(q, t, pts)

    def m1():
        # ID-CUT at s = q instead of s = q+rho
        check(all(cols[i][q - 1] == -cut[i] for i in range(len(pts))), "m1")
    expect_caught("ID-CUT at s=q", m1)

    def m2():
        # ID-CUT against -cut_{t+1}
        cut2 = cut_values(q, t + 1, pts)
        check(all(cols[i][q + rho - 1] == -cut2[i] for i in range(len(pts))), "m2")
    expect_caught("ID-CUT against cut_{t+1}", m2)

    def m3():
        # ID-CUT at the wrong parameter k+1
        cols3, _ = limit_columns(q, rho, t + 1, q + rho, pts)
        check(all(cols3[i][q + rho - 1] == -cut[i] for i in range(len(pts))), "m3")
    expect_caught("ID-CUT at k+1", m3)

    def m4():
        # periodicity at s = t-1 (wrong threshold)
        check(all(cols[i][t - 2] == cols[i][t - 2 + q] for i in range(len(pts))), "m4")
    expect_caught("periodicity at s=t-1", m4)

    def m5():
        # period q-1 instead of q
        check(all(cols[i][t - 1] == cols[i][t + q - 2] for i in range(len(pts))), "m5")
    expect_caught("period q-1", m5)

    def m6():
        # S0 with the primitive filter dropped: the constant words are common
        # zeros of every L_s, so no S works.
        qq, rr, kk = 4, 1, 1
        points = words(qq)
        cols6, _ = limit_columns(qq, rr, kk, 4 * qq, points)
        found = None
        for S in range(1, 4 * qq + 1):
            if all(any(cols6[i][s - 1] != 0 for s in range(1, S + 1)) for i in range(len(points))):
                found = S
                break
        check(found is not None, "m6")
    expect_caught("primitive filter dropped", m6)

    def m7():
        # the weaker bound S0 <= t: false at (q,rho,t) = (8,2,5) with S0 = 9
        check(s0_exact(8, 2, 5, 9) <= 5, "m7")
    expect_caught("S0 <= t", m7)

    def m8():
        # LIMIT-FORCE(1) asserted at the witness
        qq, rr, kk, pp = 4, 2, 1, (0, 0, 1, 1)
        G = limit_G(qq, rr, 1, kk)
        D = defects(qq, qq, G, kk, pp, 1 + qq)
        check(D[1 + qq] - D[1] != 0, "m8")
    expect_caught("LIMIT-FORCE(1) at the witness", m8)

    def m9():
        # TAIL-CUT side condition asserted at d = q
        qq, tt = 7, 3
        check(qq >= qq + tt, "m9")
    expect_caught("TAIL-CUT at d=q", m9)

    def m10():
        # the 4q target asserted at G = 5q+1 (q=8, t=7)
        qq, tt, G = 8, 7, 41
        check(G >= 4 * qq + qq + tt, "m10")
    expect_caught("4q target at G=5q+1", m10)

    return tuple(results)

# ------------------------------------------------------------------------ main

DEEP_PINS = {
    "B": dict(cases=3542, coords=577346, points=577346),
    "C": dict(good=35945, bad=3731, bad_pairs=3731, sharp=78),
    "D": dict(counts=440,
             digest=(1000004, 1786925001340973101, 798753324583956329,
                     1636777184971313889, 66714572044092148,
                     1889078477457543145, 818033785748080818,
                     1079810630150130203, 1900330722719714353,
                     210269164122821710),
             argmax=((0, 1), (2, 2), (3, 3), (1, 3), (5, 5), (3, 5),
                     (2, 5), (5, 7), (4, 7), (7, 9))),
}

PINS = {
    "A": dict(cases=168, agree=168, checks=42256),
    "B": dict(cases=2660, coords=362558, points=362558),
    "C": dict(good=19591, bad=1925, bad_pairs=1925, sharp=55),
    "D": dict(counts=330,
             digest=(1000004, 1786925001340973101, 798753324583956329,
                     1636777184971313889, 66714572044092148,
                     1889078477457543145, 818033785748080818,
                     1079810630150130203, 1900330722719714353),
             argmax=((0, 1), (2, 2), (3, 3), (1, 3), (5, 5), (3, 5),
                     (2, 5), (5, 7), (4, 7))),
    "E": dict(checks=18666200),
    "F": dict(sets=1392, fails=4950),
    "G": dict(zeros=((4, 21, 21, 3, 2, 1), (6, 32, 32, 5, 2, 1)), refl=80),
}

def run_pins(deep):
    out = {}
    out["A"] = block_A()
    out["B"] = block_B(22 if deep else 20)
    out["C"] = block_C(14 if deep else 12)
    out["D"] = block_D(11 if deep else 10)
    out["E"] = block_E()
    out["F"] = block_F()
    out["G"] = block_G()
    return out

def compare(name, got, pinned):
    for key, val in pinned.items():
        if val is None:
            continue
        check(got[key] == val, "%s.%s: %r != pinned %r" % (name, key, got[key], val))

def main(argv):
    modes = {"--deep", "--mutate"}
    for arg in argv:
        check(arg in modes, "unknown argument: " + arg)
    deep = "--deep" in argv
    if "--mutate" in argv:
        caught = mutations(deep)
        check(len(caught) == 10, "mutations: %d caught" % len(caught))
        print("mutations: %d/%d caught" % (len(caught), len(caught)))
        print("OK")
        return 0
    res = run_pins(deep)
    pins = DEEP_PINS if deep else PINS
    for name in sorted(res):
        if name in pins:
            compare(name, res[name], pins[name])
    for name in sorted(res):
        summary = {k: v for k, v in res[name].items() if name in pins and k in pins[name]}
        print(name, summary)
    print("OK")
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except CheckError as err:
        print("FAIL: %s" % err)
        sys.exit(1)
