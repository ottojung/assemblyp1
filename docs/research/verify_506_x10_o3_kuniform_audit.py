#!/usr/bin/env python3
"""Independent audit verifier for x10-o3-kuniform-506.md (#506, eps = 1/20).

Written from scratch for the audit `o3kuniformaudit-20261223`; it shares no
code with verify_506_x10_o3_kuniform.py.  Standard library only, exact
integers, no randomness, no floating point in any decision.

Engines
  arc_defect   : the two-arc definition of E_s = D_(s+q) - D_s at d = q,
                 built literally from S = w+v+z and T = w+w on the 2m circle
                 (this is the reference engine; it uses no limit form).
  band_defect  : the published E-ID-BAND decomposition, re-implemented here
                 only as a cross-check of arc_defect.
  front/tail   : the multiplier polynomials in Z[x]/(x^q-1).

Blocks
  AU1  the six-term front multiplier algebra of the note's Sec. 2.2
       (sum = M_front, first three = M_tail, last three = -(a-1)(b-1)).
  AU2  Theorem FRONT-POLY, definitionally at the least G.
  AU3  Corollary FRONT-PERIOD, definitionally.
  AU4  Theorem TAIL-POLY, definitionally at the least G.
  AU5  arc_defect against band_defect on a small family.
  AU6  Theorem FRONT-ZERO: full front period zeros = Fourier support in
       H_1 u H_2, decided with exact cyclotomic divisibility.
  AU7  the q = 12 union census pins of block C12, with this engine.
  AU8  exact S0(12,2,k) at k = 30, 42, 54 by full enumeration.
  AU10 the union census of Sec. 5.1, q <= 9 (`--deep`: q <= 10).
  AU11 the W-ambiguity witness and the s = k-q / k-q+1 boundary.
"""

import argparse
import itertools
import math
import resource
import sys
import time


class CheckError(Exception):
    pass


CHECKS = 0


def hit(n=1):
    global CHECKS
    CHECKS += n


def need(cond, msg):
    if not cond:
        raise CheckError(msg)
    hit()


# ------------------------------------------------------------------ ring tools

def mono(shift, q, coeff=1):
    out = [0] * q
    out[shift % q] += coeff
    return out


def cyclic_mul(A, B, q):
    acc = {}
    for i, ai in enumerate(A):
        if not ai:
            continue
        for j, bj in enumerate(B):
            if not bj:
                continue
            r = (i + j) % q
            acc[r] = acc.get(r, 0) + ai * bj
    return [acc.get(r, 0) for r in range(q)]


def add(A, B):
    return [x + y for x, y in zip(A, B)]


def sub(A, B):
    return [x - y for x, y in zip(A, B)]


def scale(c, A):
    return [c * x for x in A]


def autocorr(p):
    q = len(p)
    return [sum(p[c] * p[(c + s) % q] for c in range(q)) for s in range(q)]


def least_period(p):
    q = len(p)
    for g in range(1, q + 1):
        if q % g == 0 and all(p[i] == p[i % g] for i in range(q)):
            return g
    return q


def front_multiplier(q, rho, k):
    one = mono(0, q)
    a = mono(k, q)
    b = mono(rho, q)
    return cyclic_mul(sub(a, one), sub(one, cyclic_mul(b, mono(-k, q), q)), q)


def tail_multiplier(q, rho, k):
    one = mono(0, q)
    a = mono(k, q)
    return cyclic_mul(mono(rho - k, q), cyclic_mul(sub(a, one), sub(a, one), q), q)


def front_terms(q, rho, k):
    """The six coefficient multipliers of the note's Sec. 2.2 proof."""
    one = mono(0, q)
    a = mono(k, q)
    ai = mono(-k, q)
    b = mono(rho, q)
    bi = mono(-rho, q)
    two = mono(0, q, 2)
    # -R(s) = -(2 - a - a^-1)
    t1 = sub(add(a, ai), two)
    # +X(s) = (a^-1 - 1)(b - 1)
    t2 = cyclic_mul(sub(ai, one), sub(b, one), q)
    # -X(rho - s) = (a - 1)(b - 1)   (W palindromic)
    t3 = cyclic_mul(sub(a, one), sub(b, one), q)
    # +X(rho + s - k) = x^(k-rho)(a^-1 - 1)(b - 1)
    t4 = cyclic_mul(mono(k - rho, q), cyclic_mul(sub(ai, one), sub(b, one), q), q)
    # -RD(s) = b + b^-1 - 2
    t5 = sub(add(b, bi), two)
    # +RD(k - s) = a(2 - b - b^-1)
    t6 = cyclic_mul(a, sub(two, add(b, bi)), q)
    return [t1, t2, t3, t4, t5, t6]


def sum_polys(terms):
    total = [0] * len(terms[0])
    for t in terms:
        total = add(total, t)
    return total


# ---------------------------------------------------------------------- engines

def arc_defect(q, rho, k, G, p, s):
    """E_s at the two-arc instance d = q, m = G+q, by literal pair counting.

    S = w + v + z (z = rot_k of the length-G prefix P), T = w + w; D_lag is
    the difference of the circular #11 counts, E_s = D_(s+q) - D_s.
    """
    m = G + q
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    n2 = 2 * m

    def pairs(W, lag):
        lag %= n2
        total = 0
        for x in range(n2):
            if W[x] and W[(x + lag) % n2]:
                total += 1
        return total

    return (pairs(S, s + q) - pairs(S, s)
            - pairs(T, s + q) + pairs(T, s))


def band_defect(q, rho, k, G, p, s):
    """The published E-ID-BAND decomposition, re-implemented independently."""
    def pp(t):
        return p[t % q]

    A = G - k

    def e(x):
        if x < A:
            return pp(x + k) - pp(x)
        return pp(x + k - rho) - pp(x)

    def delta(a):
        return pp(a + rho) - pp(a)

    band = (sum(e(x) * e(x + s + q) for x in range(G - s - q))
            - sum(e(x) * e(x + s) for x in range(G - s)))
    c2 = sum(delta(j) * e(s + j) for j in range(q))
    c3 = -sum(delta(j) * e(G - s - q + j) for j in range(q))
    return band + c2 + c3


def limit_value(q, rho, k, p, s):
    """L_s(q,rho,k) at the least limit G with G = rho (mod q)."""
    G = s + q + k
    G += (rho - G) % q
    return arc_defect(q, rho, k, G, p, s)


def words(q):
    return list(itertools.product((0, 1), repeat=q))


# ------------------------------------------------------------------ cyclotomics

def poly_div_exact(A, B):
    """Exact quotient of integer polynomials A by monic B (low to high)."""
    A = A[:]
    db = len(B) - 1
    Q = [0] * (len(A) - db)
    for shift in range(len(A) - 1 - db, -1, -1):
        lead = A[shift + db]
        Q[shift] = lead
        if lead:
            for i, bi in enumerate(B):
                A[shift + i] -= lead * bi
    if any(A):
        raise CheckError("poly_div_exact: remainder nonzero")
    return Q


def cyclotomic(d):
    A = [-1] + [0] * (d - 1) + [1]           # x^d - 1
    for e in range(1, d):
        if d % e == 0:
            A = poly_div_exact(A, cyclotomic(e))
    return A


def poly_mod(P, M):
    A = list(P)
    dm = len(M) - 1
    while len(A) - 1 >= dm and any(A):
        lead = A[-1]
        shift = len(A) - 1 - dm
        if lead:
            for i, mi in enumerate(M):
                A[shift + i] -= lead * mi
        while A and A[-1] == 0:
            A.pop()
    while A and A[-1] == 0:
        A.pop()
    return A or [0]


# ---------------------------------------------------------------------- blocks

def block_algebra():
    """AU1: the six-term front multiplier algebra of Sec. 2.2."""
    n = 0
    for q in range(2, 9):
        one = mono(0, q)
        for rho in range(q):
            for k in range(1, 2 * q + 2):
                terms = front_terms(q, rho, k)
                need(sum_polys(terms) == front_multiplier(q, rho, k),
                     "AU1: six terms != M_front")
                a = mono(k, q)
                b = mono(rho, q)
                head = sum_polys(terms[:3])
                need(head == cyclic_mul(mono(rho - k, q),
                                        cyclic_mul(sub(a, one), sub(a, one), q), q),
                     "AU1: first three != M_tail")
                tail = sum_polys(terms[3:])
                need(tail == scale(-1, cyclic_mul(sub(a, one), sub(b, one), q)),
                     "AU1: last three != -(a-1)(b-1)")
                n += 3
    return n


def block_front_identity(qmax=6):
    """AU2: Theorem FRONT-POLY against the definitional E_s."""
    n = 0
    for q in range(2, qmax + 1):
        ws = words(q)
        for rho in range(q):
            for k in range(q + 2, 2 * q + 3):
                S = k - q - 1
                if S < 1:
                    continue
                M = front_multiplier(q, rho, k)
                for p in ws:
                    V = cyclic_mul(M, autocorr(p), q)
                    for s in range(1, S + 1):
                        need(limit_value(q, rho, k, p, s) == V[s % q],
                             "AU2: front identity failed")
                        n += 1
    return n


def block_front_period(qmax=5):
    """AU3: Corollary FRONT-PERIOD, definitionally."""
    n = 0
    for q in range(2, qmax + 1):
        ws = words(q)
        for rho in range(q):
            for k in range(2 * q + 2, 3 * q + 1):
                for s in range(1, k - 2 * q):
                    for p in ws:
                        need(limit_value(q, rho, k, p, s)
                             == limit_value(q, rho, k, p, s + q),
                             "AU3: front period failed")
                        n += 1
    return n


def block_tail_identity(qmax=5):
    """AU4: Theorem TAIL-POLY against the definitional E_s at a fixed G."""
    n = 0
    for q in range(2, qmax + 1):
        ws = words(q)
        for rho in range(q):
            for k in range(1, 2 * q + 2):
                G = 3 * q + k
                G += (rho - G) % q
                Mt = tail_multiplier(q, rho, k)
                for p in ws:
                    T = cyclic_mul(Mt, autocorr(p), q)
                    for s in range(k, G - q - k + 1):
                        need(arc_defect(q, rho, k, G, p, s) == T[s % q],
                             "AU4: tail identity failed")
                        n += 1
    return n


def block_engines():
    """AU5: arc_defect against band_defect."""
    n = 0
    for q in range(2, 5):
        ws = words(q)
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = 5 * q + rho
                for p in ws:
                    for s in range(0, G - q + 1):
                        need(band_defect(q, rho, k, G, p, s)
                             == arc_defect(q, rho, k, G, p, s),
                             "AU5: engine mismatch")
                        n += 1
    return n


def block_front_zero(qmax=6):
    """AU6: Theorem FRONT-ZERO decided by exact cyclotomic divisibility."""
    n = 0
    phis = {d: cyclotomic(d) for d in range(1, qmax + 1)}
    for q in range(2, qmax + 1):
        ws = words(q)
        Ws = [autocorr(p) for p in ws]
        for rho in range(q):
            for k in range(2 * q + 1, 3 * q + 1):
                M = front_multiplier(q, rho, k)
                for p, W in zip(ws, Ws):
                    V = cyclic_mul(M, W, q)
                    supported = True
                    for j in range(q):
                        dj = q // math.gcd(q, j)
                        m_zero = (k % dj == 0) or ((k - rho) % dj == 0)
                        if not m_zero and poly_mod(list(p), phis[dj]) != [0]:
                            supported = False
                            break
                    need((not any(V)) == supported,
                         "AU6: front-zero characterisation failed")
                    n += 1
    return n


def union_words(q, rho, k):
    M = front_multiplier(q, rho, k)
    out = []
    for p in itertools.product((0, 1), repeat=q):
        if least_period(p) != q:
            continue
        if not any(cyclic_mul(M, autocorr(p), q)):
            out.append(p)
    return out


SURVIVOR = (0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1)     # 403, p_0 leftmost


def block_census():
    """AU7: the q = 12 union census pins, with this engine."""
    n = 0
    pins = {(2, 30): 24, (2, 32): 24, (10, 28): 24,
            (4, 30): 0, (8, 30): 0, (6, 20): 0}
    for (rho, k), want in pins.items():
        need(len(union_words(12, rho, k)) == want, "AU7: census pin")
        n += 1
    need(least_period(SURVIVOR) == 12, "AU7: 403 is not primitive")
    need(SURVIVOR in union_words(12, 2, 30), "AU7: 403 is not a union word")
    n += 2
    return n


def block_census_scan(qmax=9):
    """AU10: the union census of Sec. 5.1, q <= 9: (pairs, div, neither, prim)."""
    pairs = div = neither = prim_union = 0
    for q in range(2, qmax + 1):
        ws = words(q)
        Ws = [autocorr(p) for p in ws]
        mps = [least_period(p) for p in ws]
        for rho in range(q):
            for k in range(2 * q + 1, 3 * q + 1):
                if k % q == 0 or (k - rho) % q == 0:
                    continue
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                M = front_multiplier(q, rho, k)
                cnt = sum(1 for W, mp in zip(Ws, mps)
                          if mp == q and not any(cyclic_mul(M, W, q)))
                pairs += 1
                if g1 % g2 == 0 or g2 % g1 == 0:
                    div += 1
                    need(cnt == 0, "AU10: primitive union word at a divisible pair")
                else:
                    neither += 1
                    prim_union += cnt
    return (pairs, div, neither, prim_union)


def block_witnesses():
    """AU11: the W-ambiguity witness and the first-deviation boundary."""
    n = 0
    q, rho, k, s, G = 5, 2, 3, 1, 12
    p1, p2 = (0, 0, 0, 1, 1), (0, 0, 1, 1, 0)
    need(autocorr(p1) == autocorr(p2), "AU11: W differs")
    v1 = arc_defect(q, rho, k, G, p1, s)
    v2 = arc_defect(q, rho, k, G, p2, s)
    need(v1 != v2, "AU11: same middle value")
    need((v1, v2) == (-2, -1), "AU11: middle values")
    n += 3
    # s = k-q still equals the front polynomial, s = k-q+1 does not
    for q in range(2, 6):
        for rho in range(q):
            for k in range(q + 4, 2 * q + 3):
                M = front_multiplier(q, rho, k)
                for p in words(q):
                    V = cyclic_mul(M, autocorr(p), q)
                    s = k - q
                    need(limit_value(q, rho, k, p, s) == V[s % q],
                         "AU11: s = k-q deviates")
                    n += 1
    q, rho, k, s, p = 3, 1, 7, 5, (0, 1, 1)
    M = front_multiplier(q, rho, k)
    V = cyclic_mul(M, autocorr(p), q)
    need(limit_value(q, rho, k, p, s) != V[s % q],
         "AU11: s = k-q+1 does not deviate")
    n += 1
    return n


def first_nonzero(q, rho, k, p, cap):
    for s in range(1, cap + 1):
        if limit_value(q, rho, k, p, s) != 0:
            return s
    return None


def exact_s0(q, rho, k):
    cap = q + k - 1
    worst = 0
    for p in itertools.product((0, 1), repeat=q):
        if least_period(p) != q:
            continue
        f = first_nonzero(q, rho, k, p, cap)
        need(f is not None, "AU8: primitive word survived the cap")
        worst = max(worst, f)
    return worst


def block_s0():
    """AU8: exact S0(12,2,k) = k-q+2 at k = 30, 42, 54."""
    n = 0
    for k, want in ((30, 20), (42, 32), (54, 44)):
        need(exact_s0(12, 2, k) == want, "AU8: exact S0 pin")
        n += 1
    need(first_nonzero(12, 2, 30, SURVIVOR, 20) == 20,
         "AU8: 403 first nonzero != 20")
    n += 1
    return n


def block_tail_g2():
    """AU9: the tail mechanism of TAIL-G2 at q = 12, rho = 2, k = 42."""
    q, rho, k = 12, 2, 42
    g2 = math.gcd(q, k - rho)
    union = union_words(q, rho, k)
    need(len(union) == 24, "AU9: union count")
    n = 0
    for p in union:
        vals = [limit_value(q, rho, k, p, s) for s in range(k, k + q)]
        need(any(v != 0 for v in vals), "AU9: tail identically zero")
        for i in range(q):
            need(vals[i] == vals[(i + g2) % q], "AU9: tail not g2-periodic")
            n += 1
    return n


# -------------------------------------------------------------------- mutations

def mutations():
    caught = []

    def detect(fn):
        try:
            fn()
        except CheckError:
            caught.append(fn.__name__)

    def wrong_multiplier():
        for q in range(2, 5):
            for rho in range(q):
                for k in range(q + 2, 2 * q + 2):
                    S = k - q - 1
                    if S < 1:
                        continue
                    bad = cyclic_mul(sub(mono(k, q), mono(0, q)),
                                     sub(mono(0, q), mono(rho, q)), q)
                    for p in words(q):
                        V = cyclic_mul(bad, autocorr(p), q)
                        for s in range(1, S + 1):
                            if limit_value(q, rho, k, p, s) != V[s % q]:
                                raise CheckError("wrong multiplier")

    def front_past_range():
        for q in range(3, 6):
            for rho in range(q):
                for k in range(q + 4, 2 * q + 2):
                    s = k - q + 1
                    M = front_multiplier(q, rho, k)
                    for p in words(q):
                        V = cyclic_mul(M, autocorr(p), q)
                        if limit_value(q, rho, k, p, s) != V[s % q]:
                            raise CheckError("front identity past range")

    def census_without_primitivity():
        q, rho, k = 12, 2, 30
        M = front_multiplier(q, rho, k)
        cnt = sum(1 for p in itertools.product((0, 1), repeat=q)
                  if not any(cyclic_mul(M, autocorr(p), q)))
        if cnt != 24:
            raise CheckError("unfiltered census differs")

    def s0_off_by_one():
        if exact_s0(12, 2, 30) != 19:
            raise CheckError("S0 pin off by one")

    def tail_with_g1():
        q, rho, k = 12, 2, 42
        g1 = math.gcd(q, k)
        vals = [limit_value(q, rho, k, SURVIVOR, s) for s in range(k, k + q)]
        if not all(vals[i] == vals[(i + g1) % q] for i in range(q)):
            raise CheckError("tail period with g1 differs")

    for fn in (wrong_multiplier, front_past_range, census_without_primitivity,
               s0_off_by_one, tail_with_g1):
        detect(fn)
    return caught


MUTATION_COUNT = 5

# ------------------------------------------------------------------------ main

PINS = {
    "AU1": 1323,
    "AU2": 15360,
    "AU3": 2064,
    "AU4": 16260,
    "AU5": 11792,
    "AU6": 3448,
    "AU7": 8,
    "AU8": 4,
    "AU9": 288,
    "AU10": (204, 200, 4, 0),
    "AU11": 892,
}

DEEP_PINS = {"AU10": (285, 273, 12, 0)}


def run(timing=False, deep=False):
    got = {}
    for name, fn in (("AU1", block_algebra), ("AU2", block_front_identity),
                     ("AU3", block_front_period), ("AU4", block_tail_identity),
                     ("AU5", block_engines), ("AU6", block_front_zero),
                     ("AU7", block_census), ("AU8", block_s0),
                     ("AU9", block_tail_g2),
                     ("AU10", lambda: block_census_scan(10 if deep else 9)),
                     ("AU11", block_witnesses)):
        t0 = time.time()
        got[name] = fn()
        if timing:
            print("%s: %s checks, %.1fs" % (name, got[name], time.time() - t0),
                  file=sys.stderr)
    pins = PINS if not deep else {**PINS, **DEEP_PINS}
    for name, want in pins.items():
        if want is not None and got[name] != want:
            raise CheckError("pin %s: got %s want %s" % (name, got[name], want))
    return got


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mutate", action="store_true")
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--timing", action="store_true")
    args = ap.parse_args()
    start = time.time()
    try:
        if args.mutate:
            caught = mutations()
            if len(caught) != MUTATION_COUNT:
                print("FAIL x10-o3-kuniform-audit mutate %d/%d %s"
                      % (len(caught), MUTATION_COUNT, " ".join(caught)))
                return 1
            print("OK x10-o3-kuniform-audit mutate %d/%d %s"
                  % (len(caught), MUTATION_COUNT, " ".join(caught)))
            return 0
        got = run(args.timing, args.deep)
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        print("OK x10-o3-kuniform-audit %d %s %.1fs %dMB"
              % (CHECKS, got, time.time() - start, rss // 1024))
        return 0
    except CheckError as exc:
        print("FAIL x10-o3-kuniform-audit: %s" % exc)
        return 1


if __name__ == "__main__":
    sys.exit(main())
