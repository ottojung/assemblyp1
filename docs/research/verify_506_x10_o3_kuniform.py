#!/usr/bin/env python3
"""Exact verifier for x10-o3-kuniform-506.md (#506 milestone 2, eps = 1/20).

Standard library only; exact integers; no randomness; no floating point in
any decision.  Every block returns a value that is compared with PINS (or
DEEP_PINS); a mismatch or a failed semantic assertion raises CheckError and
main returns nonzero.  --mutate runs semantic mutations, each of which must
be detected.

Engines
  eid_band    : the audited E-ID-BAND decomposition of E_s at a limit
                instance d = q, m = G+q, G = rho (mod q), 0 <= s <= G-q.
  two_arc     : a from-scratch two-arc word engine (builds S = w+v+z and
                T = w+w and counts circular 11-pairs); it shares no code
                with eid_band and is cross-checked against it.
  front_poly  : V = (x^k-1)(1-x^(rho-k)) W mod (x^q-1), W = autocorrelation.
  tail_poly   : T = x^(rho-k)(x^k-1)^2 W mod (x^q-1).
"""

import argparse
import itertools
import math
import sys


class CheckError(Exception):
    pass


# ---------------------------------------------------------------- utilities

def ring_mul(A, B, q):
    C = [0] * q
    for i, ai in enumerate(A):
        if ai:
            for j, bj in enumerate(B):
                if bj:
                    C[(i + j) % q] += ai * bj
    return C


def monomial(e, q, c=1):
    A = [0] * q
    A[e % q] += c
    return A


def word_autocorr(p):
    q = len(p)
    return [sum(p[c] * p[(c + s) % q] for c in range(q)) for s in range(q)]


def minperiod(p):
    q = len(p)
    for g in range(1, q + 1):
        if q % g == 0 and all(p[i] == p[i % g] for i in range(q)):
            return g
    return q


def front_multiplier(q, rho, k):
    one = monomial(0, q)
    a = monomial(k, q)
    aminv = monomial(-k, q)
    b = monomial(rho, q)
    am1 = [a[i] - one[i] for i in range(q)]
    one_ba = [one[i] - ring_mul(b, aminv, q)[i] for i in range(q)]
    return ring_mul(am1, one_ba, q)


def tail_multiplier(q, rho, k):
    one = monomial(0, q)
    a = monomial(k, q)
    am1 = [a[i] - one[i] for i in range(q)]
    return ring_mul(monomial(rho - k, q), ring_mul(am1, am1, q), q)


# ------------------------------------------------------------------ engines

def eid_band(q, rho, k, G, p, s):
    """Audited E-ID-BAND value of E_s at a limit instance (d = q)."""
    pp = lambda t: p[t % q]
    F = lambda a: pp(a + k) - pp(a)
    H = lambda a: pp(a + k - rho) - pp(a)
    De = lambda a: pp(a + rho) - pp(a)
    A = G - k
    e = lambda x: F(x) if x < A else H(x)
    B = sum(e(x) * e(x + s + q) for x in range(G - s - q)) \
        - sum(e(x) * e(x + s) for x in range(G - s))
    C2 = sum(De(j) * e(s + j) for j in range(q))
    C3 = -sum(De(j) * e(G - s - q + j) for j in range(q))
    return B + C2 + C3


def two_arc(q, rho, k, G, p, s):
    """E_s = D_(s+q) - D_s from the two-arc words, built from scratch."""
    m = G + q
    w = [p[x % q] for x in range(m)]
    P = w[:G]
    v = w[G:m]
    z = [P[(x + k) % G] for x in range(G)]
    S = w + v + z
    T = w + w
    n2 = 2 * m

    def n11(W, lag):
        return sum(W[x] * W[(x + lag) % n2] for x in range(n2))

    return n11(S, (s + q) % n2) - n11(S, s % n2) \
        - n11(T, (s + q) % n2) + n11(T, s % n2)


def first_nonzero(q, rho, k, p, cap):
    """Least 1 <= s <= cap with L_s(p) != 0, or None."""
    for s in range(1, cap + 1):
        G = s + q + k
        G += (rho - G) % q
        if eid_band(q, rho, k, G, p, s) != 0:
            return s
    return None


def exact_S0(q, rho, k):
    """Exact S0 by definition, capped at the proved bound q+k-1."""
    cap = q + k - 1
    best = 0
    for p in itertools.product((0, 1), repeat=q):
        if minperiod(p) != q:
            continue
        f = first_nonzero(q, rho, k, p, cap)
        if f is None:
            raise CheckError("H: primitive word with no nonzero up to the cap")
        best = max(best, f)
    return best


# ------------------------------------------------------------------- blocks

def block_A():
    """Theorem FRONT-POLY: definitional check via E-ID-BAND."""
    n = 0
    for q in range(2, 7):
        words = list(itertools.product((0, 1), repeat=q))
        Ws = [word_autocorr(p) for p in words]
        for rho in range(q):
            for k in range(q + 2, 2 * q + 3):
                S = k - q - 1
                if S < 1:
                    continue
                G = S + q + k
                G += (rho - G) % q
                Mf = front_multiplier(q, rho, k)
                for p, W in zip(words, Ws):
                    V = ring_mul(Mf, W, q)
                    for s in range(1, S + 1):
                        if eid_band(q, rho, k, G, p, s) != V[s % q]:
                            raise CheckError("A: front identity failed")
                        n += 1
    return n


def block_B():
    """Corollary FRONT-PERIOD: L_(s+q) = L_s inside the front range."""
    n = 0
    for q in range(2, 6):
        words = list(itertools.product((0, 1), repeat=q))
        for rho in range(q):
            for k in range(2 * q + 2, 3 * q + 1):
                for s in range(1, k - 2 * q):
                    G = s + 2 * q + k
                    G += (rho - G) % q
                    for p in words:
                        if eid_band(q, rho, k, G, p, s) \
                                != eid_band(q, rho, k, G, p, s + q):
                            raise CheckError("B: front period failed")
                        n += 1
    return n


def block_T():
    """The tail identity T_s = [x^s] x^(rho-k)(x^k-1)^2 W, definitionally."""
    n = 0
    for q in range(2, 7):
        words = list(itertools.product((0, 1), repeat=q))
        Ws = [word_autocorr(p) for p in words]
        for rho in range(q):
            for k in range(1, 2 * q + 2):
                G = 2 * q + k + q
                G += (rho - G) % q
                Mt = tail_multiplier(q, rho, k)
                for p, W in zip(words, Ws):
                    T = ring_mul(Mt, W, q)
                    for s in range(k, G - q - k + 1):
                        if eid_band(q, rho, k, G, p, s) != T[s % q]:
                            raise CheckError("T: tail identity failed")
                        n += 1
    return n


def block_C(deep):
    """Census of primitive words with a vanishing full front period.

    Returns (pairs, divisor_pairs, neither_pairs, primitive_union_words).
    """
    pairs = div = neither = prim_union = 0
    qmax = 9 if not deep else 10
    for q in range(2, qmax + 1):
        words = list(itertools.product((0, 1), repeat=q))
        Ws = [word_autocorr(p) for p in words]
        mps = [minperiod(p) for p in words]
        for rho in range(q):
            for k in range(2 * q + 1, 3 * q + 1):
                if k % q == 0 or (k - rho) % q == 0:
                    continue
                g1 = math.gcd(q, k)
                g2 = math.gcd(q, k - rho)
                Mf = front_multiplier(q, rho, k)
                cnt = 0
                for W, mp in zip(Ws, mps):
                    if mp == q and not any(ring_mul(Mf, W, q)):
                        cnt += 1
                pairs += 1
                if g1 % g2 == 0 or g2 % g1 == 0:
                    div += 1
                    if cnt:
                        raise CheckError("C: primitive union word with g1|g2 or g2|g1")
                else:
                    neither += 1
                    prim_union += cnt
    return (pairs, div, neither, prim_union)


def block_C12():
    """The q = 12 pins: primitive union words exist at the refuted pairs."""
    pins = {(2, 30): 24, (2, 32): 24, (10, 28): 24}
    n = 0
    q = 12
    words = list(itertools.product((0, 1), repeat=q))
    Ws = [word_autocorr(p) for p in words]
    mps = [minperiod(p) for p in words]
    for (rho, k), want in pins.items():
        Mf = front_multiplier(q, rho, k)
        surv = [p for p, W, mp in zip(words, Ws, mps)
                if mp == q and not any(ring_mul(Mf, W, q))]
        if len(surv) != want:
            raise CheckError("C12: union count")
        n += 1
    # a non-orbit pair with divisibility has none
    for rho, k in ((4, 30), (8, 30), (6, 20)):
        Mf = front_multiplier(q, rho, k)
        cnt = sum(1 for W, mp in zip(Ws, mps)
                  if mp == q and not any(ring_mul(Mf, W, q)))
        if cnt != 0:
            raise CheckError("C12: divisor pair has a primitive union word")
        n += 1
    return n


UNION_WORD = (0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1)   # 403


def block_D():
    """The survivor family: first nonzero lag is k-q+2 at four k values."""
    q, rho = 12, 2
    pins = {30: 20, 42: 32, 54: 44, 66: 56}
    n = 0
    for k, want in pins.items():
        if first_nonzero(q, rho, k, UNION_WORD, want + 2) != want:
            raise CheckError("D: first nonzero")
        n += 1
    if minperiod(UNION_WORD) != q:
        raise CheckError("D: primitivity")
    # at k = 42: zero at s = 31, nonzero at s = 32
    G = 32 + q + 42
    G += (rho - G) % q
    if eid_band(q, rho, 42, G, UNION_WORD, 31) != 0:
        raise CheckError("D: survives s=31")
    if eid_band(q, rho, 42, G, UNION_WORD, 32) == 0:
        raise CheckError("D: dies at s=32")
    n += 2
    return n


def block_E():
    """Tail periodicity on the union words: T is g2-periodic and nonzero."""
    q, rho, k = 12, 2, 42
    g2 = math.gcd(q, k - rho)
    words = list(itertools.product((0, 1), repeat=q))
    Ws = [word_autocorr(p) for p in words]
    mps = [minperiod(p) for p in words]
    Mf = front_multiplier(q, rho, k)
    union = [p for p, W, mp in zip(words, Ws, mps)
             if mp == q and not any(ring_mul(Mf, W, q))]
    if len(union) != 24:
        raise CheckError("E: union count")
    n = 0
    for p in union:
        vals = []
        for i in range(q):
            s = k + i
            G = s + q + k
            G += (rho - G) % q
            vals.append(eid_band(q, rho, k, G, p, s))
        if all(v == 0 for v in vals):
            raise CheckError("E: T identically zero on a primitive word")
        for i in range(q):
            if vals[i] != vals[(i + g2) % q]:
                raise CheckError("E: T not g2-periodic")
            n += 1
    return n


def block_F():
    """Cross-check: two-arc engine against E-ID-BAND."""
    n = 0
    for q in range(2, 5):
        words = list(itertools.product((0, 1), repeat=q))
        for rho in range(q):
            for k in range(1, 2 * q + 1):
                G = 5 * q + rho
                for p in words:
                    for s in range(0, G - q + 1):
                        if two_arc(q, rho, k, G, p, s) != eid_band(q, rho, k, G, p, s):
                            raise CheckError("F: engine mismatch")
                        n += 1
    return n


def block_G():
    """The middle range is not a function of W: pinned witness pair."""
    q, rho, k, s, G = 5, 2, 3, 1, 12
    p1, p2 = (0, 0, 0, 1, 1), (0, 0, 1, 1, 0)
    if word_autocorr(p1) != word_autocorr(p2):
        raise CheckError("G: W not equal")
    v1 = eid_band(q, rho, k, G, p1, s)
    v2 = eid_band(q, rho, k, G, p2, s)
    if v1 == v2:
        raise CheckError("G: same value")
    return (v1, v2)


def block_H():
    """Exact S0 at q = 12, rho = 2 beyond 3q: (20, 32, 44)."""
    return (exact_S0(12, 2, 30), exact_S0(12, 2, 42), exact_S0(12, 2, 54))


# ----------------------------------------------------------------- mutations

def mutations():
    """Each mutation is a variant computation; it is detected when the
    variant violates a pinned truth (and then raises CheckError)."""
    out = []

    def detect(name, fn):
        try:
            fn()
        except CheckError:
            out.append(name)

    # m1: wrong front multiplier (1-b) instead of (1-b a^-1)
    def m1():
        for q in range(2, 5):
            words = list(itertools.product((0, 1), repeat=q))
            for rho in range(q):
                for k in range(q + 2, 2 * q + 2):
                    S = k - q - 1
                    if S < 1:
                        continue
                    G = S + q + k
                    G += (rho - G) % q
                    one = monomial(0, q)
                    am1 = [monomial(k, q)[i] - one[i] for i in range(q)]
                    bm1 = [one[i] - monomial(rho, q)[i] for i in range(q)]
                    Mw = ring_mul(am1, bm1, q)
                    for p in words:
                        V = ring_mul(Mw, word_autocorr(p), q)
                        for s in range(1, S + 1):
                            if eid_band(q, rho, k, G, p, s) != V[s % q]:
                                raise CheckError("m1 detected")

    # m2: front identity used two lags past its range (s = k-q+1; the first
    # deviation is at k-q+1, witness (q,rho,k,s,p) = (3,1,7,5,(0,1,1)))
    def m2():
        for q in range(3, 6):
            words = list(itertools.product((0, 1), repeat=q))
            for rho in range(q):
                for k in range(q + 4, 2 * q + 2):
                    s = k - q + 1
                    G = s + q + k
                    G += (rho - G) % q
                    Mf = front_multiplier(q, rho, k)
                    for p in words:
                        V = ring_mul(Mf, word_autocorr(p), q)
                        if eid_band(q, rho, k, G, p, s) != V[s % q]:
                            raise CheckError("m2 detected")

    # m3: the union census without the primitivity filter at q = 12
    def m3():
        q, rho, k = 12, 2, 30
        Mf = front_multiplier(q, rho, k)
        cnt = sum(1 for p in itertools.product((0, 1), repeat=q)
                  if not any(ring_mul(Mf, word_autocorr(p), q)))
        if cnt != 24:
            raise CheckError("m3 detected")

    # m4: the survivor pin with the wrong cap value (off by one)
    def m4():
        if first_nonzero(12, 2, 42, UNION_WORD, 33) != 31:
            raise CheckError("m4 detected")

    # m5: the tail period checked with g1 instead of g2
    def m5():
        q, rho, k = 12, 2, 42
        g1 = math.gcd(q, k)
        vals = []
        for i in range(q):
            s = k + i
            G = s + q + k
            G += (rho - G) % q
            vals.append(eid_band(q, rho, k, G, UNION_WORD, s))
        if not all(vals[i] == vals[(i + g1) % q] for i in range(q)):
            raise CheckError("m5 detected")

    # m6: sign flip in the two-arc E
    def m6():
        q, rho, k, G = 3, 1, 2, 17
        for p in itertools.product((0, 1), repeat=q):
            for s in range(0, G - q + 1):
                m = G + q
                w = [p[x % q] for x in range(m)]
                P = w[:G]
                v = w[G:m]
                z = [P[(x + k) % G] for x in range(G)]
                S = w + v + z
                T = w + w
                n2 = 2 * m
                n11 = lambda W, lag: sum(W[x] * W[(x + lag) % n2] for x in range(n2))
                bad = n11(S, (s + q) % n2) + n11(S, s % n2) \
                    - n11(T, (s + q) % n2) - n11(T, s % n2)
                if bad != two_arc(q, rho, k, G, p, s):
                    raise CheckError("m6 detected")

    # m7: the union count with the tail multiplier at a refuted pair
    def m7():
        q, rho, k = 12, 2, 30
        Mt = tail_multiplier(q, rho, k)
        cnt = sum(1 for p in itertools.product((0, 1), repeat=q)
                  if minperiod(p) == q
                  and not any(ring_mul(Mt, word_autocorr(p), q)))
        if cnt != 24:
            raise CheckError("m7 detected")

    for name, fn in (("m1", m1), ("m2", m2), ("m3", m3), ("m4", m4),
                     ("m5", m5), ("m6", m6), ("m7", m7)):
        detect(name, fn)
    return out


# --------------------------------------------------------------------- main

PINS = {
    "A": 15360,
    "B": 2064,
    "T": 58692,
    "C": (204, 200, 4, 0),
    "C12": 6,
    "D": 6,
    "E": 288,
    "F": 11792,
    "G": (-2, -1),
    "H": (20, 32, 44),
}

DEEP_PINS = {"C": (285, 273, 12, 0)}


def run(deep):
    got = {}
    got["A"] = block_A()
    got["B"] = block_B()
    got["T"] = block_T()
    got["C"] = block_C(deep)
    got["C12"] = block_C12()
    got["D"] = block_D()
    got["E"] = block_E()
    got["F"] = block_F()
    got["G"] = block_G()
    got["H"] = block_H()
    pins = PINS if not deep else {**PINS, **DEEP_PINS}
    for name, want in pins.items():
        if want is not None and got[name] != want:
            raise CheckError(f"pin {name}: got {got[name]} want {want}")
    return got


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--deep", action="store_true")
    ap.add_argument("--mutate", action="store_true")
    args = ap.parse_args()
    tag = "deep" if args.deep else "default"
    try:
        if args.mutate:
            caught = mutations()
            if len(caught) != 7:
                print(f"FAIL x10-o3-kuniform mutate {len(caught)}/7 {' '.join(caught)}")
                return 1
            print(f"OK x10-o3-kuniform mutate {len(caught)}/7 {' '.join(caught)}")
            return 0
        got = run(args.deep)
        total = sum(v if isinstance(v, int) else 0 for v in got.values())
        print(f"OK x10-o3-kuniform {tag} {total} {got}")
        return 0
    except CheckError as exc:
        print(f"FAIL x10-o3-kuniform {tag}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
