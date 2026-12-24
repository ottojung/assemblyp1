#!/usr/bin/env python3
"""Finite checks for near-twin-narrow-506.md (#506, exactly epsilon = 1/20).

[A] Lemma D: members of C_506(L) have coprime window multiplicities, and two members that are
    not rotations of each other have different window laws (exhaustive, small lengths).
[B] Lemma S: TV(q_S, q_g) >= lambda / lcm(h, h') and D_B >= lambda^2 / (2 lcm^2) on exact read
    laws (all pairs for small lengths, plus random pairs).
[C] The threshold inequality Pr_P[log(P/Q) <= 1] <= e * sum min(P, Q) (random small laws,
    including product laws).
[D] Constants: the near-twin length condition, the delta split and the read term.
[E] The table phase's rounded contest agrees with the exact sign whenever |Lambda| > 1.
Standard library only; run as python3 -I.
"""
import itertools, math, random, sys
from fractions import Fraction

FAIL = []
COUNT = [0]


def check(ok, msg):
    COUNT[0] += 1
    if not ok:
        FAIL.append(msg)


SIG = "ACGT"
LAM = 14 / 15


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def canon(w):
    return min(rotations(w))


def primitive(w):
    h = len(w)
    return all(not (h % d == 0 and w == w[:d] * (h // d)) for d in range(1, h))


def windows(w, L):
    h = len(w)
    ww = w * (L // h + 2)
    return [ww[i:i + L] for i in range(h)]


def spec(w, L):
    return tuple(sorted(windows(w, L)))


def class_members(L, hmax, alphabet):
    """C_506(L) members (one per rotation class) of length L..hmax over the alphabet, by brute fibres."""
    out = []
    for h in range(L, hmax + 1):
        fib = {}
        for t in itertools.product(alphabet, repeat=h):
            w = "".join(t)
            fib.setdefault(spec(w, L), set()).add(canon(w))
        for s, cls in fib.items():
            if len(cls) == 1:
                w = next(iter(cls))
                if primitive(w):
                    out.append(w)
    return out


def counts(w, L):
    c = {}
    for x in windows(w, L):
        c[x] = c.get(x, 0) + 1
    return c


def wlaw(w, L):
    h = len(w)
    return {x: Fraction(v, h) for x, v in counts(w, L).items()}


def qlaw(w, L):
    """Exact read law as floats over Sigma^L (alphabet ACGT, 5% substitution)."""
    h = len(w)
    ws = windows(w, L)
    q = []
    for y in itertools.product(SIG, repeat=L):
        s = 0.0
        for x in ws:
            mm = sum(1 for a, b in zip(y, x) if a != b)
            s += (19 / 20) ** (L - mm) * (1 / 60) ** mm
        q.append(s / h)
    return q


# ---------------- [A] ----------------
for L, hmax, alph in [(2, 7, "AC"), (2, 5, "ACG"), (3, 8, "AC"), (3, 5, "ACG"), (4, 8, "AC")]:
    mem = class_members(L, hmax, alph)
    laws = {}
    for w in mem:
        c = counts(w, L)
        check(math.gcd(*c.values()) == 1, "A gcd L=%d %s" % (L, w))
        key = tuple(sorted(wlaw(w, L).items()))
        check(key not in laws, "A equal window laws L=%d %s %s" % (L, w, laws.get(key)))
        laws[key] = w
    check(len(mem) > 10, "A nonvacuous L=%d" % L)

# A non-member with gcd > 1 exists, so the gcd step is not vacuous: (AACC)(AC) style example.
check(math.gcd(*counts("ACAC", 2).values()) == 2, "A gcd example")

# ---------------- [B] ----------------
rnd = random.Random(506)
pairs_checked = 0
minratio = float("inf")
for L, hmax, alph in [(2, 6, "AC"), (2, 4, "ACGT"), (3, 6, "AC"), (3, 4, "ACG")]:
    mem = class_members(L, hmax, alph)
    Q = {w: qlaw(w, L) for w in mem}
    allpairs = [(a, b) for i, a in enumerate(mem) for b in mem[i + 1:]]
    if len(allpairs) > 6000:
        allpairs = rnd.sample(allpairs, 6000)
    for a, b in allpairs:
        qa, qb = Q[a], Q[b]
        tv = 0.5 * sum(abs(x - y) for x, y in zip(qa, qb))
        bc = sum(math.sqrt(x * y) for x, y in zip(qa, qb))
        db = -math.log(bc)
        l = len(a) * len(b) // math.gcd(len(a), len(b))
        check(tv >= LAM / l - 1e-12, "B TV %s %s" % (a, b))
        check(db >= LAM ** 2 / (2 * l * l) - 1e-12, "B DB %s %s" % (a, b))
        check(tv <= math.sqrt(max(0.0, 1 - bc * bc)) + 1e-12, "B LeCam %s %s" % (a, b))
        minratio = min(minratio, tv * l / LAM)
        pairs_checked += 1

# ---------------- [C] ----------------
for _ in range(3000):
    k = rnd.randint(2, 6)
    P = [rnd.random() for _ in range(k)]
    Qv = [rnd.random() for _ in range(k)]
    sp, sq = sum(P), sum(Qv)
    P = [x / sp for x in P]
    Qv = [x / sq for x in Qv]
    m = rnd.randint(1, 3)
    Pm, Qm = [1.0], [1.0]
    for _ in range(m):
        Pm = [a * b for a in Pm for b in P]
        Qm = [a * b for a in Qm for b in Qv]
    lhs = sum(p for p, q in zip(Pm, Qm) if p <= math.e * q)
    rhs = math.e * sum(min(p, q) for p, q in zip(Pm, Qm))
    check(lhs <= rhs + 1e-12, "C threshold")

# ---------------- [D] ----------------
cB = math.log(2) / (684 * 45472 / 855)
C = 3e14
kappa = 18.08 / (C * cB)
BLmin = LAM ** 2 / (2 * kappa)
check(abs(BLmin - 1.377e8) / 1.377e8 < 2e-3, "D BL threshold %.4g" % BLmin)
check(abs(LAM ** 2 / 2 - 98 / 225) < 1e-12, "D 98/225")
for k in range(2, 17):
    check(4 * math.e * k <= 2 ** 8, "D delta split k=%d" % k)
check(2 * 3 ** 8 <= 2 * 9 * 1.4e13, "D read term dominated")
# Guard T holds automatically when 4^L L <= (9/4) C c_B B^3 (B >= 3, t >= 3)
for B in [3, 10, 100, 10 ** 4, 10 ** 6]:
    for L in range(2, B + 1 if B < 60 else 60):
        if 4 ** L * L <= (9 / 4) * C * cB * B ** 3:
            n = C * cB * B ** 4 * 3 / L
            check(4 ** L * (B + 1) <= n, "D guard T B=%d L=%d" % (B, L))

# L <= min(3000, 1.5 log2 B + 11) implies 4^L L <= (9/4) C c_B B^3
for B in [3, 7, 50, 1000, 10 ** 5, 10 ** 9, 10 ** 30, 2 ** 2000]:
    lim = min(3000, int(1.5 * math.log2(B) + 11))
    for L in range(2, min(lim, B - 1) + 1):
        check(Fraction(4 ** L * L * 4) <= Fraction(9) * Fraction(C * cB) * B ** 3, "D guard T region B=%d L=%d" % (min(B, 10**9), L))

# ---------------- [E] ----------------
def lhat(q, m):
    # rounded log-likelihood: nearest multiple of 1/(2m), as in a fixed-point table entry
    s = 2 * m  # accuracy 1/(4m) per entry: within Theorem T's 1/(2 n_2)
    return round(math.log(q) * s) / s


for L, alph in [(2, "AC"), (2, "ACG")]:
    mem = class_members(L, 5, alph)
    Q = {w: qlaw(w, L) for w in mem}
    outs = list(itertools.product(SIG, repeat=L))
    for _ in range(400):
        a, b = rnd.sample(mem, 2)
        m = rnd.randint(1, 40)
        ys = rnd.choices(range(len(outs)), weights=Q[a], k=m)
        lam = sum(math.log(Q[a][y]) - math.log(Q[b][y]) for y in ys)
        lh = sum(lhat(Q[a][y], m) - lhat(Q[b][y], m) for y in ys)
        lh_rev = sum(lhat(Q[b][y], m) - lhat(Q[a][y], m) for y in ys)
        check(abs(lh - lam) <= 1 + 1e-9, "E rounding")
        check(abs(lh + lh_rev) < 1e-9, "E antisymmetry")
        if abs(lam) > 1:
            check((lh > 0) == (lam > 0), "E sign")

if FAIL:
    print("FAILED %d of %d checks; first: %s" % (len(FAIL), COUNT[0], FAIL[0]))
    sys.exit(1)
print("OK: %d checks passed (%d pairs in [B], min TV*lcm/lambda = %.3f; BL threshold %.4g)"
      % (COUNT[0], pairs_checked, minratio, BLmin))
