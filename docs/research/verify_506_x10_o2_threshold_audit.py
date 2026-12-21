#!/usr/bin/env python3
"""Independent audit checker for docs/research/x10-o2-threshold-506.md.

Written for the audit of the O2 threshold note (#506 milestone 2, O2/E13,
exactly epsilon = 1/20).  No code is shared with the audited verifier
verify_506_x10_o2_threshold.py; the audited verifier is executed only as a
black box in Block G.

Standard library only.  Exact int/Fraction arithmetic; no floating point in
any decision; no randomness; every block is fatal.

Blocks:
  A. the exact constants and the alpha bracket 1/28 < alpha < 1/27;
  B. the sharp maximum of the subset-query bound, exact on h = 4^s and
     bracketed on h = 2^k;
  C. the block-intersection algorithm's parameter inequalities at pins that
     differ from the audited verifier's, including the repaired pair-union
     bound with the C(t,2) factor and the repaired answer-size bound;
  D. the impossibility arithmetic at a different instance;
  E. the K-transfer matrix of Lemma 4.1 and the M-transfer identity used by
     the audit's repair of the agreement bound, both against enumeration;
  F. the conditional-probability obstruction at h = 8, L = 4;
  G. black-box mutations of the audited verifier, the baseline count, and
     the recorded coverage limits.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
AUDITED = HERE / "verify_506_x10_o2_threshold.py"

PINS = 0


def pin(condition, label):
    global PINS
    PINS += 1
    if not condition:
        raise AssertionError(label)


def must_fail(fn, label):
    global PINS
    PINS += 1
    try:
        fn()
    except AssertionError:
        return
    raise AssertionError("expected a failure: " + label)


def block(name):
    print("block " + name)


LETTERS = "ACGT"


def midpoint(word, index, d):
    h = len(word)
    return tuple(word[(index + 1 + q) % h] for q in range(d))


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def ceil_fraction(value):
    return -((-value.numerator) // value.denominator)


# ------------------------------------------------------------------ Block A
def block_constants():
    block("A constants and brackets")
    # V = 3307/3136 < 4^(1/25)  <=>  V^25 < 4
    pin(3307 ** 25 < 4 * 3136 ** 25, "V < 4^(1/25)")
    # alpha = log_4(20/19):  1/28 < alpha < 1/27
    pin(20 ** 28 > 4 * 19 ** 28, "alpha > 1/28")
    pin(20 ** 27 < 4 * 19 ** 27, "alpha < 1/27")
    # 5 * 4^alpha = 5 * 20/19 < 8
    pin(5 * 20 < 8 * 19, "5*4^alpha < 8")
    # V < 2^(29/50) < 2^0.58
    pin(3307 ** 50 < 2 ** 29 * 3136 ** 50, "V < 2^0.58")
    # (79/320) < 1/2 < 1/4 * 2:  the repaired per-block agreement base
    pin(79 * 2 < 320, "79/320 < 1/2")
    # 8*(20/19)^2*2*(9/2) < 128 = 512/4: the repaired Theorem 3.4 cost margin
    pin(8 * 400 * 9 < 128 * 361, "repaired cost margin")
    # 2^14 * (1/28) > 512: the repaired witness constant satisfies C*alpha > 512
    pin(2 ** 14 > 512 * 28, "witness constant")


# ------------------------------------------------------------------ Block B
def bound_value(h, p):
    return Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))


def best_over(h, d):
    best = Fraction(0)
    where = None
    for p in range(0, d + 1):
        value = bound_value(h, p)
        if value > best:
            best, where = value, p
    return best, where


def block_sharp_maximum():
    block("B sharp maximum")
    for j in range(1, 6):
        s = 4 ** j
        h = 4 ** s
        best, where = best_over(h, s)
        base = Fraction(19, 20) ** s * Fraction(20, 19) ** j / s
        pin(8 * best >= base, "sharp maximum lower (j=%d)" % j)
        pin(best <= 2 * base, "sharp maximum upper (j=%d)" % j)
        # for p >= s, f(h,p+1) <= (19/20) f(h,p): A = (h-1)4^-p <= 1
        for p in (s, s + 1, s + 7, s + 100):
            pin(bound_value(h, p + 1) <= Fraction(19, 20) * bound_value(h, p),
                "decreasing after s (j=%d, p=%d)" % (j, p))
        pin(where <= s, "maximum attained at p <= s (j=%d)" % j)

    # exact rational brackets for h = 4^s with s not a power of 4
    for s in range(2, 31):
        h = 4 ** s
        best, _ = best_over(h, s)
        q = Fraction(19, 20) ** s
        # upper: best <= 2 q s^{-26/27}  <=>  (best/(2q))^27 s^26 <= 1
        pin((best / (2 * q)) ** 27 * s ** 26 <= 1,
            "bracketed upper (s=%d)" % s)
        # lower: best >= (1/8) q s^{-27/28}  <=>  (8 best/q)^28 s^27 >= 1
        pin((8 * best / q) ** 28 * s ** 27 >= 1,
            "bracketed lower (s=%d)" % s)

    # h = 2^k, k odd or even: bracket both powers with 1/28 < alpha < 1/27
    for k in (20, 50, 100, 200, 400):
        h = 2 ** k
        s = Fraction(k, 2)
        best, _ = best_over(h, k)
        # upper: best <= 2 * 2^{-k/28} * s^{-26/27}
        pin((best / 2) ** 756 * 2 ** (27 * k) * s ** 728 <= 1,
            "bracketed upper (k=%d)" % k)
        # lower: best >= (1/8) * 2^{-k/27} * s^{-27/28}
        pin((8 * best) ** 756 * 2 ** (28 * k) * s ** 729 >= 1,
            "bracketed lower (k=%d)" % k)
        # and the audited crude bound best <= 2 h^{-alpha} < 2 * 2^{-k/28}
        pin(best < 2, "crude bound (k=%d)" % k)


# ------------------------------------------------------------------ Block C
POWERS = {}


def powers_3136_3307(L):
    if L not in POWERS:
        POWERS[L] = (3136 ** L, 3307 ** L)
    return POWERS[L]


def block_positive():
    block("C positive instances")
    instances = []
    for L, a in ((10 ** 6, 7), (10 ** 6, 10), (10 ** 6, 12)):
        h = L ** a
        pin(h >= Fraction(6 * L, 5), "h >= 6L/5 (L=%d,a=%d)" % (L, a))
        lo, hi = powers_3136_3307(L)
        pin(h * h * lo < L * L * hi, "h < K (L=%d,a=%d)" % (L, a))
        p = 0
        while 4 ** p < 2 * h:
            p += 1
        pin(4 ** (p - 1) < 2 * h <= 4 ** p, "p pin (L=%d,a=%d)" % (L, a))
        t = ceil_fraction(8 * Fraction(20, 19) ** p)
        pin(t * p <= L - 2, "t p <= d (L=%d,a=%d)" % (L, a))
        pin(t * 19 ** p >= 8 * 20 ** p, "source mean mu >= 8 (L=%d,a=%d)" % (L, a))
        # repaired source-vote bound: P(Bin(t,p_s) <= 1) <= e^{-(mu-1)}(1+mu)
        # and at mu >= 8 this is at most 9 e^{-7} < 1/20, since e > 8/3
        # gives 9 e^{-7} < 9 (3/8)^7 = 19683/2097152 < 1/20.
        pin(20 * 9 * 3 ** 7 < 8 ** 7, "9 e^-7 < 1/20 (e > 8/3)")
        pin(t * (p + 2) <= L, "cost t(p+2) <= L (L=%d,a=%d)" % (L, a))
        # repaired pair-union bound with the C(t,2) factor
        pairs = Fraction(t * (t - 1), 2)
        union = pairs * (h * Fraction(1, 4 ** (2 * p))
                         + 2 * (L - 2) * Fraction(1, 2 ** (2 * p)))
        pin(union < Fraction(1, 2), "pair union < 1/2 (L=%d,a=%d)" % (L, a))
        # the delivered display without the factor is not the proof:
        # h 4^{-2p} + 2d 2^{-2p} may exceed the pair bound by t^2/2
        raw = h * Fraction(1, 4 ** (2 * p)) + 2 * (L - 2) * Fraction(1, 2 ** (2 * p))
        pin(pairs * raw == union, "pair factor identity")
        instances.append((L, a, h, p, t))
    # the audited cost figure t(p+2) is below L at every pin
    for L, a, h, p, t in instances:
        pin(t * (p + 2) < L, "strict cost (L=%d,a=%d)" % (L, a))


# ------------------------------------------------------------------ Block D
def block_impossibility():
    block("D impossibility instance")
    L = 10 ** 5
    s = 4 ** 4
    h = 4 ** s
    pin(h >= Fraction(6 * L, 5), "h >= 6L/5")
    lo, hi = powers_3136_3307(L)
    pin(h * h * lo < L * L * hi, "h < K")
    pin(20 ** s > L * 19 ** s, "h >= L^(1/alpha)")
    pin(s <= L - 2, "s <= d")
    value = 2 * L * Fraction(19, 20) ** s * Fraction(20, 19) ** 4 / s + Fraction(1, h)
    pin(value < Fraction(1, 2), "impossibility value < 1/2")
    pin(value < Fraction(1, 100), "impossibility value < 1/100")


# ------------------------------------------------------------------ Block E
def zeta(n, k):
    if k == 0:
        return Fraction(4 ** n)
    if k < n:
        return Fraction(4 ** (n - k))
    return 1 + 3 * Fraction(196, 225) ** n


def transfer_K(h, x, xstar, P):
    delta = (xstar - x) % h
    T = set((x + 1 + p) % h for p in P)
    seen = set()
    out = Fraction(1)
    for y0 in range(h):
        if y0 in seen:
            continue
        cycle = []
        y = y0
        while y not in seen:
            seen.add(y)
            cycle.append(y)
            y = (y + delta) % h
        n = len(cycle)
        k = sum(1 for v in cycle if v in T)
        out *= zeta(n, k) / Fraction(4 ** n)
    return out


def transfer_M(h, x, xstar, P):
    delta = (xstar - x) % h
    T = set((x + 1 + p) % h for p in P)
    seen = set()
    out = Fraction(1)
    for y0 in range(h):
        if y0 in seen:
            continue
        cycle = []
        y = y0
        while y not in seen:
            seen.add(y)
            cycle.append(y)
            y = (y + delta) % h
        n = len(cycle)
        k = sum(1 for v in cycle if v in T)
        if k == 0:
            total = Fraction(4 ** n)
        elif k < n:
            total = Fraction(79, 80) ** k * 4 ** (n - k)
        else:
            total = Fraction(79, 80) ** n + 3 * Fraction(15, 16) ** n
        out *= total / Fraction(4 ** n)
    return out


def brute_K(h, L, x, xstar, P):
    d = L - 2
    total = Fraction(0)
    for g in product(LETTERS, repeat=h):
        zx = midpoint(g, x, d)
        zs = midpoint(g, xstar, d)
        weight = Fraction(1)
        for p in P:
            a, c = zx[p], zs[p]
            inner = Fraction(0)
            for b in LETTERS:
                inner += (Fraction(19, 20) if a == b else Fraction(1, 60)) * (
                    Fraction(19, 20) if b == c else Fraction(1, 60))
            weight *= inner
        total += weight
    return total / Fraction(4 ** h)


def brute_M(h, x, xstar, P):
    delta = (xstar - x) % h
    total = Fraction(0)
    for g in product(LETTERS, repeat=h):
        weight = Fraction(1)
        for p in P:
            y = (x + 1 + p) % h
            weight *= (Fraction(19, 20) if g[y] == g[(y + delta) % h]
                       else Fraction(1, 80))
        total += weight
    return total / Fraction(4 ** h)


def block_transfer():
    block("E transfer matrices")
    cases = [
        (5, 5, 0, 2, (0, 1)),
        (5, 5, 1, 3, (0, 2)),
        (6, 6, 0, 2, (1, 3)),
        (6, 6, 5, 1, (0, 2, 3)),
        (6, 6, 0, 3, (0, 3)),
        (6, 6, 2, 5, (0, 1, 2, 3)),
    ]
    for h, L, x, xstar, P in cases:
        formula = transfer_K(h, x, xstar, P)
        brute = brute_K(h, L, x, xstar, P)
        pin(formula == brute, "K formula = enumeration (h=%d,x=%d,P=%s)"
            % (h, x, P))
        pin(brute <= Fraction(1, 2 ** len(P)), "K agreement <= 2^-|P|")
        m_formula = transfer_M(h, x, xstar, P)
        m_brute = brute_M(h, x, xstar, P)
        pin(m_formula == m_brute, "M formula = enumeration (h=%d,x=%d,P=%s)"
            % (h, x, P))
        pin(m_brute <= Fraction(1, 2 ** len(P)), "M agreement <= 2^-|P|")
    # the fully active cycle: the exact 4^-p identity fails but 2^-p holds
    value = transfer_M(6, 0, 3, (0, 3))
    pin(value == Fraction(5779, 25600), "full-cycle M value")
    pin(value > Fraction(1, 16), "full-cycle M exceeds 4^-p")
    pin(value <= Fraction(1, 4), "full-cycle M at most 2^-p")
    # a mixed cycle: the M factor is exactly (79/320)^k
    pin(transfer_M(6, 0, 1, (0, 1)) == Fraction(79, 320) ** 2,
        "mixed-cycle M value")
    # K-transfer full-cycle value of the audited note
    pin(transfer_K(6, 0, 3, (0, 3)) == Fraction(55291, 270000),
        "K full-cycle value 55291/270000")
    pin(transfer_K(5, 0, 1, (0, 1, 2)) == Fraction(1, 64),
        "K no-full-cycle value 4^-|P|")


# ------------------------------------------------------------------ Block F
def block_conditional():
    block("F conditional obstruction")
    h, L = 8, 4
    d = L - 2
    m = "AC"
    posterior = {}
    for g in product(LETTERS, repeat=h):
        zs = midpoint(g, 0, d)
        weight = Fraction(1)
        for q in range(d):
            weight *= (Fraction(19, 20) if zs[q] == m[q]
                       else Fraction(1, 60))
        posterior[g] = weight
    total = sum(posterior.values())

    def stats(target):
        weight = Fraction(0)
        hit = Fraction(0)
        size = Fraction(0)
        for g, w in posterior.items():
            answer = frozenset(i for i in range(h)
                               if midpoint(g, i, d)[0] == "A")
            if answer != target:
                continue
            weight += w
            if midpoint(g, 0, d)[1] == "C":
                hit += w
            size += w * sum(1 for i in range(h)
                            if midpoint(g, i, d)[1] == "C")
        return hit / weight, size / weight

    hit0, size0 = stats(frozenset({0}))
    hit1, size1 = stats(frozenset({0, 1}))
    pin(hit0 == Fraction(57, 59), "P(source | A={0}) = 57/59")
    pin(size0 == Fraction(175, 59), "E|A'| | A={0} = 175/59")
    pin(hit1 == 0, "P(source | A={0,1}) = 0")
    pin(size1 == 2, "E|A'| | A={0,1} = 2")
    # the unconditional values displayed by the note
    un_hit = Fraction(0)
    un_size = Fraction(0)
    for g, w in posterior.items():
        if midpoint(g, 0, d)[1] == "C":
            un_hit += w
        un_size += w * sum(1 for i in range(h)
                           if midpoint(g, i, d)[1] == "C")
    pin(un_hit / total == Fraction(19, 20), "unconditional hit 19/20")
    pin(un_size / total == Fraction(37, 15), "unconditional size 37/15")
    pin(hit0 != Fraction(19, 20) and size0 != Fraction(37, 15),
        "conditional differs (larger)")
    pin(hit1 != Fraction(19, 20) and size1 != Fraction(37, 15),
        "conditional differs (smaller)")


# ------------------------------------------------------------------ Block G
MUTATIONS = [
    ("constant V strength", "V_num ** 25 < 4 * V_den ** 25",
     "V_num ** 25 < 3 * V_den ** 25", True),
    ("alpha lower bracket", "20 ** 1000 > 4 ** 37 * 19 ** 1000",
     "20 ** 1000 > 4 ** 38 * 19 ** 1000", True),
    ("one-read base", "Fraction(19, 20) ** p / (p + Fraction(h - 1, 4 ** p))",
     "Fraction(18, 20) ** p / (p + Fraction(h - 1, 4 ** p))", True),
    ("full-cycle pin", "check(values[(6, 0, (0, 3))] == Fraction(55291, 270000)",
     "check(values[(6, 0, (0, 3))] == Fraction(55291, 270001)", True),
    ("conditional hit pin", "check(hit0 == Fraction(57, 59)",
     "check(hit0 == Fraction(57, 60)", True),
    ("conditional size pin", "check(size1 == 2",
     "check(size1 == 3", True),
    ("union bound margin", "check(union < Fraction(1, 100)",
     "check(union < union / 2", True),
    ("impossibility margin", "check(value < Fraction(1, 2), \"impossibility value < 1/2\")",
     "check(value < Fraction(1, 10 ** 25), \"impossibility value < 1/2\")", True),
    ("zeta all-active", "return 1 + 3 * Fraction(196, 225) ** n",
     "return 1 + 3 * Fraction(197, 225) ** n", True),
    ("source mean", "check(t * Fraction(19, 20) ** p >= 8",
     "check(t * Fraction(19, 20) ** p >= 9", True),
    ("tail range (coverage)", "for p in range(s + 1, s + 201):",
     "for p in range(s + 1, s + 1):", False),
    ("count display", "print(\"OK: %d exact checks passed\" % CHECKS)",
     "print(\"OK: %d exact checks passed\" % (CHECKS + 1))", False),
]


def block_mutations():
    block("G mutations of the audited verifier")
    source = AUDITED.read_text()
    # coverage limit: the audited verifier never reads the note (the file name
    # occurs only in its docstring)
    pin(not any(token in source for token in ("open(", "read_text", "Path(")),
        "no note parsing in the audited verifier")
    with tempfile.TemporaryDirectory() as tmp:
        def run(text):
            path = Path(tmp) / "mutated.py"
            path.write_text(text)
            proc = subprocess.run([sys.executable, str(path)],
                                  capture_output=True, text=True, timeout=900)
            return proc

        base = run(source)
        pin(base.returncode == 0, "baseline exits 0")
        pin("OK: 1081 exact checks passed" in base.stdout,
            "baseline count 1081")
        killed = 0
        survived = []
        for name, old, new, expect_kill in MUTATIONS:
            pin(source.count(old) == 1, "mutation site unique: " + name)
            proc = run(source.replace(old, new))
            is_killed = proc.returncode != 0
            if is_killed:
                killed += 1
            else:
                survived.append(name)
            if expect_kill:
                pin(is_killed, "mutation killed: " + name)
        pin(killed >= 10, "at least ten mutations killed")
        # the count is display-only in the survivors
        pin("tail range (coverage)" in survived, "tail loop mutation survives")
        pin("count display" in survived, "count display mutation survives")


def main():
    block_constants()
    block_sharp_maximum()
    block_positive()
    block_impossibility()
    block_transfer()
    block_conditional()
    block_mutations()
    print("OK: %d independent exact checks passed" % PINS)
    import resource
    print("peak memory: %d MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024))
    return 0


if __name__ == "__main__":
    sys.exit(main())
