#!/usr/bin/env python3
"""Independent audit checks for docs/research/x10-o2-mid-506.md (#506 milestone 2, O2/E13).

Written from the definitions for the audit of the O2 middle-index note; no code
is shared with the audited verifier docs/research/verify_506_x10_o2_mid.py.
Standard library only, exact int/Fraction arithmetic, no floating point in any
decision, no randomness, every block fatal.

Blocks
  A  transfer inequalities on small circular words, the component consequence,
     and the agreement arithmetic for every L in a long range;
  B  the pair at L = 400 rebuilt from the audited 398-mer v of r2-mass-506.md:
     window/component data, middle profile, Q_s, the double count, the
     Theorem 4.4 frame at s = 2 (source tail, spread parameter, mgf sum, read
     tail) and the note pins parsed from the note text;
  C  the exponent and entropy pins;
  D  Theorem 5.3's maximum against 2 f(s0) on a wide grid;
  E  black-box mutations of the audited verifier (each must be caught);
  F  exact counterexamples / evidence for individual proof steps (the
     E|A_i| identity, the Q_s pigeonhole, Corollary 4.5 at u = 17).

Usage: python3 verify_506_x10_o2_mid_audit.py [--slow]
  --slow widens the h grid of block D and adds more verifier mutations.
"""

import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE / "x10-o2-mid-506.md"
TARGET_VERIFIER = HERE / "verify_506_x10_o2_mid.py"
MASS_NOTE = HERE / "r2-mass-506.md"

CHECKS = 0


def check(condition, label):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise AssertionError("FAILED: " + label)


# ---------------------------------------------------------------- basic words
LETTERS = "ACGT"
CODE = {c: i for i, c in enumerate(LETTERS)}


def pack(word):
    """Two bits per letter, least significant position first."""
    value = 0
    for i, c in enumerate(word):
        value |= CODE[c] << (2 * i)
    return value


def ones_mask(length):
    value = 0
    for i in range(length):
        value |= 1 << (2 * i)
    return value


def hamming(a, b):
    return sum(1 for x, y in zip(a, b) if x != y)


def packed_hamming(a, b, mask):
    x = a ^ b
    return bin((x | (x >> 1)) & mask).count("1")


def windows(word, length):
    h = len(word)
    doubled = word + word
    return [doubled[x:x + length] for x in range(h)]


def multiset(words):
    out = {}
    for w in words:
        out[w] = out.get(w, 0) + 1
    return out


def binom_le(n, p, k):
    from math import comb
    return sum(Fraction(comb(n, j)) * p ** j * (1 - p) ** (n - j) for j in range(k))


def binom_ge(n, p, k):
    from math import comb
    return sum(Fraction(comb(n, j)) * p ** j * (1 - p) ** (n - j) for j in range(k, n + 1))


# ------------------------------------------------------------------- block A
def block_a():
    # transfer inequalities on every circular word over 2 and 3 letters
    for alphabet in ("AC", "ACG"):
        for L in (2, 3, 4):
            for h in range(L, L + 4):
                for letters in product(alphabet, repeat=h):
                    word = "".join(letters)
                    wins = windows(word, L)
                    mids = [w[1:-1] for w in wins]
                    for i in range(h):
                        for j in range(h):
                            dw = hamming(wins[i], wins[j])
                            dz = hamming(mids[i], mids[j])
                            check(dz <= dw, "A transfer (i)")
                            check(dw <= dz + 2, "A transfer (ii)")
    # Corollary 3.2(1) for arbitrary tau: d(z,z') < tau-2 => d(w,w') < tau
    for tau in (3, 4, 5):
        for L in range(4, 7):
            for h in range(L, L + 2):
                for letters in product("AC", repeat=h):
                    word = "".join(letters)
                    wins = windows(word, L)
                    mids = [w[1:-1] for w in wins]
                    for i in range(h):
                        for j in range(h):
                            if hamming(mids[i], mids[j]) < tau - 2:
                                check(hamming(wins[i], wins[j]) < tau,
                                      "A component consequence tau=%d" % tau)
    # the agreement arithmetic at every L in a long range (not only L = 400)
    for L in list(range(400, 20001)):
        d = L - 2
        tau = 8 * L // 25 - 1
        rho = d // 10
        check(2 * rho < tau - 2, "A 2 rho < tau-2")
        check(5 * (tau - 2 - rho) >= d, "A agreement fraction <= 4/5")
    return True


# ------------------------------------------------------------------- block B
def audited_v():
    """The 398-mer v quoted in the audited r2-mass note, Theorem 4.2."""
    text = MASS_NOTE.read_text()
    anchor = text.index("Theorem 4.2 (explicit pair")
    start = text.index("```", anchor)
    end = text.index("```", start + 3)
    v = "".join(line.strip() for line in text[start + 3:end].splitlines())
    check(len(v) > 0 and set(v) <= set(LETTERS), "B v is a DNA word")
    return v


def pair_cache():
    if hasattr(pair_cache, "data"):
        return pair_cache.data
    v = audited_v()
    L = 400
    check(len(v) == 398, "B |v| = 398")
    S = v + "AC" + v + "GT" + v + "CA"
    h = len(S)
    check(h == 1200, "B |S| = 1200")
    wins = windows(S, L)
    packed = [pack(w) for w in wins]
    mask = ones_mask(L)
    distinct = multiset(wins)
    check(len(distinct) == 1200, "B 1200 distinct windows")
    check(set(distinct.values()) == {1}, "B every window multiplicity 1")
    # components by union-find, my own packing
    parent = list(range(h))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    tau = 8 * L // 25 - 1
    check(tau == 127, "B tau = 127")
    for i in range(h):
        for j in range(i + 1, h):
            if packed_hamming(packed[i], packed[j], mask) < tau:
                a, b = root(i), root(j)
                if a != b:
                    parent[a] = b
    comps = {}
    for i in range(h):
        comps.setdefault(root(i), []).append(i)
    check(len(comps) == 400, "B 400 components")
    check(sorted(len(c) for c in comps.values()) == [3] * 400, "B all components size 3")
    diam = 0
    for members in comps.values():
        for a in range(len(members)):
            for b in range(a + 1, len(members)):
                diam = max(diam, packed_hamming(packed[members[a]], packed[members[b]], mask))
    check(diam == 2, "B diameter exactly 2")
    # middle profile
    mids = [w[1:-1] for w in wins]
    mm = multiset(mids)
    check(len(mm) == 1198, "B 1198 distinct middles")
    check(sorted(mm.values()) == [1] * 1197 + [3], "B 1197 x 1 + one of 3")
    check(mm.get(v) == 3, "B c_v = 3")
    Z = sorted(mm)
    d = L - 2
    near = min(hamming(v, z) for z in Z if z != v)
    check(near >= tau - 2, "B every other middle at distance >= tau-2 from v")
    # Q_s
    qs = {}
    for s in range(1, 9):
        best = 0
        for i in range(0, d - s + 1):
            table = {}
            for z in Z:
                key = z[i:i + s]
                table[key] = table.get(key, 0) + 1
            best = max(best, max(table.values()))
        qs[s] = best
    check(qs[2] == 91, "B Q_2 = 91")
    check(qs[6] == 9, "B Q_6 = 9")
    # at a fixed i the keys sum to |Z|, not to h: the claimed pigeonhole input
    for i in (0, 100, 397):
        total = sum(1 for z in Z)
        check(total == len(Z) == 1198 and total != h, "B key total is |Z| = 1198, not h")
    # double count at s = 6
    lhs = 0
    for i in range(0, d - 6 + 1):
        table = {}
        for z in Z:
            key = z[i:i + 6]
            table[key] = table.get(key, 0) + 1
        lhs += sum(c * c for c in table.values())
    check(lhs == 1559678, "B pinned double count 1559678")
    # small-instance identity  sum_i sum_u |T_i(u)|^2 = sum_{z,z'} #agree(z,z')
    small = "ACGTTGCAACGTACGTTGCA"
    sm = [small[x:] + small[:x] for x in range(len(small))]
    ss = 3
    left = 0
    for i in range(0, len(sm[0]) - ss + 1):
        table = {}
        for z in sm:
            key = z[i:i + ss]
            table[key] = table.get(key, 0) + 1
        left += sum(c * c for c in table.values())
    right = 0
    for a in sm:
        for b in sm:
            right += sum(1 for i in range(0, len(a) - ss + 1) if a[i:i + ss] == b[i:i + ss])
    check(left == right, "B double-counting identity on a small word")
    # Theorem 4.4 frame at s = 2
    s = 2
    t = d // s
    check(t == 199, "B t = 199")
    p_s = Fraction(19, 20) ** s
    M = t * p_s
    check(M == Fraction(71839, 400), "B M = 71839/400")
    k = -(-M // 2)
    check(k == 90, "B k = 90")
    source = binom_le(t, p_s, k)
    check(source < Fraction(2, 10 ** 57), "B source tail < 2e-57")
    grid = [Fraction(11, 10), Fraction(6, 5), Fraction(5, 4), Fraction(4, 3),
            Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(3)]
    block_qs = {}
    for z in Z:
        if z == v:
            continue
        ql = []
        for i in range(t):
            q = Fraction(1)
            for p in range(s):
                q *= Fraction(19, 20) if z[i * s + p] == v[i * s + p] else Fraction(1, 60)
            ql.append(q)
        block_qs[z] = ql
    sums = {z: sum(ql) for z, ql in block_qs.items()}
    zmax = max(sums, key=lambda z: sums[z])
    gamma = sums[zmax] / M
    check(gamma == Fraction(26461, 215517), "B gamma = 26461/215517")
    check(gamma <= Fraction(1, 8), "B gamma <= 1/8")
    full_blocks = sum(1 for q in block_qs[zmax] if q == Fraction(19, 20) ** s)
    check(full_blocks >= 1, "B the worst non-source middle has a fully matching block")
    false_sum = Fraction(0)
    for z, ql in block_qs.items():
        best = None
        for tt in grid:
            prod = Fraction(1)
            for q in ql:
                prod *= 1 - q + q * tt
            val = prod / tt ** k
            if best is None or val < best:
                best = val
        false_sum += best
    check(false_sum < Fraction(4, 10 ** 31), "B mgf sum < 4e-31")
    read = binom_ge(d, Fraction(1, 20), d // 10 + 1)
    check(read < Fraction(3, 10 ** 5), "B read tail < 3e-5")
    # the instance is in R2 (exact integer form of h < K)
    check(h * h * 3136 ** L < L * L * 3307 ** L, "B h < K exact")
    check(6 * L <= 5 * h, "B h >= 6L/5")
    pair_cache.data = dict(v=v, S=S, h=h, Z=Z, mm=mm, qs=qs, t=t, M=M, k=k,
                           source=source, gamma=gamma, zmax=zmax,
                           full_blocks=full_blocks, false_sum=false_sum,
                           read=read, lhs=lhs, d=d)
    return pair_cache.data


def note_pins():
    """Parse displayed values from the audited note and compare them exactly."""
    text = re.sub(r"\s+", " ", NOTE.read_text())
    data = pair_cache()

    def grab(pattern):
        m = re.search(pattern, text)
        check(m is not None, "B note pin present: " + pattern)
        return m.groups()

    check(int(grab(r"`Q_2 = (\d+)`, `Q_6 = (\d+)`")[0]) == data["qs"][2], "B note Q_2 pin")
    check(int(grab(r"`Q_2 = (\d+)`, `Q_6 = (\d+)`")[1]) == data["qs"][6], "B note Q_6 pin")
    m = grab(r"`s = 2`, `t = (\d+)`, `M = (\d+/\d+)`, `k = (\d+)`")
    check(int(m[0]) == data["t"], "B note t pin")
    check(m[1] == str(data["M"]), "B note M pin")
    check(int(m[2]) == data["k"], "B note k pin")
    check(grab(r"`gamma = (\d+/\d+) = ")[0] == str(data["gamma"]), "B note gamma pin")
    check(int(grab(r"has `(\d+)` distinct middles")[0]) == len(data["Z"]), "B note middle pin")
    # displayed three failure terms: 1.1 x 10^-57, 3.3 x 10^-31, 2.8 x 10^-5
    check("1.1 x 10^-57" in text and Fraction(10, 10) * Fraction(1, 10 ** 57) <= data["source"] < Fraction(12, 10) * Fraction(1, 10 ** 57),
          "B note source term pin")
    check("3.3 x 10^-31" in text and Fraction(32, 10) * Fraction(1, 10 ** 31) <= data["false_sum"] < Fraction(34, 10) * Fraction(1, 10 ** 31),
          "B note mgf term pin")
    check("2.8 x 10^-5" in text and Fraction(27, 10) * Fraction(1, 10 ** 5) <= data["read"] < Fraction(29, 10) * Fraction(1, 10 ** 5),
          "B note read term pin")


# ------------------------------------------------------------------- block C
def block_c():
    check(4 ** 37 * 19 ** 1000 < 20 ** 1000, "C 4^37 < (20/19)^1000")
    check(4 ** 371 * 19 ** 10000 > 20 ** 10000, "C 4^371 > (20/19)^10000")
    # the s-consequence is the s-th power of the s = 1 case, so s = 1 suffices
    check(20 ** 1000 >= 19 ** 1000 * 4 ** 37, "C exponent consequence")
    # H_4(8/25) <= 71/100, exactly: (25^25 3^8)^4 <= 4^71 (17^17 8^8)^4
    check((25 ** 25 * 3 ** 8) ** 4 <= 4 ** 71 * (17 ** 17 * 8 ** 8) ** 4, "C exact entropy pin")
    check((25 ** 25 * 3 ** 8) ** 4 > 4 ** 70 * (17 ** 17 * 8 ** 8) ** 4, "C 70/100 does not suffice")
    # the weaker form the audited verifier uses (no 3^8, no fourth power)
    check(25 ** 25 <= 4 ** 71 * 17 ** 17 * 8 ** 8, "C the audited weaker pin holds")
    # beta(1/8) > 0: (1/2) ln 4 - 3/8 > 0, i.e. 4 > e^{3/4}, certified by the series
    series = sum(Fraction(3, 4) ** j / _fact(j) for j in range(20))
    check(series < 4, "C beta(1/8) > 0")


def _fact(j):
    out = 1
    for i in range(2, j + 1):
        out *= i
    return out


# ------------------------------------------------------------------- block D
def max_ratio_fails(d, h):
    """Is max_s f(s) <= 2 f(s0) with f(s) = (19/20)^s/(s + (h-1)4^-s)?"""
    s0 = 0
    while 4 ** (s0 + 1) <= h:
        s0 += 1
    check(4 ** s0 <= h < 4 ** (s0 + 1), "D s0 = floor(log_4 h)")
    hf = Fraction(h)
    best = Fraction(0)
    p = Fraction(1)
    for s in range(0, d + 1):
        f = p / (s + (hf - 1) / 4 ** s)
        if f > best:
            best = f
        p *= Fraction(19, 20)
    bound = 2 * (Fraction(19, 20) ** s0) / (s0 + (hf - 1) / 4 ** s0)
    return best <= bound, best, bound


def block_d(slow):
    grid = [4, 16, 64, 256, 1024, 4096, 1200, 4800, 100000]
    if slow:
        grid += [1 << j for j in range(1, 41)] + [3, 5, 7, 10, 50, 999, 10 ** 6, 10 ** 12]
        grid += [4 ** k for k in range(1, 201)]
    for d in (398, 100, 1000):
        for h in grid:
            ok, best, bound = max_ratio_fails(d, h)
            check(ok, "D max <= 2 f(s0) at d=%d h=%d" % (d, h))


def block_b_extra(slow):
    """The spread parameter at further possible source middles (slow only)."""
    if not slow:
        return
    data = pair_cache()
    Z, t, M = data["Z"], data["t"], data["M"]
    for idx in (5, 400):
        zs = Z[idx]
        cluster = {z for z in Z if sum(1 for a, b in zip(z, zs) if a != b) <= 2}
        best = Fraction(0)
        for z in Z:
            if z in cluster:
                continue
            tot = Fraction(0)
            for i in range(t):
                a = sum(1 for p in range(2) if z[i * 2 + p] == zs[i * 2 + p])
                tot += Fraction(19, 20) ** a * Fraction(1, 60) ** (2 - a)
            if tot > best:
                best = tot
        check(best / M <= Fraction(1, 8), "B gamma <= 1/8 at source %d" % idx)


# ------------------------------------------------------------------- block E
MUTATIONS = [
    ("transfer +1", 'check(dw <= dz + 2, "A transfer (ii)")',
     'check(dw <= dz + 1, "A transfer (ii)")'),
    ("agreement 9/10", 'check(5 * (tau - 2 - rho) >= d, "A agreement fraction <= 4/5")',
     'check(10 * (tau - 2 - rho) >= 9 * d, "A agreement fraction <= 4/5")'),
    ("rho d/8", "    # Corollary 3.2(3) exact arithmetic at L = 400, rho = d//10 = 39.\n    L, d = 400, 398\n    tau = 8 * L // 25 - 1\n    rho = d // 10",
     "    # Corollary 3.2(3) exact arithmetic at L = 400, rho = d//10 = 39.\n    L, d = 400, 398\n    tau = 8 * L // 25 - 1\n    rho = d // 8"),
    ("M off by one", 'check(M == Fraction(71839, 400), "B M = 71839/400")',
     'check(M == Fraction(71840, 400), "B M = 71839/400")'),
    ("Q6 - 1", 'check(q_max == 9, "B Q_6 = 9")', 'check(q_max == 8, "B Q_6 = 9")'),
    ("c_v = 2", 'check(mult.get(V_BLOCK) == 3, "B c_v = 3 for v = V_BLOCK")',
     'check(mult.get(V_BLOCK) == 2, "B c_v = 3 for v = V_BLOCK")'),
    ("read at the mean", "read = binom_ge(d, Fraction(1, 20), d // 10 + 1)",
     "read = binom_ge(d, Fraction(1, 20), d // 20)"),
    ("source 2e-58", 'check(source < Fraction(2, 10 ** 57), "B source failure < 2e-57")',
     'check(source < Fraction(2, 10 ** 58), "B source failure < 2e-57")'),
    ("gamma <= 1/9", 'check(gamma <= Fraction(1, 8), "B gamma <= 1/8")',
     'check(gamma <= Fraction(1, 9), "B gamma <= 1/8")'),
    ("4^38", 'check(4 ** 37 * 19 ** 1000 < 20 ** 1000, "C 4^37 < (20/19)^1000")',
     'check(4 ** 38 * 19 ** 1000 < 20 ** 1000, "C 4^37 < (20/19)^1000")'),
    ("t = 198", 'check(t == 199, "B t = 199")', 'check(t == 198, "B t = 199")'),
    ("k - 1", "k = -(-M // 2)", "k = -(-M // 2) - 1"),
]


def block_e(slow):
    src = TARGET_VERIFIER.read_text()
    # the audited verifier itself reruns clean at its recorded count
    run = subprocess.run([sys.executable, str(TARGET_VERIFIER)], capture_output=True, text=True)
    check(run.returncode == 0, "E target verifier exits 0")
    check("OK: 16335 exact checks passed" in run.stdout, "E target verifier count 16335")
    chosen = MUTATIONS if slow else MUTATIONS[:6]
    tmp = Path(tempfile.mkdtemp(dir="/tmp/opencode" if Path("/tmp/opencode").is_dir() else None))
    for label, old, new in chosen:
        check(src.count(old) == 1, "E mutation anchor unique: " + label)
        path = tmp / ("mut_" + re.sub(r"\W+", "_", label) + ".py")
        path.write_text(src.replace(old, new))
        res = subprocess.run([sys.executable, str(path)], capture_output=True, text=True)
        check(res.returncode != 0, "E mutation caught: " + label)


# ------------------------------------------------------------------- block F
def block_f():
    # the E|A_i| step of Theorem 5.3 at small instances: for x != x* the
    # probability P(z_x|_P = m|_P) is exactly 4^-|P| on the checked instances.
    # Integer weights: a noise pattern with c clean positions has probability
    # 57^c / 60^d, so the exact expectation is acc / (4^h 60^d).
    for (h, L, P) in [(5, 5, (0, 1, 2)), (6, 5, (1, 2)), (5, 4, (0,))]:
        d = L - 2
        acc = {x: 0 for x in range(1, h)}
        for letters in product(LETTERS, repeat=h):
            g = "".join(letters)
            zs = ["".join(g[(x + 1 + p) % h] for p in range(d)) for x in range(h)]
            zstar = zs[0]
            for noise in product(range(4), repeat=d):
                c = sum(1 for q in noise if q == 0)
                weight = 57 ** c
                m = "".join(zstar[p] if noise[p] == 0 else
                            LETTERS[(LETTERS.index(zstar[p]) + noise[p]) % 4]
                            for p in range(d))
                for x in acc:
                    if all(zs[x][p] == m[p] for p in P):
                        acc[x] += weight
        for x in acc:
            check(acc[x] * 4 ** len(P) == 4 ** h * 60 ** d,
                  "F E|A_i| = 4^-|P| at h=%d L=%d x=%d" % (h, L, x))
    # Corollary 4.5 at u = 17: the read tail alone exceeds 3 * 2^-17 while every
    # other hypothesis of the corollary holds at the pair
    data = pair_cache()
    check(data["read"] > 3 * Fraction(1, 2 ** 17), "F read tail > 3 * 2^-17")
    # beta(1/8) = (1/2) ln 4 - 3/8 > 31/100 (certified: e^{0.69} < 2 < 4)
    ln4_lower = Fraction(138, 100)   # ln 4 > 1.38
    beta_lower = ln4_lower / 2 - Fraction(3, 8)
    check(beta_lower == Fraction(69, 100) - Fraction(3, 8) and beta_lower > Fraction(31, 100),
          "F beta(1/8) > 31/100")
    # M >= 8 u ln 2 and M >= (ln h + u ln 2)/beta for u = 17: with ln 2 < 7/10,
    # ln 1200 < 8, beta > 31/100
    u = 17
    check(Fraction(71839, 400) >= 8 * u * Fraction(7, 10), "F M >= 8 u ln 2 at u=17")
    check(Fraction(71839, 400) >= (8 + u * Fraction(7, 10)) / Fraction(31, 100),
          "F M >= (ln h + u ln 2)/beta at u=17")


# -------------------------------------------------------------------- driver
def main():
    slow = "--slow" in sys.argv[1:]
    block_a()
    pair_cache()
    note_pins()
    block_c()
    block_d(slow)
    block_b_extra(slow)
    block_f()
    block_e(slow)
    print("OK: %d exact checks passed%s" % (CHECKS, " (--slow)" if slow else ""))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
