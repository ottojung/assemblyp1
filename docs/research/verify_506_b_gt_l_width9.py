#!/usr/bin/env python3
"""Exact checks for docs/research/b-gt-l-width9-506.md (#506, milestone 2).

Standard library and fractions.Fraction only; exact integers and rationals;
no randomness and no floating point in any decision (floats appear only in
printed diagnostics).  Blocks:

  A  citation index: every CITE line of the note names an existing note and an
     existing section, and quotes it verbatim (markdown wrapping collapsed);
  B  the channel: K and its exact inverse M (diagonal 59/56, off-diagonal
     -1/56);
  C  the union-bound arithmetic of Lemma A:
     G ti/(32 (9 beta_k + L + b_k/12)) >= k ln4 + (u+1) ln2
     = (2k+u+1) ln2 (with ln2 < 7/10) for k = 1..9, u in {3,4,8,16,64}
     and L up to 1.6*10^6;
  D  the two-run pair: D_k(g_L) = 2 D_k(S_L) for every 1 <= k <= L-1 and the
     width-9 equality, and the width-L counts at A^L (6 versus 13);
  E  the width-L second moment: V = 3307/3136, U0 = 59/3136, the lower and
     upper bounds on Var(T), and the exact threshold L0(C);
  F  h_min: the lcm of the denominators of the width-9 normalized spectrum
     (16 = L+6 for both S_L and g_L); the gcd of the entries (1 and 2) is
     printed as a diagnostic and is not h_min;
  G  the gap lemma arithmetic: a nonzero (m a - h b)/(h m) has absolute value
     at least 1/lcm(h,m), exhaustively on a small grid.
"""

import math
import re
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = "b-gt-l-width9-506.md"
CHECKS = 0


def count(n=1):
    global CHECKS
    CHECKS += n


def ok(msg):
    print("[ok] " + msg)


def fail(msg):
    print("[FAIL] " + msg)
    return False


def norm(text):
    text = text.strip()
    if text.startswith("<<") and text.endswith(">>"):
        text = text[2:-2]
    return re.sub(r"\s+", " ", text).strip()


def section_text(text, section):
    lines = text.splitlines()
    if section == "Status":
        out, started = [], False
        for line in lines:
            if line.startswith("#"):
                if started:
                    break
                started = True
                continue
            if started:
                out.append(line)
        return norm("\n".join(out))
    wanted = norm(section)
    start = level = None
    for i, line in enumerate(lines):
        m = re.match(r"^(#+)\s+(.*)$", line)
        if m and norm(m.group(2)).startswith(wanted):
            start, level = i, len(m.group(1))
            break
    if start is None:
        return None
    out = []
    for line in lines[start + 1:]:
        m = re.match(r"^(#+)\s+", line)
        if m and len(m.group(1)) <= level:
            break
        out.append(line)
    return norm("\n".join(out))


def kmer_counts(word, k):
    h = len(word)
    counts = {}
    for x in range(h):
        w = "".join(word[(x + i) % h] for i in range(k))
        counts[w] = counts.get(w, 0) + 1
    return counts


def block_a():
    global CHECKS
    note = HERE / NOTE
    text = note.read_text()
    good = True
    found = 0
    for line in text.splitlines():
        m = re.match(r"^CITE (\S+) §(.+?) :: <<(.+)>>\s*$", line)
        if not m:
            continue
        found += 1
        cited, section, quote = m.group(1), m.group(2), m.group(3)
        path = HERE / cited
        if not path.is_file():
            good = fail("missing note " + cited)
            continue
        body = section_text(path.read_text(), section)
        if body is None:
            good = fail("missing section %r in %s" % (section, cited))
            continue
        if norm(quote) not in body:
            good = fail("quote not found in %s §%s" % (cited, section))
            continue
        CHECKS += 3
    if found == 0:
        good = fail("no CITE lines")
    ok("block A: %d citation lines checked" % found)
    return good


def block_b():
    K = [[F(19, 20) if a == b else F(1, 60) for b in range(4)] for a in range(4)]
    n = 4
    A = [[K[i][j] for j in range(n)] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        d = A[c][c]
        A[c] = [x / d for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    M = [row[n:] for row in A]
    good = True
    for a in range(4):
        for b in range(4):
            want = F(59, 56) if a == b else F(-1, 56)
            if M[a][b] != want:
                good = fail("M[%d][%d] = %s" % (a, b, M[a][b]))
            else:
                count()
    for a in range(4):
        for b in range(4):
            s = sum(M[a][c] * K[c][b] for c in range(4))
            if s != F(int(a == b)):
                good = fail("M K != I")
            else:
                count()
    ok("block B: M = K^-1 exactly (diagonal 59/56, off-diagonal -1/56)")
    return good


def block_c():
    G = 10 ** 9
    ti = 3
    good = True
    for k in range(1, 10):
        alpha = F(59, 56)
        beta = (2 * k - 1) * alpha ** (2 * k)
        bk = alpha ** k
        for L in [2, 10, 100, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 1600000]:
            lhs = F(G * ti) / (32 * (9 * beta + L + bk / 12))
            for u in [3, 4, 8, 16, 64]:
                # k ln4 + (u+1) ln2 = (2k+u+1) ln2 < (2k+u+1) * 7/10
                rhs = (2 * k + u + 1) * F(7, 10)
                if lhs <= rhs:
                    good = fail("Lemma A union bound fails at k=%d u=%d L=%d" % (k, u, L))
                else:
                    count()
    ok("block C: Lemma A exponent exceeds the union bound for k<=9, u<=64, L<=1.6e6")
    return good


def block_d():
    good = True
    for L in range(4, 17):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        for k in range(1, L):
            if kmer_counts(g, k) != {w: 2 * c for w, c in kmer_counts(S, k).items()}:
                good = fail("D_k(2S_L) != D_k(g_L) at L=%d k=%d" % (L, k))
            else:
                count()
        cS = kmer_counts(S, L)
        cg = kmer_counts(g, L)
        if cS.get("A" * L, 0) != 6 or cg.get("A" * L, 0) != 13:
            good = fail("width-L A^L counts wrong at L=%d" % L)
        else:
            count()
    for L in range(10, 41):
        S = "A" * (L + 5) + "C"
        g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
        if kmer_counts(g, 9) != {w: 2 * c for w, c in kmer_counts(S, 9).items()}:
            good = fail("width-9 equality fails at L=%d" % L)
        else:
            count()
    ok("block D: D_k(g_L) = 2 D_k(S_L) for k <= L-1, width-9 equality, A^L counts 6/13")
    return good


def block_e():
    good = True
    K = [[F(19, 20) if a == b else F(1, 60) for b in range(4)] for a in range(4)]
    M = [[F(59, 56) if a == b else F(-1, 56) for b in range(4)] for a in range(4)]
    V = sum(M[0][a] ** 2 * K[0][a] for a in range(4))
    U0 = sum(M[0][a] ** 2 * K[1][a] for a in range(4))
    if V != F(3307, 3136) or U0 != F(59, 3136):
        good = fail("V or U0 wrong")
    else:
        count(2)
    # exact E[T^2] and the variance lower bound at small L
    for L in range(4, 41):
        h = L + 6
        S = "A" * (L + 5) + "C"
        e2 = F(0)
        for x in range(h):
            prod = F(1)
            for i in range(L):
                prod *= V if S[(x + i) % h] == "A" else U0
            e2 += prod
        e2 /= h                      # one offset at k = L: T = prod_i M(A,Y_i)
        et = F(kmer_counts(S, L).get("A" * L, 0), h)
        var = e2 - et * et
        lb = F(6) * V ** L / h - 36 / F(h * h)
        ub = (2 * L - 1) * (F(59, 56)) ** (2 * L) + 1
        if var < 0 or lb > var or var > ub:
            good = fail("variance bounds fail at L=%d" % L)
        else:
            count(3)
    # exact threshold for the necessary condition V^L <= N*_LB L^2 h/(6 m^2)
    c_B = F(1, 52500)
    t = 3
    C = 2 * 10 ** 15
    num, den = 1, 1
    reported = None
    for L in range(4, 6001):
        num *= 3307
        den *= 3136
        h = L + 6
        m = 2 * L + 12
        nlb = C * c_B * F(m ** 4) * t / L          # C c_B B^4 t/L with B = m
        rhs = nlb * h / (24 * m * m)               # V^L <= n h/(24 m^2)
        if F(num, den) <= rhs:
            reported = L
        else:
            break
    count()
    ok("block E: V = 3307/3136, U0 = 59/3136, variance lower bound holds; "
       "exact threshold L0 = %s (V^L <= N*_LB h/(24 m^2) iff L <= L0)" % reported)
    return good


def block_f():
    good = True
    L = 10
    S = "A" * (L + 5) + "C"
    g = "A" * (L + 12) + "C" + "A" * (L - 2) + "C"
    gcds = []
    for word in (S, g):
        vals = list(kmer_counts(word, 9).values())
        got = 0
        for v in vals:
            got = math.gcd(got, v)
        gcds.append(got)
        hm = 1
        for v in vals:
            d = F(v, len(word)).denominator
            hm = hm * d // math.gcd(hm, d)
        if hm != L + 6:
            good = fail("h_min mismatch for %r: %d != %d" % (word[:8], hm, L + 6))
        else:
            count()
    ok("block F: h_min = L+6 = 16 for both S_L and g_L "
       "(gcd of the width-9 spectrum is %d and %d, which is not h_min)"
       % (gcds[0], gcds[1]))
    return good


def block_g():
    good = True
    for h in range(2, 13):
        for m in range(2, 13):
            for a in range(0, h + 1):
                for b in range(0, m + 1):
                    x = F(a, h) - F(b, m)
                    if x == 0:
                        continue
                    lcm = h * m // math.gcd(h, m)
                    if abs(x) < F(1, lcm):
                        good = fail("gap lemma fails h=%d m=%d a=%d b=%d" % (h, m, a, b))
                    else:
                        count()
    ok("block G: every nonzero normalized-spectrum gap is >= 1/lcm(h,m)")
    return good


def main():
    good = True
    good &= block_a()
    good &= block_b()
    good &= block_c()
    good &= block_d()
    good &= block_e()
    good &= block_f()
    good &= block_g()
    if not good:
        print("FAILED")
        return 1
    print("OK: %d exact checks passed" % CHECKS)
    return 0


if __name__ == "__main__":
    sys.exit(main())
