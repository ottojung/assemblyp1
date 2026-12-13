#!/usr/bin/env python3
"""Independent exact audit verifier for
docs/research/x10-pu-remainder-audit-506.md (audit of x10-pu-remainder-506.md).

Written from the definitions in x10-decoder-half-506.md Section 2,
x10-t16-506.md Section 2 and x10-remainder-506.md Section 6; it does not
import or copy the note's verifier.

Integer arithmetic only, except the exact Fraction BEST determinant used in
the small E_k sanity check; no randomness, no floating point in any decision
or printed value.

Sections
  [1] D_16 collisions for S_0 vs S_18 at several L (including L = 4000 and
      the largest admissible multiple of 20 below 4^9), distinct rotation
      classes, reversal-closure, and S_18 as a literal Eulerian circuit of
      G_16(D_16(S_0)).
  [2] P-membership components at L = 4000 and L = 4020 (a = 0, 9, 18),
      including the exact H_max bound and the minimal-period check.
  [3] the reflected pairs (S_a, S_{18-a}), a = 1..8, at L = 4000.
  [4] U-membership at L = 2000 and L = 2400, Lemma 4.1's formula checked
      literally, distinct classes, equal D_16.
  [5] Lemma 5.1's formula on all binary words of length 4..11.
  [6] Lemma 2.1's constants with exact Fractions, and K invertibility.
  [7] break attempts: the "D_16 implies all-lag pair data" overstatement,
      a sweep of L over the parametric range, marginal D_k equality, census
      reproduction, and the L = 8 instance.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial

ACGT = "ACGT"


# ---------------------------------------------------------------- basics

def rotations(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w):
    return min(rotations(w))


def same_class(a, b):
    """Rotation-class equality without the O(L^2) canonical form."""
    return len(a) == len(b) and a in (b + b)


def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[:d] * (n // d):
            return False
    return True


def minimal_period(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w == w[:d] * (n // d):
            return d
    return n


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def kmers(w, k):
    ww = w + w
    return [ww[i:i + k] for i in range(len(w))]


def dk(w, k):
    return tuple(sorted(Counter(kmers(w, k)).items()))


def windows_distinct(w, k):
    L = len(w)
    ww = w + w
    return len({ww[i:i + k] for i in range(L)}) == L


def kstar_ge(w, k):
    """k*(w) >= k iff the (k-1)-windows are not pairwise distinct."""
    return not windows_distinct(w, k - 1)


def fold_defects(w, p):
    L = len(w)
    q = L // p
    total = 0
    V = []
    for c in range(p):
        cnt = Counter(w[c + j * p] for j in range(q))
        mx = max(cnt.values())
        total += q - mx
        V.append(min(a for a, b in cnt.items() if b == mx))
    return total, "".join(V)


def min_fold_defects(w, pmax):
    L = len(w)
    best = None
    for p in divisors(L):
        if 2 * p <= L and p <= pmax:
            d, _ = fold_defects(w, p)
            if best is None or d < best:
                best = d
    return best


def r1mult_max(w):
    L = len(w)
    ww = w + w
    cnt = Counter(ww[i:i + 9] for i in range(L))
    mult = defaultdict(int)
    for mer, c in cnt.items():
        pre, suf = mer[:8], mer[1:]
        if pre != suf:
            mult[pre] += c
    return max(mult.values()) if mult else 0


def r1_distinct_max(w):
    L = len(w)
    ww = w + w
    cnt = Counter(ww[i:i + 9] for i in range(L))
    out = defaultdict(set)
    for mer in cnt:
        pre, suf = mer[:8], mer[1:]
        if pre != suf:
            out[pre].add(mer)
    return max((len(s) for s in out.values()), default=0)


def cyclic_runs(w):
    L = len(w)
    i0 = 0
    while i0 < L and w[i0] == w[i0 - 1]:
        i0 += 1
    if i0 == L:
        return [(w[0], L)]
    runs = []
    cur = w[i0]
    ln = 0
    for t in range(L):
        c = w[(i0 + t) % L]
        if c == cur:
            ln += 1
        else:
            runs.append((cur, ln))
            cur = c
            ln = 1
    runs.append((cur, ln))
    return runs


def acag_member(w):
    L = len(w)
    need = -(-L // 8)
    runs = cyclic_runs(w)
    if len(runs) != 4:
        return False
    letters = [c for c, _ in runs]
    if letters not in (["A", "C", "A", "G"], ["C", "A", "G", "A"],
                       ["A", "G", "A", "C"], ["G", "A", "C", "A"]):
        return False
    return all(ln >= need for _, ln in runs)


def adag_min_unique_weight(w):
    """Exact min over unique 9-mers of 60^9 * W(a); returns (min, #unique)."""
    L = len(w)
    ww = w + w
    cnt = Counter(ww[i:i + 9] for i in range(L))
    uniq = [m for m, c in cnt.items() if c == 1]
    best = None
    for a in uniq:
        tot = 0
        for i in range(L):
            x = ww[i:i + 9]
            d = sum(1 for j in range(9) if x[j] != a[j])
            tot += 60 ** (9 - d)
        if best is None or tot < best:
            best = tot
    return best, len(uniq)


def is_eulerian_circuit_of(word, circuit_word, k):
    """True iff circuit_word spells a cyclic edge sequence of G_k(D_k(word)):
    same k-mer multiset and consecutive edges overlap by k-1."""
    if len(word) != len(circuit_word):
        return False
    if Counter(kmers(word, k)) != Counter(kmers(circuit_word, k)):
        return False
    edges = kmers(circuit_word, k)
    L = len(edges)
    return all(edges[i][1:] == edges[(i + 1) % L][:-1] for i in range(L))


# ---------------------------------------------------------------- ln brackets

def ln2_bounds(terms=80):
    z = Fraction(1, 3)
    s = Fraction(0)
    for k in range(terms):
        s += 2 * z ** (2 * k + 1) / (2 * k + 1)
    last = 2 * z ** (2 * terms - 1) / (2 * terms - 1)
    tail = last / (1 - z * z)
    return s, s + tail


def ln_bounds(x, terms=80):
    """Exact rational bounds for ln(x), x a positive Fraction."""
    lo2, hi2 = ln2_bounds()
    # x = m * 2^k with 1 <= m < 2
    k = 0
    m = x
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    z = (m - 1) / (m + 1)
    s = Fraction(0)
    for i in range(terms):
        s += 2 * z ** (2 * i + 1) / (2 * i + 1)
    last = 2 * z ** (2 * terms - 1) / (2 * terms - 1)
    tail = last / (1 - z * z)
    lo = s + (k * lo2 if k >= 0 else k * hi2)
    hi = s + tail + (k * hi2 if k >= 0 else k * lo2)
    return lo, hi


# ---------------------------------------------------------------- BEST count

def best_phi(w, k):
    L = len(w)
    cnt = Counter(kmers(w, k))
    edges = defaultdict(int)
    verts = set()
    for mer, c in cnt.items():
        pre, suf = mer[:k - 1], mer[1:]
        edges[(pre, suf)] += c
        verts.add(pre)
        verts.add(suf)
    verts = sorted(verts)
    idx = {v: i for i, v in enumerate(verts)}
    n = len(verts)
    outdeg = defaultdict(int)
    for (a, b), c in edges.items():
        outdeg[a] += c
    w0 = verts[0]
    lap = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for (a, b), c in edges.items():
        i, j = idx[a], idx[b]
        lap[i][i] += c
        lap[i][j] -= c
    keep = [i for i in range(n) if i != idx[w0]]
    sub = [[lap[i][j] for j in keep] for i in keep]
    det = Fraction(1)
    m = len(sub)
    for c in range(m):
        piv = None
        for r in range(c, m):
            if sub[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            sub[c], sub[piv] = sub[piv], sub[c]
            det = -det
        det *= sub[c][c]
        inv = sub[c][c]
        for r in range(c + 1, m):
            if sub[r][c] == 0:
                continue
            f = sub[r][c] / inv
            for cc in range(c, m):
                sub[r][cc] -= f * sub[c][cc]
    ec = det
    for v in verts:
        ec *= factorial(outdeg[v] - 1)
    for (a, b), c in edges.items():
        ec /= factorial(c)
    return ec


# ---------------------------------------------------------------- pair data

def pair_matrix(w):
    L = len(w)
    letters = sorted(set(w))
    idx = {a: i for i, a in enumerate(letters)}
    M = [[[0] * L for _ in letters] for _ in letters]
    for x in range(L):
        for t in range(L):
            M[idx[w[x]]][idx[w[(x + t) % L]]][t] += 1
    return tuple(tuple(tuple(row) for row in A) for A in M)


def diff_hist(X, L):
    h = Counter()
    for a in X:
        for b in X:
            h[(b - a) % L] += 1
    return h


def lemma51_matrix(L, X):
    """The ordered pair matrix predicted by Lemma 5.1 from (L, |X|, D_X)."""
    D = diff_hist(X, L)
    n = len(X)
    out = {}
    for t in range(L):
        out[t] = (D[t], n - D[t], n - D[t], L - 2 * n + D[t])
    return out


# ---------------------------------------------------------------- checks

def main():
    checks = []

    def check(cond, msg):
        if not cond:
            raise SystemExit("FAIL: " + msg)
        checks.append(msg)

    # ---------------- [1] D_16 collisions at several L ----------------
    Ls = [4000, 4020, 4400, 8000, 262140]
    for L in Ls:
        M = L // 20
        Y = {19 + 20 * j for j in range(M)}
        S0 = "".join("C" if (i in Y or i == 0) else "A" for i in range(L))
        S18 = "".join("C" if (i in Y or i == 18) else "A" for i in range(L))
        check(dk(S0, 16) == dk(S18, 16),
              f"[1] L={L}: D_16(S_0) = D_16(S_18) literally")
        check(not same_class(S0, S18),
              f"[1] L={L}: [S_0] != [S_18] (rotation classes only)")
        check(is_eulerian_circuit_of(S0, S18, 16),
              f"[1] L={L}: S_18 is a literal Eulerian circuit of G_16(D_16(S_0))")
        counts = Counter(kmers(S0, 16))
        rev_counts = Counter(m[::-1] for m in kmers(S0, 16))
        check(counts == rev_counts,
              f"[1] L={L}: D_16(S_0) is reversal-closed (Lemma 3.2 mechanism)")
        for k in (2, 9, 15, 16):
            check(dk(S0, k) == dk(S18, k),
                  f"[1] L={L}: D_{k} equality (marginal of D_16)")
        # the multiplicity formula of Lemma 3.2, one-C windows
        mult = Counter()
        for x in range(L):
            if S0[x] == "C":
                l = 0
                while S0[(x - 1 - l) % L] == "A":
                    l += 1
                r = 0
                while S0[(x + 1 + r) % L] == "A":
                    r += 1
                for j in range(16):
                    if 15 - r <= j <= l:
                        mult[j] += 1
        expected = {j: (M - 2) + 1 + (1 if j == 0 else 0) + (1 if j == 15 else 0)
                    for j in range(16)}
        check(all(mult[j] == expected[j] for j in range(16)),
              f"[1] L={L}: one-C 16-window multiplicities match Lemma 3.2's formula")

    # ---------------- [2] P membership ----------------
    def p_checks(L, aa):
        M = L // 20
        Y = {19 + 20 * j for j in range(M)}
        V = "A" * 19 + "C"
        for a in aa:
            S = "".join("C" if (i in Y or i == a) else "A" for i in range(L))
            tag = f"[2] L={L} a={a}"
            check(primitive(S), f"{tag}: primitive")
            check(minimal_period(S) == L, f"{tag}: minimal period L")
            check(minimal_period(V) == 20, f"{tag}: V = A^19 C has minimal period 20")
            check(kstar_ge(S, 16), f"{tag}: k* >= 16")
            d20, V20 = fold_defects(S, 20)
            check(d20 == 1 and minimal_period(V20) == 20,
                  f"{tag}: one defect from the minimal-period-20 word {V20}")
            lo, hi = ln_bounds(Fraction(L))
            check(400 * hi <= L,
                  f"{tag}: 20^2 ln L <= L (exact rational bracket)")
            check(r1mult_max(S) > 1,
                  f"{tag}: R1mult fails at A^8 (multiplicity reading, the merged named one)")
            if a in (0, 18):
                check(r1_distinct_max(S) > 1, f"{tag}: distinct-edge R1 also fails")
            else:
                check(r1_distinct_max(S) == 1,
                      f"{tag}: distinct-edge R1 does NOT fail (value 1); only the named multiplicity reading does")
            check(not acag_member(S), f"{tag}: not H_ACAG^bal")
            minW, nuniq = adag_min_unique_weight(S)
            if nuniq == 0:
                check(True, f"{tag}: no unique 9-mer, so not A_dag")
            else:
                check(20 * minW > 60 ** 9,
                      f"{tag}: min W over {nuniq} unique 9-mers > 1/20")

    p_checks(4000, [0, 9, 18])
    p_checks(4020, [0, 9, 18])

    # ---------------- [3] reflected pairs at L = 4000 ----------------
    L = 4000
    M = L // 20
    Y = {19 + 20 * j for j in range(M)}
    V = "A" * 19 + "C"

    def Sa(a):
        return "".join("C" if (i in Y or i == a) else "A" for i in range(L))

    for a in range(9):
        b = 18 - a
        check(dk(Sa(a), 16) == dk(Sa(b), 16) and not same_class(Sa(a), Sa(b)),
              f"[3] L=4000: S_{a} and S_{18 - a} share D_16 and are distinct classes")
        Xa = Y | {a}
        Xb = Y | {b}
        check(diff_hist(Xa, L) == diff_hist(Xb, L),
              f"[3] L=4000: C-sets of S_{a}, S_{18 - a} have equal difference histograms")

    # ---------------- [4] U membership ----------------
    def u_checks(L):
        def mk(pos):
            d = {0: "T", 100: "C", pos: "G"}
            return "".join(d.get(i, "A") for i in range(L))
        SU, SU2 = mk(300), mk(500)
        for tag, S in (("S_U", SU), ("S_U'", SU2)):
            check(primitive(S), f"[4] L={L} {tag}: primitive")
            check(sum(1 for c in S if c == "T") == 1
                  and sum(1 for c in S if c == "C") == 1
                  and sum(1 for c in S if c == "G") == 1,
                  f"[4] L={L} {tag}: three singleton letters (SING)")
            check(kstar_ge(S, 16), f"[4] L={L} {tag}: k* >= 16")
            check(min_fold_defects(S, L) >= 2,
                  f"[4] L={L} {tag}: every divisor fold has >= 2 defects")
            check(r1mult_max(S) > 1, f"[4] L={L} {tag}: R1mult fails")
            check(r1_distinct_max(S) > 1, f"[4] L={L} {tag}: distinct-edge R1 fails")
            check(not acag_member(S), f"[4] L={L} {tag}: not H_ACAG^bal")
            minW, nuniq = adag_min_unique_weight(S)
            check(minW is not None and 20 * minW > 60 ** 9,
                  f"[4] L={L} {tag}: min W over {nuniq} unique 9-mers > 1/20")
            # Lemma 4.1's formula literally
            formula = Counter()
            formula["A" * 16] += L - 48
            for x, ch in ((0, "T"), (100, "C"), (300 if tag == "S_U" else 500, "G")):
                for j in range(16):
                    formula["A" * j + ch + "A" * (15 - j)] += 1
            check(Counter(kmers(S, 16)) == formula,
                  f"[4] L={L} {tag}: D_16 equals Lemma 4.1's formula exactly")
        check(dk(SU, 16) == dk(SU2, 16) and not same_class(SU, SU2),
              f"[4] L={L}: S_U, S_U' share D_16 and are distinct classes")

    u_checks(2000)
    u_checks(2400)

    # ---------------- [5] Lemma 5.1 on all binary words 4..11 ----------------
    for L in range(4, 12):
        for tup in product("AC", repeat=L):
            w = "".join(tup)
            X = {i for i, c in enumerate(w) if c == "C"}
            pred = lemma51_matrix(L, X)
            got = pair_matrix(w)
            # got[a][b][t] with letters sorted: A=0, C=1 (or C=0 for all-C)
            letters = sorted(set(w))
            idx = {a: i for i, a in enumerate(letters)}
            ok = True
            for t in range(L):
                for a in letters:
                    for b in letters:
                        table = {("C", "C"): pred[t][0],
                                 ("C", "A"): pred[t][1],
                                 ("A", "C"): pred[t][2],
                                 ("A", "A"): pred[t][3]}
                        if got[idx[a]][idx[b]][t] != table[(a, b)]:
                            ok = False
            if not ok:
                raise SystemExit(f"FAIL: [5] Lemma 5.1 formula at {w}")
        checks.append(f"[5] L={L}: Lemma 5.1 formula holds on all {2 ** L} binary words")

    # ---------------- [6] Lemma 2.1 constants ----------------
    for v in range(2, 8):
        for u in range(3, 8):
            check(Fraction(1, 2) + Fraction(1, 2 ** v) <= Fraction(3, 4)
                  and Fraction(3, 4) < Fraction(7, 8)
                  and Fraction(7, 8) <= 1 - Fraction(1, 2 ** u),
                  f"[6] v={v}, u={u}: 1/2 + 2^-v <= 3/4 < 7/8 <= 1 - 2^-u")
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in ACGT] for a in ACGT]

    def det4(m):
        if len(m) == 1:
            return m[0][0]
        tot = Fraction(0)
        for j in range(len(m)):
            if m[0][j] == 0:
                continue
            minor = [[m[i][k] for k in range(len(m)) if k != j] for i in range(1, len(m))]
            tot += (-1) ** j * m[0][j] * det4(minor)
        return tot

    check(det4(K) != 0, f"[6] det K = {det4(K)} != 0, so K is invertible and distinct classes have distinct read laws")

    # ---------------- [7] break attempts ----------------
    # (a) the general claim "D_16 equality implies all-lag pair data" is false:
    W1 = "C" + "A" * 18 + "C" + "A" * 20
    W2 = "C" + "A" * 21 + "C" + "A" * 17
    check(dk(W1, 16) == dk(W2, 16) and pair_matrix(W1) != pair_matrix(W2)
          and canon(W1) != canon(W2) and primitive(W1) and primitive(W2),
          "[7] counterexample to the parenthetical 'D_16 equality implies every-lag pair data': "
          f"{W1} vs {W2} (L=40, equal D_16, C-C pair count at lag 19 is 1 vs 0)")

    # (b) sweep the parametric range
    for L in range(4000, 4000 + 20 * 25, 20):
        M = L // 20
        Y = {19 + 20 * j for j in range(M)}
        S0 = "".join("C" if (i in Y or i == 0) else "A" for i in range(L))
        S18 = "".join("C" if (i in Y or i == 18) else "A" for i in range(L))
        if dk(S0, 16) != dk(S18, 16) or same_class(S0, S18):
            raise SystemExit(f"FAIL: [7] sweep at L={L}")
    checks.append("[7] sweep L = 4000..4480 step 20: D_16 equality and distinct classes")

    # (c) census reproduction L = 8..13
    for L in (8, 9, 10, 11, 12, 13):
        prim = ["".join(t) for t in product("AC", repeat=L) if primitive("".join(t))]
        groups = defaultdict(list)
        for w in prim:
            groups[pair_matrix(w)].append(w)
        coll = [g for g in groups.values() if len({canon(x) for x in g}) > 1]
        expected = {8: 7, 9: 14, 10: 29, 11: 62, 12: 124, 13: 250}[L]
        check(len(coll) == expected, f"[7] census L={L}: {len(coll)} pair-collision groups (note: {expected})")
    check(pair_matrix("AAACCAAC") == pair_matrix("AAACAACC")
          and canon("AAACCAAC") != canon("AAACAACC"),
          "[7] L=8 instance AAACCAAC vs AAACAACC: equal pair matrix, distinct classes")

    # (d) a small E_k sanity check: equal D_k + distinct classes forces Phi_k > 1
    w1, w2 = "AAACCAAC", "AAACAACC"
    k = None
    for kk in range(2, 9):
        if dk(w1, kk) == dk(w2, kk):
            k = kk
            break
    check(k is not None, f"[7] AAACCAAC and AAACAACC have equal D_k for k = {k}")
    phi = best_phi(w1, k)
    check(phi > 1 and primitive(w1) and primitive(w2),
          f"[7] equal D_{k} and distinct primitive classes give Phi_{k} = {phi} > 1 (not in E_{k})")

    print("\n".join("[ok] " + c for c in checks))
    print(f"\nall checks passed ({len(checks)} recorded checks)")


if __name__ == "__main__":
    main()
