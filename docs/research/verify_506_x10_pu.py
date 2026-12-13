#!/usr/bin/env python3
"""Exact finite verifier for docs/research/x10-pu-remainder-506.md.

Standard library only (fractions.Fraction for the small BEST checks).
Exact integer / Fraction arithmetic in every decision and printed value;
no randomness, no floating point.

Sections
  [A]  P-family witnesses at L = 4000 (p = 20 one-defect words):
       membership in P, failure of E_16 by an explicit excursion swap,
       homometric C-sets (equal ordered pair-correlation matrices),
       distinct rotation classes, chirality.
  [B]  U-family witnesses at L = 2000 (A background, three singleton
       markers): membership in U, failure of E_16 by a swap, chirality.
  [C]  binary census L = 8..13: pair-correlation collisions among
       primitive classes and among one-defect words; chiral counts.
  [D]  validation of the swap-uniqueness test against the exact BEST
       count Phi on small binary words (orders 2..4).
  [E]  arithmetic used in the note (ln 2 bracket, H_max at L = 4000,
       channel inverse).
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import factorial

ACGT = "ACGT"


# ---------------------------------------------------------------- basics

def rots(w):
    return [w[i:] + w[:i] for i in range(len(w))]


def canon(w):
    return min(rots(w))


def primitive(w):
    n = len(w)
    for d in range(1, n):
        if n % d == 0 and w == w[:d] * (n // d):
            return False
    return True


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def windows_distinct(w, k):
    L = len(w)
    ww = w + w
    return len({ww[i:i + k] for i in range(L)}) == L


def kstar_ge(w, k):
    """True iff k*(w) >= k, i.e. the (k-1)-windows are not pairwise distinct."""
    return not windows_distinct(w, k - 1)


def fold_defects(w, p):
    """Total defects of the best p-fold of w, and the majority word V.

    defects = sum over residues c of (size - max letter count).
    The value is independent of the majority tie-break.
    """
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
    """Minimum defect total over divisors p <= pmax with 2p <= L."""
    L = len(w)
    best = None
    for p in divisors(L):
        if 2 * p <= L and p <= pmax:
            d, _ = fold_defects(w, p)
            if best is None or d < best:
                best = d
    return best


def r1mult_max(w):
    """Max over 8-mer vertices of total non-loop out-edge multiplicity."""
    L = len(w)
    ww = w + w
    cnt = Counter(ww[i:i + 9] for i in range(L))
    out = defaultdict(int)
    for mer, c in cnt.items():
        pre, suf = mer[:8], mer[1:]
        if pre != suf:
            out[pre] += c
    return max(out.values()) if out else 0


def r1_distinct_max(w):
    """Max over 8-mer vertices of the number of distinct non-loop out-edges."""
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
    """Exact H_ACAG^bal membership test (only used to certify non-membership)."""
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
    """Exact min over unique 9-mers of W(a) = sum_w 60^{-d(w,a)}, scaled by
    60^9 (integer).  Returns (min scaled W or None, number of unique 9-mers)."""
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


ADAG_THRESHOLD = 60 ** 9 // 20  # scaled 1/20


# ------------------------------------------------- excursion swap witnesses

def excursion_edges(w, v, k):
    """Edge-level excursions at vertex v in the cyclic circuit w (edges are
    the cyclic k-mers).  Returns a list of blocks, each a list of edge
    indices i..j-1 where i and j are consecutive occurrences of v."""
    L = len(w)
    ww = w + w
    edges = [ww[i:i + k] for i in range(L)]
    pos = [i for i in range(L) if edges[i][:k - 1] == v]
    blocks = []
    for idx, i in enumerate(pos):
        j = pos[idx + 1] if idx + 1 < len(pos) else pos[0] + L
        blocks.append([t % L for t in range(i, j)])
    return edges, blocks


def swap_witness(w, k, limit=64):
    """Find v and two distinct excursions at v whose swap gives another
    Eulerian circuit (same k-mer multiset) spelling a non-rotation.

    Returns (v, len(e1), len(e2)) or None.
    """
    L = len(w)
    ww = w + w
    cnt = Counter(ww[i:i + k] for i in range(L))
    # vertices whose set of outgoing k-mer edge types has size >= 2
    out_types = defaultdict(set)
    for mer in cnt:
        out_types[mer[:k - 1]].add(mer)
    cand = [v for v, s in out_types.items() if len(s) >= 2]
    cand.sort(key=lambda v: (len(v), v))
    for v in cand[:limit]:
        edges, blocks = excursion_edges(w, v, k)
        if len(blocks) < 2:
            continue
        keys = [tuple(edges[t] for t in b) for b in blocks]
        found = None
        for i in range(len(blocks)):
            j = (i + 1) % len(blocks)
            if keys[i] != keys[j]:
                found = (i, j)
                break
        if found is None:
            continue
        i, j = found
        order = list(range(len(blocks)))
        order[i], order[j] = order[j], order[i]
        new_edges = [edges[t] for oi in order for t in blocks[oi]]
        if any(new_edges[t][1:] != new_edges[(t + 1) % L][:k - 1] for t in range(L)):
            continue
        if Counter(new_edges) != cnt:
            continue
        newword = "".join(e[0] for e in new_edges)
        if newword in ww:
            continue
        return (v, len(blocks[i]), len(blocks[j]))
    return None


# ---------------------------------------------------------------- BEST count

def best_phi(w, k):
    """Exact BEST count Phi_k(w) = T_w * prod_v (outdeg(v)-1)! / prod_e m_e!."""
    L = len(w)
    ww = w + w
    cnt = Counter(ww[i:i + k] for i in range(L))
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

def paircorr(w):
    """Ordered letter-pair counts at every lag, as a tuple of tuples."""
    L = len(w)
    letters = sorted(set(w))
    idx = {a: i for i, a in enumerate(letters)}
    C = [[[0] * L for _ in letters] for _ in letters]
    for x in range(L):
        for t in range(L):
            C[idx[w[x]]][idx[w[(x + t) % L]]][t] += 1
    return tuple(tuple(tuple(row) for row in A) for A in C)


def diff_hist(X, L):
    h = Counter()
    for a in X:
        for b in X:
            h[(b - a) % L] += 1
    return h


# ---------------------------------------------------------------- checks

def main():
    checks = []

    def check(cond, msg):
        if not cond:
            raise SystemExit("FAIL: " + msg)
        checks.append(msg)

    # ---------------- [E] arithmetic ----------------
    def ln2_bracket(terms=200):
        # ln 2 = 2 atanh(1/3) = 2 sum_{k>=0} (1/3)^{2k+1}/(2k+1)
        s = Fraction(0)
        for k in range(terms):
            s += 2 * Fraction(1, 3) ** (2 * k + 1) / (2 * k + 1)
        last = 2 * Fraction(1, 3) ** (2 * terms - 1) / (2 * terms - 1)
        tail = last / (1 - Fraction(1, 9))
        return s, s + tail

    lo, hi = ln2_bracket()
    check(lo > Fraction(69, 100) and hi < Fraction(7, 10),
          "[E] ln2 in (69/100,7/10) by atanh(1/3) series with geometric tail")
    check(12 * Fraction(7, 10) < 9, "[E] ln(4000) < 12 ln 2 < 42/5 = 8.4")
    check(400 * Fraction(42, 5) <= 4000,
          "[E] H_max(L=4000) >= 20 because 20^2 ln 4000 <= 400*8.4 <= 4000")
    K = [[Fraction(19, 20) if a == b else Fraction(1, 60) for b in ACGT] for a in ACGT]
    M = [[Fraction(59, 56) if a == b else Fraction(-1, 56) for b in ACGT] for a in ACGT]
    prod = [[sum(K[i][t] * M[t][j] for t in range(4)) for j in range(4)] for i in range(4)]
    check(prod == [[Fraction(int(i == j)) for j in range(4)] for i in range(4)],
          "[E] K M = I exactly at eps=1/20")

    # ---------------- [A] P family at L = 4000 ----------------
    L = 4000
    p = 20
    # p = 20 <= H_max at L = 4000 by [E]
    V = "A" * (p - 1) + "C"
    Y = [p - 1 + j * p for j in range(L // p)]
    Yset = set(Y)
    S1 = "".join("C" if (i in Yset or i == 0) else "A" for i in range(L))
    S2 = "".join("C" if (i in Yset or i == 18) else "A" for i in range(L))

    for tag, S in (("S1", S1), ("S2", S2), ("rev S1", S1[::-1]), ("rev S2", S2[::-1])):
        check(primitive(S), f"[A] {tag}: primitive")
        check(kstar_ge(S, 16), f"[A] {tag}: 15-windows repeat, so k* >= 16")
        d20, V20 = fold_defects(S, p)
        check(d20 == 1 and primitive(V20),
              f"[A] {tag}: exactly one defect from the minimal-period-20 majority word {V20}, so it is in NP1-home")
        check(r1mult_max(S) >= 2,
              f"[A] {tag}: R1mult fails (max non-loop out-multiplicity {r1mult_max(S)})")
        check(r1_distinct_max(S) >= 2, f"[A] {tag}: distinct-edge R1 fails")
        check(not acag_member(S), f"[A] {tag}: not H_ACAG^bal")
        minW, nuniq = adag_min_unique_weight(S)
        check(minW is not None and minW > ADAG_THRESHOLD,
              f"[A] {tag}: min W over {nuniq} unique 9-mers > 1/20 (scaled {minW})")
        sw = swap_witness(S, 16)
        check(sw is not None,
              f"[A] {tag}: E_16 fails by an explicit excursion swap at {sw[0] if sw else None}")
        check(canon(S) != canon(S[::-1]), f"[A] {tag}: chiral ([S] != [rev S])")
    check(canon(S1) != canon(S2), "[A] [S1] != [S2]")

    X1 = Yset | {0}
    X2 = Yset | {18}
    check(diff_hist(X1, L) == diff_hist(X2, L),
          "[A] C-sets of S1 and S2 have equal difference histograms (homometric)")

    # [F] exact order-16 spectrum collisions
    def d16(w):
        ww = w + w
        return tuple(sorted(Counter(ww[i:i + 16] for i in range(len(w))).items()))

    for a in range(9):
        b = 18 - a
        Wa = [V[i % p] for i in range(L)]
        Wa[a] = "C"
        Wa = "".join(Wa)
        Wb = [V[i % p] for i in range(L)]
        Wb[b] = "C"
        Wb = "".join(Wb)
        check(d16(Wa) == d16(Wb) and canon(Wa) != canon(Wb),
              f"[F] P: defect at {a} and at {b} share D_16 but are distinct classes")
    check(d16(S1) == d16(S2), "[F] P: S1 and S2 share the full order-16 spectrum D_16")

    # validate the lemma "equal difference histogram => equal ordered
    # pair-correlation matrix" on all binary words of length 4..10
    validated = 0
    for LL in range(4, 11):
        seen = defaultdict(list)
        for tup in product("AC", repeat=LL):
            w = "".join(tup)
            X = {i for i, c in enumerate(w) if c == "C"}
            seen[tuple(sorted(diff_hist(X, LL).items()))].append(w)
        for ws in seen.values():
            if len(ws) > 1:
                pc = paircorr(ws[0])
                for w in ws[1:]:
                    if paircorr(w) != pc:
                        raise SystemExit("FAIL: homometry lemma validation")
                validated += 1
    check(True, f"[A] on every binary length 4..10, equal C-set difference histograms imply equal ordered pair-correlation matrices ({validated} collision groups)")

    # ---------------- [B] U family at L = 2000 ----------------
    LU = 2000
    SU = "".join("T" if i == 0 else "C" if i == 100 else "G" if i == 300 else "A"
                 for i in range(LU))
    SU2 = "".join("T" if i == 0 else "C" if i == 100 else "G" if i == 500 else "A"
                  for i in range(LU))
    for tag, S in (("S_U", SU), ("rev S_U", SU[::-1]), ("S_U'", SU2),
                   ("rev S_U'", SU2[::-1])):
        check(primitive(S), f"[B] {tag}: primitive")
        check(sum(1 for c in S if c == "T") == 1 and sum(1 for c in S if c == "C") == 1
              and sum(1 for c in S if c == "G") == 1,
              f"[B] {tag}: three letters of multiplicity 1 (SING)")
        check(kstar_ge(S, 16), f"[B] {tag}: 15-windows repeat, so k* >= 16")
        mind = min_fold_defects(S, LU)
        check(mind >= 2,
              f"[B] {tag}: every divisor fold has >= 2 defects (min {mind}), so not NP1-home")
        check(r1mult_max(S) >= 2, f"[B] {tag}: R1mult fails")
        check(r1_distinct_max(S) >= 2, f"[B] {tag}: distinct-edge R1 fails")
        check(not acag_member(S), f"[B] {tag}: not H_ACAG^bal")
        minW, nuniq = adag_min_unique_weight(S)
        check(minW is not None and minW > ADAG_THRESHOLD,
              f"[B] {tag}: min W over {nuniq} unique 9-mers > 1/20")
        sw = swap_witness(S, 16)
        check(sw is not None,
              f"[B] {tag}: E_16 fails by an explicit excursion swap at {sw[0] if sw else None}")
        check(canon(S) != canon(S[::-1]), f"[B] {tag}: chiral ([S] != [rev S])")

    check(d16(SU) == d16(SU2) and canon(SU) != canon(SU2),
          "[F] U: S_U and S_U' (same isolated marker letters, different positions) share D_16 but are distinct classes")

    # ---------------- [C] binary census ----------------
    for LL in (8, 9, 10, 11, 12, 13):
        prim = ["".join(t) for t in product("AC", repeat=LL) if primitive("".join(t))]
        groups = defaultdict(list)
        for w in prim:
            groups[paircorr(w)].append(w)
        coll = [gs for gs in groups.values() if len({canon(x) for x in gs}) > 1]
        chiral = sum(1 for w in prim if canon(w) != canon(w[::-1]))
        od = set()
        for pp in divisors(LL):
            if pp >= LL:
                continue
            for Vq in map("".join, product("AC", repeat=pp)):
                for x in range(LL):
                    for d in "AC":
                        if d == Vq[x % pp]:
                            continue
                        w = [Vq[i % pp] for i in range(LL)]
                        w[x] = d
                        w = "".join(w)
                        if primitive(w):
                            od.add(w)
        od = sorted(od)
        ogroups = defaultdict(list)
        for w in od:
            ogroups[paircorr(w)].append(w)
        ocoll = [gs for gs in ogroups.values() if len({canon(x) for x in gs}) > 1]
        check(True,
              f"[C] L={LL}: primitive={len(prim)}, chiral={chiral}, "
              f"pair-collision groups={len(coll)}, one-defect words={len(od)}, "
              f"one-defect pair-collision groups={len(ocoll)}")
        if LL == 8:
            same = paircorr("AAACCAAC") == paircorr("AAACAACC")
            check(same and canon("AAACCAAC") != canon("AAACAACC"),
                  "[C] L=8 exact instance: AAACCAAC and AAACAACC collide but are distinct classes")

    # ---------------- [D] BEST validation of the swap test ----------------
    cases = 0
    noexc = 0
    for LL in range(4, 10):
        for tup in product("AC", repeat=LL):
            w = "".join(tup)
            if not primitive(w):
                continue
            for k in range(2, min(4, LL) + 1):
                phi = best_phi(w, k)
                sw = swap_witness(w, k)
                # a found excursion swap is a genuine second circuit class,
                # and Phi == 1 must admit no swap witness at all
                if sw is not None and phi <= 1:
                    raise SystemExit(f"FAIL: false swap witness at {w} k={k} phi={phi}")
                if phi == 1 and sw is not None:
                    raise SystemExit(f"FAIL: Phi=1 but swap witness at {w} k={k}")
                if phi > 1 and sw is None:
                    noexc += 1
                cases += 1
    check(True, f"[D] on {cases} primitive binary cases (L=4..9, orders 2..4): Phi == 1 implies no excursion-swap witness, and every witness has Phi > 1 ({noexc} cases with Phi > 1 need a pair swap instead)")

    print("\n".join("[ok] " + c for c in checks))
    print(f"\nall checks passed ({len(checks)} recorded checks)")


if __name__ == "__main__":
    main()
