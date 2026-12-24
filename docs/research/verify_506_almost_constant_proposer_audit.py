#!/usr/bin/env python3
"""Independent audit checker for almost-constant-proposer-506.md (#506, exactly epsilon = 1/20).

Standard library only, no code shared with the note's verifier.
Run:  python3 -I verify_506_almost_constant_proposer_audit.py [--mutate]

Blocks
  [A] channel algebra (Lemma S) and E X_Q = c(Q)/h by exact enumeration.
  [B] Lemma V(a), V(b) by exact enumeration at L = 5 (the target verifier uses L = 4).
  [C] the sub-band tests as exact inequalities in t = h/H_j in (1, 4/3] (a proof for every L),
      plus a brute-force pass over every h, L = 2..300.
  [D] the read constant: own block sizes, both with math.log and with the note's rational
      log bounds; exhaustive L = 2..20000 at u = 3; the u-monotonicity of every term; an own
      closed-form majorant for every L > 20000.
  [W] the work ratio: the note's "11.3 N_j L" fails at u = 4 (11.58 at L = 10^6); the
      supremum stays below 12 (exhaustive L <= 20000 for u = 3..8, grid to 10^15 for
      u = 3..200, leading-term bound).
  [E] the census with an own C_506 test (Eulerian enumeration, not BEST) and an own CLOSE
      written from the note's text: member count, f <= 3 all in the class, no non-member
      in the class, the six f = 4 residual words, relay-round counts.
  [F] Propositions C1, C2 beyond the census (L = 13..24 exhaustive f = 2, all letters;
      random C1 at L = 20..60), the letter-certified counts (1 at L = 20, not 7), and the
      non-primitive counterexample to C2 as stated.
  [G] Proposition HOM's pair in the home class, separated by an anchored 3-point count.
  [H] the residual family {0, d, 2d, 4d}: members outside H_MR at every L = 13..24.
  [I] ONEDEF0: exact means, Bernoulli variance, closed-form constant for every L >= 3, u >= 3.
  [J] Proposition CB0's last sentence: placement averaging (the note's own Lemma V(b))
      gives count precision 1/(3h) at h = L from O(L(u + ln L)) reads.
  [K] family count: the corrected map family 35 (LC-K audit R-LK-1) + 2 + 4 = 41 <= 128;
      the superseded per-Q count 125 + 6 = 131 > 128 and its Q7 = 18 fix are kept as arithmetic.
  [L] mirror homometry for one defect letter (exact pair spectra).
  [M] the dense random census checks only 4 sampled markers per word: own marker count.

--mutate flips one claim per block; every block must then fail; exit 1.
Exit 0 on success, 1 on failure, 3 if --mutate is not caught by every block.
"""
import itertools
import math
import random
import sys
from fractions import Fraction as Fr

MUT = "--mutate" in sys.argv
NCHK = 0
BAD = {}


def check(blk, cond, msg):
    global NCHK
    NCHK += 1
    if not cond:
        BAD.setdefault(blk, []).append(msg)


# ------------------------------------------------------------------ channel
P_SAME, P_DIFF = Fr(19, 20), Fr(1, 60)
INV_SAME, INV_DIFF = Fr(59, 56), Fr(-1, 56)
RHO = Fr(3307, 3136)
CB = Fr(1, 52500)


def kch(y, x):
    return P_SAME if y == x else P_DIFF


def inv(w, y):
    return INV_SAME if w == y else INV_DIFF


# ------------------------------------------------------------------ words
def count_pat(S, pat):
    """pat: iterable of (residue offset, letter)."""
    h = len(S)
    return sum(1 for x in range(h) if all(S[(x + d) % h] == w for d, w in pat))


def max_gap(res, h):
    r = sorted(set(x % h for x in res))
    if len(r) <= 1:
        return h
    return max([r[i + 1] - r[i] for i in range(len(r) - 1)] + [r[0] + h - r[-1]])


def fits(res, h, L):
    return max_gap(res, h) >= h - L + 1


def canon(S):
    return min(tuple(S[i:] + S[:i]) for i in range(len(S)))


def is_primitive(S):
    h = len(S)
    return all(S[i:] + S[:i] != S for i in range(1, h) if h % i == 0)


def in_C506(S, L):
    """Primitive and singleton L-window fibre, by direct enumeration of every circular word
    with the same window multiset (DFS over (L-1)-letter states)."""
    h = len(S)
    if h < L or not is_primitive(S):
        return False
    S = list(S)
    rem = {}
    for x in range(h):
        w = tuple(S[(x + j) % h] for j in range(L))
        rem[w] = rem.get(w, 0) + 1
    target = canon(S)
    path = S[:L - 1]
    found = [False]

    def dfs():
        if found[0]:
            return
        if len(path) == h + L - 1:
            if path[h:] == path[:L - 1] and canon(path[:h]) != target:
                found[0] = True
            return
        pre = tuple(path[len(path) - (L - 1):]) if L > 1 else ()
        for c in range(4):
            w = pre + (c,)
            if rem.get(w, 0) > 0:
                rem[w] -= 1
                path.append(c)
                dfs()
                path.pop()
                rem[w] += 1

    dfs()
    return not found[0]


def plurality(S):
    c = [S.count(x) for x in range(4)]
    m = max(c)
    return (c.index(m) if c.count(m) == 1 else None), c


# ------------------------------------------------------------------ the exact procedure, from the note's text
PRIME = 2 ** 61 - 1
JR = 4


def smax(L):
    return 9 * L // 10


def span_cap(L, r):
    sm = smax(L)
    if r == 3:
        return sm
    cap = 64 * math.comb(sm, 2)
    lo, hi = 0, sm                      # 4^r C(s, r-1) is nondecreasing in s
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if 4 ** r * math.comb(mid, r - 1) <= cap:
            lo = mid
        else:
            hi = mid - 1
    return lo


def rule_B(S, L, a, f):
    """Exact anchor rule: returns (pattern as [(offset, letter)], certification) or None."""
    h = len(S)
    arms = []
    for b in range(4):
        if b != a and f[b] == 1:
            arms.append(((0, 0, 0, b, b), [(0, b)]))
    for g in range(1, L):
        for b in range(4):
            for c in range(4):
                if b == a and c == a:
                    continue
                if count_pat(S, [(0, b), (g, c)]) == 1:
                    arms.append(((1, (b == a) + (c == a), g, b, c), [(0, b), (g, c)]))
    arms.sort(key=lambda t: t[0])
    small = [b for b in range(4) if b != a and 1 <= f[b] <= 4]
    for key, pat in arms:
        span = key[2]
        if small:
            return pat, ("marker" if span <= smax(L) else "letter")
        if span <= smax(L):
            return pat, "marker"
    return None


def lin_step(S, L, a, f, known, use_lin=True):
    h = len(S)
    if not use_lin:
        return None
    U = [e for e in range(h) if e not in known]
    Uset = set(U)
    nonA = [b for b in range(4) if b != a]
    miss = {b: f[b] - sum(1 for v in known.values() if v == b) for b in nonA}
    if min(miss.values()) < 0:
        return None
    lets = [b for b in nonA if miss[b] > 0]
    idx = {}
    for u in U:
        for b in lets:
            idx[(u, b)] = len(idx)
    nv = len(idx)
    eqs = []
    for b in lets:
        eqs.append(({idx[(u, b)]: 1 for u in U}, miss[b]))
    if sum(miss.values()) <= 1:
        G = range(1, L)
    else:
        G = [g for g in range(1, L) if all((u + g) % h not in Uset for u in U)]
    for g in G:
        for b in nonA:
            for c in nonA:
                tot = count_pat(S, [(0, b), (g, c)])
                kk = sum(1 for x, v in known.items() if v == b and known.get((x + g) % h) == c)
                row = {}
                for u in U:
                    if c in lets and known.get((u - g) % h) == b:
                        row[idx[(u, c)]] = row.get(idx[(u, c)], 0) + 1
                    if b in lets and known.get((u + g) % h) == c:
                        row[idx[(u, b)]] = row.get(idx[(u, b)], 0) + 1
                eqs.append((row, tot - kk))
    val = [None] * nv
    while True:
        moved = False
        for row, rhs in eqs:
            rest = rhs - sum(cf * val[j] for j, cf in row.items() if val[j] is not None)
            free = [j for j in row if val[j] is None and row[j]]
            if rest < 0:
                return None
            if not free:
                if rest != 0:
                    return None
                continue
            if rest == 0:
                for j in free:
                    val[j] = 0
                moved = True
            elif rest == sum(row[j] for j in free):
                for j in free:
                    val[j] = 1
                moved = True
        if not moved:
            break
    fr = [j for j in range(nv) if val[j] is None]
    if fr:
        col = {j: i for i, j in enumerate(fr)}
        mat = []
        for row, rhs in eqs:
            rest = rhs - sum(cf * val[j] for j, cf in row.items() if val[j] is not None)
            v = [0] * (len(fr) + 1)
            for j, cf in row.items():
                if val[j] is None:
                    v[col[j]] = cf % PRIME
            v[-1] = rest % PRIME
            mat.append(v)
        r = 0
        for cidx in range(len(fr)):
            p = next((i for i in range(r, len(mat)) if mat[i][cidx]), None)
            if p is None:
                return None              # not full column rank mod p
            mat[r], mat[p] = mat[p], mat[r]
            iv = pow(mat[r][cidx], PRIME - 2, PRIME)
            mat[r] = [(x * iv) % PRIME for x in mat[r]]
            for i in range(len(mat)):
                if i != r and mat[i][cidx]:
                    fct = mat[i][cidx]
                    mat[i] = [(x - fct * y) % PRIME for x, y in zip(mat[i], mat[r])]
            r += 1
        if any(mat[i][-1] for i in range(r, len(mat))):
            return None
        for j, i in col.items():
            x = mat[i][-1]
            if x not in (0, 1):
                return None
            val[j] = x
    for row, rhs in eqs:
        if sum(cf * val[j] for j, cf in row.items()) != rhs:
            return None
    out = dict(known)
    for u in U:
        out[u] = a
    for (u, b), j in idx.items():
        if val[j] == 1:
            if out[u] != a:
                return None
            out[u] = b
    return out


def close_exact(S, L, a, f, Q, x0, use_lin=True, jr=JR, stats=None):
    """Stages E-G from the anchor Q (residue offsets, occurrence x0). Returns the word read
    relative to x0, or None."""
    h = len(S)
    T = lambda e: S[(x0 + e) % h]
    Qd = {d % h: w for d, w in Q}
    known = {}
    for e in range(h):
        if e in Qd:
            known[e] = Qd[e]
        elif fits(list(Qd) + [e], h, L):
            hits = [b for b in range(4) if b != a and count_pat(S, [((x0 + d) % h, w) for d, w in Q] + [((x0 + e) % h, b)]) == 1]
            known[e] = hits[0] if len(hits) == 1 else a
    rounds = 0
    nonA = [b for b in range(4) if b != a]
    while True:
        if len(known) == h:
            break
        if all(sum(1 for v in known.values() if v == b) == f[b] for b in nonA):
            for e in range(h):
                known.setdefault(e, a)
            break
        if rounds == jr:
            known = lin_step(S, L, a, f, known, use_lin)
            break
        rounds += 1
        defs = sorted(e for e, v in known.items() if v != a)
        cands = set()
        for b in nonA:
            if f[b] >= 1 and sum(1 for v in known.values() if v == b) == f[b]:
                cands.add(((0, b),))
        for p in defs:
            for q in known:
                if q != p:
                    cands.add(((0, known[p]), ((q - p) % h, known[q])))
        if len(defs) >= 3:
            k = len(defs)
            for i in range(k):
                tri = [defs[i], defs[(i + 1) % k], defs[(i + 2) % k]]
                if len(set(tri)) == 3 and fits(tri, h, L):
                    cands.add(tuple(((p - tri[0]) % h, known[p]) for p in tri))
        usable = []
        for R in sorted(cands, key=lambda R: (-len(R), R)):          # a different order from the target
            occ = [x for x in range(h) if all(known.get((x + d) % h) == w for d, w in R)]
            truecount = count_pat(S, R)
            if occ and truecount == len(occ):
                usable.append((R, occ))
        new = {}
        for e in range(h):
            if e in known:
                continue
            done = False
            for R, occ in usable:
                for x in occ:
                    sh = (e - x) % h
                    if not fits([(x + d) % h for d, _ in R] + [e], h, L):
                        continue
                    if any(((y + sh) % h) not in known for y in occ if y != x):
                        continue
                    hits = []
                    for b in nonA:
                        tot = count_pat(S, list(R) + [(sh, b)])
                        kn = sum(1 for y in occ if y != x and known[(y + sh) % h] == b)
                        if tot - kn == 1:
                            hits.append(b)
                    new[e] = hits[0] if len(hits) == 1 else a
                    done = True
                    break
                if done:
                    break
        if not new:
            known = lin_step(S, L, a, f, known, use_lin)
            break
        known.update(new)
    if stats is not None:
        stats["rounds"] = rounds
    if known is None or len(known) != h:
        return None
    return [known[e] for e in range(h)]


def F_markers(S, L, a):
    h = len(S)
    out = []
    for r in range(3, 7):
        s = span_cap(L, r)
        for offs in itertools.combinations(range(1, s + 1), r - 1):
            seen = {}
            for x in range(h):
                key = (S[x],) + tuple(S[(x + d) % h] for d in offs)
                if all(v == a for v in key):
                    continue
                seen.setdefault(key, []).append(x)
            for key, xs in seen.items():
                if len(xs) == 1:
                    out.append(([(0, key[0])] + list(zip(offs, key[1:])), xs[0]))
    return out


def home(S, L, use_lin=True, jr=JR, marker_cap=None, rng=None):
    """Membership in H_MR(L) (band condition separate). Returns (bool, info)."""
    h = len(S)
    a, f = plurality(S)
    if a is None:
        return False, {"why": "no majority"}
    rb = rule_B(S, L, a, f)
    if rb is not None:
        Q, cert = rb
        x0 = next(x for x in range(h) if all(S[(x + d) % h] == w for d, w in Q))
        st = {}
        w = close_exact(S, L, a, f, Q, x0, use_lin, jr, st)
        return w == [S[(x0 + e) % h] for e in range(h)], {"anchor": Q, "cert": cert, "rounds": st.get("rounds")}
    mk = F_markers(S, L, a)
    if not mk:
        return False, {"why": "no marker"}
    nmk = len(mk)
    if marker_cap is not None and nmk > marker_cap:
        mk = rng.sample(mk, marker_cap)
    worst = 0
    for Q, x0 in mk:
        st = {}
        if close_exact(S, L, a, f, Q, x0, use_lin, jr, st) != [S[(x0 + e) % h] for e in range(h)]:
            return False, {"why": "F marker fails", "anchor": Q}
        worst = max(worst, st["rounds"])
    return True, {"anchor": "F", "nmarkers": nmk, "rounds": worst, "cert": "marker"}


def words_with_defects(h, f, letters):
    out = set()
    for pos in itertools.combinations(range(1, h), f - 1):
        P = (0,) + pos
        for ls in itertools.product(letters, repeat=f):
            S = [0] * h
            for p, l in zip(P, ls):
                S[p] = l
            out.add(canon(S))
    return [list(s) for s in sorted(out)]


# ================================================================== [A]
def blk_A():
    b = "A"
    off = INV_DIFF if not MUT else Fr(-1, 57)
    for w in range(4):
        for x in range(4):
            m1 = sum(kch(y, x) * (INV_SAME if y == w else off) for y in range(4))
            m2 = sum(kch(y, x) * (INV_SAME if y == w else off) ** 2 for y in range(4))
            check(b, m1 == (1 if w == x else 0), "unbiased")
            check(b, m2 == (RHO if w == x else Fr(59, 3136)), "second moment")
    rng = random.Random(77)
    n = 0
    for h in (5, 6, 7, 8):
        for _ in range(3):
            S = [rng.choice([0, 0, 0, 1, 2]) for _ in range(h)]
            for r in (1, 2, 3):
                for _ in range(4):
                    cols = sorted(rng.sample(range(4), r))
                    pat = [(d, rng.randrange(4)) for d in cols]
                    tot = Fr(0)
                    for s in range(h):
                        for ys in itertools.product(range(4), repeat=r):
                            pr, v = Fr(1), Fr(1)
                            for (d, w), y in zip(pat, ys):
                                pr *= kch(y, S[(s + d) % h])
                                v *= inv(w, y)
                            tot += pr * v
                    check(b, tot / h == Fr(count_pat(S, pat), h), "E X_Q")
                    n += 1
    return n


# ================================================================== [B]
def exact_moments(S, L, stat):
    h = len(S)
    m1 = m2 = Fr(0)
    for s in range(h):
        win = [S[(s + j) % h] for j in range(L)]
        for ys in itertools.product(range(4), repeat=L):
            pr = Fr(1)
            for y, x in zip(ys, win):
                pr *= kch(y, x)
            v = stat(ys)
            m1 += pr * v
            m2 += pr * v * v
    return m1 / h, m2 / h - (m1 / h) ** 2


def blk_B():
    b = "B"
    L = 5
    words = [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 2, 0], [0, 0, 1, 0, 1, 0, 0, 0]]
    worst = Fr(0)
    n = 0
    for S in words:
        h = len(S)
        for r in (1, 2, 3):
            got = None
            for offs in itertools.combinations(range(1, 4), r - 1):
                for x0 in range(h):
                    pat = [(0, S[x0])] + [(d, S[(x0 + d) % h]) for d in offs]
                    if count_pat(S, pat) == 1:
                        got = pat
                        break
                if got:
                    break
            if not got:
                continue
            q = L - got[-1][0]

            def st(ys, pat=got, q=q):
                t = Fr(0)
                for j in range(q):
                    v = Fr(1)
                    for d, w in pat:
                        v *= inv(w, ys[j + d])
                    t += v
                return t / q
            mean, var = exact_moments(S, L, st)
            bound = ((r * r - r + 1) * RHO ** r + Fr(1, h)) / q
            check(b, mean == Fr(1, h) if not MUT else mean == Fr(1, h + 1), "V(a) mean")
            check(b, var <= bound, "V(a) variance")
            worst = max(worst, var / bound)
            n += 1
        a, f = plurality(S)
        for bl in range(4):
            if bl != a and f[bl]:
                mean, var = exact_moments(S, L, lambda ys, bl=bl: sum((inv(bl, y) for y in ys), Fr(0)) / L)
                check(b, mean == Fr(f[bl], h), "V(b) mean")
                check(b, var <= (RHO + Fr(f[bl] ** 2, h)) / L, "V(b) variance")
                n += 1
    return n, float(worst)


# ================================================================== [C]
def blk_C():
    b = "C"
    # scale-free form: multiply by H_j; t = h/H_j in (1, 4/3]; eps' = 1/16; delta' = 1/5 (times 1/H_j^2)
    e = Fr(1, 16) if not MUT else Fr(1, 12)
    t = Fr(4, 3)          # every inequality below is monotone in t, so t = 4/3 (and t -> 1) are the extremes
    lo, hi = Fr(11, 16), Fr(5, 4)
    for tt in (Fr(1), t):
        check(b, 1 / tt - e >= lo and 1 / tt + e <= hi, "count 1 passes at t = %s" % tt)
        check(b, 2 / tt - e > hi, "count >= 2 rejected")
        check(b, e < lo, "count 0 rejected")
        check(b, tt * e <= Fr(1, 12), "h eps <= 1/12")
        check(b, 2 * e < 1 / tt, "majority gap")
        for fb in range(0, 60):
            rmin = (Fr(fb) / tt - e) / (1 / tt + e)
            rmax = (Fr(fb) / tt + e) / (1 / tt - e)
            if fb <= 4:
                check(b, fb - Fr(1, 2) < rmin and rmax < fb + Fr(1, 2), "ratio rounds to f_b")
            else:
                check(b, rmin > Fr(9, 2), "f_b >= 5 stays above 4.5")
    # reciprocal rounding: delta (2 h^2 + h) < 1  <=>  (2 t^2 + t/H_j)/5 < 1; worst H_j = L = 2
    check(b, (2 * t * t + t / 2) / 5 < 1, "1/Z rounding")
    # brute force on every h, L = 2..300, exact rationals
    n = 0
    for L in range(2, 301):
        cover = set()
        for j in range(3):
            Hj = Fr(4, 3) ** j * L
            ep, dl = 1 / (16 * Hj) if not MUT else 1 / (12 * Hj), 1 / (5 * Hj * Hj)
            for h in range(L + 1, 2 * L):
                if not (Hj < h <= Fr(4, 3) * Hj):
                    continue
                cover.add(h)
                ok_ = (Fr(11, 16) / Hj <= Fr(1, h) - ep and Fr(1, h) + ep <= Fr(5, 4) / Hj
                       and Fr(2, h) - ep > Fr(5, 4) / Hj and ep < Fr(11, 16) / Hj and h * ep <= Fr(1, 12)
                       and dl * (2 * h * h + h) < 1)
                check(b, ok_, "band test L=%d h=%d" % (L, h))
                n += 1
        check(b, cover == set(range(L + 1, 2 * L)), "three sub-bands cover")
    return n


# ================================================================== [D] read constant
R = {r: INV_SAME ** r for r in range(1, 8)}
R2sq, R6sq, R7sq, R3sq = float(R[2] ** 2), float(R[6] ** 2), float(R[7] ** 2), float(R[3] ** 2)
VM = 31 * RHO ** 6 + Fr(1, 3)
_KF = {}


def KF(L):
    if L not in _KF:
        _KF[L] = sum((4 ** r - 1) * math.comb(span_cap(L, r), r - 1) for r in range(3, 7))
    return _KF[L]


def lnb(x, rational):
    return 0.6932 * int(x).bit_length() if rational else math.log(x)


def blocks(L, u, j, rational=True):
    Hj = float(Fr(4, 3) ** j * L)
    e2 = (16 * Hj) ** 2
    KA = 16 * L - 12
    beta = (0.6932 if rational else math.log(2)) * (u + 4)
    mA = math.ceil(2 * R2sq * e2 * (beta + lnb(2 * KA, rational)))
    K = KF(L)
    JE = math.ceil(math.log2(K)) if K > 1 else 0
    base = math.ceil(2 * R6sq * e2)
    mel = [base * (u + i + 8) for i in range(JE)]
    q = L - smax(L)
    V = max(float(VM) / q, float(RHO + Fr(16, 3)) / L)
    mC = math.ceil(64 * V * 25 * Hj ** 4)
    gC = -(-(u + 4) // 2)
    H = 2 * L
    mE = math.ceil(2 * R7sq * (3 * H) ** 2 * (beta + lnb(6 * H * 9, rational)))
    mT = math.ceil(2 * R3sq * (3 * H) ** 2 * (beta + lnb(2 * H * 9, rational)))
    N = mA + sum(mel) + gC * mC + 5 * mE + 4 * mT
    work = (2 * KA * mA + 6 * sum(math.ceil(K / 2 ** i) * mel[i] for i in range(JE))
            + 6 * L * gC * mC + 21 * H * 5 * mE + 3 * H * 4 * mT)
    scale = float(CB) * Hj ** 4 * u / L
    return {"ratio": N / scale, "work": work / (N * L), "N": N, "cert": gC * mC / scale,
            "terms": [mA / scale, sum(mel) / scale, gC * mC / scale, (5 * mE + 4 * mT) / scale]}


def blk_D():
    b = "D"
    cmr = 5e10 if not MUT else 4.85e10
    worst, arg = 0.0, None
    worst_ln = 0.0
    for L in range(2, 20001):
        for j in range(3):
            p = blocks(L, 3, j, True)
            if p["ratio"] > worst:
                worst, arg = p["ratio"], (L, j)
            worst_ln = max(worst_ln, blocks(L, 3, j, False)["ratio"]) if L <= 3000 else worst_ln
    check(b, worst <= cmr, "c_MR suffices on L <= 20000 (rational logs): %.6g" % worst)
    check(b, abs(worst_ln - 4.8524e10) < 1e7, "the note's 4.8524e10 is the math.log value")
    # u-monotonicity: each term divided by u is largest at u = 3
    for L in (2, 3, 5, 10, 37, 100, 999, 20000):
        for j in range(3):
            t3 = blocks(L, 3, j)["terms"]
            for u in range(4, 61):
                tu = blocks(L, u, j)["terms"]
                check(b, all(x <= y * (1 + 1e-12) for x, y in zip(tu, t3)), "term-wise u = 3 worst L=%d u=%d" % (L, u))
    # closed form for L > 20000, every u >= 3 (H_j >= L, H <= 2L, (u + k)/u <= 1 + k/3, gC/u <= 4/3)
    cert_cap = 4 / 3 * (64 * 25 * 10 * float(VM) + 1e-9) / float(CB)
    def rest(L):
        lnL = math.log(L)
        JE = 2 * math.log2(L) + 9
        tA = (2 * R2sq * 256 * (0.6932 * 7 / 3 + (0.6932 * (math.log2(32 * L) + 1)) / 3) + 1 / L ** 2)
        tEl = (2 * R6sq * 256 + 1 / L ** 2) * (JE * (1 + 8 / 3) + JE * JE / 6)
        tEt = (5 * 2 * R7sq * 144 * (0.6932 * 7 / 3 + 0.6932 * (math.log2(108 * L) + 1) / 3)
               + 4 * 2 * R3sq * 144 * (0.6932 * 7 / 3 + 0.6932 * (math.log2(36 * L) + 1) / 3) + 9 / L ** 2)
        return (tA + tEl + tEt) / float(CB) / L
    prev = rest(20001)
    for k in range(1, 500):
        L = 20001 * 1.07 ** k
        v = rest(L)
        check(b, v <= prev * (1 + 1e-12), "majorant decreasing")
        prev = v
    for L in (20001, 50000, 10 ** 6, 10 ** 9):
        p = blocks(L, 3, 0)
        check(b, p["ratio"] - p["cert"] <= rest(L), "majorant dominates at L=%d" % L)
    check(b, cert_cap + rest(20001) < cmr, "closed form below c_MR: %.6g" % (cert_cap + rest(20001)))
    return worst, arg, cert_cap + rest(20001)


# ================================================================== [W] work ratio
def blk_W():
    b = "W"
    cap = 12 if not MUT else 11.3
    worst, arg = 0.0, None
    for L in range(2, 20001):
        for u in range(3, 9):
            for j in range(3):
                w = blocks(L, u, j)["work"]
                if w > worst:
                    worst, arg = w, (L, u, j)
    for L in [int(10 ** (e / 8)) for e in range(35, 121)]:
        for u in list(range(3, 21)) + [30, 50, 100, 200]:
            for j in range(3):
                w = blocks(L, u, j)["work"]
                if w > worst:
                    worst, arg = w, (L, u, j)
    # the guard: N_j >= g_C m_C >= 5 x 10^5 L^3 for every L (so deterministic K L^4 work is <= (K/5e5) n L)
    mn = min(4 * math.ceil(64 * max(float(VM) / (L - smax(L)), float(RHO + Fr(16, 3)) / L) * 25 * float(L) ** 4) / L ** 3
             for L in range(2, 20001))
    check(b, mn >= 5e5, "g_C m_C / L^3 >= 5e5: min %.4g" % mn)
    w4 = blocks(10 ** 6, 4, 0)["work"]
    check(b, w4 > 11.3, "the note's 11.3 fails at L = 10^6, u = 4: %.4f" % w4)
    # leading term as L -> infinity: 6 (certification) + 6 * 128 * 0.81 * 2 R6^2 256 * (2u + 18) / (gC * 64 * 25 * 10 * VM)
    lead = max(6 + 6 * 128 * 0.81 * 2 * R6sq * 256 * (2 * u + 18) / (-(-(u + 4) // 2) * 64 * 25 * 10 * float(VM))
               for u in range(3, 400))
    check(b, lead < 12, "leading term %.4f" % lead)
    check(b, worst <= cap, "work ratio supremum %.4f at %s" % (worst, arg))
    return worst, arg, w4, lead, mn


# ================================================================== [E] census
def blk_E():
    b = "E"
    members = 0
    inclass = 0
    nonmem_in = 0
    le3_fail = []
    f4_out = []
    rounds = {}
    for L, fmax, lets in [(6, 4, [1]), (7, 4, [1]), (8, 4, [1]), (9, 4, [1]), (10, 4, [1]),
                          (11, 3, [1]), (12, 3, [1]), (8, 3, [1, 2])]:
        for h in range(L + 1, 2 * L):
            for f in range(1, fmax + 1):
                if 2 * f >= h:
                    continue
                for S in words_with_defects(h, f, lets):
                    mem = in_C506(S, L)
                    ok_, info = home(S, L, use_lin=not MUT)
                    if not mem:
                        if ok_:
                            nonmem_in += 1
                        continue
                    members += 1
                    if ok_:
                        inclass += 1
                        rounds[info["rounds"]] = rounds.get(info["rounds"], 0) + 1
                    elif f <= 3:
                        le3_fail.append((L, S))
                    else:
                        f4_out.append((L, "".join("aB"[x] for x in S)))
    check(b, members == 5172, "members %d" % members)
    check(b, nonmem_in == 0, "non-member in class")
    check(b, not le3_fail, "f <= 3 failures %s" % le3_fail[:3])
    check(b, len(f4_out) == 6, "six f = 4 outside: %s" % f4_out)
    check(b, rounds == {0: 4888, 1: 249, 2: 29}, "relay rounds %s" % rounds)
    # the six are three mirror pairs, each with defect set {0, d, 2d, 4d} up to rotation/mirror
    def dset(s):
        return [i for i, c in enumerate(s) if c == "B"]
    for L, s in f4_out:
        S = [1 if c == "B" else 0 for c in s]
        mir = canon([S[(-i) % len(S)] for i in range(len(S))])
        check(b, any(L2 == L and canon([1 if c == "B" else 0 for c in s2]) == mir for L2, s2 in f4_out), "mirror pair")
        h = len(S)
        P = set(dset(s))
        ok_ = False
        for x in range(h):
            for sg in (1, -1):
                Q = sorted(((p - x) * sg) % h for p in P)
                d = Q[1]
                if Q == [0, d, 2 * d, 4 * d]:
                    ok_ = True
        check(b, ok_, "shape {0,d,2d,4d}")
    return members, inclass, sorted(f4_out), rounds


# ================================================================== [F] C1, C2
def blk_F():
    b = "F"
    n = 0
    letter_cert = 0
    for L in range(13, 25):
        for h in range(L + 1, 2 * L):
            for S in words_with_defects(h, 2, [1, 2, 3] if L <= 16 else [1]):
                if not is_primitive(S):
                    continue
                ok_, info = home(S, L)
                check(b, ok_, "C2 L=%d S=%s" % (L, S))
                n += 1
    lc = {}
    for L, lets in ((11, [1, 2, 3]), (12, [1, 2, 3]), (20, [1])):
        for h in range(L + 1, 2 * L):
            for S in words_with_defects(h, 2, lets):
                if is_primitive(S):
                    ok_, info = home(S, L)
                    check(b, ok_, "C2 L=%d" % L)
                    if info.get("cert") == "letter":
                        lc[L] = lc.get(L, 0) + 1
    letter_cert = lc
    # the note says "binary L = 20, h = 39, delta = 19: seven such words"; there is one at L = 20,
    # and the seven of the target verifier are 3 at L = 11 (h = 21), 3 at L = 12 (h = 23), 1 at L = 20
    check(b, lc == ({11: 3, 12: 3, 20: 1} if not MUT else {20: 7}), "letter-certified counts %s" % lc)
    rng = random.Random(9)
    for _ in range(60):
        L = rng.randrange(20, 61)
        h = rng.randrange(L + 1, 2 * L)
        f = rng.randrange(1, 9)
        S = [0] * h
        P = rng.sample(range(h), f)
        S[P[0]] = 1
        for p in P[1:]:
            S[p] = rng.choice([2, 3])
        if plurality(S)[0] != 0:
            continue
        ok_, info = home(S, L)
        check(b, ok_ and info["rounds"] == 0 and len(info["anchor"]) == 1, "C1")
        n += 1
    # C2 as stated (no primitivity hypothesis) is false: aabaab, L = 4, h = 6, f = 2
    S = [0, 0, 1, 0, 0, 1]
    ok_, _ = home(S, 4)
    check(b, (not ok_) if not MUT else ok_, "non-primitive f = 2 word outside H_MR")
    check(b, not in_C506(S, 4), "and outside C_506")
    return n, letter_cert


# ================================================================== [G] HOM
def blk_G():
    b = "G"
    h, L = 40, 30
    S1 = [1 if i in {0, 1, 4, 10, 12, 17} else 0 for i in range(h)]
    S2 = [1 if i in {0, 1, 8, 11, 13, 17} else 0 for i in range(h)]
    for g in range(1, h):
        for x in range(2):
            for y in range(2):
                check(b, count_pat(S1, [(0, x), (g, y)]) == count_pat(S2, [(0, x), (g, y)]), "pair spectra")
    for S in (S1, S2):
        check(b, in_C506(S, L), "member")
        ok_, info = home(S, L)
        check(b, ok_ and info["anchor"] == [(0, 1), (1, 1)], "in class, anchor CC")
    c1, c2 = count_pat(S1, [(0, 1), (1, 1), (4, 1)]), count_pat(S2, [(0, 1), (1, 1), (4, 1)])
    check(b, (c1, c2) == ((1, 0) if not MUT else (0, 0)), "anchored triple separates")
    return c1, c2


# ================================================================== [H] residual family
def blk_H():
    b = "H"
    out = []
    tested = 0
    for L in range(13, 25):
        for h in range(L + 1, 2 * L):
            for d in range(1, h):
                P = {0, d % h, (2 * d) % h, (4 * d) % h}
                if len(P) != 4:
                    continue
                S = [1 if i in P else 0 for i in range(h)]
                if 8 >= h or not in_C506(S, L):
                    continue
                tested += 1
                ok_, _ = home(S, L)
                if not ok_:
                    out.append((L, h, d))
    perL = {}
    for L, h, d in out:
        perL.setdefault(L, set()).add(h)
    check(b, (sorted(perL) == list(range(13, 25))) if not MUT else not perL,
          "members outside H_MR with defects {0,d,2d,4d} at every L = 13..24: %s" % sorted(perL))
    return tested, len(out), {L: sorted(v) for L, v in sorted(perL.items())}


# ================================================================== [I] ONEDEF0
def blk_I():
    b = "I"
    lam = Fr(14, 15)
    for L in range(3, 40):
        ea = (L - 1) * P_SAME + P_DIFF
        ec = P_SAME + (L - 1) * P_DIFF
        eb = L * P_DIFF
        check(b, ea - ec == (L - 2) * lam and ec - eb == lam, "means")
    check(b, max(P_SAME * (1 - P_SAME), P_DIFF * (1 - P_DIFF)) == Fr(19, 400), "Bernoulli variance")
    # closed form: m0 = ceil(2 (19L/400 + L lam/6)(2/lam)^2 (u+3) ln 2) <= k0 L (u+3) + 1, so
    # m0 / (1e-8 L (u + ln L)) <= 1e8 (k0 (u+3)/(u + ln 3) + 1/(L (u + ln L))), largest at L = 3, u = 3
    k0 = 2 * (19 / 400 + 14 / 90) * (15 / 7) ** 2 * math.log(2)
    bound = 1e8 * (k0 * 6 / (3 + math.log(3)) + 1 / (3 * (3 + math.log(3))))
    cap = 1e9 if not MUT else 1.9e8
    check(b, bound <= cap, "ONEDEF0 constant, every L >= 3, u >= 3: %.4g" % bound)
    for L in (3, 4, 10, 10 ** 3, 10 ** 9):
        for u in (3, 4, 7, 30):
            m0 = math.ceil(2 * (19 * L / 400 + L * 14 / 90) * (15 / 7) ** 2 * (u + 3) * math.log(2))
            check(b, m0 / (1e-8 * L * (u + math.log(L))) <= bound, "grid point under the closed form")
    return bound


# ================================================================== [J] CB0
def blk_J():
    b = "J"
    # at h = L the letter average Z = (1/L) sum_j M(c, Y_j) of a^{L-1}c has E Z = 1/L exactly and
    # Var Z = Var(Z | start) <= rho/L (the window always holds the one c): exact enumeration
    for L in (3, 4, 5, 6):
        S = [0] * (L - 1) + [1]
        mean, var = exact_moments(S, L, lambda ys: sum((inv(1, y) for y in ys), Fr(0)) / L)
        check(b, mean == Fr(1, L), "E Z = 1/L")
        exact = ((RHO - 1) + (L - 1) * Fr(59, 3136)) / (L * L)
        check(b, var == (exact if not MUT else RHO / L) and var <= RHO / L, "Var Z = ((rho-1) + (L-1) 59/3136)/L^2 <= rho/L")
    # Bernstein: precision 1/(3L) with failure 2^{-u}/(4 L) from m = 2(rho/L + (59/56 + 1/56) /(9L)) (3L)^2 ln(8L 2^u)
    # reads, which is <= 66 L (u + ln L) for L >= 2: linear in L, against the note's "order L^2".
    for L in (2, 10, 1000, 10 ** 6, 10 ** 12):
        for u in (3, 10, 40):
            m = 2 * (float(RHO) / L + (60 / 56) / (9 * L)) * (3 * L) ** 2 * (math.log(8 * L) + u * math.log(2))
            check(b, m <= 66 * L * (u + math.log(L)), "Bernstein count O(L (u + ln L))")
            mA = 2 * R2sq * 256 * L * L * (0.6932 * (u + 4) + math.log(32 * L - 24))
            check(b, mA > 437 * L * L * (u + math.log(L)) - 1, "the note's m_A bound (single placement)")
    return True


# ================================================================== [K] family count
def blk_K():
    b = "K"
    # Repair-time change (R-AC-1): this block first tested the finding against the map's per-Q
    # count k = 30 + 5 Q7 = 125 (Q7 = 19): with MR_0..2, ONEDEF0, TWIN and TWIN0 that is 131 > 128.
    # The map's LC-K audit (R-LK-1) corrected the count: H7^Q is nondecreasing in Q and the arms sit
    # inside one extended branch, so k = 30 + 5 = 35 at every fixed Q7.  The block now checks the
    # corrected count; the superseded arithmetic is kept.
    old = 30 + 5 * 19
    check(b, old == 125 and old + 4 + 2 > 128, "superseded per-Q count: 125 + 6 = 131 > 128")
    check(b, 30 + 5 * 18 + 6 <= 128, "superseded fix: Q7 = 18 gives 126")
    k_map = 30 + 5
    check(b, k_map == 35, "corrected map family (R-LK-1): 35 at any fixed Q7")
    total = k_map + 2 + 4
    check(b, total == 41 and total <= 128, "with TWIN, TWIN0, MR_0..2, ONEDEF0: %d <= 128" % total)
    if MUT:
        check(b, total > 128, "mutation: the superseded claim that the family exceeds 128")
    return total


# ================================================================== [L] mirror homometry
def blk_L():
    b = "L"
    rng = random.Random(4)
    for _ in range(40):
        h = rng.randrange(8, 30)
        S = [0] * h
        for p in rng.sample(range(h), rng.randrange(2, 7)):
            S[p] = 1
        Mi = [S[(-i) % h] for i in range(h)]
        if MUT:
            Mi = Mi[1:] + [Mi[0]] if Mi.count(1) < 0 else [1 - x for x in Mi]
        same = all(count_pat(S, [(0, x), (g, y)]) == count_pat(Mi, [(0, x), (g, y)])
                   for g in range(1, h) for x in range(2) for y in range(2))
        check(b, same, "mirror pair spectra equal")
    return 40


# ================================================================== [M] dense census sampling
def blk_M():
    b = "M"
    rng = random.Random(31)
    L, f = 100, 40
    while True:
        h = rng.randrange(101, 200)
        S = [0] * h
        for p in rng.sample(range(h), f):
            S[p] = 1
        a, fc = plurality(S)
        if a is not None and rule_B(S, L, a, fc) is None and is_primitive(S):
            break
    nm = len(F_markers(S, L, a))
    check(b, nm > 4 * 100 if not MUT else nm <= 4, "markers in F for one dense word: %d (the target checks 4)" % nm)
    return h, nm


def main():
    res = {}
    for name, fn in [("A", blk_A), ("B", blk_B), ("C", blk_C), ("D", blk_D), ("W", blk_W), ("E", blk_E),
                     ("F", blk_F), ("G", blk_G), ("H", blk_H), ("I", blk_I), ("J", blk_J), ("K", blk_K),
                     ("L", blk_L), ("M", blk_M)]:
        res[name] = fn()
        if "-v" in sys.argv:
            print(name, res[name], BAD.get(name, [])[:2], flush=True)
    blocks_ = "ABCDWEFGHIJKLM"
    if MUT:
        caught = [x for x in blocks_ if x in BAD]
        print("mutations caught: %d/%d (%s)" % (len(caught), len(blocks_), "".join(caught)))
        sys.exit(1 if len(caught) == len(blocks_) else 3)
    if BAD:
        for k in sorted(BAD):
            print("FAIL [%s] %d: %s" % (k, len(BAD[k]), BAD[k][:3]))
        sys.exit(1)
    print("OK: %d checks passed (%s)" % (NCHK, "; ".join("%s=%s" % (k, res[k]) for k in blocks_)))


if __name__ == "__main__":
    main()
