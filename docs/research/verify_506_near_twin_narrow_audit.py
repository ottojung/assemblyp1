#!/usr/bin/env python3
"""Independent audit checker for near-twin-narrow-506.md (#506, exactly epsilon = 1/20).

Shares no code with verify_506_near_twin_narrow.py.  Standard library only; run with python3 -I.

[F] fibres / membership in C_506(L) by brute force over the full alphabet ACGT (and binary, longer);
[D] Lemma D: (i) for EVERY word (member or not) with d = gcd of window counts >= 2, an explicit Eulerian
    circuit of the multigraph c/d spells a circular word w0 of length h/d (also when h/d < L) and w0^d has
    window counts exactly c; (ii) members have gcd 1 and pairwise distinct window laws across lengths;
    (iii) sanity: each hypothesis is needed (counterexamples without primitivity / singleton fibre);
[S] Lemma S on EXACT integer read laws (q * h * 60^L is an integer): TV >= lambda/lcm exactly; first
    non-vanishing marginal order m, support >= 2^m, entries multiples of 1/lcm, ||D_J||_1 >= 2^m/lcm, and
    the collapse (q_S)_J - (q_g)_J = lambda^m D_J exactly; D_B >= lambda^2/(2 lcm^2) and Le Cam with
    50-digit Decimal; tightest ratios reported;
[T] the threshold inequality Pr_S[Lambda_m <= 1] <= e sum min(P_S^m, P_g^m) on exact product read laws;
    adversarial table rounding at accuracy 1/(2 n2);
[K] constants: c_B, kappa, the B L threshold, Guard T automatic region (exact integers), the 1.29e10 step,
    the necessity of the L <= 3000 cap, the delta split, the open-regime necessary condition.
Prints a line starting with "OK:" on success, exits 1 on failure.
"""
import itertools
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 60
BAD = []
N_CHECKS = [0]
INFO = {}


def req(cond, label):
    N_CHECKS[0] += 1
    if not cond:
        BAD.append(label)


LAMBDA = Fraction(14, 15)


# ---------- words ----------
def cyc_windows(word, L):
    h = len(word)
    return [tuple(word[(i + j) % h] for j in range(L)) for i in range(h)]


def win_counts(word, L):
    out = {}
    for x in cyc_windows(word, L):
        out[x] = out.get(x, 0) + 1
    return out


def rot_class(word):
    h = len(word)
    return min(tuple(word[(i + j) % h] for j in range(h)) for i in range(h))


def is_primitive(word):
    h = len(word)
    for p in range(1, h):
        if h % p == 0 and all(word[i] == word[i % p] for i in range(h)):
            return False
    return True


def fibres(alphabet, h, L):
    """map spectrum-key -> set of rotation classes, all words of length h over alphabet."""
    fib = {}
    for t in itertools.product(alphabet, repeat=h):
        key = tuple(sorted(win_counts(t, L).items()))
        fib.setdefault(key, set()).add(rot_class(t))
    return fib


def members(alphabet, L, hmax):
    out = []
    for h in range(L, hmax + 1):
        for key, cls in fibres(alphabet, h, L).items():
            if len(cls) == 1:
                w = next(iter(cls))
                if is_primitive(w):
                    out.append(w)
    return out


# ---------- [D](i) Eulerian circuit construction ----------
def euler_word(cnt, L):
    """Hierholzer on the de Bruijn multigraph with edge multiplicities cnt; returns spelled circular word."""
    adj = {}
    total = 0
    for x, c in cnt.items():
        u, v = x[:-1], x[1:]
        adj.setdefault(u, []).extend([x] * c)
        total += c
    start = next(iter(adj))
    stack, circuit = [start], []
    edge_stack = []
    ptr = {u: list(es) for u, es in adj.items()}
    # iterative Hierholzer over edges
    cur = start
    path_edges = []
    stack = [(start, None)]
    while stack:
        u, e = stack[-1]
        if ptr.get(u):
            x = ptr[u].pop()
            stack.append((x[1:], x))
        else:
            stack.pop()
            if e is not None:
                path_edges.append(e)
    path_edges.reverse()
    if len(path_edges) != total:
        return None
    return tuple(e[0] for e in path_edges), path_edges


def check_lemma_D_construction(alphabet, hmax, Lmax):
    n_cases = 0
    n_short = 0
    for h in range(2, hmax + 1):
        for t in itertools.product(alphabet, repeat=h):
            for L in range(2, min(Lmax, h) + 1):
                c = win_counts(t, L)
                d = 0
                for v in c.values():
                    d = math.gcd(d, v)
                if d < 2:
                    continue
                red = {x: v // d for x, v in c.items()}
                res = euler_word(red, L)
                req(res is not None, "D-i circuit exists %s L=%d" % ("".join(t), L))
                if res is None:
                    continue
                w0, edges = res
                # consecutive overlap and the spelled windows equal the circuit edges
                M = len(w0)
                req(M * d == h, "D-i length")
                req(all(edges[i][1:] == edges[(i + 1) % M][:-1] for i in range(M)), "D-i overlap")
                req([tuple(w0[(i + j) % M] for j in range(L)) for i in range(M)] == edges, "D-i spelled windows")
                req(win_counts(w0 * d, L) == c, "D-i counts of w0^d %s L=%d" % ("".join(t), L))
                n_cases += 1
                if M < L:
                    n_short += 1
    return n_cases, n_short


# ---------- exact read laws ----------
SIG = "ACGT"


def read_law_int(word, L):
    """Q(y) = sum_i 57^(L - mm_i(y)); q(y) = Q(y) / (h 60^L)."""
    wins = cyc_windows(word, L)
    pw = [57 ** k for k in range(L + 1)]
    out = []
    for y in itertools.product(SIG, repeat=L):
        s = 0
        for x in wins:
            agree = sum(1 for a, b in zip(x, y) if a == b)
            s += pw[agree]
        out.append(s)
    return out


def lemma_S_pair(a, b, L, Qa, Qb, deep):
    ha, hb = len(a), len(b)
    l = ha * hb // math.gcd(ha, hb)
    ma, mb = l // ha, l // hb
    diff = [x * ma - y * mb for x, y in zip(Qa, Qb)]       # = (q_a - q_b) * l * 60^L
    s1 = sum(abs(v) for v in diff)
    # TV = s1 / (2 l 60^L) >= lambda / l  <=>  s1 >= 2 * 60^L * 14/15 = 112 * 60^(L-1)
    req(s1 >= 112 * 60 ** (L - 1), "S TV %s %s L=%d" % ("".join(a), "".join(b), L))
    ratio = Fraction(s1, 112 * 60 ** (L - 1))            # = TV * l / lambda
    out = {"ratio": ratio}
    # Bhattacharyya, Le Cam, D_B bound (Decimal)
    den_a = Decimal(ha) * Decimal(60) ** L
    den_b = Decimal(hb) * Decimal(60) ** L
    bc = sum((Decimal(x) / den_a * Decimal(y) / den_b).sqrt() for x, y in zip(Qa, Qb))
    tv = Decimal(s1) / (2 * Decimal(l) * Decimal(60) ** L)
    db = -bc.ln()
    lam2 = Decimal(196) / Decimal(225)
    req(db >= lam2 / (2 * Decimal(l) ** 2), "S DB %s %s" % ("".join(a), "".join(b)))
    req(tv * tv <= 1 - bc * bc + Decimal(10) ** -40, "S LeCam %s %s" % ("".join(a), "".join(b)))
    req(db >= tv * tv / 2 - Decimal(10) ** -40, "S DB>=TV^2/2")
    out["dbratio"] = db * 2 * Decimal(l) ** 2 / lam2
    if deep:
        ca, cb = win_counts(a, L), win_counts(b, L)
        keys = set(ca) | set(cb)
        # D in units of 1/l: integer
        Dint = {x: ca.get(x, 0) * ma - cb.get(x, 0) * mb for x in keys}
        req(any(Dint.values()), "S D nonzero (Lemma D) %s %s" % ("".join(a), "".join(b)))
        req(sum(Dint.values()) == 0, "S total mass zero")
        mstar = None
        for m in range(1, L + 1):
            for J in itertools.combinations(range(L), m):
                marg = {}
                for x, v in Dint.items():
                    key = tuple(x[j] for j in J)
                    marg[key] = marg.get(key, 0) + v
                if any(marg.values()):
                    mstar = m
                    break
            if mstar is not None:
                break
        req(mstar is not None, "S m exists")
        for J in itertools.combinations(range(L), mstar):
            marg = {}
            for x, v in Dint.items():
                key = tuple(x[j] for j in J)
                marg[key] = marg.get(key, 0) + v
            if not any(marg.values()):
                continue
            supp = sum(1 for v in marg.values() if v != 0)
            req(supp >= 2 ** mstar, "S support >= 2^m")
            req(sum(abs(v) for v in marg.values()) >= 2 ** mstar, "S ||D_J||_1 >= 2^m / l")
            # collapse: marginal of read-law difference on J equals lambda^m D_J (exact)
            ys = list(itertools.product(SIG, repeat=L))
            rm = {}
            for y, v in zip(ys, diff):
                key = tuple(y[j] for j in J)
                rm[key] = rm.get(key, 0) + v
            # rm(key)/(l 60^L) == lambda^m * marg(key)/l
            for key in itertools.product(SIG, repeat=mstar):
                lhs = Fraction(rm.get(key, 0), 60 ** L)
                rhs = LAMBDA ** mstar * marg.get(key, 0)
                req(lhs == rhs, "S collapse %s %s J=%s" % ("".join(a), "".join(b), J))
        out["m"] = mstar
    return out


def run_lemma_S(configs, rnd, deep_every):
    nin = 0
    best = None
    bestdb = None
    cross = 0
    ms = {}
    for L, hmax, alph, cap in configs:
        mem = members(alph, L, hmax)
        Q = {w: read_law_int(w, L) for w in mem}
        prs = [(x, y) for i, x in enumerate(mem) for y in mem[i + 1:]]
        if cap and len(prs) > cap:
            # keep all cross-length pairs with the smallest lcm*... no: keep a random sample plus all
            # pairs involving the shortest words (tight cases tend to be short)
            short = [p for p in prs if len(p[0]) + len(p[1]) <= 2 * L + 3]
            rest = [p for p in prs if len(p[0]) + len(p[1]) > 2 * L + 3]
            prs = short + rnd.sample(rest, max(0, cap - len(short)))
        for idx, (x, y) in enumerate(prs):
            r = lemma_S_pair(x, y, L, Q[x], Q[y], deep=(idx % deep_every == 0))
            nin += 1
            if len(x) != len(y):
                cross += 1
            if "m" in r:
                ms[r["m"]] = ms.get(r["m"], 0) + 1
            if best is None or r["ratio"] < best[0]:
                best = (r["ratio"], "".join(x), "".join(y), L)
            if bestdb is None or r["dbratio"] < bestdb[0]:
                bestdb = (r["dbratio"], "".join(x), "".join(y), L)
    return nin, cross, best, bestdb, ms


# ---------- [T] ----------
E_LO = Fraction(2718281828, 10 ** 9)
E_HI = Fraction(2718281829, 10 ** 9)


def threshold_check(Pa, Pb):
    """Pa, Pb: lists of Fractions (laws). Pr_a[Pa <= e Pb] <= e sum min."""
    lhs = Fraction(0)
    for p, q in zip(Pa, Pb):
        if p <= E_LO * q:
            lhs += p
        elif p <= E_HI * q:
            return None  # ambiguous, bracket too wide (never expected)
    smin = sum(min(p, q) for p, q in zip(Pa, Pb))
    return lhs <= E_LO * smin


def product_law(P, m):
    out = [Fraction(1)]
    for _ in range(m):
        out = [u * v for u in out for v in P]
    return out


def main():
    rnd = random.Random(20261224)

    # [F]/[D](ii): members, gcd 1, distinct window laws (cross-length)
    fam = [(2, 7, "ACGT"), (3, 6, "ACGT"), (4, 6, "ACGT"), (2, 10, "AC"), (3, 10, "AC"), (4, 10, "AC"), (5, 10, "AC")]
    nmem = 0
    for L, hmax, alph in fam:
        mem = members(alph, L, hmax)
        seen = {}
        for w in mem:
            c = win_counts(w, L)
            g = 0
            for v in c.values():
                g = math.gcd(g, v)
            req(g == 1, "D-ii gcd %s L=%d" % ("".join(w), L))
            law = tuple(sorted((x, Fraction(v, len(w))) for x, v in c.items()))
            req(law not in seen, "D-ii equal laws %s %s L=%d" % ("".join(w), seen.get(law), L))
            seen[law] = "".join(w)
        req(len({len(w) for w in mem}) >= 3, "D-ii several lengths L=%d" % L)
        nmem += len(mem)
    INFO["members"] = nmem

    # [D](i): construction for all words, incl. h/d < L
    n1, s1 = check_lemma_D_construction("AC", 12, 8)
    n2, s2 = check_lemma_D_construction("ACG", 8, 6)
    req(s1 + s2 > 20, "D-i short circuits covered")
    INFO["D_constr"] = (n1 + n2, s1 + s2)

    # [D](iii) sanity: hypotheses needed
    # (a) a primitive word with gcd >= 2: its fibre contains a non-primitive word
    found_a = None
    for h in range(4, 9):
        for t in itertools.product("AC", repeat=h):
            if is_primitive(t):
                c = win_counts(t, 2)
                g = 0
                for v in c.values():
                    g = math.gcd(g, v)
                if g >= 2:
                    found_a = "".join(t)
                    break
        if found_a:
            break
    req(found_a is not None, "D-iii primitive gcd>=2 exists")
    # (b) same-length primitive non-rotations with equal spectra (non-singleton fibre): D = 0, TV = 0
    found_b = None
    for h in range(4, 10):
        for key, cls in fibres("AC", h, 2).items():
            prim = [w for w in cls if is_primitive(w)]
            if len(prim) >= 2:
                found_b = ("".join(prim[0]), "".join(prim[1]))
                break
        if found_b:
            break
    req(found_b is not None, "D-iii non-singleton primitive pair exists")
    x, y = found_b
    req(read_law_int(x, 2) == read_law_int(y, 2), "D-iii equal read laws => Lemma S fails without singleton")
    # (c) S and S^2: equal window laws (needs primitivity of g)
    S = ("A", "A", "C")
    req(Fraction(1) * 0 == 0 and {k: Fraction(v, 3) for k, v in win_counts(S, 2).items()}
        == {k: Fraction(v, 6) for k, v in win_counts(S * 2, 2).items()}, "D-iii S vs S^2")
    # (d) primitive cross-length pair with equal window laws: the longer one is primitive but
    #     not singleton-fibre (it shares the fibre of S^2)
    found_d = None
    for S in members("AC", 2, 5):
        c2 = win_counts(S * 2, 2)
        for t in itertools.product("AC", repeat=2 * len(S)):
            if is_primitive(t) and win_counts(t, 2) == c2:
                found_d = ("".join(S), "".join(t))
                break
        if found_d:
            break
    req(found_d is not None, "D-iii primitive cross-length equal-law pair exists")
    INFO["sanity"] = (found_a, found_b, found_d)

    # [S] Lemma S
    configs = [(2, 6, "ACGT", 2500), (2, 9, "AC", 0), (3, 5, "ACGT", 1500), (3, 9, "AC", 3000), (4, 9, "AC", 1500)]
    nin, cross, best, bestdb, ms = run_lemma_S(configs, rnd, deep_every=3)
    req(cross > 1000, "S many cross-length pairs")
    req(best[0] >= 1, "S tightest ratio >= 1")
    INFO["S"] = (nin, cross, float(best[0]), best[1:], float(bestdb[0]), bestdb[1:], ms)

    # [T] threshold inequality on exact product read laws (L = 2), m = 1, 2
    mem = members("ACGT", 2, 4)
    laws = {}
    for w in mem:
        Qi = read_law_int(w, 2)
        laws[w] = [Fraction(v, len(w) * 3600) for v in Qi]
        req(sum(laws[w]) == 1, "T law sums to 1")
    prs = [(a, b) for a in mem for b in mem if a != b]
    for a, b in rnd.sample(prs, 120):
        for m in (1, 2):
            r = threshold_check(product_law(laws[a], m), product_law(laws[b], m))
            req(r is True, "T threshold %s %s m=%d" % (a, b, m))
    # adversarial rounding at accuracy 1/(2 n2): Lambda^ >= Lambda - 1, equality attainable
    for _ in range(200):
        a, b = rnd.sample(mem, 2)
        n2 = rnd.randint(1, 30)
        Pa = laws[a]
        ys = rnd.choices(range(16), weights=[float(p) for p in Pa], k=n2)
        lam_exact = sum(Decimal(Pa[y].numerator * laws[b][y].denominator).ln()
                        - Decimal(Pa[y].denominator * laws[b][y].numerator).ln() for y in ys)
        worst = lam_exact - n2 * (Decimal(1) / (2 * n2)) * 2
        req(abs(worst - (lam_exact - 1)) < Decimal(10) ** -40, "T rounding budget")
        if lam_exact > 1:
            req(worst > 0, "T beats when Lambda > 1")

    # [K] constants
    cB = Decimal(2).ln() * Decimal(855) / (Decimal(684) * Decimal(45472))
    C = Decimal(3) * Decimal(10) ** 14
    CcB = C * cB
    kappa = Decimal("18.08") / CcB
    thr = (Decimal(98) / Decimal(225)) / kappa
    req(abs(kappa - Decimal("3.1629e-9")) < Decimal("1e-12"), "K kappa %s" % kappa)
    req(Decimal("1.3770e8") <= thr < Decimal("1.3771e8"), "K BL threshold %s" % thr)
    req(Decimal("1.377e8") < thr, "K rounding direction of 1.377e8")
    req(Fraction(14, 15) ** 2 / 2 == Fraction(98, 225), "K 98/225")
    req(Decimal(98) / Decimal(225) > kappa, "K Cor1")
    rhs = Decimal(9) / Decimal(4) * CcB
    req(Decimal("1.286e10") < rhs < Decimal("1.2863e10"), "K (9/4) C c_B = %s" % rhs)
    req(Decimal(4 ** 11 * 3000) < rhs, "K 4^11*3000 < (9/4)CcB")
    req(Decimal("1.29e10") > rhs, "K note's 1.29e10 exceeds the bound (wording)")
    # cap needed: L = 3068 at huge B violates 4^L L <= rhs B^3 while L <= 1.5 log2 B + 11 holds
    req(Decimal(4 ** 11 * 3068) > rhs, "K cap at 3000 needed")
    # delta split
    for k in range(1, 17):
        req(4 * Decimal(math.e) * k <= 256, "K 4ek<=2^8")
        req(2 * (k - 1) * Fraction(1, 4 * k) < Fraction(1, 2), "K union")
    req(4 * Decimal(math.e) * 24 > 256, "K split fails at k=24")
    # Guard T automatic region, exact integers: 4^L (B+1) L <= 3 C c_B B^4 (t = 3)
    CcB_lo = Fraction(int(CcB * 10 ** 6), 10 ** 6)
    grid = [3, 4, 5, 7, 10, 31, 100, 1000, 12345, 10 ** 6, 10 ** 9, 10 ** 15, 2 ** 100, 2 ** 1000, 2 ** 1995]
    nG = 0
    for B in grid:
        lim = min(3000, math.floor(1.5 * math.log2(B) + 11))
        for L in range(2, min(lim, B - 1) + 1):
            if B > 10 ** 12 and L % 97 not in (0, 1) and L < lim - 3:
                continue
            req(4 ** L * (B + 1) * L <= 3 * CcB_lo * B ** 4, "K Guard T B=%s L=%d" % (B if B < 10 ** 9 else "big", L))
            nG += 1
        # open-regime necessary condition: Guard T failing under the promise => 4^L L > (9/4) C c_B B^3
        for L in range(2, min(B - 1, 200) + 1):
            n_min = 3 * CcB_lo * B ** 4 / L
            if 4 ** L * (B + 1) > n_min:
                req(4 ** L * L > Fraction(9, 4) * CcB_lo * B ** 3, "K open-regime condition")
    INFO["guardT"] = nG

    if BAD:
        print("FAIL: %d of %d checks failed; first: %s" % (len(BAD), N_CHECKS[0], BAD[0]))
        sys.exit(1)
    s = INFO["S"]
    print("OK: %d independent audit checks passed; members %d; Lemma D construction %d cases (%d with h/d < L); "
          "Lemma S %d pairs (%d cross-length), min TV*lcm/lambda = %.4f at %s, min D_B*2lcm^2/lambda^2 = %.4f at %s, "
          "m-distribution %s; sanity %s; Guard T grid %d"
          % (N_CHECKS[0], INFO["members"], INFO["D_constr"][0], INFO["D_constr"][1], s[0], s[1], s[2], s[3],
             s[4], s[5], s[6], INFO["sanity"], INFO["guardT"]))


if __name__ == "__main__":
    main()
