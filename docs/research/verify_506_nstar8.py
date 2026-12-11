#!/usr/bin/env python3
"""Finite verifier for nstar8 cross-length separation note (#506).

Standard library only.  Exact rational checks where a comparison is
load-bearing for a finite instance; floating-point logs only for census
KL values and family ratios (labelled finite evidence, not proofs).

Run:  python3 docs/research/verify_506_nstar8.py
"""
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction

CHECKS = 0

def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(f"check {CHECKS} failed: {msg}")
    print(f"ok {CHECKS:3d}  {msg}")

# ---------------------------------------------------------------- basics
def rotations(w):
    w = tuple(w)
    return [w[i:] + w[:i] for i in range(len(w))]

def canonical(w):
    return min(rotations(w))

def primitive(w):
    h = len(w)
    return all(not (h % d == 0 and all(w[i] == w[i % d] for i in range(h)))
               for d in range(1, h))

def wcounts(w, L):
    h = len(w)
    return Counter(tuple(w[(x + i) % h] for i in range(L)) for x in range(h))

def num_words_cap(w, L, cap=2):
    """Number of distinct rotation classes with same L-spectrum, capped."""
    counts = wcounts(w, L)
    start = tuple(w[:L - 1])
    edge_list = list(counts.keys())
    totals = tuple(counts[e] for e in edge_list)
    out = defaultdict(list)
    for idx, e in enumerate(edge_list):
        out[e[:-1]].append(idx)
    results = set()
    h = len(w)
    def dfs(cur, rem, built):
        if len(results) >= cap:
            return
        if all(r == 0 for r in rem):
            if cur == start:
                # built has length h+L-1 (closed trail); the linear word
                # starting at this occurrence is its first h letters.
                results.add(canonical(tuple(built[:h])))
            return
        for idx in out[cur]:
            if rem[idx] > 0:
                e = edge_list[idx]
                rem2 = list(rem); rem2[idx] -= 1
                dfs(e[1:], tuple(rem2), built + [e[-1]])
                if len(results) >= cap:
                    return
    dfs(start, totals, list(start))
    return len(results)

def branching_form_ok(w, L):
    """Every out/in-branching vertex has exactly 2 types, one of mult 1."""
    counts = wcounts(w, L)
    verts = set(e[:-1] for e in counts) | set(e[1:] for e in counts)
    for v in verts:
        outs = [counts[e] for e in counts if e[:-1] == v]
        ins = [counts[e] for e in counts if e[1:] == v]
        if len(outs) >= 2 and not (len(outs) == 2 and min(outs) == 1):
            return False
        if len(ins) >= 2 and not (len(ins) == 2 and min(ins) == 1):
            return False
    return True

def unique_count(w, L):
    return sum(1 for v in wcounts(w, L).values() if v == 1)

# ------------------------------------------------------------ read laws
Kmat = [[19 / 20 if a == b else 1 / 60 for b in range(4)] for a in range(4)]

def read_law_float(w, L):
    """q_w as list over 4^L outcomes, index digit (letter) per position."""
    h = len(w)
    N = 4 ** L
    p = [0.0] * N
    for pat, cnt in wcounts(w, L).items():
        idx = 0
        for a in pat:
            idx = idx * 4 + a
        p[idx] += cnt / h
    # apply K along each axis
    for axis in range(L):
        stride = 4 ** (L - 1 - axis)
        q = [0.0] * N
        for idx in range(N):
            digit = (idx // stride) % 4
            base = idx - digit * stride
            s = 0.0
            row = Kmat[digit]
            for a in range(4):
                s += row[a] * p[base + a * stride]
            q[idx] = s
        p = q
    return p

def kl_float(a, b):
    s = 0.0
    for x, y in zip(a, b):
        if x > 0:
            s += x * math.log(x / y)
    return s

def marginal_diff(wS, wT, L, J):
    """Exact D_J dict for coordinate subset J of [L]."""
    h, hp = len(wS), len(wT)
    d = defaultdict(Fraction)
    for pat, c in wcounts(wS, L).items():
        d[tuple(pat[j] for j in J)] += Fraction(c, h)
    for pat, c in wcounts(wT, L).items():
        d[tuple(pat[j] for j in J)] -= Fraction(c, hp)
    return {k: v for k, v in d.items() if v != 0}

def first_m(wS, wT, L):
    for m in range(1, L + 1):
        for J in itertools.combinations(range(L), m):
            if marginal_diff(wS, wT, L, J):
                return m, J
    return None, None

def det_fraction(mat):
    n = len(mat)
    if n == 0:
        return Fraction(1)
    a = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r; break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        det *= a[col][col]
        inv = a[col][col]
        for r in range(col + 1, n):
            if a[r][col] != 0:
                f = a[r][col] / inv
                for c in range(col, n):
                    a[r][c] -= f * a[col][c]
    return det

def arborescences_toward(w, L, root):
    """T_root via directed Matrix-Tree theorem (loops excluded)."""
    counts = wcounts(w, L)
    verts = sorted(set(e[:-1] for e in counts) | set(e[1:] for e in counts))
    others = [v for v in verts if v != root]
    idx = {v: i for i, v in enumerate(others)}
    n = len(others)
    if n == 0:
        return Fraction(1)
    mat = [[Fraction(0)] * n for _ in range(n)]
    for e, c in counts.items():
        u, v = e[:-1], e[1:]
        if u == v:
            continue  # loops never in an arborescence
        if u in idx:
            mat[idx[u]][idx[u]] += c
            if v in idx:
                mat[idx[u]][idx[v]] -= c
    return det_fraction(mat)

def best_lhs_rhs(w, L, root):
    counts = wcounts(w, L)
    verts = set(e[:-1] for e in counts) | set(e[1:] for e in counts)
    prod_fact = 1
    for v in verts:
        d = sum(c for e, c in counts.items() if e[:-1] == v)
        prod_fact *= math.factorial(d - 1)
    rhs = 1
    for c in counts.values():
        rhs *= math.factorial(c)
    T = arborescences_toward(w, L, root)
    lhs = T * prod_fact
    return lhs, rhs

# ---------------------------------------------------------------- families
def onec(h):
    return tuple([0] * (h - 1) + [1])

def domainwall(a):
    return tuple([0] * a + [1] * a)

def loop_word(m):
    return tuple([0, 0, 0, 1, 1] + [0, 0, 1, 1] * (m - 1))

def main():
    lam = Fraction(14, 15)
    # --- constants (exact) ---
    check(lam == Fraction(14, 15) and 4 * lam * lam == Fraction(784, 225),
          "lambda=14/15, 4 lambda^2=784/225")
    check(8 * lam ** 4 == Fraction(307328, 50625), "8 lambda^4 exact")
    # K^{-1} column sum = 31/28: K^{-1} = (15/14) I - (1/14) Pi
    col = [Fraction(15, 14) - Fraction(1, 56)] + [Fraction(-1, 56)] * 3
    check(sum(abs(x) for x in col) == Fraction(31, 28), "||K^{-1}||_1 = 31/28")
    # (S-1)! >= prod m_i! for >=2 parts (factorial-maximality used in Lemma A)
    ok = True
    for parts in [(1, 1), (1, 5), (2, 2), (2, 3), (1, 1, 1), (2, 2, 2), (1, 4, 2)]:
        S = sum(parts)
        prod = 1
        for m in parts:
            prod *= math.factorial(m)
        if prod > math.factorial(S - 1):
            ok = False
    check(ok, "(sum-1)! >= prod m_i! on tested part lists (Lemma A step)")

    # --- structural census: binary h<=9, L=2,3 ---
    for L in (2, 3):
        tested = 0
        for h in range(L, 10):
            reps = set()
            for w in itertools.product([0, 1], repeat=h):
                reps.add(canonical(w))
            for w in sorted(reps):
                if not primitive(w):
                    continue
                if num_words_cap(w, L, 2) != 1:
                    continue
                tested += 1
                assert unique_count(w, L) >= 1, (w, L, "no unique L-mer")
                assert branching_form_ok(w, L), (w, L, "branching form fails")
        check(tested > 0, f"binary singleton census L={L}: {tested} words, "
                          "all have a unique L-mer and branching form (2 types, one mult 1)")

    # --- structural census: DNA alphabet, L=2, h<=6 ---
    tested = 0
    for h in range(2, 7):
        reps = set()
        for w in itertools.product(range(4), repeat=h):
            reps.add(canonical(w))
        for w in sorted(reps):
            if not primitive(w):
                continue
            if num_words_cap(w, 2, 2) != 1:
                continue
            tested += 1
            assert unique_count(w, 2) >= 1, (w, "no unique 2-mer")
            assert branching_form_ok(w, 2), (w, "branching form fails")
    check(tested > 0, f"DNA L=2 census h<=6: {tested} singleton words pass Lemma A form")

    # --- BEST equation on examples ---
    examples = [
        (onec(5), 2), (onec(10), 3), (domainwall(3), 2),
        (loop_word(3), 4), ((0, 0, 0, 1, 1, 1), 2), ((0, 0, 1), 3),
    ]
    for w, L in examples:
        assert primitive(w) and num_words_cap(w, L, 2) == 1, (w, L)
        root = tuple(w[:L - 1])
        lhs, rhs = best_lhs_rhs(w, L, root)
        check(lhs == rhs, f"BEST singleton equation T*prod(outdeg-1)! = prod m_e! "
                          f"for w={w} L={L}")
    # non-singleton witness: enumeration vs BEST count
    w, L = (0, 0, 0, 1, 0, 1), 2
    assert num_words_cap(w, L, 3) == 2, "witness should have fibre size 2 at L=2"
    counts = wcounts(w, L)
    root = (0,)
    e0 = (0, 0)
    # linear words starting at root with first edge e0, by DFS (distinct words)
    edge_list = list(counts.keys())
    totals = tuple(counts[e] for e in edge_list)
    out = defaultdict(list)
    for idx, e in enumerate(edge_list):
        out[e[:-1]].append(idx)
    linear = set()
    def dfs(cur, rem, built, first_done):
        if all(r == 0 for r in rem):
            if cur == root and first_done:
                linear.add(tuple(built[:len(w)]))
            return
        for idx in out[cur]:
            if rem[idx] > 0:
                e = edge_list[idx]
                if not first_done and e != e0:
                    continue
                rem2 = list(rem); rem2[idx] -= 1
                dfs(e[1:], tuple(rem2), built + [e[-1]], True)
    dfs(root, totals, [0], False)
    lhs, rhs = best_lhs_rhs(w, L, root)
    predicted = lhs * counts[e0] / rhs
    check(Fraction(len(linear)) == predicted and len(linear) > counts[e0],
          f"BEST count matches enumeration on non-singleton witness "
          f"({len(linear)} linear words vs m_e0={counts[e0]} rotations)")

    # --- m-bound and unique-pattern TV bound on binary census pairs ---
    lam_f = 14 / 15
    for L in (2, 3):
        reps_by_h = {}
        for h in range(L, 9):
            reps = set()
            for w in itertools.product([0, 1], repeat=h):
                reps.add(canonical(w))
            reps_by_h[h] = [w for w in sorted(reps)
                            if primitive(w) and num_words_cap(w, L, 2) == 1]
        laws = {(w): read_law_float(w, L) for reps in reps_by_h.values() for w in reps}
        worst = None
        npairs = 0
        for h in range(L, 8):
            for hp in range(h + 1, 9):
                g = math.gcd(h, hp)
                for S in reps_by_h[h]:
                    for T in reps_by_h[hp]:
                        npairs += 1
                        m, J = first_m(S, T, L)
                        assert m is not None, (S, T, "window laws equal")
                        bound = 0.5 * (4 * lam_f ** 2) ** m * g * g / (h * h * hp * hp)
                        v = kl_float(laws[S], laws[T])
                        assert v + 1e-12 >= bound, (S, T, v, bound)
                        # unique-pattern TV bound (exact, at level L)
                        cT = wcounts(T, L)
                        uT = sum(1 for c in cT.values() if c == 1)
                        unit = Fraction(g, h * hp)
                        DL1 = sum(abs(vv) for vv in marginal_diff(S, T, L, tuple(range(L))).values())
                        assert DL1 >= uT * unit, (S, T, DL1, uT * unit)
                        ratio = v / (L / hp ** 4)
                        if worst is None or ratio < worst[0]:
                            worst = (ratio, S, T)
        check(True, f"L={L} census pairs={npairs}: m-bound and u_T TV bound hold "
                    f"(float KL); min ratio={worst[0]:.3f} at {worst[1]}/{worst[2]}")

    # --- DV / spread check on one-C pairs (exact moments) ---
    for (h, L) in [(10, 3), (20, 4), (11, 3)]:
        S, T = onec(h), onec(h + 1)
        assert num_words_cap(S, L, 2) == 1 and num_words_cap(T, L, 2) == 1
        phi = {0: Fraction(1, 60), 1: Fraction(19, 20)}  # P(noisy letter =1 | clean)
        def moments(W):
            hh = len(W)
            means, vars_ = [], []
            for x in range(hh):
                win = [W[(x + i) % hh] for i in range(L)]
                means.append(sum(phi[a] for a in win))
                vars_.append(sum(phi[a] * (1 - phi[a]) for a in win))
            mu = sum(means) / hh
            varE = sum((mm - mu) ** 2 for mm in means) / hh
            evar = sum(vars_) / hh
            return mu, varE, evar
        muS, varES, _ = moments(S)
        muT, varET, evarT = moments(T)
        delta = muS - muT
        sig2 = varET + evarT
        check(varET <= L, f"one-C h={h} L={L}: Var(E[F|X])={float(varET):.4f} <= L (spread, C1=1)")
        check(sig2 >= Fraction(59, 3600) * L, f"one-C h={h} L={L}: sigma^2 lower bound")
        dv_bound = min(delta * delta / (4 * sig2), Fraction(59, 3600) * L / (L * L))
        v = kl_float(read_law_float(S, L), read_law_float(T, L))
        check(v + 1e-12 >= float(dv_bound),
              f"one-C h={h} L={L}: KL={v:.3e} >= DV bound {float(dv_bound):.3e}")

    # --- family ratios (float evidence) ---
    def ratio_pair(S, T, L):
        assert primitive(S) and primitive(T), (S, T)
        assert num_words_cap(S, L, 2) == 1 and num_words_cap(T, L, 2) == 1, (S, T, L)
        v = kl_float(read_law_float(S, L), read_law_float(T, L))
        return v, v / (L / len(T) ** 4)

    rows = []
    for L in range(2, 8):
        v, r = ratio_pair(onec(2 * L), onec(2 * L + 1), L)
        rows.append(r)
    check(min(rows) > 5, f"one-C h=2L ratios L=2..7 min={min(rows):.2f} (float)")

    rows = []
    for (a, L) in [(5, 3), (5, 4), (10, 4), (10, 5)]:
        v, r = ratio_pair(domainwall(a), domainwall(a + 1), L)
        rows.append(r)
    check(min(rows) > 5, f"domain-wall ratios min={min(rows):.2f} (float)")

    rows = []
    for (mm, L) in [(3, 4), (3, 5), (4, 5), (4, 6)]:
        v, r = ratio_pair(loop_word(mm), loop_word(mm + 1), L)
        rows.append(r)
    check(min(rows) > 5, f"loop (beta=1) ratios min={min(rows):.2f} (float)")

    # g=3 example at L=3: proportional, k*=3
    S, T, L = (0, 0, 1), (0, 0, 0, 1, 0, 1), 3
    def level_diff(k):
        return marginal_diff(S, T, k, tuple(range(k))) != {}
    # marginal_diff expects read length; for level k use words' k-window laws directly
    def kdiff(k):
        h, hp = len(S), len(T)
        d = defaultdict(Fraction)
        for pat, c in wcounts(S, k).items():
            d[pat] += Fraction(c, h)
        for pat, c in wcounts(T, k).items():
            d[pat] -= Fraction(c, hp)
        return any(v != 0 for v in d.values())
    v, r = ratio_pair(S, T, L)
    check(not kdiff(1) and not kdiff(2) and kdiff(3),
          f"g=3 example 001/000101: k*=3, KL ratio={r:.2f} (float)")

    print(f"all checks passed ({CHECKS} checks)")

if __name__ == "__main__":
    main()
