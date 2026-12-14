#!/usr/bin/env python3
"""Independent exact verifier for the audit of psound-triple-506.md (#506, leaf O7).

Written from the definitions, sharing no code with
verify_506_psound_triple.py.  Standard library only; integers and Fraction
only; no randomness; no floating point in any decision.

Default run: kernel, family cell, constant arithmetic, TriClass, TriPairs,
Quad/TriObs, the q_g-definition witness, census L = 3..6 and a brute-force
membership cross-check (a couple of minutes).
--extended : also the L = 7 and L = 8 census rows (slower).
"""

import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

CHECKS = 0
FINDINGS = []


def ok(cond, label):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError("FAILED: " + label)


def record(label):
    FINDINGS.append(label)


# ------------------------------------------------------------------ words

def rotations(W):
    return {W[i:] + W[:i] for i in range(len(W))}


def canon(W):
    return min(rotations(W))


def primitive(W):
    n = len(W)
    for p in range(1, n):
        if n % p == 0 and W == W[:p] * (n // p):
            return False
    return True


def cyclic_counts(W, J):
    n = len(W)
    d = Counter()
    for i in range(n):
        d[tuple(W[(i + j) % n] for j in J)] += 1
    return d


def clean_marginal(W, J, pat):
    return Fraction(cyclic_counts(W, J).get(tuple(pat), 0), len(W))


LETTERS = "ACGT"
ALPHA = "AC"                      # every word in this note is binary over A,C
K = {(a, b): (Fraction(19, 20) if a == b else Fraction(1, 60))
     for a in LETTERS for b in LETTERS}
KINV = {(a, b): ((Fraction(15, 14) if a == b else Fraction(0))
                - Fraction(1, 56))
        for a in LETTERS for b in LETTERS}


def noisy_marginal(W, J, pat):
    """K^{tensor |J|} p_W at the coordinate set J, evaluated at `pat`."""
    d = cyclic_counts(W, J)
    n = len(W)
    tot = Fraction(0)
    for x, c in d.items():
        w = Fraction(1)
        for xi, pi in zip(x, pat):
            w *= K[(xi, pi)]
        tot += w * Fraction(c, n)
    return tot


def kmer_counts(W, k):
    n = len(W)
    return Counter(tuple(W[(i + j) % n] for j in range(k)) for i in range(n))


# ------------------------------------------------------- Euler enumeration

def fibre_classes(W, L, cap=2):
    """Rotation classes of the width-L fibre, by Euler circuits of the
    (L-1)-mer de Bruijn multigraph.  cap=2 makes len(...) == 1 exact."""
    n = len(W)
    if n < L:
        return None
    edges = Counter()
    for v, c in kmer_counts(W, L).items():
        edges[(v[:-1], v[-1])] += c
    out = defaultdict(list)
    for (a, b) in edges:
        out[a].append((a, b))
    start = min(out)
    left = dict(edges)
    total = sum(left.values())
    classes = set()

    def walk(v, word, used):
        if len(classes) >= cap:
            return
        if used == total:
            if v == start:
                classes.add(canon(word))
            return
        for e in out[v]:
            if left[e] > 0:
                left[e] -= 1
                walk(v[1:] + (e[1],), word + e[1], used + 1)
                left[e] += 1
                if len(classes) >= cap:
                    return

    walk(start, "", 0)
    return classes


def in_class(W, L):
    if not primitive(W):
        return False
    cls = fibre_classes(W, L)
    return cls is not None and len(cls) == 1 and canon(W) in cls


def multiset_perms(letters, counts):
    n = sum(counts.values())
    cur = [None] * n

    def rec(i):
        if i == n:
            yield "".join(cur)
            return
        for a in letters:
            if counts[a] > 0:
                counts[a] -= 1
                cur[i] = a
                yield from rec(i + 1)
                counts[a] += 1

    yield from rec(0)


def fibre_classes_brute(W, L, cap=2):
    """Independent membership oracle: enumerate words with the same letter
    multiset and keep those with the same L-mer spectrum."""
    n = len(W)
    if n < L:
        return None
    target = kmer_counts(W, L)
    counts = Counter(W)
    classes = set()
    for U in multiset_perms(sorted(counts), dict(counts)):
        if kmer_counts(U, L) == target:
            classes.add(canon(U))
            if len(classes) >= cap:
                break
    return classes


# ----------------------------------------------------------- profile tools

def profile(W, L, order):
    """Full normalised lag profile of orders 1..order, J = (0,)+subsets of
    {1,...,L-1}."""
    h = len(W)
    out = []
    for r in range(1, order + 1):
        for sub in combinations(range(1, L), r - 1):
            J = (0,) + sub
            d = cyclic_counts(W, J)
            for pat in product(ALPHA, repeat=r):
                out.append(Fraction(d.get(pat, 0), h))
    return tuple(out)


def exact_groups(words, L, order):
    buckets = defaultdict(list)
    for W in words:
        buckets[hash(profile(W, L, order))].append(W)
    groups = []
    for ws in buckets.values():
        reps = []
        for W in ws:
            p = profile(W, L, order)
            for q, lst in reps:
                if p == q:
                    lst.append(W)
                    break
            else:
                reps.append((p, [W]))
        groups.extend(lst for _, lst in reps)
    return groups


def rotation_reps(ws):
    seen, reps = set(), []
    for W in ws:
        c = canon(W)
        if c not in seen:
            seen.add(c)
            reps.append(W)
    return reps


def first_diff(S, g, L, order):
    h, m = len(S), len(g)
    for sub in combinations(range(1, L), order - 1):
        J = (0,) + sub
        dS, dg = cyclic_counts(S, J), cyclic_counts(g, J)
        for pat in product(ALPHA, repeat=order):
            if Fraction(dS.get(pat, 0), h) != Fraction(dg.get(pat, 0), m):
                return J, pat
    return None


# --------------------------------------------------------------- ln 2

def ln2_brackets(terms=12):
    part = Fraction(0)
    for i in range(terms):
        part += Fraction(2, 2 * i + 1) * Fraction(1, 3) ** (2 * i + 1)
    tail = Fraction(18, 8 * (2 * terms + 1)) * Fraction(1, 3) ** (2 * terms + 1)
    return part, part + tail


LN2_LO, LN2_HI = ln2_brackets()


def z_upper(u):
    """Upper bound for z = (8+u) ln 2 (one triple)."""
    return (8 + u) * LN2_HI


def sqrt_lower(x, it=100):
    lo, hi = Fraction(0), max(x, Fraction(1))
    for _ in range(it):
        mid = (lo + hi) / 2
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    return lo


# --------------------------------------------------------------- family

def family(L):
    return "A" * (L + 5) + "C", "A" * (L + 12) + "C" + "A" * (L - 2) + "C"


def family_cell(L):
    S, g = family(L)
    J = (0, 1, L - 1)
    return cyclic_counts(S, J), cyclic_counts(g, J)


# ================================================================== blocks

def block_A():
    for a in LETTERS:
        for b in LETTERS:
            s = sum(K[(a, c)] * KINV[(c, b)] for c in LETTERS)
            ok(s == (1 if a == b else 0), f"K K^-1 = I at {a},{b}")
    ok(all(K[(a, a)] == Fraction(14, 15) + Fraction(1, 60) for a in LETTERS),
       "K diagonal = 14/15 + 1/60")
    ok(all(K[(a, b)] == Fraction(1, 60) for a in LETTERS for b in LETTERS
           if a != b), "K off-diagonal = 1/60")
    ok(all(sum(K[(a, b)] for b in LETTERS) == 1 for a in LETTERS),
       "K rows sum to 1")


def block_B():
    # Lemma TriCell, re-derived at L = 10..300
    for L in range(10, 301):
        S, g = family(L)
        NS, Ng = family_cell(L)
        ok(NS.get(("A", "A", "A"), 0) == L + 3, f"NS AAA L={L}")
        ok(NS.get(("C", "A", "A"), 0) == 1, f"NS CAA L={L}")
        ok(NS.get(("A", "C", "A"), 0) == 1, f"NS ACA L={L}")
        ok(NS.get(("A", "A", "C"), 0) == 1, f"NS AAC L={L}")
        ok(NS.get(("C", "A", "C"), 0) == 0, f"NS CAC L={L}")
        ok(sum(NS.values()) == L + 6, f"NS total L={L}")
        ok(Ng.get(("A", "A", "A"), 0) == 2 * L + 7, f"Ng AAA L={L}")
        ok(Ng.get(("C", "A", "C"), 0) == 1, f"Ng CAC L={L}")
        ok(Ng.get(("C", "A", "A"), 0) == 1, f"Ng CAA L={L}")
        ok(Ng.get(("A", "C", "A"), 0) == 2, f"Ng ACA L={L}")
        ok(Ng.get(("A", "A", "C"), 0) == 1, f"Ng AAC L={L}")
        ok(sum(Ng.values()) == 2 * L + 12, f"Ng total L={L}")
        qS = noisy_marginal(S, (0, 1, L - 1), ("C", "A", "C"))
        qg = noisy_marginal(g, (0, 1, L - 1), ("C", "A", "C"))
        ok(qS == Fraction(57 * L + 6670, 216000 * (L + 6)),
           f"qS closed form L={L}")
        ok(qg == Fraction(57 * L + 96046, 216000 * (L + 6)),
           f"qg closed form L={L}")
        ok(qg - qS == Fraction(931, 2250 * (L + 6)), f"gap L={L}")
        ok(qS <= Fraction(181, 86400), f"qS <= 181/86400 L={L}")
        ok(qg - qS >= Fraction(931, 4500 * L), f"gap >= 931/(4500L) L={L}")
        ok(primitive(S) and primitive(g), f"family primitive L={L}")

    # exact monotonicity of qS: the difference numerator is the constant 6328
    for L in range(10, 300):
        num = ((57 * L + 6670) * (L + 7)
               - (57 * (L + 1) + 6670) * (L + 6))
        ok(num == 6328, f"qS(L)-qS(L+1) numerator = 6328 L={L}")
    L = 10
    num10 = ((57 * L + 6670) * (L + 7) - (57 * L + 6727) * (L + 6))
    ok(num10 == 6328, "exact difference numerator at L=10 is 6328")
    ok(330 * L + 6328 != 6328, "the note's 330L+6328 is not the exact numerator")
    record("R1: Lemma TriCell says the qS-difference numerator is 330L+6328; "
           "the exact numerator is the constant 6328.")


def block_C():
    def ratio(L):  # 441 qS / gap^2 / L^2
        q = Fraction(57 * L + 6670, 216000 * (L + 6))
        gap = Fraction(931, 2250 * (L + 6))
        return 441 * q / gap ** 2 / L ** 2

    ok(ratio(10) <= 24, "441 q/gap^2 <= 24 L^2 at L=10")
    for L in range(10, 300):
        ok(ratio(L + 1) <= ratio(L), f"441 q/gap^2 / L^2 decreasing L={L}")
    for L in range(10, 300):
        gap = Fraction(931, 2250 * (L + 6))
        ok(27 / gap <= 131 * L, f"27/gap <= 131 L L={L}")
    for u in range(3, 1001):
        ok(z_upper(u) <= Fraction(13, 5) * u, f"z <= (13/5)u u={u}")

    def slack(L):
        return 2 ** 15 * Fraction(16 * L ** 3, 52500) - 24 * L * L

    ok(slack(10) >= 0, "2^15 N*_lb >= 24 L^2 at L=10")
    for L in range(10, 300):
        ok(slack(L + 1) >= slack(L), f"2^15 slack increasing L={L}")


def block_D():
    Q0, b0 = Fraction(1, 400), Fraction(931, 4500)
    L = 10
    n0_over_z = max(441 * Q0 * L * L / b0 ** 2, 27 * L / b0)
    mx = max(441 * Q0 / b0 ** 2, 27 / b0)
    ok(mx == 27 / b0, "note's mx = 27/b0")
    ok(n0_over_z > mx * L, "n0/z > mx L at L=10")
    record("R2: Corollary TriClass's step n0 <= mx L z with mx = 27/b0 is "
           "false: at L=10, n0/z = %s > mx L = %s." % (n0_over_z, mx * L))

    def ratio_B(L):
        return Fraction(13, 5) * 52500 * max(
            441 * Q0 * L * L / b0 ** 2, 27 * L / b0) / L ** 3

    ok(ratio_B(2) <= 2 ** 23, "B > L: C = 2^23 at L=2")
    for L in range(2, 300):
        ok(ratio_B(L + 1) <= ratio_B(L), f"B > L ratio decreasing L={L}")

    def ratio_BL(L):
        return Fraction(13, 5) * 10 ** 8 * max(
            441 * Q0 * L * L / b0 ** 2, 27 * L / b0)

    ok(ratio_BL(2) > 2 ** 35, "B = L via X5-3 fails already at L=2")
    record("R3: the B = L half of Corollary TriClass is not proved by X5-3: "
           "n0/N* <= (13/5)10^8 max(441Q0 L^2/b0^2, 27L/b0) exceeds 2^35 "
           "already at L=2.  It is true for a different reason: if U < L "
           "the header rejects every candidate, and U >= L forces "
           "n >= G'L^3u >= n0.")
    for L in range(2, 300):
        n0 = max(441 * Q0 * L * L / b0 ** 2, 27 * L / b0) * Fraction(13, 5)
        ok(2 ** 23 * L ** 3 >= n0, f"U >= L implies n >= n0, L={L}")
    ok(clean_marginal("A" * 10, (0,), ("A",)) == 1, "clean marginal sanity")

    # non-vacuity: the family is in the class for every L >= 10
    for L in range(10, 301):
        S, g = family(L)
        J = (0, 1, L - 1)
        q = noisy_marginal(S, J, ("C", "A", "C"))
        qg = noisy_marginal(g, J, ("C", "A", "C"))
        ok(q <= Q0 and qg - q >= b0 / L, f"family in TriClass L={L}")


def block_E():
    pairs = [(4, "AACACC", "AACAACCACACC"), (5, "AACACC", "AACACCAACCAC"),
             (4, "AACACC", "AACCAC"), (5, "AACACC", "AACCAC")]
    J = (0, 1, 3)
    for (L, S, g) in pairs:
        h, m = len(S), len(g)
        ok(h >= L and m >= L, f"lengths L={L}")
        ok(primitive(S) and primitive(g), f"primitive L={L}")
        ok(in_class(S, L), f"S in class L={L}")
        if m == h:
            ok(in_class(g, L), f"g in class L={L}")
        for k in range(L):
            dS = Counter((S[i], S[(i + k) % h]) for i in range(h))
            dg = Counter((g[i], g[(i + k) % m]) for i in range(m))
            ok(all(Fraction(dS[c], h) == Fraction(dg[c], m)
                   for c in set(dS) | set(dg)),
               f"pair marginals equal L={L} k={k}")
        best = None
        for pat in product(LETTERS, repeat=3):
            qS = noisy_marginal(S, J, pat)
            qg = noisy_marginal(g, J, pat)
            gap = abs(qS - qg)
            if gap == 0 or qS == 0:
                continue
            n0 = max(441 * qS / gap ** 2, 27 / gap)
            if best is None or n0 < best[0]:
                best = (n0, pat, qS, qg, gap)
        n0, pat, qS, qg, gap = best
        ok(pat == ("A", "A", "C"), f"best of all 64 cells is AAC L={L}")
        ok((qS, qg, gap) == (Fraction(6527, 648000),
                            Fraction(50431, 648000) if m == 12
                            else Fraction(6289, 43200),
                            Fraction(686, 10125) if m == 12
                            else Fraction(1372, 10125)),
           f"exact cell values L={L}")
        ok(n0 == (Fraction(594772875, 614656) if m == 12
                  else Fraction(594772875, 2458624)), f"n0/z L={L}")
        B = max(h, m)
        ok(n0 * Fraction(39, 5) <= 2 ** 17 * Fraction(B ** 4 * 3, 52500 * L),
           f"2^17 suffices L={L}")
    # with |T| = 2, z = (9+u) ln 2 is not <= (13/5)u at u = 3
    ok((9 + 3) * LN2_HI > Fraction(39, 5), "|T|=2 breaks z <= (13/5)u at u=3")
    record("R4: Theorem TriPairs and Corollary TriClass need |T| = 1 (the "
           "proof uses z <= (13/5)u, false for |T| >= 2 at u = 3).")


def block_F():
    S = "AAACAACCCACC"
    g = "AAACCACCCAAC"
    for L in range(6, 13):
        ok(len(S) == len(g) == 12, f"same length L={L}")
        ok(primitive(S) and primitive(g), f"primitive L={L}")
        ok(canon(S) != canon(g), f"distinct rotation classes L={L}")
        ok(in_class(S, L) and in_class(g, L), f"both in C_506({L})")
        ok(profile(S, L, 3) == profile(g, L, 3),
           f"triple profile equal L={L}")
        ok(profile(S, L, 4) != profile(g, L, 4),
           f"order-4 profile differs L={L}")
    for L in (6, 7):
        for r in (1, 2, 3):
            for sub in combinations(range(1, L + 1), r - 1):
                J = (0,) + sub
                dS, dg = cyclic_counts(S, J), cyclic_counts(g, J)
                for pat in product(LETTERS, repeat=r):
                    ok(Fraction(dS.get(pat, 0), 12) == Fraction(dg.get(pat, 0), 12),
                       f"clean marginal equal L={L} J={J} {pat}")
                    ok(noisy_marginal(S, J, pat) == noisy_marginal(g, J, pat),
                       f"noisy marginal equal L={L} J={J} {pat}")
        J = (0, 1, 2, 4)
        ok(clean_marginal(S, J, ("C", "C", "A", "C")) == Fraction(1, 12),
           f"quadruple S L={L}")
        ok(clean_marginal(g, J, ("C", "C", "A", "C")) == Fraction(1, 6),
           f"quadruple g L={L}")


def block_G():
    # The definition of q_g in the note is the CLEAN marginal; the theorems
    # and the note's own verifier use the NOISY one.  Exact witness that the
    # clean reading makes Theorem Tri-a false.
    L = 10
    S, _ = family(L)
    J = (0, 1, L - 1)
    pat = ("C", "A", "C")
    qS = noisy_marginal(S, J, pat)
    pS = clean_marginal(S, J, pat)
    ok(qS == Fraction(181, 86400), "family qS = 181/86400 at L=10")
    ok(pS == 0, "family clean pS(CAC) = 0 at L=10")
    z = z_upper(3)
    n = 10 ** 6
    tau_min = sqrt_lower(Fraction(48)) * z / n + 3 * z / n
    ok(tau_min < qS - pS,
       "with clean q_g the truth fails the check at n=10^6")
    record("R5: §2.1 defines q_g as the CLEAN triple marginal; with it "
           "Theorem Tri-a is false (family L=10, cell CAC: q_S=181/86400, "
           "q_g=0, tau < gap at n=10^6).  The note's verifier and every "
           "closed form use the NOISY q_g = K^tensor3 p_g; the definition "
           "must say so.  The merged psound-lag §2.1 has the same defect.")
    lag_S = "A" * (L + 5) + "C"
    p_lag = clean_marginal(lag_S, (0, L - 1), ("C", "C"))
    q_lag = noisy_marginal(lag_S, (0, L - 1), ("C", "C"))
    ok(p_lag == 0, "psound-lag clean pS(CC) = 0")
    ok(q_lag == Fraction(L + 118, 3600 * (L + 6)),
       "psound-lag qS(CC) closed form")


def census(L, H):
    words = []
    for h in range(L, H + 1):
        for tup in product("AC", repeat=h):
            W = "".join(tup)
            if primitive(W) and in_class(W, L):
                words.append(W)
    res = {"class_words": len(words)}
    pg = exact_groups(words, L, 2)
    tg = exact_groups(words, L, 3)
    res["pair_groups"] = len(pg)
    res["pair_multirot"] = sum(1 for ws in pg if len(rotation_reps(ws)) > 1)
    res["pair_crosslen"] = sum(1 for ws in pg
                              if len({len(w) for w in rotation_reps(ws)}) > 1)
    res["tri_groups"] = len(tg)
    multi = [ws for ws in tg if len(rotation_reps(ws)) > 1]
    res["tri_multirot"] = len(multi)
    res["tri_crosslen"] = sum(1 for ws in multi
                             if len({len(w) for w in rotation_reps(ws)}) > 1)
    n4 = 0
    for ws in multi:
        reps = rotation_reps(ws)
        if any(first_diff(reps[i], reps[j], L, 4)
               for i in range(len(reps)) for j in range(i + 1, len(reps))):
            n4 += 1
    res["tri_multirot_with_order4_diff"] = n4
    return res


def block_H(extended):
    rows = [(3, 10, (680, 85, 1, 0, 86, 0, 0, 0)),
            (4, 10, (1416, 135, 28, 0, 165, 0, 0, 0)),
            (5, 10, (1788, 153, 45, 0, 202, 0, 0, 0)),
            (6, 12, (7648, 451, 226, 0, 704, 1, 0, 1))]
    if extended:
        rows += [(7, 14, (31634, 1397, 894, 0, 2459, 2, 0, 2)),
                 (8, 16, (128818, 4343, 3330, 0, 8659, 8, 0, 8))]
    for L, H, expected in rows:
        r = census(L, H)
        got = (r["class_words"], r["pair_groups"], r["pair_multirot"],
               r["pair_crosslen"], r["tri_groups"], r["tri_multirot"],
               r["tri_crosslen"], r["tri_multirot_with_order4_diff"])
        ok(got == expected, f"census L={L} H={H}: got {got}")
        ok(r["pair_crosslen"] == 0, f"no cross-length pair collision L={L}")


def block_I():
    # brute-force cross-check of class membership on deterministic samples
    for L in (3, 4, 5, 6):
        sample = []
        for h in range(L, min(2 * L, 12) + 1):
            for tup in product("AC", repeat=h):
                W = "".join(tup)
                if not primitive(W):
                    continue
                sample.append(W)
                if len(sample) >= 6:
                    break
            if len(sample) >= 6:
                break
        for W in sample:
            a = fibre_classes(W, L)
            b = fibre_classes_brute(W, L)
            ok((a is None) == (b is None), f"brute membership None L={L}")
            ok((len(a) == 1) == (len(b) == 1), f"brute singleton L={L} W={W}")
            if len(a) == 1 and len(b) == 1:
                ok(a == b, f"brute class equal L={L} W={W}")


def block_J():
    # exhaustive membership census by the brute-force oracle (optional mode)
    for L, H, expected in [(3, 10, 680), (4, 10, 1416), (5, 10, 1788)]:
        cnt = 0
        for h in range(L, H + 1):
            for tup in product("AC", repeat=h):
                W = "".join(tup)
                if not primitive(W):
                    continue
                cls = fibre_classes_brute(W, L)
                if cls is not None and len(cls) == 1 and canon(W) in cls:
                    cnt += 1
        ok(cnt == expected, f"brute-force census L={L}: {cnt}")


def main():
    extended = "--extended" in sys.argv[1:]
    block_A()
    block_B()
    block_C()
    block_D()
    block_E()
    block_F()
    block_G()
    block_I()
    block_H(extended)
    if "--brute" in sys.argv[1:]:
        block_J()
    print(f"OK: all {CHECKS} psound-triple audit checks passed")
    for f in FINDINGS:
        print("finding:", f)


if __name__ == "__main__":
    main()
